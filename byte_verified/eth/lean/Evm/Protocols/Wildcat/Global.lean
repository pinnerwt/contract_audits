/-
  Evm/Protocols/Wildcat/Global.lean — Formal Verification of Wildcat Protocol (Uncollateralized Credit Markets)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/wildcat/src/`):
    `market/WildcatMarket.sol` (10-243), `market/WildcatMarketBase.sol` (15-661),
    `market/WildcatMarketToken.sol` (6-90), `market/WildcatMarketWithdrawals.sol` (8-286),
    `libraries/MarketState.sol` (13-144), `libraries/FeeMath.sol` (11-174),
    `libraries/Withdrawal.sol` (17-60), `libraries/MathUtils.sol` (6-60).
  Composes raw subsystems (`stepLender` + `stepBorrower`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Wildcat
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BIP : Nat := 10_000                                     -- `MathUtils.sol:6`
def RAY : Nat := 1_000_000_000_000_000_000_000_000_000      -- `MathUtils.sol:9` (`1e27`)
def SECONDS_IN_365_DAYS : Nat := 31_536_000                 -- `MathUtils.sol:14` (`365 days`)

inductive WildcatAccount where | alice | bob | escrow deriving DecidableEq, Repr, Inhabited
def WildcatAccount.toAddr : WildcatAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .escrow => addr 0xE5C0

/-- Global Wildcat uncollateralized credit market state (`WildcatMarket` + `MarketState` + `WithdrawalData`). -/
structure WildcatWorld where
  totalSupply       : Nat                   -- `state.scaledTotalSupply` (`MarketState.sol:21`)
  scaleFactor       : Nat                   -- `state.scaleFactor` in RAY (`MarketState.sol:35`)
  marketAssets      : Nat                   -- `totalAssets()` = `asset.balanceOf(address(this))` (`WildcatMarketBase.sol:251`)
  borrowerBorrowed  : Nat                   -- Uncollateralized principal drawn by `borrower` (`WildcatMarket.sol:144-160`)
  reserveRatioBps   : Nat                   -- `state.reserveRatioBips` (`MarketState.sol:33`, ≤ 10_000)
  queuedWithdrawals : Nat                   -- `state.scaledPendingWithdrawals` (`MarketState.sol:24`)
  isDelinquent      : Bool                  -- `state.isDelinquent` (`MarketState.sol:27`, `WildcatMarketBase.sol:553`)
  userShares        : WildcatAccount → Nat  -- `_accounts[account].scaledBalance` (`MarketState.sol:41`)
  asset             : TokenSpec             -- Underlying ERC-20 (`WildcatMarketBase.sol:51`)

def updBal (f : WildcatAccount → Nat) (a : WildcatAccount) (v : Nat) : WildcatAccount → Nat :=
  fun x => if x == a then v else f x
def sumShares (bal : WildcatAccount → Nat) : Nat := bal .alice + bal .bob + bal .escrow

/-- `MarketStateLib.normalizeAmount` (`MarketState.sol:66-71`) & `scaleAmount` (`MarketState.sol:76-78`). -/
def normalizeAmount (scaled sf : Nat) : Nat := (scaled * sf) / RAY
def scaleAmount (norm sf : Nat) : Nat := if sf == 0 then 0 else (norm * RAY) / sf

/-- `MarketStateLib.liquidityRequired` (`MarketState.sol:87-98`) & `borrowableAssets` (`MarketState.sol:123-128`). -/
def liquidityRequired (totalSupply queued reserveRatioBps sf : Nat) : Nat :=
  normalizeAmount (((totalSupply - queued) * reserveRatioBps) / BIP + queued) sf
def borrowableAssets (s : WildcatWorld) : Nat :=
  s.marketAssets - liquidityRequired s.totalSupply s.queuedWithdrawals s.reserveRatioBps s.scaleFactor

inductive LenderAction where
  | depositUpTo (lender : WildcatAccount) (amount : Nat)
  | transfer (fromAcc toAcc : WildcatAccount) (amount : Nat)
  | queueWithdrawal (lender : WildcatAccount) (amount : Nat)
  | executeWithdrawal (scaledAmount : Nat) deriving DecidableEq, Repr
inductive BorrowerAction where
  | borrow (amount : Nat) | repay (amount : Nat)
  | accrueDelinquency (timeDelta : Nat) (delinquencyFeeBips : Nat) deriving DecidableEq, Repr

/-- Raw lender deposit / transfer / withdrawal-queue subsystem (`WildcatMarket.sol:42-102`,
    `WildcatMarketToken.sol:71-89`, `WildcatMarketWithdrawals.sol:82-225`, `WildcatMarketBase.sol:552-633`). -/
def stepLender (s : WildcatWorld) (act : LenderAction) : RuntimeResult WildcatWorld :=
  match act with
  | .depositUpTo lender amount => -- `WildcatMarket.sol:42-85, 98-102`
      let scaled := scaleAmount amount s.scaleFactor
      if scaled == 0 then .error (.Revert "NullMintAmount")
      else
        let delivered := amount - (amount * s.asset.flags.feeBps) / BIP
        let newSupply := s.totalSupply + scaled
        let newAssets := s.marketAssets + delivered
        let req := liquidityRequired newSupply s.queuedWithdrawals s.reserveRatioBps s.scaleFactor
        .ok { s with totalSupply := newSupply, marketAssets := newAssets
                     isDelinquent := decide (req > newAssets)
                     userShares := updBal s.userShares lender (s.userShares lender + scaled) }
  | .transfer fromAcc toAcc amount => -- `WildcatMarketToken.sol:71-89`
      let scaled := scaleAmount amount s.scaleFactor
      if scaled == 0 then .error (.Revert "NullTransferAmount")
      else if s.userShares fromAcc < scaled then .error .InsufficientBalance
      else
        let shares1 := updBal s.userShares fromAcc (s.userShares fromAcc - scaled)
        .ok { s with userShares := updBal shares1 toAcc (shares1 toAcc + scaled) }
  | .queueWithdrawal lender amount => -- `WildcatMarketWithdrawals.sol:82-131`
      let scaled := scaleAmount amount s.scaleFactor
      if scaled == 0 then .error (.Revert "NullBurnAmount")
      else if s.userShares lender < scaled then .error .InsufficientBalance
      else
        let newQueued := s.queuedWithdrawals + scaled
        let req := liquidityRequired s.totalSupply newQueued s.reserveRatioBps s.scaleFactor
        .ok { s with queuedWithdrawals := newQueued, isDelinquent := decide (req > s.marketAssets)
                     userShares := updBal s.userShares lender (s.userShares lender - scaled) }
  | .executeWithdrawal scaledAmount => -- `WildcatMarketWithdrawals.sol:147-225`, `WildcatMarketBase.sol:604-633`
      if scaledAmount == 0 then .error (.Revert "NullWithdrawalAmount")
      else if s.queuedWithdrawals < scaledAmount then .error (.Revert "WithdrawalExceedsQueued")
      else
        let normAmount := normalizeAmount scaledAmount s.scaleFactor
        if normAmount == 0 then .error (.Revert "NullWithdrawalAmount")
        else if s.marketAssets < normAmount then .error (.Revert "NullWithdrawalAmount")
        else
          let newSupply := s.totalSupply - scaledAmount
          let newQueued := s.queuedWithdrawals - scaledAmount
          let newAssets := s.marketAssets - normAmount
          let req := liquidityRequired newSupply newQueued s.reserveRatioBps s.scaleFactor
          .ok { s with totalSupply := newSupply, queuedWithdrawals := newQueued
                       marketAssets := newAssets, isDelinquent := decide (req > newAssets) }

/-- Raw borrower drawdown / repayment / delinquency-fee accrual subsystem
    (`WildcatMarket.sol:144-206`, `WildcatMarketBase.sol:414-460, 552-557`, `FeeMath.sol:53-173`). -/
def stepBorrower (s : WildcatWorld) (act : BorrowerAction) : RuntimeResult WildcatWorld :=
  match act with
  | .borrow amount => -- `WildcatMarket.sol:144-160`, `MarketState.sol:123-128`
      if amount == 0 then .error (.Revert "NullBorrowAmount")
      else if amount > borrowableAssets s then .error (.Revert "BorrowAmountTooHigh")
      else
        let newAssets := s.marketAssets - amount
        let req := liquidityRequired s.totalSupply s.queuedWithdrawals s.reserveRatioBps s.scaleFactor
        .ok { s with marketAssets := newAssets, borrowerBorrowed := s.borrowerBorrowed + amount
                     isDelinquent := decide (req > newAssets) }
  | .repay amount => -- `WildcatMarket.sol:196-206`
      if amount == 0 then .error (.Revert "NullRepayAmount")
      else if s.borrowerBorrowed < amount then .error (.Revert "RepayExceedsBorrowed")
      else
        let delivered := amount - (amount * s.asset.flags.feeBps) / BIP
        let newAssets := s.marketAssets + delivered
        let req := liquidityRequired s.totalSupply s.queuedWithdrawals s.reserveRatioBps s.scaleFactor
        .ok { s with marketAssets := newAssets, borrowerBorrowed := s.borrowerBorrowed - amount
                     isDelinquent := decide (req > newAssets) }
  | .accrueDelinquency timeDelta delinquencyFeeBips => -- `FeeMath.sol:19-28, 53-71, 142-173`
      let rateRay := (delinquencyFeeBips * (RAY / BIP) * timeDelta) / SECONDS_IN_365_DAYS
      let delta := if s.isDelinquent then (s.scaleFactor * rateRay) / RAY else 0
      let newSf := s.scaleFactor + delta
      let req := liquidityRequired s.totalSupply s.queuedWithdrawals s.reserveRatioBps newSf
      .ok { s with scaleFactor := newSf, isDelinquent := decide (req > s.marketAssets) }

/-- **Wildcat Global Market Token Share Conservation Invariant**:
    Exact scaled market-token conservation (`sumShares userShares + queuedWithdrawals = totalSupply`),
    strictly positive `scaleFactor`, valid `reserveRatioBps ≤ 10_000`, and zero-fee underlying ERC-20. -/
def WildcatGlobalInv (s : WildcatWorld) : Prop :=
  sumShares s.userShares + s.queuedWithdrawals = s.totalSupply ∧
  0 < s.scaleFactor ∧ s.reserveRatioBps ≤ BIP ∧ s.asset.flags.feeBps = 0

/-- Wrapper-free composed Wildcat credit market system (`stepLender` + `stepBorrower`). -/
def wildcatSystem (init : WildcatWorld → Prop) : EvmSystem WildcatWorld (Action2 LenderAction BorrowerAction) :=
  compose2 init stepLender stepBorrower

private theorem sum_upd (bal : WildcatAccount → Nat) (a : WildcatAccount) (v : Nat) :
    sumShares (updBal bal a v) + bal a = sumShares bal + v ∧ bal a ≤ sumShares bal := by
  cases a <;> simp [sumShares, updBal] <;> omega

theorem stepLender_preserves_inv (s : WildcatWorld) (act : LenderAction) (s' : WildcatWorld)
    (hInv : WildcatGlobalInv s) (hStep : stepLender s act = .ok s') : WildcatGlobalInv s' := by
  rcases hInv with ⟨hSum, hSf, hRes, hFee0⟩
  cases act with
  | depositUpTo lender amount =>
      simp only [stepLender] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [WildcatGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.userShares lender (s.userShares lender + scaleAmount amount s.scaleFactor)
      exact ⟨by omega, hSf, hRes, hFee0⟩
  | transfer fromAcc toAcc amount =>
      simp only [stepLender] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [WildcatGlobalInv]
      have ⟨h1, hLe1⟩ := sum_upd s.userShares fromAcc (s.userShares fromAcc - scaleAmount amount s.scaleFactor)
      have ⟨h2, _⟩ := sum_upd (updBal s.userShares fromAcc (s.userShares fromAcc - scaleAmount amount s.scaleFactor))
        toAcc (updBal s.userShares fromAcc (s.userShares fromAcc - scaleAmount amount s.scaleFactor) toAcc +
               scaleAmount amount s.scaleFactor)
      exact ⟨by omega, hSf, hRes, hFee0⟩
  | queueWithdrawal lender amount =>
      simp only [stepLender] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [WildcatGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userShares lender (s.userShares lender - scaleAmount amount s.scaleFactor)
      exact ⟨by omega, hSf, hRes, hFee0⟩
  | executeWithdrawal scaledAmount =>
      simp only [stepLender] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hQ, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [WildcatGlobalInv]
      exact ⟨by omega, hSf, hRes, hFee0⟩

theorem stepBorrower_preserves_inv (s : WildcatWorld) (act : BorrowerAction) (s' : WildcatWorld)
    (hInv : WildcatGlobalInv s) (hStep : stepBorrower s act = .ok s') : WildcatGlobalInv s' := by
  rcases hInv with ⟨hSum, hSf, hRes, hFee0⟩
  cases act with
  | borrow amount =>
      simp only [stepBorrower] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hSf, hRes, hFee0⟩
  | repay amount =>
      simp only [stepBorrower] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hSf, hRes, hFee0⟩
  | accrueDelinquency timeDelta delinquencyFeeBips =>
      simp only [stepBorrower] at hStep; injection hStep with hEq; subst hEq; simp only [WildcatGlobalInv]
      exact ⟨hSum, by omega, hRes, hFee0⟩

/-- **Inductive Market Token Share Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem wildcat_share_conservation_inductive (init : WildcatWorld → Prop)
    (hInit : ∀ s, init s → WildcatGlobalInv s) :
    ∀ s, Reachable (wildcatSystem init) s → WildcatGlobalInv s :=
  compose2_inductive_invariant init WildcatGlobalInv stepLender stepBorrower
    hInit stepLender_preserves_inv stepBorrower_preserves_inv

def witnessWildcatState : WildcatWorld := {
  totalSupply := 1_000, scaleFactor := RAY, marketAssets := 1_000, borrowerBorrowed := 0,
  reserveRatioBps := 2_000, queuedWithdrawals := 0, isDelinquent := false,
  userShares := fun a => match a with | .alice => 1_000 | .bob => 0 | .escrow => 0, asset := specUsdc }
def witnessBorrowed : WildcatWorld := { witnessWildcatState with
  marketAssets := 200, borrowerBorrowed := 800, isDelinquent := false }
def witnessDelinquent : WildcatWorld := { witnessBorrowed with
  queuedWithdrawals := 600, isDelinquent := true,
  userShares := fun a => match a with | .alice => 400 | .bob => 0 | .escrow => 0 }
def witnessPenalized : WildcatWorld := { witnessDelinquent with scaleFactor := RAY + RAY / 10, isDelinquent := true }

theorem witnessWildcatState_valid : WildcatGlobalInv witnessWildcatState := by
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> decide

/-- **Real Seam / Counterexample Theorem (Law III Liveness & Law II Credit Default Seam)**
    (`WildcatMarket.sol:144-160`, `WildcatMarketWithdrawals.sol:82-225`, `WildcatMarketBase.sol:552-557`, `FeeMath.sol:53-173`):
    Borrower draws uncollateralized `800` (20% reserve ratio), leaving `marketAssets = 200`. Alice queues `600`,
    triggering delinquency (`isDelinquent = true`, `marketAssets = 200 < 600 = queuedWithdrawals`). Without voluntary
    repayment, `executeWithdrawal 600` reverts (`"NullWithdrawalAmount"`); 10% `delinquencyFeeBips` accrual only
    inflates `scaleFactor` on paper while `marketAssets` stays `200`, permanently blocking exit. -/
theorem counterexample_wildcat_borrower_delinquency_seam :
    WildcatGlobalInv witnessWildcatState ∧
    (∃ s1 s2 s3,
      stepBorrower witnessWildcatState (.borrow 800) = .ok s1 ∧ WildcatGlobalInv s1 ∧
      stepLender s1 (.queueWithdrawal .alice 600) = .ok s2 ∧ WildcatGlobalInv s2 ∧
      s2.isDelinquent = true ∧ s2.marketAssets < s2.queuedWithdrawals ∧
      stepLender s2 (.executeWithdrawal 600) = .error (.Revert "NullWithdrawalAmount") ∧
      stepBorrower s2 (.accrueDelinquency SECONDS_IN_365_DAYS 1_000) = .ok s3 ∧ WildcatGlobalInv s3 ∧
      s3.isDelinquent = true ∧ s2.scaleFactor < s3.scaleFactor ∧
      s3.marketAssets < s3.queuedWithdrawals ∧
      stepLender s3 (.executeWithdrawal 600) = .error (.Revert "NullWithdrawalAmount")) := by
  have h1 : stepBorrower witnessWildcatState (.borrow 800) = .ok witnessBorrowed := by
    simp [stepBorrower, borrowableAssets, liquidityRequired, normalizeAmount,
          witnessWildcatState, witnessBorrowed, BIP, RAY]
  have h2 : stepLender witnessBorrowed (.queueWithdrawal .alice 600) = .ok witnessDelinquent := by
    simp [stepLender, scaleAmount, liquidityRequired, normalizeAmount,
          witnessBorrowed, witnessDelinquent, witnessWildcatState, BIP, RAY]
    funext a; cases a <;> rfl
  have h3 : stepBorrower witnessDelinquent (.accrueDelinquency SECONDS_IN_365_DAYS 1_000) = .ok witnessPenalized := by
    simp [stepBorrower, liquidityRequired, normalizeAmount, witnessDelinquent, witnessPenalized,
          witnessBorrowed, witnessWildcatState, BIP, RAY, SECONDS_IN_365_DAYS]
  have hInv1 := stepBorrower_preserves_inv _ _ _ witnessWildcatState_valid h1
  have hInv2 := stepLender_preserves_inv _ _ _ hInv1 h2
  have hInv3 := stepBorrower_preserves_inv _ _ _ hInv2 h3
  refine ⟨witnessWildcatState_valid, witnessBorrowed, witnessDelinquent, witnessPenalized,
    h1, hInv1, h2, hInv2, rfl, by decide, ?_, h3, hInv3, rfl, by decide, by decide, ?_⟩
  · simp [stepLender, normalizeAmount, witnessDelinquent, witnessBorrowed, witnessWildcatState, RAY]
  · simp [stepLender, normalizeAmount, witnessPenalized, witnessDelinquent, witnessBorrowed, witnessWildcatState, RAY]

end Evm.Protocols.Wildcat
