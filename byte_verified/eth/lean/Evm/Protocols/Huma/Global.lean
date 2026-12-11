/-
  Evm/Protocols/Huma/Global.lean — Formal Verification of Huma Finance (RWA Credit & Receivable Factoring Pool)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/huma/contracts/`):
    `BasePool.sol` (20-359), `BasePoolStorage.sol` (9-56), `BaseCreditPool.sol` (21-904),
    `BaseCreditPoolStorage.sol` (6-17), `ReceivableFactoringPool.sol` (18-373),
    `BasePoolConfig.sol` (17-120), `HDT/HDT.sol` (15-144).
  Composes raw subsystems (`stepLender` + `stepCredit`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Huma
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive HumaAccount where | alice | bob | eaTreasury deriving DecidableEq, Repr, Inhabited

def HumaAccount.toAddr : HumaAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .eaTreasury => addr 0xEA01

/-- Global Huma Finance RWA credit pool state (`BasePool` + `BaseCreditPool` + `ReceivableFactoringPool` + `HDT`). -/
structure HumaWorld where
  poolLiquidBal      : Nat                 -- `_underlyingToken.balanceOf(address(this))` (`BasePool.sol:113, 135`)
  principalDeployed  : Nat                 -- Active borrower principal (`BaseCreditPool.sol:451, 493, 677`)
  defaultedPrincipal : Nat                 -- Written-off principal (`BaseCreditPool.sol:325, 329, 765`)
  totalPoolValue     : Nat                 -- `_totalPoolValue` (`BasePoolStorage.sol:39`, `BasePool.sol:112, 134, 159`)
  totalShares        : Nat                 -- `HDT.totalSupply()` (`HDT.sol:95`)
  lockoutEnd         : HumaAccount → Nat   -- `_lastDepositTime[lp] + withdrawalLockoutPeriodInSeconds` (`BasePool.sol:101-104`)
  blockTimestamp     : Nat                 -- EVM `block.timestamp`
  userShares         : HumaAccount → Nat   -- `HDT.balanceOf(account)` (`HDT.sol:120`)
  asset              : TokenSpec           -- Underlying settlement ERC-20 (`specUsdc`, `BasePoolStorage.sol:24`)

def updBal (f : HumaAccount → Nat) (a : HumaAccount) (v : Nat) : HumaAccount → Nat := fun x => if x == a then v else f x
def sumShares (bal : HumaAccount → Nat) : Nat := bal .alice + bal .bob + bal .eaTreasury

/-- `HDT.convertToShares` (`HDT.sol:94-99`): `ta == 0 ? assets : (assets * ts) / ta`. -/
def convertToShares (assets totalShares totalAssets : Nat) : Nat :=
  if totalAssets == 0 then assets else (assets * totalShares) / totalAssets

/-- `HDT.convertToAssets` (`HDT.sol:101-106`): `ts == 0 ? shares : (shares * ta) / ts`. -/
def convertToAssets (shares totalShares totalAssets : Nat) : Nat :=
  if totalShares == 0 then shares else (shares * totalAssets) / totalShares

inductive LenderAction where
  | deposit (lender : HumaAccount) (amount : Nat) (lockoutDuration : Nat)
  | withdraw (lender : HumaAccount) (amount : Nat)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

inductive CreditAction where
  | drawdown (amount : Nat) | makePayment (amount : Nat)
  | triggerDefault (loss : Nat) | recoverDefault (amount : Nat)
  deriving DecidableEq, Repr

/-- Raw LP deposit / withdraw / time-progression subsystem (`BasePool.sol:76-138`, `HDT.sol:67-121`). -/
def stepLender (s : HumaWorld) (act : LenderAction) : RuntimeResult HumaWorld :=
  match act with
  | .deposit lender amount lockoutDuration => -- `BasePool.sol:76-79, 125-138`, `HDT.sol:67-76`
      if amount == 0 then .error (.Revert "zeroAmountProvided")
      else
        let shares := convertToShares amount s.totalShares s.totalPoolValue
        if shares == 0 then .error (.Revert "zeroAmountProvided")
        else
          let delivered := amount - (amount * s.asset.flags.feeBps) / 10000
          .ok { s with poolLiquidBal := s.poolLiquidBal + delivered, totalPoolValue := s.totalPoolValue + amount
                       totalShares := s.totalShares + shares
                       userShares := updBal s.userShares lender (s.userShares lender + shares)
                       lockoutEnd := updBal s.lockoutEnd lender (s.blockTimestamp + lockoutDuration) }
  | .withdraw lender amount => -- `BasePool.sol:98-116`, `HDT.sol:83-92, 113-121`
      if amount == 0 then .error (.Revert "zeroAmountProvided")
      else if s.blockTimestamp < s.lockoutEnd lender then .error (.Revert "withdrawTooSoon")
      else
        let withdrawable := convertToAssets (s.userShares lender) s.totalShares s.totalPoolValue
        if amount > withdrawable then .error (.Revert "withdrawnAmountHigherThanBalance")
        else
          let shares := convertToShares amount s.totalShares s.totalPoolValue
          if shares == 0 then .error (.Revert "zeroAmountProvided")
          else if s.userShares lender < shares then .error .InsufficientBalance
          else if s.poolLiquidBal < amount then .error (.Revert "InsufficientPoolLiquidity")
          else .ok { s with poolLiquidBal := s.poolLiquidBal - amount, totalPoolValue := s.totalPoolValue - amount
                            totalShares := s.totalShares - shares
                            userShares := updBal s.userShares lender (s.userShares lender - shares) }
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Raw borrower credit drawdown / repayment / default / recovery subsystem
    (`BaseCreditPool.sol:200-209, 245-254, 307-336, 443-508, 595-784`, `ReceivableFactoringPool.sol:112-175`). -/
def stepCredit (s : HumaWorld) (act : CreditAction) : RuntimeResult HumaWorld :=
  match act with
  | .drawdown amount => -- `BaseCreditPool.sol:200-209, 443-508`, `ReceivableFactoringPool.sol:112-135`
      if amount == 0 then .error (.Revert "zeroAmountProvided")
      else if s.poolLiquidBal < amount then .error (.Revert "InsufficientPoolLiquidity")
      else .ok { s with poolLiquidBal := s.poolLiquidBal - amount, principalDeployed := s.principalDeployed + amount }
  | .makePayment amount => -- `BaseCreditPool.sol:245-254, 595-757`, `ReceivableFactoringPool.sol:163-175`
      if amount == 0 then .error (.Revert "zeroAmountProvided")
      else if s.principalDeployed < amount then .error (.Revert "PaymentExceedsPrincipal")
      else
        let delivered := amount - (amount * s.asset.flags.feeBps) / 10000
        .ok { s with poolLiquidBal := s.poolLiquidBal + delivered, principalDeployed := s.principalDeployed - amount }
  | .triggerDefault loss => -- `BaseCreditPool.sol:307-336`, `BasePool.sol:158-162` (`distributeLosses`)
      if loss == 0 then .error (.Revert "zeroAmountProvided")
      else if s.principalDeployed < loss then .error (.Revert "LossExceedsDeployed")
      else .ok { s with principalDeployed := s.principalDeployed - loss, defaultedPrincipal := s.defaultedPrincipal + loss
                        totalPoolValue := if s.totalPoolValue > loss then s.totalPoolValue - loss else 0 }
  | .recoverDefault amount => -- `BaseCreditPool.sol:764-784` (`_recoverDefaultedAmount`)
      if amount == 0 then .error (.Revert "zeroAmountProvided")
      else if s.defaultedPrincipal < amount then .error (.Revert "RecoveryExceedsDefault")
      else
        let delivered := amount - (amount * s.asset.flags.feeBps) / 10000
        .ok { s with poolLiquidBal := s.poolLiquidBal + delivered, defaultedPrincipal := s.defaultedPrincipal - amount
                     totalPoolValue := s.totalPoolValue + amount }

/-- **Huma Global Credit Pool Accounting Conservation Invariant**:
    1. Exact `HDT` share conservation across all lender accounts (`sumShares userShares = totalShares`).
    2. Net pool equity conservation (`totalPoolValue = poolLiquidBal + principalDeployed`), reflecting that
       drawdowns preserve `_totalPoolValue` while defaults write down both `principalDeployed` and `_totalPoolValue`.
    3. Underlying settlement ERC-20 has zero transfer fee (`asset.flags.feeBps = 0`). -/
def HumaGlobalInv (s : HumaWorld) : Prop :=
  sumShares s.userShares = s.totalShares ∧
  s.totalPoolValue = s.poolLiquidBal + s.principalDeployed ∧
  s.asset.flags.feeBps = 0

/-- Wrapper-free composed Huma credit pool system (`stepLender` + `stepCredit`). -/
def humaSystem (init : HumaWorld → Prop) : EvmSystem HumaWorld (Action2 LenderAction CreditAction) :=
  compose2 init stepLender stepCredit

private theorem sum_upd (bal : HumaAccount → Nat) (a : HumaAccount) (v : Nat) :
    sumShares (updBal bal a v) + bal a = sumShares bal + v ∧ bal a ≤ sumShares bal := by
  cases a <;> simp [sumShares, updBal] <;> omega

theorem stepLender_preserves_inv (s : HumaWorld) (act : LenderAction) (s' : HumaWorld)
    (hInv : HumaGlobalInv s) (hStep : stepLender s act = .ok s') : HumaGlobalInv s' := by
  rcases hInv with ⟨hSum, hVal, hFee0⟩
  cases act with
  | deposit lender amount lockoutDuration =>
      simp only [stepLender] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [HumaGlobalInv]
      have hDel : amount - (amount * s.asset.flags.feeBps) / 10000 = amount := by rw [hFee0]; simp
      have ⟨h1, _⟩ := sum_upd s.userShares lender (s.userShares lender + convertToShares amount s.totalShares s.totalPoolValue)
      exact ⟨by omega, by simp only [hDel]; omega, hFee0⟩
  | withdraw lender amount =>
      simp only [stepLender] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩
      injection hStep with hEq; subst hEq; simp only [HumaGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userShares lender (s.userShares lender - convertToShares amount s.totalShares s.totalPoolValue)
      exact ⟨by omega, by omega, hFee0⟩
  | advanceTime dt =>
      simp only [stepLender] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSum, hVal, hFee0⟩

theorem stepCredit_preserves_inv (s : HumaWorld) (act : CreditAction) (s' : HumaWorld)
    (hInv : HumaGlobalInv s) (hStep : stepCredit s act = .ok s') : HumaGlobalInv s' := by
  rcases hInv with ⟨hSum, hVal, hFee0⟩
  cases act with
  | drawdown amount =>
      simp only [stepCredit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩
      injection hStep with hEq; subst hEq; simp only [HumaGlobalInv]
      exact ⟨hSum, by omega, hFee0⟩
  | makePayment amount =>
      simp only [stepCredit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPrin, hStep⟩
      injection hStep with hEq; subst hEq; simp only [HumaGlobalInv]
      have hDel : amount - (amount * s.asset.flags.feeBps) / 10000 = amount := by rw [hFee0]; simp
      exact ⟨hSum, by simp only [hDel]; omega, hFee0⟩
  | triggerDefault loss =>
      simp only [stepCredit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPrin, hStep⟩
      injection hStep with hEq; subst hEq; simp only [HumaGlobalInv]
      exact ⟨hSum, by split <;> omega, hFee0⟩
  | recoverDefault amount =>
      simp only [stepCredit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [HumaGlobalInv]
      have hDel : amount - (amount * s.asset.flags.feeBps) / 10000 = amount := by rw [hFee0]; simp
      exact ⟨hSum, by simp only [hDel]; omega, hFee0⟩

/-- **Inductive Credit Pool Accounting Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem huma_solvency_inductive (init : HumaWorld → Prop) (hInit : ∀ s, init s → HumaGlobalInv s) :
    ∀ s, Reachable (humaSystem init) s → HumaGlobalInv s :=
  compose2_inductive_invariant init HumaGlobalInv stepLender stepCredit
    hInit stepLender_preserves_inv stepCredit_preserves_inv

def witnessHumaState : HumaWorld := {
  poolLiquidBal := 1_000, principalDeployed := 0, defaultedPrincipal := 0,
  totalPoolValue := 1_000, totalShares := 1_000,
  lockoutEnd := fun a => match a with | .alice => 86_500 | .bob => 0 | .eaTreasury => 0,
  blockTimestamp := 100,
  userShares := fun a => match a with | .alice => 1_000 | .bob => 0 | .eaTreasury => 0,
  asset := specUsdc }

def witnessDrawn : HumaWorld := { witnessHumaState with poolLiquidBal := 200, principalDeployed := 800 }
def witnessUnlocked : HumaWorld := { witnessDrawn with blockTimestamp := 86_500 }
def witnessDefaulted : HumaWorld := { witnessUnlocked with
  principalDeployed := 500, defaultedPrincipal := 300, totalPoolValue := 700 }

theorem witnessHumaState_valid : HumaGlobalInv witnessHumaState := ⟨rfl, rfl, rfl⟩

/-- **Real Seam / Counterexample Theorem** (`BasePool.sol:98-116, 158-162`, `BaseCreditPool.sol:200-209, 307-336`):
    1. **Withdrawal Lockout Seam** (`BasePool.sol:101-104`): Before `lockoutEnd`, Alice's `withdraw 500` reverts
       with `"withdrawTooSoon"` even with full liquid backing (`poolLiquidBal = 1_000`).
    2. **Credit Illiquidity Seam** (`BaseCreditPool.sol:505`, `BasePool.sol:113`): After a borrower draws down
       `800` (`poolLiquidBal = 200`) and lockout expires (`advanceTime 86_400`), Alice's `withdraw 500` STILL
       reverts with `"InsufficientPoolLiquidity"` despite `withdrawableFundsOf = 1_000`.
    3. **Receivable Default Equity Haircut Seam** (`BaseCreditPool.sol:325-331`, `BasePool.sol:158-162`):
       Triggering a `300` borrower default preserves `HumaGlobalInv` while permanently writing down net pool
       equity (`totalPoolValue: 1_000 → 700`, `defaultedPrincipal = 300`), haircutting Alice's HDT value. -/
theorem counterexample_huma_default_and_lockout_seam :
    HumaGlobalInv witnessHumaState ∧
    stepLender witnessHumaState (.withdraw .alice 500) = .error (.Revert "withdrawTooSoon") ∧
    (∃ s1 s2 s3,
      stepCredit witnessHumaState (.drawdown 800) = .ok s1 ∧ HumaGlobalInv s1 ∧
      stepLender s1 (.advanceTime 86_400) = .ok s2 ∧ HumaGlobalInv s2 ∧
      s2.poolLiquidBal < 500 ∧
      stepLender s2 (.withdraw .alice 500) = .error (.Revert "InsufficientPoolLiquidity") ∧
      stepCredit s2 (.triggerDefault 300) = .ok s3 ∧ HumaGlobalInv s3 ∧
      s3.defaultedPrincipal = 300 ∧
      s3.totalPoolValue < s2.totalPoolValue ∧
      convertToAssets (s3.userShares .alice) s3.totalShares s3.totalPoolValue <
        convertToAssets (s2.userShares .alice) s2.totalShares s2.totalPoolValue) := by
  have h1 : stepCredit witnessHumaState (.drawdown 800) = .ok witnessDrawn := by
    simp [stepCredit, witnessHumaState, witnessDrawn]
  have h2 : stepLender witnessDrawn (.advanceTime 86_400) = .ok witnessUnlocked := by
    simp [stepLender, witnessDrawn, witnessUnlocked, witnessHumaState]
  have h3 : stepCredit witnessUnlocked (.triggerDefault 300) = .ok witnessDefaulted := by
    simp [stepCredit, witnessUnlocked, witnessDrawn, witnessDefaulted, witnessHumaState]
  have hInv1 := stepCredit_preserves_inv _ _ _ witnessHumaState_valid h1
  have hInv2 := stepLender_preserves_inv _ _ _ hInv1 h2
  have hInv3 := stepCredit_preserves_inv _ _ _ hInv2 h3
  exact ⟨witnessHumaState_valid, by simp [stepLender, witnessHumaState],
    witnessDrawn, witnessUnlocked, witnessDefaulted,
    h1, hInv1, h2, hInv2, by decide,
    by simp [stepLender, convertToAssets, convertToShares, witnessUnlocked, witnessDrawn, witnessHumaState],
    h3, hInv3, rfl, by decide, by decide⟩

end Evm.Protocols.Huma
