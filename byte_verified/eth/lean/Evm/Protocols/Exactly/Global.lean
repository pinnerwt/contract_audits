/-
  Evm/Protocols/Exactly/Global.lean — Formal Verification of Exactly Protocol (Fixed & Variable Rate Lending)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/exactly/contracts/`):
    `Market.sol`: `borrow` (70-99), `repay` (106-113), `noTransferRefund` (134-153), `depositAtMaturity` (161-206),
    `borrowAtMaturity` (215-289), `liquidate` (530-600), `clearBadDebt` (605-657), `beforeWithdraw` (697-705),
    `afterDeposit` (709-718), `withdraw` (726-731); `MarketBase.sol`: `totalFloatingBorrowAssets` (162-174),
    `totalAssets` (179-203); `utils/FixedLib.sol`: `deposit` (35-40), `repay` (47-52), `borrow` (59-65),
    `backupSupplied` (104-108); `Auditor.sol`: `checkBorrow` (156-175), `checkLiquidation` (198-275),
    `calculateSeize` (293-323), `handleBadDebt` (328-352).
  Composes raw subsystems (`stepFloatingFixed` + `stepLiquidate`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Exactly
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BPS : Nat := 10_000
def PRICE_SCALE : Nat := 1_000
inductive ExactlyAccount where | alice | bob | liquidator deriving DecidableEq, Repr, Inhabited
def ExactlyAccount.toAddr : ExactlyAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .liquidator => addr 0x110D

/-- Global Exactly Market + Auditor state (`MarketBase.sol:20-91`, `FixedLib.sol:231-236`, `Auditor.sol:35-42`). -/
structure ExactlyWorld where
  floatingAssets      : Nat                    -- `floatingAssets` (`MarketBase.sol:63`)
  floatingBorrows     : Nat                    -- `floatingDebt` (`MarketBase.sol:32`, `totalFloatingBorrowAssets` 162)
  fixedPoolBorrowed   : Nat                    -- `fixedPools[m].borrowed` (`FixedLib.sol:232`)
  fixedPoolSupplied   : Nat                    -- `fixedPools[m].supplied` (`FixedLib.sol:233`)
  actualBal           : Nat                    -- `asset.balanceOf(address(this))` (market ERC-20 cash)
  totalFloatingShares : Nat                    -- ERC-4626 `totalSupply` (`MarketBase.sol:14, 232`)
  ltBps               : Nat                    -- Collateral `adjustFactor` in bps (`Auditor.sol:123, 132`)
  collPrice           : Nat                    -- Collateral oracle price scaled by `PRICE_SCALE` (`Auditor.sol:358`)
  borrowerColl        : Nat                    -- Borrower collateral balance in seize market (`Auditor.sol:222`)
  userShares          : ExactlyAccount → Nat   -- ERC-4626 `balanceOf[account]` (`Market.sol:774`)
  asset               : TokenSpec              -- Market underlying ERC-20 (`Market.sol:32`)

def updBal (f : ExactlyAccount → Nat) (a : ExactlyAccount) (v : Nat) : ExactlyAccount → Nat :=
  fun x => if x == a then v else f x
def sumShares (bal : ExactlyAccount → Nat) : Nat := bal .alice + bal .bob + bal .liquidator
def floatingBackupBorrowed (s : ExactlyWorld) : Nat := s.fixedPoolBorrowed - s.fixedPoolSupplied -- `FixedLib.sol:104`
def collValue (s : ExactlyWorld) : Nat := (s.borrowerColl * s.collPrice) / PRICE_SCALE -- `Auditor.sol:229`

inductive FloatingFixedAction where
  | deposit (user : ExactlyAccount) (assets : Nat) | withdraw (user : ExactlyAccount) (assets : Nat)
  | borrow (assets : Nat) | repay (assets : Nat)
  | depositAtMaturity (assets : Nat) | borrowAtMaturity (assets : Nat) deriving DecidableEq, Repr
inductive LiquidateAction where
  | setCollPrice (newPrice : Nat) | liquidateFloating (maxAssets : Nat) | liquidateFixed (maxAssets : Nat)
  deriving DecidableEq, Repr

/-- Raw floating + fixed-maturity lending subsystem (`Market.sol:70-289, 697-731`, `FixedLib.sol:35-65`). -/
def stepFloatingFixed (s : ExactlyWorld) (act : FloatingFixedAction) : RuntimeResult ExactlyWorld :=
  match act with
  | .deposit user assets => -- `Market.sol:709-718` (`afterDeposit`)
      if assets == 0 then .error (.Revert "ZeroDeposit")
      else
        let shares := if s.totalFloatingShares == 0 || s.floatingAssets == 0 then assets
                      else (assets * s.totalFloatingShares) / s.floatingAssets
        if shares == 0 then .error (.Revert "ZeroShares")
        else
          let delivered := assets - (assets * s.asset.flags.feeBps) / BPS
          .ok { s with floatingAssets := s.floatingAssets + delivered, actualBal := s.actualBal + delivered
                       totalFloatingShares := s.totalFloatingShares + shares
                       userShares := updBal s.userShares user (s.userShares user + shares) }
  | .withdraw user assets => -- `Market.sol:697-705, 726-731` (`beforeWithdraw`, `withdraw`)
      if assets == 0 then .error (.Revert "ZeroWithdraw")
      else if s.floatingAssets == 0 || s.totalFloatingShares == 0 then .error (.Revert "ZeroLiquidity")
      else if assets > s.floatingAssets then .error (.Revert "InsufficientProtocolLiquidity")
      else
        let shares := (assets * s.totalFloatingShares + s.floatingAssets - 1) / s.floatingAssets
        if s.userShares user < shares then .error .InsufficientBalance
        else if floatingBackupBorrowed s + s.floatingBorrows > s.floatingAssets - assets then
          .error (.Revert "InsufficientProtocolLiquidity")
        else .ok { s with floatingAssets := s.floatingAssets - assets, actualBal := s.actualBal - assets
                          totalFloatingShares := s.totalFloatingShares - shares
                          userShares := updBal s.userShares user (s.userShares user - shares) }
  | .borrow assets => -- `Market.sol:70-99`, `Auditor.sol:156-175`
      if assets == 0 then .error (.Revert "ZeroBorrow")
      else if floatingBackupBorrowed s + (s.floatingBorrows + assets) > s.floatingAssets then
        .error (.Revert "InsufficientProtocolLiquidity")
      else if (s.floatingBorrows + assets + s.fixedPoolBorrowed) * BPS > collValue s * s.ltBps then
        .error (.Revert "InsufficientAccountLiquidity")
      else .ok { s with floatingBorrows := s.floatingBorrows + assets, actualBal := s.actualBal - assets }
  | .repay assets => -- `Market.sol:106-153` (`repay`, `noTransferRefund`)
      if assets == 0 then .error (.Revert "ZeroRepay")
      else
        let actualRepay := min assets s.floatingBorrows
        if actualRepay == 0 then .error (.Revert "ZeroRepay")
        else
          let delivered := actualRepay - (actualRepay * s.asset.flags.feeBps) / BPS
          .ok { s with floatingBorrows := s.floatingBorrows - actualRepay, actualBal := s.actualBal + delivered }
  | .depositAtMaturity assets => -- `Market.sol:161-206`, `FixedLib.sol:35-40`
      if assets == 0 then .error (.Revert "ZeroDeposit")
      else
        let delivered := assets - (assets * s.asset.flags.feeBps) / BPS
        .ok { s with fixedPoolSupplied := s.fixedPoolSupplied + delivered, actualBal := s.actualBal + delivered }
  | .borrowAtMaturity assets => -- `Market.sol:215-289`, `FixedLib.sol:59-65`, `Auditor.sol:156-175`
      if assets == 0 then .error (.Revert "ZeroBorrow")
      else if (s.fixedPoolBorrowed + assets - s.fixedPoolSupplied) + s.floatingBorrows > s.floatingAssets then
        .error (.Revert "InsufficientProtocolLiquidity")
      else if (s.floatingBorrows + s.fixedPoolBorrowed + assets) * BPS > collValue s * s.ltBps then
        .error (.Revert "InsufficientAccountLiquidity")
      else .ok { s with fixedPoolBorrowed := s.fixedPoolBorrowed + assets, actualBal := s.actualBal - assets }

/-- Raw oracle price + liquidation subsystem (`Market.sol:530-600`, `Auditor.sol:198-364`). -/
def stepLiquidate (s : ExactlyWorld) (act : LiquidateAction) : RuntimeResult ExactlyWorld :=
  match act with
  | .setCollPrice newPrice => -- `Auditor.sol:358-364`
      if newPrice == 0 then .error (.Revert "InvalidPrice") else .ok { s with collPrice := newPrice }
  | .liquidateFloating maxAssets => -- `Market.sol:530-600`, `Auditor.sol:198-323`
      if (s.floatingBorrows + s.fixedPoolBorrowed) * BPS ≤ collValue s * s.ltBps then .error (.Revert "InsufficientShortfall")
      else if maxAssets == 0 || s.floatingBorrows == 0 then .error (.Revert "ZeroRepay")
      else
        let repayAmt := min (min maxAssets s.floatingBorrows) (collValue s)
        if repayAmt == 0 then .error (.Revert "ZeroRepay")
        else
          let seizeColl := min s.borrowerColl ((repayAmt * PRICE_SCALE) / s.collPrice)
          let delivered := repayAmt - (repayAmt * s.asset.flags.feeBps) / BPS
          .ok { s with floatingBorrows := s.floatingBorrows - repayAmt, actualBal := s.actualBal + delivered
                       borrowerColl := s.borrowerColl - seizeColl }
  | .liquidateFixed maxAssets => -- `Market.sol:530-600`, `FixedLib.sol:47-52`, `Auditor.sol:198-323`
      if (s.floatingBorrows + s.fixedPoolBorrowed) * BPS ≤ collValue s * s.ltBps then .error (.Revert "InsufficientShortfall")
      else if maxAssets == 0 || s.fixedPoolBorrowed == 0 then .error (.Revert "ZeroRepay")
      else
        let repayAmt := min (min maxAssets s.fixedPoolBorrowed) (collValue s)
        if repayAmt == 0 then .error (.Revert "ZeroRepay")
        else
          let seizeColl := min s.borrowerColl ((repayAmt * PRICE_SCALE) / s.collPrice)
          let delivered := repayAmt - (repayAmt * s.asset.flags.feeBps) / BPS
          .ok { s with fixedPoolBorrowed := s.fixedPoolBorrowed - repayAmt, actualBal := s.actualBal + delivered
                       borrowerColl := s.borrowerColl - seizeColl }

/-- **Exactly Global Floating & Fixed Pool Solvency Invariant**. -/
def ExactlyGlobalInv (s : ExactlyWorld) : Prop :=
  s.actualBal + s.floatingBorrows + s.fixedPoolBorrowed = s.floatingAssets + s.fixedPoolSupplied ∧
  floatingBackupBorrowed s + s.floatingBorrows ≤ s.floatingAssets ∧
  sumShares s.userShares = s.totalFloatingShares ∧ s.ltBps ≤ BPS ∧ 0 < s.collPrice ∧ s.asset.flags.feeBps = 0
/-- Wrapper-free composed Exactly Protocol system (`stepFloatingFixed` + `stepLiquidate`). -/
def exactlySystem (init : ExactlyWorld → Prop) : EvmSystem ExactlyWorld (Action2 FloatingFixedAction LiquidateAction) :=
  compose2 init stepFloatingFixed stepLiquidate
private theorem sum_upd (bal : ExactlyAccount → Nat) (a : ExactlyAccount) (v : Nat) :
    sumShares (updBal bal a v) + bal a = sumShares bal + v ∧ bal a ≤ sumShares bal := by
  cases a <;> simp [sumShares, updBal] <;> omega

theorem stepFloatingFixed_preserves_inv (s : ExactlyWorld) (act : FloatingFixedAction) (s' : ExactlyWorld)
    (hInv : ExactlyGlobalInv s) (hStep : stepFloatingFixed s act = .ok s') : ExactlyGlobalInv s' := by
  rcases hInv with ⟨hCons, hBackup, hSum, hLt, hPrice, hFee0⟩
  cases act with
  | deposit user assets =>
      simp only [stepFloatingFixed] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [ExactlyGlobalInv, floatingBackupBorrowed] at *
      have ⟨h1, _⟩ := sum_upd s.userShares user (s.userShares user +
        if s.totalFloatingShares == 0 || s.floatingAssets == 0 then assets else assets * s.totalFloatingShares / s.floatingAssets)
      exact ⟨by omega, by omega, by omega, hLt, hPrice, hFee0⟩
  | withdraw user assets =>
      simp only [stepFloatingFixed] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLeF, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩; injection hStep with hEq; subst hEq
      simp only [ExactlyGlobalInv, floatingBackupBorrowed] at *
      have ⟨h1, hLeS⟩ := sum_upd s.userShares user (s.userShares user - (assets * s.totalFloatingShares + s.floatingAssets - 1) / s.floatingAssets)
      exact ⟨by omega, by omega, by omega, hLt, hPrice, hFee0⟩
  | borrow assets =>
      simp only [stepFloatingFixed] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [ExactlyGlobalInv, floatingBackupBorrowed] at *
      exact ⟨by omega, by omega, hSum, hLt, hPrice, hFee0⟩
  | repay assets =>
      simp only [stepFloatingFixed] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      simp only [ExactlyGlobalInv, floatingBackupBorrowed, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at *
      exact ⟨by omega, by omega, hSum, hLt, hPrice, hFee0⟩
  | depositAtMaturity assets =>
      simp only [stepFloatingFixed] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [ExactlyGlobalInv, floatingBackupBorrowed] at *
      exact ⟨by omega, by omega, hSum, hLt, hPrice, hFee0⟩
  | borrowAtMaturity assets =>
      simp only [stepFloatingFixed] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [ExactlyGlobalInv, floatingBackupBorrowed] at *
      exact ⟨by omega, by omega, hSum, hLt, hPrice, hFee0⟩

theorem stepLiquidate_preserves_inv (s : ExactlyWorld) (act : LiquidateAction) (s' : ExactlyWorld)
    (hInv : ExactlyGlobalInv s) (hStep : stepLiquidate s act = .ok s') : ExactlyGlobalInv s' := by
  rcases hInv with ⟨hCons, hBackup, hSum, hLt, hPrice, hFee0⟩
  cases act with
  | setCollPrice newPrice =>
      simp only [stepLiquidate] at hStep; rcases ite_err_eq_ok hStep with ⟨hP, hStep⟩
      simp at hP; injection hStep with hEq; subst hEq; dsimp [ExactlyGlobalInv, floatingBackupBorrowed]
      exact ⟨hCons, hBackup, hSum, hLt, by omega, hFee0⟩
  | liquidateFloating maxAssets =>
      simp only [stepLiquidate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      simp only [ExactlyGlobalInv, floatingBackupBorrowed, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at *
      exact ⟨by omega, by omega, hSum, hLt, hPrice, hFee0⟩
  | liquidateFixed maxAssets =>
      simp only [stepLiquidate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      simp only [ExactlyGlobalInv, floatingBackupBorrowed, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at *
      exact ⟨by omega, by omega, hSum, hLt, hPrice, hFee0⟩

/-- **Inductive Floating & Fixed Pool Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem exactly_solvency_inductive (init : ExactlyWorld → Prop)
    (hInit : ∀ s, init s → ExactlyGlobalInv s) :
    ∀ s, Reachable (exactlySystem init) s → ExactlyGlobalInv s :=
  compose2_inductive_invariant init ExactlyGlobalInv stepFloatingFixed stepLiquidate
    hInit stepFloatingFixed_preserves_inv stepLiquidate_preserves_inv

def witnessExactlyState : ExactlyWorld := {
  floatingAssets := 1_000, floatingBorrows := 0, fixedPoolBorrowed := 0, fixedPoolSupplied := 0,
  actualBal := 1_000, totalFloatingShares := 1_000, ltBps := 8_000, collPrice := 1_000, borrowerColl := 1_000,
  userShares := fun a => match a with | .alice => 1_000 | .bob => 0 | .liquidator => 0, asset := specUsdc }
def witnessFixedBorrowed : ExactlyWorld := { witnessExactlyState with fixedPoolBorrowed := 700, actualBal := 300 }
def witnessPriceCrash    : ExactlyWorld := { witnessFixedBorrowed with collPrice := 100 }
def witnessBadDebt       : ExactlyWorld := { witnessPriceCrash with fixedPoolBorrowed := 600, actualBal := 400, borrowerColl := 0 }

theorem witnessExactlyState_valid : ExactlyGlobalInv witnessExactlyState := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, rfl⟩ <;> decide

/-- **Real Seam / Counterexample Theorem (Fixed-Maturity Backup Utilization & Bad-Debt Shortfall)**
    (`Market.sol:215-289, 530-657, 697-705`, `Auditor.sol:249-352`):
    Bob borrows `700` from an empty fixed-maturity pool (`floatingBackupBorrowed = 700`, `actualBal = 300`).
    Collateral price crashes `1000 → 100`; liquidation seizes all collateral (`borrowerColl = 0`) recovering
    only `100`, leaving `600` uncollectible fixed bad debt. Alice's floating `withdraw 500` reverts with
    `"InsufficientProtocolLiquidity"` (`actualBal = 400 < 1000`). -/
theorem counterexample_exactly_maturity_illiquidity_and_bad_debt_seam :
    ExactlyGlobalInv witnessExactlyState ∧
    (∃ s1 s2 s3,
      stepFloatingFixed witnessExactlyState (.borrowAtMaturity 700) = .ok s1 ∧ ExactlyGlobalInv s1 ∧
      stepLiquidate s1 (.setCollPrice 100) = .ok s2 ∧ ExactlyGlobalInv s2 ∧
      stepLiquidate s2 (.liquidateFixed 700) = .ok s3 ∧ ExactlyGlobalInv s3 ∧
      s3.borrowerColl = 0 ∧ s3.fixedPoolBorrowed = 600 ∧ s3.actualBal < s3.floatingAssets ∧
      stepFloatingFixed s3 (.withdraw .alice 500) = .error (.Revert "InsufficientProtocolLiquidity")) := by
  have h1 : stepFloatingFixed witnessExactlyState (.borrowAtMaturity 700) = .ok witnessFixedBorrowed := by
    simp [stepFloatingFixed, collValue, witnessExactlyState, witnessFixedBorrowed, BPS, PRICE_SCALE]
  have h2 : stepLiquidate witnessFixedBorrowed (.setCollPrice 100) = .ok witnessPriceCrash := by
    simp [stepLiquidate, witnessFixedBorrowed, witnessPriceCrash]
  have h3 : stepLiquidate witnessPriceCrash (.liquidateFixed 700) = .ok witnessBadDebt := by
    simp [stepLiquidate, collValue, witnessPriceCrash, witnessBadDebt, witnessFixedBorrowed,
          witnessExactlyState, BPS, PRICE_SCALE, specUsdc]
  have hInv1 := stepFloatingFixed_preserves_inv _ _ _ witnessExactlyState_valid h1
  have hInv2 := stepLiquidate_preserves_inv _ _ _ hInv1 h2
  have hInv3 := stepLiquidate_preserves_inv _ _ _ hInv2 h3
  refine ⟨witnessExactlyState_valid, witnessFixedBorrowed, witnessPriceCrash, witnessBadDebt,
    h1, hInv1, h2, hInv2, h3, hInv3, rfl, rfl, by decide, ?_⟩
  simp [stepFloatingFixed, floatingBackupBorrowed, witnessBadDebt, witnessPriceCrash, witnessFixedBorrowed, witnessExactlyState]

end Evm.Protocols.Exactly
