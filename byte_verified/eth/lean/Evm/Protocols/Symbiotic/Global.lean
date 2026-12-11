/-
  Evm/Protocols/Symbiotic/Global.lean — Formal Verification of Symbiotic (`core`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next45/symbiotic/src/contracts/`):
    - `vault/Vault.sol`          (lines 39-42, 75-134, 160-170, 193-241, 338-377)
    - `vault/VaultStorage.sol`   (lines 45-108, 135-157)
    - `libraries/ERC4626Math.sol`(lines 21-88, `_decimalsOffset() = 0`)
    - `slasher/Slasher.sol`      (lines 21-61)
    - `slasher/BaseSlasher.sol`  (lines 88-115, 157-159)
    - `slasher/VetoSlasher.sol`  (lines 66-174)

  Composes raw vault deposit/withdraw/claim actions (`stepStake`) and slasher/epoch actions
  (`stepSlash`) via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Symbiotic

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive SymbioticAccount where | alice | bob | attacker | mellowLrt deriving DecidableEq, Repr, Inhabited

def SymbioticAccount.toAddr : SymbioticAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .mellowLrt => addr 0x3E110

def WAD : Nat := 10 ^ 18

/-- Global Symbiotic Vault + Slasher state (`VaultStorage.sol:45-90`, `Vault.sol:39-42`). -/
structure SymbioticWorld where
  activeStake         : Nat
  activeShares        : Nat
  withdrawalsStake    : Nat
  actualCollateralBal : Nat
  currentEpoch        : Nat
  epochDuration       : Nat
  userActiveShares    : SymbioticAccount → Nat
  collateral          : TokenSpec

def updNat (f : SymbioticAccount → Nat) (a : SymbioticAccount) (v : Nat) : SymbioticAccount → Nat :=
  fun x => if x == a then v else f x

def sumAccts (f : SymbioticAccount → Nat) : Nat := f .alice + f .bob + f .attacker + f .mellowLrt

/-! ### Verbatim Symbiotic Math (`libraries/ERC4626Math.sol:21-88`, `_decimalsOffset() = 0`) -/
def previewDeposit (assets totalShares totalAssets : Nat) : Nat := (assets * (totalShares + 1)) / (totalAssets + 1)
def previewWithdraw (assets totalShares totalAssets : Nat) : Nat := (assets * (totalShares + 1) + totalAssets) / (totalAssets + 1)
def previewRedeem (shares totalAssets totalShares : Nat) : Nat := (shares * (totalAssets + 1)) / (totalShares + 1)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive StakeAction where
  | deposit (staker : SymbioticAccount) (amount : Nat)
  | withdraw (staker : SymbioticAccount) (amount : Nat)
  | claim (claimer : SymbioticAccount) (epoch : Nat) (amount : Nat) deriving DecidableEq, Repr

inductive SlashAction where
  | onSlash (amount : Nat) (captureEpoch : Nat) | advanceEpoch (delta : Nat) deriving DecidableEq, Repr

/-- Vault deposit / withdraw / claim transitions (`Vault.sol:75-134, 160-170, 338-377`). -/
def stepStake (s : SymbioticWorld) (act : StakeAction) : RuntimeResult SymbioticWorld :=
  match act with
  | .deposit staker amount => -- `Vault.sol:75-111` (balance-diff accounts for collateral delivery)
      let depositedAmount := deliveredAmount s.collateral amount
      if depositedAmount == 0 then .error (.Revert "InsufficientDeposit")
      else
        let mintedShares := previewDeposit depositedAmount s.activeShares s.activeStake
        .ok { s with
          actualCollateralBal := s.actualCollateralBal + depositedAmount
          activeStake         := s.activeStake + depositedAmount
          activeShares        := s.activeShares + mintedShares
          userActiveShares    := updNat s.userActiveShares staker (s.userActiveShares staker + mintedShares) }
  | .withdraw staker amount => -- `Vault.sol:114-134, 338-358`
      if amount == 0 then .error (.Revert "InsufficientWithdrawal")
      else
        let burnedShares := previewWithdraw amount s.activeShares s.activeStake
        if burnedShares > s.userActiveShares staker then .error (.Revert "TooMuchWithdraw")
        else if amount > s.activeStake then .error (.Revert "ArithmeticUnderflow")
        else .ok { s with
          userActiveShares := updNat s.userActiveShares staker (s.userActiveShares staker - burnedShares)
          activeShares     := s.activeShares - burnedShares
          activeStake      := s.activeStake - amount
          withdrawalsStake := s.withdrawalsStake + amount }
  | .claim _claimer epoch amount => -- `Vault.sol:160-170, 361-377`
      if epoch ≥ s.currentEpoch then .error (.Revert "InvalidEpoch")
      else if amount == 0 then .error (.Revert "InsufficientClaim")
      else if amount > s.withdrawalsStake then .error (.Revert "ExceedsWithdrawalsStake")
      else .ok { s with
        withdrawalsStake    := s.withdrawalsStake - amount
        actualCollateralBal := s.actualCollateralBal - amount }

/-- Slasher & epoch transitions (`Slasher.sol:21-61`, `Vault.sol:193-241`, `VaultStorage.sol:106-108`). -/
def stepSlash (s : SymbioticWorld) (act : SlashAction) : RuntimeResult SymbioticWorld :=
  match act with
  | .onSlash amount captureEpoch => -- `Vault.sol:193-241`
      if (s.currentEpoch > 0 && captureEpoch < s.currentEpoch - 1) || captureEpoch > s.currentEpoch then
        .error (.Revert "InvalidCaptureEpoch")
      else
        let slashableStake := s.activeStake + s.withdrawalsStake
        let slashedAmount  := min amount slashableStake
        if slashedAmount == 0 then .ok s
        else
          let activeSlashed      := (slashedAmount * s.activeStake) / slashableStake
          let withdrawalsSlashed := slashedAmount - activeSlashed
          .ok { s with
            activeStake         := s.activeStake - activeSlashed
            withdrawalsStake    := s.withdrawalsStake - withdrawalsSlashed
            actualCollateralBal := s.actualCollateralBal - slashedAmount }
  | .advanceEpoch delta => .ok { s with currentEpoch := s.currentEpoch + delta }

/-! ### Global Invariant & Wrapper-Free Composition -/
def SymbioticGlobalInv (s : SymbioticWorld) : Prop :=
  isSafeErc20 s.collateral ∧ s.actualCollateralBal ≥ s.activeStake + s.withdrawalsStake ∧
  sumAccts s.userActiveShares ≤ s.activeShares ∧ s.epochDuration > 0

def symbioticSystem (init : SymbioticWorld → Prop) : EvmSystem SymbioticWorld (Action2 StakeAction SlashAction) :=
  compose2 init stepStake stepSlash

/-! ### Pure Lean 4 Arithmetic & Conservation Lemmas -/
private theorem sum_upd_add (f : SymbioticAccount → Nat) (a : SymbioticAccount) (d : Nat) :
    sumAccts (updNat f a (f a + d)) = sumAccts f + d := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem sum_upd_sub (f : SymbioticAccount → Nat) (a : SymbioticAccount) (d : Nat) (h : d ≤ f a) :
    sumAccts (updNat f a (f a - d)) + d = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem acct_le_sum (f : SymbioticAccount → Nat) (a : SymbioticAccount) :
    f a ≤ sumAccts f := by cases a <;> simp [sumAccts] <;> omega

private theorem slash_split_bounds (A W S : Nat) (hS : S ≤ A + W) (hPos : A + W > 0) :
    (S * A) / (A + W) ≤ A ∧ (S * A) / (A + W) ≤ S ∧ S - (S * A) / (A + W) ≤ W := by
  have hActLeA : (S * A) / (A + W) ≤ A := by
    have h2 := Nat.div_le_div_right (c := A + W) (Nat.mul_le_mul_right A hS)
    rwa [Nat.mul_div_cancel_left A hPos] at h2
  have hActLeS : (S * A) / (A + W) ≤ S := by
    have h2 := Nat.div_le_div_right (c := A + W) (Nat.mul_le_mul_left S (by omega : A ≤ A + W))
    rwa [Nat.mul_div_cancel S hPos] at h2
  have hRemLeW : S - (S * A) / (A + W) ≤ W := by
    by_cases hSW : S ≤ W
    · exact Nat.le_trans (Nat.sub_le _ _) hSW
    · have hMul : (S - W) * (A + W) ≤ S * A := by
        have h1 : (S - W) * (A + W) + W * (A + W) = S * (A + W) := by
          rw [← Nat.add_mul]; congr 1; omega
        have h2 : S * (A + W) = S * A + S * W := Nat.mul_add S A W
        have h3 : S * W ≤ W * (A + W) := by
          rw [Nat.mul_comm W (A + W)]; exact Nat.mul_le_mul_right W hS
        omega
      have hDiv : S - W ≤ (S * A) / (A + W) := (Nat.le_div_iff_mul_le hPos).2 hMul
      omega
  exact ⟨hActLeA, hActLeS, hRemLeW⟩

theorem stepStake_preserves_inv (s : SymbioticWorld) (act : StakeAction) (s' : SymbioticWorld)
    (hInv : SymbioticGlobalInv s) (hStep : stepStake s act = .ok s') : SymbioticGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hSum, hDur⟩
  cases act with
  | deposit staker amount =>
      simp only [stepStake] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userActiveShares staker
        (previewDeposit (deliveredAmount s.collateral amount) s.activeShares s.activeStake)
      exact ⟨hSafe, by dsimp; omega, by dsimp; omega, hDur⟩
  | withdraw staker amount =>
      simp only [stepStake] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hShLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAmtLe, hStep⟩; injection hStep with hEq; subst hEq
      have hBurnLeUser : previewWithdraw amount s.activeShares s.activeStake ≤ s.userActiveShares staker := by omega
      have hUserLeSum := acct_le_sum s.userActiveShares staker
      have hSub := sum_upd_sub s.userActiveShares staker
        (previewWithdraw amount s.activeShares s.activeStake) hBurnLeUser
      exact ⟨hSafe, by dsimp; omega, by dsimp; omega, hDur⟩
  | claim claimer epoch amount =>
      simp only [stepStake] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hWLe, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hSafe, by dsimp; omega, hSum, hDur⟩

theorem stepSlash_preserves_inv (s : SymbioticWorld) (act : SlashAction) (s' : SymbioticWorld)
    (hInv : SymbioticGlobalInv s) (hStep : stepSlash s act = .ok s') : SymbioticGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hSum, hDur⟩
  cases act with
  | onSlash amount captureEpoch =>
      simp only [stepSlash] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      split at hStep
      · injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hSum, hDur⟩
      · rename_i hNz; injection hStep with hEq; subst hEq
        have hMinPos : min amount (s.activeStake + s.withdrawalsStake) > 0 := by
          simp only [beq_iff_eq] at hNz; omega
        have hBounds := slash_split_bounds s.activeStake s.withdrawalsStake
          (min amount (s.activeStake + s.withdrawalsStake)) (Nat.min_le_right _ _) (by omega)
        exact ⟨hSafe, by dsimp; omega, hSum, hDur⟩
  | advanceEpoch delta =>
      simp only [stepSlash] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSafe, hSolv, hSum, hDur⟩

/-- **Symbiotic Vault Collateral Solvency Theorem**:
    Under `isSafeErc20 collateral`, `actualCollateralBal ≥ activeStake + withdrawalsStake`
    holds inductively across all arbitrary interleavings of `stepStake` and `stepSlash`. -/
theorem symbiotic_solvency_inductive (init : SymbioticWorld → Prop)
    (hInit : ∀ s, init s → SymbioticGlobalInv s) :
    ∀ s, Reachable (symbioticSystem init) s → SymbioticGlobalInv s :=
  compose2_inductive_invariant init SymbioticGlobalInv stepStake stepSlash
    hInit stepStake_preserves_inv stepSlash_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Real Symbiotic Slashing Seam) -/

def witnessSymbioticState : SymbioticWorld := {
  activeStake := 100 * WAD, activeShares := 100 * WAD, withdrawalsStake := 0
  actualCollateralBal := 100 * WAD, currentEpoch := 5, epochDuration := 604800
  userActiveShares := fun a => if a == .mellowLrt then 60 * WAD else if a == .alice then 40 * WAD else 0
  collateral := Evm.Protocols.TokenRisk.specWstEth }

theorem witnessSymbioticState_valid : SymbioticGlobalInv witnessSymbioticState :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide⟩

/-- **Counterexample — `Vault.onSlash` Slashes Both Active AND Queued-Withdrawal Epochs**
    (`Vault.sol:206-234, 347-356, 362-364`):
    Even after `mellowLrt` calls `Vault.withdraw` (moving `50 WAD` into `withdrawals[currentEpoch + 1]`),
    it cannot `claim` until `epoch < currentEpoch` (`InvalidEpoch`). A 20% `onSlash` in epoch 5
    burns collateral proportionally across BOTH `activeStake` (`50 → 40 WAD`) and `withdrawalsStake`
    (`50 → 40 WAD`), cascading directly into Mellow LRT vaults despite `SymbioticGlobalInv` holding. -/
theorem counterexample_symbiotic_slashing_hits_queued_withdrawals :
    ∃ s1 s2,
      stepStake witnessSymbioticState (.withdraw .mellowLrt (50 * WAD)) = .ok s1 ∧
      stepStake s1 (.claim .mellowLrt 6 (50 * WAD)) = .error (.Revert "InvalidEpoch") ∧
      stepSlash s1 (.onSlash (20 * WAD) 5) = .ok s2 ∧
      SymbioticGlobalInv s2 ∧
      s2.activeStake < s1.activeStake ∧
      s2.withdrawalsStake < s1.withdrawalsStake := by
  let burned := previewWithdraw (50 * WAD) (100 * WAD) (100 * WAD)
  let s1 : SymbioticWorld := { witnessSymbioticState with
    userActiveShares := updNat witnessSymbioticState.userActiveShares .mellowLrt (60 * WAD - burned)
    activeShares := 100 * WAD - burned, activeStake := 50 * WAD, withdrawalsStake := 50 * WAD }
  let s2 : SymbioticWorld := { s1 with
    activeStake := 40 * WAD, withdrawalsStake := 40 * WAD, actualCollateralBal := 80 * WAD }
  refine ⟨s1, s2, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · have hNe : (50 * WAD == 0) = false := by decide
    have hGt1 : ¬(burned > 60 * WAD) := by decide
    have hGt2 : ¬(50 * WAD > 100 * WAD) := by decide
    simp only [stepStake, witnessSymbioticState, s1, burned, hNe, hGt1, hGt2,
               beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    rfl
  · simp only [stepStake, s1, witnessSymbioticState, show 6 ≥ 5 by decide, ↓reduceIte]
  · have hMin  : min (20 * WAD) (50 * WAD + 50 * WAD) = 20 * WAD := by decide
    have hNz   : (20 * WAD == 0) = false := by decide
    have hAct  : (20 * WAD * (50 * WAD)) / (50 * WAD + 50 * WAD) = 10 * WAD := by decide
    have hSub1 : 50 * WAD - 10 * WAD = 40 * WAD := by decide
    have hSub2 : 20 * WAD - 10 * WAD = 10 * WAD := by decide
    have hSub3 : 100 * WAD - 20 * WAD = 80 * WAD := by decide
    simp only [stepSlash, s1, s2, witnessSymbioticState, hMin, hNz, hAct, hSub1, hSub2, hSub3,
               ↓reduceIte, Bool.false_eq_true]
    rfl
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide⟩

end Evm.Protocols.Symbiotic
