/-
  Evm/Protocols/UmaOracle/Global.lean — Formal Verification of UMA Optimistic Oracle V3
  Audited Solidity (`/home/pgi/trading/audits/evm-next125/uma/packages/core/contracts/optimistic-oracle-v3/`):
    `implementation/OptimisticOracleV3.sol` (31-85, 138-211, 220-240, 250-298, 329-364, 487-501),
    `interfaces/OptimisticOracleV3Interface.sol` (11-40).
  Composes raw subsystems (`stepLifecycle` + `stepEnv`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.UmaOracle
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

abbrev AccountId := Nat -- `0` = zero address, `1` = UMA Store, `2+` = asserters / disputers
def WAD : Nat := 1_000_000_000_000_000_000                   -- `1e18` (`OptimisticOracleV3.sol:46, 77, 274, 363`)
def NUMERICAL_TRUE : Int := 1_000_000_000_000_000_000        -- `numericalTrue = 1e18` (`OptimisticOracleV3.sol:46`)
def DEFAULT_BURNED_BOND_PCT : Nat := 500_000_000_000_000_000 -- `0.5e18` (`OptimisticOracleV3.sol:62`)

/-- Active assertion slot (`OptimisticOracleV3Interface.sol:20-33`). -/
structure AssertionState where
  asserter : AccountId
  disputer : AccountId
  assertionTime : Nat
  expirationTime : Nat
  bond : Nat
  settled : Bool
  settlementResolution : Bool
  discardOracle : Bool
  claimIsTrue : Bool
  callbackReverts : Bool
  deriving DecidableEq, Repr

def emptyAssertion : AssertionState :=
  { asserter := 0, disputer := 0, assertionTime := 0, expirationTime := 0, bond := 0,
    settled := false, settlementResolution := false, discardOracle := false, claimIsTrue := false, callbackReverts := false }

/-- Global UMA Optimistic Oracle V3 state (`OptimisticOracleV3.sol:34-48`). -/
structure UmaWorld where
  assertion : AssertionState
  escrowBal : Nat
  storeFeeBal : Nat
  paidOutBal : Nat
  totalBondedIn : Nat
  burnedBondPct : Nat
  finalFee : Nat
  blockTimestamp : Nat
  settlementCount : Nat
  dvmResolved : Bool
  dvmPrice : Int
  bondToken : TokenSpec
  deriving DecidableEq, Repr

def getMinimumBond (s : UmaWorld) : Nat := (s.finalFee * WAD) / s.burnedBondPct -- `OptimisticOracleV3.sol:361-364`
def calcOracleFee (burnedBondPct bond : Nat) : Nat := (burnedBondPct * bond) / WAD -- `OptimisticOracleV3.sol:274`
def expectedEscrow (a : AssertionState) : Nat :=
  if a.asserter == 0 || a.settled then 0 else if a.disputer == 0 then a.bond else a.bond * 2
def getAssertionResult (s : UmaWorld) : RuntimeResult Bool := -- `OptimisticOracleV3.sol:329-335`
  let a := s.assertion
  if a.disputer != 0 && a.discardOracle then .ok false
  else if !a.settled then .error (.Revert "Assertion not settled") else .ok a.settlementResolution

inductive LifecycleAction where
  | assertTruth (asserter : AccountId) (liveness bond : Nat) (discardOracle claimIsTrue callbackReverts : Bool)
  | disputeAssertion (disputer : AccountId) | settleAssertion deriving DecidableEq, Repr

inductive EnvAction where
  | advanceTime (dt : Nat) | resolveDvm (price : Int) | setAdminBurnPct (newPct : Nat) deriving DecidableEq, Repr

/-- Raw OOv3 lifecycle transition (`OptimisticOracleV3.sol:138-211, 220-240, 250-287, 487-501`). -/
def stepLifecycle (s : UmaWorld) (act : LifecycleAction) : RuntimeResult UmaWorld :=
  match act with
  | .assertTruth asserter liveness bond discardOracle claimIsTrue callbackReverts =>
      if asserter == 0 then .error (.Revert "Asserter cant be 0")
      else if s.assertion.asserter != 0 then .error (.Revert "Assertion already exists")
      else if bond < getMinimumBond s then .error (.Revert "Bond amount too low")
      else .ok { s with
        assertion := {
          asserter := asserter, disputer := 0, assertionTime := s.blockTimestamp,
          expirationTime := s.blockTimestamp + liveness, bond := bond, settled := false,
          settlementResolution := false, discardOracle := discardOracle, claimIsTrue := claimIsTrue,
          callbackReverts := callbackReverts },
        escrowBal := s.escrowBal + bond, totalBondedIn := s.totalBondedIn + bond }
  | .disputeAssertion disputer =>
      let a := s.assertion
      if disputer == 0 then .error (.Revert "Disputer can't be 0")
      else if a.asserter == 0 then .error (.Revert "Assertion does not exist")
      else if a.disputer != 0 then .error (.Revert "Assertion already disputed")
      else if !(a.expirationTime > s.blockTimestamp) then .error (.Revert "Assertion is expired")
      else if a.callbackReverts then .error (.Revert "CallbackReverted")
      else .ok { s with assertion := { a with disputer := disputer }, escrowBal := s.escrowBal + a.bond, totalBondedIn := s.totalBondedIn + a.bond }
  | .settleAssertion =>
      let a := s.assertion
      if a.asserter == 0 then .error (.Revert "Assertion does not exist")
      else if a.settled then .error (.Revert "Assertion already settled")
      else if a.disputer == 0 then
        if !(a.expirationTime ≤ s.blockTimestamp) then .error (.Revert "Assertion not expired")
        else if a.callbackReverts then .error (.Revert "CallbackReverted")
        else .ok { s with assertion := { a with settled := true, settlementResolution := true }, escrowBal := s.escrowBal - a.bond, paidOutBal := s.paidOutBal + a.bond, settlementCount := s.settlementCount + 1 }
      else
        if !s.dvmResolved then .error (.Revert "Price not resolved")
        else if !a.discardOracle && a.callbackReverts then .error (.Revert "CallbackReverted")
        else
          let oracleFee := calcOracleFee s.burnedBondPct a.bond
          let res := if a.discardOracle then false else (s.dvmPrice == NUMERICAL_TRUE)
          .ok { s with assertion := { a with settled := true, settlementResolution := res }, escrowBal := s.escrowBal - a.bond * 2, storeFeeBal := s.storeFeeBal + oracleFee, paidOutBal := s.paidOutBal + (a.bond * 2 - oracleFee), settlementCount := s.settlementCount + 1 }

/-- Raw environment / DVM / admin transition (`OptimisticOracleV3.sol:72-85, 265, 342-344`). -/
def stepEnv (s : UmaWorld) (act : EnvAction) : RuntimeResult UmaWorld :=
  match act with
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }
  | .resolveDvm price => .ok { s with dvmResolved := true, dvmPrice := price }
  | .setAdminBurnPct newPct =>
      if newPct > WAD then .error (.Revert "Burned bond percentage > 100")
      else if newPct == 0 then .error (.Revert "Burned bond percentage is 0")
      else .ok { s with burnedBondPct := newPct }

def UmaGlobalInv (s : UmaWorld) : Prop :=
  0 < s.burnedBondPct ∧ s.burnedBondPct ≤ WAD ∧ s.escrowBal = expectedEscrow s.assertion ∧
  s.escrowBal + s.storeFeeBal + s.paidOutBal = s.totalBondedIn ∧ s.settlementCount ≤ 1 ∧
  (s.assertion.settled = true ↔ s.settlementCount = 1) ∧
  (s.assertion.settled = true → s.assertion.disputer ≠ 0 ∨ s.assertion.expirationTime ≤ s.blockTimestamp) ∧
  (s.assertion.asserter = 0 → s.assertion.disputer = 0 ∧ s.assertion.settled = false)

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then (Except.error e : RuntimeResult α) else t) = .ok v) : ¬ c ∧ t = .ok v := by
  split at h
  · contradiction
  · exact ⟨‹¬ c›, h⟩

theorem calcOracleFee_le_bond (pct bond : Nat) (hPct : pct ≤ WAD) : calcOracleFee pct bond ≤ bond := by
  unfold calcOracleFee
  have hDiv := Nat.div_le_div_right (c := WAD) (Nat.mul_le_mul_right bond hPct)
  rw [Nat.mul_div_cancel_left bond (by unfold WAD; omega)] at hDiv; exact hDiv

theorem stepLifecycle_preserves_inv (s : UmaWorld) (act : LifecycleAction) (s' : UmaWorld)
    (hInv : UmaGlobalInv s) (hStep : stepLifecycle s act = .ok s') : UmaGlobalInv s' := by
  rcases hInv with ⟨hPctPos, hPctLe, hEsc, hCons, hSetLe, hSetIff, hTimeSet, hEmpty⟩
  cases act with
  | assertTruth asserter liveness bond discardOracle claimIsTrue callbackReverts =>
      simp only [stepLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨hA0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hEx, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hOldA : s.assertion.asserter = 0 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEx; exact hEx
      have hNewA : asserter ≠ 0 := by simp only [beq_iff_eq] at hA0; exact hA0
      have hEscZero : s.escrowBal = 0 := by rw [hEsc]; simp [expectedEscrow, hOldA]
      have hSetZero : s.settlementCount = 0 := by
        by_cases hC : s.settlementCount = 1
        · have := hSetIff.mpr hC; rw [(hEmpty hOldA).2] at this; contradiction
        · omega
      exact ⟨hPctPos, hPctLe, by simp [expectedEscrow, hNewA, hEscZero], by dsimp; omega,
             by dsimp; omega, by simp [hSetZero], fun hF => by simp at hF, fun hAbs => absurd hAbs hNewA⟩
  | disputeAssertion disputer =>
      simp only [stepLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨hD0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hA0, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hOldD, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hExp, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hDNe : disputer ≠ 0 := by simp only [beq_iff_eq] at hD0; exact hD0
      have hANe : s.assertion.asserter ≠ 0 := by simp only [beq_iff_eq] at hA0; exact hA0
      have hOldDEq : s.assertion.disputer = 0 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hOldD; exact hOldD
      have hNotSettled : s.assertion.settled = false := by
        cases hS : s.assertion.settled
        · rfl
        · rcases hTimeSet hS with hD | hLe
          · exact absurd hOldDEq hD
          · simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hExp; omega
      exact ⟨hPctPos, hPctLe, by simp [expectedEscrow, hANe, hDNe, hNotSettled] at hEsc ⊢; simp [hOldDEq] at hEsc; omega,
             by dsimp; omega, hSetLe, by dsimp; simpa [hNotSettled] using hSetIff,
             fun hS => by simp [hNotSettled] at hS, fun hAbs => absurd hAbs hANe⟩
  | settleAssertion =>
      simp only [stepLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨hA0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNotSet, hStep⟩
      have hANe : s.assertion.asserter ≠ 0 := by simp only [beq_iff_eq] at hA0; exact hA0
      have hSetFalse : s.assertion.settled = false := by cases hS : s.assertion.settled <;> simp_all
      have hSetZero : s.settlementCount = 0 := by
        by_cases hC : s.settlementCount = 1
        · have := hSetIff.mpr hC; rw [hSetFalse] at this; contradiction
        · omega
      split at hStep
      · rename_i hD0; have hDEq : s.assertion.disputer = 0 := by simp only [beq_iff_eq] at hD0; exact hD0
        rcases ite_err_eq_ok hStep with ⟨hExp, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq
        have hExpLe : s.assertion.expirationTime ≤ s.blockTimestamp := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hExp; exact hExp
        have hEscEq : s.escrowBal = s.assertion.bond := by rw [hEsc]; simp [expectedEscrow, hANe, hSetFalse, hDEq]
        exact ⟨hPctPos, hPctLe, by simp [expectedEscrow, hEscEq], by dsimp; omega, by dsimp; omega,
               by simp [hSetZero], fun _ => Or.inr hExpLe, fun hAbs => absurd hAbs hANe⟩
      · rename_i hDNeB; have hDNe : s.assertion.disputer ≠ 0 := by simp only [beq_iff_eq] at hDNeB; exact hDNeB
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq
        have hEscEq : s.escrowBal = s.assertion.bond * 2 := by rw [hEsc]; simp [expectedEscrow, hANe, hSetFalse, hDNe]
        have hFeeLe := calcOracleFee_le_bond s.burnedBondPct s.assertion.bond hPctLe
        exact ⟨hPctPos, hPctLe, by simp [expectedEscrow, hEscEq], by dsimp; omega, by dsimp; omega,
               by simp [hSetZero], fun _ => Or.inl hDNe, fun hAbs => absurd hAbs hANe⟩

theorem stepEnv_preserves_inv (s : UmaWorld) (act : EnvAction) (s' : UmaWorld)
    (hInv : UmaGlobalInv s) (hStep : stepEnv s act = .ok s') : UmaGlobalInv s' := by
  rcases hInv with ⟨hPctPos, hPctLe, hEsc, hCons, hSetLe, hSetIff, hTimeSet, hEmpty⟩
  cases act with
  | advanceTime dt =>
      simp only [stepEnv] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hPctPos, hPctLe, hEsc, hCons, hSetLe, hSetIff,
             fun hS => (hTimeSet hS).elim Or.inl (fun hLe => Or.inr (by dsimp; omega)), hEmpty⟩
  | resolveDvm price =>
      simp only [stepEnv] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hPctPos, hPctLe, hEsc, hCons, hSetLe, hSetIff, hTimeSet, hEmpty⟩
  | setAdminBurnPct newPct =>
      simp only [stepEnv] at hStep
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNe0, hStep⟩
      injection hStep with hEq; subst hEq
      have hNe : newPct ≠ 0 := by simp only [beq_iff_eq] at hNe0; exact hNe0
      exact ⟨by dsimp; omega, by dsimp; omega, hEsc, hCons, hSetLe, hSetIff, hTimeSet, hEmpty⟩

/-- **Theorem 1 (Wrapper-Free Composed Inductive Invariant — Bond Solvency & Single Settlement)**: -/
theorem uma_escrow_solvency_and_single_settlement_inductive (init : UmaWorld → Prop)
    (hInit : ∀ s, init s → UmaGlobalInv s) :
    ∀ s, Reachable (compose2 init stepLifecycle stepEnv) s → UmaGlobalInv s :=
  compose2_inductive_invariant init UmaGlobalInv stepLifecycle stepEnv hInit stepLifecycle_preserves_inv stepEnv_preserves_inv

def witnessUmaInit : UmaWorld :=
  { assertion := emptyAssertion, escrowBal := 0, storeFeeBal := 0, paidOutBal := 0, totalBondedIn := 0,
    burnedBondPct := DEFAULT_BURNED_BOND_PCT, finalFee := 500_000_000, blockTimestamp := 1000,
    dvmResolved := false, dvmPrice := 0, settlementCount := 0, bondToken := specUsdc }

/-- **Theorem 2 (Machine-Checked Real Seams — Law I Undisputed False Claim & Callback Revert DoS)**: -/
theorem counterexample_uma_optimistic_liveness_and_callback_dos_seam :
    ∃ sFalse sExp sSettled sCb sCbExp,
      UmaGlobalInv witnessUmaInit ∧
      stepLifecycle witnessUmaInit (.assertTruth 2 7200 1_000_000_000 false false false) = .ok sFalse ∧
      stepEnv sFalse (.advanceTime 7200) = .ok sExp ∧ stepLifecycle sExp .settleAssertion = .ok sSettled ∧
      sSettled.assertion.claimIsTrue = false ∧ getAssertionResult sSettled = .ok true ∧
      sSettled.paidOutBal = 1_000_000_000 ∧
      stepLifecycle witnessUmaInit (.assertTruth 2 7200 1_000_000_000 false false true) = .ok sCb ∧
      stepLifecycle sCb (.disputeAssertion 3) = .error (.Revert "CallbackReverted") ∧
      stepEnv sCb (.advanceTime 7200) = .ok sCbExp ∧
      stepLifecycle sCbExp .settleAssertion = .error (.Revert "CallbackReverted") ∧
      sCbExp.escrowBal = 1_000_000_000 := by
  let aF : AssertionState :=
    { asserter := 2, disputer := 0, assertionTime := 1000, expirationTime := 8200, bond := 1_000_000_000,
      settled := false, settlementResolution := false, discardOracle := false, claimIsTrue := false, callbackReverts := false }
  let aC : AssertionState := { aF with callbackReverts := true }
  refine ⟨
    { witnessUmaInit with assertion := aF, escrowBal := 1_000_000_000, totalBondedIn := 1_000_000_000 },
    { witnessUmaInit with assertion := aF, escrowBal := 1_000_000_000, totalBondedIn := 1_000_000_000, blockTimestamp := 8200 },
    { witnessUmaInit with
        assertion := { aF with settled := true, settlementResolution := true },
        escrowBal := 0, paidOutBal := 1_000_000_000, totalBondedIn := 1_000_000_000, blockTimestamp := 8200, settlementCount := 1 },
    { witnessUmaInit with assertion := aC, escrowBal := 1_000_000_000, totalBondedIn := 1_000_000_000 },
    { witnessUmaInit with assertion := aC, escrowBal := 1_000_000_000, totalBondedIn := 1_000_000_000, blockTimestamp := 8200 },
    ⟨by dsimp [witnessUmaInit, DEFAULT_BURNED_BOND_PCT]; omega, by dsimp [witnessUmaInit, DEFAULT_BURNED_BOND_PCT, WAD]; omega,
     rfl, rfl, by decide, by decide, by decide, by decide⟩,
    by simp [stepLifecycle, getMinimumBond, witnessUmaInit, WAD, DEFAULT_BURNED_BOND_PCT, emptyAssertion, aF], rfl,
    by simp [stepLifecycle, witnessUmaInit, aF], rfl, rfl, rfl,
    by simp [stepLifecycle, getMinimumBond, witnessUmaInit, WAD, DEFAULT_BURNED_BOND_PCT, emptyAssertion, aC, aF],
    by simp [stepLifecycle, witnessUmaInit, aC, aF], rfl, by simp [stepLifecycle, aC, aF], rfl⟩

end Evm.Protocols.UmaOracle
