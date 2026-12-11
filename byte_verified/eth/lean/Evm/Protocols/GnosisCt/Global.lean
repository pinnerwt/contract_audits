/-
  Evm/Protocols/GnosisCt/Global.lean — Formal Verification of Gnosis Conditional Tokens
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/gnosis-ct/contracts/`):
    `ConditionalTokens.sol` (57-97, 105-163, 165-216, 218-255),
    `CTHelpers.sol` (10-12, 392-431), `ERC1155/ERC1155.sol` (46-49, 108-130).
  Composes raw subsystems (`stepPosition` + `stepOracle`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.GnosisCt
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive CtAccount | alice | bob | oracle deriving DecidableEq, Repr
structure Balances where
  alice : Nat := 0
  bob : Nat := 0
  oracle : Nat := 0
  deriving DecidableEq, Repr
def getBal (b : Balances) : CtAccount → Nat | .alice => b.alice | .bob => b.bob | .oracle => b.oracle
def setBal (b : Balances) (a : CtAccount) (v : Nat) : Balances :=
  match a with | .alice => { b with alice := v } | .bob => { b with bob := v } | .oracle => { b with oracle := v }
def sumBal (b : Balances) : Nat := b.alice + b.bob + b.oracle
/-- Adversarial multi-account state for a binary ConditionalTokens market (`ConditionalTokens.sol:57-59`). -/
structure CtWorld where
  prepared : Bool
  oracleAddr : CtAccount
  numYes : Nat
  numNo : Nat
  payoutDen : Nat
  escrowBal : Nat
  colBal : Balances
  yesBal : Balances
  noBal : Balances
  collateralToken : TokenSpec
  deriving DecidableEq, Repr
def yesSupply (s : CtWorld) : Nat := sumBal s.yesBal
def noSupply  (s : CtWorld) : Nat := sumBal s.noBal
inductive PositionAction where
  | splitPosition (caller : CtAccount) (amount : Nat)
  | mergePositions (caller : CtAccount) (amount : Nat)
  | redeemPositions (caller : CtAccount) (redeemYes redeemNo : Bool)
  | transferOutcome (isYes : Bool) (fromAcc toAcc : CtAccount) (amount : Nat)
  deriving DecidableEq, Repr
inductive OracleAction where
  | prepareCondition (orc : CtAccount)
  | reportPayouts (caller : CtAccount) (numYes numNo : Nat)
  deriving DecidableEq, Repr

/-- Raw position lifecycle (`ConditionalTokens.sol:105-255`, `ERC1155.sol:108-130`). -/
def stepPosition (s : CtWorld) (act : PositionAction) : RuntimeResult CtWorld :=
  match act with
  | .splitPosition caller amount =>
      if !s.prepared then .error (.Revert "condition not prepared yet")
      else if getBal s.colBal caller < amount then .error (.Revert "could not receive collateral tokens")
      else let d := deliveredAmount s.collateralToken amount
        .ok { s with escrowBal := s.escrowBal + d, colBal := setBal s.colBal caller (getBal s.colBal caller - amount),
                     yesBal := setBal s.yesBal caller (getBal s.yesBal caller + amount), noBal := setBal s.noBal caller (getBal s.noBal caller + amount) }
  | .mergePositions caller amount =>
      if !s.prepared then .error (.Revert "condition not prepared yet")
      else if getBal s.yesBal caller < amount || getBal s.noBal caller < amount then .error (.Revert "ERC1155: burn exceeds balance")
      else if s.escrowBal < amount then .error (.Revert "could not send collateral tokens")
      else let d := deliveredAmount s.collateralToken amount
        .ok { s with escrowBal := s.escrowBal - amount, colBal := setBal s.colBal caller (getBal s.colBal caller + d),
                     yesBal := setBal s.yesBal caller (getBal s.yesBal caller - amount), noBal := setBal s.noBal caller (getBal s.noBal caller - amount) }
  | .redeemPositions caller redeemYes redeemNo =>
      if s.payoutDen == 0 then .error (.Revert "result for condition not received yet")
      else if !s.prepared then .error (.Revert "condition not prepared yet")
      else
        let y := if redeemYes then getBal s.yesBal caller else 0; let n := if redeemNo then getBal s.noBal caller else 0
        let p := (y * s.numYes) / s.payoutDen + (n * s.numNo) / s.payoutDen
        if s.escrowBal < p then .error (.Revert "could not transfer payout to message sender")
        else let d := deliveredAmount s.collateralToken p
          .ok { s with escrowBal := s.escrowBal - p, colBal := setBal s.colBal caller (getBal s.colBal caller + d),
                       yesBal := setBal s.yesBal caller (getBal s.yesBal caller - y), noBal := setBal s.noBal caller (getBal s.noBal caller - n) }
  | .transferOutcome isYes fromAcc toAcc amount =>
      if isYes then
        if getBal s.yesBal fromAcc < amount then .error (.Revert "ERC1155: transfer exceeds balance")
        else let b1 := setBal s.yesBal fromAcc (getBal s.yesBal fromAcc - amount); .ok { s with yesBal := setBal b1 toAcc (getBal b1 toAcc + amount) }
      else
        if getBal s.noBal fromAcc < amount then .error (.Revert "ERC1155: transfer exceeds balance")
        else let b1 := setBal s.noBal fromAcc (getBal s.noBal fromAcc - amount); .ok { s with noBal := setBal b1 toAcc (getBal b1 toAcc + amount) }

/-- Raw oracle & condition lifecycle (`ConditionalTokens.sol:65-97`). -/
def stepOracle (s : CtWorld) (act : OracleAction) : RuntimeResult CtWorld :=
  match act with
  | .prepareCondition orc =>
      if s.prepared then .error (.Revert "condition already prepared")
      else .ok { s with prepared := true, oracleAddr := orc, numYes := 0, numNo := 0, payoutDen := 0 }
  | .reportPayouts caller numYes numNo =>
      if !s.prepared then .error (.Revert "condition not prepared or found")
      else if caller != s.oracleAddr then .error (.Revert "condition not prepared or found")
      else if s.payoutDen != 0 then .error (.Revert "payout denominator already set")
      else if numYes + numNo == 0 then .error (.Revert "payout is all zeroes")
      else .ok { s with numYes := numYes, numNo := numNo, payoutDen := numYes + numNo }

/-- Unified collateral escrow & payout solvency invariant under safe ERC-20 collateral. -/
def GnosisCtGlobalInv (s : CtWorld) : Prop :=
  isSafeErc20 s.collateralToken ∧
  (s.prepared = false → s.escrowBal = 0 ∧ yesSupply s = 0 ∧ noSupply s = 0 ∧ s.payoutDen = 0) ∧
  (s.payoutDen = 0 → max (yesSupply s) (noSupply s) ≤ s.escrowBal) ∧
  (s.payoutDen > 0 → s.payoutDen = s.numYes + s.numNo ∧ yesSupply s * s.numYes + noSupply s * s.numNo ≤ s.escrowBal * s.payoutDen)

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then (Except.error e : RuntimeResult α) else t) = .ok v) : ¬ c ∧ t = .ok v := by
  split at h
  · contradiction
  · exact ⟨‹¬ c›, h⟩

private theorem sumBal_set_add (b : Balances) (a : CtAccount) (d : Nat) :
    sumBal (setBal b a (getBal b a + d)) = sumBal b + d := by cases a <;> simp [sumBal, setBal, getBal] <;> omega
private theorem sumBal_set_sub (b : Balances) (a : CtAccount) (d : Nat) (h : d ≤ getBal b a) :
    sumBal (setBal b a (getBal b a - d)) = sumBal b - d := by cases a <;> simp [sumBal, setBal, getBal] at h ⊢ <;> omega
private theorem sumBal_transfer (b : Balances) (a c : CtAccount) (d : Nat) (h : d ≤ getBal b a) :
    sumBal (setBal (setBal b a (getBal b a - d)) c (getBal (setBal b a (getBal b a - d)) c + d)) = sumBal b := by
  cases a <;> cases c <;> simp [sumBal, setBal, getBal] at h ⊢ <;> omega
private theorem getBal_le_sumBal (b : Balances) (a : CtAccount) : getBal b a ≤ sumBal b := by cases a <;> simp [sumBal, getBal] <;> omega
private theorem div_mul_le_self (a b : Nat) : (a / b) * b ≤ a := by have h := Nat.div_add_mod a b; rw [Nat.mul_comm] at h; omega

theorem stepPosition_preserves_inv (s : CtWorld) (act : PositionAction) (s' : CtWorld)
    (hInv : GnosisCtGlobalInv s) (hStep : stepPosition s act = .ok s') : GnosisCtGlobalInv s' := by
  rcases hInv with ⟨hSafe, hUnprep, hPre, hPost⟩
  cases act with
  | splitPosition caller amount =>
      simp only [stepPosition] at hStep; rcases ite_err_eq_ok hStep with ⟨hPrep, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.collateralToken amount hSafe
      have hPrepT : s.prepared = true := by cases hp : s.prepared <;> simp_all
      refine ⟨hSafe, fun hF => by simp [hPrepT] at hF, fun hD0 => ?_, fun hDPos => ?_⟩
      · have hM := hPre hD0; dsimp only [yesSupply, noSupply] at hM ⊢; rw [sumBal_set_add, sumBal_set_add, hDel]; omega
      · rcases hPost hDPos with ⟨hDen, hSolv⟩; refine ⟨hDen, ?_⟩
        dsimp only [yesSupply, noSupply] at hSolv ⊢; rw [sumBal_set_add, sumBal_set_add, hDel]
        have h1 := Nat.add_mul (sumBal s.yesBal) amount s.numYes; have h2 := Nat.add_mul (sumBal s.noBal) amount s.numNo
        have h3 := Nat.add_mul s.escrowBal amount s.payoutDen; have h4 : amount * s.payoutDen = amount * s.numYes + amount * s.numNo := by rw [hDen, Nat.mul_add]
        omega
  | mergePositions caller amount =>
      simp only [stepPosition] at hStep; rcases ite_err_eq_ok hStep with ⟨hPrep, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩; injection hStep with hEq; subst hEq
      have hPrepT : s.prepared = true := by cases hp : s.prepared <;> simp_all
      have hYLe : amount ≤ getBal s.yesBal caller := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBal; omega
      have hNLe : amount ≤ getBal s.noBal  caller := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBal; omega
      have hYSum := Nat.le_trans hYLe (getBal_le_sumBal s.yesBal caller); have hNSum := Nat.le_trans hNLe (getBal_le_sumBal s.noBal caller)
      refine ⟨hSafe, fun hF => by simp [hPrepT] at hF, fun hD0 => ?_, fun hDPos => ?_⟩
      · have hM := hPre hD0; dsimp only [yesSupply, noSupply] at hM ⊢; rw [sumBal_set_sub _ _ _ hYLe, sumBal_set_sub _ _ _ hNLe]; omega
      · rcases hPost hDPos with ⟨hDen, hSolv⟩; refine ⟨hDen, ?_⟩
        dsimp only [yesSupply, noSupply] at hSolv ⊢; rw [sumBal_set_sub _ _ _ hYLe, sumBal_set_sub _ _ _ hNLe]
        have h1 := Nat.sub_mul (sumBal s.yesBal) amount s.numYes; have h2 := Nat.sub_mul (sumBal s.noBal) amount s.numNo
        have h3 := Nat.sub_mul s.escrowBal amount s.payoutDen; have h4 : amount * s.payoutDen = amount * s.numYes + amount * s.numNo := by rw [hDen, Nat.mul_add]
        have h5 := Nat.mul_le_mul_right s.numYes hYSum; have h6 := Nat.mul_le_mul_right s.numNo hNSum
        have h7 : amount * s.payoutDen ≤ s.escrowBal * s.payoutDen := Nat.mul_le_mul_right _ (by omega); omega
  | redeemPositions caller redeemYes redeemNo =>
      simp only [stepPosition] at hStep; rcases ite_err_eq_ok hStep with ⟨hDen0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPrep, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩; injection hStep with hEq; subst hEq
      have hPrepT : s.prepared = true := by cases hp : s.prepared <;> simp_all
      have hDPos : s.payoutDen > 0 := by simp only [beq_iff_eq] at hDen0; omega
      rcases hPost hDPos with ⟨hDen, hSolv⟩
      let y := if redeemYes then getBal s.yesBal caller else 0; let n := if redeemNo then getBal s.noBal caller else 0
      have hYLe : y ≤ getBal s.yesBal caller := by dsimp [y]; split <;> omega
      have hNLe : n ≤ getBal s.noBal  caller := by dsimp [n]; split <;> omega
      have hYSum := Nat.le_trans hYLe (getBal_le_sumBal s.yesBal caller); have hNSum := Nat.le_trans hNLe (getBal_le_sumBal s.noBal caller)
      refine ⟨hSafe, fun hF => by simp [hPrepT] at hF, fun hD0 => by dsimp only at hD0; omega, fun _ => ⟨hDen, ?_⟩⟩
      dsimp only [yesSupply, noSupply] at hSolv ⊢
      change (sumBal (setBal s.yesBal caller (getBal s.yesBal caller - y))) * s.numYes +
        (sumBal (setBal s.noBal caller (getBal s.noBal caller - n))) * s.numNo ≤
        (s.escrowBal - ((y * s.numYes) / s.payoutDen + (n * s.numNo) / s.payoutDen)) * s.payoutDen
      rw [sumBal_set_sub _ _ _ hYLe, sumBal_set_sub _ _ _ hNLe]
      have h1 := Nat.sub_mul (sumBal s.yesBal) y s.numYes; have h2 := Nat.sub_mul (sumBal s.noBal) n s.numNo
      have h3 := Nat.sub_mul s.escrowBal ((y * s.numYes) / s.payoutDen + (n * s.numNo) / s.payoutDen) s.payoutDen
      have h4 := Nat.add_mul ((y * s.numYes) / s.payoutDen) ((n * s.numNo) / s.payoutDen) s.payoutDen
      have h5 := div_mul_le_self (y * s.numYes) s.payoutDen; have h6 := div_mul_le_self (n * s.numNo) s.payoutDen
      have h7 := Nat.mul_le_mul_right s.numYes hYSum; have h8 := Nat.mul_le_mul_right s.numNo hNSum
      have h9 : ((y * s.numYes) / s.payoutDen + (n * s.numNo) / s.payoutDen) * s.payoutDen ≤ s.escrowBal * s.payoutDen :=
        Nat.mul_le_mul_right _ (by dsimp [y, n] at hEsc ⊢; omega)
      omega
  | transferOutcome isYes fromAcc toAcc amount =>
      simp only [stepPosition] at hStep
      cases isYes with
      | true =>
          simp only [↓reduceIte] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
          have hY := sumBal_transfer s.yesBal fromAcc toAcc amount (by omega)
          exact ⟨hSafe, fun hF => by simpa [yesSupply, noSupply, hY] using hUnprep hF, fun hD0 => by simpa [yesSupply, noSupply, hY] using hPre hD0,
                 fun hDPos => by simpa [yesSupply, noSupply, hY] using hPost hDPos⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
          have hN := sumBal_transfer s.noBal fromAcc toAcc amount (by omega)
          exact ⟨hSafe, fun hF => by simpa [yesSupply, noSupply, hN] using hUnprep hF, fun hD0 => by simpa [yesSupply, noSupply, hN] using hPre hD0,
                 fun hDPos => by simpa [yesSupply, noSupply, hN] using hPost hDPos⟩

theorem stepOracle_preserves_inv (s : CtWorld) (act : OracleAction) (s' : CtWorld)
    (hInv : GnosisCtGlobalInv s) (hStep : stepOracle s act = .ok s') : GnosisCtGlobalInv s' := by
  rcases hInv with ⟨hSafe, hUnprep, hPre, hPost⟩
  cases act with
  | prepareCondition orc =>
      simp only [stepOracle] at hStep; rcases ite_err_eq_ok hStep with ⟨hNotPrep, hStep⟩; injection hStep with hEq; subst hEq
      have hF : s.prepared = false := by cases hp : s.prepared <;> simp_all
      rcases hUnprep hF with ⟨hE0, hY0, hN0, _⟩
      exact ⟨hSafe, fun h => by contradiction, fun _ => by dsimp only [yesSupply, noSupply] at hY0 hN0 ⊢; omega, fun h => by dsimp only at h; omega⟩
  | reportPayouts caller numYes numNo =>
      simp only [stepOracle] at hStep; rcases ite_err_eq_ok hStep with ⟨hPrep, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hDen0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSumPos, hStep⟩
      injection hStep with hEq; subst hEq
      have hPrepT : s.prepared = true := by cases hp : s.prepared <;> simp_all
      have hOldD0 : s.payoutDen = 0 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hDen0; exact hDen0
      have hM := hPre hOldD0; have hYLe := Nat.le_trans (Nat.le_max_left (yesSupply s) (noSupply s)) hM
      have hNLe := Nat.le_trans (Nat.le_max_right (yesSupply s) (noSupply s)) hM
      refine ⟨hSafe, fun h => by simp [hPrepT] at h, fun h0 => by dsimp only at h0; simp only [beq_iff_eq] at hSumPos; omega, fun _ => ⟨rfl, ?_⟩⟩
      have h1 := Nat.mul_le_mul_right numYes hYLe; have h2 := Nat.mul_le_mul_right numNo hNLe
      have h3 := Nat.mul_add s.escrowBal numYes numNo; dsimp only [yesSupply, noSupply] at h1 h2 ⊢; omega

/-- **Theorem 1 (Wrapper-Free Composed Inductive Invariant — Collateral Escrow & Payout Solvency)**: -/
theorem gnosis_ct_solvency_inductive (init : CtWorld → Prop) (hInit : ∀ s, init s → GnosisCtGlobalInv s) :
    ∀ s, Reachable (compose2 init stepPosition stepOracle) s → GnosisCtGlobalInv s :=
  compose2_inductive_invariant init GnosisCtGlobalInv stepPosition stepOracle hInit
    stepPosition_preserves_inv stepOracle_preserves_inv

def specFotCollateral : TokenSpec := { tokenAddr := Evm.Vm.addr 0xF070, flags := { feeBps := 100 } }
def witnessCtInit (tok : TokenSpec) : CtWorld :=
  { prepared := false, oracleAddr := .oracle, numYes := 0, numNo := 0, payoutDen := 0, escrowBal := 0,
    colBal := { alice := 1000 }, yesBal := {}, noBal := {}, collateralToken := tok }

/-- **Theorem 2 (Machine-Checked Real Seams — Oracle Liveness Trap, Arbitrary Payouts & FoT Short-Delivery)**: -/
theorem counterexample_gnosis_ct_oracle_trapping_and_fot_insolvency_seam :
    ∃ s1 s2 s3 s4 s5 s6 f1 f2,
      GnosisCtGlobalInv (witnessCtInit specWeth) ∧
      stepOracle   (witnessCtInit specWeth) (.prepareCondition .oracle) = .ok s1 ∧
      stepPosition s1 (.splitPosition .alice 1000) = .ok s2 ∧
      stepPosition s2 (.transferOutcome false .alice .bob 1000) = .ok s3 ∧
      stepPosition s3 (.mergePositions .alice 1000) = .error (.Revert "ERC1155: burn exceeds balance") ∧
      stepPosition s3 (.redeemPositions .alice true false) = .error (.Revert "result for condition not received yet") ∧
      stepOracle   s3 (.reportPayouts .oracle 0 1) = .ok s4 ∧
      stepPosition s4 (.redeemPositions .alice true false) = .ok s5 ∧
      stepPosition s5 (.redeemPositions .bob false true) = .ok s6 ∧
      getBal s5.colBal .alice = 0 ∧ getBal s6.colBal .bob = 1000 ∧ s6.escrowBal = 0 ∧
      stepOracle   (witnessCtInit specFotCollateral) (.prepareCondition .oracle) = .ok f1 ∧
      stepPosition f1 (.splitPosition .alice 1000) = .ok f2 ∧
      f2.escrowBal = 990 ∧ yesSupply f2 = 1000 ∧
      stepPosition f2 (.mergePositions .alice 1000) = .error (.Revert "could not send collateral tokens") := by
  let s1 := { witnessCtInit specWeth with prepared := true }
  let s2 := { s1 with escrowBal := 1000, colBal := {}, yesBal := { alice := 1000 }, noBal := { alice := 1000 } }
  let s3 := { s2 with noBal := { bob := 1000 } }
  let s4 := { s3 with numYes := 0, numNo := 1, payoutDen := 1 }
  let s5 := { s4 with yesBal := {} }
  let s6 := { s5 with escrowBal := 0, colBal := { bob := 1000 }, noBal := {} }
  let f1 := { witnessCtInit specFotCollateral with prepared := true }
  let f2 := { f1 with escrowBal := 990, colBal := {}, yesBal := { alice := 1000 }, noBal := { alice := 1000 } }
  refine ⟨s1, s2, s3, s4, s5, s6, f1, f2,
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => by decide, fun h => by simp [witnessCtInit] at h⟩,
    rfl, by simp [stepPosition, witnessCtInit, specWeth, deliveredAmount, getBal, setBal, s1, s2],
    by simp [stepPosition, getBal, setBal, s1, s2, s3], by simp [stepPosition, getBal, s1, s2, s3],
    by simp [stepPosition, witnessCtInit, s1, s2, s3], rfl,
    by simp [stepPosition, witnessCtInit, specWeth, deliveredAmount, getBal, setBal, s1, s2, s3, s4, s5],
    by simp [stepPosition, witnessCtInit, specWeth, deliveredAmount, getBal, setBal, s1, s2, s3, s4, s5, s6],
    rfl, rfl, rfl, rfl,
    by simp [stepPosition, witnessCtInit, specFotCollateral, deliveredAmount, getBal, setBal, f1, f2],
    rfl, by simp [yesSupply, sumBal, f2], by simp [stepPosition, getBal, f1, f2]⟩

end Evm.Protocols.GnosisCt
