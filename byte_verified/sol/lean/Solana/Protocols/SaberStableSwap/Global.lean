/-
  Solana/Protocols/SaberStableSwap/Global.lean — Universal First-Principles Laws & Counterexamples

  Instantiates all 3 Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`)
  for Saber StableSwap (`SSwpkEEcbUqx4vtoEByFjSkhKdCT862DNVb52nZg1UZ`):
    1. Law I (`NoRiskFreeExtraction`) — PROVED under `ValidFees`.
    2. Law II (`GlobalVaultSolvency`) — PROVED under `ValidFees`; REFUTED via `admin_withdraw_fee > 100%`.
    3. Law III (`VaultLiveness`) — PROVED under `ValidFees` (even when paused);
       REFUTED unconditionally via unvalidated `SetNewFees` (`admin.rs:256-261`).
    4. Counterexample — `normalized_trade_fee` (`math.rs:90-105`) truncates to `0` when `trade_fee_numerator = 1`.
    5. Counterexample — `ApplyNewAdmin` (`admin.rs:34, 213-228`) signed by old `admin_key`, not `future_admin_key`.
-/

import Solana.Protocols.SaberStableSwap.Shared

namespace Solana.Protocols.SaberStableSwap

open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

/-! ### Ecosystem Definition & Core Invariant -/

def SaberInv (attacker : Pubkey) (s : SaberState) : Prop :=
  ValidFees s.fees ∧ s.tokenProgramId = SPL_TOKEN_PROGRAM_ID ∧
  s.lpSupply ≤ s.reserveA + s.reserveB ∧ s.userLp attacker + s.otherLp = s.lpSupply

def isAttackerAct (attacker : Pubkey) : SaberAction → Prop
  | .swap a => a.user = attacker | .deposit a => a.user = attacker
  | .withdraw a => a.user = attacker | .withdrawOne a => a.user = attacker | _ => False

def saberNetValue (u : Pubkey) (s : SaberState) : Nat :=
  s.userBalA u + s.userBalB u +
    (if s.lpSupply = 0 then 0 else (s.userLp u * (s.reserveA + s.reserveB)) / s.lpSupply)

def saberMaturedClaim (u _v : Pubkey) (s : SaberState) : Nat :=
  if s.lpSupply = 0 then 0
  else
    let gA := (s.userLp u * s.reserveA) / s.lpSupply
    let gB := (s.userLp u * s.reserveB) / s.lpSupply
    match s.fees.withdrawFee gA, s.fees.withdrawFee gB with
    | some fA, some fB => (gA - fA) + (gB - fB) | _, _ => 1

def saberReceivedValue (u : Pubkey) (s s' : SaberState) : Nat :=
  (s'.userBalA u - s.userBalA u) + (s'.userBalB u - s.userBalB u)

def saberEcoValid (attacker : Pubkey) : DeFiEcosystem SaberState SaberAction :=
  { sys := { init := SaberInv attacker, step := stepSaberValid attacker },
    isPermissionless := isAttackerAct attacker, netValue := saberNetValue,
    vaultBal := fun s _ => s.reserveA + s.reserveB, vaultLiabilities := fun s _ => s.lpSupply,
    maturedClaim := saberMaturedClaim, receivedValue := saberReceivedValue }

def saberEcoRaw (attacker : Pubkey) : DeFiEcosystem SaberState SaberAction :=
  { sys := { init := SaberInv attacker, step := stepSaberRaw attacker },
    isPermissionless := isAttackerAct attacker, netValue := saberNetValue,
    vaultBal := fun s _ => s.reserveA + s.reserveB, vaultLiabilities := fun s _ => s.lpSupply,
    maturedClaim := saberMaturedClaim, receivedValue := saberReceivedValue }

/-! ### Step Preservation & No-Gain Proofs -/

theorem stepSwap_preserves {s s' : SaberState} {a : SwapArgs} (attacker : Pubkey)
    (hInv : SaberInv attacker s) (hOk : stepSwap s a = .ok s') :
    SaberInv attacker s' ∧ (a.user = attacker → saberNetValue attacker s' ≤ saberNetValue attacker s) := by
  rcases hInv with ⟨hf, htp, hBack, hLp⟩; unfold stepSwap at hOk
  by_cases h0 : a.amountIn = 0
  · simp [h0] at hOk; subst hOk; exact ⟨⟨hf, htp, hBack, hLp⟩, fun _ => Nat.le_refl _⟩
  simp [h0, htp] at hOk
  have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hSrc, hOk⟩ := ite_err_ok hOk; have ⟨hDst, hOk⟩ := ite_err_ok hOk
  cases htf : s.fees.tradeFee a.curveDy with
  | none => simp [htf] at hOk
  | some dyFee =>
    simp [htf] at hOk
    cases haf : s.fees.adminTradeFee dyFee with
    | none => simp [haf] at hOk
    | some adminFee =>
      simp [haf] at hOk
      have ⟨hDy, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hRes, hOk⟩ := ite_err_ok hOk
      cases hOk
      have hAdmLe : adminFee ≤ dyFee := by
        rcases hf with ⟨had, han, _, _, _, _, _, _⟩
        unfold Fees.adminTradeFee mulDiv at haf; simp [Nat.ne_of_gt had] at haf; rw [← haf]; exact mulDiv_le had han
      have hCurve := a.hCurveLeIn
      have hTotLe : (a.curveDy - dyFee) + adminFee ≤ a.amountIn := by omega
      cases hDir : a.aToB <;> simp [hDir] at hSrc hDst hRes <;> unfold applySwap <;> simp
      · refine ⟨⟨hf, htp, by dsimp; omega, hLp⟩, fun hU => ?_⟩
        rw [hU] at hSrc
        unfold saberNetValue updateFn; dsimp; simp [hU]
        by_cases hS : s.lpSupply = 0
        · simp [hS]; omega
        · simp [hS]
          have hC := lp_claim_add_le (L := s.userLp attacker) (R := s.reserveA + s.reserveB)
            (dR := a.amountIn - (a.curveDy - dyFee)) (Nat.pos_of_ne_zero hS) (by omega)
          have hM := Nat.div_le_div_right (c := s.lpSupply)
            (Nat.mul_le_mul_left (s.userLp attacker)
              (show s.reserveA - (a.curveDy - dyFee) - adminFee + (s.reserveB + a.amountIn) ≤
                s.reserveA + s.reserveB + (a.amountIn - (a.curveDy - dyFee)) by omega))
          omega
      · refine ⟨⟨hf, htp, by dsimp; omega, hLp⟩, fun hU => ?_⟩
        rw [hU] at hSrc
        unfold saberNetValue updateFn; dsimp; simp [hU]
        by_cases hS : s.lpSupply = 0
        · simp [hS]; omega
        · simp [hS]
          have hC := lp_claim_add_le (L := s.userLp attacker) (R := s.reserveA + s.reserveB)
            (dR := a.amountIn - (a.curveDy - dyFee)) (Nat.pos_of_ne_zero hS) (by omega)
          have hM := Nat.div_le_div_right (c := s.lpSupply)
            (Nat.mul_le_mul_left (s.userLp attacker)
              (show s.reserveA + a.amountIn + (s.reserveB - (a.curveDy - dyFee) - adminFee) ≤
                s.reserveA + s.reserveB + (a.amountIn - (a.curveDy - dyFee)) by omega))
          omega

theorem stepDeposit_preserves {s s' : SaberState} {a : DepositArgs} (attacker : Pubkey)
    (hInv : SaberInv attacker s) (hOk : stepDeposit attacker s a = .ok s') :
    SaberInv attacker s' ∧ (a.user = attacker → saberNetValue attacker s' ≤ saberNetValue attacker s) := by
  rcases hInv with ⟨hf, htp, hBack, hLp⟩; unfold stepDeposit at hOk
  by_cases h0 : a.amountA = 0 ∧ a.amountB = 0
  · simp [h0] at hOk; subst hOk; exact ⟨⟨hf, htp, hBack, hLp⟩, fun _ => Nat.le_refl _⟩
  simp [h0, htp] at hOk
  have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hS0, hOk⟩ := ite_err_ok hOk
  have ⟨hBal, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk
  have ⟨hPro, hOk⟩ := ite_err_ok hOk; have ⟨hMb, hOk⟩ := ite_err_ok hOk; cases hOk
  refine ⟨⟨hf, rfl, by dsimp; omega, ?_⟩, fun hU => ?_⟩
  · unfold updateFn; dsimp; by_cases hEq : a.user = attacker
    · simp [hEq]; omega
    · simp [hEq, Ne.symm hEq]; omega
  · rw [hU] at hBal; unfold saberNetValue updateFn; dsimp; simp [hU, hS0]
    have hDep := lp_claim_deposit_le (L := s.userLp attacker) (m := a.mintLp)
      (R := s.reserveA + s.reserveB) (D := a.amountA + a.amountB) (Nat.pos_of_ne_zero hS0) (by omega) (by omega)
    rw [show s.reserveA + a.amountA + (s.reserveB + a.amountB) = s.reserveA + s.reserveB + (a.amountA + a.amountB) by omega]; omega

theorem stepWithdraw_preserves {s s' : SaberState} {a : WithdrawArgs} (attacker : Pubkey)
    (hInv : SaberInv attacker s) (hOk : stepWithdraw attacker s a = .ok s') :
    SaberInv attacker s' ∧ (a.user = attacker → saberNetValue attacker s' ≤ saberNetValue attacker s) := by
  rcases hInv with ⟨hf, htp, hBack, hLp⟩; unfold stepWithdraw at hOk
  by_cases h0 : a.poolTokenAmount = 0
  · simp [h0] at hOk; subst hOk; exact ⟨⟨hf, htp, hBack, hLp⟩, fun _ => Nat.le_refl _⟩
  simp [h0, htp] at hOk
  have ⟨hS0, hOk⟩ := ite_err_ok hOk; have ⟨hUsr, hOk⟩ := ite_err_ok hOk; have ⟨hOth, hOk⟩ := ite_err_ok hOk
  have hSpos : 0 < s.lpSupply := Nat.pos_of_ne_zero hS0
  have hptLe : a.poolTokenAmount ≤ s.lpSupply := by
    by_cases hU : a.user = attacker
    · rw [hU] at hUsr; omega
    · have : ¬ s.otherLp < a.poolTokenAmount := fun h => hOth ⟨hU, h⟩; omega
  obtain ⟨aOut, _, aAdm, hRa, hBoundA, _⟩ := tokenRate_valid (reserve := s.reserveA) hSpos hptLe hf
  obtain ⟨bOut, _, bAdm, hRb, hBoundB, _⟩ := tokenRate_valid (reserve := s.reserveB) hSpos hptLe hf
  rw [hRa, hRb] at hOk; dsimp only at hOk
  have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hRes, hOk⟩ := ite_err_ok hOk; cases hOk
  have hSumDiv : aOut + aAdm + (bOut + bAdm) ≤ (a.poolTokenAmount * (s.reserveA + s.reserveB)) / s.lpSupply := by
    have hAdd : (a.poolTokenAmount * s.reserveA) / s.lpSupply + (a.poolTokenAmount * s.reserveB) / s.lpSupply ≤
        (a.poolTokenAmount * (s.reserveA + s.reserveB)) / s.lpSupply := by
      apply (Nat.le_div_iff_mul_le hSpos).mpr
      rw [Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    omega
  have hDMul := (Nat.le_div_iff_mul_le hSpos).mp hSumDiv
  have hBackAfter := backing_after_withdraw hSpos hptLe hBack hDMul
  refine ⟨⟨hf, rfl, by dsimp; omega, ?_⟩, fun hU => ?_⟩
  · unfold updateFn; dsimp; by_cases hEq : a.user = attacker
    · simp [hEq]; rw [hEq] at hUsr; omega
    · simp [hEq, Ne.symm hEq]; have : ¬ s.otherLp < a.poolTokenAmount := fun h => hOth ⟨hEq, h⟩; omega
  · unfold saberNetValue updateFn; dsimp; simp [hU, hS0]; rw [hU] at hUsr
    have hCL := lp_claim_withdraw_le (L := s.userLp attacker) (pt := a.poolTokenAmount)
      (R := s.reserveA + s.reserveB) (R' := (s.reserveA - aOut - aAdm) + (s.reserveB - bOut - bAdm))
      (W := aOut + bOut) hSpos (by omega) (by omega) (by omega)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hDMul)
    omega

theorem stepWithdrawOne_preserves {s s' : SaberState} {a : WithdrawOneArgs} (attacker : Pubkey)
    (hInv : SaberInv attacker s) (hOk : stepWithdrawOne attacker s a = .ok s') :
    SaberInv attacker s' ∧ (a.user = attacker → saberNetValue attacker s' ≤ saberNetValue attacker s) := by
  rcases hInv with ⟨hf, htp, hBack, hLp⟩; unfold stepWithdrawOne at hOk
  by_cases h0 : a.poolTokenAmount = 0
  · simp [h0] at hOk; subst hOk; exact ⟨⟨hf, htp, hBack, hLp⟩, fun _ => Nat.le_refl _⟩
  simp [h0, htp] at hOk
  have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hS0, hOk⟩ := ite_err_ok hOk
  have ⟨hUsr, hOk⟩ := ite_err_ok hOk; have ⟨hOth, hOk⟩ := ite_err_ok hOk; have ⟨hCurve, hOk⟩ := ite_err_ok hOk
  have hSpos : 0 < s.lpSupply := Nat.pos_of_ne_zero hS0
  have hptLe : a.poolTokenAmount ≤ s.lpSupply := by
    by_cases hU : a.user = attacker
    · rw [hU] at hUsr; omega
    · have : ¬ s.otherLp < a.poolTokenAmount := fun h => hOth ⟨hU, h⟩; omega
  cases hwf : s.fees.withdrawFee a.curveDy with
  | none => simp [hwf] at hOk
  | some wFee =>
    cases hatf : s.fees.adminTradeFee a.curveDyFee with
    | none => simp [hwf, hatf] at hOk
    | some aTradeFee =>
      simp [hwf, hatf] at hOk
      have ⟨hDy, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk
      cases hawf : s.fees.adminWithdrawFee wFee with
      | none => simp [hawf] at hOk
      | some aWithdrawFee =>
        simp [hawf] at hOk; have ⟨hRes, hOk⟩ := ite_err_ok hOk; cases hOk
        rcases hf with ⟨hatd, hatn, hawd, hawn, htd, htn, hwd, hwn⟩
        have hAT : aTradeFee ≤ a.curveDyFee := by
          unfold Fees.adminTradeFee mulDiv at hatf; simp [Nat.ne_of_gt hatd] at hatf; rw [← hatf]; exact mulDiv_le hatd hatn
        have hAW : aWithdrawFee ≤ wFee := by
          unfold Fees.adminWithdrawFee mulDiv at hawf; simp [Nat.ne_of_gt hawd] at hawf; rw [← hawf]; exact mulDiv_le hawd hawn
        have hDMul : ((a.curveDy - wFee) + (aTradeFee + aWithdrawFee)) * s.lpSupply ≤
            a.poolTokenAmount * (s.reserveA + s.reserveB) :=
          Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.not_lt.mp hCurve)
        have hBackAfter := backing_after_withdraw hSpos hptLe hBack hDMul
        cases hDir : a.withdrawA <;> simp [hDir] at hRes <;> unfold applyWithdrawOne <;> simp [hDir]
        · refine ⟨⟨⟨hatd, hatn, hawd, hawn, htd, htn, hwd, hwn⟩, htp, by dsimp; omega, ?_⟩, fun hU => ?_⟩
          · unfold updateFn; dsimp; by_cases hEq : a.user = attacker
            · simp [hEq]; rw [hEq] at hUsr; omega
            · simp [hEq, Ne.symm hEq]; have : ¬ s.otherLp < a.poolTokenAmount := fun h => hOth ⟨hEq, h⟩; omega
          · unfold saberNetValue updateFn; dsimp; simp [hU, hS0]; rw [hU] at hUsr
            have hCL := lp_claim_withdraw_le (L := s.userLp attacker) (pt := a.poolTokenAmount)
              (R := s.reserveA + s.reserveB)
              (R' := s.reserveA + (s.reserveB - (a.curveDy - wFee) - (aTradeFee + aWithdrawFee)))
              (W := a.curveDy - wFee) hSpos (by omega) (by omega) (by omega)
              (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hDMul)
            omega
        · refine ⟨⟨⟨hatd, hatn, hawd, hawn, htd, htn, hwd, hwn⟩, htp, by dsimp; omega, ?_⟩, fun hU => ?_⟩
          · unfold updateFn; dsimp; by_cases hEq : a.user = attacker
            · simp [hEq]; rw [hEq] at hUsr; omega
            · simp [hEq, Ne.symm hEq]; have : ¬ s.otherLp < a.poolTokenAmount := fun h => hOth ⟨hEq, h⟩; omega
          · unfold saberNetValue updateFn; dsimp; simp [hU, hS0]; rw [hU] at hUsr
            have hCL := lp_claim_withdraw_le (L := s.userLp attacker) (pt := a.poolTokenAmount)
              (R := s.reserveA + s.reserveB)
              (R' := s.reserveA - (a.curveDy - wFee) - (aTradeFee + aWithdrawFee) + s.reserveB)
              (W := a.curveDy - wFee) hSpos (by omega) (by omega) (by omega)
              (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hDMul)
            omega

theorem stepSaberValid_preserves (attacker : Pubkey) {s s' : SaberState} {act : SaberAction}
    (hInv : SaberInv attacker s) (hOk : stepSaberValid attacker s act = .ok s') :
    SaberInv attacker s' ∧ (isAttackerAct attacker act → saberNetValue attacker s' ≤ saberNetValue attacker s) := by
  cases act with
  | swap a => unfold stepSaberValid stepSaberRaw toRuntimeResult at hOk; cases h : stepSwap s a with | error _ => simp [h] at hOk | ok _ => simp [h] at hOk; subst hOk; exact stepSwap_preserves attacker hInv h
  | deposit a => unfold stepSaberValid stepSaberRaw toRuntimeResult at hOk; cases h : stepDeposit attacker s a with | error _ => simp [h] at hOk | ok _ => simp [h] at hOk; subst hOk; exact stepDeposit_preserves attacker hInv h
  | withdraw a => unfold stepSaberValid stepSaberRaw toRuntimeResult at hOk; cases h : stepWithdraw attacker s a with | error _ => simp [h] at hOk | ok _ => simp [h] at hOk; subst hOk; exact stepWithdraw_preserves attacker hInv h
  | withdrawOne a => unfold stepSaberValid stepSaberRaw toRuntimeResult at hOk; cases h : stepWithdrawOne attacker s a with | error _ => simp [h] at hOk | ok _ => simp [h] at hOk; subst hOk; exact stepWithdrawOne_preserves attacker hInv h
  | pause c | unpause c => unfold stepSaberValid stepSaberRaw toRuntimeResult at hOk; by_cases hc : c = s.adminKey <;> simp [hc] at hOk; subst hOk; exact ⟨hInv, fun h => False.elim h⟩
  | setNewFees _ _ => simp [stepSaberValid] at hOk
  | commitNewAdmin c _ =>
      unfold stepSaberValid stepSaberRaw toRuntimeResult stepCommitNewAdmin at hOk
      by_cases hc : c = s.adminKey
      · by_cases ht : s.currentTs < s.futureAdminDeadline <;> simp [hc, ht] at hOk; subst hOk; exact ⟨hInv, fun h => False.elim h⟩
      · simp [hc] at hOk
  | applyNewAdmin c =>
      unfold stepSaberValid stepSaberRaw toRuntimeResult stepApplyNewAdmin at hOk
      by_cases hc : c = s.adminKey
      · by_cases hd : s.futureAdminDeadline = 0
        · simp [hc, hd] at hOk
        · by_cases ht : s.currentTs > s.futureAdminDeadline <;> simp [hc, hd, ht] at hOk; subst hOk; exact ⟨hInv, fun h => False.elim h⟩
      · simp [hc] at hOk

/-! ### UNIVERSAL LAW THEOREMS (Law I, Law II, Law III) -/

theorem saber_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction (saberEcoValid attacker) attacker :=
  noRiskFreeExtraction_of_step (saberEcoValid attacker) (SaberInv attacker) attacker
    (inductive_invariant _ (SaberInv attacker) (fun _ h => h) (fun _ _ _ hi hs => (stepSaberValid_preserves attacker hi hs).1))
    (fun _ _ _ hi hs => (stepSaberValid_preserves attacker hi hs).1)
    (fun _ _ _ hi hp hs => (stepSaberValid_preserves attacker hi hs).2 hp)

theorem saber_law2_global_vault_solvency (attacker : Pubkey) :
    GlobalVaultSolvency (saberEcoValid attacker) :=
  globalVaultSolvency_of_inv (saberEcoValid attacker) (SaberInv attacker)
    (fun _ h => h) (fun _ _ _ hi hs => (stepSaberValid_preserves attacker hi hs).1) (fun _ _ hi => hi.2.2.1)

theorem saber_law3_vault_liveness_valid_fees (attacker : Pubkey) :
    ∀ s v, Reachable (saberEcoValid attacker).sys s → (saberEcoValid attacker).maturedClaim attacker v s > 0 →
      ∃ a s', (saberEcoValid attacker).isPermissionless a ∧ (saberEcoValid attacker).sys.step s a = .ok s' ∧
        (saberEcoValid attacker).receivedValue attacker s s' ≥ (saberEcoValid attacker).maturedClaim attacker v s := by
  intro s v hReach hPos
  have hInv := inductive_invariant _ (SaberInv attacker) (fun _ h => h)
    (fun _ _ _ hi hs => (stepSaberValid_preserves attacker hi hs).1) s hReach
  rcases hInv with ⟨hf, htp, _, hLp⟩
  have hS0 : s.lpSupply ≠ 0 := fun h0 => by simp [saberEcoValid, saberMaturedClaim, h0] at hPos
  have hSpos : 0 < s.lpSupply := Nat.pos_of_ne_zero hS0
  have hLpPos : s.userLp attacker ≠ 0 := fun h0 => by
    rcases hf with ⟨_, _, _, _, _, _, hwd, _⟩
    simp [saberEcoValid, saberMaturedClaim, hS0, h0, Fees.withdrawFee, mulDiv, Nat.ne_of_gt hwd] at hPos
  obtain ⟨aOut, _, aAdm, hRa, hBoundA, hGA⟩ := tokenRate_valid (reserve := s.reserveA) (pt := s.userLp attacker) hSpos (by omega) hf
  obtain ⟨bOut, _, bAdm, hRb, hBoundB, hGB⟩ := tokenRate_valid (reserve := s.reserveB) (pt := s.userLp attacker) hSpos (by omega) hf
  let act : SaberAction := .withdraw ⟨attacker, s.userLp attacker, 0, 0⟩
  let s' : SaberState :=
    { s with
      reserveA := s.reserveA - aOut - aAdm, reserveB := s.reserveB - bOut - bAdm,
      lpSupply := s.lpSupply - s.userLp attacker,
      adminFeeBalA := s.adminFeeBalA + aAdm, adminFeeBalB := s.adminFeeBalB + bAdm,
      userBalA := updateFn s.userBalA attacker (s.userBalA attacker + aOut),
      userBalB := updateFn s.userBalB attacker (s.userBalB attacker + bOut),
      userLp := updateFn s.userLp attacker (s.userLp attacker - s.userLp attacker) }
  refine ⟨act, s', rfl, ?_, ?_⟩
  · unfold saberEcoValid stepSaberValid stepSaberRaw stepWithdraw toRuntimeResult
    dsimp only [act]
    simp only [hLpPos, ↓reduceIte, htp, ne_eq, not_true_eq_false, hS0, Nat.lt_irrefl, false_and, hRa, hRb]
    simp [Nat.not_lt.mpr (Nat.le_trans hBoundA hGA), Nat.not_lt.mpr (Nat.le_trans hBoundB hGB), s', htp]
  · rcases hf with ⟨_, _, had, _, _, _, hwd, hwn⟩
    unfold tokenRate Fees.withdrawFee Fees.adminWithdrawFee mulDiv at hRa hRb
    have hFA := mulDiv_le (a := s.userLp attacker * s.reserveA / s.lpSupply) hwd hwn
    have hFB := mulDiv_le (a := s.userLp attacker * s.reserveB / s.lpSupply) hwd hwn
    simp [hS0, Nat.ne_of_gt hwd, Nat.ne_of_gt had, Nat.not_lt.mpr hFA] at hRa
    simp [hS0, Nat.ne_of_gt hwd, Nat.ne_of_gt had, Nat.not_lt.mpr hFB] at hRb
    rcases hRa with ⟨rfl, _, _⟩; rcases hRb with ⟨rfl, _, _⟩
    simp only [saberEcoValid, saberReceivedValue, saberMaturedClaim, Fees.withdrawFee, mulDiv,
      updateFn, s', hS0, Nat.ne_of_gt hwd, ↓reduceIte]
    omega

/-! ### CONCRETE COUNTEREXAMPLE THEOREMS -/

/-- **Finding 1A (Law III `VaultLiveness` Refutation — Unvalidated `SetNewFees`, `admin.rs:256-261`)**. -/
theorem counterexample_unvalidated_fees_violates_law3_liveness (attacker admin : Pubkey) :
    ¬ VaultLiveness (saberEcoRaw attacker) (fun s => s.isPaused = false) := by
  intro hLive
  let goodFees : Fees := ⟨1, 2, 1, 2, 4, 10000, 0, 10000⟩
  let zeroFees : Fees := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let s0 : SaberState :=
    { isPaused := false, adminKey := admin, futureAdminKey := 0, futureAdminDeadline := 0,
      vaultA := 10, vaultB := 11, reserveA := 1000, reserveB := 1000, lpSupply := 2000, otherLp := 1000,
      adminFeeBalA := 0, adminFeeBalB := 0, userBalA := fun _ => 0, userBalB := fun _ => 0,
      userLp := fun u => if u = attacker then 1000 else 0,
      fees := goodFees, tokenProgramId := SPL_TOKEN_PROGRAM_ID, currentTs := 100 }
  let s1 : SaberState := { s0 with fees := zeroFees }
  have hInit : SaberInv attacker s0 := by refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩ <;> simp [s0, goodFees]
  have hStep : (saberEcoRaw attacker).sys.step s0 (.setNewFees admin zeroFees) = .ok s1 := by
    simp [saberEcoRaw, stepSaberRaw, stepSetNewFeesRaw, toRuntimeResult, s0, s1]
  have hClaim : (saberEcoRaw attacker).maturedClaim attacker 10 s1 > 0 := by
    simp [saberEcoRaw, saberMaturedClaim, Fees.withdrawFee, mulDiv, s1, s0, zeroFees]
  obtain ⟨act, s2, hPerm, hOk, hRec⟩ :=
    hLive s1 attacker 10 (Reachable.step (Reachable.init hInit) hStep) rfl hClaim
  dsimp [saberEcoRaw] at hClaim
  cases act with
  | swap a =>
      by_cases h0 : a.amountIn = 0
      · simp [saberEcoRaw, stepSaberRaw, stepSwap, toRuntimeResult, h0] at hOk
        subst hOk; dsimp [saberEcoRaw, saberReceivedValue] at hRec; omega
      · have hPos : 0 < a.amountIn := Nat.pos_of_ne_zero h0
        cases hDir : a.aToB <;> simp [saberEcoRaw, stepSaberRaw, stepSwap, toRuntimeResult, h0, hDir, hPos, s1, s0] at hOk
  | deposit a =>
      by_cases h0 : a.amountA = 0 ∧ a.amountB = 0
      · simp [saberEcoRaw, stepSaberRaw, stepDeposit, toRuntimeResult, h0] at hOk
        subst hOk; dsimp [saberEcoRaw, saberReceivedValue] at hRec; omega
      · have hPos : 0 < a.amountA ∨ 0 < a.amountB := by omega
        simp [saberEcoRaw, stepSaberRaw, stepDeposit, toRuntimeResult, h0, hPos, s1, s0] at hOk
  | withdraw a =>
      dsimp [saberEcoRaw, isAttackerAct] at hPerm
      by_cases h0 : a.poolTokenAmount = 0
      · simp [saberEcoRaw, stepSaberRaw, stepWithdraw, toRuntimeResult, h0] at hOk
        subst hOk; dsimp [saberEcoRaw, saberReceivedValue] at hRec; omega
      · by_cases hL : 1000 < a.poolTokenAmount
        · simp [saberEcoRaw, stepSaberRaw, stepWithdraw, toRuntimeResult, h0, hL, hPerm, s1, s0] at hOk
        · simp [saberEcoRaw, stepSaberRaw, stepWithdraw, tokenRate, Fees.withdrawFee, mulDiv,
            toRuntimeResult, h0, hL, hPerm, s1, s0, zeroFees] at hOk
  | withdrawOne a =>
      dsimp [saberEcoRaw, isAttackerAct] at hPerm
      by_cases h0 : a.poolTokenAmount = 0
      · simp [saberEcoRaw, stepSaberRaw, stepWithdrawOne, toRuntimeResult, h0] at hOk
        subst hOk; dsimp [saberEcoRaw, saberReceivedValue] at hRec; omega
      · by_cases hL : 1000 < a.poolTokenAmount
        · simp [saberEcoRaw, stepSaberRaw, stepWithdrawOne, toRuntimeResult, h0, hL, hPerm, s1, s0] at hOk
        · by_cases hC : (a.curveDy + a.curveDyFee) * 2000 > a.poolTokenAmount * 2000
          · simp [saberEcoRaw, stepSaberRaw, stepWithdrawOne, toRuntimeResult, h0, hL, hC, hPerm, s1, s0] at hOk
          · simp [saberEcoRaw, stepSaberRaw, stepWithdrawOne, Fees.withdrawFee, Fees.adminTradeFee, mulDiv,
              toRuntimeResult, h0, hL, hC, hPerm, s1, s0, zeroFees] at hOk
  | pause _ | unpause _ | setNewFees _ _ | commitNewAdmin _ _ | applyNewAdmin _ => exact False.elim hPerm

/-- **Finding 1B (Law II `GlobalVaultSolvency` Breach — Unbounded `admin_withdraw_fee`, `pool_converter.rs:26-29`)**. -/
theorem counterexample_admin_withdraw_fee_drains_vault :
    let badFees : Fees := ⟨0, 1, 200, 1, 0, 1, 1, 100⟩
    tokenRate 1000 1000 100 badFees = some (99, 1, 200) ∧ 99 + 200 > 100 := by decide

/-- **Finding 2 (Permissionless 0% Trade Fee Bypass — `normalized_trade_fee` Truncation, `math.rs:90-105`)**. -/
theorem counterexample_normalized_trade_fee_truncates_to_zero
    (f : Fees) (hNum : f.tradeFeeNum = 1) (hDen : f.tradeFeeDen ≠ 0) (amt : Nat) :
    f.normalizedTradeFee 2 amt = some 0 := by
  unfold Fees.normalizedTradeFee mulDiv; simp [hNum, hDen]

/-- **Finding 3 (`ApplyNewAdmin` Signed by Old Admin Instead of `future_admin_key`, `admin.rs:34, 213-228`)**. -/
theorem counterexample_apply_new_admin_signed_by_old_admin (s : SaberState) (newAdmin : Pubkey)
    (hReady : s.futureAdminDeadline = 0) :
    ∃ s1 s2, stepCommitNewAdmin s s.adminKey newAdmin = .ok s1 ∧
      stepApplyNewAdmin s1 s.adminKey = .ok s2 ∧ s2.adminKey = newAdmin := by
  refine ⟨{ s with futureAdminKey := newAdmin, futureAdminDeadline := s.currentTs + 259200 },
          { s with adminKey := newAdmin, futureAdminKey := 0, futureAdminDeadline := 0 }, ?_, ?_, rfl⟩
  · unfold stepCommitNewAdmin; simp [hReady]
  · unfold stepApplyNewAdmin; simp

end Solana.Protocols.SaberStableSwap
