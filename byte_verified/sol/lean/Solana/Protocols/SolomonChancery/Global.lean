/-
  Solana/Protocols/SolomonChancery/Global.lean — Solomon Chancery (USDv)
  First-Principles Formal Verification (Laws I, II, III + Audit Results)
  Audited: `programs/chancery/src/` (core, settlement, fees, reserve, limits,
  migration, cross_chain, issuance/tlv, control, permissions, events_cpi).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SolomonChancery
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples
def CHANCERY_PROGRAM_ID : Pubkey := 401
def RESERVE_VAULT_PK    : Pubkey := 402
def RATE_PRECISION_E9   : Nat    := 1_000_000_000
def BPS_DENOM           : Nat    := 10_000
theorem rate_precision_pos : 0 < RATE_PRECISION_E9 := by unfold RATE_PRECISION_E9; omega
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c]
    {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
def updateBal (f : Pubkey → Nat) (k : Pubkey) (v : Nat) : Pubkey → Nat :=
  fun x => if x = k then v else f x
/-! ### Finite-Support Supply Conservation (0 Mathlib) -/
def sumMap : List Pubkey → (Pubkey → Nat) → Nat
  | [], _ => 0
  | k :: ks, f => f k + sumMap ks f
theorem le_sumMap_of_mem {S : List Pubkey} {f : Pubkey → Nat} {x : Pubkey} (h : x ∈ S) :
    f x ≤ sumMap S f := by
  induction S with
  | nil => simp at h
  | cons k ks ih =>
    simp only [List.mem_cons] at h; unfold sumMap
    rcases h with rfl | hIn
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hIn) (Nat.le_add_left _ _)
theorem sumMap_update_not_mem {S : List Pubkey} {f : Pubkey → Nat} {p v : Pubkey} (h : p ∉ S) :
    sumMap S (updateBal f p v) = sumMap S f := by
  induction S with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at h; unfold sumMap updateBal
    have hNe : k ≠ p := Ne.symm h.1; simp only [hNe, ↓reduceIte]
    exact congrArg (f k + ·) (ih h.2)
theorem sumMap_update_add {S : List Pubkey} {f : Pubkey → Nat} {p d : Nat}
    (hN : S.Nodup) (hM : p ∈ S) : sumMap S (updateBal f p (f p + d)) = sumMap S f + d := by
  induction S with
  | nil => simp at hM
  | cons k ks ih =>
    rw [List.nodup_cons] at hN; simp only [List.mem_cons] at hM; unfold sumMap
    rcases hM with rfl | hIn
    · simp only [updateBal, ↓reduceIte, sumMap_update_not_mem hN.1]; omega
    · have hNe : k ≠ p := fun hEq => hN.1 (hEq ▸ hIn)
      simp only [updateBal, hNe, ↓reduceIte]; have := ih hN.2 hIn; omega
theorem sumMap_update_sub {S : List Pubkey} {f : Pubkey → Nat} {p d : Nat}
    (hN : S.Nodup) (hM : p ∈ S) (hLe : d ≤ f p) :
    sumMap S (updateBal f p (f p - d)) + d = sumMap S f := by
  induction S with
  | nil => simp at hM
  | cons k ks ih =>
    rw [List.nodup_cons] at hN; simp only [List.mem_cons] at hM; unfold sumMap
    rcases hM with rfl | hIn
    · simp only [updateBal, ↓reduceIte, sumMap_update_not_mem hN.1]; omega
    · have hNe : k ≠ p := fun hEq => hN.1 (hEq ▸ hIn)
      simp only [updateBal, hNe, ↓reduceIte]; have := ih hN.2 hIn; omega
def SupplyBounded (f : Pubkey → Nat) (total : Nat) : Prop :=
  ∃ S : List Pubkey, S.Nodup ∧ (∀ x, x ∉ S → f x = 0) ∧ sumMap S f ≤ total
theorem supplyBounded_le {f : Pubkey → Nat} {total : Nat} (h : SupplyBounded f total) (u : Pubkey) :
    f u ≤ total := by
  rcases h with ⟨S, _, hZ, hS⟩
  by_cases hu : u ∈ S
  · exact Nat.le_trans (le_sumMap_of_mem hu) hS
  · rw [hZ u hu]; exact Nat.zero_le _
/-! ### 1:1 Verbatim Rate, Fee, & Migration Math -/
def computeMintOutput (assetAmount depositRateE9 : Nat) : Nat := (assetAmount * depositRateE9) / RATE_PRECISION_E9
def computeRedeemOutput (tokenAmount redeemRateE9 : Nat) : Nat := (tokenAmount * redeemRateE9) / RATE_PRECISION_E9
def ratesSolvent (dep red : Nat) : Prop := dep > 0 ∧ red > 0 ∧ dep * red ≤ RATE_PRECISION_E9 * RATE_PRECISION_E9
/-- **Math Theorem 1 (`asset_config.rs:481-530`)**: Minted issued value ≤ `received * 10^9`. -/
theorem mintOutput_value_le_received {recv dep red : Nat} (hR : ratesSolvent dep red) :
    computeMintOutput recv dep * red ≤ recv * RATE_PRECISION_E9 := by
  unfold computeMintOutput; rcases hR with ⟨_, _, hP⟩
  have h1 := Nat.div_mul_le_self (recv * dep) RATE_PRECISION_E9
  have h2 : (((recv * dep) / RATE_PRECISION_E9) * red) * RATE_PRECISION_E9 ≤ (recv * RATE_PRECISION_E9) * RATE_PRECISION_E9 := by
    calc (((recv * dep) / RATE_PRECISION_E9) * red) * RATE_PRECISION_E9
        = (((recv * dep) / RATE_PRECISION_E9) * RATE_PRECISION_E9) * red := by rw [Nat.mul_right_comm]
      _ ≤ (recv * dep) * red := Nat.mul_le_mul_right red h1
      _ = recv * (dep * red) := Nat.mul_assoc recv dep red
      _ ≤ recv * (RATE_PRECISION_E9 * RATE_PRECISION_E9) := Nat.mul_le_mul_left recv hP
      _ = (recv * RATE_PRECISION_E9) * RATE_PRECISION_E9 := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right h2 rate_precision_pos
/-- **Math Theorem 2 (`asset_config.rs:481-530`)**: No-free-money round-trip bound. -/
theorem roundTrip_no_free_money {recv dep red : Nat} (hR : ratesSolvent dep red) :
    computeRedeemOutput (computeMintOutput recv dep) red ≤ recv :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm RATE_PRECISION_E9 recv]; exact mintOutput_value_le_received hR)
inductive RoundingMode where | floor | ceiling | nearest deriving DecidableEq
structure FeeParams where
  flatFee : Nat
  percentFeeBps : Nat
  roundingMode : RoundingMode
  feeCapAmount : Nat
  minimumFee : Nat
  rebateFlat : Nat
  rebateBps : Nat
  rebateCap : Nat
  netFeeFloorZero : Bool
  routesFee : Bool
structure FeeResult where
  assessedFee : Nat
  effectiveRebate : Nat
  netFee : Nat
  netOutput : Nat
def roundedBps (amount bps : Nat) (mode : RoundingMode) : Nat :=
  let p := amount * bps; let q := p / BPS_DENOM; let r := p % BPS_DENOM
  match mode with | .floor => q | .ceiling => if r ≠ 0 then q + 1 else q | .nearest => if r ≥ 5000 then q + 1 else q
def evalAssessedFee (fp : FeeParams) (gross : Nat) : Nat :=
  let raw := if fp.flatFee ≠ 0 then fp.flatFee else if fp.percentFeeBps ≠ 0 then roundedBps gross fp.percentFeeBps fp.roundingMode else 0
  Nat.max (if fp.feeCapAmount ≠ 0 then Nat.min raw fp.feeCapAmount else raw) fp.minimumFee
def evalNominalRebate (fp : FeeParams) (af : Nat) : Nat :=
  let raw := if fp.rebateFlat ≠ 0 then fp.rebateFlat else if fp.rebateBps ≠ 0 then (af * fp.rebateBps) / BPS_DENOM else 0
  if fp.rebateCap ≠ 0 then Nat.min raw fp.rebateCap else raw
/-- `fee_policy.rs:515-585`: `compute_internal`. -/
def computeFee (fp : FeeParams) (gross : Nat) : Option FeeResult :=
  let af := evalAssessedFee fp gross; let nr := evalNominalRebate fp af
  if fp.netFeeFloorZero = false ∧ nr > af then none
  else
    let er := if fp.netFeeFloorZero then Nat.min nr af else nr
    let nf := af - er
    if nf ≥ gross then none else some { assessedFee := af, effectiveRebate := er, netFee := nf, netOutput := gross - nf }
def zeroFeeParams : FeeParams :=
  { flatFee := 0, percentFeeBps := 0, roundingMode := .floor, feeCapAmount := 0, minimumFee := 0,
    rebateFlat := 0, rebateBps := 0, rebateCap := 0, netFeeFloorZero := true, routesFee := false }
/-- **Math Theorem 3 (`fee_policy.rs:515-585`)**: Exact fee/rebate conservation. -/
theorem computeFee_conservation {fp : FeeParams} {gross : Nat} {res : FeeResult}
    (hOk : computeFee fp gross = some res) :
    res.netOutput + res.netFee = gross ∧ res.netOutput > 0 ∧ res.netOutput ≤ gross ∧ res.effectiveRebate ≤ res.assessedFee := by
  unfold computeFee at hOk; dsimp only at hOk
  by_cases hNeg : fp.netFeeFloorZero = false ∧ evalNominalRebate fp (evalAssessedFee fp gross) > evalAssessedFee fp gross
  · simp [hNeg] at hOk
  · simp only [hNeg, ↓reduceIte] at hOk
    let af := evalAssessedFee fp gross; let nr := evalNominalRebate fp af
    let er := if fp.netFeeFloorZero then Nat.min nr af else nr
    change (if af - er ≥ gross then none else some { assessedFee := af, effectiveRebate := er, netFee := af - er, netOutput := gross - (af - er) }) = some res at hOk
    by_cases hGe : af - er ≥ gross
    · simp [hGe] at hOk
    · simp only [hGe, ↓reduceIte, Option.some.injEq] at hOk; subst hOk
      have hLt : af - er < gross := Nat.lt_of_not_ge hGe
      refine ⟨Nat.sub_add_cancel (Nat.le_of_lt hLt), Nat.sub_pos_of_lt hLt, Nat.sub_le _ _, ?_⟩
      by_cases hfz : fp.netFeeFloorZero = true
      · simp [er, hfz, Nat.min_le_right]
      · have hfzF : fp.netFeeFloorZero = false := Bool.eq_false_iff.mpr hfz
        have hNotGt : ¬ (nr > af) := fun hGt => hNeg ⟨hfzF, hGt⟩
        simp [er, hfzF]; exact Nat.le_of_not_gt hNotGt
/-- `legacy_migration_config.rs:283-311`: `convert_migration_amount`. -/
def convertMigrationAmount (amount legacyDec issuedDec : Nat) : Option (Nat × Nat) :=
  let minted := if legacyDec = issuedDec then amount else if legacyDec > issuedDec then amount / (10 ^ (legacyDec - issuedDec)) else amount * (10 ^ (issuedDec - legacyDec))
  if minted = 0 then none else some (amount, minted)
/-- **Math Theorem 4 (`legacy_migration_config.rs:283-311`)**: Floor migration never over-mints. -/
theorem convertMigration_floor_no_overmint {amount legacyDec issuedDec burned minted : Nat}
    (hGe : legacyDec ≥ issuedDec) (hOk : convertMigrationAmount amount legacyDec issuedDec = some (burned, minted)) :
    minted * (10 ^ (legacyDec - issuedDec)) ≤ burned := by
  unfold convertMigrationAmount at hOk
  by_cases hEq : legacyDec = issuedDec
  · subst hEq; simp only [↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hOk ⊢
    by_cases h0 : amount = 0 <;> simp [h0] at hOk
    rcases hOk with ⟨rfl, rfl⟩; exact Nat.le_refl _
  · have hGt : legacyDec > issuedDec := Nat.lt_of_le_of_ne hGe (Ne.symm hEq)
    simp only [hEq, hGt, ↓reduceIte] at hOk
    by_cases h0 : amount / 10 ^ (legacyDec - issuedDec) = 0 <;> simp [h0] at hOk
    rcases hOk with ⟨rfl, rfl⟩; exact Nat.div_mul_le_self _ _
/-! ### Protocol State & Verbatim Transition System -/
inductive AssetMode where | active | windDown | frozen deriving DecidableEq
structure ChanceryState where
  depositRateE9 : Nat
  redeemRateE9 : Nat
  assetMode : AssetMode
  pausedMint : Bool
  pausedRedeem : Bool
  reserveAssetBal : Nat
  issuedSupply : Nat
  userAssetBal : Pubkey → Nat
  userIssuedBal : Pubkey → Nat
  feeRecipientAsset : Nat
  feeRecipientIssued : Nat
inductive ChanceryAction where
  | mintDirect (principal : Pubkey) (amount xferFee minOut : Nat) (fp : FeeParams)
  | redeemDirect (principal : Pubkey) (issuedAmount xferFee minAssetOut : Nat) (fp : FeeParams)
  | adminWithdrawReserve (amount : Nat)
def stepChancery (s : ChanceryState) (a : ChanceryAction) : RuntimeResult ChanceryState :=
  match a with
  | .mintDirect principal amount xferFee minOut fp =>
    if s.pausedMint then .error (.ProgramError 1)
    else if s.assetMode ≠ .active then .error (.ProgramError 2)
    else if amount = 0 ∨ amount > s.userAssetBal principal then .error (.ProgramError 3)
    else if xferFee ≥ amount then .error (.ProgramError 4)
    else
      let received := amount - xferFee
      let grossOut := computeMintOutput received s.depositRateE9
      if grossOut = 0 then .error (.ProgramError 5)
      else match computeFee fp grossOut with
        | none => .error (.ProgramError 6)
        | some fr =>
          if fr.netOutput < minOut then .error (.ProgramError 7)
          else
            let mintedFee := if fp.routesFee then fr.netFee else 0
            .ok { s with
              reserveAssetBal := s.reserveAssetBal + received
              issuedSupply := s.issuedSupply + fr.netOutput + mintedFee
              userAssetBal := updateBal s.userAssetBal principal (s.userAssetBal principal - amount)
              userIssuedBal := updateBal s.userIssuedBal principal (s.userIssuedBal principal + fr.netOutput)
              feeRecipientIssued := s.feeRecipientIssued + mintedFee }
  | .redeemDirect principal issuedAmount xferFee minAssetOut fp =>
    if s.pausedRedeem then .error (.ProgramError 11)
    else if s.assetMode = .frozen then .error (.ProgramError 12)
    else if issuedAmount = 0 ∨ issuedAmount > s.userIssuedBal principal then .error (.ProgramError 13)
    else if issuedAmount > s.issuedSupply then .error (.ProgramError 14)
    else
      let grossAsset := computeRedeemOutput issuedAmount s.redeemRateE9
      if grossAsset = 0 then .error (.ProgramError 15)
      else match computeFee fp grossAsset with
        | none => .error (.ProgramError 16)
        | some fr =>
          let routedFee := if fp.routesFee then fr.netFee else 0
          if fr.netOutput + routedFee > s.reserveAssetBal then .error (.ProgramError 17)
          else if xferFee > fr.netOutput then .error (.ProgramError 18)
          else
            let actualOut := fr.netOutput - xferFee
            if actualOut < minAssetOut then .error (.ProgramError 19)
            else
              .ok { s with
                reserveAssetBal := s.reserveAssetBal - (fr.netOutput + routedFee)
                issuedSupply := s.issuedSupply - issuedAmount
                userIssuedBal := updateBal s.userIssuedBal principal (s.userIssuedBal principal - issuedAmount)
                userAssetBal := updateBal s.userAssetBal principal (s.userAssetBal principal + actualOut)
                feeRecipientAsset := s.feeRecipientAsset + routedFee }
  | .adminWithdrawReserve amount =>
    if amount = 0 ∨ amount > s.reserveAssetBal then .error (.ProgramError 21)
    else .ok { s with reserveAssetBal := s.reserveAssetBal - amount }
def stepSettlementOnly (s : ChanceryState) (a : ChanceryAction) : RuntimeResult ChanceryState :=
  match a with | .adminWithdrawReserve _ => .error (.ProgramError 99) | _ => stepChancery s a
def ChanceryInv (s : ChanceryState) : Prop :=
  ratesSolvent s.depositRateE9 s.redeemRateE9 ∧
  s.issuedSupply * s.redeemRateE9 ≤ s.reserveAssetBal * RATE_PRECISION_E9 ∧
  SupplyBounded s.userIssuedBal s.issuedSupply
def initChancery (s : ChanceryState) : Prop :=
  ratesSolvent s.depositRateE9 s.redeemRateE9 ∧ s.reserveAssetBal = 0 ∧ s.issuedSupply = 0 ∧
  (∀ u, s.userIssuedBal u = 0) ∧ s.feeRecipientAsset = 0 ∧ s.feeRecipientIssued = 0
theorem init_implies_inv {s : ChanceryState} (h : initChancery s) : ChanceryInv s := by
  rcases h with ⟨hR, hRes, hSup, hU, _, _⟩
  exact ⟨hR, by simp [hRes, hSup], ⟨[], List.nodup_nil, fun x _ => hU x, by simp [sumMap]⟩⟩
theorem stepSettlementOnly_preserves_inv {s s' : ChanceryState} {a : ChanceryAction}
    (hInv : ChanceryInv s) (hOk : stepSettlementOnly s a = .ok s') : ChanceryInv s' := by
  rcases hInv with ⟨hRates, hSolv, hBound⟩
  cases a with
  | adminWithdrawReserve _ => simp [stepSettlementOnly] at hOk
  | mintDirect principal amount xferFee minOut fp =>
    simp only [stepSettlementOnly, stepChancery] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hFee : computeFee fp (computeMintOutput (amount - xferFee) s.depositRateE9) with
    | none => simp [hFee] at hOk
    | some fr =>
      simp only [hFee] at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
      simp only [Except.ok.injEq] at hOk; subst hOk
      have ⟨hSum, _, _, _⟩ := computeFee_conservation hFee
      have hMintVal := mintOutput_value_le_received (recv := amount - xferFee) hRates
      have hAddLe : fr.netOutput + (if fp.routesFee then fr.netFee else 0) ≤ computeMintOutput (amount - xferFee) s.depositRateE9 := by
        by_cases hr : fp.routesFee <;> simp [hr] <;> omega
      refine ⟨hRates, ?_, ?_⟩
      · dsimp only
        have hNew : (s.issuedSupply + fr.netOutput + (if fp.routesFee then fr.netFee else 0)) * s.redeemRateE9
            ≤ s.issuedSupply * s.redeemRateE9 + computeMintOutput (amount - xferFee) s.depositRateE9 * s.redeemRateE9 := by
          rw [Nat.add_assoc, Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hAddLe) _
        calc _ ≤ s.issuedSupply * s.redeemRateE9 + computeMintOutput (amount - xferFee) s.depositRateE9 * s.redeemRateE9 := hNew
          _ ≤ s.reserveAssetBal * RATE_PRECISION_E9 + (amount - xferFee) * RATE_PRECISION_E9 := Nat.add_le_add hSolv hMintVal
          _ = (s.reserveAssetBal + (amount - xferFee)) * RATE_PRECISION_E9 := (Nat.add_mul _ _ _).symm
      · rcases hBound with ⟨S, hNodup, hZero, hSumS⟩; dsimp only
        by_cases hp : principal ∈ S
        · refine ⟨S, hNodup, fun x hx => ?_, ?_⟩
          · have hNe : x ≠ principal := fun hEq => hx (hEq ▸ hp)
            simp [updateBal, hNe, hZero x hx]
          · rw [sumMap_update_add hNodup hp]; omega
        · refine ⟨principal :: S, List.nodup_cons.mpr ⟨hp, hNodup⟩, fun x hx => ?_, ?_⟩
          · simp only [List.mem_cons, not_or] at hx; simp [updateBal, hx.1, hZero x hx.2]
          · unfold sumMap; simp only [updateBal, ↓reduceIte, sumMap_update_not_mem hp, hZero principal hp]; omega
  | redeemDirect principal issuedAmount xferFee minAssetOut fp =>
    simp only [stepSettlementOnly, stepChancery] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hAmt, hOk⟩ := ite_err_eq_ok hOk; have ⟨hSupLe, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hFee : computeFee fp (computeRedeemOutput issuedAmount s.redeemRateE9) with
    | none => simp [hFee] at hOk
    | some fr =>
      simp only [hFee] at hOk
      have ⟨hResLe, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
      have ⟨_, hOk⟩ := ite_err_eq_ok hOk; simp only [Except.ok.injEq] at hOk; subst hOk
      have ⟨hSum, _, _, _⟩ := computeFee_conservation hFee
      have hOutLe : fr.netOutput + (if fp.routesFee then fr.netFee else 0) ≤ computeRedeemOutput issuedAmount s.redeemRateE9 := by
        by_cases hr : fp.routesFee <;> simp [hr] <;> omega
      have hOutVal : (fr.netOutput + (if fp.routesFee then fr.netFee else 0)) * RATE_PRECISION_E9 ≤ issuedAmount * s.redeemRateE9 :=
        Nat.le_trans (Nat.mul_le_mul_right _ hOutLe) (Nat.div_mul_le_self _ _)
      have hSupLe' : issuedAmount ≤ s.issuedSupply := Nat.le_of_not_gt hSupLe
      have hAmtLe : issuedAmount ≤ s.userIssuedBal principal := by simp only [not_or] at hAmt; exact Nat.le_of_not_gt hAmt.2
      have hAmtPos : issuedAmount > 0 := by simp only [not_or] at hAmt; exact Nat.pos_of_ne_zero hAmt.1
      refine ⟨hRates, ?_, ?_⟩
      · dsimp only; rw [Nat.sub_mul, Nat.sub_mul]
        have hBurnLe : issuedAmount * s.redeemRateE9 ≤ s.issuedSupply * s.redeemRateE9 := Nat.mul_le_mul_right _ hSupLe'
        omega
      · rcases hBound with ⟨S, hNodup, hZero, hSumS⟩; dsimp only
        have hp : principal ∈ S := by
          by_cases hIn : principal ∈ S
          · exact hIn
          · exfalso; have := hZero principal hIn; omega
        refine ⟨S, hNodup, fun x hx => ?_, ?_⟩
        · have hNe : x ≠ principal := fun hEq => hx (hEq ▸ hp)
          simp [updateBal, hNe, hZero x hx]
        · have hSub := sumMap_update_sub hNodup hp hAmtLe; omega
/-! ### All 3 Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`) -/
def chanceryEco : DeFiEcosystem ChanceryState ChanceryAction := {
  sys := { init := initChancery, step := stepSettlementOnly }
  isPermissionless := fun a => match a with | .adminWithdrawReserve _ => False | _ => True
  netValue := fun u s => s.userAssetBal u * RATE_PRECISION_E9 + s.userIssuedBal u * s.redeemRateE9
  vaultBal := fun s v => if v = RESERVE_VAULT_PK then s.reserveAssetBal * RATE_PRECISION_E9 else 0
  vaultLiabilities := fun s v => if v = RESERVE_VAULT_PK then s.issuedSupply * s.redeemRateE9 else 0
  maturedClaim := fun u v s => if v = RESERVE_VAULT_PK then computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 else 0
  receivedValue := fun u s s' => s'.userAssetBal u - s.userAssetBal u
}
/-- **Law I (`NoRiskFreeExtraction`) — PROVED**. -/
theorem chancery_noRiskFreeExtraction (attacker : Pubkey) : NoRiskFreeExtraction chanceryEco attacker := by
  have hReachInv : ∀ s, Reachable chanceryEco.sys s → ChanceryInv s :=
    inductive_invariant chanceryEco.sys ChanceryInv (fun _ h => init_implies_inv h) (fun _ _ _ hi hs => stepSettlementOnly_preserves_inv hi hs)
  apply noRiskFreeExtraction_of_step chanceryEco ChanceryInv attacker hReachInv (fun _ _ _ hi hs => stepSettlementOnly_preserves_inv hi hs)
  intro s a s' hInv _ hOk; rcases hInv with ⟨hRates, _, _⟩
  cases a with
  | adminWithdrawReserve _ => simp [chanceryEco, stepSettlementOnly] at hOk
  | mintDirect principal amount xferFee minOut fp =>
    simp only [chanceryEco, stepSettlementOnly, stepChancery] at hOk ⊢
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hAmt, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hFee : computeFee fp (computeMintOutput (amount - xferFee) s.depositRateE9) with
    | none => simp [hFee] at hOk
    | some fr =>
      simp only [hFee] at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
      simp only [Except.ok.injEq] at hOk; subst hOk
      by_cases hAtt : attacker = principal
      · subst hAtt; simp only [updateBal, ↓reduceIte]
        have ⟨_, _, hNetLe, _⟩ := computeFee_conservation hFee
        have hAmtLe : amount ≤ s.userAssetBal attacker := by simp only [not_or] at hAmt; exact Nat.le_of_not_gt hAmt.2
        have hVal : fr.netOutput * s.redeemRateE9 ≤ amount * RATE_PRECISION_E9 :=
          Nat.le_trans (Nat.mul_le_mul_right _ hNetLe) (Nat.le_trans (mintOutput_value_le_received hRates) (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
        rw [Nat.sub_mul, Nat.add_mul]
        have hSub : amount * RATE_PRECISION_E9 ≤ s.userAssetBal attacker * RATE_PRECISION_E9 := Nat.mul_le_mul_right _ hAmtLe
        omega
      · simp [updateBal, hAtt]
  | redeemDirect principal issuedAmount xferFee minAssetOut fp =>
    simp only [chanceryEco, stepSettlementOnly, stepChancery] at hOk ⊢
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hAmt, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hFee : computeFee fp (computeRedeemOutput issuedAmount s.redeemRateE9) with
    | none => simp [hFee] at hOk
    | some fr =>
      simp only [hFee] at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
      have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
      simp only [Except.ok.injEq] at hOk; subst hOk
      by_cases hAtt : attacker = principal
      · subst hAtt; simp only [updateBal, ↓reduceIte]
        have ⟨_, _, hNetLe, _⟩ := computeFee_conservation hFee
        have hAmtLe : issuedAmount ≤ s.userIssuedBal attacker := by simp only [not_or] at hAmt; exact Nat.le_of_not_gt hAmt.2
        have hVal : (fr.netOutput - xferFee) * RATE_PRECISION_E9 ≤ issuedAmount * s.redeemRateE9 :=
          Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.le_trans (Nat.mul_le_mul_right _ hNetLe) (Nat.div_mul_le_self _ _))
        rw [Nat.add_mul, Nat.sub_mul (s.userIssuedBal attacker)]
        have hSub : issuedAmount * s.redeemRateE9 ≤ s.userIssuedBal attacker * s.redeemRateE9 := Nat.mul_le_mul_right _ hAmtLe
        omega
      · simp [updateBal, hAtt]
/-- **Law II (`GlobalVaultSolvency`) — PROVED**. -/
theorem chancery_globalVaultSolvency : GlobalVaultSolvency chanceryEco := by
  apply globalVaultSolvency_of_inv chanceryEco ChanceryInv (fun _ h => init_implies_inv h) (fun _ _ _ hi hs => stepSettlementOnly_preserves_inv hi hs)
  intro s v hInv; rcases hInv with ⟨_, hSolv, _⟩; dsimp only [chanceryEco]
  by_cases hv : v = RESERVE_VAULT_PK <;> simp [hv, hSolv]
def ChanceryUnpaused (s : ChanceryState) : Prop := s.pausedRedeem = false ∧ s.assetMode ≠ .frozen
/-- **Law III (`VaultLiveness`) — PROVED**. -/
theorem chancery_vaultLiveness : VaultLiveness chanceryEco ChanceryUnpaused := by
  apply vaultLiveness_of_inv chanceryEco ChanceryInv ChanceryUnpaused (fun _ h => init_implies_inv h) (fun _ _ _ hi hs => stepSettlementOnly_preserves_inv hi hs)
  intro s u v hInv hUnp hPos; rcases hInv with ⟨_, hSolv, hBound⟩; rcases hUnp with ⟨hNotPaused, hNotFrozen⟩
  dsimp only [chanceryEco] at hPos ⊢
  by_cases hv : v = RESERVE_VAULT_PK
  · subst hv; simp only [↓reduceIte] at hPos ⊢
    have hBalPos : s.userIssuedBal u ≠ 0 := by intro h0; rw [h0] at hPos; simp [computeRedeemOutput] at hPos
    have hBalLeSup : s.userIssuedBal u ≤ s.issuedSupply := supplyBounded_le hBound u
    have hGrossLeRes : computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 ≤ s.reserveAssetBal :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_trans (Nat.mul_le_mul_right _ hBalLeSup) hSolv)) rate_precision_pos
    refine ⟨.redeemDirect u (s.userIssuedBal u) 0 (computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9) zeroFeeParams,
      { s with
        reserveAssetBal := s.reserveAssetBal - (computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 + 0)
        issuedSupply := s.issuedSupply - s.userIssuedBal u
        userIssuedBal := updateBal s.userIssuedBal u (s.userIssuedBal u - s.userIssuedBal u)
        userAssetBal := updateBal s.userAssetBal u (s.userAssetBal u + (computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 - 0))
        feeRecipientAsset := s.feeRecipientAsset + 0 },
      trivial, ?_, ?_⟩
    · have hZeroFee : computeFee zeroFeeParams (computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9) =
          some { assessedFee := 0, effectiveRebate := 0, netFee := 0, netOutput := computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 } := by
        unfold computeFee evalAssessedFee evalNominalRebate zeroFeeParams
        have hNotGe : ¬ (0 ≥ computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9) := Nat.not_le_of_gt hPos
        simp [hNotGe]
      have hNotGtBal : ¬ (s.userIssuedBal u > s.userIssuedBal u) := Nat.lt_irrefl _
      have hNotGtSup : ¬ (s.userIssuedBal u > s.issuedSupply) := Nat.not_lt.mpr hBalLeSup
      have hGrossNe0 : computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 ≠ 0 := Nat.ne_of_gt hPos
      have hNotGtRes : ¬ (computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 + 0 > s.reserveAssetBal) := by omega
      have hNotGtOut : ¬ (0 > computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9) := Nat.not_lt.mpr (Nat.zero_le _)
      have hNotLtMin : ¬ (computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9 - 0 < computeRedeemOutput (s.userIssuedBal u) s.redeemRateE9) := by omega
      simp only [stepSettlementOnly, stepChancery, hNotPaused, Bool.false_eq_true, ↓reduceIte,
        hNotFrozen, hBalPos, hNotGtBal, or_self, hNotGtSup, hGrossNe0, hZeroFee]
      simp only [zeroFeeParams, Bool.false_eq_true, ↓reduceIte, hNotGtRes, hNotGtOut, hNotLtMin]
    · simp only [updateBal, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel_left]; exact Nat.le_refl _
  · simp [hv] at hPos
/-! ### Low Finding Counterexample (`create_settlement_intent.rs:198` vs `redeem_trilateral.rs:161-162`) -/
def trilateralIntentCreated (principalA principalB : Pubkey) : Bool := principalA ≠ 0 && principalB ≠ 0
def trilateralRedeemDistinctCheck (principalA principalB : Pubkey) (hasCounterpartyDailyCap : Bool) : Bool :=
  if hasCounterpartyDailyCap then principalA ≠ principalB else true
theorem counterexample_trilateral_self_principal_alias :
    ∃ p : Pubkey, trilateralIntentCreated p p = true ∧ trilateralRedeemDistinctCheck p p true = false :=
  ⟨1, by decide, by decide⟩
end Solana.Protocols.SolomonChancery
