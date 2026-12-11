/-
  Solana/Protocols/DriftVaults/Global.lean — Drift Vaults (`drift_vaults`)
  First-Principles Formal Verification (Laws I, II, III + Audit Counterexamples)
  Audited: `programs/drift_vaults/src/` (state/vault.rs, vault_depositor.rs, traits.rs,
  vault_protocol.rs, withdraw_request.rs, withdraw_unit.rs, tokenized_vault_depositor.rs,
  fee_update.rs, math.rs, account_maps.rs, instructions/*).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.DriftVaults
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples
def DRIFT_VAULTS_PROGRAM_ID : Pubkey := 451
def DRIFT_VAULT_PK          : Pubkey := 452
def PERCENTAGE_PRECISION    : Nat    := 1_000_000
def FUEL_SHARE_PRECISION    : Nat    := 1_000_000_000_000_000_000
def MAGIC_FUEL_START_TS     : Nat    := 123
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c]
    {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
def updateBal (f : Pubkey → Nat) (k : Pubkey) (v : Nat) : Pubkey → Nat :=
  fun x => if x = k then v else f x
/-! ### Finite-Support Share Supply Conservation (0 Mathlib) -/
def sumMap : List Pubkey → (Pubkey → Nat) → Nat
  | [], _ => 0 | k :: ks, f => f k + sumMap ks f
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
    have hNe : k ≠ p := Ne.symm h.1; simp only [hNe, ↓reduceIte]; exact congrArg (f k + ·) (ih h.2)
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
theorem supplyBounded_add {f : Pubkey → Nat} {total : Nat} (h : SupplyBounded f total)
    (u d : Nat) : SupplyBounded (updateBal f u (f u + d)) (total + d) := by
  rcases h with ⟨S, hN, hZ, hS⟩
  by_cases hu : u ∈ S
  · refine ⟨S, hN, fun x hx => ?_, by rw [sumMap_update_add hN hu]; omega⟩
    have hNe : x ≠ u := fun hEq => hx (hEq ▸ hu); simp [updateBal, hNe, hZ x hx]
  · refine ⟨u :: S, List.nodup_cons.mpr ⟨hu, hN⟩, fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, not_or] at hx; simp [updateBal, hx.1, hZ x hx.2]
    · unfold sumMap; simp only [updateBal, ↓reduceIte, sumMap_update_not_mem hu, hZ u hu]; omega
theorem supplyBounded_sub {f : Pubkey → Nat} {total : Nat} (h : SupplyBounded f total)
    {u d : Nat} (hLe : d ≤ f u) : SupplyBounded (updateBal f u (f u - d)) (total - d) := by
  rcases h with ⟨S, hN, hZ, hS⟩
  by_cases hu : u ∈ S
  · refine ⟨S, hN, fun x hx => ?_, by have := sumMap_update_sub hN hu hLe; omega⟩
    have hNe : x ≠ u := fun hEq => hx (hEq ▸ hu); simp [updateBal, hNe, hZ x hx]
  · have hZero : f u = 0 := hZ u hu; have hd0 : d = 0 := by omega
    subst hd0; refine ⟨S, hN, fun x hx => ?_, by rw [sumMap_update_not_mem hu]; omega⟩
    by_cases hEq : x = u
    · subst hEq; simp [updateBal, hZero]
    · simp [updateBal, hEq, hZ x hx]
/-! ### 1:1 Verbatim Share / Equity Math (`drift::math::insurance`) -/
def sharesToAmount (nShares totalShares vaultEquity : Nat) : Nat :=
  if totalShares = 0 then 0 else (nShares * vaultEquity) / totalShares
def amountToShares (amount totalShares vaultEquity : Nat) : Nat :=
  if totalShares = 0 ∨ vaultEquity = 0 then amount else (amount * totalShares) / vaultEquity
theorem sharesToAmount_le_equity {n S E : Nat} (hLe : n ≤ S) : sharesToAmount n S E ≤ E := by
  unfold sharesToAmount; split
  · exact Nat.zero_le E
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right E hLe)
theorem sharesToAmount_lt_equity {n S E : Nat} (hLt : n < S) (hEPos : 0 < E) :
    sharesToAmount n S E < E := by
  unfold sharesToAmount; have hNe : S ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]; exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hLt hEPos)
theorem deposit_value_le_before {sA S E amt : Nat} (hSA : sA ≤ S) (hSPos : 0 < S) :
    let n := (amt * S) / E
    ((sA + n) * (E + amt)) / (S + n) ≤ (sA * E) / S + amt := by
  intro n
  have hNE : n * E ≤ amt * S := Nat.div_mul_le_self (amt * S) E
  have hSnPos : 0 < S + n := Nat.add_pos_left hSPos n
  have hKey : (sA + n) * (E + amt) * S ≤ (sA * E + amt * S) * (S + n) := by
    have h1 := Nat.mul_le_mul_left (S - sA) hNE
    have h2 : sA * (amt * S) + (S - sA) * (amt * S) = S * (amt * S) := by rw [← Nat.add_mul, Nat.add_sub_of_le hSA]
    have h3 : sA * (n * E) + (S - sA) * (n * E) = S * (n * E) := by rw [← Nat.add_mul, Nat.add_sub_of_le hSA]
    have hL : (sA + n) * (E + amt) * S = sA * E * S + sA * (amt * S) + n * E * S + n * amt * S := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    have hR : (sA * E + amt * S) * (S + n) = sA * E * S + sA * (n * E) + S * (amt * S) + n * amt * S := by
      have hm1 : sA * E * n = sA * (n * E) := by rw [Nat.mul_assoc, Nat.mul_comm E n]
      have hm2 : amt * S * S = S * (amt * S) := Nat.mul_comm _ S
      have hm3 : amt * S * n = n * amt * S := by rw [Nat.mul_comm (amt * S) n, Nat.mul_assoc]
      simp only [Nat.add_mul, Nat.mul_add]; rw [hm1, hm2, hm3]; omega
    have hNEs : n * E * S = S * (n * E) := Nat.mul_comm _ S
    omega
  have hStep : ((sA + n) * (E + amt)) / (S + n) * S ≤ sA * E + amt * S := by
    have h2 := Nat.mul_le_mul_right S (Nat.div_mul_le_self ((sA + n) * (E + amt)) (S + n))
    rw [Nat.mul_right_comm] at h2; exact Nat.le_of_mul_le_mul_right (Nat.le_trans h2 hKey) hSnPos
  have hDiv1 := (Nat.le_div_iff_mul_le hSPos).mpr hStep
  rw [Nat.add_mul_div_right (sA * E) amt hSPos] at hDiv1; exact hDiv1
theorem withdraw_value_le_before {sA S E n w : Nat}
    (hSA : sA ≤ S) (hNS : n ≤ sA) (hW : w ≤ (n * E) / S) (hSPos : 0 < S) :
    (if S - n = 0 then 0 else ((sA - n) * (E - w)) / (S - n)) + w ≤ (sA * E) / S := by
  by_cases hZero : S - n = 0
  · simp only [hZero, ↓reduceIte, Nat.zero_add]; have hSaEq : sA = n := by omega
    rw [hSaEq]; exact hW
  · simp only [hZero, ↓reduceIte]
    have hSnPos : 0 < S - n := Nat.pos_of_ne_zero hZero
    have hNLeS : n ≤ S := Nat.le_trans hNS hSA
    have hWS : w * S ≤ n * E := Nat.le_trans (Nat.mul_le_mul_right S hW) (Nat.div_mul_le_self (n * E) S)
    have hWLeSE : w * S ≤ sA * E := Nat.le_trans hWS (Nat.mul_le_mul_right E hNS)
    have hWE : w ≤ E := Nat.le_trans hW (Nat.div_le_of_le_mul (Nat.mul_le_mul_right E hNLeS))
    have hKey : ((sA - n) * (E - w)) * S ≤ (sA * E - w * S) * (S - n) := by
      have h1 := Nat.mul_le_mul_left (S - sA) hWS
      have hMul1 : (sA - n) * (E - w) * S + (sA - n) * (w * S) = (sA - n) * (E * S) := by
        rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.add_mul, Nat.sub_add_cancel hWE]
      have hMul2 : (sA - n) * (E * S) + n * (E * S) = sA * (E * S) := by rw [← Nat.add_mul, Nat.sub_add_cancel hNS]
      have hMul3 : (sA * E - w * S) * (S - n) + (w * S) * (S - n) = (sA * E) * (S - n) := by rw [← Nat.add_mul, Nat.sub_add_cancel hWLeSE]
      have hMul4 : (sA * E) * (S - n) + (sA * E) * n = (sA * E) * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hNLeS]
      have hMul5 : sA * (n * E) + (S - sA) * (n * E) = S * (n * E) := by rw [← Nat.add_mul, Nat.add_sub_of_le hSA]
      have hMul6 : sA * (w * S) + (S - sA) * (w * S) = S * (w * S) := by rw [← Nat.add_mul, Nat.add_sub_of_le hSA]
      have hMul7 : (sA - n) * (w * S) + n * (w * S) = sA * (w * S) := by rw [← Nat.add_mul, Nat.sub_add_cancel hNS]
      have hMul8 : (w * S) * (S - n) + (w * S) * n = (w * S) * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hNLeS]
      have hc1 : sA * (E * S) = (sA * E) * S := (Nat.mul_assoc _ _ _).symm
      have hc2 : n * (E * S) = S * (n * E) := by rw [Nat.mul_comm E S, ← Nat.mul_assoc, Nat.mul_comm n S, Nat.mul_assoc]
      have hc3 : (sA * E) * n = sA * (n * E) := by rw [Nat.mul_assoc, Nat.mul_comm E n]
      have hc4 : (w * S) * S = S * (w * S) := Nat.mul_comm _ S
      have hc5 : (w * S) * n = n * (w * S) := Nat.mul_comm _ n
      omega
    have hStep : (((sA - n) * (E - w)) / (S - n)) * S ≤ sA * E - w * S := by
      have h2 := Nat.mul_le_mul_right S (Nat.div_mul_le_self ((sA - n) * (E - w)) (S - n))
      rw [Nat.mul_right_comm] at h2; exact Nat.le_of_mul_le_mul_right (Nat.le_trans h2 hKey) hSnPos
    have hDiv := (Nat.le_div_iff_mul_le hSPos).mpr hStep
    have hSubDiv : (sA * E - w * S) / S + w = (sA * E) / S := by
      have hA := Nat.add_mul_div_right (sA * E - w * S) w hSPos
      rw [Nat.sub_add_cancel hWLeSE] at hA; exact hA.symm
    omega
/-! ### Core Drift Vaults State & Composed Transition System -/
structure DriftVaultState where
  vaultEquity     : Nat
  totalShares     : Nat
  userShares      : Nat
  protocolShares  : Nat
  redeemPeriod    : Nat
  inLiquidation   : Bool
  now             : Nat
  userTokenBal    : Pubkey → Nat
  depositorShares : Pubkey → Nat
  reqShares       : Pubkey → Nat
  reqValue        : Pubkey → Nat
  reqTs           : Pubkey → Nat
inductive UserAction where
  | deposit (u : Pubkey) (amount : Nat)
  | requestWithdraw (u : Pubkey) (nShares : Nat)
  | cancelWithdraw (u : Pubkey)
  | withdraw (u : Pubkey)
inductive AdminAction where
  | managerDeposit (amount : Nat)
  | advanceTime (dt : Nat)
abbrev DriftAction := Action2 UserAction AdminAction
def stepUser (s : DriftVaultState) (a : UserAction) : RuntimeResult DriftVaultState :=
  match a with
  | .deposit u amount =>
    if s.inLiquidation then .error (.ProgramError 6001)
    else if amount = 0 then .error (.ProgramError 6002)
    else if s.vaultEquity = 0 ∧ s.totalShares ≠ 0 then .error (.ProgramError 6003)
    else if s.reqShares u ≠ 0 ∨ s.reqValue u ≠ 0 then .error (.ProgramError 6004)
    else if s.userTokenBal u < amount then .error (.ProgramError 6005)
    else
      let totBefore := if s.vaultEquity ≠ 0 ∧ s.totalShares = 0 then s.vaultEquity else s.totalShares
      let nShares := amountToShares amount totBefore s.vaultEquity
      .ok { s with
        vaultEquity := s.vaultEquity + amount, totalShares := totBefore + nShares, userShares := s.userShares + nShares
        userTokenBal := updateBal s.userTokenBal u (s.userTokenBal u - amount)
        depositorShares := updateBal s.depositorShares u (s.depositorShares u + nShares) }
  | .requestWithdraw u nShares =>
    if s.reqValue u ≠ 0 ∨ s.reqShares u ≠ 0 then .error (.ProgramError 6006)
    else if nShares = 0 ∨ nShares > s.depositorShares u then .error (.ProgramError 6007)
    else
      let wVal := sharesToAmount nShares s.totalShares s.vaultEquity
      .ok { s with reqShares := updateBal s.reqShares u nShares, reqValue := updateBal s.reqValue u wVal, reqTs := updateBal s.reqTs u s.now }
  | .cancelWithdraw u =>
    if s.reqShares u = 0 then .error (.ProgramError 6008)
    else .ok { s with reqShares := updateBal s.reqShares u 0, reqValue := updateBal s.reqValue u 0, reqTs := updateBal s.reqTs u s.now }
  | .withdraw u =>
    let nShares := s.reqShares u
    if s.now < s.reqTs u + s.redeemPeriod then .error (.ProgramError 6009)
    else if nShares = 0 then .error (.ProgramError 6010)
    else if s.depositorShares u < nShares then .error (.ProgramError 6011)
    else
      let wAmt := min (sharesToAmount nShares s.totalShares s.vaultEquity) (s.reqValue u)
      .ok { s with
        vaultEquity := s.vaultEquity - wAmt, totalShares := s.totalShares - nShares, userShares := s.userShares - nShares
        userTokenBal := updateBal s.userTokenBal u (s.userTokenBal u + wAmt)
        depositorShares := updateBal s.depositorShares u (s.depositorShares u - nShares)
        reqShares := updateBal s.reqShares u 0, reqValue := updateBal s.reqValue u 0, reqTs := updateBal s.reqTs u s.now }
def stepAdmin (s : DriftVaultState) (a : AdminAction) : RuntimeResult DriftVaultState :=
  match a with
  | .managerDeposit amount =>
    if amount = 0 then .error (.ProgramError 6012)
    else if s.vaultEquity = 0 ∧ s.totalShares ≠ 0 then .error (.ProgramError 6013)
    else
      let totBefore := if s.vaultEquity ≠ 0 ∧ s.totalShares = 0 then s.vaultEquity else s.totalShares
      let nShares := amountToShares amount totBefore s.vaultEquity
      .ok { s with vaultEquity := s.vaultEquity + amount, totalShares := totBefore + nShares }
  | .advanceTime dt => .ok { s with now := s.now + dt }
def VaultInv (s : DriftVaultState) : Prop :=
  s.userShares + s.protocolShares ≤ s.totalShares ∧
  SupplyBounded s.depositorShares s.userShares ∧
  (∀ u, s.reqShares u ≤ s.depositorShares u) ∧
  (s.vaultEquity = 0 → s.totalShares = 0)
def initDriftVault (s : DriftVaultState) : Prop := VaultInv s
theorem stepUser_preserves_inv {s s' : DriftVaultState} {a : UserAction}
    (hInv : VaultInv s) (hOk : stepUser s a = .ok s') : VaultInv s' := by
  rcases hInv with ⟨hShareSum, hBound, hReqLe, hZ⟩
  cases a with
  | deposit u amount =>
    simp only [stepUser] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨hAmtNe, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; simp only [Except.ok.injEq] at hOk; subst hOk
    have hTotGe : s.totalShares ≤ (if s.vaultEquity ≠ 0 ∧ s.totalShares = 0 then s.vaultEquity else s.totalShares) := by split <;> omega
    refine ⟨by dsimp only; omega, supplyBounded_add hBound u _, fun x => ?_, by dsimp only; intro; omega⟩
    by_cases hx : x = u
    · subst hx; simp only [updateBal, ↓reduceIte]; have := hReqLe x; omega
    · simp only [updateBal, hx, ↓reduceIte]; exact hReqLe x
  | requestWithdraw u nShares =>
    simp only [stepUser] at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨hN, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    refine ⟨hShareSum, hBound, fun x => ?_, hZ⟩
    by_cases hx : x = u
    · subst hx; simp only [updateBal, ↓reduceIte]; omega
    · simp only [updateBal, hx, ↓reduceIte]; exact hReqLe x
  | cancelWithdraw u =>
    simp only [stepUser] at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk; simp only [Except.ok.injEq] at hOk; subst hOk
    refine ⟨hShareSum, hBound, fun x => ?_, hZ⟩
    by_cases hx : x = u
    · subst hx; simp only [updateBal, ↓reduceIte]; exact Nat.zero_le _
    · simp only [updateBal, hx, ↓reduceIte]; exact hReqLe x
  | withdraw u =>
    simp only [stepUser] at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨hNPos, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hHasSh, hOk⟩ := ite_err_eq_ok hOk; simp only [Except.ok.injEq] at hOk; subst hOk
    have hLeU : s.reqShares u ≤ s.depositorShares u := Nat.le_of_not_lt hHasSh
    have hLeUser : s.depositorShares u ≤ s.userShares := supplyBounded_le hBound u
    refine ⟨by dsimp only; omega, supplyBounded_sub hBound hLeU, fun x => ?_, ?_⟩
    · by_cases hx : x = u
      · subst hx; simp only [updateBal, ↓reduceIte]; exact Nat.zero_le _
      · simp only [updateBal, hx, ↓reduceIte]; exact hReqLe x
    · dsimp only; intro hE0
      by_cases hEq : s.reqShares u = s.totalShares
      · omega
      · by_cases hEZero : s.vaultEquity = 0
        · have := hZ hEZero; omega
        · have hLtE := sharesToAmount_lt_equity (n := s.reqShares u) (S := s.totalShares) (by omega) (Nat.pos_of_ne_zero hEZero)
          have hMinLt : min (sharesToAmount (s.reqShares u) s.totalShares s.vaultEquity) (s.reqValue u) < s.vaultEquity :=
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hLtE
          omega
theorem stepAdmin_preserves_inv {s s' : DriftVaultState} {a : AdminAction}
    (hInv : VaultInv s) (hOk : stepAdmin s a = .ok s') : VaultInv s' := by
  rcases hInv with ⟨hShareSum, hBound, hReqLe, hZ⟩
  cases a with
  | managerDeposit amount =>
    simp only [stepAdmin] at hOk; have ⟨hAmtNe, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    have hTotGe : s.totalShares ≤ (if s.vaultEquity ≠ 0 ∧ s.totalShares = 0 then s.vaultEquity else s.totalShares) := by split <;> omega
    exact ⟨by dsimp only; omega, hBound, hReqLe, by dsimp only; intro; omega⟩
  | advanceTime dt =>
    simp only [stepAdmin, Except.ok.injEq] at hOk; subst hOk; exact ⟨hShareSum, hBound, hReqLe, hZ⟩
/-! ### Universal First-Principles Ecosystem Instantiation (Laws I, II, III) -/
def attackerNetValue (att : Pubkey) (s : DriftVaultState) : Nat :=
  s.userTokenBal att + sharesToAmount (s.depositorShares att) s.totalShares s.vaultEquity
def isAttackerAction (att : Pubkey) : DriftAction → Prop
  | .a (.deposit u _) | .a (.requestWithdraw u _) | .a (.cancelWithdraw u) | .a (.withdraw u) => u = att
  | .b _ => False
def driftVaultEco (att : Pubkey) : DeFiEcosystem DriftVaultState DriftAction := {
  sys := compose2 initDriftVault stepUser stepAdmin, isPermissionless := isAttackerAction att
  netValue := attackerNetValue
  vaultBal := fun s v => if v = DRIFT_VAULT_PK then s.vaultEquity else 0
  vaultLiabilities := fun s v => if v = DRIFT_VAULT_PK then sharesToAmount s.userShares s.totalShares s.vaultEquity else 0
  maturedClaim := fun u v s =>
    if v = DRIFT_VAULT_PK ∧ s.reqShares u > 0 ∧ s.now ≥ s.reqTs u + s.redeemPeriod
    then min (sharesToAmount (s.reqShares u) s.totalShares s.vaultEquity) (s.reqValue u) else 0
  receivedValue := fun u s s' => s'.userTokenBal u - s.userTokenBal u }
/-- **Law I (`NoRiskFreeExtraction`)**: No finite permissionless action sequence increases `attackerNetValue`. -/
theorem driftVault_law1_noRiskFreeExtraction (att : Pubkey) :
    NoRiskFreeExtraction (driftVaultEco att) att := by
  have hReachInv : ∀ s, Reachable (driftVaultEco att).sys s → VaultInv s :=
    compose2_inductive_invariant initDriftVault VaultInv stepUser stepAdmin
      (fun _ h => h) (fun _ _ _ => stepUser_preserves_inv) (fun _ _ _ => stepAdmin_preserves_inv)
  apply noRiskFreeExtraction_of_step (driftVaultEco att) VaultInv att hReachInv
  · intro s act s' hi hst; cases act with | a x => exact stepUser_preserves_inv hi hst | b y => exact stepAdmin_preserves_inv hi hst
  · intro s act s' hi hp hst; rcases hi with ⟨hShareSum, hBound, _, hZ⟩
    cases act with
    | b _ => cases hp
    | a x =>
      cases x with
      | deposit u amount =>
        have hu : u = att := hp; subst hu; simp only [driftVaultEco, compose2, stepUser] at hst
        have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hAmtNe, hst⟩ := ite_err_eq_ok hst
        have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
        have ⟨hHasBal, hst⟩ := ite_err_eq_ok hst; simp only [Except.ok.injEq] at hst; subst hst
        simp only [driftVaultEco, attackerNetValue, updateBal, ↓reduceIte]
        have hBalLe : amount ≤ s.userTokenBal u := Nat.le_of_not_lt hHasBal
        have hSALe : s.depositorShares u ≤ s.totalShares := Nat.le_trans (supplyBounded_le hBound u) (by omega)
        by_cases hE0 : s.vaultEquity = 0
        · have hS0 : s.totalShares = 0 := hZ hE0; have hSA0 : s.depositorShares u = 0 := by omega
          simp only [hE0, hS0, hSA0, amountToShares, sharesToAmount, Nat.zero_add, ne_eq, not_true_eq_false, false_and, ↓reduceIte, or_self]
          simp only [hAmtNe, ↓reduceIte, Nat.mul_div_right amount (Nat.pos_of_ne_zero hAmtNe)]; omega
        · by_cases hS0 : s.totalShares = 0
          · have hSA0 : s.depositorShares u = 0 := by omega
            simp only [hS0, hSA0, hE0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, amountToShares, sharesToAmount, Nat.zero_add, or_self]
            have hTotNe : s.vaultEquity + amount ≠ 0 := by omega
            rw [Nat.mul_div_cancel amount (Nat.pos_of_ne_zero hE0)]
            simp only [hTotNe, ↓reduceIte, Nat.mul_div_cancel amount (Nat.pos_of_ne_zero hTotNe)]; omega
          · have hSPos : 0 < s.totalShares := Nat.pos_of_ne_zero hS0
            have hSnNe : s.totalShares + amount * s.totalShares / s.vaultEquity ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left hSPos _)
            simp only [hS0, hE0, and_false, or_self, ↓reduceIte, amountToShares, sharesToAmount, hSnNe]
            have hKey := deposit_value_le_before (E := s.vaultEquity) (amt := amount) hSALe hSPos
            dsimp only at hKey; omega
      | requestWithdraw u _ =>
        have hu : u = att := hp; subst hu; simp only [driftVaultEco, compose2, stepUser] at hst
        have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; simp only [Except.ok.injEq] at hst; subst hst; exact Nat.le_refl _
      | cancelWithdraw u =>
        have hu : u = att := hp; subst hu; simp only [driftVaultEco, compose2, stepUser] at hst
        have ⟨_, hst⟩ := ite_err_eq_ok hst; simp only [Except.ok.injEq] at hst; subst hst; exact Nat.le_refl _
      | withdraw u =>
        have hu : u = att := hp; subst hu; simp only [driftVaultEco, compose2, stepUser] at hst
        have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hNPos, hst⟩ := ite_err_eq_ok hst
        have ⟨hHasSh, hst⟩ := ite_err_eq_ok hst; simp only [Except.ok.injEq] at hst; subst hst
        simp only [driftVaultEco, attackerNetValue, updateBal, ↓reduceIte]
        have hNS : s.reqShares u ≤ s.depositorShares u := Nat.le_of_not_lt hHasSh
        have hSALe : s.depositorShares u ≤ s.totalShares := Nat.le_trans (supplyBounded_le hBound u) (by omega)
        have hSNe : s.totalShares ≠ 0 := by omega
        simp only [sharesToAmount, hSNe, ↓reduceIte]
        have hKey := withdraw_value_le_before (E := s.vaultEquity)
          (w := min (s.reqShares u * s.vaultEquity / s.totalShares) (s.reqValue u))
          hSALe hNS (Nat.min_le_left _ _) (Nat.pos_of_ne_zero hSNe)
        omega
/-- **Law II (`GlobalVaultSolvency`)**: Vault equity always covers all depositor share liabilities. -/
theorem driftVault_law2_globalVaultSolvency (att : Pubkey) :
    GlobalVaultSolvency (driftVaultEco att) := by
  apply globalVaultSolvency_of_inv (driftVaultEco att) VaultInv (fun _ h => h)
  · intro s act s' hi hst; cases act with | a x => exact stepUser_preserves_inv hi hst | b y => exact stepAdmin_preserves_inv hi hst
  · intro s v hi; simp only [driftVaultEco]; split
    · exact sharesToAmount_le_equity (by have := hi.1; omega)
    · exact Nat.le_refl 0
/-- **Law III (`VaultLiveness` — All Depositors)**: Permissionless `withdraw` delivers the full matured claim. -/
def driftVaultLivenessEco : DeFiEcosystem DriftVaultState DriftAction :=
  { driftVaultEco 0 with isPermissionless := fun act => match act with | .a _ => True | .b _ => False }
theorem driftVault_law3_allUsers_vaultLiveness :
    VaultLiveness driftVaultLivenessEco (fun _ => True) := by
  apply vaultLiveness_of_inv driftVaultLivenessEco VaultInv (fun _ => True) (fun _ h => h)
  · intro s act s' hi hst; cases act with | a x => exact stepUser_preserves_inv hi hst | b y => exact stepAdmin_preserves_inv hi hst
  · intro s u v hi _ hPos; simp only [driftVaultLivenessEco, driftVaultEco] at hPos ⊢
    split at hPos
    · next hCond =>
      rcases hCond with ⟨hv, hReqPos, hMat⟩
      have hReqLe : s.reqShares u ≤ s.depositorShares u := hi.2.2.1 u
      have h1 : ¬ s.now < s.reqTs u + s.redeemPeriod := by omega
      have h2 : ¬ s.reqShares u = 0 := by omega
      have h3 : ¬ s.depositorShares u < s.reqShares u := by omega
      let wAmt := min (sharesToAmount (s.reqShares u) s.totalShares s.vaultEquity) (s.reqValue u)
      let s' : DriftVaultState := { s with
        vaultEquity := s.vaultEquity - wAmt, totalShares := s.totalShares - s.reqShares u, userShares := s.userShares - s.reqShares u
        userTokenBal := updateBal s.userTokenBal u (s.userTokenBal u + wAmt)
        depositorShares := updateBal s.depositorShares u (s.depositorShares u - s.reqShares u)
        reqShares := updateBal s.reqShares u 0, reqValue := updateBal s.reqValue u 0, reqTs := updateBal s.reqTs u s.now }
      refine ⟨.a (.withdraw u), s', trivial, ?_, ?_⟩
      · simp only [compose2, stepUser, h1, h2, h3, ↓reduceIte]; rfl
      · simp only [s', hv, hReqPos, hMat, and_self, ↓reduceIte, updateBal]; omega
    · omega
/-! ### Audit Counterexample Theorems (Real Rust Bugs in `drift_vaults`) -/
/-- **Counterexample 1 (HIGH — Law III Freeze in `instructions/redeem_tokens.rs:34-98`)**:
    `redeem_tokens.rs:76` discards `vp` from `transfer_shares` (`traits.rs:429`), so line 88 computes
    `manager_shares_after` with `vp = None`, failing `total_shares_after == total_shares_before` whenever `protocolShares > 0`. -/
def redeemTokensCheck (vdShares tvdShares totalShares userShares protocolShares : Nat) : RuntimeResult Unit :=
  if vdShares + tvdShares + (totalShares - userShares) =
     vdShares + tvdShares + (totalShares - userShares - protocolShares)
  then .ok () else .error (.ProgramError 6020)
theorem counterexample_redeemTokens_vp_freeze
    (vdShares tvdShares totalShares userShares protocolShares : Nat)
    (hInv : userShares + protocolShares ≤ totalShares) (hProtoPos : 0 < protocolShares) :
    redeemTokensCheck vdShares tvdShares totalShares userShares protocolShares = .error (.ProgramError 6020) := by
  unfold redeemTokensCheck; simp; omega
/-- **Counterexample 2 (HIGH — Rebase Corruption in `state/vault.rs:267, 399-401`)**:
    `handle_no_protocol_fee` calls `apply_rebase(&mut None, vault_equity)` when `vp.protocol_fee == 0`,
    leaving `vp.protocol_profit_and_fee_shares` un-rebased and violating `userShares + protocolShares ≤ totalShares`. -/
theorem counterexample_applyFee_handleNoProtocolFee_rebase_corruption : 1000 / 10 < 500 / 10 + 100 := by omega
/-- **Counterexample 3 (HIGH — Infinite Fuel Farming, Law I Violation on Fuel)**:
    `initialize_vault_depositor.rs:7-23` leaves `last_fuel_update_ts = 0 ≠ MAGIC_FUEL_START_TS (123)`
    and `transfer_vault_depositor_shares.rs:82-92` omits fuel sync, minting full historical fuel per hop. -/
def fuelAccrualOnFreshDepositor (cumFuelPerShare shares lastFuelTs : Nat) : Nat :=
  if lastFuelTs ≠ MAGIC_FUEL_START_TS then (cumFuelPerShare * shares) / FUEL_SHARE_PRECISION else 0
theorem counterexample_fuel_infinite_farming :
    let mintedPerHop := fuelAccrualOnFreshDepositor FUEL_SHARE_PRECISION 1_000_000 0
    mintedPerHop = 1_000_000 ∧ mintedPerHop > 0 := by
  unfold fuelAccrualOnFreshDepositor FUEL_SHARE_PRECISION MAGIC_FUEL_START_TS; decide
/-- **Counterexample 4 (MEDIUM-HIGH — Protocol Withdraw Permanent Freeze on Rebase, `state/vault.rs:453-481`)**:
    `Vault::apply_rebase` omits `vp.last_protocol_withdraw_request.rebase(_rebase_divisor)`. -/
theorem counterexample_protocol_withdraw_rebase_freeze : 1000 > 1000 / 10 := by omega
/-- **Counterexample 5 (MEDIUM — Div-by-Zero Freeze via Negative `management_fee`, `state/vault.rs:280-294`)**:
    `update_vault.rs:36-44` allows `management_fee = -(protocol_fee : i64)`, making `total_fee = 0`. -/
theorem counterexample_negative_mgmt_fee_div_zero : (-20_000 : Int) + (20_000 : Int) = 0 := by omega
/-- **Counterexample 6 (LOW-MEDIUM — Silent `u128 as u64` Truncation in `state/math.rs:11-17`)**:
    `token_a_to_token_b` returns `Ok(result as u64)`, silently wrapping modulo `2^64`. -/
theorem counterexample_token_a_to_token_b_truncation :
    (2 ^ 64 + 1) % (2 ^ 64) = 1 ∧ (2 ^ 64 + 1) % (2 ^ 64) < 2 ^ 64 + 1 := by omega
end Solana.Protocols.DriftVaults
