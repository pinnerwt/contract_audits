/-
  Solana/Protocols/SerumV3/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking Serum DEX v3
  (`9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin`, `serum_dex v0.5.6`) via CPI:
    - Postconditions (`SerumInv`, `coin_vault` & `pc_vault` solvency)
    - Frame conditions on vault pubkeys, mints, oracle prices, and unrelated token accounts
    - `TokenRiskProfile` classification: Serum v3 strictly enforces `spl_token::ID`
      (`state.rs:1464-1487`), rejecting ALL Token-2022 mints (`tier1`..`tier4`) at parse time
    - Pinned `FeatureSet.v0` (`Cargo.toml`: `solana-program = "1.6.18"`, legacy sBPF v0)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SerumV3.Global

namespace Solana.Protocols.SerumV3.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.SerumV3

/-- Pinned target `FeatureSet` for Serum DEX v3 (`solana-program = "1.6.18"`, sBPF v0). -/
def SERUM_V3_FEATURES : FeatureSet := FeatureSet.v0

private theorem ite_err_eq_ok' {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {x : α}
    (h : (if c then .error e else t) = .ok x) : ¬ c ∧ t = .ok x := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

/-- **Token-Account Frame Helper**: `SplToken.transferChecked` never mutates any token account
    `pk` distinct from `srcPk` and `dstPk`. -/
theorem spl_transfer_frame
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ srcPk) (hNeDst : pk ≠ dstPk)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

/-- **CPI Spec 1 (`NewOrderV3`)**: preserves `SerumInv`, both vault solvency bounds,
    and leaves vault pubkeys, mints, and `disabled` flag unchanged. -/
theorem cpi_new_order_v3_spec {w w' : SerumWorld} {isBid : Bool} {d c p : Nat} {t : FeeTier}
    (hInv : SerumInv w) (hOk : stepNewOrderV3 w isBid d c p t = .ok w') :
    SerumInv w' ∧
    totalCoinLiabilities w' ≤ w'.coinVaultBal ∧
    totalPcLiabilities w' ≤ w'.pcVaultBal ∧
    w'.coinVaultPk = w.coinVaultPk ∧ w'.pcVaultPk = w.pcVaultPk ∧
    w'.disabled = w.disabled := by
  have hInv' := serumStep_preserves_inv hInv (a := .newOrderV3 isBid d c p t) hOk
  unfold stepNewOrderV3 at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
  cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
  · obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; cases hOk
    exact ⟨hInv', hInv'.coinVaultSolv, hInv'.pcVaultSolv, rfl, rfl, rfl⟩
  · obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; cases hOk
    exact ⟨hInv', hInv'.coinVaultSolv, hInv'.pcVaultSolv, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`SettleFunds`)**: preserves `SerumInv`, both vault solvency bounds,
    works even when `disabled = true`, and leaves vault pubkeys and `disabled` unchanged. -/
theorem cpi_settle_funds_spec {w w' : SerumWorld} {forAtt hasRef : Bool}
    (hInv : SerumInv w) (hOk : stepSettleFunds w forAtt hasRef = .ok w') :
    SerumInv w' ∧
    totalCoinLiabilities w' ≤ w'.coinVaultBal ∧
    totalPcLiabilities w' ≤ w'.pcVaultBal ∧
    w'.coinVaultPk = w.coinVaultPk ∧ w'.pcVaultPk = w.pcVaultPk ∧
    w'.disabled = w.disabled := by
  have hInv' := serumStep_preserves_inv hInv (a := .settleFunds forAtt hasRef) hOk
  unfold stepSettleFunds at hOk
  cases forAtt <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
  · obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; cases hOk
    exact ⟨hInv', hInv'.coinVaultSolv, hInv'.pcVaultSolv, rfl, rfl, rfl⟩
  · obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; cases hOk
    exact ⟨hInv', hInv'.coinVaultSolv, hInv'.pcVaultSolv, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`ConsumeEvents`)**: preserves `SerumInv`, never moves vault tokens,
    and leaves vault pubkeys and `disabled` unchanged. -/
theorem cpi_consume_events_spec {w w' : SerumWorld}
    (hInv : SerumInv w) (hOk : stepConsumeEvents w = .ok w') :
    SerumInv w' ∧
    w'.coinVaultBal = w.coinVaultBal ∧ w'.pcVaultBal = w.pcVaultBal ∧
    w'.coinVaultPk = w.coinVaultPk ∧ w'.pcVaultPk = w.pcVaultPk := by
  have hInv' := serumStep_preserves_inv hInv (a := .consumeEvents) hOk
  unfold stepConsumeEvents at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; cases hOk
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`SendTake`)**: preserves `SerumInv` and vault solvency, while
    strictly increasing `strandedRefRebates` whenever `referrerRebate (takerFee t p) > 0`. -/
theorem cpi_send_take_spec {w w' : SerumWorld} {isBid : Bool} {c p : Nat} {t : FeeTier}
    (hInv : SerumInv w) (hOk : stepSendTake w isBid c p t = .ok w') :
    SerumInv w' ∧
    totalCoinLiabilities w' ≤ w'.coinVaultBal ∧
    totalPcLiabilities w' ≤ w'.pcVaultBal ∧
    strandedRefRebates w' = strandedRefRebates w + referrerRebate (takerFee t p) := by
  have hInv' := serumStep_preserves_inv hInv (a := .sendTake isBid c p t) hOk
  unfold stepSendTake at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
  cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
  · obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; cases hOk
    refine ⟨hInv', hInv'.coinVaultSolv, hInv'.pcVaultSolv, ?_⟩
    unfold strandedRefRebates claimableRefRebates at *; dsimp only
    have hB := hInv.refRebateBound; unfold claimableRefRebates at hB; omega
  · obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok' hOk; cases hOk
    refine ⟨hInv', hInv'.coinVaultSolv, hInv'.pcVaultSolv, ?_⟩
    unfold strandedRefRebates claimableRefRebates at *; dsimp only
    have hB := hInv.refRebateBound; unfold claimableRefRebates at hB; omega

/-! ### Token-2022 Risk Tier Classification (`TokenRiskProfile`) -/

/-- Classic SPL Token mints (`programKind = .splToken`, `freezeAuthority = none`) are allowed
    by Serum v3 and classified `Tier0_Safe`. -/
theorem spl_token_is_serum_allowed_and_tier0 (m : Mint)
    (hSpl : m.programKind = .splToken) (hNoFreeze : m.freezeAuthority = none) :
    isSerumAllowedMint m = true ∧ RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
  constructor
  · unfold isSerumAllowedMint; rw [hSpl]
  · unfold classifyMint; simp [hSpl, hNoFreeze, RiskTier.ofProfile]

/-- Every Token-2022 mint (regardless of extensions: `Tier1_FeeOnTransfer`, `Tier3_TransferHook`,
    `Tier4_PermanentDelegate`) is structurally rejected by Serum v3 (`state.rs:1464-1487`). -/
theorem token2022_rejected_by_serum (m : Mint) (hT22 : m.programKind = .token2022) :
    isSerumAllowedMint m = false := by
  unfold isSerumAllowedMint; rw [hT22]

end Solana.Protocols.SerumV3.CpiSpec
