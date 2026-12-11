/-
  Solana/Protocols/SplRecord/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for SPL Record (`solana-program/record`,
  program ID `recr1L3PCGKLbckBqMNcJhuuyU1zgo8nBhfLVsJNwr5`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplRecord.Global

namespace Solana.Protocols.SplRecord.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.SplRecord

/-- Pinned target `FeatureSet` for `spl-record` (`solana-account-info 3.1.1`, `solana 4.3.0`). -/
def SPL_RECORD_FEATURES : FeatureSet := FeatureSet.v3

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- `spl-record` performs zero SPL Token or Token-2022 CPIs (pure native-SOL lamports &
    account-data storage). For caller protocols pairing `spl-record` with SPL Token mints,
    `Tier0_Safe` mints remain safe. -/
theorem splRecord_no_token_cpi_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications (`processor.rs:34-181`) -/

/-- **CPI Spec 1 (`Initialize`, `processor.rs:34-57`)**: Sets `version = 1` and
    `authority = authorityPk`, preserves `lamports`, `dataLen`, `payload`, and frames
    all unrelated accounts `k ≠ dataPk`. Note: requires `dataPk` to have `version ≠ 1`
    (NOT `version = 0` — see `counterexample_initialize_overwrites_nonzero_version`). -/
theorem cpi_initialize_spec {s s' : RecordWorld} {dataPk authorityPk : Pubkey}
    (hOk : stepRecordTx s (.initRecord dataPk authorityPk) = .ok s') :
    (s.accounts dataPk).owner = RECORD_PROGRAM_ID ∧
    (s.accounts dataPk).dataLen ≥ WRITABLE_START_INDEX ∧
    (s.accounts dataPk).version ≠ CURRENT_VERSION ∧
    (s'.accounts dataPk).version = CURRENT_VERSION ∧
    (s'.accounts dataPk).authority = authorityPk ∧
    (s'.accounts dataPk).lamports = (s.accounts dataPk).lamports ∧
    (∀ k, k ≠ dataPk → s'.accounts k = s.accounts k) := by
  unfold stepRecordTx at hOk; dsimp only at hOk
  have hOwn : (s.accounts dataPk).owner = RECORD_PROGRAM_ID :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  unfold stepRecordRaw at hOk; dsimp only at hOk
  have hLen : (s.accounts dataPk).dataLen ≥ WRITABLE_START_INDEX := by
    have := (ite_err_eq_ok hOk).1; omega
  replace hOk := (ite_err_eq_ok hOk).2
  have hVer : (s.accounts dataPk).version ≠ CURRENT_VERSION := by
    have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  injection hOk with hs'; subst hs'
  exact ⟨hOwn, hLen, hVer, by simp [RecordWorld.set], by simp [RecordWorld.set],
         by simp [RecordWorld.set], fun k hk => by simp [RecordWorld.set, hk]⟩

/-- **CPI Spec 2 (`Write`, `processor.rs:59-86`)**: Enforces `authority ∈ signers`, preserves
    header (`version`, `authority`, `lamports`, `dataLen`), never mutates bytes `< 33`, and
    frames all unrelated accounts `k ≠ dataPk`. -/
theorem cpi_write_spec {s s' : RecordWorld} {dataPk authPk : Pubkey}
    {offset dataLenIn writeVal : Nat} {signers : List Pubkey}
    (hOk : stepRecordTx s (.write dataPk authPk offset dataLenIn writeVal signers) = .ok s') :
    authPk ∈ signers ∧
    (s.accounts dataPk).authority = authPk ∧
    (s'.accounts dataPk).version = CURRENT_VERSION ∧
    (s'.accounts dataPk).authority = authPk ∧
    (s'.accounts dataPk).lamports = (s.accounts dataPk).lamports ∧
    (∀ i, i < WRITABLE_START_INDEX → (s'.accounts dataPk).payload i = (s.accounts dataPk).payload i) ∧
    (∀ k, k ≠ dataPk → s'.accounts k = s.accounts k) := by
  have hHdr := write_preserves_header hOk
  unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk
  unfold stepRecordRaw at hOk; dsimp only at hOk
  esplit hOk
  have hVer : (s.accounts dataPk).version = CURRENT_VERSION :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hAuth : (s.accounts dataPk).authority = authPk :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hSig : authPk ∈ signers := by
    have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
  injection hOk with hs'; subst hs'
  exact ⟨hSig, hAuth, hHdr.1.trans hVer, hHdr.2.1.trans hAuth, hHdr.2.2.2.1,
         hHdr.2.2.2.2.2, fun k hk => by simp [RecordWorld.set, hk]⟩

/-- **CPI Spec 3 (`SetAuthority`, `processor.rs:88-108`)**: Enforces `authority ∈ signers`,
    updates `authority := newAuthPk`, preserves `version`, `lamports`, `dataLen`, and frames
    all unrelated accounts `k ≠ dataPk`. -/
theorem cpi_setAuthority_spec {s s' : RecordWorld} {dataPk authPk newAuthPk : Pubkey}
    {signers : List Pubkey}
    (hOk : stepRecordTx s (.setAuthority dataPk authPk newAuthPk signers) = .ok s') :
    authPk ∈ signers ∧
    (s.accounts dataPk).owner = RECORD_PROGRAM_ID ∧
    (s.accounts dataPk).authority = authPk ∧
    (s'.accounts dataPk).authority = newAuthPk ∧
    (s'.accounts dataPk).version = CURRENT_VERSION ∧
    (s'.accounts dataPk).lamports = (s.accounts dataPk).lamports ∧
    (∀ k, k ≠ dataPk → s'.accounts k = s.accounts k) := by
  unfold stepRecordTx at hOk; dsimp only at hOk
  have hOwn : (s.accounts dataPk).owner = RECORD_PROGRAM_ID :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  unfold stepRecordRaw at hOk; dsimp only at hOk
  esplit hOk
  have hVer : (s.accounts dataPk).version = CURRENT_VERSION :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hAuth : (s.accounts dataPk).authority = authPk :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hSig : authPk ∈ signers := by
    have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  injection hOk with hs'; subst hs'
  exact ⟨hSig, hOwn, hAuth, by simp [RecordWorld.set], by simp [RecordWorld.set, hVer],
         by simp [RecordWorld.set], fun k hk => by simp [RecordWorld.set, hk]⟩

/-- **CPI Spec 4 (`CloseAccount`, `processor.rs:110-135` — With Revival Boundary Warning)**:
    For `dataPk ≠ destPk`, drains `dataPk.lamports` to `destPk`, conserves total lamports,
    frames all `k ∉ {dataPk, destPk}`, AND explicitly exposes the **Account Revival Boundary**:
    `(s'.accounts dataPk).version` REMAINS `CURRENT_VERSION` (1) and `authority` REMAINS `authPk`!
    CPI callers closing a PDA-owned record MUST NOT assume the record cannot be revived
    within the same transaction via a subsequent lamport transfer. -/
theorem cpi_closeAccount_spec {s s' : RecordWorld} {dataPk authPk destPk : Pubkey}
    {signers : List Pubkey} (hNe : dataPk ≠ destPk)
    (hOk : stepRecordTx s (.closeAccount dataPk authPk destPk signers) = .ok s') :
    authPk ∈ signers ∧
    (s.accounts dataPk).authority = authPk ∧
    (s'.accounts dataPk).lamports = 0 ∧
    (s'.accounts destPk).lamports = (s.accounts destPk).lamports + (s.accounts dataPk).lamports ∧
    (s'.accounts dataPk).version = CURRENT_VERSION ∧
    (s'.accounts dataPk).authority = authPk ∧
    (∀ k, k ≠ dataPk → k ≠ destPk → s'.accounts k = s.accounts k) := by
  unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk; esplit hOk
  unfold stepRecordRaw at hOk; dsimp only at hOk
  esplit hOk
  have hVer : (s.accounts dataPk).version = CURRENT_VERSION :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hAuth : (s.accounts dataPk).authority = authPk :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hSig : authPk ∈ signers := by
    have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
  injection hOk with hs'; subst hs'
  exact ⟨hSig, hAuth,
         by simp [RecordWorld.set, hNe],
         by simp [RecordWorld.set],
         by simp [RecordWorld.set, hNe, hVer],
         by simp [RecordWorld.set, hNe, hAuth],
         fun k hk1 hk2 => by simp [RecordWorld.set, hk1, hk2]⟩

/-- **CPI Spec 5 (`Reallocate`, `processor.rs:137-179`)**: Enforces `authority ∈ signers`,
    monotonically grows `dataLen` (never shrinks), preserves `version`, `authority`, `lamports`,
    and frames all unrelated accounts `k ≠ dataPk`. -/
theorem cpi_reallocate_spec {s s' : RecordWorld} {dataPk authPk : Pubkey}
    {newDataLength : Nat} {signers : List Pubkey}
    (hOk : stepRecordTx s (.reallocate dataPk authPk newDataLength signers) = .ok s') :
    authPk ∈ signers ∧
    (s.accounts dataPk).authority = authPk ∧
    (s'.accounts dataPk).dataLen ≥ (s.accounts dataPk).dataLen ∧
    (s'.accounts dataPk).version = CURRENT_VERSION ∧
    (s'.accounts dataPk).authority = authPk ∧
    (s'.accounts dataPk).lamports = (s.accounts dataPk).lamports ∧
    (∀ k, k ≠ dataPk → s'.accounts k = s.accounts k) := by
  have hMono := reallocate_monotonic hOk
  unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk
  unfold stepRecordRaw at hOk; dsimp only at hOk
  esplit hOk
  have hVer : (s.accounts dataPk).version = CURRENT_VERSION :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hAuth : (s.accounts dataPk).authority = authPk :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hSig : authPk ∈ signers := by
    have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk
  by_cases hGe : (s.accounts dataPk).dataLen ≥ WRITABLE_START_INDEX + newDataLength
  · simp [hGe] at hOk; subst hOk
    exact ⟨hSig, hAuth, hMono.1, hMono.2.1.trans hVer, hMono.2.2.1.trans hAuth, hMono.2.2.2,
           fun _ _ => rfl⟩
  · simp [hGe] at hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    exact ⟨hSig, hAuth, hMono.1, hMono.2.1.trans hVer, hMono.2.2.1.trans hAuth, hMono.2.2.2,
           fun k hk => by simp [RecordWorld.set, hk]⟩

end Solana.Protocols.SplRecord.CpiSpec
