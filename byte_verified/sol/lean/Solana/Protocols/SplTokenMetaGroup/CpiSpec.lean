/-
  Solana/Protocols/SplTokenMetaGroup/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for SPL Token Metadata (`solana-program/token-metadata`) & SPL Token Group
  (`solana-program/token-group`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplTokenMetaGroup.Global

namespace Solana.Protocols.SplTokenMetaGroup.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.SplTokenMetaGroup

/-- Pinned target `FeatureSet` for `spl-token-metadata` v1.0.0 & `spl-token-group` v0.7.2 (SBPFv2). -/
def SPL_TOKEN_META_GROUP_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`Solana.Protocols.TokenRisk`) -/

/-- **Risk Tier 0 (`Tier0_Safe`)**: Classic SPL Token and extension-free Token-2022 mints
    are safe when combined with `TokenMetadata` and `TokenGroup` interfaces (callers must still
    verify `mint.owner ∈ {SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_2022_PROGRAM_ID}`). -/
theorem splMetaGroup_tier0_safe (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier

/-- **Risk Tier 4 (`Tier4_PermanentDelegate`)**: Token-2022 mints with `PermanentDelegate`
    remain **AT RISK** regardless of metadata/group immutability (immutable metadata does NOT
    restrict delegate transfers/burns). -/
theorem splMetaGroup_tier4_permanentDelegate_at_risk (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    (classifyMint m).hasPermanentDelegate = true := by
  unfold RiskTier.ofProfile at hTier
  cases hpd : (classifyMint m).hasPermanentDelegate
  · simp only [hpd, Bool.false_eq_true, ↓reduceIte] at hTier
    split at hTier; · cases hTier
    split at hTier; · cases hTier
    split at hTier <;> cases hTier
  · rfl

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-- **CPI Spec 1 (`TokenMetadata::Initialize`)**:
    On success, `metaPk` holds initialized `TokenMetadata` bound to `mintPk` with non-null
    `updateAuthority = some updateAuth`, empty `additionalMetadata`, rent solvency, and
    full frame condition on all unrelated accounts `k ≠ metaPk` and all wallets. -/
theorem cpi_meta_initialize_spec {s s' : MetaGroupWorld}
    {metaPk updateAuth mintPk mintAuth : Pubkey} {mintAuthSigned : Bool} {name symbol uri : String}
    (hOk : stepMetaInitialize s metaPk updateAuth mintPk mintAuth mintAuthSigned name symbol uri = .ok s') :
    (s'.accounts metaPk).metadata = some ⟨some updateAuth, mintPk, name, symbol, uri, []⟩ ∧
    updateAuth ≠ SYSTEM_PROGRAM_ID ∧
    (s'.accounts metaPk).lamports ≥ s'.rentMin (s'.accounts metaPk).space ∧
    (∀ k, k ≠ metaPk → s'.accounts k = s.accounts k) ∧
    s'.wallets = s.wallets := by
  unfold stepMetaInitialize at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨by simp [MetaGroupWorld.setAcc], by assumption,
          by simp [MetaGroupWorld.setAcc]; omega,
          fun k hne => by simp [MetaGroupWorld.setAcc, hne], rfl⟩

/-- **CPI Spec 2 (`TokenMetadata::UpdateAuthority` → Irreversible Immutability)**:
    Setting `newAuth = none` permanently freezes `metaPk`: any subsequent `UpdateField`,
    `RemoveKey`, or `UpdateAuthority` by any signer fails with `ERR_META_IMMUTABLE`. -/
theorem cpi_meta_immutable_lock_spec {s s' : MetaGroupWorld}
    {metaPk currentAuth anyAuth : Pubkey} {currentAuthSigned : Bool}
    {field : MetaField} {val key : String} {idem : Bool} {nextAuth : Option Pubkey}
    (hOk : stepMetaUpdateAuthority s metaPk currentAuth currentAuthSigned none = .ok s') :
    stepMetaUpdateField s' metaPk anyAuth true field val = .error (.ProgramError ERR_META_IMMUTABLE) ∧
    stepMetaRemoveKey s' metaPk anyAuth true key idem = .error (.ProgramError ERR_META_IMMUTABLE) ∧
    stepMetaUpdateAuthority s' metaPk anyAuth true nextAuth = .error (.ProgramError ERR_META_IMMUTABLE) := by
  obtain ⟨hOwn, tm, hM, hk⟩ := withMetaAuth_eq_ok hOk
  injection hk with hs'; subst hs'
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [stepMetaUpdateField, stepMetaRemoveKey, stepMetaUpdateAuthority, withMetaAuth, checkUpdateAuth, MetaGroupWorld.setAcc, hOwn]

/-- **CPI Spec 3 (`TokenMetadata::Emit` Read-Only Frame)**:
    `Emit` requires `ownerProg = metaProg`, never modifies any account or wallet, and
    returns `some tm.packedLen` when called with `(none, none)`. -/
theorem cpi_meta_emit_frame_spec {s s' : MetaGroupWorld} {metaPk : Pubkey}
    (hOk : stepMetaEmit s metaPk none none = .ok s') :
    (s.accounts metaPk).ownerProg = s.metaProg ∧
    (∃ tm, (s.accounts metaPk).metadata = some tm ∧ s'.lastReturnLen = some tm.packedLen) ∧
    s'.accounts = s.accounts ∧
    s'.wallets = s.wallets := by
  unfold stepMetaEmit at hOk; dsimp only at hOk
  esplit hOk
  cases hM : (s.accounts metaPk).metadata with
  | none => simp [hM] at hOk
  | some tm =>
    simp only [hM] at hOk; injection hOk with hs'; subst hs'
    refine ⟨Classical.not_not.mp (by assumption), ⟨tm, rfl, by simp [getSliceLen]⟩, rfl, rfl⟩

/-- **CPI Spec 4 (`TokenGroup::InitializeGroup`)**:
    On success, `groupPk` holds initialized `TokenGroup` with `size = 0 ≤ maxSize ≤ U64_MAX`,
    bound to `mintPk`, and full frame condition on unrelated accounts and all wallets. -/
theorem cpi_group_initialize_spec {s s' : MetaGroupWorld}
    {groupPk mintPk mintAuth : Pubkey} {mintAuthSigned : Bool}
    {updateAuth : Option Pubkey} {maxSize : Nat}
    (hOk : stepGroupInitialize s groupPk mintPk mintAuth mintAuthSigned updateAuth maxSize = .ok s') :
    (s'.accounts groupPk).group = some ⟨updateAuth, mintPk, 0, maxSize⟩ ∧
    maxSize ≤ U64_MAX ∧
    (∀ k, k ≠ groupPk → s'.accounts k = s.accounts k) ∧
    s'.wallets = s.wallets := by
  unfold stepGroupInitialize at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨by simp [MetaGroupWorld.setAcc], by omega,
          fun k hne => by simp [MetaGroupWorld.setAcc, hne], rfl⟩

/-- **CPI Spec 5 (`TokenGroup::InitializeMember`)**:
    On success, `memberPk ≠ groupPk`, group `size` increments by exactly 1 while staying
    `≤ maxSize`, `memberPk` receives `TokenGroupMember` with `memberNumber = oldSize + 1`,
    and all unrelated accounts `k ≠ memberPk, k ≠ groupPk` and all wallets are untouched. -/
theorem cpi_group_initialize_member_spec {s s' : MetaGroupWorld}
    {memberPk memberMintPk memberMintAuth groupPk groupUpdateAuth : Pubkey}
    {memberMintAuthSigned groupUpdateAuthSigned : Bool}
    (hOk : stepGroupInitializeMember s memberPk memberMintPk memberMintAuth groupPk groupUpdateAuth
             memberMintAuthSigned groupUpdateAuthSigned = .ok s') :
    memberPk ≠ groupPk ∧
    (∃ grp, (s.accounts groupPk).group = some grp ∧
            (s'.accounts groupPk).group = some { grp with size := grp.size + 1 } ∧
            grp.size + 1 ≤ grp.maxSize ∧
            (s'.accounts memberPk).member = some ⟨memberMintPk, groupPk, grp.size + 1⟩) ∧
    (∀ k, k ≠ memberPk → k ≠ groupPk → s'.accounts k = s.accounts k) ∧
    s'.wallets = s.wallets := by
  unfold stepGroupInitializeMember at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  obtain ⟨_, grp, hG, hk⟩ := withGroupAuth_eq_ok hOk
  esplit hk; esplit hk; esplit hk; esplit hk
  injection hk with hs'; subst hs'
  have hNe : memberPk ≠ groupPk := by assumption
  have hNeSym : groupPk ≠ memberPk := Ne.symm hNe
  refine ⟨hNe, ⟨grp, hG,
          by simp [MetaGroupWorld.setAcc, hNeSym],
          by omega,
          by simp [MetaGroupWorld.setAcc]⟩,
          fun k h1 h2 => by simp [MetaGroupWorld.setAcc, h1, h2], rfl⟩

end Solana.Protocols.SplTokenMetaGroup.CpiSpec
