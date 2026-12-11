/-
  Solana/Protocols/SplFeatureProposal/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for SPL Feature Proposal (`solana-program/feature-proposal`,
  `Feat1YXHhH6t1juaWF74WLcfv4XoNocjXA6sPWHNgAse`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplFeatureProposal.Global

namespace Solana.Protocols.SplFeatureProposal.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.SplFeatureProposal

/-- Pinned target `FeatureSet` for `spl-feature-proposal` (`solana-program 3.0.0`, `spl-token 9.0`). -/
def SPL_FEATURE_PROPOSAL_FEATURES : FeatureSet := FeatureSet.v3

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- Every proposal mint created by `Propose` (`processor.rs:136-149`) is a classic SPL Token
    mint with `freezeAuthority = none`, placing it strictly in `Tier0_Safe`. -/
theorem splFeatureProposal_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- Token-2022 mints with transfer fees are NOT `Tier0_Safe` (and are rejected by `Propose`,
    which hardcodes `spl_token::id()` at `processor.rs:125, 138`). -/
theorem splFeatureProposal_token2022_at_risk (m : Mint)
    (hKind : m.programKind = .token2022) (hFee : m.extensions.transferFee.isSome = true) :
    RiskTier.ofProfile (classifyMint m) ≠ .tier0Safe := by
  intro h
  simp only [RiskTier.ofProfile, classifyMint, hKind, hFee] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h

/-! ### 2. Caller-Facing CPI Hoare Specifications (`Propose` & `Tally`) -/

/-- **CPI Spec 1 (`Propose`)**: Preserves `FPInv`, creates a `Pending` proposal with exact
    token supply `tokensToMint`, rent-exempt `featureIdPda`, and frames all unrelated proposals,
    mints, and feature-ids. -/
theorem cpi_propose_spec {s s' : FPWorld}
    {funder fp mintPk distPk accPk fidPk sysProg splProg rentSys : Pubkey}
    {tokensToMint : Nat} {criteria : AcceptanceCriteria} {signers : List Pubkey}
    (hInv : FPInv s)
    (hOk : stepFeatureProposal s (.propose funder fp mintPk distPk accPk fidPk sysProg splProg rentSys tokensToMint criteria signers) = .ok s') :
    FPInv s' ∧
    funder ∈ signers ∧ fp ∈ signers ∧
    (s'.proposals fp).status = .pending criteria ∧
    (s'.mints (mintPda fp)).supply = tokensToMint ∧
    (s'.tokens (acceptancePda fp)).amount = 0 ∧
    (s'.featureIds (featureIdPda fp)).lamports ≥ FEATURE_RENT ∧
    (∀ k, k ≠ fp → s'.proposals k = s.proposals k) ∧
    (∀ k, k ≠ fp → s'.featureIds (featureIdPda k) = s.featureIds (featureIdPda k)) := by
  have hInv' := stepFeatureProposal_preserves hInv hOk
  unfold stepFeatureProposal at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk
  have hFunderSig : funder ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  have hFpSig : fp ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  have hM : mintPda fp = mintPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hD : distributorPda fp = distPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hA : acceptancePda fp = accPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hF : featureIdPda fp = fidPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'; subst hM; subst hD; subst hA; subst hF
  refine ⟨hInv', hFunderSig, hFpSig,
          by simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports],
          by simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports],
          by simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports],
          by simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports],
          fun k hne => by simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports, hne],
          fun k hne => by
            have hNeF : featureIdPda k ≠ featureIdPda fp := fun h => hne (pda_inj_fid h)
            simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports, hNeF]⟩

/-- **CPI Spec 2 (`Tally` — Acceptance Path)**: When `Tally` transitions a `Pending` proposal
    to `Accepted`, `s.clock < criteria.deadline`, `acceptance.amount ≥ criteria.tokensRequired`,
    `featureIdPda fp` is assigned to `FEATURE_GATE_PROGRAM_ID`, all tokens/lamports are untouched,
    and all unrelated proposals & feature-ids are framed. -/
theorem cpi_tally_accept_spec {s s' : FPWorld} {fp accPk fidPk sysProg clockSys : Pubkey}
    {criteria : AcceptanceCriteria}
    (hInv : FPInv s)
    (hPend : (s.proposals fp).status = .pending criteria)
    (hNotDead : s.clock < criteria.deadline)
    (hThresh : (s.tokens (acceptancePda fp)).amount ≥ criteria.tokensRequired)
    (hOk : stepFeatureProposal s (.tally fp accPk fidPk sysProg clockSys) = .ok s') :
    FPInv s' ∧
    (s'.proposals fp).status = .accepted (s.tokens (acceptancePda fp)).amount ∧
    (s'.featureIds (featureIdPda fp)).owner = FEATURE_GATE_PROGRAM_ID ∧
    (∀ k, s'.tokens k = s.tokens k) ∧
    (∀ k, s'.lamports k = s.lamports k) ∧
    (∀ k, k ≠ fp → s'.proposals k = s.proposals k) ∧
    (∀ k, k ≠ fp → s'.featureIds (featureIdPda k) = s.featureIds (featureIdPda k)) := by
  have hInv' := stepFeatureProposal_preserves hInv hOk
  unfold stepFeatureProposal at hOk; dsimp only at hOk
  rw [hPend] at hOk; dsimp only at hOk
  esplit hOk
  have hA : acceptancePda fp = accPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hF : featureIdPda fp = fidPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  subst hA; subst hF
  have hND : ¬(s.clock ≥ criteria.deadline) := by omega
  have hNL : ¬((s.tokens (acceptancePda fp)).amount < criteria.tokensRequired) := by omega
  simp only [hND, ↓reduceIte] at hOk
  esplit hOk
  simp only [hNL, ↓reduceIte] at hOk
  esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨hInv',
          by simp [FPWorld.setProposal, FPWorld.setFeatureId],
          by simp [FPWorld.setProposal, FPWorld.setFeatureId],
          fun _ => rfl, fun _ => rfl,
          fun k hne => by simp [FPWorld.setProposal, FPWorld.setFeatureId, hne],
          fun k hne => by
            have hNeF : featureIdPda k ≠ featureIdPda fp := fun h => hne (pda_inj_fid h)
            simp [FPWorld.setProposal, FPWorld.setFeatureId, hNeF]⟩

/-- **CPI Spec 3 (`Tally` — Expiration Path)**: When `s.clock ≥ criteria.deadline`, `Tally`
    transitions `Pending → Expired` without activating `featureIdPda` and frames all other state. -/
theorem cpi_tally_expire_spec {s s' : FPWorld} {fp accPk fidPk sysProg clockSys : Pubkey}
    {criteria : AcceptanceCriteria}
    (hInv : FPInv s)
    (hPend : (s.proposals fp).status = .pending criteria)
    (hDead : s.clock ≥ criteria.deadline)
    (hOk : stepFeatureProposal s (.tally fp accPk fidPk sysProg clockSys) = .ok s') :
    FPInv s' ∧
    (s'.proposals fp).status = .expired ∧
    s'.featureIds = s.featureIds ∧
    s'.tokens = s.tokens ∧
    (∀ k, k ≠ fp → s'.proposals k = s.proposals k) := by
  have hInv' := stepFeatureProposal_preserves hInv hOk
  unfold stepFeatureProposal at hOk; dsimp only at hOk
  rw [hPend] at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk
  simp only [hDead, ↓reduceIte] at hOk
  esplit hOk; injection hOk with hs'; subst hs'
  exact ⟨hInv', by simp [FPWorld.setProposal], rfl, rfl,
         fun k hne => by simp [FPWorld.setProposal, hne]⟩

/-- **CPI Spec 4 (`Tally` Replay Impossibility)**: Once a proposal is `Accepted` or `Expired`,
    any subsequent `Tally` fails deterministically with `.invalidAccountData`. -/
theorem cpi_tally_replay_impossible (s : FPWorld) (fp accPk fidPk sysProg clockSys : Pubkey)
    (hTerm : (∃ n, (s.proposals fp).status = .accepted n) ∨ (s.proposals fp).status = .expired) :
    stepFeatureProposal s (.tally fp accPk fidPk sysProg clockSys) = .error ERR_INVALID_DATA := by
  rcases hTerm with ⟨n, hAcc⟩ | hExp
  · simp [stepFeatureProposal, hAcc]
  · simp [stepFeatureProposal, hExp]

end Solana.Protocols.SplFeatureProposal.CpiSpec
