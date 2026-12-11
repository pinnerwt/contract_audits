/-
  Solana/Protocols/MagicBlockBolt/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for MagicBlock BOLT ECS (`world`, `bolt-component`, `bolt-system`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MagicBlockBolt.Global

namespace Solana.Protocols.MagicBlockBolt.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.MagicBlockBolt

/-- Pinned target `FeatureSet` for MagicBlock BOLT ECS (`solana-program ^2`, SBPFv2). -/
def MAGICBLOCK_BOLT_FEATURES : FeatureSet := FeatureSet.v2

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- BOLT ECS `world` manages SOL rent & arbitrary component PDAs; custom BOLT systems
    that custody classic SPL Token mints without a freeze authority are `Tier0_Safe`. -/
theorem magicBlockBolt_classic_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- Any Token-2022 mint with transfer fees is **AT RISK** (not `Tier0_Safe`) when used
    inside BOLT custom systems without explicit fee-adjusted accounting. -/
theorem magicBlockBolt_token2022_at_risk (m : Mint)
    (hKind : m.programKind = .token2022) (hFee : m.extensions.transferFee.isSome = true) :
    RiskTier.ofProfile (classifyMint m) ≠ .tier0Safe := by
  intro h
  simp only [RiskTier.ofProfile, classifyMint, hKind, hFee] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h

/-! ### 2. Caller-Facing CPI Hoare Specifications (`stepBoltHardened`) -/

/-- **CPI Spec 1 (`initComponent`)**: Preserves `BoltHardenedInv`, requires uninitialized
    target `compPk`, sets `authority` & `lamports = COMP_RENT`, debits `payer`, and frames
    all unrelated components, worlds, and lamport balances. -/
theorem cpi_initComponent_spec {s s' : BoltState} {payer compPk entityPk authority : Pubkey} {isSig : Bool}
    (hInv : BoltHardenedInv s)
    (hOk : stepBoltHardened s (.initComponent payer compPk entityPk authority isSig) = .ok s') :
    BoltHardenedInv s' ∧
    (s.components compPk).initialized = false ∧
    (s'.components compPk).initialized = true ∧
    (s'.components compPk).authority = authority ∧
    (s'.components compPk).lamports = COMP_RENT ∧
    s'.lamports payer + COMP_RENT = s.lamports payer ∧
    (∀ k, k ≠ compPk → s'.components k = s.components k) ∧
    (∀ k, s'.worlds k = s.worlds k) ∧
    (∀ k, k ≠ payer → s'.lamports k = s.lamports k) := by
  have hInv' := stepBoltHardened_preserves_inv hInv hOk
  unfold stepBoltHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk
  have hNotInit : (s.components compPk).initialized = false := by
    have := (ite_err_eq_ok hOk).1; cases hc : (s.components compPk).initialized <;> simp_all
  replace hOk := (ite_err_eq_ok hOk).2
  have hGe : ¬ s.lamports payer < COMP_RENT := (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
  refine ⟨hInv', hNotInit, by simp [BoltState.setComp], by simp [BoltState.setComp],
          by simp [BoltState.setComp], by simp [BoltState.setComp, BoltState.setLamports]; omega,
          fun k hne => by simp [BoltState.setComp, BoltState.setLamports, hne],
          fun _ => rfl,
          fun k hne => by simp [BoltState.setComp, BoltState.setLamports, hne]⟩

/-- **CPI Spec 2 (`apply`)**: Preserves `BoltHardenedInv`, binds `worldPk = worldPda comp.worldId`,
    updates `data := newData`, strictly preserves `comp.authority` & `comp.lamports`,
    and frames all unrelated components, worlds, and lamports. -/
theorem cpi_apply_spec {s s' : BoltState} {worldPk boltSystem authority compPk newAuth : Pubkey} {newData : Nat}
    (hInv : BoltHardenedInv s)
    (hOk : stepBoltHardened s (.apply worldPk boltSystem authority compPk newData newAuth) = .ok s') :
    BoltHardenedInv s' ∧
    worldPk = worldPda (s.components compPk).worldId ∧
    (s'.components compPk).data = newData ∧
    (s'.components compPk).authority = (s.components compPk).authority ∧
    (s'.components compPk).lamports = (s.components compPk).lamports ∧
    (∀ k, k ≠ compPk → s'.components k = s.components k) ∧
    (∀ k, s'.worlds k = s.worlds k) ∧
    (∀ k, s'.lamports k = s.lamports k) := by
  have hInv' := stepBoltHardened_preserves_inv hInv hOk
  unfold stepBoltHardened at hOk; dsimp only at hOk
  esplit hOk
  have hBind : worldPk = worldPda (s.components compPk).worldId := Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
  refine ⟨hInv', hBind, by simp [BoltState.setComp], by simp [BoltState.setComp],
          by simp [BoltState.setComp],
          fun k hne => by simp [BoltState.setComp, hne],
          fun _ => rfl, fun _ => rfl⟩

/-- **CPI Spec 3 (`destroyComponent`)**: Preserves `BoltHardenedInv`, closes `compPk`,
    transfers `comp.lamports` to `receiver`, and frames all unrelated components, worlds,
    and lamports. -/
theorem cpi_destroyComponent_spec {s s' : BoltState} {authority receiver entityPk compPk : Pubkey}
    (hInv : BoltHardenedInv s)
    (hOk : stepBoltHardened s (.destroyComponent authority receiver entityPk compPk) = .ok s') :
    BoltHardenedInv s' ∧
    (s'.components compPk).initialized = false ∧
    s'.lamports receiver = s.lamports receiver + (s.components compPk).lamports ∧
    (∀ k, k ≠ compPk → s'.components k = s.components k) ∧
    (∀ k, s'.worlds k = s.worlds k) ∧
    (∀ k, k ≠ receiver → s'.lamports k = s.lamports k) := by
  have hInv' := stepBoltHardened_preserves_inv hInv hOk
  unfold stepBoltHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
  refine ⟨hInv', by simp [BoltState.setComp], by simp [BoltState.setComp, BoltState.setLamports],
          fun k hne => by simp [BoltState.setComp, BoltState.setLamports, hne],
          fun _ => rfl,
          fun k hne => by simp [BoltState.setComp, BoltState.setLamports, hne]⟩

/-- **CPI Spec 4 (`removeAuthority`)**: Preserves `BoltHardenedInv`, refunds exact excess rent
    from `worldPda worldId` to `authority` (conserving `world.lamports + authority.lamports`),
    and frames all unrelated worlds, components, and lamports. -/
theorem cpi_removeAuthority_spec {s s' : BoltState} {worldId : Nat} {authority authToDel : Pubkey}
    (hInv : BoltHardenedInv s)
    (hOk : stepBoltHardened s (.removeAuthority worldId authority authToDel) = .ok s') :
    BoltHardenedInv s' ∧
    (s'.worlds (worldPda worldId)).lamports + s'.lamports authority =
      (s.worlds (worldPda worldId)).lamports + s.lamports authority ∧
    (∀ k, k ≠ worldPda worldId → s'.worlds k = s.worlds k) ∧
    (∀ k, s'.components k = s.components k) ∧
    (∀ k, k ≠ authority → s'.lamports k = s.lamports k) := by
  have hInv' := stepBoltHardened_preserves_inv hInv hOk
  unfold stepBoltHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
  refine ⟨hInv', by simp [BoltState.setWorld, BoltState.setLamports]; omega,
          fun k hne => by simp [BoltState.setWorld, BoltState.setLamports, hne],
          fun _ => rfl,
          fun k hne => by simp [BoltState.setWorld, BoltState.setLamports, hne]⟩

end Solana.Protocols.MagicBlockBolt.CpiSpec
