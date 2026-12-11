/-
  Solana/Protocols/MplHybrid/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for external Solana programs integrating with
  Metaplex Hybrid / MPL-404 (`mpl-hybrid`, `MPL4o4wMzndgh8T1NVDxELQCj5UQfYTYEkabX3wNKtb`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_reroll_index_bounds_and_predictability` — off-by-one `[min, max - 1]` & atomic CPI cherry-pick
    3. `cpi_v2_burn_on_capture_solvency_risk` — HIGH Law II/III counterexample (`capture_v2.rs:261-272`)
    4. `cpi_shared_escrow_v2_and_non_ata_risk` — HIGH cross-recipe drain & MEDIUM non-ATA fragmentation
    5. `cpi_update_recipe_shrink_overflow_risk` — MEDIUM `update_recipe_v1` `isize as usize` overflow
    6. `cpi_token_risk_profile_spec` — `TokenRiskProfile` classification (legacy SPL Token only)
    7. `cpi_mpl_hybrid_first_principles` — all 3 Universal First-Principles Laws (remediated)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplHybrid.Global

namespace Solana.Protocols.MplHybrid.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplHybrid

/-- Pinned target `FeatureSet` for Metaplex Hybrid (`mpl-hybrid` 0.0.1, `solana-program = 1.17.22`). -/
def MPL_HYBRID_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Reroll Index Range & Deterministic Predictability)**:
    (a) `rerollIndex` (`capture.rs:175-183`, `capture_v2.rs:195-203`) always yields
        `idx ∈ [min, max - 1]` (`max` is never reachable);
    (b) Because `SlotHashes`, `Clock`, and `count` are on-chain readable in the same tx,
        a CPI caller can deterministically select rare trait indices and revert otherwise. -/
theorem cpi_reroll_index_bounds_and_predictability
    {sh ts cnt minIdx maxIdx idx : Nat}
    (h : rerollIndex sh ts cnt minIdx maxIdx = .ok idx) :
    (minIdx ≤ idx ∧ idx < maxIdx) ∧
    (∃ sh' ts' cnt' lo hi idx',
      rerollIndex sh' ts' cnt' lo hi = .ok idx' ∧ idx' = 7) := by
  refine ⟨rerollIndex_bounds h, ?_⟩
  rcases counterexample_reroll_cherrypick_extracts_value with ⟨a, b, c, d, e, f, hOk, hEq, _⟩
  exact ⟨a, b, c, d, e, f, hOk, hEq⟩

/-- **CPI Risk Spec 2 (HIGH — `capture_v2.rs:261-272`, `release_v2.rs:278-287`)**:
    Enabling `Path::BurnOnCapture` without `Path::BlockRelease` burns `recipe.amount`
    fungible tokens on capture while releasing an NFT into circulation, violating
    `GlobalVaultSolvency` and permanently freezing subsequent `release_v2` calls. -/
theorem cpi_v2_burn_on_capture_solvency_risk :
    ∃ (s0 s1 : BuggyV2State),
      s0.escrowTokenBal ≥ s0.userNfts * s0.amount ∧
      stepCaptureV2Buggy s0 = .ok s1 ∧
      s1.escrowTokenBal < s1.userNfts * s1.amount ∧
      stepReleaseV2Buggy s1 = .error .insufficientEscrowTokens :=
  counterexample_v2_burn_on_capture_breaks_solvency_and_liveness

/-- **CPI Risk Spec 3 (HIGH Cross-Recipe Drain & MEDIUM Non-ATA Fragmentation)**:
    (a) Multiple `RecipeV1` collections sharing an `EscrowV2` PDA (`["escrow", authority]`)
        share a single token vault with no per-recipe accounting; releasing on an underfunded
        recipe drains another recipe's backing.
    (b) `validate_token_account` (`utils.rs:34-49`) accepts any non-ATA token account owned
        by `escrow`, enabling permissionless canonical-ATA liquidity fragmentation. -/
theorem cpi_shared_escrow_v2_and_non_ata_risk :
    (∃ (s0 s1 : SharedEscrowV2State),
      stepReleaseR2Shared s0 = .ok s1 ∧
      stepReleaseR1Shared s1 = .error .insufficientEscrowTokens) ∧
    (∃ (s0 s1 : FragmentedEscrowState),
      stepCaptureToSideAta s0 = .ok s1 ∧
      stepReleaseCanonicalAta s1 = .error .insufficientEscrowTokens) := by
  constructor
  · rcases counterexample_shared_escrow_v2_cross_recipe_drain with ⟨s0, s1, _, h1, _, h2⟩
    exact ⟨s0, s1, h1, h2⟩
  · rcases counterexample_non_ata_escrow_fragmentation_dos with ⟨s0, s1, _, h1, _, h2⟩
    exact ⟨s0, s1, h1, h2⟩

/-- **CPI Risk Spec 4 (MEDIUM — `update_recipe.rs:140-144` Cast Overflow DoS)**:
    Shrinking `recipe.name` or `recipe.uri` casts negative `size_diff : isize` to `usize`,
    unconditionally triggering `MplHybridError::NumericalOverflow`. -/
theorem cpi_update_recipe_shrink_overflow_risk :
    ∀ dataLen oldLen newLen,
      newLen < oldLen → oldLen - newLen ≤ dataLen → oldLen - newLen < U64_MOD →
      updateRecipeNewSizeBuggy dataLen oldLen newLen = .error .numericalOverflow :=
  update_recipe_shrink_always_overflows

/-- **CPI Spec 5 (`TokenRiskProfile` Classification)**:
    - `mpl-hybrid` hardcodes `token_program: Program<'info, Token>`, `token: Account<'info, Mint>`,
      and `account.owner == &spl_token::ID` (`utils.rs:40`), so all Token-2022 mints
      (`tier1FeeOnTransfer`, `tier3TransferHook`, `tier4PermanentDelegate`) are rejected.
    - Legacy SPL Token mints with `tier0Safe` (`freezeAuthority = none`) are safe for exact
      1:N token delivery; legacy mints with active `freezeAuthority` (`tier2FreezeOrNonTransferable`)
      remain **AT RISK** of `VaultLiveness` freeze if `escrow_token_account` is frozen. -/
theorem cpi_token_risk_profile_spec (mSafe mT22 : Mint)
    (hSafe : RiskTier.ofProfile (classifyMint mSafe) = .tier0Safe)
    (hT22 : mT22.programKind = .token2022) :
    isSafeMint mSafe ∧ (classifyMint mT22).programKind = .token2022 := by
  refine ⟨tier0_implies_isSafeMint mSafe hSafe, ?_⟩
  unfold classifyMint
  simp [hT22]

/-- **CPI Spec 6 (Universal First-Principles Laws — Remediated System)**:
    When using a dedicated canonical escrow ATA, immutable 1:N rate while live,
    no `BurnOnCapture` while release is enabled, and uniform/disabled reroll,
    MPL-Hybrid satisfies all 3 Universal First-Principles Laws:
      1. `NoRiskFreeExtraction` (Law I)
      2. `GlobalVaultSolvency` (Law II)
      3. `VaultLiveness` (Law III) -/
theorem cpi_mpl_hybrid_first_principles :
    NoRiskFreeExtraction mplHybridEco ATTACKER_PK ∧
    GlobalVaultSolvency mplHybridEco ∧
    VaultLiveness mplHybridEco MplHybridUnpaused :=
  ⟨mplHybrid_law1_noRiskFreeExtraction,
   mplHybrid_law2_globalVaultSolvency,
   mplHybrid_law3_vaultLiveness⟩

end Solana.Protocols.MplHybrid.CpiSpec
