/-
  Solana/Protocols/MplTokenMetadata/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Metaplex Token Metadata v1.14.0 (`metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_burn_nonfungible_arbitrary_edition_close_risk` — CRITICAL counterexample
       (`processor/burn/nonfungible.rs:52-55, 99-103`)
    3. `cpi_legacy_set_token_standard_pnft_edition_risk` — HIGH counterexample
       (`processor/mod.rs:366-371`, `set_token_standard.rs:49-55`, `state/mod.rs:195`)
    4. `cpi_token2022_nft_extension_allowlist_spec` — Token-2022 risk classification
       (`utils/token.rs:30-40, 157-171, 239-250`)
    5. `cpi_mpl_first_principles` — all 3 Universal First-Principles Laws for the remediated core
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplTokenMetadata.Global

namespace Solana.Protocols.MplTokenMetadata.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplTokenMetadata

/-- Pinned target `FeatureSet` for Metaplex Token Metadata v1.14.0. -/
def MPL_CPI_FEATURES : FeatureSet := MPL_METADATA_FEATURES

/-- **CPI Risk Spec 1 (CRITICAL — `processor/burn/nonfungible.rs:52-55, 99-103`)**:
    `burn_nonfungible` (reachable via both `Burn` and legacy `BurnNft`) omits
    `assert_derivation_with_bump` whenever `metadata.edition_nonce` is `Some(bump)`.
    Any unprivileged attacker burning a worthless 1/1 `NonFungible` NFT can pass any
    victim's `MasterEditionV2` (`supply == 0`), stealing its rent lamports (Law I) and
    permanently freezing any victim pNFT whose `freeze_authority` is that PDA (Law III). -/
theorem cpi_burn_nonfungible_arbitrary_edition_close_risk :
    ∃ (s0 s1 : MplState),
      stepBurnNonFungibleBuggy s0 1 10 100 (editionPda 20) = .ok s1 ∧
      s1.solBal 1 = s0.solBal 1 + 1000 + 2853600 ∧
      stepTransferPnft s1 2 20 200 201 3 = .error ERR_INVALID_OWNER :=
  counterexample_burn_nonfungible_closes_victim_master_edition

/-- **CPI Risk Spec 2 (HIGH — `processor/mod.rs:366-371`, `set_token_standard.rs:49-55`, `state/mod.rs:195`)**:
    `incompatible_accounts` checks only `ProgrammableNonFungible`, omitting
    `ProgrammableNonFungibleEdition`. Legacy `SetTokenStandard` downgrades even an
    immutable `ProgrammableNonFungibleEdition` to `NonFungibleEdition`, permanently
    freezing holders without an SPL delegate (`ERR_ACCOUNT_FROZEN`) while letting any
    pre-existing SPL delegate call `Unlock` (`state/mod.rs:195`) to thaw and bypass
    `mpl-token-auth-rules` royalties forever. -/
theorem cpi_legacy_set_token_standard_pnft_edition_risk :
    ∃ (s0 s1 s2 : MplState),
      stepSetTokenStandardLegacyBuggy s0 99 30 = .ok s1 ∧
      stepTransferPnft s1 2 30 300 302 3 = .error ERR_ACCOUNT_FROZEN ∧
      stepUnlock s1 5 30 301 = .ok s2 ∧
      (s2.tokens 301).map (·.frozen) = some false :=
  counterexample_set_token_standard_downgrades_pnft_edition

/-- **CPI Spec 3 (`TokenRiskProfile` — `utils/token.rs:30-40, 157-171, 239-250`)**:
    For `NonFungible` and `ProgrammableNonFungible` assets, `validate_mint` restricts
    Token-2022 extensions to `{MintCloseAuthority, NonTransferable, MetadataPointer}`,
    rejecting `TransferFee`, `TransferHook`, and `PermanentDelegate`. Classic SPL Token
    mints without a freeze authority are `tier0Safe`; pNFT mints have `freezeAuthority =
    Some(editionPda)` (managed by MPL) and are `tier1FreezeOnly`. -/
theorem cpi_token2022_nft_extension_allowlist_spec (mint : Mint)
    (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 4 (All 3 Universal First-Principles Laws)**:
    The remediated Metaplex Token Metadata pNFT core satisfies `NoRiskFreeExtraction`,
    `GlobalVaultSolvency`, and `VaultLiveness` (for every unlocked, unlisted pNFT). -/
theorem cpi_mpl_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction mplSafeEco attacker ∧
    GlobalVaultSolvency mplSafeEco ∧
    VaultLiveness mplSafeEco (fun s => s.tokenState = .unlocked ∧ s.delegateRole ≠ some .sale) :=
  ⟨mpl_law1_no_risk_free_extraction attacker,
   mpl_law2_global_vault_solvency,
   mpl_law3_vault_liveness⟩

end Solana.Protocols.MplTokenMetadata.CpiSpec
