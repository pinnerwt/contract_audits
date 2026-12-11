/-
  Solana/Protocols/MplBubblegum/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Metaplex Bubblegum (`BGUMAp9Gq7iTEuizy4pqaxsTyUCBK68MDfK752saRPUY`, Anchor 0.29.0):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_voucher_no_double_decompress_spec` — Voucher PDA exclusivity & replay prevention
    3. `cpi_set_collection_v2_permanent_freeze_strand_risk` — MEDIUM Law III counterexample
       (`processor/set_collection.rs:147-155, 189-213` + `processor/freeze.rs:96-124`)
    4. `cpi_transfer_v2_stale_asset_freeze_risk` — LOW counterexample
       (`processor/transfer.rs:194-203, 233-244` + `processor/freeze.rs:113-124`)
    5. `cpi_decompress_v1_spl_token_tier0_only_spec` — classic SPL Token pinning (`decompress.rs:71, 199`)
    6. `cpi_mpl_bubblegum_first_principles` — all 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplBubblegum.Global

namespace Solana.Protocols.MplBubblegum.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplBubblegum

/-- Pinned target `FeatureSet` for Metaplex Bubblegum (`mpl-bubblegum` v0.12.0). -/
def MPL_BUBBLEGUM_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Voucher PDA Exclusivity & No Double-Decompress)**:
    Across every reachable state of `mpl-bubblegum`, a leaf can be decompressed at most once
    (`decompressedCount ≤ 1`) and any replay of `decompress_v1` after decompression fails
    with `.invalidAccountData` because the `Voucher` PDA is closed and the Merkle leaf is zeroed. -/
theorem cpi_voucher_no_double_decompress_spec (attacker : Pubkey) :
    ∀ s, Reachable (bubblegumEco attacker).sys s →
      s.decompressedCount ≤ 1 ∧
      (s.leafStatus = .decompressed →
        ∀ o h t, stepBubblegum s (.decompressV1 o h t) = .error (.ProgramError ERR_VOUCHER_INACTIVE)) :=
  bubblegum_no_double_decompress attacker

/-- **CPI Risk Spec 2 (MEDIUM — Law III Permanent Freeze, `set_collection.rs:147-155, 189-213` + `freeze.rs:96-124`)**:
    Removing a `permanent_lvl_frozen` V2 cNFT from its MPL Core collection via `set_collection_v2(..., None)`
    sets `collection = none` without clearing `permanent_lvl_frozen`. Once outside a collection,
    `thaw_v2` can NEVER clear `permanent_lvl_frozen`, permanently blocking `transfer_v2`, `burn_v2`, and `delegate_v2`. -/
theorem cpi_set_collection_v2_permanent_freeze_strand_risk :
    ∃ (s0 s1 s2 : V2LeafState),
      stepProcessFreezeV2 s0 30 (some 100) true = .ok s1 ∧
      stepSetCollectionV2Buggy s1 20 none = .ok s2 ∧
      s2.collection = none ∧
      s2.flags.permanentLvlFrozen = true ∧
      (∀ auth col s3, stepProcessFreezeV2 s2 auth col false = .ok s3 →
        s3.flags.permanentLvlFrozen = true) ∧
      stepTransferV2Exact s2 10 11 none = .error .assetIsFrozen ∧
      stepBurnV2Exact s2 10 none = .error .assetIsFrozen ∧
      stepDelegateV2Exact s2 10 12 = .error .assetIsFrozen := by
  rcases counterexample_set_collection_removal_strands_permanent_freeze with
    ⟨s1, s2, h1, h2, hCol, hFrz, hThaw, hTr, hBn, hDl⟩
  exact ⟨_, s1, s2, h1, h2, hCol, hFrz, hThaw, hTr, hBn, hDl⟩

/-- **CPI Risk Spec 3 (LOW — Stale `asset_lvl_frozen`, `transfer.rs:194-203, 233-244` + `freeze.rs:113-124`)**:
    When `PermanentTransferDelegate` force-transfers an `asset_lvl_frozen` V2 cNFT, `leaf_delegate`
    is reset to `new_leaf_owner` while `asset_lvl_frozen` remains `true`; if `new_leaf_owner` is also
    the collection's `permanent_freeze_delegate`, `thaw_v2` takes `ForceApproved` and leaves `asset_lvl_frozen = true`. -/
theorem cpi_transfer_v2_stale_asset_freeze_risk :
    ∃ (s0 s1 s2 s3 : V2LeafState),
      stepProcessFreezeV2 s0 15 (some 100) true = .ok s1 ∧
      stepTransferV2Exact s1 40 30 (some 100) = .ok s2 ∧
      s2.owner = 30 ∧ s2.delegate = 30 ∧ s2.flags.assetLvlFrozen = true ∧
      stepTransferV2Exact s2 30 11 (some 100) = .error .assetIsFrozen ∧
      stepProcessFreezeV2 s2 30 (some 100) false = .ok s3 ∧
      s3.flags.assetLvlFrozen = true := by
  rcases counterexample_force_transfer_leaves_stale_asset_freeze with
    ⟨s1, s2, s3, h1, h2, hOw, hDl, hFrz, hTr, hTh, hSt⟩
  exact ⟨_, s1, s2, s3, h1, h2, hOw, hDl, hFrz, hTr, hTh, hSt⟩

/-- **CPI Spec 4 (`TokenRiskProfile` Classic SPL Token Pinning)**:
    `decompress_v1` pins `Program<'info, Token>` (`processor/decompress.rs:71`) and explicitly rejects
    `TokenProgramVersion::Token2022` (`processor/decompress.rs:199`). Decompressed cNFT mints are
    classic SPL Token mints (`tier0Safe` when freeze authority is transferred to `MasterEdition`). -/
theorem cpi_decompress_v1_spl_token_tier0_only_spec (mint : Mint)
    (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 5 (All 3 Universal First-Principles Laws)**:
    The Bubblegum core state machine satisfies `NoRiskFreeExtraction`, `GlobalVaultSolvency`,
    and `VaultLiveness` (for V2 protocol fee collection) for any unprivileged `attacker ≠ COLLECT_RECIPIENT_KEY`. -/
theorem cpi_mpl_bubblegum_first_principles (attacker : Pubkey)
    (hNe : attacker ≠ COLLECT_RECIPIENT_KEY) :
    NoRiskFreeExtraction (bubblegumEco attacker) attacker ∧
    GlobalVaultSolvency (bubblegumEco attacker) ∧
    VaultLiveness (bubblegumEco attacker) (fun _ => True) :=
  ⟨bubblegum_law1_no_risk_free_extraction attacker,
   bubblegum_law2_global_vault_solvency attacker,
   bubblegum_law3_vault_liveness attacker hNe⟩

end Solana.Protocols.MplBubblegum.CpiSpec
