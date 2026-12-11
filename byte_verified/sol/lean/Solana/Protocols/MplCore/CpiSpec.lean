/-
  Solana/Protocols/MplCore/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Metaplex Core (`CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d`, native Rust):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_collect_and_royalties_spec` — protocol fee 50/50 split conservation & royalties BP bound
    3. `cpi_transfer_freeze_execute_bypass_risk` — HIGH counterexample (`transfer.rs:101-112`)
    4. `cpi_revoke_permanent_freeze_bypass_risk` — HIGH counterexample (`permanent_freeze_delegate.rs:41-90`)
    5. `cpi_perm_burn_group_brick_risk` — MEDIUM Law III counterexample (`permanent_burn_delegate.rs:41-52`)
    6. `cpi_token_risk_native_sol_spec` — `mpl-core` uses native SOL lamports (no direct SPL/T22 vault)
    7. `cpi_mpl_core_first_principles` — all 3 Universal First-Principles Laws for the remediated core
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplCore.Global

namespace Solana.Protocols.MplCore.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplCore

/-- Pinned target `FeatureSet` for Metaplex Core (`mpl-core` v0.2.0). -/
def MPL_CORE_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Fee Split Conservation & Royalties Bounds)**:
    `collect` (`processor/collect.rs:43-85`) preserves total lamports (`split1 + split2 + rentMin = lamports`)
    and never drops an account below `rentMin`; `validate_royalties` (`royalties.rs:79-92`) enforces `bp ≤ 10000`. -/
theorem cpi_collect_and_royalties_spec
    {lamports rentMin s1 s2 rem bp : Nat} {ps : List Nat}
    (hCol : calcCollectSplit lamports rentMin = .ok (s1, s2, rem))
    (hRoy : validateRoyalties bp ps = .ok ()) :
    s1 + s2 + rem = lamports ∧ rem = rentMin ∧ bp ≤ 10000 := by
  have ⟨hSum, hRem, _⟩ := calcCollectSplit_conserves hCol
  exact ⟨hSum, hRem, validateRoyalties_bp_le hRoy⟩

/-- **CPI Risk Spec 2 (HIGH — `transfer.rs:101-112` + `freeze_execute.rs:42-105`)**:
    `transfer` unconditionally resets every owner-managed plugin's authority to `Authority::Owner`,
    bypassing both delegated `FreezeExecute { frozen: true }` and `Authority::None` immutability via
    a permissionless self-transfer, and leaks 32 trailing bytes when shrinking `Address` → `Owner`. -/
theorem cpi_transfer_freeze_execute_bypass_risk :
    ∃ (sAddr s1 s2 sNone s1' s2' : BuggyCoreState),
      stepExecuteCheck sAddr 10 = .error .invalidAuthority ∧
      stepTransferBuggy sAddr 10 10 = .ok s1 ∧
      s1.freezeExecAuthority = .owner ∧
      s1.liveDataLen + 32 = s1.accountDataLen ∧
      stepUpdateFreezeExec s1 10 false = .ok s2 ∧
      stepExecuteCheck s2 10 = .ok () ∧
      stepTransferBuggy sNone 10 10 = .ok s1' ∧
      s1'.freezeExecAuthority = .owner ∧
      stepUpdateFreezeExec s1' 10 false = .ok s2' ∧
      stepExecuteCheck s2' 10 = .ok () := by
  rcases counterexample_transfer_bypasses_freeze_execute_and_authority_none with
    ⟨hBlk, ⟨s1, s2, hT1, hA1, hLeak, hU1, hE1⟩, ⟨s1', s2', hT2, hA2, hU2, hE2⟩⟩
  exact ⟨_, s1, s2, _, s1', s2', hBlk, hT1, hA1, hLeak, hU1, hE1, hT2, hA2, hU2, hE2⟩

/-- **CPI Risk Spec 3 (HIGH — `permanent_freeze_delegate.rs:41-90` + `revoke_plugin_authority.rs:65-104`)**:
    `PermanentFreezeDelegate` and `PermanentFreezeExecute` omit `validate_revoke_plugin_authority`.
    While frozen under a third-party delegate (`Address`), `UpdateAuthority` can revoke authority
    and immediately unfreeze the asset. -/
theorem cpi_revoke_permanent_freeze_bypass_risk :
    ∃ (s0 s1 s2 s3 : BuggyCoreState),
      stepTransferBuggy s0 10 99 = .error .invalidAuthority ∧
      stepRevokePermFreezeBuggy s0 20 = .ok s1 ∧
      s1.permFreezeAuthority = .updateAuthority ∧
      stepUpdatePermFreeze s1 20 false = .ok s2 ∧
      stepTransferBuggy s2 10 99 = .ok s3 ∧
      s3.owner = 99 := by
  rcases counterexample_revoke_bypasses_permanent_freeze_delegate with
    ⟨hBlk, s1, s2, s3, hRev, hAuth, hUnf, hTr, hOwn⟩
  exact ⟨_, s1, s2, s3, hBlk, hRev, hAuth, hUnf, hTr, hOwn⟩

/-- **CPI Risk Spec 4 (MEDIUM — Law III `VaultLiveness`: `permanent_burn_delegate.rs:41-52` + `close_group.rs:48-54`)**:
    `PermanentBurnDelegate` returns `ForceApproved` before `Groups::validate_burn` runs, burning a
    group-member asset while leaving its pubkey in `GroupV1.assets`. `remove_assets_from_group_v1`
    and `close_group_v1` then permanently fail. -/
theorem cpi_perm_burn_group_brick_risk :
    ∃ (s0 s1 : BuggyCoreState),
      stepBurnBuggy s0 20 = .ok s1 ∧
      s1.assetUninitialized = true ∧
      s1.inGroup = true ∧
      stepRemoveAssetFromGroup s1 = .error .deserializationError ∧
      stepCloseGroup s1 = .error .groupMustBeEmpty := by
  rcases counterexample_perm_burn_bricks_group_liveness with
    ⟨s1, hB, hUn, hGrp, hRem, hCls⟩
  exact ⟨_, s1, hB, hUn, hGrp, hRem, hCls⟩

/-- **CPI Spec 5 (`TokenRiskProfile` Classification)**:
    `mpl-core` does not directly custody SPL Token or Token-2022 mints (rent and protocol fees are
    held in native SOL lamports). External programs invoked via `execute` (`processor/execute.rs:134-168`)
    with the `asset_signer` PDA inherit the `RiskTier` of whatever mints they interact with; classic
    SPL Token mints without a freeze authority are `tier0Safe`. -/
theorem cpi_token_risk_native_sol_spec (mint : Mint)
    (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 6 (All 3 Universal First-Principles Laws)**:
    The remediated `mpl-core` transition system satisfies `NoRiskFreeExtraction`,
    `GlobalVaultSolvency`, and `VaultLiveness`. -/
theorem cpi_mpl_core_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction (mplCoreEco attacker) attacker ∧
    GlobalVaultSolvency (mplCoreEco attacker) ∧
    VaultLiveness (mplCoreEco attacker) (fun s => s.assetBurned = false ∧ s.frozen = false) :=
  ⟨mpl_core_law1_no_risk_free_extraction attacker,
   mpl_core_law2_global_vault_solvency attacker,
   mpl_core_law3_vault_liveness attacker⟩

end Solana.Protocols.MplCore.CpiSpec
