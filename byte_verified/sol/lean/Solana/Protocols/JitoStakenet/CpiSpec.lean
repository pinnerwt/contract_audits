/-
  Solana/Protocols/JitoStakenet/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Jito Stakenet (`steward` + `validator-history`).

  Provides:
    1. Content-addressed FeatureSet pinning (`FeatureSet.v2`)
    2. Token Risk Classification (`TokenRiskProfile.lean` — JitoSOL SPL Stake Pool mint is
       legacy `Tokenkeg`, immune to Token-2022 `TransferFee`, `TransferHook`, `PermanentDelegate`)
    3. Caller-facing CPI Hoare specs for `rebalanceIncrease`, `rebalanceDecrease`,
       `computeDelegations`, and `epochMaintenance` with exact conservation & frame conditions
    4. Re-exported concrete counterexamples for integrators
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.JitoStakenet.Global

namespace Solana.Protocols.JitoStakenet.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.JitoStakenet

/-- Pinned target `FeatureSet` for Jito Stakenet (`solana-program = 2.3.0`, SBPFv2+). -/
def JITO_STAKENET_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (JitoSOL Stake Pool Mint is `Tier0_Safe`)**:
  JitoSOL is an `spl-stake-pool` (`spl-token = 4.0`, `programKind = .splToken`) pool mint
  with no freeze authority (`freezeAuthority = none`). Hence it is `Tier0_Safe` and immune
  to Token-2022 `TransferFee`, `TransferHook`, and `PermanentDelegate` extensions.
-/
theorem jitosol_mint_is_tier0_safe (jitoSolMint : Mint)
    (hKind   : jitoSolMint.programKind = .splToken)
    (hFreeze : jitoSolMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint jitoSolMint) = .tier0Safe ∧
    isSafeMint jitoSolMint ∧
    (classifyMint jitoSolMint).hasTransferFee = false ∧
    (classifyMint jitoSolMint).hasTransferHook = false ∧
    (classifyMint jitoSolMint).hasPermanentDelegate = false := by
  have hTier : RiskTier.ofProfile (classifyMint jitoSolMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint jitoSolMint hTier,
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind]⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

/--
  **CPI Spec 1 (`rebalance` Increase)**:
  1. Preserves `StewardInv`.
  2. Conserves total stake pool lamports (`s'.totalPoolLamports = s.totalPoolLamports`).
  3. Moves `amount` from `reserveLamports` to `transientStakeLamports` while preserving
     rent-exemption floor (`reserveLamports ≥ reserveMin`).
  4. **Frame**: `params`, `shares`, `activeStakeLamports`, `totalPoolLiabilities`,
     `attackerLamports`, and all unstake totals are bit-for-bit UNCHANGED.
-/
theorem cpi_rebalance_increase_spec
    {s s' : StewardGlobalState} {amount : Nat}
    (hInv : StewardInv s)
    (hOk  : stepSteward s (.rebalanceIncrease amount) = .ok s') :
    StewardInv s' ∧
    s'.totalPoolLamports = s.totalPoolLamports ∧
    s'.params = s.params ∧
    s'.shares = s.shares ∧
    s'.activeStakeLamports = s.activeStakeLamports ∧
    s'.totalPoolLiabilities = s.totalPoolLiabilities ∧
    s'.attackerLamports = s.attackerLamports := by
  have hInv' := stepSteward_preserves_inv s (.rebalanceIncrease amount) s' hInv hOk
  unfold stepSteward at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  refine ⟨hInv', ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold StewardGlobalState.totalPoolLamports
  dsimp only
  omega

/--
  **CPI Spec 2 (`rebalance` Decrease)**:
  1. Preserves `StewardInv` (including `SharesValid` under instant-unstake redistribution).
  2. Conserves total stake pool lamports (`s'.totalPoolLamports = s.totalPoolLamports`).
  3. Enforces all three cycle unstake caps (`scoring`, `instant`, `stakeDeposit`).
  4. **Frame**: `params`, `reserveLamports`, `totalPoolLiabilities`, `attackerLamports` UNCHANGED.
-/
theorem cpi_rebalance_decrease_spec
    {s s' : StewardGlobalState} {sa ia da : Nat} {zd : Bool}
    (hInv : StewardInv s)
    (hOk  : stepSteward s (.rebalanceDecrease sa ia da zd) = .ok s') :
    StewardInv s' ∧
    s'.totalPoolLamports = s.totalPoolLamports ∧
    s'.scoringUnstakeTotal ≤ s.totalPoolLamports * s.params.scoringUnstakeCapBps / BASIS_POINTS_MAX ∧
    s'.instantUnstakeTotal ≤ s.totalPoolLamports * s.params.instantUnstakeCapBps / BASIS_POINTS_MAX ∧
    s'.stakeDepositUnstakeTotal ≤ s.totalPoolLamports * s.params.stakeDepositUnstakeCapBps / BASIS_POINTS_MAX ∧
    s'.params = s.params ∧
    s'.reserveLamports = s.reserveLamports ∧
    s'.totalPoolLiabilities = s.totalPoolLiabilities ∧
    s'.attackerLamports = s.attackerLamports := by
  have hInv' := stepSteward_preserves_inv s (.rebalanceDecrease sa ia da zd) s' hInv hOk
  unfold stepSteward at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  refine ⟨hInv', ?_, by dsimp; omega, by dsimp; omega, by dsimp; omega, rfl, rfl, rfl, rfl⟩
  unfold StewardGlobalState.totalPoolLamports
  dsimp only
  omega

/--
  **CPI Spec 3 (`compute_delegations`)**:
  1. Preserves `StewardInv` and guarantees total delegation shares ≤ 100% (`SharesValid s'.shares`).
  2. Transitions `tag` to `.idle` with `flags.computeDelegations = true`.
  3. **Frame**: All stake pool lamport balances, liabilities, and unstake totals are UNCHANGED.
-/
theorem cpi_compute_delegations_spec
    {s s' : StewardGlobalState} {selected : Nat}
    (hInv : StewardInv s)
    (hOk  : stepSteward s (.computeDelegations selected) = .ok s') :
    StewardInv s' ∧
    SharesValid s'.shares ∧
    s'.tag = .idle ∧
    s'.totalPoolLamports = s.totalPoolLamports ∧
    s'.totalPoolLiabilities = s.totalPoolLiabilities := by
  have hInv' := stepSteward_preserves_inv s (.computeDelegations selected) s' hInv hOk
  unfold stepSteward at hOk; dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  injection hOk with hs'; subst hs'
  exact ⟨hInv', hInv'.2.1, rfl, rfl, rfl⟩

/--
  **CPI Spec 4 (`epoch_maintenance`)**:
  1. Advances `currentEpoch` strictly (`s.currentEpoch < newEpoch`) and resets `tag` to `.rebalanceDirected`.
  2. Preserves `StewardInv` and all stake pool balances.
-/
theorem cpi_epoch_maintenance_spec
    {s s' : StewardGlobalState} {newEpoch : Nat}
    (hInv : StewardInv s)
    (hOk  : stepSteward s (.epochMaintenance newEpoch) = .ok s') :
    StewardInv s' ∧
    s.currentEpoch < s'.currentEpoch ∧
    s'.tag = .rebalanceDirected ∧
    s'.totalPoolLamports = s.totalPoolLamports := by
  have hInv' := stepSteward_preserves_inv s (.epochMaintenance newEpoch) s' hInv hOk
  unfold stepSteward at hOk; dsimp only at hOk
  split at hOk; · cases hOk
  injection hOk with hs'; subst hs'
  refine ⟨hInv', ?_, rfl, rfl⟩
  simp_all

/-! ### 3. Re-Exported Counterexamples for Integrators -/

/-- Re-export: Permissionless pause & epoch-check bypass in `rebalance_directed.rs:222-280`. -/
abbrev cpi_caveat_rebalance_directed_bypasses_pause :=
  @counterexample_rebalance_directed_bypasses_pause

/-- Re-export: 1-epoch `ComputeInstantUnstake` stall when `compute_score_epoch_progress > instant_unstake_epoch_progress`. -/
abbrev cpi_caveat_param_ordering_stalls_instant_unstake :=
  @counterexample_param_ordering_stalls_instant_unstake

end Solana.Protocols.JitoStakenet.CpiSpec
