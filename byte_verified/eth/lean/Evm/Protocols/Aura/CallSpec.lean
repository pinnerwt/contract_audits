/-
  Evm/Protocols/Aura/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Aura Finance
  Exports `AuraCallSpec` (pinned to `HardforkConfig.cancun`) and `aura_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`.
  Source-verified (`Booster.sol`, `BaseRewardPool4626.sol`, `BaseRewardPool.sol`):
    - Immutable core contracts, owner `shutdownSystem` (`Booster:L405`) & `shutdownPool` (`L386`)
    - `nonReentrant` on `Booster` (`L18`) & `BaseRewardPool4626` (`L20`), not on `BaseRewardPool.getReward`
    - No `balanceBefore`/`balanceAfter` check on `asset`/`lptoken` (`4626:L59`, `Booster:L434`) -> `tier0Safe` BPT
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Aura.Global

namespace Evm.Protocols.Aura
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Aura Finance (`Booster` + `BaseRewardPool4626`). -/
structure AuraCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  isUpgradeable         : Bool           := false -- immutable `Booster` & `BaseRewardPool4626`
  hasShutdownSwitch     : Bool           := true  -- `Booster.shutdownSystem` (`L405`), `shutdownPool` (`L386`)
  hasReentrancyGuard    : Bool           := true  -- `ReentrancyGuard` on `Booster` (`L18`) & `BaseRewardPool4626` (`L20`)
  checksBptBalanceDelta : Bool           := false -- no balance-delta check on `lptoken`/`asset` (`4626:L59`, `Booster:L434`)
  requiredBptTokenTier  : RiskTier       := .tier0Safe
  preservesStake        : ∀ s a s', GlobalInv s → stepStake s a = .ok s' → GlobalInv s'
  preservesAdminRewards : ∀ s a s', GlobalInv s → stepAdminRewards s a = .ok s' → GlobalInv s'
  preservesSolvency     : ∀ (init : AuraWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepStake stepAdminRewards) s → GlobalInv s
  frameBptTokenStake    : ∀ s a s', stepStake s a = .ok s' → s'.bptToken = s.bptToken
  frameBptTokenRewards  : ∀ s a s', stepAdminRewards s a = .ok s' → s'.bptToken = s.bptToken

private theorem aura_frame_bpt_stake (s : AuraWorld) (a : StakeAction) (s' : AuraWorld)
    (hStep : stepStake s a = .ok s') : s'.bptToken = s.bptToken := by
  cases a <;> (
    simp only [stepStake] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; rfl)

private theorem aura_frame_bpt_rewards (s : AuraWorld) (a : AdminRewardsAction) (s' : AuraWorld)
    (hStep : stepAdminRewards s a = .ok s') : s'.bptToken = s.bptToken := by
  cases a with
  | earmarkRewards _ | getReward _ | setFees _ =>
    simp only [stepAdminRewards] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; rfl
  | shutdownSystem =>
    simp only [stepAdminRewards] at hStep; injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `AuraCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop85`. -/
def canonicalAuraCallSpec : AuraCallSpec where
  preservesStake        := stepStake_preserves
  preservesAdminRewards := stepAdminRewards_preserves
  preservesSolvency     := aura_solvency_inductive
  frameBptTokenStake    := aura_frame_bpt_stake
  frameBptTokenRewards  := aura_frame_bpt_rewards

theorem aura_tier0_implies_safe_bpt (s : AuraWorld)
    (hBpt : classifyToken s.bptToken = .tier0Safe) : isSafeErc20 s.bptToken :=
  (tier0_implies_safe_and_immutable s.bptToken hBpt).1

theorem aura_risk_classification :
    canonicalAuraCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAuraCallSpec.hardfork ∧
    canonicalAuraCallSpec.isUpgradeable = false ∧
    canonicalAuraCallSpec.hasShutdownSwitch = true ∧
    canonicalAuraCallSpec.hasReentrancyGuard = true ∧
    canonicalAuraCallSpec.checksBptBalanceDelta = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop85`. -/
theorem aura_cross_protocol_seam :
    (∃ (s₀ s₁ s₂ : AuraWorld),
      GlobalInv s₀ ∧ stepAdminRewards s₀ .shutdownSystem = .ok s₁ ∧
      stepStake s₁ (.deposit4626 (addr 1) 100) = .error (.Revert "shutdown") ∧
      stepAdminRewards s₁ (.earmarkRewards 1000) = .error (.Revert "shutdown") ∧
      stepStake s₁ (.withdraw4626 (addr 1) 1000) = .ok s₂) ∧
    (∃ (t₀ t₁ : AuraWorld),
      t₀.actualBptBal = 0 ∧ totalAssets t₀ = 0 ∧
      stepStake t₀ (.deposit4626 (addr 1) 1000) = .ok t₁ ∧
      t₁.actualBptBal < totalAssets t₁ ∧
      stepStake t₁ (.withdraw4626 (addr 1) 1000) = .error .InsufficientBalance) ∧
    (∃ (r₀ r₁ : AuraWorld),
      r₀.actualBptBal = 0 ∧ totalAssets r₀ = 0 ∧
      stepStake r₀ (.deposit4626 (addr 1) 1000) = .ok r₁ ∧
      r₁.actualBptBal < totalAssets r₁ ∧
      stepStake r₁ (.withdraw4626 (addr 1) 1000) = .error .InsufficientBalance) :=
  counterexample_aura_shutdown_and_fot_seam

end Evm.Protocols.Aura
