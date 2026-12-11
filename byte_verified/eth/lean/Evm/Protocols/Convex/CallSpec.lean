/-
  Evm/Protocols/Convex/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Convex Finance
  Exports `ConvexCallSpec` (pinned to `HardforkConfig.cancun`) and `convex_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`Booster.sol`, `BaseRewardPool.sol`, `Cvx.sol`):
    - Immutable core contracts (`Booster` + `BaseRewardPool` + `Cvx`), owner-triggered `shutdownSystem`
      (`Booster.sol:230-246`) & `poolManager`-triggered `shutdownPool` (`Booster.sol:214-225`)
    - NO `nonReentrant` on `Booster.deposit`/`_withdraw` or `BaseRewardPool.stake`/`withdraw`/`getReward`
    - NO `balanceBefore`/`balanceAfter` check on `Booster.deposit` (`Booster.sol:257`) -> requires `tier0Safe` LP
    - `Cvx.mint` (`Cvx.sol:42-46`) silently returns 0 after operator migration/shutdown
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Convex.Global

namespace Evm.Protocols.Convex
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Convex Finance (`Booster` + `BaseRewardPool` + `Cvx`). -/
structure ConvexCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  isUpgradeable         : Bool           := false -- immutable `Booster`/`BaseRewardPool`/`Cvx`
  hasShutdownSwitch     : Bool           := true  -- `Booster.shutdownSystem` (`L230`), `shutdownPool` (`L214`)
  hasReentrancyGuard    : Bool           := false -- no `nonReentrant` on `Booster`/`BaseRewardPool`
  checksBalanceDelta    : Bool           := false -- `Booster.deposit` (`L257`) assumes exact ERC-20 delivery
  requiredLpTokenTier   : RiskTier       := .tier0Safe
  preservesStake        : ∀ s a s', GlobalInv s → stepStake s a = .ok s' → GlobalInv s'
  preservesRewardsAdmin : ∀ s a s', GlobalInv s → stepRewardsAdmin s a = .ok s' → GlobalInv s'
  preservesConservation : ∀ (init : ConvexWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepStake stepRewardsAdmin) s → GlobalInv s
  frameLpTokenStake     : ∀ s a s', stepStake s a = .ok s' → s'.lpToken = s.lpToken
  frameLpTokenRewards   : ∀ s a s', stepRewardsAdmin s a = .ok s' → s'.lpToken = s.lpToken

private theorem convex_frame_lp_stake (s : ConvexWorld) (a : StakeAction) (s' : ConvexWorld)
    (hStep : stepStake s a = .ok s') : s'.lpToken = s.lpToken := by
  cases a <;> (
    simp only [stepStake] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; rfl)

private theorem convex_frame_lp_rewards (s : ConvexWorld) (a : RewardsAdminAction) (s' : ConvexWorld)
    (hStep : stepRewardsAdmin s a = .ok s') : s'.lpToken = s.lpToken := by
  cases a with
  | earmarkRewards _ | getReward _ | setFees _ =>
    simp only [stepRewardsAdmin] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; rfl
  | shutdownSystem =>
    simp only [stepRewardsAdmin] at hStep; injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `ConvexCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop45`. -/
def canonicalConvexCallSpec : ConvexCallSpec where
  preservesStake        := stepStake_preserves
  preservesRewardsAdmin := stepRewardsAdmin_preserves
  preservesConservation := convex_staked_conservation_inductive
  frameLpTokenStake     := convex_frame_lp_stake
  frameLpTokenRewards   := convex_frame_lp_rewards

/-- Assumption-guarantee bridge: `tier0Safe` Curve LP token satisfies `isSafeErc20`. -/
theorem convex_tier0_implies_safe_lp (s : ConvexWorld)
    (hLp : classifyToken s.lpToken = .tier0Safe) : isSafeErc20 s.lpToken :=
  (tier0_implies_safe_and_immutable s.lpToken hLp).1

/-- Hardfork & security-boundary classification (`Cancun`, immutable, shutdown switch, no reentrancy lock). -/
theorem convex_risk_classification :
    canonicalConvexCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalConvexCallSpec.hardfork ∧
    canonicalConvexCallSpec.isUpgradeable = false ∧
    canonicalConvexCallSpec.hasShutdownSwitch = true ∧
    canonicalConvexCallSpec.hasReentrancyGuard = false ∧
    canonicalConvexCallSpec.checksBalanceDelta = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop45`:
    system shutdown freezes deposits/earmarking, and fee-on-transfer LP tokens cause withdrawal shortfall. -/
theorem convex_cross_protocol_seam :
    (∃ (s₀ s₁ : ConvexWorld),
      GlobalInv s₀ ∧
      stepRewardsAdmin s₀ .shutdownSystem = .ok s₁ ∧
      stepStake s₁ (.depositStake (addr 1) 100) = .error (.Revert "shutdown") ∧
      stepRewardsAdmin s₁ (.earmarkRewards 1000) = .error (.Revert "shutdown")) ∧
    (∃ (t₀ t₁ : ConvexWorld),
      t₀.actualLpBal = 0 ∧ t₀.totalStaked = 0 ∧
      stepStake t₀ (.depositStake (addr 1) 1000) = .ok t₁ ∧
      t₁.actualLpBal < t₁.totalStaked ∧
      stepStake t₁ (.withdrawUnwrap (addr 1) 1000) = .error .InsufficientBalance) :=
  counterexample_convex_shutdown_or_reward_seam

end Evm.Protocols.Convex
