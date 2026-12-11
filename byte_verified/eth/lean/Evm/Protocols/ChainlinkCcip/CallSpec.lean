/-
  Evm/Protocols/ChainlinkCcip/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Chainlink CCIP
  Exports `CcipCallSpec` (pinned to `HardforkConfig.cancun`) and `ccip_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop125` (`Router.sol:109-297`, `LockReleaseTokenPool.sol:18-148`,
  `TokenPool.sol:202-235`, `RateLimiter.sol:11-159`, `RMNRemote.sol:193-230`, `OffRamp.sol:368, 425-494`):
  owner-configurable ramp/pool routing (`applyRampUpdates`), RMN `curse()` kill-switch (`whenNotCursed`),
  `OffRamp` CEI `IN_PROGRESS` reentrancy guard (`OffRamp.sol:428-494`), and `tier4UpgradeableAdmin`
  due to RMN curse governance, owner-swappable OnRamp/OffRamp/TokenPool contracts, and rebalancer liquidity control.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ChainlinkCcip.Global

namespace Evm.Protocols.ChainlinkCcip
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Chainlink CCIP (`Router` + `LockReleaseTokenPool` + `RateLimiter` + `RMN`). -/
structure CcipCallSpec where
  hardfork                        : HardforkConfig := HardforkConfig.cancun
  isUpgradeable                   : Bool           := true                   -- `applyRampUpdates` (`Router.sol:237-271`) & pool migration (`LockReleaseTokenPool.sol:143`)
  pausable                        : Bool           := true                   -- RMN `curse()` (`RMNRemote.sol:193-213`, `Router.sol:294-297`)
  hasReentrancyGuard              : Bool           := true                   -- `OffRamp` `IN_PROGRESS` CEI state (`OffRamp.sol:428-494`)
  requiredTokenTier               : RiskTier       := .tier4UpgradeableAdmin -- RMN curse governance, owner ramp/pool updates & rebalancer
  preservesSolvencyAndReplay      : ∀ (init : CcipWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepSendLock stepReceiveRelease) s → GlobalInv s
  frameSendPreservesExecuted      : ∀ s a s', stepSendLock s a = .ok s' →
    s'.executedMsg = s.executedMsg ∧ s'.bucketCapacity = s.bucketCapacity ∧ s'.token = s.token
  frameReceivePreservesConfig     : ∀ s a s', stepReceiveRelease s a = .ok s' →
    s'.bucketCapacity = s.bucketCapacity ∧ s'.rmnCursed = s.rmnCursed ∧ s'.token = s.token

private theorem ccip_frame_send_executed (s : CcipWorld) (a : SendLockAction)
    (s' : CcipWorld) (hStep : stepSendLock s a = .ok s') :
    s'.executedMsg = s.executedMsg ∧ s'.bucketCapacity = s.bucketCapacity ∧ s'.token = s.token := by
  cases a with
  | rmnCurse _ =>
    simp only [stepSendLock] at hStep
    injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
  | ccipSendLock _ _ _ =>
    simp only [stepSendLock] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩

private theorem ccip_frame_receive_config (s : CcipWorld) (a : ReceiveReleaseAction)
    (s' : CcipWorld) (hStep : stepReceiveRelease s a = .ok s') :
    s'.bucketCapacity = s.bucketCapacity ∧ s'.rmnCursed = s.rmnCursed ∧ s'.token = s.token := by
  cases a
  simp only [stepReceiveRelease] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩

/-- Canonical verified `CcipCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop125`. -/
def canonicalCcipCallSpec : CcipCallSpec where
  preservesSolvencyAndReplay  := ccip_solvency_and_replay_inductive
  frameSendPreservesExecuted  := ccip_frame_send_executed
  frameReceivePreservesConfig := ccip_frame_receive_config

/-- Hardfork & security-boundary classification (`Cancun`, upgradeable, RMN-pausable, CEI reentrancy-guarded, tier4). -/
theorem ccip_risk_classification :
    canonicalCcipCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalCcipCallSpec.hardfork ∧
    canonicalCcipCallSpec.isUpgradeable = true ∧
    canonicalCcipCallSpec.pausable = true ∧
    canonicalCcipCallSpec.hasReentrancyGuard = true ∧
    canonicalCcipCallSpec.requiredTokenTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop125`. -/
theorem ccip_cross_protocol_seam :
    ∃ (s₀ s1 sCursed : CcipWorld) (user relayer recipient : Address) (msgId : Nat),
      GlobalInv s₀ ∧ GlobalInv s1 ∧ GlobalInv sCursed ∧
      stepSendLock s₀ (.ccipSendLock user 1001 0) = .error (.Revert "TokenMaxCapacityExceeded") ∧
      stepSendLock s₀ (.ccipSendLock user 800 0) = .ok s1 ∧
      Reachable (compose2 (· = s₀) stepSendLock stepReceiveRelease) s1 ∧
      s1.bucketTokens = 200 ∧ s1.poolEscrowBal = 800 ∧ s1.bridgedSupply = 800 ∧
      stepSendLock s1 (.ccipSendLock user 300 0) = .error (.Revert "AggregateValueRateLimitReached") ∧
      stepSendLock s1 (.rmnCurse true) = .ok sCursed ∧
      Reachable (compose2 (· = s₀) stepSendLock stepReceiveRelease) sCursed ∧
      sCursed.rmnCursed = true ∧
      stepSendLock sCursed (.ccipSendLock user 100 0) = .error (.Revert "CursedByRMN") ∧
      stepReceiveRelease sCursed (.routeAndRelease relayer recipient msgId 100 0) =
        .error (.Revert "CursedByRMN") :=
  counterexample_ccip_rmn_curse_and_rate_limit_seam

end Evm.Protocols.ChainlinkCcip
