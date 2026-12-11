/-
  Evm/Protocols/Across/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Across Protocol
  Exports `AcrossCallSpec` (pinned to `HardforkConfig.cancun`) and
  `across_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop85`
  (`SpokePool.sol:39-1744`, `HubPool.sol:41-796`):
  UUPS-upgradeable `SpokePool`, pausable deposits/fills/bundles, `nonReentrant` guards
  on both `SpokePool` and `HubPool`, `tier4UpgradeableAdmin` due to UUPS upgradeability
  and owner-configurable `liveness` / `emergencyDeleteProposal` (`HubPool.sol:229, 303`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Across.Global

namespace Evm.Protocols.Across
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Across Protocol (`SpokePool.sol` + `HubPool.sol`). -/
structure AcrossCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  isUpgradeable                : Bool           := true                   -- `UUPSUpgradeable` (`SpokePool.sol:43`)
  pausable                     : Bool           := true                   -- `pausedDeposits`/`pausedFills`/`paused` (`SpokePool.sol:85-86`, `HubPool.sol:66`)
  hasReentrancyGuard           : Bool           := true                   -- `ReentrancyGuardUpgradeable` (`SpokePool.sol:44`), `Lockable` (`HubPool.sol:41`)
  requiredTokenTier            : RiskTier       := .tier4UpgradeableAdmin -- UUPS `SpokePool` + `onlyOwner` `HubPool` (`HubPool.sol:229, 303`)
  preservesNoDoubleFillSolvency : ∀ (init : AcrossWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepDepositFill stepRootBundle) s → GlobalInv s
  frameDepositFillPreservesBundle : ∀ s a s', stepDepositFill s a = .ok s' →
    s'.rootBundleProposed = s.rootBundleProposed ∧
    s'.rootBundleExecuted = s.rootBundleExecuted ∧
    s'.challengePeriodEnd = s.challengePeriodEnd ∧
    s'.blockTimestamp = s.blockTimestamp
  frameRootBundlePreservesFills : ∀ s a s', stepRootBundle s a = .ok s' →
    s'.depositCount = s.depositCount ∧
    s'.filledRelays = s.filledRelays ∧
    s'.totalDeposited = s.totalDeposited

private theorem across_frame_deposit_fill_bundle (s : AcrossWorld) (a : DepositFillAction)
    (s' : AcrossWorld) (hStep : stepDepositFill s a = .ok s') :
    s'.rootBundleProposed = s.rootBundleProposed ∧
    s'.rootBundleExecuted = s.rootBundleExecuted ∧
    s'.challengePeriodEnd = s.challengePeriodEnd ∧
    s'.blockTimestamp = s.blockTimestamp := by
  cases a <;>
    (simp only [stepDepositFill] at hStep; repeat (split at hStep; · contradiction);
     injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem across_frame_root_bundle_fills (s : AcrossWorld) (a : RootBundleAction)
    (s' : AcrossWorld) (hStep : stepRootBundle s a = .ok s') :
    s'.depositCount = s.depositCount ∧
    s'.filledRelays = s.filledRelays ∧
    s'.totalDeposited = s.totalDeposited := by
  cases a <;>
    (simp only [stepRootBundle] at hStep; repeat (split at hStep; · contradiction);
     injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

/-- Canonical verified `AcrossCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop85`. -/
def canonicalAcrossCallSpec : AcrossCallSpec where
  preservesNoDoubleFillSolvency   := across_relay_no_double_fill_inductive
  frameDepositFillPreservesBundle := across_frame_deposit_fill_bundle
  frameRootBundlePreservesFills   := across_frame_root_bundle_fills

/-- Hardfork & security-boundary classification (`Cancun`, UUPS upgradeable, pausable, `nonReentrant`). -/
theorem across_risk_classification :
    canonicalAcrossCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAcrossCallSpec.hardfork ∧
    canonicalAcrossCallSpec.isUpgradeable = true ∧
    canonicalAcrossCallSpec.pausable = true ∧
    canonicalAcrossCallSpec.hasReentrancyGuard = true ∧
    canonicalAcrossCallSpec.requiredTokenTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop85`. -/
theorem across_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 s4 : AcrossWorld) (attacker disputer : Address),
      GlobalInv s₀ ∧ GlobalInv s4 ∧
      (∀ id, s₀.filledRelays id = false) ∧
      stepRootBundle s₀ (.proposeRootBundle attacker) = .ok s1 ∧
      stepRootBundle s1 (.advanceTime (defaultLiveness + 1)) = .ok s2 ∧
      stepRootBundle s2 (.disputeRootBundle disputer) = .error (.Revert "Request passed liveness") ∧
      stepRootBundle s2 .executeRootBundle = .ok s3 ∧
      stepRootBundle s3 (.executeRelayerRefundLeaf attacker 1000) = .ok s4 ∧
      Reachable (compose2 (· = s₀) stepDepositFill stepRootBundle) s4 ∧
      (∀ id, s4.filledRelays id = false) ∧
      s4.spokePoolBal = 0 ∧ s4.totalRefunded = 1000 ∧ s4.userBal attacker = 1000 :=
  counterexample_across_optimistic_bundle_seam

end Evm.Protocols.Across
