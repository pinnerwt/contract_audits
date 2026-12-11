/-
  Evm/Protocols/WormholeEvm/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Wormhole EVM
  Exports `WormholeCallSpec` (pinned to `HardforkConfig.cancun`) and
  `wormhole_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop105`
  (`Implementation.sol:11-31`, `Messages.sol:16-218`, `bridge/Bridge.sol:20-772`):
  upgradeable ERC-1967 proxy, pausable/freezable token bridge (`notPaused`, `Bridge.sol:118-217`),
  `ReentrancyGuard` on `transferTokens` (`Bridge.sol:20, 357`) + CEI replay guard on
  `completeTransfer` (`Bridge.sol:693-694`), `tier4UpgradeableAdmin` due to 13-of-19
  guardian governance & upgradeable proxy.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.WormholeEvm.Global

namespace Evm.Protocols.WormholeEvm
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Wormhole EVM (`Messages.sol` + `Bridge.sol`). -/
structure WormholeCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  isUpgradeable                : Bool           := true                   -- `ERC1967Upgrade` (`Implementation.sol:9`)
  pausable                     : Bool           := true                   -- `pause`/`freeze`/`notPaused` (`Bridge.sol:118-217`)
  hasReentrancyGuard           : Bool           := true                   -- `ReentrancyGuard` (`Bridge.sol:20, 357`) + CEI (`Bridge.sol:694`)
  requiredTokenTier            : RiskTier       := .tier4UpgradeableAdmin -- Guardian-set governance & upgradeable proxy
  preservesQuorumAndReplay     : ∀ (init : WormholeWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepLock stepCompleteVaa) s → GlobalInv s
  frameLockPreservesCompleted  : ∀ s a s', stepLock s a = .ok s' →
    s'.completedTransfers = s.completedTransfers ∧ s'.guardianCount = s.guardianCount ∧ s'.quorum = s.quorum
  frameCompletePreservesConfig : ∀ s a s', stepCompleteVaa s a = .ok s' →
    s'.guardianCount = s.guardianCount ∧ s'.quorum = s.quorum ∧ s'.token = s.token

private theorem wormhole_frame_lock_completed (s : WormholeWorld) (a : LockAction)
    (s' : WormholeWorld) (hStep : stepLock s a = .ok s') :
    s'.completedTransfers = s.completedTransfers ∧ s'.guardianCount = s.guardianCount ∧ s'.quorum = s.quorum := by
  cases a
  simp only [stepLock] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩

private theorem wormhole_frame_complete_config (s : WormholeWorld) (a : CompleteVaaAction)
    (s' : WormholeWorld) (hStep : stepCompleteVaa s a = .ok s') :
    s'.guardianCount = s.guardianCount ∧ s'.quorum = s.quorum ∧ s'.token = s.token := by
  cases a
  simp only [stepCompleteVaa] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩

/-- Canonical verified `WormholeCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop105`. -/
def canonicalWormholeCallSpec : WormholeCallSpec where
  preservesQuorumAndReplay     := wormhole_quorum_and_replay_inductive
  frameLockPreservesCompleted  := wormhole_frame_lock_completed
  frameCompletePreservesConfig := wormhole_frame_complete_config

/-- Hardfork & security-boundary classification (`Cancun`, upgradeable, pausable, reentrancy-guarded, guardian-admin). -/
theorem wormhole_risk_classification :
    canonicalWormholeCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalWormholeCallSpec.hardfork ∧
    canonicalWormholeCallSpec.isUpgradeable = true ∧
    canonicalWormholeCallSpec.pausable = true ∧
    canonicalWormholeCallSpec.hasReentrancyGuard = true ∧
    canonicalWormholeCallSpec.requiredTokenTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop105`. -/
theorem wormhole_cross_protocol_seam :
    ∃ (s₀ s1 sFot₀ sFot1 : WormholeWorld) (attacker user : Address) (forgedVaa lockVaa : Nat),
      GlobalInv s₀ ∧ GlobalInv s1 ∧
      s₀.quorum = 13 ∧
      s₀.emittedTransfers forgedVaa = false ∧
      stepCompleteVaa s₀ (.completeVaa attacker attacker forgedVaa 12 1000) =
        .error (.Revert "no quorum") ∧
      stepCompleteVaa s₀ (.completeVaa attacker attacker forgedVaa 13 1000) = .ok s1 ∧
      Reachable (compose2 (· = s₀) stepLock stepCompleteVaa) s1 ∧
      s1.escrowBal = 0 ∧ s1.outstandingBridged = 0 ∧
      s1.userBal attacker = 1000 ∧ s1.completedTransfers forgedVaa = true ∧
      stepCompleteVaa s1 (.completeVaa attacker attacker forgedVaa 13 1) =
        .error (.Revert "transfer already completed") ∧
      ¬ isSafeErc20 sFot₀.token ∧
      stepLock sFot₀ (.transferTokens user lockVaa 1000) = .ok sFot1 ∧
      Reachable (compose2 (· = sFot₀) stepLock stepCompleteVaa) sFot1 ∧
      sFot1.escrowBal = 990 ∧ sFot1.outstandingBridged = 1000 ∧
      sFot1.escrowBal < sFot1.outstandingBridged :=
  counterexample_wormhole_quorum_and_fot_seam

end Evm.Protocols.WormholeEvm
