/-
  Evm/Protocols/LayerZeroV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for LayerZero V2
  Exports `LzV2CallSpec` (pinned to `HardforkConfig.cancun`) and
  `lzv2_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop65`
  (`EndpointV2.sol:37-352`, `MessagingChannel.sol:9-151`, `MessagingContext.sol:11-21`,
  `ReceiveUln302.sol:16-66`, `UlnBase.sol:146-185`):
  immutable `EndpointV2` + `ReceiveUln302`, non-pausable core messaging channel,
  `sendContext` reentrancy guard + CEI `_clearPayload` before `ILayerZeroReceiver.lzReceive`,
  `tier4UpgradeableAdmin` due to OApp/delegate-mutable DVN config & Endpoint owner `setLzToken`/`recoverToken`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.LayerZeroV2.Global

namespace Evm.Protocols.LayerZeroV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for LayerZero V2 (`EndpointV2.sol` + `ReceiveUln302.sol`). -/
structure LzV2CallSpec where
  hardfork                        : HardforkConfig := HardforkConfig.cancun
  isUpgradeable                   : Bool           := false                  -- Immutable `EndpointV2` & `ReceiveUln302`
  pausable                        : Bool           := false                  -- No global pause in `EndpointV2.sol`
  hasReentrancyGuard              : Bool           := true                   -- `sendContext` (`MessagingContext.sol:16`) + CEI `_clearPayload`
  requiredTokenTier               : RiskTier       := .tier4UpgradeableAdmin -- OApp/delegate DVN config (`ReceiveUln302.sol:33`) + `onlyOwner`
  preservesReplayAndClearance     : ∀ (init : LzV2World → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepSendVerify stepReceive) s → GlobalInv s
  frameSendVerifyPreservesExec    : ∀ s a s', stepSendVerify s a = .ok s' →
    s'.payloadExecuted = s.payloadExecuted ∧ s'.lazyInboundNonce = s.lazyInboundNonce ∧
    s'.recipientBal = s.recipientBal
  frameReceivePreservesOutbound   : ∀ s a s', stepReceive s a = .ok s' →
    s'.outboundNonce = s.outboundNonce ∧ s'.requiredDvnCount = s.requiredDvnCount ∧
    s'.confirmedDvnCount = s.confirmedDvnCount

private theorem lzv2_frame_sendverify_exec (s : LzV2World) (a : SendVerifyAction)
    (s' : LzV2World) (hStep : stepSendVerify s a = .ok s') :
    s'.payloadExecuted = s.payloadExecuted ∧ s'.lazyInboundNonce = s.lazyInboundNonce ∧
    s'.recipientBal = s.recipientBal := by
  cases a <;> (simp only [stepSendVerify] at hStep; repeat (split at hStep; · contradiction))
  all_goals (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

private theorem lzv2_frame_receive_outbound (s : LzV2World) (a : ReceiveAction)
    (s' : LzV2World) (hStep : stepReceive s a = .ok s') :
    s'.outboundNonce = s.outboundNonce ∧ s'.requiredDvnCount = s.requiredDvnCount ∧
    s'.confirmedDvnCount = s.confirmedDvnCount := by
  cases a <;> (simp only [stepReceive] at hStep; repeat (split at hStep; · contradiction))
  all_goals (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

/-- Canonical verified `LzV2CallSpec` instance for `Evm.Ecosystem.CrossProtocolTop65`. -/
def canonicalLzV2CallSpec : LzV2CallSpec where
  preservesReplayAndClearance   := lzv2_replay_protection_inductive
  frameSendVerifyPreservesExec  := lzv2_frame_sendverify_exec
  frameReceivePreservesOutbound := lzv2_frame_receive_outbound

/-- Hardfork & security-boundary classification (`Cancun`, immutable, non-pausable, guarded/CEI, admin DVN config). -/
theorem lzv2_risk_classification :
    canonicalLzV2CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalLzV2CallSpec.hardfork ∧
    canonicalLzV2CallSpec.isUpgradeable = false ∧
    canonicalLzV2CallSpec.pausable = false ∧
    canonicalLzV2CallSpec.hasReentrancyGuard = true ∧
    canonicalLzV2CallSpec.requiredTokenTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop65`. -/
theorem lzv2_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 s4 : LzV2World) (attacker : Address),
      GlobalInv s₀ ∧ GlobalInv s4 ∧
      hasMultiDvnQuorum s₀.requiredDvnCount = true ∧
      stepSendVerify s₀ (.setUlnConfig 1) = .ok s1 ∧
      hasMultiDvnQuorum s1.requiredDvnCount = false ∧
      stepSendVerify s1 .dvnVerify = .ok s2 ∧
      s2.sentNonce 1 = false ∧
      stepSendVerify s2 (.commitAndVerify 1) = .ok s3 ∧
      stepReceive s3 (.lzReceive attacker attacker 1 1000) = .ok s4 ∧
      Reachable (compose2 (· = s₀) stepSendVerify stepReceive) s4 ∧
      s4.oappEscrowBal = 0 ∧ s4.recipientBal = 1000 ∧
      s4.userBal attacker = 1000 ∧ s4.payloadExecuted 1 = true ∧ s4.lazyInboundNonce = 1 ∧
      stepReceive s4 (.lzReceive attacker attacker 1 1) =
        .error (.Revert "LZ_PayloadHashNotFound") :=
  counterexample_lzv2_dvn_quorum_seam

end Evm.Protocols.LayerZeroV2
