/-
  Evm/Protocols/AxelarGmp/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Axelar GMP Gateway
  Exports `AxelarGmpCallSpec`, `axelar_gmp_callspec_risk_profile`, and `axelar_gmp_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop145` (`AxelarGateway.sol:30-928`, `AxelarAuthWeighted.sol:9-139`,
  `MintableCappedERC20.sol:11-31`): pinned `HardforkConfig.cancun`, ERC-1967 proxy (`L53, 435-454`),
  pausable (`L30, 141, 461`), CEI guards (`L249, 279, 564`), `tier4UpgradeableAdmin`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.AxelarGmp.Global

namespace Evm.Protocols.AxelarGmp
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Axelar GMP Gateway (`AxelarGateway.sol` + `AxelarAuthWeighted.sol`). -/
structure AxelarGmpCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  isUpgradeable              : Bool           := true                   -- `KEY_IMPLEMENTATION` (`AxelarGateway.sol:53, 435-454`)
  pausable                   : Bool           := true                   -- `Pausable` (`AxelarGateway.sol:30, 141, 461-467`)
  hasCEIReentrancyGuard      : Bool           := true                   -- CEI (`AxelarGateway.sol:249, 279, 564`)
  rejectsFeeOnTransfer       : Bool           := false                  -- `_burnTokenFrom` lacks delta check (`AxelarGateway.sol:773-774`)
  enforcesMintCapAndLimit    : Bool           := true                   -- `ExceedMintLimit` (`L865`) + `CapExceeded` (`MintableCappedERC20.sol:30`)
  requiredTokenTier          : RiskTier       := .tier4UpgradeableAdmin -- Weighted validator set + upgradeable proxy
  preservesReplayAndSolvency : ∀ (init : AxelarGmpWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepOutbound stepGatewayExec) s → GlobalInv s
  frameOutboundPreservesExec : ∀ s a s', stepOutbound s a = .ok s' →
    s'.commandExecuted = s.commandExecuted ∧ s'.callWithMintApproved = s.callWithMintApproved ∧ s'.token = s.token
  frameExecPreservesEpoch    : ∀ s a s', stepGatewayExec s a = .ok s' →
    s'.currentEpoch = s.currentEpoch ∧ s'.threshold = s.threshold ∧ s'.token = s.token

private theorem axelar_frame_outbound (s : AxelarGmpWorld) (a : OutboundAction)
    (s' : AxelarGmpWorld) (hStep : stepOutbound s a = .ok s') :
    s'.commandExecuted = s.commandExecuted ∧ s'.callWithMintApproved = s.callWithMintApproved ∧ s'.token = s.token := by
  cases a <;> (simp only [stepOutbound] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

private theorem axelar_frame_exec (s : AxelarGmpWorld) (a : GatewayExecAction)
    (s' : AxelarGmpWorld) (hStep : stepGatewayExec s a = .ok s') :
    s'.currentEpoch = s.currentEpoch ∧ s'.threshold = s.threshold ∧ s'.token = s.token := by
  cases a <;> (simp only [stepGatewayExec] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

/-- Canonical verified `AxelarGmpCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop145`. -/
def canonicalAxelarGmpSpec : AxelarGmpCallSpec where
  preservesReplayAndSolvency := axelar_gmp_replay_and_solvency_inductive
  frameOutboundPreservesExec := axelar_frame_outbound
  frameExecPreservesEpoch    := axelar_frame_exec

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    Axelar GMP Gateway is pinned to `HardforkConfig.cancun`, upgradeable, pausable, CEI-guarded,
    enforces `tokenMintLimit` + `MintableCappedERC20.cap`, does not reject FoT on external
    `safeTransferFrom`, and carries `tier4UpgradeableAdmin`. -/
theorem axelar_gmp_callspec_risk_profile :
    canonicalAxelarGmpSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAxelarGmpSpec.hardfork ∧
    canonicalAxelarGmpSpec.isUpgradeable = true ∧
    canonicalAxelarGmpSpec.pausable = true ∧
    canonicalAxelarGmpSpec.hasCEIReentrancyGuard = true ∧
    canonicalAxelarGmpSpec.rejectsFeeOnTransfer = false ∧
    canonicalAxelarGmpSpec.enforcesMintCapAndLimit = true ∧
    canonicalAxelarGmpSpec.requiredTokenTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Cross-Protocol Seam — Weighted Threshold Compromise & External FoT Shortfall)**:
    Exported for `Evm.Ecosystem.CrossProtocolTop145`. -/
theorem axelar_gmp_cross_protocol_seam :
    ∃ (s₀ s1 s2 sFot₀ sFot1 : AxelarGmpWorld) (attacker user : Address) (forgedCmd lockCmd : Nat),
      GlobalInv s₀ ∧ GlobalInv s2 ∧
      s₀.emittedOutbound forgedCmd = false ∧
      stepGatewayExec s₀ (.executeApproveWithMint forgedCmd 1 99 1000) =
        .error (.Revert "LowSignaturesWeight") ∧
      stepGatewayExec s₀ (.executeApproveWithMint forgedCmd 1 100 1000) = .ok s1 ∧
      stepGatewayExec s1 (.validateContractCallAndMint attacker forgedCmd 1000) = .ok s2 ∧
      Reachable (compose2 (· = s₀) stepOutbound stepGatewayExec) s2 ∧
      s2.escrowBal = 0 ∧ s2.outstandingBridged = 0 ∧ s2.userBal attacker = 1000 ∧
      s2.commandExecuted forgedCmd = true ∧ s2.callWithMintApproved forgedCmd = false ∧
      stepGatewayExec s2 (.executeApproveWithMint forgedCmd 10 100 1) =
        .error (.Revert "command already executed") ∧
      ¬ isSafeErc20 sFot₀.token ∧
      stepOutbound sFot₀ (.callContractWithToken user lockCmd 1000) = .ok sFot1 ∧
      Reachable (compose2 (· = sFot₀) stepOutbound stepGatewayExec) sFot1 ∧
      sFot1.escrowBal = 990 ∧ sFot1.outstandingBridged = 1000 ∧
      sFot1.escrowBal < sFot1.outstandingBridged :=
  counterexample_axelar_threshold_and_fot_seam

end Evm.Protocols.AxelarGmp
