/-
  Evm/Protocols/StargateV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Stargate V2
  Exports `StargateCallSpec` (pinned to `HardforkConfig.cancun`) and `stargate_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65` (`StargatePool.sol:16-307`, `StargateBase.sol:22-718`,
  `TokenMessaging.sol:15-303`): non-upgradeable core pool, planner-pausable (`status = PAUSED`),
  built-in `nonReentrantAndNotPaused` guard (`StargateBase.sol:67-77`), solvency requires `isSafeErc20`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.StargateV2.Global

namespace Evm.Protocols.StargateV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Stargate V2 (`StargatePool.sol` + `TokenMessaging.sol`). -/
structure StargateCallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  isUpgradeable          : Bool           := false      -- Immutable `StargatePool` (`StargatePool.sol:16-46`)
  pausable               : Bool           := true       -- `planner` toggles `status = PAUSED` (`StargateBase.sol:209-213`)
  hasReentrancyGuard     : Bool           := true       -- `nonReentrantAndNotPaused` (`StargateBase.sol:67-77`)
  requiredTokenTier      : RiskTier       := .tier0Safe -- Solvency requires `isSafeErc20`
  preservesSolvency      : ∀ (init : StargateWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepLp stepBridge) s → GlobalInv s
  frameLpPreservesConfig : ∀ s a s', stepLp s a = .ok s' →
    s'.treasuryFee = s.treasuryFee ∧ s'.deficitOffset = s.deficitOffset ∧ s'.paused = s.paused
  frameBridgePreservesLp : ∀ s a s', stepBridge s a = .ok s' →
    s'.totalLpSupply = s.totalLpSupply ∧ s'.tvlSD = s.tvlSD ∧ s'.lpBal = s.lpBal

private theorem stargate_frame_lp_config (s : StargateWorld) (a : LpAction) (s' : StargateWorld)
    (hStep : stepLp s a = .ok s') :
    s'.treasuryFee = s.treasuryFee ∧ s'.deficitOffset = s.deficitOffset ∧ s'.paused = s.paused := by
  cases a <;> (simp only [stepLp] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

private theorem stargate_frame_bridge_lp (s : StargateWorld) (a : BridgeAction) (s' : StargateWorld)
    (hStep : stepBridge s a = .ok s') :
    s'.totalLpSupply = s.totalLpSupply ∧ s'.tvlSD = s.tvlSD ∧ s'.lpBal = s.lpBal := by
  cases a with
  | sendToken _ _ _ _ _ =>
    simp only [stepBridge] at hStep
    split at hStep; · contradiction
    split at hStep; · contradiction
    split at hStep; · contradiction
    split at hStep <;> (split at hStep; · contradiction) <;>
      (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)
  | _ =>
    simp only [stepBridge] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩

/-- Canonical verified `StargateCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop65`. -/
def canonicalStargateCallSpec : StargateCallSpec where
  preservesSolvency      := stargate_solvency_inductive
  frameLpPreservesConfig := stargate_frame_lp_config
  frameBridgePreservesLp := stargate_frame_bridge_lp

/-- Hardfork & security-boundary classification (`Cancun`, non-upgradeable, planner-pausable, reentrancy-guarded). -/
theorem stargate_risk_classification :
    canonicalStargateCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalStargateCallSpec.hardfork ∧
    canonicalStargateCallSpec.isUpgradeable = false ∧
    canonicalStargateCallSpec.pausable = true ∧
    canonicalStargateCallSpec.hasReentrancyGuard = true ∧
    canonicalStargateCallSpec.requiredTokenTier = .tier0Safe :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop65`. -/
theorem stargate_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 : StargateWorld) (alice bob : Address),
      GlobalInv s₀ ∧ GlobalInv s2 ∧ GlobalInv s3 ∧
      stepLp s₀ (.deposit alice alice 1000) = .ok s1 ∧
      stepBridge s1 (.sendCredits 800) = .ok s2 ∧
      s2.creditBalance < s2.poolBalance ∧ s2.poolBalance = 1000 ∧
      stepLp s2 (.redeem alice alice 1000) = .error (.Revert "Path_InsufficientCredit") ∧
      stepBridge s2 (.setPause true) = .ok s3 ∧
      Reachable (compose2 (· = s₀) stepLp stepBridge) s3 ∧
      stepLp s3 (.redeem alice alice 200) = .error (.Revert "Stargate_Paused") ∧
      stepBridge s3 (.receiveTokenBus bob 100) = .error (.Revert "Stargate_Paused") :=
  counterexample_stargate_credit_deficit_and_pause_seam

end Evm.Protocols.StargateV2
