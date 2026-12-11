/-
  Evm/Protocols/PolygonAggLayer/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Polygon AggLayer Bridge
  Exports `AggLayerCallSpec` (pinned to `HardforkConfig.cancun`) and
  `agglayer_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop125`
  (`AgglayerBridge.sol:22-117, 290-407, 537-669, 842-852, 962-1014`, `EmergencyManager.sol:10-56`):
  upgradeable transparent proxy (`reinitializer(2)`, `L214`), pausable via `EmergencyManager`
  (`ifNotEmergencyState`, `L297, L549`), `ReentrancyGuardUpgradeable` on `bridgeAsset`/`claimAsset`
  (`L248, L297, L549`; note `claimMessage` at `L676-679` intentionally omits `nonReentrant`),
  `tier4UpgradeableAdmin` due to upgradeable proxy, `polygonRollupManager` emergency freeze,
  and `proxiedTokensManager` upgradeable wrapped tokens.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.PolygonAggLayer.Global

namespace Evm.Protocols.PolygonAggLayer
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Polygon AggLayer / zkEVM Bridge (`AgglayerBridge.sol`). -/
structure AggLayerCallSpec where
  hardfork                        : HardforkConfig := HardforkConfig.cancun
  isUpgradeable                   : Bool           := true                   -- `reinitializer(2)` (`AgglayerBridge.sol:214`)
  pausable                        : Bool           := true                   -- `EmergencyManager.isEmergencyState` (`L297, L549`)
  hasReentrancyGuard              : Bool           := true                   -- `nonReentrant` on `bridgeAsset`/`claimAsset` (`L248, L297, L549`)
  requiredTokenTier               : RiskTier       := .tier4UpgradeableAdmin -- RollupManager freeze + upgradeable bridge & wrapped tokens
  preservesSolvencyAndReplay      : ∀ (init : AggLayerWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepBridge stepClaimAdmin) s → GlobalInv s
  frameBridgePreservesBitmapAdmin : ∀ s a s', stepBridge s a = .ok s' →
    s'.claimedBitmap = s.claimedBitmap ∧ s'.emergencyState = s.emergencyState ∧ s'.rollupManager = s.rollupManager
  frameClaimPreservesConfig       : ∀ s a s', stepClaimAdmin s a = .ok s' →
    s'.rollupManager = s.rollupManager ∧ s'.token = s.token

private theorem agglayer_frame_bridge_bitmap_admin (s : AggLayerWorld) (a : BridgeAction)
    (s' : AggLayerWorld) (hStep : stepBridge s a = .ok s') :
    s'.claimedBitmap = s.claimedBitmap ∧ s'.emergencyState = s.emergencyState ∧ s'.rollupManager = s.rollupManager := by
  cases a
  simp only [stepBridge] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩

private theorem agglayer_frame_claim_config (s : AggLayerWorld) (a : ClaimAdminAction)
    (s' : AggLayerWorld) (hStep : stepClaimAdmin s a = .ok s') :
    s'.rollupManager = s.rollupManager ∧ s'.token = s.token := by
  cases a <;> (
    simp only [stepClaimAdmin] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

/-- Canonical verified `AggLayerCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop125`. -/
def canonicalAggLayerCallSpec : AggLayerCallSpec where
  preservesSolvencyAndReplay      := agglayer_solvency_and_replay_inductive
  frameBridgePreservesBitmapAdmin := agglayer_frame_bridge_bitmap_admin
  frameClaimPreservesConfig       := agglayer_frame_claim_config

/-- Hardfork & security-boundary classification (`Cancun`, upgradeable, emergency-freezable, reentrancy-guarded). -/
theorem agglayer_risk_classification :
    canonicalAggLayerCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAggLayerCallSpec.hardfork ∧
    canonicalAggLayerCallSpec.isUpgradeable = true ∧
    canonicalAggLayerCallSpec.pausable = true ∧
    canonicalAggLayerCallSpec.hasReentrancyGuard = true ∧
    canonicalAggLayerCallSpec.requiredTokenTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop125`. -/
theorem agglayer_cross_protocol_seam :
    ∃ (s₀ sEmerg sFot₀ sFot1 : AggLayerWorld) (manager user : Address) (gIdx : Nat),
      GlobalInv s₀ ∧ GlobalInv sEmerg ∧
      s₀.emergencyState = false ∧
      stepClaimAdmin s₀ (.activateEmergencyState manager) = .ok sEmerg ∧
      Reachable (compose2 (· = s₀) stepBridge stepClaimAdmin) sEmerg ∧
      sEmerg.emergencyState = true ∧
      stepBridge sEmerg (.bridgeAsset user 1 500) = .error (.Revert "OnlyNotEmergencyState") ∧
      stepClaimAdmin sEmerg (.claimAsset user user gIdx 500 true true) =
        .error (.Revert "OnlyNotEmergencyState") ∧
      ¬ isSafeErc20 sFot₀.token ∧
      stepBridge sFot₀ (.bridgeAsset user 1 1000) = .ok sFot1 ∧
      Reachable (compose2 (· = sFot₀) stepBridge stepClaimAdmin) sFot1 ∧
      sFot1.escrowBal = 990 ∧ sFot1.bridgedOut = 1000 ∧
      sFot1.escrowBal < sFot1.bridgedOut :=
  counterexample_agglayer_emergency_and_fot_seam

end Evm.Protocols.PolygonAggLayer
