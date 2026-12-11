/-
  Evm/Protocols/AngleTransmuter/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Angle Transmuter
  Exports `AngleTransmuterCallSpec`, `angle_transmuter_callspec_risk_profile`, and
  `angle_transmuter_cross_protocol_seam` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocolTop145`.
  Source-verified (`/home/pgi/trading/audits/evm-next145/angle/contracts/transmuter/`):
    - `DiamondProxy.sol` / `DiamondCut.sol`: EIP-2535 upgradeable diamond (`isUpgradeable := true`).
    - `facets/Swapper.sol:192, 216` & `facets/Redeemer.sol:109, 136`: `nonReentrant` guard + collateral whitelist gate.
    - `libraries/LibOracle.sol:88-90, 106-123, 232`: basket-wide burn firewall (`minRatio`) & Chainlink staleness.
    - `facets/SettersGuardian.sol:16, 36`: instant guardian `togglePause` and `setStablecoinCap`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.AngleTransmuter.Global

namespace Evm.Protocols.AngleTransmuter
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def ANGLE_TRANSMUTER_ADDR : Address := addr 0xA91E

/-- Source-verified `TokenSpec` for Angle Transmuter agToken / Diamond (`DiamondProxy.sol`, `Swapper.sol:216`):
    EIP-2535 upgradeable diamond with whitelisted collateral restriction (`tier4UpgradeableAdmin`). -/
def angleTransmuterTokenSpec : TokenSpec :=
  { tokenAddr := ANGLE_TRANSMUTER_ADDR, decimals := 18,
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Angle Protocol Transmuter. -/
structure AngleTransmuterCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  tokenSpec               : TokenSpec      := angleTransmuterTokenSpec
  riskTier                : RiskTier       := classifyToken angleTransmuterTokenSpec
  hasReentrancyGuard      : Bool           := true -- `Swapper.sol:192`, `Redeemer.sol:109`
  hasGuardianPause        : Bool           := true -- `SettersGuardian.sol:16`, `LibSetters.sol:160-178`
  hasBasketBurnFirewall   : Bool           := true -- `LibOracle.sol:106-123` (`minRatio` across all collaterals)
  hasStaleOracleRevert    : Bool           := true -- `LibOracle.sol:232` (`InvalidChainlinkRate`)
  preservesGlobalInv      : ∀ s a s', GlobalInv s → angleTransmuterSystem.step s a = .ok s' → GlobalInv s'
  frameGovernanceAndCurve : ∀ s a s', GlobalInv s → angleTransmuterSystem.step s a = .ok s' →
    s'.governor = s.governor ∧ s'.guardian = s.guardian ∧ s'.penaltyFactor = s.penaltyFactor

/-- Canonical verified `AngleTransmuterCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop145`. -/
def canonicalAngleTransmuterCallSpec : AngleTransmuterCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact (stepUser_preserves_inv s x s' hInv hStep).1
    | b x => exact (stepAdminOracle_preserves_inv s x s' hInv hStep).1
  frameGovernanceAndCurve := fun s a s' hInv hStep => by
    cases a with
    | a x => exact (stepUser_preserves_inv s x s' hInv hStep).2
    | b x => exact (stepAdminOracle_preserves_inv s x s' hInv hStep).2

/-- Risk & hardfork classification (`Cancun`, `tier4UpgradeableAdmin`, `¬ isSafeErc20`). -/
theorem angle_transmuter_callspec_risk_profile :
    canonicalAngleTransmuterCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAngleTransmuterCallSpec.hardfork ∧
    canonicalAngleTransmuterCallSpec.riskTier = .tier4UpgradeableAdmin ∧
    ¬ isSafeErc20 canonicalAngleTransmuterCallSpec.tokenSpec :=
  ⟨rfl, rfl, rfl, fun ⟨_, _, _, hbl⟩ => Bool.noConfusion hbl⟩

/-- Cross-protocol Law III liveness & basket-contagion boundary:
    a single collateral depeg triggers a basket-wide burn haircut (`LibOracle.sol:106-123`),
    stale Chainlink feeds halt `redeem` (`LibOracle.sol:232`), and guardian pause halts redemptions (`Redeemer.sol:112`). -/
theorem angle_transmuter_cross_protocol_seam :
    ∃ (s1 s2 s3 s4 : TransmuterWorld) (alice : Address),
      Reachable angleTransmuterSystem s1 ∧ Reachable angleTransmuterSystem s2 ∧
      Reachable angleTransmuterSystem s3 ∧ Reachable angleTransmuterSystem s4 ∧
      stepUser s2 (.burn alice alice .colA (100 * BASE_18) (99 * BASE_18) 200) = .error (.Revert "TooSmallAmountOut") ∧
      stepUser s3 (.redeem alice alice (100 * BASE_18) 0 0 5000) = .error (.Revert "InvalidChainlinkRate") ∧
      stepUser s4 (.redeem alice alice (100 * BASE_18) 0 0 200) = .error (.Revert "Paused") :=
  counterexample_angle_depeg_haircut_and_stale_oracle_halt

end Evm.Protocols.AngleTransmuter
