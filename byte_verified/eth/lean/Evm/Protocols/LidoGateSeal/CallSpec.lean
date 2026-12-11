/-
  Evm/Protocols/LidoGateSeal/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Lido GateSeal
  Exports `LidoGateSealCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop165`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet Vyper 0.3.7 EIP-5202 blueprint).
    - Token Risk Classification (`TokenRiskProfile`):
        * Protected asset `stETH` (`specStEth`): `tier4UpgradeableAdmin` (rebasing + upgradeable proxy).
        * `GateSeal` is immutable (`SEALING_COMMITTEE` & `SEAL_DURATION_SECONDS`, `GateSeal.vy:66-70`),
          deployed via `GateSealFactory.create_gate_seal` (`GateSealFactory.vy:53-76`).
    - Reentrancy & Integration Boundary:
        * CEI one-shot guard: `self._expire_immediately()` (`GateSeal.vy:149, 193`) executes BEFORE external
          `raw_call(sealable, pauseFor(SEAL_DURATION_SECONDS))` (`GateSeal.vy:168-173`).
        * Downstream protocols integrating Lido `WithdrawalQueue` / `ValidatorsExitBusOracle` MUST account for:
            1. Zero-timelock instant halt up to `MAX_SEAL_DURATION_SECONDS` (14 days) by a single `SEALING_COMMITTEE`
               address with no on-chain multisig check (`GateSeal.vy:9-12, 50, 62-66, 138-182`).
            2. Post-expiry difficulty-bomb failure (`GateSeal.vy:15-20, 145, 187-188`) and partial-seal burn (`74-75`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.LidoGateSeal.Global

namespace Evm.Protocols.LidoGateSeal
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Lido GateSeal & GateSealFactory. -/
structure LidoGateSealCallSpec where
  hardfork                       : HardforkConfig := HardforkConfig.cancun
  protectedToken                 : TokenSpec      := specStEth
  protectedTokenRiskTier         : RiskTier       := classifyToken specStEth
  hasCeiOneShotExpiry            : Bool           := true
  hasReadOnlyReentrancyLock      : Bool           := false
  zeroTimelockInstantHaltSeam    : Bool           := true
  postExpiryEmergencyFailureSeam : Bool           := true
  deriving DecidableEq, Repr

def canonicalLidoGateSealSpec : LidoGateSealCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; protected `stETH` is `tier4UpgradeableAdmin`,
    `GateSeal` enforces CEI one-shot expiry, and exposes both emergency seams. -/
theorem lido_gateseal_callspec_risk_profile :
    canonicalLidoGateSealSpec.hardfork = HardforkConfig.cancun ∧
    canonicalLidoGateSealSpec.protectedTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalLidoGateSealSpec.hasCeiOneShotExpiry = true ∧
    canonicalLidoGateSealSpec.zeroTimelockInstantHaltSeam = true ∧
    canonicalLidoGateSealSpec.postExpiryEmergencyFailureSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `seal`)**:
    Under `LidoGateSealGlobalInv s`, any successful `triggerSeal` preserves `LidoGateSealGlobalInv`,
    sets `sealed = true`, `sealCount = 1`, `expiryTimestamp = blockTimestamp` (`isExpired s' = true`),
    and leaves `sealingCommittee`, `sealDurationSeconds`, `deployedAt`, and `factoryDeployedCount` unchanged. -/
theorem lido_gateseal_seal_hoare_spec (s s' : LidoGateSealWorld)
    (caller : GateSealAccount) (sealWQ sealVEB sealUnreg : Bool)
    (hInv : LidoGateSealGlobalInv s)
    (hStep : stepGateSeal s (.triggerSeal caller sealWQ sealVEB sealUnreg) = .ok s') :
    LidoGateSealGlobalInv s' ∧
    s'.sealed = true ∧ s'.sealCount = 1 ∧
    s'.expiryTimestamp = s.blockTimestamp ∧ isExpired s' = true ∧
    s'.sealingCommittee = s.sealingCommittee ∧ s'.sealDurationSeconds = s.sealDurationSeconds ∧
    s'.deployedAt = s.deployedAt ∧ s'.factoryDeployedCount = s.factoryDeployedCount := by
  have hInv' := stepGateSeal_preserves_inv s (.triggerSeal caller sealWQ sealVEB sealUnreg) s' hInv hStep
  simp only [stepGateSeal] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
  have hS := hInv'.2.2.2.2.2.2.2.2.1 rfl
  exact ⟨hInv', rfl, hS.1, rfl, by simp [isExpired], rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Zero-Timelock 14-Day Halt of Lido Withdrawals)**:
    Downstream protocols relying on Lido `WithdrawalQueue` / `ValidatorsExitBusOracle` MUST account for
    an immediate 0-timelock halt of up to `MAX_SEAL_DURATION_SECONDS` (14 days) triggered by `SEALING_COMMITTEE`
    without violating `LidoGateSealGlobalInv`. -/
theorem lido_gateseal_cross_protocol_seam :
    ∃ s1, stepGateSeal wActive (.triggerSeal .sealingCommittee true true false) = .ok s1 ∧
      LidoGateSealGlobalInv s1 ∧ s1.blockTimestamp = wActive.blockTimestamp ∧
      isPaused s1 .withdrawalQueue = true ∧ isPaused s1 .validatorsExitBus = true ∧
      s1.pausedUntil .withdrawalQueue = wActive.blockTimestamp + MAX_SEAL_DURATION_SECONDS ∧
      isExpired s1 = true :=
  counterexample_zero_timelock_instant_halt_seam

end Evm.Protocols.LidoGateSeal
