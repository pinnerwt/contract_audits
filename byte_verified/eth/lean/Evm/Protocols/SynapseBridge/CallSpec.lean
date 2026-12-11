/-
  Evm/Protocols/SynapseBridge/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Synapse Bridge (#129)
  Exports `SynapseBridgeCallSpec`, `synapse_bridge_callspec_risk_profile`, and
  `synapse_bridge_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (`SynapseBridge.sol` + `Swap.sol`).
    - Asset / Token Risk Classification (`TokenRiskProfile`): `specWeth` (`tier0Safe`) satisfies
      exact escrow conservation & `kappa` replay protection; FoT tokens break escrow conservation
      (`deposit` `:165-173` has no balance-delta check); bridge admin/MPC is `tier4UpgradeableAdmin`.
    - Reentrancy & Integration Boundary: `deposit`/`redeem`/`withdraw`/`mint`/`mintAndSwap`/`withdrawAndRemove`
      use `nonReentrant whenNotPaused` + CEI `kappaMap[kappa] = true` (`:209-210, 241-242`);
      `withdrawFees` (`:138-145`) omits `nonReentrant` and zeros `fees[token]` after `safeTransfer`.
      `Swap.sol` (`:361-453`) is `nonReentrant whenNotPaused`; failed swaps fall back to raw token transfer.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SynapseBridge.Global

namespace Evm.Protocols.SynapseBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Synapse Bridge (`SynapseBridge.sol` + `Swap.sol`). -/
structure SynapseBridgeCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken        : TokenSpec      := specWeth
  canonicalRefRiskTier     : RiskTier       := classifyToken specWeth
  protocolAdminRiskTier    : RiskTier       := .tier4UpgradeableAdmin -- Upgradeable + `NODEGROUP_ROLE` MPC + `GOVERNANCE_ROLE`
  rejectsFeeOnTransfer     : Bool           := false                  -- `deposit` (`:171-172`) lacks balance-delta check
  usesNonReentrantCEI      : Bool           := true                   -- `nonReentrant` + `kappaMap[kappa] = true` before transfer
  withdrawFeesMissingGuard : Bool           := true                   -- `withdrawFees` (`:138-145`) lacks `nonReentrant` & CEI
  nodeGroupDrainSeam       : Bool           := true                   -- `NODEGROUP_ROLE` can drain escrow & fees (`:200-221`)
  governancePauseSeam      : Bool           := true                   -- `GOVERNANCE_ROLE` `pause()` halts bridge (`:148-156`)
  deriving DecidableEq, Repr

def canonicalSynapseBridgeSpec : SynapseBridgeCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**: Cancun, `specWeth` `tier0Safe`, admin/MPC `tier4UpgradeableAdmin`. -/
theorem synapse_bridge_callspec_risk_profile :
    canonicalSynapseBridgeSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSynapseBridgeSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalSynapseBridgeSpec.protocolAdminRiskTier = .tier4UpgradeableAdmin ∧
    canonicalSynapseBridgeSpec.rejectsFeeOnTransfer = false ∧
    canonicalSynapseBridgeSpec.nodeGroupDrainSeam = true ∧
    canonicalSynapseBridgeSpec.governancePauseSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `withdraw`)**:
    Under `GlobalInv s`, a valid `withdraw caller to amount fee kappa` preserves `GlobalInv`,
    permanently marks `kappaMap kappa = true`, preserves `paused`/`nodeGroup`/`governance`/`token`,
    increments `feesAccrued` by `fee`, and decrements `escrowBal` by `amount - fee`. -/
theorem synapse_withdraw_hoare_spec (s s' : SynapseBridgeWorld) (caller to : Address)
    (amount fee kappa : Nat) (hInv : GlobalInv s)
    (hStep : stepBridge s (.withdraw caller to amount fee kappa) = .ok s') :
    GlobalInv s' ∧ s'.kappaMap kappa = true ∧ s'.paused = s.paused ∧
    s'.nodeGroup = s.nodeGroup ∧ s'.governance = s.governance ∧ s'.token = s.token ∧
    s'.feesAccrued = s.feesAccrued + fee ∧ s'.escrowBal + (amount - fee) = s.escrowBal := by
  have hInv' := stepBridge_preserves_inv s (.withdraw caller to amount fee kappa) s' hInv hStep
  simp only [stepBridge] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', by simp [updNat], rfl, rfl, rfl, rfl, rfl, by dsimp; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — `NODEGROUP_ROLE` Drain, Fee Insolvency, Pause & FoT)**:
    Downstream protocols integrating Synapse Bridge MUST tolerate `NODEGROUP_ROLE` MPC escrow/fee
    drain, `GOVERNANCE_ROLE` `pause()` halts, and FoT deposit escrow shortfall. -/
theorem synapse_bridge_cross_protocol_seam :
    ∃ (user attacker node gov : Address) (s1 s2 s3 sPaused sFot1 : SynapseBridgeWorld),
      let s0 := mkSynapseInit specWeth user node gov
      let sFot0 := mkSynapseInit specFot100Bps user node gov
      GlobalInv s0 ∧
      stepUser s0 (.deposit user 1000) = .ok s1 ∧
      stepBridge s1 (.withdraw node attacker 1000 100 1) = .ok s2 ∧
      stepBridge s2 (.withdraw node attacker 100 0 2) = .ok s3 ∧
      s3.escrowBal = 0 ∧ s3.feesAccrued = 100 ∧ s3.escrowBal < s3.feesAccrued ∧
      s3.userBal attacker = 1000 ∧
      stepBridge s3 (.withdrawFees gov gov) = .error .InsufficientBalance ∧
      stepBridge s2 (.withdraw node attacker 100 0 1) = .error (.Revert "Kappa is already present") ∧
      stepBridge s1 (.setPaused gov true) = .ok sPaused ∧
      stepUser sPaused (.deposit user 1) = .error (.Revert "Pausable: paused") ∧
      stepBridge sPaused (.withdraw node attacker 100 0 3) = .error (.Revert "Pausable: paused") ∧
      ¬ isSafeErc20 sFot0.token ∧
      stepUser sFot0 (.deposit user 1000) = .ok sFot1 ∧
      sFot1.escrowBal = 990 ∧ sFot1.totalDeposited = 1000 ∧
      sFot1.escrowBal < sFot1.totalDeposited :=
  counterexample_synapse_mpc_drain_pause_and_fot_seam

end Evm.Protocols.SynapseBridge
