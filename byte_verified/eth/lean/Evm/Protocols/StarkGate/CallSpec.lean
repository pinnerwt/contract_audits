/-
  Evm/Protocols/StarkGate/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for StarkGate Bridge (#159)
  Exports `StarkGateCallSpec`, `starkgate_callspec_risk_profile`, and `starkgate_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop165`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (`StarknetTokenBridge`, `StarknetERC20Bridge`, `StarknetEthBridge`).
    - Asset Risk (`TokenRiskProfile`): `specWeth` (`tier0Safe`) satisfies exact L1 escrow solvency & L2→L1 message
      single-consumption; `acceptDeposit` (`StarknetTokenBridge.sol:156-162`) lacks FoT balance-delta checks;
      `ProxySupportImpl` + `Roles` (`Manager`/`AppGovernor`/`SecurityAgent`/`SecurityAdmin`) are `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `withdraw` (`:490-508`) and `depositReclaim` (`:597-612`) follow CEI (`consumeMessage` /
      `consumeWithdrawQuota` / `cancelL1ToL2Message` before `transferOutFunds`), including ETH `performEthTransfer`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.StarkGate.Global

namespace Evm.Protocols.StarkGate
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Starknet StarkGate Bridge (`Token` + `ERC20` + `ETH`). -/
structure StarkGateCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken            : TokenSpec      := specWeth
  canonicalRefRiskTier         : RiskTier       := classifyToken specWeth
  protocolAdminRiskTier        : RiskTier       := .tier4UpgradeableAdmin -- `ProxySupportImpl` + 4 governance roles
  enforcesFotBalanceDelta      : Bool           := false                  -- `acceptDeposit` (`:156-162`) lacks delta check
  followsCeiOnWithdrawReclaim  : Bool           := true                   -- `consumeMessage`/`cancelL1ToL2Message` before transfer
  dailyWithdrawalLimitHaltSeam : Bool           := true                   -- `SecurityAgent` 5% daily cap; `SecurityAdmin` to disable
  deactivateAndCapDepositSeam  : Bool           := true                   -- `deactivate`/`setMaxTotalBalance` halt deposits only
  deriving DecidableEq, Repr

def canonicalStarkGateSpec : StarkGateCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**: Cancun, `specWeth` `tier0Safe`, proxy/roles `tier4UpgradeableAdmin`. -/
theorem starkgate_callspec_risk_profile :
    canonicalStarkGateSpec.hardfork = HardforkConfig.cancun ∧
    canonicalStarkGateSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalStarkGateSpec.protocolAdminRiskTier = .tier4UpgradeableAdmin ∧
    canonicalStarkGateSpec.enforcesFotBalanceDelta = false ∧
    canonicalStarkGateSpec.followsCeiOnWithdrawReclaim = true ∧
    canonicalStarkGateSpec.dailyWithdrawalLimitHaltSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for L2→L1 `withdraw`)**:
    Preserves `GlobalInv`, clears `l2ToL1Msgs msgId = none` (single-consumption), preserves governance/token/status
    fields, and decrements both `escrowBal` and `l2BridgedSupply` by `wm.amount`. -/
theorem starkgate_withdraw_hoare_spec (s s' : StarkGateWorld) (msgId : Nat) (recipient : Address) (wm : WithdrawMsg)
    (hInv : GlobalInv s) (hMsg : s.l2ToL1Msgs msgId = some wm)
    (hStep : stepUser s (.withdraw msgId recipient) = .ok s') :
    GlobalInv s' ∧ s'.l2ToL1Msgs msgId = none ∧
    s'.tokenStatus = s.tokenStatus ∧ s'.manager = s.manager ∧ s'.appGovernor = s.appGovernor ∧
    s'.securityAgent = s.securityAgent ∧ s'.securityAdmin = s.securityAdmin ∧ s'.token = s.token ∧
    s'.escrowBal + wm.amount = s.escrowBal ∧ s'.l2BridgedSupply + wm.amount = s.l2BridgedSupply := by
  have hInv' := stepUser_preserves_inv s (.withdraw msgId recipient) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  simp only [hMsg] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSup, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', by simp [updNat], rfl, rfl, rfl, rfl, rfl, rfl, by dsimp; omega, by dsimp; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — FoT Insolvency, 5% Withdrawal Limit Halt & Deactivate/Cap Seam)**. -/
theorem starkgate_cross_protocol_seam :
    ∃ (user mgr gov agent admin : Address) (s1 s2 s3 sLim sCap sDeact sW sF1 sF2 sF3 : StarkGateWorld),
      let s0 := mkStarkGateInit specWeth user mgr gov agent admin
      let sF0 := mkStarkGateInit specFot100Bps user mgr gov agent admin
      GlobalInv s0 ∧
      stepUser s0 (.deposit user 1000) = .ok s1 ∧ stepL2Admin s1 (.l2ProcessDeposit 0) = .ok s2 ∧
      stepL2Admin s2 (.l2InitiateWithdraw 1 user 100) = .ok s3 ∧ stepL2Admin s3 (.enableWithdrawalLimit agent) = .ok sLim ∧
      stepUser sLim (.withdraw 1 user) = .error (.Revert "EXCEEDS_GLOBAL_WITHDRAW_LIMIT") ∧
      stepL2Admin sLim (.disableWithdrawalLimit agent) = .error (.Revert "ONLY_SECURITY_ADMIN") ∧
      stepL2Admin s3 (.setMaxTotalBalance gov 500) = .ok sCap ∧
      stepUser sCap (.deposit user 100) = .error (.Revert "MAX_BALANCE_EXCEEDED") ∧
      stepL2Admin sCap (.deactivate mgr) = .ok sDeact ∧
      stepUser sDeact (.deposit user 100) = .error (.Revert "TOKEN_NOT_SERVICED") ∧
      stepUser sDeact (.withdraw 1 user) = .ok sW ∧
      stepUser sW (.withdraw 1 user) = .error (.Revert "NO_MESSAGE_TO_CONSUME") ∧
      ¬ isSafeErc20 sF0.token ∧
      stepUser sF0 (.deposit user 1000) = .ok sF1 ∧ sF1.escrowBal < sF1.l2BridgedSupply ∧
      stepUser sF1 (.depositCancelRequest user 0) = .ok sF2 ∧ stepL2Admin sF2 (.advanceTime 432000) = .ok sF3 ∧
      stepUser sF3 (.depositReclaim user 0) = .error .InsufficientBalance :=
  counterexample_starkgate_fot_solvency_and_limit_seams

end Evm.Protocols.StarkGate
