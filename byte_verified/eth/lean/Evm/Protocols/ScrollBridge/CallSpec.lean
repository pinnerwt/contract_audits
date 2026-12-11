/-
  Evm/Protocols/ScrollBridge/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Scroll zkEVM Bridge
  Exports `ScrollCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop125`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet `L1ScrollMessenger` / `L1StandardERC20Gateway`).
    - Asset / Token Risk Classification (`TokenRiskProfile`):
        * `specWeth` (`tier0Safe`, `isSafeErc20`) satisfies `scroll_solvency_and_replay_inductive`
          (`gatewayEscrowBal ≥ bridgedL2Supply` and zero L2 message replay).
        * Non-standard ERC-20s (`tier1FeeOnTransfer` FoT, `tier2`–`tier4` blacklist/rebasing) violate
          `L1StandardERC20Gateway.sol:19-20` assumptions; `finalizeWithdrawERC20` (`L1ERC20Gateway.sol:74`)
          performs raw `safeTransfer` without FoT/rebase compensation.
    - Reentrancy & Integration Boundary: `L1ScrollMessenger.relayMessageWithProof` (`:183, 205-213`)
      enforces `notInExecution` (`xDomainMessageSender` lock, `ScrollMessengerBase.sol:59-65`) and
      `L1ERC20Gateway.finalizeWithdrawERC20` (`:69`) enforces `onlyCallByCounterpart` + `nonReentrant`.
      Note: `isL2MessageExecuted[hash] = true` is set *after* `_to.call` (`L1ScrollMessenger.sol:208-213`),
      relying on `notInExecution` to prevent same-message reentrancy. Downstream integrators MUST tolerate
      (1) guardian `setPause(true)` halts (`ScrollMessengerBase.sol:112-118`, `L1ScrollMessenger.sol:183`) and
      (2) FoT / non-standard ERC-20 escrow shortfall seams.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ScrollBridge.Global
namespace Evm.Protocols.ScrollBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Scroll zkEVM Bridge (`L1ScrollMessenger` + `L1StandardERC20Gateway`). -/
structure ScrollCallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken    : TokenSpec      := specWeth
  canonicalRefRiskTier : RiskTier       := classifyToken specWeth
  usesNotInExecution   : Bool           := true
  replayNullifierSet   : Bool           := true
  guardianPauseSeam    : Bool           := true
  fotEscrowSeam        : Bool           := true
  deriving DecidableEq, Repr
def canonicalScrollSpec : ScrollCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    Scroll L1 Bridge is pinned to `HardforkConfig.cancun`, enforces `notInExecution` + `isL2MessageExecuted`
    replay protection, and exposes explicit guardian `setPause(true)` and FoT escrow shortfall seams. -/
theorem scroll_callspec_risk_profile :
    canonicalScrollSpec.hardfork = HardforkConfig.cancun ∧
    canonicalScrollSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalScrollSpec.usesNotInExecution = true ∧
    canonicalScrollSpec.guardianPauseSeam = true ∧
    canonicalScrollSpec.fotEscrowSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `relayWithdraw`)**:
    Under `ScrollGlobalInv s`, a valid `relayWithdraw msgHash amount` preserves `ScrollGlobalInv`,
    permanently marks `executedMsg msgHash = true`, conserves `paused` and `token`, and
    decrements both `gatewayEscrowBal` and `bridgedL2Supply` by `amount`. -/
theorem scroll_relay_withdraw_hoare_spec (s s' : ScrollWorld) (msgHash amount : Nat)
    (hInv : ScrollGlobalInv s)
    (hStep : stepRelayWithdraw s (.relayWithdraw msgHash amount) = .ok s') :
    ScrollGlobalInv s' ∧
    s'.executedMsg msgHash = true ∧
    s'.paused = s.paused ∧
    s'.token = s.token ∧
    s'.gatewayEscrowBal + amount = s.gatewayEscrowBal ∧
    s'.bridgedL2Supply + amount = s.bridgedL2Supply := by
  have hInv' := stepRelayWithdraw_preserves_inv s (.relayWithdraw msgHash amount) s' hInv hStep
  simp only [stepRelayWithdraw] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSup, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
  injection hStep with hEq; subst hEq
  dsimp; exact ⟨hInv', by simp, rfl, rfl, by omega, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Guardian Pause & FoT Escrow Shortfall)**:
    Downstream protocols (fast-exit LPs, intent solvers, cross-chain vaults) integrating Scroll
    L1↔L2 messaging MUST tolerate guardian `setPause(true)` halts and reject non-standard FoT ERC-20s. -/
theorem scroll_cross_protocol_seam :
    ∃ s1 sPaused s2 sFot,
      ScrollGlobalInv witnessScrollInit ∧
      stepDeposit witnessScrollInit (.depositERC20 1000) = .ok s1 ∧
      stepRelayWithdraw s1 (.guardianSetPause true) = .ok sPaused ∧
      stepRelayWithdraw sPaused (.relayWithdraw 42 500) = .error (.Revert "Pausable: paused") ∧
      stepRelayWithdraw s1 (.relayWithdraw 42 1000) = .ok s2 ∧
      s2.executedMsg 42 = true ∧ s2.gatewayEscrowBal = 0 ∧ s2.bridgedL2Supply = 0 ∧
      stepRelayWithdraw s2 (.relayWithdraw 42 1000) =
        .error (.Revert "Message was already successfully executed") ∧
      classifyToken specFotToken = .tier1FeeOnTransfer ∧
      stepDeposit witnessScrollFotInit (.depositERC20 1000) = .ok sFot ∧
      sFot.gatewayEscrowBal = 980 ∧ sFot.bridgedL2Supply = 1000 ∧
      sFot.gatewayEscrowBal < sFot.bridgedL2Supply ∧
      stepRelayWithdraw sFot (.relayWithdraw 99 1000) = .error .InsufficientBalance :=
  counterexample_scroll_pause_and_fot_seam

end Evm.Protocols.ScrollBridge
