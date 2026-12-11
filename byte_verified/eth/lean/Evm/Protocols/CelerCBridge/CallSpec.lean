/-
  Evm/Protocols/CelerCBridge/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Celer cBridge
  Exports `CelerCBridgeCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet `Bridge` / `Pool` / `Signers`).
    - Asset / Token Risk Classification (`TokenRiskProfile`):
        * `specWeth` (`tier0Safe`, `isSafeErc20`) satisfies `celer_cbridge_solvency_cap_replay_inductive`.
        * Fee-on-transfer / rebasing tokens (`tier1` / `tier3`) lack balance-diff checks (`Bridge.sol:49, 68`,
          `Pool.sol:55, 62`), causing immediate pool escrow shortfalls.
    - Reentrancy & Integration Boundary: `Bridge.send` (`:66`) & `Pool.addLiquidity` (`:59`) use `nonReentrant`;
      `Bridge.relay` (`:125`), `Pool.withdraw` (`:87`), `Pool.executeDelayedTransfer` (`:113`) rely on CEI.
      Integrators MUST tolerate SGN `+2/3` quorum (`Signers.sol:103`), `delayThresholds`/`delayPeriod`
      (`DelayedTransfer.sol:57`), `epochVolumeCaps` (`VolumeControl.sol:45`), and `Pauser.pause()` halts.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CelerCBridge.Global
namespace Evm.Protocols.CelerCBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Celer cBridge (`Bridge.sol` / `Pool.sol` / `Signers.sol`). -/
structure CelerCBridgeCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken     : TokenSpec      := specWeth
  canonicalRefRiskTier  : RiskTier       := classifyToken specWeth
  rejectsFeeOnTransfer  : Bool           := false
  enforcesQuorum2Of3    : Bool           := true
  enforcesEpochVolCap   : Bool           := true
  enforcesDelayQueue    : Bool           := true
  pauserHaltSeam        : Bool           := true
  deriving DecidableEq, Repr
def canonicalCelerCBridgeSpec : CelerCBridgeCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    Celer cBridge is pinned to `HardforkConfig.cancun`, does NOT guard against FoT deposits (`Bridge.sol:49, 68`),
    enforces `+2/3` SGN quorum, `epochVolumeCaps`, `delayThresholds`, and exposes a `Pauser.pause()` halt seam. -/
theorem celer_cbridge_callspec_risk_profile :
    canonicalCelerCBridgeSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCelerCBridgeSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalCelerCBridgeSpec.rejectsFeeOnTransfer = false ∧
    canonicalCelerCBridgeSpec.enforcesQuorum2Of3 = true ∧
    canonicalCelerCBridgeSpec.enforcesEpochVolCap = true ∧
    canonicalCelerCBridgeSpec.enforcesDelayQueue = true ∧
    canonicalCelerCBridgeSpec.pauserHaltSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Bridge.send`)**:
    Under `CBridgeGlobalInv s`, a valid `send txId amount` preserves `CBridgeGlobalInv`, marks `transfers txId`,
    conserves `paused`, `token`, and `epochVolume`, and increments `poolEscrowBal` and `accountedLiq` by `amount`. -/
theorem celer_cbridge_send_hoare_spec (s s' : CBridgeWorld) (txId amount : Nat)
    (hInv : CBridgeGlobalInv s) (hStep : stepInbound s (.send txId amount) = .ok s') :
    CBridgeGlobalInv s' ∧ s'.transfers txId = true ∧ s'.paused = s.paused ∧ s'.token = s.token ∧
    s'.epochVolume = s.epochVolume ∧ s'.poolEscrowBal = s.poolEscrowBal + amount ∧
    s'.accountedLiq = s.accountedLiq + amount := by
  have hInv' := stepInbound_preserves_inv s (.send txId amount) s' hInv hStep
  simp only [stepInbound] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
  have hDeliv := safeErc20_exact_delivery s.token amount hInv.1
  dsimp; exact ⟨hInv', by simp, rfl, rfl, rfl, by omega, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Quorum, DelayThreshold, EpochVolumeCap, Pause & FoT Shortfall)**:
    Downstream integrators settling via Celer cBridge MUST tolerate SGN `+2/3` quorum reverts, `delayThresholds`/
    `delayPeriod` queuing, `epochVolumeCaps`, `Pauser.pause()` halts, and MUST NOT bridge FoT tokens. -/
theorem celer_cbridge_cross_protocol_seam :
    ∃ s1 sDel sLock sUnlock sPaused sFot,
      CBridgeGlobalInv witnessCBridgeInit ∧
      stepInbound witnessCBridgeInit (.send 1 1000) = .ok s1 ∧
      stepOutbound s1 (.relay 2 400 66) = .error (.Revert "quorum not reached") ∧
      stepOutbound s1 (.relay 2 400 67) = .ok sDel ∧
      stepOutbound sDel (.relay 3 200 67) = .error (.Revert "volume exceeds cap") ∧
      stepOutbound sDel (.advanceTime 60) = .ok sLock ∧
      stepOutbound sLock (.executeDelayed 2) = .error (.Revert "delayed transfer still locked") ∧
      stepOutbound sLock (.advanceTime 1) = .ok sUnlock ∧
      stepOutbound sUnlock (.adminSetPaused true) = .ok sPaused ∧
      stepOutbound sPaused (.executeDelayed 2) = .error (.Revert "Pausable: paused") ∧
      stepInbound { witnessCBridgeInit with token := specFotToken } (.send 1 1000) = .ok sFot ∧
      sFot.poolEscrowBal = 950 ∧ sFot.accountedLiq = 1000 ∧ sFot.poolEscrowBal < sFot.accountedLiq :=
  counterexample_celer_cbridge_seams

end Evm.Protocols.CelerCBridge
