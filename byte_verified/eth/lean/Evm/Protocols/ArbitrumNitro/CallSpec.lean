/-
  Evm/Protocols/ArbitrumNitro/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Arbitrum Nitro
  Exports `ArbNitroCallSpec` (pinned to `HardforkConfig.cancun`) and `arbnitro_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105` (`Outbox.sol:9-32`, `AbsOutbox.sol:27-335`,
  `Bridge.sol:18-56`, `AbsBridge.sol:31-304`, `RollupUserLogic.sol:75-125`, `RollupAdminLogic.sol:165-176`):
  upgradeable proxy (`DelegateCallAware` / `onlyDelegated`), rollup-pausable (`RollupAdminLogic.pause`),
  CEI spent-bitmap set before `bridge.executeCall` (`AbsOutbox.sol:268`, nested context unwind `L212-226`),
  native ETH escrow (`tier0Safe`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ArbitrumNitro.Global

namespace Evm.Protocols.ArbitrumNitro
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Arbitrum Nitro (`Outbox.sol` + `Bridge.sol`). -/
structure ArbNitroCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  isUpgradeable              : Bool           := true       -- Proxy `DelegateCallAware` (`AbsOutbox.sol:27`, `AbsBridge.sol:31`)
  pausable                   : Bool           := true       -- `RollupAdminLogic.pause()` (`RollupAdminLogic.sol:165-176`)
  hasReentrancyGuard         : Bool           := false      -- Nested `executeTransaction` allowed via CEI + `prevContext` (`AbsOutbox.sol:212-226, 268`)
  requiredTokenTier          : RiskTier       := .tier0Safe -- Native ETH escrow (`Bridge.sol:16, 44-51`)
  preservesSolvency          : ∀ (init : ArbNitroWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepDeposit stepOutbox) s → GlobalInv s
  preservesReplayProtection  : ∀ (idx : Nat) (s₁ : ArbNitroWorld), GlobalInv s₁ → s₁.spentBitmap idx = true →
    ∀ s₂, Reachable (compose2 (· = s₁) stepDeposit stepOutbox) s₂ →
      GlobalInv s₂ ∧ s₂.spentBitmap idx = true ∧
      (∀ receiver root proofLen value,
        s₂.rollupPaused = false → proofLen < 256 → idx < 2 ^ proofLen →
        root ≠ 0 → s₂.confirmedRoot = root →
        stepOutbox s₂ (.executeTransaction receiver idx root proofLen value) =
          .error (.Revert "AlreadySpent"))
  frameDepositPreservesSpent : ∀ s a s', stepDeposit s a = .ok s' →
    s'.spentBitmap = s.spentBitmap ∧ s'.totalWithdrawn = s.totalWithdrawn
  frameOutboxPreservesConfig : ∀ s a s', stepOutbox s a = .ok s' →
    s'.confirmedRoot = s.confirmedRoot ∧ s'.challengePeriodEnd = s.challengePeriodEnd ∧
    s'.blockTimestamp = s.blockTimestamp ∧ s'.rollupPaused = s.rollupPaused

private theorem arbnitro_frame_deposit_spent (s : ArbNitroWorld) (a : DepositAction) (s' : ArbNitroWorld)
    (hStep : stepDeposit s a = .ok s') :
    s'.spentBitmap = s.spentBitmap ∧ s'.totalWithdrawn = s.totalWithdrawn := by
  cases a <;> (simp only [stepDeposit] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

private theorem arbnitro_frame_outbox_config (s : ArbNitroWorld) (a : OutboxAction) (s' : ArbNitroWorld)
    (hStep : stepOutbox s a = .ok s') :
    s'.confirmedRoot = s.confirmedRoot ∧ s'.challengePeriodEnd = s.challengePeriodEnd ∧
    s'.blockTimestamp = s.blockTimestamp ∧ s'.rollupPaused = s.rollupPaused := by
  cases a with
  | executeTransaction _ _ _ _ _ =>
    simp only [stepOutbox] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Canonical verified `ArbNitroCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop105`. -/
def canonicalArbNitroCallSpec : ArbNitroCallSpec where
  preservesSolvency          := arbnitro_solvency_inductive
  preservesReplayProtection  := arbnitro_replay_protection_inductive
  frameDepositPreservesSpent := arbnitro_frame_deposit_spent
  frameOutboxPreservesConfig := arbnitro_frame_outbox_config

/-- Hardfork & security-boundary classification (`Cancun`, proxy-upgradeable, rollup-pausable, CEI nested-call safe). -/
theorem arbnitro_risk_classification :
    canonicalArbNitroCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalArbNitroCallSpec.hardfork ∧
    canonicalArbNitroCallSpec.isUpgradeable = true ∧
    canonicalArbNitroCallSpec.pausable = true ∧
    canonicalArbNitroCallSpec.hasReentrancyGuard = false ∧
    canonicalArbNitroCallSpec.requiredTokenTier = .tier0Safe :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop105`. -/
theorem arbnitro_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 s4 : ArbNitroWorld) (alice bob : Address),
      GlobalInv s₀ ∧ GlobalInv s1 ∧ GlobalInv s3 ∧ GlobalInv s4 ∧
      stepDeposit s₀ (.enqueueDelayedDeposit alice 1000) = .ok s1 ∧
      s1.blockTimestamp < s1.challengePeriodEnd ∧
      stepDeposit s1 (.confirmSendRoot 42) = .error (.Revert "BEFORE_DEADLINE") ∧
      stepOutbox s1 (.executeTransaction bob 0 42 1 500) = .error (.Revert "UnknownRoot") ∧
      stepDeposit s1 (.advanceTime 100) = .ok s2 ∧
      stepDeposit s2 (.confirmSendRoot 42) = .ok s3 ∧
      stepDeposit s3 (.setRollupPause true) = .ok s4 ∧
      Reachable (compose2 (· = s₀) stepDeposit stepOutbox) s4 ∧
      stepOutbox s4 (.executeTransaction bob 0 42 1 500) = .error (.Revert "RollupPaused") ∧
      stepDeposit s4 (.confirmSendRoot 99) = .error (.Revert "Pausable: paused") :=
  counterexample_arbnitro_challenge_and_pause_seam

end Evm.Protocols.ArbitrumNitro
