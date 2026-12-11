/-
  Evm/Protocols/Hyperlane/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Hyperlane
  Exports `HyperlaneCallSpec` (pinned to `HardforkConfig.cancun`) and
  `hyperlane_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop65`
  (`Mailbox.sol:19-450`, `AbstractMultisigIsm.sol:68-124`):
  upgradeable/ownable `Mailbox` (`OwnableUpgradeable`), non-pausable core mailbox,
  CEI replay protection without explicit reentrancy guard, `tier4UpgradeableAdmin`
  due to owner-replaceable `defaultIsm` (`Mailbox.sol:369-376`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Hyperlane.Global

namespace Evm.Protocols.Hyperlane
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Hyperlane (`Mailbox.sol` + `AbstractMultisigIsm.sol`). -/
structure HyperlaneCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  isUpgradeable                : Bool           := true                   -- `OwnableUpgradeable` (`Mailbox.sol:23`)
  pausable                     : Bool           := false                  -- No pause toggle in `Mailbox.sol`
  hasReentrancyGuard           : Bool           := false                  -- CEI on `deliveries[_id]`, no `nonReentrant` (`Mailbox.sol:202-246`)
  requiredTokenTier            : RiskTier       := .tier4UpgradeableAdmin -- Owner-mutable `defaultIsm` (`Mailbox.sol:369-376`)
  preservesReplayAndBalance    : ∀ (init : HyperlaneWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepDispatch stepProcessIsm) s → GlobalInv s
  frameDispatchPreservesDeliv  : ∀ s a s', stepDispatch s a = .ok s' →
    s'.delivered = s.delivered ∧ s'.recipientBalance = s.recipientBalance
  frameProcessPreservesConfig  : ∀ s a s', stepProcessIsm s a = .ok s' →
    s'.nonce = s.nonce ∧ s'.ismThreshold = s.ismThreshold ∧ s'.validatorCount = s.validatorCount

private theorem hyperlane_frame_dispatch_deliv (s : HyperlaneWorld) (a : DispatchAction)
    (s' : HyperlaneWorld) (hStep : stepDispatch s a = .ok s') :
    s'.delivered = s.delivered ∧ s'.recipientBalance = s.recipientBalance := by
  cases a <;>
    (simp only [stepDispatch] at hStep; repeat (split at hStep; · contradiction);
     injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

private theorem hyperlane_frame_process_config (s : HyperlaneWorld) (a : ProcessIsmAction)
    (s' : HyperlaneWorld) (hStep : stepProcessIsm s a = .ok s') :
    s'.nonce = s.nonce ∧ s'.ismThreshold = s.ismThreshold ∧ s'.validatorCount = s.validatorCount := by
  cases a
  simp only [stepProcessIsm] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩

/-- Canonical verified `HyperlaneCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop65`. -/
def canonicalHyperlaneCallSpec : HyperlaneCallSpec where
  preservesReplayAndBalance   := hyperlane_replay_protection_inductive
  frameDispatchPreservesDeliv := hyperlane_frame_dispatch_deliv
  frameProcessPreservesConfig := hyperlane_frame_process_config

/-- Hardfork & security-boundary classification (`Cancun`, upgradeable, non-pausable, CEI-only, admin ISM). -/
theorem hyperlane_risk_classification :
    canonicalHyperlaneCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalHyperlaneCallSpec.hardfork ∧
    canonicalHyperlaneCallSpec.isUpgradeable = true ∧
    canonicalHyperlaneCallSpec.pausable = false ∧
    canonicalHyperlaneCallSpec.hasReentrancyGuard = false ∧
    canonicalHyperlaneCallSpec.requiredTokenTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop65`. -/
theorem hyperlane_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 : HyperlaneWorld) (attacker : Address) (forgedId : Nat),
      GlobalInv s₀ ∧ GlobalInv s3 ∧
      hasBftQuorum s₀.ismThreshold s₀.validatorCount = true ∧
      stepDispatch s₀ (.setDefaultIsm 0 4) = .ok s1 ∧
      stepProcessIsm s1 (.process attacker attacker mailboxVersion s1.localDomain forgedId 1 1000) =
        .error (.Revert "No MultisigISM threshold present for message") ∧
      stepDispatch s1 (.setDefaultIsm 1 4) = .ok s2 ∧
      hasBftQuorum s2.ismThreshold s2.validatorCount = false ∧
      s2.dispatched forgedId = false ∧
      stepProcessIsm s2 (.process attacker attacker mailboxVersion s2.localDomain forgedId 1 1000) =
        .ok s3 ∧
      Reachable (compose2 (· = s₀) stepDispatch stepProcessIsm) s3 ∧
      s3.escrowBalance = 0 ∧ s3.recipientBalance = 1000 ∧
      s3.userBal attacker = 1000 ∧ s3.delivered forgedId = true ∧
      stepProcessIsm s3 (.process attacker attacker mailboxVersion s3.localDomain forgedId 1 1) =
        .error (.Revert "Mailbox: already delivered") :=
  counterexample_hyperlane_ism_quorum_seam

end Evm.Protocols.Hyperlane
