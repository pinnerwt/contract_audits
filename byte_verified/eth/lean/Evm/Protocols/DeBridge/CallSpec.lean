/-
  Evm/Protocols/DeBridge/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for deBridge (#158)
  Exports `DeBridgeCallSpec`, `debridge_callspec_risk_profile`, and `debridge_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop165`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (`DeBridgeGate` v4.2.1, `SignatureVerifier` v2.0.2, `FeeProxy` v4.0.1).
    - Asset Risk (`TokenRiskProfile`): `specWeth` (`tier0Safe`) satisfies exact escrow conservation & `isSubmissionUsed`
      replay protection; upgradeable gate/verifier + `DEFAULT_ADMIN_ROLE`/`GOVMONITORING_ROLE` are `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `send`/`sendMessage`/`deployNewAsset`/`withdrawFee` use `nonReentrant` (`DeBridgeGate.sol:196, 238, 350, 509`),
      whereas `claim` (`:282-334`) omits `nonReentrant` and relies on CEI (`isSubmissionUsed[id] = true` `:311`, `balance -= ...` `:887`)
      prior to external `callProxy` / ERC-20 transfers (`:898-935`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.DeBridge.Global

namespace Evm.Protocols.DeBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for deBridge (`DeBridgeGate` + `SignatureVerifier` + `FeeProxy`). -/
structure DeBridgeCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken       : TokenSpec      := specWeth
  canonicalRefRiskTier    : RiskTier       := classifyToken specWeth
  protocolAdminRiskTier   : RiskTier       := .tier4UpgradeableAdmin -- Upgradeable Gate/Verifier + Admin/GovMonitoring roles
  claimLacksNonReentrant  : Bool           := true                   -- `DeBridgeGate.claim` (`:282-290`) omits `nonReentrant` (CEI-only)
  validatorQuorumTrustSeam : Bool          := true                   -- Compromised oracle quorum (`SignatureVerifier.sol:58-114`) drains `debridge.balance`
  govPauseUnpausedFeeSeam : Bool           := true                   -- `GOVMONITORING_ROLE` halts `send`/`claim` while `withdrawFee` (`:509`) stays unpaused
  fotOutboundHaircutSeam  : Bool           := true                   -- `_send` (`:707-710`) handles FoT inbound, `_claim` (`:952`) passes FoT haircut to receiver
  deriving DecidableEq, Repr

def canonicalDeBridgeSpec : DeBridgeCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**: Cancun, `specWeth` `tier0Safe`, Gate/Verifier `tier4UpgradeableAdmin`. -/
theorem debridge_callspec_risk_profile :
    canonicalDeBridgeSpec.hardfork = HardforkConfig.cancun ∧
    canonicalDeBridgeSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalDeBridgeSpec.protocolAdminRiskTier = .tier4UpgradeableAdmin ∧
    canonicalDeBridgeSpec.claimLacksNonReentrant = true ∧
    canonicalDeBridgeSpec.validatorQuorumTrustSeam = true ∧
    canonicalDeBridgeSpec.govPauseUnpausedFeeSeam = true ∧
    canonicalDeBridgeSpec.fotOutboundHaircutSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `DeBridgeGate.claim`)**:
    Preserves `GlobalInv`, sets `isSubmissionUsed subId = true`, deducts `amount + execFee` from `debridgeBal` & `escrowBal`,
    and preserves `collectedFees`/`withdrawnFees`/`paused`/`admin`/`govMonitoring`/`feeProxy`/`token`. -/
theorem debridge_claim_hoare_spec (s s' : DeBridgeWorld) (caller receiver : Address)
    (subId amount execFee validSigs reqSigs : Nat) (hInv : GlobalInv s)
    (hStep : stepClaimGov s (.claim caller receiver subId amount execFee validSigs reqSigs) = .ok s') :
    GlobalInv s' ∧ s'.isSubmissionUsed subId = true ∧
    s'.debridgeBal + (amount + execFee) = s.debridgeBal ∧
    s'.escrowBal + (amount + execFee) = s.escrowBal ∧
    s'.collectedFees = s.collectedFees ∧ s'.withdrawnFees = s.withdrawnFees ∧
    s'.paused = s.paused ∧ s'.admin = s.admin ∧ s'.govMonitoring = s.govMonitoring ∧
    s'.feeProxy = s.feeProxy ∧ s'.token = s.token := by
  have hInv' := stepClaimGov_preserves_inv s (.claim caller receiver subId amount execFee validSigs reqSigs) s' hInv hStep
  simp only [stepClaimGov] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hDb, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', by simp [updNat], by dsimp; omega, by dsimp; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Validator Quorum Drain, Asymmetric Pause & FoT Outbound Haircut)**. -/
theorem debridge_cross_protocol_seam :
    ∃ (user attacker admin govMon feePrx : Address) (s1 s2 sPaused sFee sF1 sF2 : DeBridgeWorld),
      let s0 := mkDeBridgeInit specWeth user admin govMon feePrx
      let sF0 := mkDeBridgeInit specFot100Bps user admin govMon feePrx
      GlobalInv s0 ∧ stepUserFee s0 (.send user 1000 false) = .ok s1 ∧
      s1.debridgeBal = 990 ∧ s1.collectedFees = 10 ∧
      stepClaimGov s1 (.claim attacker attacker 42 990 0 8 1) = .ok s2 ∧
      s2.debridgeBal = 0 ∧ s2.userBal attacker = 990 ∧
      stepClaimGov s2 (.claim attacker attacker 42 990 0 8 1) = .error (.Revert "SubmissionUsed") ∧
      stepClaimGov s2 (.pause govMon) = .ok sPaused ∧
      stepClaimGov sPaused (.claim user user 99 0 0 8 1) = .error (.Revert "Pausable: paused") ∧
      stepClaimGov sPaused (.unpause govMon) = .error (.Revert "AdminBadRole") ∧
      stepUserFee sPaused (.withdrawFee feePrx) = .ok sFee ∧ sFee.escrowBal = 0 ∧
      ¬ isSafeErc20 sF0.token ∧ stepUserFee sF0 (.send user 1000 false) = .ok sF1 ∧
      stepClaimGov sF1 (.claim attacker attacker 7 981 0 8 1) = .ok sF2 ∧
      sF2.debridgeBal = 0 ∧ sF2.userBal attacker < 981 :=
  counterexample_debridge_quorum_drain_pause_and_fot_seam

end Evm.Protocols.DeBridge
