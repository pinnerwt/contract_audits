/-
  Evm/Protocols/CompoundBravo/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Compound Governor Bravo + Timelock
  Exports `CompoundBravoCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop165`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet governance + timelock).
    - Token Risk Classification (`TokenRiskProfile`):
        * `COMP` governance token (`specComp`, `Comp.sol`): `tier0Safe` (0 fee, non-rebasing, no hook/blacklist, immutable).
        * `GovernorBravoDelegator` is an upgradeable proxy controlled by `Timelock` (`GovernorBravoDelegate.sol:384-418`).
    - Reentrancy & Integration Boundary:
        * `GovernorBravoDelegate.execute` sets `proposal.executed = true` (`146`) and `Timelock.executeTransaction`
          clears `queuedTransactions[txHash] = false` (`Timelock.sol:89`) BEFORE external `target.call` (`100`).
        * Downstream protocols governed by `Timelock` MUST account for:
            1. Low 4% `quorumVotes` (`400,000 / 10,000,000` COMP, `GovernorBravoDelegate.sol:30`) allowing
               100% Timelock treasury drain during voter apathy.
            2. Permissionless `cancel` griefing when a non-whitelisted proposer's prior votes dip below
               `proposalThreshold`, even after `Succeeded` and `Queued` (`GovernorBravoDelegate.sol:157-178`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CompoundBravo.Global

namespace Evm.Protocols.CompoundBravo
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Compound Governor Bravo + Timelock. -/
structure CompoundBravoCallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  governanceToken             : TokenSpec      := specComp
  governanceTokenRiskTier     : RiskTier       := classifyToken specComp
  hasCeiSingleExecution       : Bool           := true
  hasReadOnlyReentrancyLock   : Bool           := false
  lowQuorumCaptureSeam        : Bool           := true
  cancelBelowThresholdSeam    : Bool           := true
  deriving DecidableEq, Repr

def canonicalCompoundBravoSpec : CompoundBravoCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `COMP` classifies as `tier0Safe`, enforces CEI single-execution,
    and exposes both `lowQuorumCaptureSeam` and `cancelBelowThresholdSeam`. -/
theorem compound_bravo_callspec_risk_profile :
    canonicalCompoundBravoSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCompoundBravoSpec.governanceToken.flags.feeBps = 0 ∧
    canonicalCompoundBravoSpec.governanceTokenRiskTier = .tier0Safe ∧
    canonicalCompoundBravoSpec.hasCeiSingleExecution = true ∧
    canonicalCompoundBravoSpec.lowQuorumCaptureSeam = true ∧
    canonicalCompoundBravoSpec.cancelBelowThresholdSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `execute`)**:
    Under `CompoundBravoGlobalInv s`, any successful `stepTimelock s .execute` preserves `CompoundBravoGlobalInv`,
    marks `executed = true`, clears `queuedTx = false`, enforces `blockTimestamp ≥ eta ≥ queuedAt + MINIMUM_DELAY`,
    and leaves `votingDelay`, `votingPeriod`, `proposalThreshold`, and `timelockDelay` unchanged. -/
theorem compound_bravo_execute_hoare_spec (s s' : CompoundBravoWorld)
    (hInv : CompoundBravoGlobalInv s)
    (hStep : stepTimelock s .execute = .ok s') :
    CompoundBravoGlobalInv s' ∧
    s'.propExecuted = true ∧ s'.queuedTx = false ∧
    s'.blockTimestamp ≥ s'.propEta ∧
    s'.propEta ≥ s'.propQueuedAt + MINIMUM_DELAY ∧
    s'.votingDelay = s.votingDelay ∧ s'.votingPeriod = s.votingPeriod ∧
    s'.proposalThreshold = s.proposalThreshold ∧ s'.timelockDelay = s.timelockDelay := by
  have hInv' := stepTimelock_preserves_inv s .execute s' hInv hStep
  simp only [stepTimelock] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hExecProp := hInv'.2.2.2.2.2.2.2.2.2.2.1 rfl
  exact ⟨hInv', rfl, rfl, hExecProp.2.2.2.2, hExecProp.2.2.2.1, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — 4% Low-Quorum Treasury Drain)**:
    Downstream protocols governed by Compound Timelock MUST account for 4% `quorumVotes` (`400,000 / 10,000,000` COMP)
    enabling 100% Timelock treasury drain during voter apathy without violating `CompoundBravoGlobalInv`. -/
theorem compound_bravo_cross_protocol_seam :
    ∃ s1 s2, stepGovernance wQueued (.advanceChain 14_400 MINIMUM_DELAY) = .ok s1 ∧
      stepTimelock s1 .execute = .ok s2 ∧ CompoundBravoGlobalInv s2 ∧
      s2.priorVotes .attacker = 400_000 ∧ s2.priorVotes .honestWhale = 9_600_000 ∧
      s2.treasuryBal .timelock = 0 ∧ s2.treasuryBal .attacker = 1_000_000 :=
  counterexample_low_quorum_treasury_drain_seam

end Evm.Protocols.CompoundBravo
