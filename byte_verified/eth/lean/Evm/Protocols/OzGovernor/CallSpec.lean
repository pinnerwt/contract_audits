/-
  Evm/Protocols/OzGovernor/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for OpenZeppelin Governor + TimelockController
  Exports `OzGovCallSpec` for `Evm.Ecosystem.CrossProtocolTop105`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (OZ Contracts v5.7.0 `Governor.sol` + v5.6.0 `TimelockController.sol`).
    - Token/Governance Risk (`TokenRiskProfile`): `tier4UpgradeableAdmin` (TimelockController holds root admin /
      treasury authority and executes arbitrary `target.call{value}(payload)` batches after `minDelay`).
    - Trust Boundary: Single-vote replay protection (`hasVoted`) and `timelockEta` delay are inductively enforced,
      but low-quorum / borrowed-governance-token snapshot capture can still drain 100% of the treasury.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OzGovernor.Global

namespace Evm.Protocols.OzGovernor

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for OpenZeppelin Governor + TimelockController governance surface. -/
def specOzGovSurface : TokenSpec :=
  { tokenAddr := timelockAddr
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := true,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for OpenZeppelin Governor + TimelockController. -/
structure OzGovCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  governanceSurface         : TokenSpec      := specOzGovSurface
  governanceRiskTier        : RiskTier       := classifyToken specOzGovSurface
  enforcesSingleVotePerAddr : Bool           := true
  enforcesTimelockMinDelay  : Bool           := true
  vulnerableToLowQuorum     : Bool           := true
  deriving DecidableEq, Repr

def canonicalOzGovSpec : OzGovCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    Pinned to `HardforkConfig.cancun`; `tier4UpgradeableAdmin` due to arbitrary Timelock execution authority. -/
theorem ozgov_callspec_risk_profile :
    canonicalOzGovSpec.hardfork = HardforkConfig.cancun ∧
    canonicalOzGovSpec.governanceRiskTier = .tier4UpgradeableAdmin ∧
    canonicalOzGovSpec.enforcesSingleVotePerAddr = true ∧
    canonicalOzGovSpec.enforcesTimelockMinDelay = true ∧
    canonicalOzGovSpec.vulnerableToLowQuorum = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `TimelockController.execute`)**:
    Executing a ready queued proposal preserves `GovGlobalInv`, leaves voting tallies (`forVotes`, `againstVotes`,
    `quorumVotes`, `hasVoted`) and `timelockEta` unchanged, enforces quorum + majority + `blockTimestamp ≥ timelockEta`,
    and marks `executed = true`. -/
theorem ozgov_execute_hoare_spec (s s' : GovWorld) (drainAmount : Nat)
    (hInv : GovGlobalInv s)
    (hStep : stepTimelockExec s (.execute drainAmount) = .ok s') :
    GovGlobalInv s' ∧ s'.executed = true ∧ s'.forVotes = s.forVotes ∧
    s'.againstVotes = s.againstVotes ∧ s'.hasVoted = s.hasVoted ∧
    s'.timelockEta = s.timelockEta ∧ s'.forVotes ≥ s'.quorumVotes ∧
    s'.forVotes > s'.againstVotes ∧ s'.blockTimestamp ≥ s'.timelockEta := by
  have hInv' := stepTimelockExec_preserves_inv s (.execute drainAmount) s' hInv hStep
  have ⟨_, _, hPass', _, hTime', _⟩ := hInv'
  simp only [stepTimelockExec] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hVotes := hPass' (Or.inr (Or.inr rfl))
  have hTm := (hTime' rfl).1
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, hVotes.1, hVotes.2, hTm⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop105`)**:
    Low-quorum / borrowed-governance-token snapshot capture passes a treasury-draining proposal
    (draining 100% of `treasuryBal` with only 5% voting weight) while preserving `GovGlobalInv`. -/
theorem ozgov_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5 sFinal,
      stepVote witnessGovInit (.castVote attackerAddr true (500 * WAD)) = .ok s1 ∧
      stepVote s1 (.castVote honestVoterAddr false (100 * WAD)) = .ok s2 ∧
      stepVote s2 (.advanceBlock 100) = .ok s3 ∧
      stepTimelockExec s3 (.queue 172800) = .ok s4 ∧
      stepTimelockExec s4 (.advanceTime 172800) = .ok s5 ∧
      stepTimelockExec s5 (.execute (10_000 * WAD)) = .ok sFinal ∧
      sFinal.executed = true ∧
      sFinal.treasuryBal = 0 ∧
      sFinal.forVotes < 1_000 * WAD ∧
      GovGlobalInv sFinal :=
  counterexample_ozgov_low_quorum_governance_capture_seam

end Evm.Protocols.OzGovernor
