/-
  Evm/Protocols/OzGovernor/Global.lean — Formal Verification of OpenZeppelin Governor + TimelockController
  Audited Solidity (`/home/pgi/trading/audits/evm-next105/oz-gov/contracts/governance/`):
    - `Governor.sol` (`state`:139-174, `proposalSnapshot`:182-184, `proposalDeadline`:187-189,
      `propose`:270-336, `queue`:339-362, `execute`:388-424, `cancel`:447-490, `castVote`:507-510, 625-646, `quorum`:798)
    - `extensions/GovernorCountingSimple.sol` (`_quorumReached`:52-56, `_voteSucceeded`:61-65, `_countVote`:70-93)
    - `extensions/GovernorTimelockControl.sol` (`_queueOperations`:77-91, `_executeOperations`:97-108)
    - `TimelockController.sol` (`getOperationState`:205-216, `getMinDelay`:223-225, `schedule`:264-323, `cancel`:332-342, `execute`:356-435)
  Composes raw `stepVote` + `stepTimelockExec` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.OzGovernor
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

def WAD : Nat := 10 ^ 18
def governorAddr : Address := addr 0x607E
def timelockAddr : Address := addr 0x71DE
def attackerAddr : Address := addr 0xBAD1
def honestVoterAddr : Address := addr 0xA0B1
/-- Verbatim `IGovernor.ProposalState` (`Governor.sol:139-174`). -/
inductive ProposalState where | pending | active | defeated | succeeded | queued | executed | canceled
  deriving DecidableEq, Repr, Inhabited
/-- Global OpenZeppelin Governor + TimelockController state. -/
structure GovWorld where
  proposalState  : ProposalState  -- `Governor.state(proposalId)` (`Governor.sol:139-174`)
  snapshotBlock  : Nat            -- `proposalSnapshot` / `voteStart` (`Governor.sol:182-184, 315`)
  deadlineBlock  : Nat            -- `proposalDeadline` / `voteStart + voteDuration` (`Governor.sol:187-189`)
  forVotes       : Nat            -- `ProposalVote.forVotes` (`GovernorCountingSimple.sol:23`)
  againstVotes   : Nat            -- `ProposalVote.againstVotes` (`GovernorCountingSimple.sol:22`)
  quorumVotes    : Nat            -- `quorum(proposalSnapshot)` (`Governor.sol:798`)
  hasVoted       : Address → Bool -- `ProposalVote.hasVoted` (`GovernorCountingSimple.sol:25, 79`)
  timelockEta    : Nat            -- `ProposalCore.etaSeconds` / `_timestamps[id]` (`TimelockController.sol:322`)
  minDelay       : Nat            -- `TimelockController._minDelay` (`TimelockController.sol:31, 223`)
  blockNumber    : Nat            -- `clock()` in block-number mode (`Governor.sol:157, 785`)
  blockTimestamp : Nat            -- `block.timestamp` for `TimelockController` (`TimelockController.sol:211`)
  executed       : Bool           -- `ProposalCore.executed` (`Governor.sol:42, 403`)
  treasuryBal    : Nat            -- Treasury assets held by `TimelockController` (`GovernorTimelockControl.sol:15-16`)

def updAddrBool (f : Address → Bool) (a : Address) (v : Bool) : Address → Bool :=
  fun x => if x == a then v else f x

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive VoteAction where | castVote (voter : Address) (supportFor : Bool) (weight : Nat) | advanceBlock (delta : Nat)
  deriving DecidableEq, Repr
inductive TimelockExecAction where | queue (delay : Nat) | advanceTime (delta : Nat) | execute (drainAmount : Nat) | cancel
  deriving DecidableEq, Repr

/-- Raw `stepVote` transition (`Governor.sol:159-174, 625-646`, `GovernorCountingSimple.sol:52-93`). -/
def stepVote (s : GovWorld) (act : VoteAction) : RuntimeResult GovWorld :=
  match act with
  | .castVote voter supportFor weight =>
      if s.proposalState != .active then .error (.Revert "GovernorUnexpectedProposalState") -- `Governor.sol:632`
      else if s.blockNumber ≤ s.snapshotBlock || s.blockNumber > s.deadlineBlock then
        .error (.Revert "GovernorUnexpectedProposalState") -- `Governor.sol:159-166`
      else if s.hasVoted voter then .error (.Revert "GovernorAlreadyCastVote") -- `GovernorCountingSimple.sol:79`
      else .ok { s with
        hasVoted     := updAddrBool s.hasVoted voter true
        forVotes     := if supportFor then s.forVotes + weight else s.forVotes
        againstVotes := if supportFor then s.againstVotes else s.againstVotes + weight }
  | .advanceBlock delta =>
      let nextBlk := s.blockNumber + delta
      let nextState := match s.proposalState with
        | .pending =>
            if nextBlk ≤ s.snapshotBlock then .pending
            else if nextBlk ≤ s.deadlineBlock then .active
            else if s.forVotes ≥ s.quorumVotes && s.forVotes > s.againstVotes then .succeeded else .defeated
        | .active =>
            if nextBlk ≤ s.deadlineBlock then .active
            else if s.forVotes ≥ s.quorumVotes && s.forVotes > s.againstVotes then .succeeded else .defeated
        | other => other
      .ok { s with blockNumber := nextBlk, proposalState := nextState }

/-- Raw `stepTimelockExec` transition (`Governor.sol:339-424`, `TimelockController.sol:205-216, 314-435`). -/
def stepTimelockExec (s : GovWorld) (act : TimelockExecAction) : RuntimeResult GovWorld :=
  match act with
  | .queue delay =>
      if s.proposalState != .succeeded then .error (.Revert "GovernorUnexpectedProposalState") -- `Governor.sol:348`
      else if delay < s.minDelay then .error (.Revert "TimelockInsufficientDelay") -- `TimelockController.sol:319-321`
      else .ok { s with proposalState := .queued, timelockEta := s.blockTimestamp + delay } -- `TimelockController.sol:322`
  | .advanceTime delta => .ok { s with blockTimestamp := s.blockTimestamp + delta }
  | .execute drainAmount =>
      if s.proposalState != .queued || s.executed then .error (.Revert "GovernorUnexpectedProposalState") -- `Governor.sol:397-403`
      else if s.timelockEta ≤ 1 || s.blockTimestamp < s.timelockEta then
        .error (.Revert "TimelockUnexpectedOperationState") -- `TimelockController.sol:205-215, 419-421`
      else if drainAmount > s.treasuryBal then .error .InsufficientBalance
      else .ok { s with executed := true, proposalState := .executed, treasuryBal := s.treasuryBal - drainAmount }
  | .cancel =>
      if (s.proposalState != .pending && s.proposalState != .queued) || s.executed then
        .error (.Revert "GovernorUnexpectedProposalState") -- `Governor.sol:478-484`
      else .ok { s with proposalState := .canceled, timelockEta := 0 } -- `TimelockController.sol:339`

/-! ### Global Invariant & Wrapper-Free Composition -/
def GovGlobalInv (s : GovWorld) : Prop :=
  s.snapshotBlock < s.deadlineBlock ∧ 2 ≤ s.minDelay ∧
  ((s.proposalState = .succeeded ∨ s.proposalState = .queued ∨ s.executed = true) →
    s.forVotes ≥ s.quorumVotes ∧ s.forVotes > s.againstVotes) ∧
  (s.executed = true ↔ s.proposalState = .executed) ∧
  (s.executed = true → s.blockTimestamp ≥ s.timelockEta ∧ s.timelockEta ≥ s.minDelay) ∧
  (s.proposalState = .queued → s.executed = false ∧ s.timelockEta ≥ s.minDelay)

def govSystem (init : GovWorld → Prop) : EvmSystem GovWorld (Action2 VoteAction TimelockExecAction) :=
  compose2 init stepVote stepTimelockExec

theorem stepVote_preserves_inv (s : GovWorld) (act : VoteAction) (s' : GovWorld)
    (hInv : GovGlobalInv s) (hStep : stepVote s act = .ok s') : GovGlobalInv s' := by
  rcases hInv with ⟨hWin, hDelay, hPass, hExecIff, hExecTime, hQueued⟩
  cases act with
  | castVote voter supportFor weight =>
      simp only [stepVote] at hStep
      rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hIsAct : s.proposalState = .active := by cases hs : s.proposalState <;> simp [hs] at hAct ⊢
      have hNotExec : s.executed = false := by
        cases he : s.executed; · rfl
        · have := hExecIff.mp he; rw [hIsAct] at this; cases this
      simp only [GovGlobalInv, hIsAct, hNotExec]; exact ⟨hWin, hDelay, by simp, by simp, by simp, by simp⟩
  | advanceBlock delta =>
      simp only [stepVote] at hStep; injection hStep with hEq; subst hEq
      have hNonExec : s.proposalState = .pending ∨ s.proposalState = .active → s.executed = false := by
        intro hpa; cases he : s.executed; · rfl
        · have := hExecIff.mp he; rcases hpa with h | h <;> (rw [h] at this; cases this)
      cases hs : s.proposalState
      · have hne := hNonExec (Or.inl hs); simp only [GovGlobalInv, hne]
        by_cases h1 : s.blockNumber + delta ≤ s.snapshotBlock
        · simp [h1]; exact ⟨hWin, hDelay⟩
        · by_cases h2 : s.blockNumber + delta ≤ s.deadlineBlock
          · simp [h1, h2]; exact ⟨hWin, hDelay⟩
          · by_cases h3 : s.quorumVotes ≤ s.forVotes ∧ s.againstVotes < s.forVotes
            · simp [h1, h2, h3.1, h3.2]; exact ⟨hWin, hDelay⟩
            · have hb : (decide (s.quorumVotes ≤ s.forVotes) && decide (s.againstVotes < s.forVotes)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              simp [h1, h2, hb]; exact ⟨hWin, hDelay⟩
      · have hne := hNonExec (Or.inr hs); simp only [GovGlobalInv, hne]
        by_cases h2 : s.blockNumber + delta ≤ s.deadlineBlock
        · simp [h2]; exact ⟨hWin, hDelay⟩
        · by_cases h3 : s.quorumVotes ≤ s.forVotes ∧ s.againstVotes < s.forVotes
          · simp [h2, h3.1, h3.2]; exact ⟨hWin, hDelay⟩
          · have hb : (decide (s.quorumVotes ≤ s.forVotes) && decide (s.againstVotes < s.forVotes)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            simp [h2, hb]; exact ⟨hWin, hDelay⟩
      all_goals
        simp only [GovGlobalInv] at *; simp only [hs] at hPass hExecIff hExecTime hQueued ⊢
        exact ⟨hWin, hDelay, hPass, hExecIff, hExecTime, hQueued⟩

theorem stepTimelockExec_preserves_inv (s : GovWorld) (act : TimelockExecAction) (s' : GovWorld)
    (hInv : GovGlobalInv s) (hStep : stepTimelockExec s act = .ok s') : GovGlobalInv s' := by
  rcases hInv with ⟨hWin, hDelay, hPass, hExecIff, hExecTime, hQueued⟩
  cases act with
  | queue delay =>
      simp only [stepTimelockExec] at hStep
      rcases ite_err_eq_ok hStep with ⟨hSucc, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hMin, hStep⟩
      injection hStep with hEq; subst hEq
      have hIsSucc : s.proposalState = .succeeded := by cases hs : s.proposalState <;> simp [hs] at hSucc ⊢
      have hNotExec : s.executed = false := by
        cases he : s.executed; · rfl
        · have := hExecIff.mp he; rw [hIsSucc] at this; cases this
      have hVotes := hPass (Or.inl hIsSucc); simp only [GovGlobalInv, hNotExec]
      exact ⟨hWin, hDelay, fun _ => hVotes, by simp, by simp, fun _ => ⟨trivial, by omega⟩⟩
  | advanceTime delta =>
      simp only [stepTimelockExec] at hStep; injection hStep with hEq; subst hEq; simp only [GovGlobalInv]
      exact ⟨hWin, hDelay, hPass, hExecIff, fun he => ⟨by have := (hExecTime he).1; omega, (hExecTime he).2⟩, hQueued⟩
  | execute drainAmount =>
      simp only [stepTimelockExec] at hStep
      rcases ite_err_eq_ok hStep with ⟨hQ, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hReady, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      simp only [Bool.or_eq_true, not_or] at hQ hReady
      have hIsQ : s.proposalState = .queued := by cases hs : s.proposalState <;> simp [hs] at hQ ⊢
      have hVotes := hPass (Or.inr (Or.inl hIsQ)); have hEtaMin := (hQueued hIsQ).2
      simp only [GovGlobalInv]
      exact ⟨hWin, hDelay, fun _ => hVotes, by simp,
        fun _ => ⟨by simp only [decide_eq_true_eq] at hReady; omega, hEtaMin⟩, fun h => by cases h⟩
  | cancel =>
      simp only [stepTimelockExec] at hStep
      rcases ite_err_eq_ok hStep with ⟨hC, hStep⟩; injection hStep with hEq; subst hEq
      simp only [Bool.or_eq_true, not_or] at hC
      have hNotExec : s.executed = false := by cases he : s.executed <;> simp [he] at hC ⊢
      simp only [GovGlobalInv, hNotExec]; exact ⟨hWin, hDelay, by simp, by simp, by simp, by simp⟩

/-- **Inductive Single-Vote & Timelock Execution Guard Theorem** (`compose2_inductive_invariant`). -/
theorem ozgov_vote_and_timelock_inductive (init : GovWorld → Prop)
    (hInit : ∀ s, init s → GovGlobalInv s) : ∀ s, Reachable (govSystem init) s → GovGlobalInv s :=
  compose2_inductive_invariant init GovGlobalInv stepVote stepTimelockExec
    hInit stepVote_preserves_inv stepTimelockExec_preserves_inv

/-- **Single-Vote Replay Protection & Premature-Execution Revert (`GovernorCountingSimple.sol:79`, `TimelockController.sol:419`)**. -/
theorem ozgov_replay_and_timelock_guards (s : GovWorld) (voter : Address)
    (supportFor : Bool) (weight drainAmount : Nat) :
    (s.proposalState = .active → s.snapshotBlock < s.blockNumber → s.blockNumber ≤ s.deadlineBlock →
      s.hasVoted voter = true →
      stepVote s (.castVote voter supportFor weight) = .error (.Revert "GovernorAlreadyCastVote")) ∧
    (s.proposalState = .queued → s.executed = false → s.blockTimestamp < s.timelockEta →
      stepTimelockExec s (.execute drainAmount) = .error (.Revert "TimelockUnexpectedOperationState")) := by
  constructor
  · intro hAct hGt hLe hVoted
    have hWin : (decide (s.blockNumber ≤ s.snapshotBlock) || decide (s.blockNumber > s.deadlineBlock)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [stepVote, hAct, hWin, hVoted]
  · intro hQ hNotExec hEarly
    have hCond : (decide (s.timelockEta ≤ 1) || decide (s.blockTimestamp < s.timelockEta)) = true := by simp [hEarly]
    simp [stepTimelockExec, hQ, hNotExec, hCond]

/-! ### Machine-Checked Counterexample: Low-Quorum / Borrowed-Governance-Token Snapshot Capture Seam -/
def witnessGovInit : GovWorld := {
  proposalState := .active, snapshotBlock := 100, deadlineBlock := 200
  forVotes := 0, againstVotes := 0, quorumVotes := 400 * WAD -- 4% quorum of 10,000 WAD supply
  hasVoted := fun _ => false, timelockEta := 0, minDelay := 172800 -- 48h Timelock delay
  blockNumber := 101, blockTimestamp := 1_000_000, executed := false, treasuryBal := 10_000 * WAD }
private def wV1 := updAddrBool (fun _ => false) attackerAddr true
private def wV2 := updAddrBool wV1 honestVoterAddr true
private def wS1 : GovWorld := { witnessGovInit with hasVoted := wV1, forVotes := 500 * WAD }
private def wS2 : GovWorld := { witnessGovInit with hasVoted := wV2, forVotes := 500 * WAD, againstVotes := 100 * WAD }
private def wS3 : GovWorld := { witnessGovInit with hasVoted := wV2, forVotes := 500 * WAD, againstVotes := 100 * WAD, blockNumber := 201, proposalState := .succeeded }
private def wS4 : GovWorld := { witnessGovInit with hasVoted := wV2, forVotes := 500 * WAD, againstVotes := 100 * WAD, blockNumber := 201, proposalState := .queued, timelockEta := 1_172_800 }
private def wS5 : GovWorld := { witnessGovInit with hasVoted := wV2, forVotes := 500 * WAD, againstVotes := 100 * WAD, blockNumber := 201, proposalState := .queued, timelockEta := 1_172_800, blockTimestamp := 1_172_800 }
private def wSFinal : GovWorld := { witnessGovInit with hasVoted := wV2, forVotes := 500 * WAD, againstVotes := 100 * WAD, blockNumber := 201, proposalState := .executed, timelockEta := 1_172_800, blockTimestamp := 1_172_800, executed := true, treasuryBal := 0 }

/-- **Counterexample — Low-Quorum / Borrowed-Governance-Token Treasury Capture Seam**
    (`Governor.sol:634`, `GovernorCountingSimple.sol:52-65`, `TimelockController.sol:322, 356`):
    With a 4% quorum (`400 WAD` of `10,000 WAD` supply), an attacker holding/borrowing only `500 WAD`
    (5% of supply) at `snapshotBlock = 100` outvotes `100 WAD` honest opposition, queues with full
    `48h` `minDelay`, and drains the entire `10,000 WAD` treasury while `GovGlobalInv` holds! -/
theorem counterexample_ozgov_low_quorum_governance_capture_seam :
    ∃ s1 s2 s3 s4 s5 sFinal,
      stepVote witnessGovInit (.castVote attackerAddr true (500 * WAD)) = .ok s1 ∧
      stepVote s1 (.castVote honestVoterAddr false (100 * WAD)) = .ok s2 ∧
      stepVote s2 (.advanceBlock 100) = .ok s3 ∧
      stepTimelockExec s3 (.queue 172800) = .ok s4 ∧
      stepTimelockExec s4 (.advanceTime 172800) = .ok s5 ∧
      stepTimelockExec s5 (.execute (10_000 * WAD)) = .ok sFinal ∧
      sFinal.executed = true ∧ sFinal.treasuryBal = 0 ∧ sFinal.forVotes < 1_000 * WAD ∧
      GovGlobalInv sFinal := by
  have hW : 0 < WAD := Nat.pow_pos (by decide)
  have hNe : (honestVoterAddr == attackerAddr) = false := by decide
  have hQ : 400 * WAD ≤ 500 * WAD := by omega
  have hMaj : 100 * WAD < 500 * WAD := by omega
  have hSub : 10_000 * WAD - 10_000 * WAD = 0 := Nat.sub_self _
  have hNotGt : ¬ (10_000 * WAD < 10_000 * WAD) := Nat.lt_irrefl _
  refine ⟨wS1, wS2, wS3, wS4, wS5, wSFinal, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, by simp only [wSFinal]; omega, ?_⟩
  · simp [stepVote, witnessGovInit, wS1, wV1, Nat.zero_add]
  · simp [stepVote, wS1, wS2, wV1, wV2, witnessGovInit, updAddrBool, hNe, Nat.zero_add]
  · simp [stepVote, wS2, wS3, witnessGovInit, hQ, hMaj]
  · simp [stepTimelockExec, wS3, wS4, witnessGovInit]
  · simp [stepTimelockExec, wS4, wS5, witnessGovInit]
  · simp [stepTimelockExec, wS5, wSFinal, witnessGovInit, hNotGt, hSub]
  · simp only [GovGlobalInv, wSFinal, witnessGovInit]
    exact ⟨by omega, by omega, fun _ => ⟨hQ, hMaj⟩, by simp, fun _ => ⟨by omega, by omega⟩, fun h => by cases h⟩

end Evm.Protocols.OzGovernor
