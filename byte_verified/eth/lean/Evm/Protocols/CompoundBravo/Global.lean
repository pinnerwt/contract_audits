/-
  Evm/Protocols/CompoundBravo/Global.lean — Formal Verification of Compound Governor Bravo + Timelock
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/compound-bravo/contracts/`):
    `Governance/GovernorBravoDelegate.sol` (12-33, 74-179, 209-299, 306-364),
    `Governance/GovernorBravoInterfaces.sol` (99-191), `Timelock.sol` (16-18, 27-106).
  Composes raw subsystems (`stepGovernance` + `stepTimelock`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.CompoundBravo
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def MIN_PROPOSAL_THRESHOLD : Nat := 1_000     -- `GovernorBravoDelegate.sol:12` (1,000 COMP)
def MAX_PROPOSAL_THRESHOLD : Nat := 100_000   -- `GovernorBravoDelegate.sol:15` (100,000 COMP)
def MIN_VOTING_PERIOD      : Nat := 5_760     -- `GovernorBravoDelegate.sol:18` (~24h)
def MAX_VOTING_PERIOD      : Nat := 80_640    -- `GovernorBravoDelegate.sol:21` (~2w)
def MIN_VOTING_DELAY       : Nat := 1         -- `GovernorBravoDelegate.sol:24`
def MAX_VOTING_DELAY       : Nat := 40_320    -- `GovernorBravoDelegate.sol:27` (~1w)
def QUORUM_VOTES           : Nat := 400_000   -- `GovernorBravoDelegate.sol:30` (400k = 4% of 10M COMP)
def PROPOSAL_MAX_OPS       : Nat := 10        -- `GovernorBravoDelegate.sol:33`
def GRACE_PERIOD           : Nat := 1_209_600 -- `Timelock.sol:16` (14 days)
def MINIMUM_DELAY          : Nat := 172_800   -- `Timelock.sol:17` (2 days)
def MAXIMUM_DELAY          : Nat := 2_592_000 -- `Timelock.sol:18` (30 days)
def specComp : TokenSpec := { tokenAddr := Evm.Vm.addr 0xc00e, flags := {} }
inductive GovAccount where | timelock | proposer | honestWhale | guardian | attacker deriving DecidableEq, Repr, Inhabited
inductive ProposalState where | pending | active | canceled | defeated | succeeded | queued | expired | executed deriving DecidableEq, Repr, Inhabited

/-- Global Governor Bravo + Timelock state (`GovernorBravoDelegate.sol`, `GovernorBravoInterfaces.sol:99-144`, `Timelock.sol`). -/
structure CompoundBravoWorld where
  blockNumber         : Nat
  blockTimestamp      : Nat
  votingDelay         : Nat
  votingPeriod        : Nat
  proposalThreshold   : Nat
  timelockDelay       : Nat
  initialProposalId   : Nat
  proposalCount       : Nat
  priorVotes          : GovAccount → Nat
  whitelistedUntil    : GovAccount → Nat
  treasuryBal         : GovAccount → Nat
  totalTreasurySupply : Nat
  propProposer        : GovAccount
  propRecipient       : GovAccount
  propValue           : Nat
  propEta             : Nat
  propQueuedAt        : Nat
  propExecutedAt      : Nat
  propStartBlock      : Nat
  propEndBlock        : Nat
  propForVotes        : Nat
  propAgainstVotes    : Nat
  propCanceled        : Bool
  propExecuted        : Bool
  propHasVoted        : GovAccount → Bool
  queuedTx            : Bool
  compToken           : TokenSpec
def updAcc (f : GovAccount → Nat) (a : GovAccount) (v : Nat) : GovAccount → Nat := fun x => if x == a then v else f x
def updBool (f : GovAccount → Bool) (a : GovAccount) (v : Bool) : GovAccount → Bool := fun x => if x == a then v else f x
def sumTreasury (f : GovAccount → Nat) : Nat := f .timelock + f .proposer + f .honestWhale + f .guardian + f .attacker
def transferTreasury (f : GovAccount → Nat) (src dst : GovAccount) (amt : Nat) : GovAccount → Nat :=
  if src == dst then f else updAcc (updAcc f src (f src - amt)) dst (f dst + amt)
def isWhitelisted (s : CompoundBravoWorld) (a : GovAccount) : Bool := decide (s.whitelistedUntil a > s.blockTimestamp)

/-- Verbatim `GovernorBravoDelegate.state(proposalId)` (`GovernorBravoDelegate.sol:209-229`). -/
def proposalState (s : CompoundBravoWorld) : ProposalState :=
  if s.propCanceled then .canceled
  else if s.blockNumber ≤ s.propStartBlock then .pending
  else if s.blockNumber ≤ s.propEndBlock then .active
  else if s.propForVotes ≤ s.propAgainstVotes || s.propForVotes < QUORUM_VOTES then .defeated
  else if s.propEta == 0 then .succeeded
  else if s.propExecuted then .executed
  else if s.blockTimestamp ≥ s.propEta + GRACE_PERIOD then .expired
  else .queued
inductive GovAction where
  | propose (caller recipient : GovAccount) (value actionsLen : Nat) | castVote (voter : GovAccount) (support : Nat)
  | cancel (caller : GovAccount) | updatePriorVotes (acc : GovAccount) (newVotes : Nat)
  | advanceChain (dBlocks dSecs : Nat) deriving DecidableEq, Repr
inductive TimelockAction where
  | queue | execute | setDelay (caller : GovAccount) (newDelay : Nat) deriving DecidableEq, Repr

/-- Raw Governance subsystem (`GovernorBravoDelegate.sol:74-117, 157-179, 236-291`). -/
def stepGovernance (s : CompoundBravoWorld) (act : GovAction) : RuntimeResult CompoundBravoWorld :=
  match act with
  | .propose caller recipient value actionsLen =>
      if s.initialProposalId == 0 then .error (.Revert "GovernorBravo::propose: not active")
      else if !(s.priorVotes caller > s.proposalThreshold || isWhitelisted s caller) then
        .error (.Revert "GovernorBravo::propose: proposer votes below proposal threshold")
      else if actionsLen == 0 || actionsLen > PROPOSAL_MAX_OPS then .error (.Revert "GovernorBravo::propose: invalid actions length")
      else let sb := s.blockNumber + s.votingDelay; .ok { s with
        proposalCount := s.proposalCount + 1, propProposer := caller, propRecipient := recipient,
        propValue := value, propEta := 0, propQueuedAt := 0, propExecutedAt := 0, propStartBlock := sb,
        propEndBlock := sb + s.votingPeriod, propForVotes := 0, propAgainstVotes := 0,
        propCanceled := false, propExecuted := false, propHasVoted := fun _ => false, queuedTx := false }
  | .castVote voter support =>
      if proposalState s != .active then .error (.Revert "GovernorBravo::castVoteInternal: voting is closed")
      else if support > 2 then .error (.Revert "GovernorBravo::castVoteInternal: invalid vote type")
      else if s.propHasVoted voter then .error (.Revert "GovernorBravo::castVoteInternal: voter already voted")
      else let v := s.priorVotes voter; .ok { s with
        propAgainstVotes := if support == 0 then s.propAgainstVotes + v else s.propAgainstVotes,
        propForVotes := if support == 1 then s.propForVotes + v else s.propForVotes,
        propHasVoted := updBool s.propHasVoted voter true }
  | .cancel caller =>
      if proposalState s == .executed || s.propExecuted then .error (.Revert "GovernorBravo::cancel: cannot cancel executed")
      else let ok := if caller == s.propProposer then true
          else if isWhitelisted s s.propProposer then decide (s.priorVotes s.propProposer < s.proposalThreshold) && (caller == .guardian)
          else decide (s.priorVotes s.propProposer < s.proposalThreshold)
        if !ok then .error (.Revert "GovernorBravo::cancel: proposer above threshold")
        else .ok { s with propCanceled := true, queuedTx := false }
  | .updatePriorVotes acc newVotes => .ok { s with priorVotes := updAcc s.priorVotes acc newVotes }
  | .advanceChain dBlocks dSecs => .ok { s with blockNumber := s.blockNumber + dBlocks, blockTimestamp := s.blockTimestamp + dSecs }

/-- Raw Timelock queue / execute / setDelay subsystem (`GovernorBravoDelegate.sol:123-151`, `Timelock.sol:37-106`). -/
def stepTimelock (s : CompoundBravoWorld) (act : TimelockAction) : RuntimeResult CompoundBravoWorld :=
  match act with
  | .queue =>
      if proposalState s != .succeeded then .error (.Revert "GovernorBravo::queue: not succeeded")
      else if s.queuedTx then .error (.Revert "GovernorBravo::queueOrRevertInternal: already queued")
      else .ok { s with propEta := s.blockTimestamp + s.timelockDelay, propQueuedAt := s.blockTimestamp, queuedTx := true }
  | .execute =>
      if proposalState s != .queued then .error (.Revert "GovernorBravo::execute: not queued")
      else if !s.queuedTx then .error (.Revert "Timelock::executeTransaction: not queued")
      else if s.blockTimestamp < s.propEta then .error (.Revert "Timelock::executeTransaction: timelock not passed")
      else if s.blockTimestamp > s.propEta + GRACE_PERIOD then .error (.Revert "Timelock::executeTransaction: stale")
      else if s.propValue > s.treasuryBal .timelock then .error .InsufficientBalance
      else .ok { s with
        treasuryBal := transferTreasury s.treasuryBal .timelock s.propRecipient s.propValue,
        propExecuted := true, propExecutedAt := s.blockTimestamp, queuedTx := false }
  | .setDelay caller newDelay =>
      if caller != .timelock then .error (.Revert "Timelock::setDelay: Call must come from Timelock.")
      else if newDelay < MINIMUM_DELAY || newDelay > MAXIMUM_DELAY then .error (.Revert "Timelock::setDelay: invalid delay")
      else .ok { s with timelockDelay := newDelay }

/-- **Compound Bravo Global Conservation, Parameter Bounds, Single-Execution & Timelock-Delay Invariant**. -/
def CompoundBravoGlobalInv (s : CompoundBravoWorld) : Prop :=
  sumTreasury s.treasuryBal = s.totalTreasurySupply ∧
  MINIMUM_DELAY ≤ s.timelockDelay ∧ s.timelockDelay ≤ MAXIMUM_DELAY ∧
  MIN_VOTING_DELAY ≤ s.votingDelay ∧ s.votingDelay ≤ MAX_VOTING_DELAY ∧
  MIN_VOTING_PERIOD ≤ s.votingPeriod ∧ s.votingPeriod ≤ MAX_VOTING_PERIOD ∧
  MIN_PROPOSAL_THRESHOLD ≤ s.proposalThreshold ∧ s.proposalThreshold ≤ MAX_PROPOSAL_THRESHOLD ∧
  (s.queuedTx = true → s.propEta > 0 ∧ s.propCanceled = false ∧ s.propExecuted = false ∧ s.propEta ≥ s.propQueuedAt + MINIMUM_DELAY) ∧
  (s.propExecuted = true → s.propEta > 0 ∧ s.propCanceled = false ∧ s.queuedTx = false ∧
    s.propEta ≥ s.propQueuedAt + MINIMUM_DELAY ∧ s.propExecutedAt ≥ s.propEta) ∧
  s.compToken.flags.feeBps = 0
def compoundBravoSystem (init : CompoundBravoWorld → Prop) :
    EvmSystem CompoundBravoWorld (Action2 GovAction TimelockAction) := compose2 init stepGovernance stepTimelock
private theorem transferTreasury_sum (f : GovAccount → Nat) (src dst : GovAccount) (amt : Nat)
    (hLe : amt ≤ f src) : sumTreasury (transferTreasury f src dst amt) = sumTreasury f := by
  cases src <;> cases dst <;> simp [transferTreasury, sumTreasury, updAcc] <;> omega
private theorem succeeded_implies_not_canceled_eta_zero (s : CompoundBravoWorld)
    (h : proposalState s = .succeeded) : s.propCanceled = false ∧ s.propEta = 0 := by
  unfold proposalState at h
  repeat (split at h; · cases h)
  split at h
  · simp_all
  · split at h
    · cases h
    · split at h <;> cases h
theorem stepGovernance_preserves_inv (s : CompoundBravoWorld) (act : GovAction) (s' : CompoundBravoWorld)
    (hInv : CompoundBravoGlobalInv s) (hStep : stepGovernance s act = .ok s') : CompoundBravoGlobalInv s' := by
  rcases hInv with ⟨hSum, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax, hQ, hE, hFee⟩
  cases act with
  | propose _ _ _ _ =>
      simp only [stepGovernance] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hSum, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax, by simp, by simp, hFee⟩
  | castVote _ _ =>
      simp only [stepGovernance] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hSum, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax, hQ, hE, hFee⟩
  | cancel _ =>
      simp only [stepGovernance] at hStep; rcases ite_err_eq_ok hStep with ⟨hNotEx, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hExF : s.propExecuted = false := by cases hx : s.propExecuted <;> simp_all
      exact ⟨hSum, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax, by simp, by simp [hExF], hFee⟩
  | updatePriorVotes _ _ | advanceChain _ _ =>
      simp only [stepGovernance] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSum, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax, hQ, hE, hFee⟩
theorem stepTimelock_preserves_inv (s : CompoundBravoWorld) (act : TimelockAction) (s' : CompoundBravoWorld)
    (hInv : CompoundBravoGlobalInv s) (hStep : stepTimelock s act = .ok s') : CompoundBravoGlobalInv s' := by
  rcases hInv with ⟨hSum, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax, hQ, hE, hFee⟩
  cases act with
  | queue =>
      simp only [stepTimelock] at hStep; rcases ite_err_eq_ok hStep with ⟨hSucc, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; simp only [CompoundBravoGlobalInv]
      have hSt : proposalState s = .succeeded := by cases hs : proposalState s <;> simp_all
      rcases succeeded_implies_not_canceled_eta_zero s hSt with ⟨hCanF, hEta0⟩
      have hExF : s.propExecuted = false := by cases hx : s.propExecuted with | false => rfl | true => have := (hE hx).1; omega
      have hMinPos : MINIMUM_DELAY > 0 := by decide
      exact ⟨hSum, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax,
        fun _ => ⟨by omega, hCanF, hExF, by omega⟩, by simp [hExF], hFee⟩
  | execute =>
      simp only [stepTimelock] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hQt, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hGe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hVal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [CompoundBravoGlobalInv]
      have hQtT : s.queuedTx = true := by cases hq : s.queuedTx <;> simp_all
      rcases hQ hQtT with ⟨hEtaPos, hCanF, _, hDelay⟩
      have hTsGe : s.blockTimestamp ≥ s.propEta := by simp at hGe; omega
      have hValLe : s.propValue ≤ s.treasuryBal .timelock := by simp at hVal; omega
      have hSum' := transferTreasury_sum s.treasuryBal .timelock s.propRecipient s.propValue hValLe
      exact ⟨by omega, hDmin, hDmax, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax,
        by simp, fun _ => ⟨hEtaPos, hCanF, trivial, hDelay, hTsGe⟩, hFee⟩
  | setDelay _ _ =>
      simp only [stepTimelock] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRng, hStep⟩; injection hStep with hEq; subst hEq; simp at hRng
      exact ⟨hSum, hRng.1, hRng.2, hVdMin, hVdMax, hVpMin, hVpMax, hPtMin, hPtMax, hQ, hE, hFee⟩

/-- **Inductive Single-Execution, Timelock-Delay & Treasury Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem compound_bravo_global_inv_inductive (init : CompoundBravoWorld → Prop)
    (hInit : ∀ s, init s → CompoundBravoGlobalInv s) : ∀ s, Reachable (compoundBravoSystem init) s → CompoundBravoGlobalInv s :=
  compose2_inductive_invariant init CompoundBravoGlobalInv stepGovernance stepTimelock hInit stepGovernance_preserves_inv stepTimelock_preserves_inv
/-- **Single-Execution Non-Replay Theorem** (`GovernorBravoDelegate.sol:144-146`, `Timelock.sol:85-89`). -/
theorem single_execution_cannot_replay (s : CompoundBravoWorld)
    (hInv : CompoundBravoGlobalInv s) (hEx : s.propExecuted = true) : ∀ s', stepTimelock s .execute ≠ .ok s' := by
  intro s' hStep; have hQ0 : s.queuedTx = false := (hInv.2.2.2.2.2.2.2.2.2.2.1 hEx).2.2.1
  simp only [stepTimelock, hQ0] at hStep; split at hStep <;> simp at hStep
def wQueued : CompoundBravoWorld := {
  blockNumber := 5_862, blockTimestamp := 70_144, votingDelay := 1, votingPeriod := 5_760,
  proposalThreshold := 25_000, timelockDelay := MINIMUM_DELAY, initialProposalId := 42, proposalCount := 43,
  priorVotes := fun a => match a with | .attacker => 400_000 | .honestWhale => 9_600_000 | _ => 0,
  whitelistedUntil := fun _ => 0, treasuryBal := fun a => if a == .timelock then 1_000_000 else 0,
  totalTreasurySupply := 1_000_000, propProposer := .attacker, propRecipient := .attacker, propValue := 1_000_000,
  propEta := 70_144 + MINIMUM_DELAY, propQueuedAt := 70_144, propExecutedAt := 0, propStartBlock := 101,
  propEndBlock := 5_861, propForVotes := 400_000, propAgainstVotes := 0, propCanceled := false,
  propExecuted := false, propHasVoted := fun a => a == .attacker, queuedTx := true, compToken := specComp }
theorem wQueued_valid : CompoundBravoGlobalInv wQueued := by
  refine ⟨rfl, Nat.le_refl _, by decide, Nat.le_refl _, by decide, Nat.le_refl _, by decide,
    by decide, by decide, fun _ => ⟨by decide, rfl, rfl, Nat.le_refl _⟩, by simp [wQueued], rfl⟩

/-- **Real Seam 1 (Low-Quorum 4% Capture Draining 100% of Timelock Treasury)** (`GovernorBravoDelegate.sol:30, 143-151`, `Timelock.sol:81-106`). -/
theorem counterexample_low_quorum_treasury_drain_seam :
    ∃ s1 s2, stepGovernance wQueued (.advanceChain 14_400 MINIMUM_DELAY) = .ok s1 ∧
      stepTimelock s1 .execute = .ok s2 ∧ CompoundBravoGlobalInv s2 ∧
      s2.priorVotes .attacker = 400_000 ∧ s2.priorVotes .honestWhale = 9_600_000 ∧
      s2.treasuryBal .timelock = 0 ∧ s2.treasuryBal .attacker = 1_000_000 := by
  let s1 : CompoundBravoWorld := { wQueued with blockNumber := 20_262, blockTimestamp := 70_144 + MINIMUM_DELAY }
  let s2 : CompoundBravoWorld := { s1 with
    treasuryBal := fun a => if a == .attacker then 1_000_000 else 0,
    propExecuted := true, propExecutedAt := 70_144 + MINIMUM_DELAY, queuedTx := false }
  have h1 : stepGovernance wQueued (.advanceChain 14_400 MINIMUM_DELAY) = .ok s1 := rfl
  have h2 : stepTimelock s1 .execute = .ok s2 := by
    simp [stepTimelock, s1, s2, wQueued, proposalState, QUORUM_VOTES, MINIMUM_DELAY, GRACE_PERIOD]; funext a; cases a <;> rfl
  exact ⟨s1, s2, h1, h2, stepTimelock_preserves_inv _ _ _ (stepGovernance_preserves_inv _ _ _ wQueued_valid h1) h2, rfl, rfl, rfl, rfl⟩

/-- **Real Seam 2 (Permissionless `cancel` Griefing Below `proposalThreshold`)** (`GovernorBravoDelegate.sol:157-178`). -/
theorem counterexample_cancel_griefing_below_threshold_seam :
    ∃ s1 s2, stepGovernance wQueued (.updatePriorVotes .attacker 24_999) = .ok s1 ∧
      stepGovernance s1 (.cancel .honestWhale) = .ok s2 ∧ CompoundBravoGlobalInv s2 ∧
      s2.propCanceled = true ∧ s2.queuedTx = false := by
  let s1 : CompoundBravoWorld := { wQueued with priorVotes := updAcc wQueued.priorVotes .attacker 24_999 }
  let s2 : CompoundBravoWorld := { s1 with propCanceled := true, queuedTx := false }
  have h1 : stepGovernance wQueued (.updatePriorVotes .attacker 24_999) = .ok s1 := rfl
  have h2 : stepGovernance s1 (.cancel .honestWhale) = .ok s2 := by
    simp [stepGovernance, s1, s2, wQueued, proposalState, isWhitelisted, updAcc, QUORUM_VOTES, GRACE_PERIOD]
  exact ⟨s1, s2, h1, h2, stepGovernance_preserves_inv _ _ _ (stepGovernance_preserves_inv _ _ _ wQueued_valid h1) h2, rfl, rfl⟩

end Evm.Protocols.CompoundBravo
