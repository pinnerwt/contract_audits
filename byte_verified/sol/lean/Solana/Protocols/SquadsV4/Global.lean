/-
  Solana/Protocols/SquadsV4/Global.lean — Formal Security Verification of Squads v4
  Program ID: `SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf` (`overflow-checks = true`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.SquadsV4

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk

/-- `state/multisig.rs:9, 259-286` — Time lock max, permissions, and members. -/
def MAX_TIME_LOCK : Nat := 3 * 30 * 24 * 60 * 60

inductive Permission where | initiate | vote | execute deriving DecidableEq, Repr, Inhabited
def Permission.bit : Permission → Nat | .initiate => 1 | .vote => 2 | .execute => 4

structure Permissions where mask : Nat deriving DecidableEq, Repr, Inhabited
def Permissions.has (p : Permissions) (perm : Permission) : Bool := (p.mask &&& perm.bit) != 0

structure Member where
  key         : Pubkey
  permissions : Permissions
  deriving DecidableEq, Repr, Inhabited

/-- `state/multisig.rs:12-78, 206-228` — On-chain `Multisig` state & queries. -/
structure Multisig where
  createKey             : Pubkey
  configAuthority       : Pubkey
  threshold             : Nat
  timeLock              : Nat
  transactionIndex      : Nat
  staleTransactionIndex : Nat
  rentCollector         : Option Pubkey
  members               : List Member
  deriving DecidableEq, Repr, Inhabited

def Multisig.numVoters (ms : Multisig) : Nat := (ms.members.filter (fun m => m.permissions.has .vote)).length
def Multisig.numProposers (ms : Multisig) : Nat := (ms.members.filter (fun m => m.permissions.has .initiate)).length
def Multisig.numExecutors (ms : Multisig) : Nat := (ms.members.filter (fun m => m.permissions.has .execute)).length
def Multisig.isMember (ms : Multisig) (pk : Pubkey) : Bool := ms.members.any (fun m => m.key == pk)

def Multisig.memberHasPermission (ms : Multisig) (pk : Pubkey) (perm : Permission) : Bool :=
  match ms.members.find? (fun m => m.key == pk) with
  | some m => m.permissions.has perm
  | none   => false

def Multisig.cutoff (ms : Multisig) : Nat := ms.numVoters - ms.threshold + 1

/-- `state/multisig.rs:138-196` — On-chain `Multisig::invariant()`. -/
structure MultisigInv (ms : Multisig) : Prop where
  maxMembers     : ms.members.length ≤ 65535
  uniqueKeys     : (ms.members.map Member.key).Nodup
  validMasks     : ∀ m ∈ ms.members, m.permissions.mask < 8
  hasProposer    : ms.numProposers > 0
  hasExecutor    : ms.numExecutors > 0
  hasVoter       : ms.numVoters > 0
  thresholdPos   : ms.threshold > 0
  thresholdBound : ms.threshold ≤ ms.numVoters
  staleBound     : ms.staleTransactionIndex ≤ ms.transactionIndex
  timeLockBound  : ms.timeLock ≤ MAX_TIME_LOCK

/-- **Theorem 1 (`state/multisig.rs:222-228`)**: Rejection cutoff prevents approval. -/
theorem cutoff_prevents_approval (ms : Multisig) (hInv : MultisigInv ms)
    (rejectedCount : Nat) (hRej : rejectedCount ≥ ms.cutoff) :
    ms.numVoters - rejectedCount < ms.threshold := by
  unfold Multisig.cutoff at hRej
  have h1 := hInv.thresholdPos
  have h2 := hInv.thresholdBound
  omega

/-- `state/proposal.rs:13-28, 190-208` — Proposal lifecycle & account state. -/
inductive ProposalStatus where
  | draft (ts : Int) | active (ts : Int) | rejected (ts : Int)
  | approved (ts : Int) | executed (ts : Int) | cancelled (ts : Int)
  deriving DecidableEq, Repr, Inhabited

structure Proposal where
  multisig         : Pubkey
  transactionIndex : Nat
  status           : ProposalStatus
  approved         : List Pubkey
  rejected         : List Pubkey
  cancelled        : List Pubkey
  deriving DecidableEq, Repr, Inhabited

inductive SquadsError where
  | notAMember | unauthorized | invalidProposalStatus | staleProposal
  | alreadyApproved | alreadyRejected | alreadyCancelled
  | timeLockNotReleased | protectedAccount | invalidAccount
  | invalidDestination | spendingLimitExceeded | tokenError (e : TokenError)
  deriving DecidableEq, Repr

abbrev SquadsResult (α : Type) := Except SquadsError α

/-- `instructions/proposal_vote.rs:45-99` + `state/proposal.rs:44-64` — `proposal_approve`. -/
def proposalApprove (ms : Multisig) (prop : Proposal) (member : Pubkey) (now : Int) :
    SquadsResult Proposal :=
  if !ms.isMember member then .error .notAMember
  else if !ms.memberHasPermission member .vote then .error .unauthorized
  else match prop.status with
  | .active _ =>
      if prop.transactionIndex ≤ ms.staleTransactionIndex then .error .staleProposal
      else if member ∈ prop.approved then .error .alreadyApproved
      else
        let rej' := prop.rejected.filter (· != member)
        let app' := member :: prop.approved
        let st'  := if app'.length ≥ ms.threshold then .approved now else prop.status
        .ok { prop with approved := app', rejected := rej', status := st' }
  | _ => .error .invalidProposalStatus

/-- **Theorem 2 (`instructions/proposal_vote.rs:45-99`)**: Approval threshold & staleness. -/
theorem approve_respects_threshold_and_staleness
    {ms : Multisig} {prop prop' : Proposal} {member : Pubkey} {now : Int}
    (hNodup : prop.approved.Nodup)
    (hOk : proposalApprove ms prop member now = .ok prop') :
    ms.memberHasPermission member .vote = true ∧
    prop.transactionIndex > ms.staleTransactionIndex ∧
    prop'.approved.Nodup ∧
    prop'.approved.length = prop.approved.length + 1 ∧
    (prop'.status = .approved now ↔ prop'.approved.length ≥ ms.threshold) := by
  unfold proposalApprove at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hVote
  cases hst : prop.status with
  | active ts =>
    rw [hst] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    rename_i hNotStale
    split at hOk; · cases hOk
    rename_i hNotIn
    injection hOk with hEq; subst hEq
    have hVoteTrue : ms.memberHasPermission member .vote = true := by
      cases hv : ms.memberHasPermission member .vote <;> simp_all
    refine ⟨hVoteTrue, by omega, List.nodup_cons.mpr ⟨hNotIn, hNodup⟩, by simp, ?_⟩
    by_cases hThr : prop.approved.length + 1 ≥ ms.threshold <;> simp [hThr]
  | draft _ | rejected _ | approved _ | executed _ | cancelled _ =>
    rw [hst] at hOk; cases hOk

/--
  `instructions/proposal_vote.rs:119-131` — VERBATIM `proposal_cancel`!
  Line 126: `proposal.cancelled.retain(|k| multisig.is_member(*k).is_some())`
  checks ONLY `isMember`, NOT `memberHasPermission k .vote`!
-/
def proposalCancelVerbatim (ms : Multisig) (prop : Proposal) (member : Pubkey) (now : Int) :
    SquadsResult Proposal :=
  if !ms.isMember member then .error .notAMember
  else if !ms.memberHasPermission member .vote then .error .unauthorized
  else match prop.status with
  | .approved _ =>
      let retained := prop.cancelled.filter (fun k => ms.isMember k)
      if member ∈ retained then .error .alreadyCancelled
      else
        let can' := member :: retained
        let st'  := if can'.length ≥ ms.threshold then .cancelled now else prop.status
        .ok { prop with cancelled := can', status := st' }
  | _ => .error .invalidProposalStatus

/--
  **COUNTEREXAMPLE THEOREM (`instructions/proposal_vote.rs:124-126`)**:
  In a valid 2-of-3 multisig (`MultisigInv ms`), member `1` previously cast a cancel vote
  before losing `Permission.vote` (still a member with `Execute`-only, `mask = 4`).
  A SINGLE current voting member (`2`) cancels an `Approved` proposal (`status' = .cancelled 1000`)
  because `proposalCancelVerbatim` retains `1` via `isMember`, bypassing `threshold = 2` current voters!
-/
theorem proposal_cancel_retains_non_voter_counterexample :
    ∃ (ms : Multisig) (prop prop' : Proposal),
      MultisigInv ms ∧
      ms.threshold = 2 ∧
      proposalCancelVerbatim ms prop 2 1000 = .ok prop' ∧
      prop'.status = .cancelled 1000 ∧
      (prop'.cancelled.filter (fun k => ms.memberHasPermission k .vote)).length < ms.threshold := by
  let ms : Multisig := {
    createKey := 99, configAuthority := 0, threshold := 2, timeLock := 3600
    transactionIndex := 5, staleTransactionIndex := 4, rentCollector := none
    members := [{ key := 1, permissions := { mask := 4 } },
                { key := 2, permissions := { mask := 7 } },
                { key := 3, permissions := { mask := 7 } }] }
  let prop : Proposal := {
    multisig := 100, transactionIndex := 3, status := .approved 500
    approved := [2, 3], rejected := [], cancelled := [1] }
  refine ⟨ms, prop, { prop with cancelled := [2, 1], status := .cancelled 1000 }, ?_, rfl, rfl, rfl, by decide⟩
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro m hm; simp [ms] at hm; rcases hm with rfl | rfl | rfl <;> decide

/-- Fixed `proposal_cancel` retaining only members with `Permission.vote`. -/
def proposalCancelFixed (ms : Multisig) (prop : Proposal) (member : Pubkey) (now : Int) :
    SquadsResult Proposal :=
  if !ms.isMember member then .error .notAMember
  else if !ms.memberHasPermission member .vote then .error .unauthorized
  else match prop.status with
  | .approved _ =>
      let retained := prop.cancelled.filter (fun k => ms.memberHasPermission k .vote)
      if member ∈ retained then .error .alreadyCancelled
      else
        let can' := member :: retained
        let st'  := if can'.length ≥ ms.threshold then .cancelled now else prop.status
        .ok { prop with cancelled := can', status := st' }
  | _ => .error .invalidProposalStatus

/-- **Theorem 3 (Fix Verification)**: Every key in `cancelled'` holds `Permission.vote`. -/
theorem proposal_cancel_fixed_preserves_voter_only
    {ms : Multisig} {prop prop' : Proposal} {member : Pubkey} {now : Int}
    (hOk : proposalCancelFixed ms prop member now = .ok prop') :
    ∀ k ∈ prop'.cancelled, ms.memberHasPermission k .vote = true := by
  unfold proposalCancelFixed at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hVote
  cases hst : prop.status with
  | approved ts =>
    rw [hst] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    injection hOk with hEq; subst hEq
    intro k hk
    simp only [List.mem_cons, List.mem_filter] at hk
    rcases hk with rfl | ⟨_, hkp⟩
    · cases hv : ms.memberHasPermission k .vote <;> simp_all
    · exact hkp
  | draft _ | active _ | rejected _ | executed _ | cancelled _ =>
    rw [hst] at hOk; cases hOk

/-- `utils/executable_transaction_message.rs` + `state/seeds.rs` — Disjoint PDA domains. -/
inductive SquadsPdaDomain where
  | multisigPda        (createKey : Pubkey)
  | vaultPda           (multisigKey : Pubkey) (vaultIndex : Nat)
  | ephemeralSignerPda (txOrBatchKey : Pubkey) (ephemeralIndex : Nat)
  deriving DecidableEq, Repr

def checkProtectedAccounts (metas : List AccountMeta) (protectedAccs : List Pubkey) : Bool :=
  metas.all (fun m => !(m.isWritable && (m.pubkey ∈ protectedAccs)))

/-- `instructions/vault_transaction_execute.rs:49-154` — Vault tx execution guard. -/
def vaultTransactionExecute (ms : Multisig) (prop : Proposal) (member : Pubkey)
    (now : Int) (proposalPk : Pubkey) (cpiAccounts : List AccountMeta)
    (multisigPk txPk : Pubkey) (vaultIdx : Nat) (ephemeralCount : Nat) :
    SquadsResult (Proposal × List SquadsPdaDomain) :=
  if !ms.isMember member then .error .notAMember
  else if !ms.memberHasPermission member .execute then .error .unauthorized
  else match prop.status with
  | .approved approvedTs =>
      if now - approvedTs < (ms.timeLock : Int) then .error .timeLockNotReleased
      else if !checkProtectedAccounts cpiAccounts [proposalPk] then .error .protectedAccount
      else
        let ephDomains := (List.range ephemeralCount).map (SquadsPdaDomain.ephemeralSignerPda txPk)
        .ok ({ prop with status := .executed now },
             SquadsPdaDomain.vaultPda multisigPk vaultIdx :: ephDomains)
  | _ => .error .invalidProposalStatus

/-- **Theorem 4**: Timelock, replay protection, protected-account reentrancy guard & PDA isolation. -/
theorem vault_execute_timelock_reentrancy_and_pda_isolation
    {ms : Multisig} {prop prop' : Proposal} {member : Pubkey} {now : Int}
    {proposalPk multisigPk txPk : Pubkey} {cpiAccounts : List AccountMeta}
    {vaultIdx ephemeralCount : Nat} {signerDomains : List SquadsPdaDomain}
    (hOk : vaultTransactionExecute ms prop member now proposalPk cpiAccounts
             multisigPk txPk vaultIdx ephemeralCount = .ok (prop', signerDomains)) :
    ms.memberHasPermission member .execute = true ∧
    (∃ ts, prop.status = .approved ts ∧ now - ts ≥ (ms.timeLock : Int)) ∧
    (∀ m ∈ cpiAccounts, m.pubkey = proposalPk → m.isWritable = false) ∧
    prop'.status = .executed now ∧
    (∀ d ∈ signerDomains, ∀ ck, d ≠ .multisigPda ck) := by
  unfold vaultTransactionExecute at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hExec
  cases hst : prop.status with
  | approved ts =>
    rw [hst] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    rename_i hTime
    split at hOk; · cases hOk
    rename_i hProt
    injection hOk with hEq
    injection hEq with hPropEq hDomEq
    subst hPropEq; subst hDomEq
    have hExecTrue : ms.memberHasPermission member .execute = true := by
      cases he : ms.memberHasPermission member .execute <;> simp_all
    refine ⟨hExecTrue, ⟨ts, rfl, by omega⟩, ?_, rfl, ?_⟩
    · intro m hm hpk
      have hProtTrue : checkProtectedAccounts cpiAccounts [proposalPk] = true := by
        cases hp : checkProtectedAccounts cpiAccounts [proposalPk] <;> simp_all
      have hall := List.all_eq_true.mp hProtTrue m hm
      simp [hpk] at hall; exact hall
    · intro d hd ck
      simp only [List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | ⟨_, _, rfl⟩ <;> intro h <;> cases h
  | draft _ | active _ | rejected _ | executed _ | cancelled _ =>
    rw [hst] at hOk; cases hOk

/-- `state/spending_limit.rs:6-107` — SpendingLimit periods, state & invariant. -/
inductive Period where | oneTime | day | week | month deriving DecidableEq, Repr, Inhabited
def Period.toSeconds : Period → Option Nat
  | .oneTime => none | .day => some (24 * 60 * 60)
  | .week => some (7 * 24 * 60 * 60) | .month => some (30 * 24 * 60 * 60)

structure SpendingLimit where
  multisig        : Pubkey
  vaultIndex      : Nat
  mint            : Pubkey
  amount          : Nat
  period          : Period
  remainingAmount : Nat
  lastReset       : Nat
  members         : List Pubkey
  destinations    : List Pubkey
  deriving DecidableEq, Repr, Inhabited

structure SpendingLimitInv (sl : SpendingLimit) : Prop where
  amountPos       : sl.amount > 0
  membersNonEmpty : sl.members ≠ []
  membersNodup    : sl.members.Nodup
  remainingBound  : sl.remainingAmount ≤ sl.amount

/-- `instructions/spending_limit_use.rs:148-163` — Period reset step. -/
def spendingLimitReset (sl : SpendingLimit) (now : Nat) : SpendingLimit :=
  match sl.period.toSeconds with
  | none => sl
  | some resetPeriod =>
      if now ≥ sl.lastReset && now - sl.lastReset > resetPeriod then
        { sl with remainingAmount := sl.amount
                  lastReset := sl.lastReset + (now - sl.lastReset) / resetPeriod * resetPeriod }
      else sl

/-- **Theorem 5 (`spending_limit_use.rs:148-163`)**: Period reset bound & idempotence. -/
theorem spending_limit_reset_sound (sl : SpendingLimit) (now : Nat)
    (hInv : SpendingLimitInv sl) (hNow : now ≥ sl.lastReset) :
    let sl' := spendingLimitReset sl now
    sl'.remainingAmount ≤ sl'.amount ∧
    sl'.lastReset ≤ now ∧
    spendingLimitReset sl' now = sl' := by
  cases hsec : sl.period.toSeconds with
  | none =>
    simp [spendingLimitReset, hsec, hInv.remainingBound, hNow]
  | some p =>
    have hpPos : p > 0 := by
      cases hp : sl.period <;> rw [hp] at hsec <;> simp [Period.toSeconds] at hsec
      all_goals (subst hsec; decide)
    by_cases hgt : now - sl.lastReset > p
    · have hcond : (decide (now ≥ sl.lastReset) && decide (now - sl.lastReset > p)) = true := by
        simp [hNow, hgt]
      have hDivLe : (now - sl.lastReset) / p * p ≤ now - sl.lastReset := by
        have h := Nat.div_add_mod (now - sl.lastReset) p
        rw [Nat.mul_comm] at h; omega
      have hLastLe : sl.lastReset + (now - sl.lastReset) / p * p ≤ now := by omega
      have hRemLt : now - (sl.lastReset + (now - sl.lastReset) / p * p) < p := by
        have h1 := Nat.div_add_mod (now - sl.lastReset) p
        have h2 := Nat.mod_lt (now - sl.lastReset) hpPos
        rw [Nat.mul_comm] at h1; omega
      have hNotGt : ¬(now - (sl.lastReset + (now - sl.lastReset) / p * p) > p) := by omega
      have hStep : spendingLimitReset sl now =
          { sl with remainingAmount := sl.amount
                    lastReset := sl.lastReset + (now - sl.lastReset) / p * p } := by
        simp [spendingLimitReset, hsec, hNow, hgt]
      rw [hStep]
      refine ⟨Nat.le_refl _, hLastLe, ?_⟩
      simp [spendingLimitReset, hsec, hNotGt]
    · have hStep : spendingLimitReset sl now = sl := by
        simp [spendingLimitReset, hsec, hgt]
      rw [hStep]
      exact ⟨hInv.remainingBound, hNow, hStep⟩

/-- `instructions/spending_limit_use.rs:90-257` — SPL Token spending limit debit step. -/
def spendingLimitUseToken (sl : SpendingLimit) (st : TokenState) (kind : TokenProgramKind)
    (member destination vaultPk vaultAta dstAta : Pubkey)
    (now amount decimals : Nat) : SquadsResult (SpendingLimit × TransferOutcome) :=
  if !(member ∈ sl.members) then .error .unauthorized
  else if sl.mint = 0 then .error .invalidAccount
  else if !sl.destinations.isEmpty && !(destination ∈ sl.destinations) then .error .invalidDestination
  else
    let sl1 := spendingLimitReset sl now
    if amount > sl1.remainingAmount then .error .spendingLimitExceeded
    else
      let sl2 := { sl1 with remainingAmount := sl1.remainingAmount - amount }
      match transferChecked st kind vaultAta sl.mint dstAta vaultPk true amount decimals with
      | .error e  => .error (.tokenError e)
      | .ok out   => .ok (sl2, out)

/-- **Theorem 6 (`spending_limit_use.rs:167-254`)**: Invariant & Token-2022 outflow bound. -/
theorem spending_limit_use_preserves_inv
    {sl sl' : SpendingLimit} {st : TokenState} {kind : TokenProgramKind}
    {member destination vaultPk vaultAta dstAta : Pubkey}
    {now amount decimals : Nat} {out : TransferOutcome}
    (hInv : SpendingLimitInv sl) (hNow : now ≥ sl.lastReset)
    (hOk : spendingLimitUseToken sl st kind member destination vaultPk vaultAta dstAta
             now amount decimals = .ok (sl', out)) :
    SpendingLimitInv sl' ∧
    out.amountDebited ≤ (spendingLimitReset sl now).remainingAmount ∧
    (sl.destinations ≠ [] → destination ∈ sl.destinations) := by
  unfold spendingLimitUseToken at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ _ hDest
  dsimp only at hOk
  split at hOk; · cases hOk
  rename_i hAmt
  cases ht : transferChecked st kind vaultAta sl.mint dstAta vaultPk true amount decimals with
  | error e => rw [ht] at hOk; cases hOk
  | ok o =>
    rw [ht] at hOk
    injection hOk with hEq
    injection hEq with hSlEq hOutEq
    subst hSlEq; subst hOutEq
    have hReset := spending_limit_reset_sound sl now hInv hNow
    have hDeb : o.amountDebited = amount := by
      unfold transferChecked at ht
      cases hm : st.mints sl.mint with
      | none => simp [hm] at ht
      | some mint =>
        cases hs : st.accounts vaultAta with
        | none => simp [hm, hs] at ht
        | some src =>
          cases hd : st.accounts dstAta with
          | none => simp [hm, hs, hd] at ht
          | some dst =>
            simp [hm, hs, hd] at ht
            repeat (any_goals (first | cases ht | split at ht))
            all_goals (try rfl)
    have hSlFields : (spendingLimitReset sl now).amount = sl.amount ∧
        (spendingLimitReset sl now).members = sl.members := by
      unfold spendingLimitReset
      cases sl.period.toSeconds with
      | none => exact ⟨rfl, rfl⟩
      | some p => by_cases hc : (decide (now ≥ sl.lastReset) && decide (now - sl.lastReset > p)) = true <;> simp [hc]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only; rw [hSlFields.1]; exact hInv.amountPos
    · dsimp only; rw [hSlFields.2]; exact hInv.membersNonEmpty
    · dsimp only; rw [hSlFields.2]; exact hInv.membersNodup
    · dsimp only; have := hReset.1; omega
    · rw [hDeb]; omega
    · intro hNe
      have hNotEmpty : sl.destinations.isEmpty = false := by
        cases hd : sl.destinations with
        | nil => exact absurd hd hNe
        | cons _ _ => rfl
      simp [hNotEmpty] at hDest; exact hDest

end Solana.Protocols.SquadsV4
