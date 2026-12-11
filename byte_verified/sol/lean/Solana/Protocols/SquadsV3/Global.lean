/-
  Solana/Protocols/SquadsV3/Global.lean — Formal Security Verification of Squads v3 (`squads-mpl`)
  Program ID: `SMPLecH534NA9acpos4G6x7uf3LWbCAwZQE9e8ZekMu` (v1.3.1, Anchor 0.26.0)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
namespace Solana.Protocols.SquadsV3
open Solana.Runtime Solana.Ecosystem.FirstPrinciples Solana.Protocols.SplToken Solana.Protocols.TokenRisk
def SQUADS_V3_PROGRAM_ID : Pubkey := 3003
def DISC_EXECUTE_TX : Nat := 0xe7ad315beb184413
def DISC_EXECUTE_IX : Nat := 0x301228284b4a936e
/-- `state.rs:13-33` — On-chain `Ms` multisig state. -/
structure Ms where
  threshold        : Nat
  authorityIndex   : Nat
  transactionIndex : Nat
  msChangeIndex    : Nat
  createKey        : Pubkey
  keys             : List Pubkey
  deriving DecidableEq, Repr, Inhabited
def Ms.isMember (ms : Ms) (pk : Pubkey) : Bool := pk ∈ ms.keys
def Ms.cutoff (ms : Ms) : Nat := ms.keys.length - ms.threshold
structure MsInv (ms : Ms) : Prop where
  keysNonEmpty   : ms.keys.length ≥ 1
  maxMembers     : ms.keys.length ≤ 65535
  uniqueKeys     : ms.keys.Nodup
  thresholdPos   : ms.threshold ≥ 1
  thresholdBound : ms.threshold ≤ ms.keys.length
  changeBound    : ms.msChangeIndex ≤ ms.transactionIndex
/-- `state.rs:112-137` — `MsTransactionStatus` & `MsTransaction`. -/
inductive MsTxStatus where
  | draft | active | executeReady | executed | rejected | cancelled
  deriving DecidableEq, Repr, Inhabited
structure MsTransaction where
  creator          : Pubkey
  ms               : Pubkey
  transactionIndex : Nat
  authorityIndex   : Nat
  instructionIndex : Nat
  executedIndex    : Nat
  allocatedMembers : Nat -- `account.rs:61`, `state.rs:151-153`
  status           : MsTxStatus
  approved         : List Pubkey
  rejected         : List Pubkey
  cancelled        : List Pubkey
  deriving DecidableEq, Repr, Inhabited
inductive MsError where
  | keyNotInMultisig | invalidTransactionState | invalidInstructionAccount
  | invalidAuthorityIndex | cannotRemoveSoloMember | invalidThreshold
  | deprecatedTransaction | maxMembersReached | emptyMembers
  | partialExecution | accountDidNotSerialize | protectedAccount
  | tokenError (e : TokenError)
  deriving DecidableEq, Repr
abbrev MsResult (α : Type) := Except MsError α

/-! ### 1. Multisig Config Operations (`lib.rs:90-207`) -/
def addMember (ms : Ms) (newMember : Pubkey) : MsResult Ms :=
  if ms.keys.length ≥ 65535 then .error .maxMembersReached
  else .ok { ms with keys := if newMember ∈ ms.keys then ms.keys else newMember :: ms.keys,
                     msChangeIndex := ms.transactionIndex }
def removeMember (ms : Ms) (oldMember : Pubkey) : MsResult Ms :=
  if ms.keys.length = 1 then .error .cannotRemoveSoloMember
  else
    let keys' := ms.keys.filter (· != oldMember)
    .ok { ms with keys := keys',
                  threshold := if keys'.length < ms.threshold then keys'.length else ms.threshold,
                  msChangeIndex := ms.transactionIndex }
def changeThreshold (ms : Ms) (newThreshold : Nat) : MsResult Ms :=
  if ms.keys.length < newThreshold then
    .ok { ms with threshold := ms.keys.length, msChangeIndex := ms.transactionIndex }
  else if newThreshold < 1 then .error .invalidThreshold
  else .ok { ms with threshold := newThreshold, msChangeIndex := ms.transactionIndex }
private theorem filter_ne_length_ge {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (x : α) (hNd : l.Nodup) : l.length ≤ (l.filter (· != x)).length + 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨hNotIn, hNdT⟩ := List.nodup_cons.mp hNd
    by_cases hax : a = x
    · subst hax
      have hAll : t.filter (· != a) = t := List.filter_eq_self.mpr fun y hy => by
        simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hNotIn hy
      simp [hAll]
    · have hne : (a != x) = true := by simp [hax]
      simp [hne]; have := ih hNdT; omega
theorem addMember_preserves_inv {ms ms' : Ms} {pk : Pubkey}
    (hInv : MsInv ms) (hOk : addMember ms pk = .ok ms') :
    MsInv ms' ∧ ms'.msChangeIndex = ms.transactionIndex := by
  unfold addMember at hOk; split at hOk; · cases hOk
  rename_i hLt; injection hOk with hEq; subst hEq; refine ⟨?_, rfl⟩
  by_cases hIn : pk ∈ ms.keys
  · simp only [hIn, ↓reduceIte]
    exact ⟨hInv.keysNonEmpty, hInv.maxMembers, hInv.uniqueKeys,
           hInv.thresholdPos, hInv.thresholdBound, Nat.le_refl _⟩
  · simp only [hIn, ↓reduceIte]
    exact ⟨by have := hInv.keysNonEmpty; dsimp; omega, by dsimp; omega,
           List.nodup_cons.mpr ⟨hIn, hInv.uniqueKeys⟩,
           hInv.thresholdPos, by have := hInv.thresholdBound; dsimp; omega, Nat.le_refl _⟩
theorem removeMember_preserves_inv {ms ms' : Ms} {pk : Pubkey}
    (hInv : MsInv ms) (hOk : removeMember ms pk = .ok ms') :
    MsInv ms' ∧ ms'.msChangeIndex = ms.transactionIndex := by
  unfold removeMember at hOk; split at hOk; · cases hOk
  rename_i hNe1; injection hOk with hEq; subst hEq
  have hLenGe := filter_ne_length_ge ms.keys pk hInv.uniqueKeys
  have hLenLe := List.length_filter_le (· != pk) ms.keys
  have hKeysGe1 : (ms.keys.filter (· != pk)).length ≥ 1 := by have := hInv.keysNonEmpty; omega
  refine ⟨⟨hKeysGe1, by have := hInv.maxMembers; dsimp; omega, hInv.uniqueKeys.filter _, ?_, ?_, Nat.le_refl _⟩, rfl⟩
  · dsimp only; split
    · exact hKeysGe1
    · exact hInv.thresholdPos
  · dsimp only; split <;> omega
theorem changeThreshold_preserves_inv {ms ms' : Ms} {thr : Nat}
    (hInv : MsInv ms) (hOk : changeThreshold ms thr = .ok ms') :
    MsInv ms' ∧ ms'.msChangeIndex = ms.transactionIndex := by
  unfold changeThreshold at hOk; split at hOk
  · injection hOk with hEq; subst hEq
    exact ⟨⟨hInv.keysNonEmpty, hInv.maxMembers, hInv.uniqueKeys,
            hInv.keysNonEmpty, Nat.le_refl _, Nat.le_refl _⟩, rfl⟩
  · rename_i hGe; split at hOk; · cases hOk
    rename_i hPos; injection hOk with hEq; subst hEq
    exact ⟨⟨hInv.keysNonEmpty, hInv.maxMembers, hInv.uniqueKeys,
            by dsimp; omega, by dsimp; omega, Nat.le_refl _⟩, rfl⟩

/-! ### 2. Voting & Rejection Cutoff (`lib.rs:281-343`, `account.rs:192-223`) -/
theorem cutoff_prevents_approval (ms : Ms) (hInv : MsInv ms) (rejectedCount : Nat)
    (hRej : rejectedCount > ms.cutoff) : ms.keys.length - rejectedCount < ms.threshold := by
  unfold Ms.cutoff at hRej; have h1 := hInv.thresholdPos; have h2 := hInv.thresholdBound; omega
def approveTransaction (ms : Ms) (tx : MsTransaction) (member : Pubkey) : MsResult MsTransaction :=
  if !ms.isMember member then .error .keyNotInMultisig
  else if tx.status ≠ .active then .error .invalidTransactionState
  else if tx.transactionIndex ≤ ms.msChangeIndex then .error .deprecatedTransaction
  else
    let rej' := tx.rejected.filter (· != member)
    let app' := if member ∈ tx.approved then tx.approved else member :: tx.approved
    .ok { tx with approved := app', rejected := rej',
                  status := if app'.length ≥ ms.threshold then .executeReady else tx.status }
theorem approve_respects_threshold_and_staleness
    {ms : Ms} {tx tx' : MsTransaction} {member : Pubkey}
    (hNodup : tx.approved.Nodup) (hOk : approveTransaction ms tx member = .ok tx') :
    ms.isMember member = true ∧ tx.transactionIndex > ms.msChangeIndex ∧
    tx'.approved.Nodup ∧ (tx'.status = .executeReady ↔ tx'.approved.length ≥ ms.threshold) := by
  unfold approveTransaction at hOk
  split at hOk; · cases hOk
  rename_i hMem; split at hOk; · cases hOk
  rename_i hAct; split at hOk; · cases hOk
  rename_i hFresh; injection hOk with hEq; subst hEq
  have hMemT : ms.isMember member = true := by cases hm : ms.isMember member <;> simp_all
  have hActEq : tx.status = .active := by cases hs : tx.status <;> simp_all
  have hAppNd : (if member ∈ tx.approved then tx.approved else member :: tx.approved).Nodup := by
    split; · exact hNodup
    · rename_i hNot; exact List.nodup_cons.mpr ⟨hNot, hNodup⟩
  refine ⟨hMemT, by omega, hAppNd, ?_⟩
  dsimp only; split <;> simp [hActEq]

/-! ### 3. Vulnerabilities 1 & 2: `cancel_transaction` Stale Votes & Space Overflow (`lib.rs:350-367`, `state.rs:151-153`) -/
def cancelTransactionVerbatim (ms : Ms) (tx : MsTransaction) (member : Pubkey) :
    MsResult MsTransaction :=
  if !ms.isMember member then .error .keyNotInMultisig
  else if tx.status ≠ .executeReady then .error .invalidTransactionState
  else
    let can' := if member ∈ tx.cancelled then tx.cancelled else member :: tx.cancelled
    if tx.approved.length + tx.rejected.length + can'.length > 3 * tx.allocatedMembers then
      .error .accountDidNotSerialize
    else .ok { tx with cancelled := can',
                       status := if can'.length ≥ ms.threshold then .cancelled else tx.status }
/-- **COUNTEREXAMPLE 1 (`lib.rs:350-367`)**: Removed member's stale cancel vote bypasses `threshold = 2`. -/
theorem cancel_retains_removed_member_counterexample :
    ∃ (ms : Ms) (tx tx' : MsTransaction),
      MsInv ms ∧ ms.threshold = 2 ∧ cancelTransactionVerbatim ms tx 2 = .ok tx' ∧
      tx'.status = .cancelled ∧ (tx'.cancelled.filter (fun k => ms.isMember k)).length < ms.threshold := by
  let ms : Ms := ⟨2, 1, 5, 4, 99, [2, 3, 4]⟩
  let tx : MsTransaction := ⟨2, 100, 3, 1, 1, 0, 3, .executeReady, [2, 3], [], [1]⟩
  refine ⟨ms, tx, { tx with cancelled := [2, 1], status := .cancelled },
          ⟨by simp [ms], by simp [ms], by simp [ms], by simp [ms], by simp [ms], by simp [ms]⟩,
          rfl, rfl, rfl, by decide⟩
/-- **COUNTEREXAMPLE 2 (`state.rs:151-153`, `account.rs:61`)**: Growing member set causes `AccountDidNotSerialize` DoS. -/
theorem cancel_space_overflow_dos_counterexample :
    ∃ (ms : Ms) (tx : MsTransaction),
      MsInv ms ∧ ms.threshold = 5 ∧ tx.status = .executeReady ∧ tx.cancelled.length = 4 ∧
      cancelTransactionVerbatim ms tx 5 = .error .accountDidNotSerialize := by
  let ms : Ms := ⟨5, 1, 8, 7, 99, [1, 2, 3, 4, 5]⟩
  let tx : MsTransaction := ⟨1, 100, 2, 1, 1, 0, 2, .executeReady, [1, 2], [], [1, 2, 3, 4]⟩
  exact ⟨ms, tx, ⟨by simp [ms], by simp [ms], by simp [ms], by simp [ms], by simp [ms], by simp [ms]⟩,
         rfl, rfl, rfl, rfl⟩

/-! ### 4. Vulnerability 3: CEI Violation & Reentrant `execute_transaction` Replay (`lib.rs:375-585`) -/
structure ExecVaultState where
  ms          : Ms
  tx          : MsTransaction
  vaultBal    : Nat
  attackerBal : Nat
  deriving DecidableEq, Repr
def executeIx1Verbatim (s : ExecVaultState) (member : Pubkey) (amt : Nat) : MsResult ExecVaultState :=
  if !s.ms.isMember member then .error .keyNotInMultisig
  else if s.tx.status ≠ .executeReady then .error .invalidTransactionState
  else if s.tx.authorityIndex = 0 then .error .invalidAuthorityIndex
  else if s.tx.executedIndex + 1 ≠ 1 then .error .invalidInstructionAccount
  else if s.vaultBal < amt then .error .invalidInstructionAccount
  else .ok { s with tx := { s.tx with executedIndex := 1,
                                      status := if s.tx.instructionIndex = 1 then .executed else s.tx.status },
                    vaultBal := s.vaultBal - amt, attackerBal := s.attackerBal + amt }
def executeTxReentrantVerbatim (s : ExecVaultState) (member : Pubkey) (amt : Nat) : MsResult ExecVaultState :=
  if !s.ms.isMember member then .error .keyNotInMultisig
  else if s.tx.status ≠ .executeReady then .error .invalidTransactionState
  else if s.tx.executedIndex ≥ 1 then .error .partialExecution
  else if s.tx.authorityIndex = 0 then .error .invalidAuthorityIndex
  else if s.vaultBal < amt then .error .invalidInstructionAccount
  else
    let s1 : ExecVaultState := { s with vaultBal := s.vaultBal - amt, attackerBal := s.attackerBal + amt }
    match executeIx1Verbatim s1 member amt with
    | .error e => .error e
    | .ok s2 => .ok { s2 with tx := { s.tx with executedIndex := s.tx.instructionIndex, status := .executed } }
/-- **COUNTEREXAMPLE 3 (`lib.rs:417-498, 515-585`)**: Single approved `10` transfer drains `20` via reentrant CPI replay! -/
theorem reentrant_execute_replay_counterexample :
    ∃ (s s' : ExecVaultState),
      MsInv s.ms ∧ s.tx.status = .executeReady ∧ s.vaultBal = 50 ∧ s.attackerBal = 0 ∧
      executeTxReentrantVerbatim s 1 10 = .ok s' ∧
      s'.vaultBal = 30 ∧ s'.attackerBal = 20 ∧ s'.tx.status = .executed := by
  let ms : Ms := ⟨2, 1, 1, 0, 77, [1, 2]⟩
  let tx : MsTransaction := ⟨1, 100, 1, 1, 2, 0, 2, .executeReady, [1, 2], [], []⟩
  let s : ExecVaultState := ⟨ms, tx, 50, 0⟩
  refine ⟨s, ⟨ms, { tx with executedIndex := 2, status := .executed }, 30, 20⟩,
          ⟨by simp [s, ms], by simp [s, ms], by simp [s, ms], by simp [s, ms], by simp [s, ms], by simp [s, ms]⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 5. PDA Signer Domain Isolation & CEI-Safe Execution (`lib.rs:268, 390-403, 470-490`) -/
inductive SquadsV3PdaDomain where
  | multisigPda (createKey : Pubkey) | authorityPda (msKey : Pubkey) (authorityIndex : Nat)
  deriving DecidableEq, Repr
def checkProtectedAccounts (metas : List AccountMeta) (protectedAccs : List Pubkey) : Bool :=
  metas.all (fun m => !(m.isWritable && (m.pubkey ∈ protectedAccs)))
def executeTxSafe (ms : Ms) (tx : MsTransaction) (member msPk txPk targetProgram : Pubkey)
    (ixDisc : Nat) (cpiAccounts : List AccountMeta) : MsResult (MsTransaction × SquadsV3PdaDomain) :=
  if !ms.isMember member then .error .keyNotInMultisig
  else if tx.status ≠ .executeReady then .error .invalidTransactionState
  else if tx.executedIndex ≥ 1 then .error .partialExecution
  else if !checkProtectedAccounts cpiAccounts [txPk] then .error .protectedAccount
  else if tx.authorityIndex = 0 then
    if targetProgram ≠ SQUADS_V3_PROGRAM_ID then .error .invalidAuthorityIndex
    else if ixDisc = DISC_EXECUTE_TX || ixDisc = DISC_EXECUTE_IX then .error .invalidAuthorityIndex
    else .ok ({ tx with executedIndex := tx.instructionIndex, status := .executed }, .multisigPda ms.createKey)
  else .ok ({ tx with executedIndex := tx.instructionIndex, status := .executed }, .authorityPda msPk tx.authorityIndex)
theorem execute_tx_safe_pda_isolation
    {ms : Ms} {tx tx' : MsTransaction} {member msPk txPk targetProgram : Pubkey}
    {ixDisc : Nat} {cpiAccounts : List AccountMeta} {dom : SquadsV3PdaDomain}
    (hOk : executeTxSafe ms tx member msPk txPk targetProgram ixDisc cpiAccounts = .ok (tx', dom)) :
    ms.isMember member = true ∧ tx'.status = .executed ∧
    (∀ m ∈ cpiAccounts, m.pubkey = txPk → m.isWritable = false) ∧
    (tx.authorityIndex ≥ 1 → ∀ ck, dom ≠ .multisigPda ck) ∧
    (tx.authorityIndex = 0 → targetProgram = SQUADS_V3_PROGRAM_ID ∧
       ixDisc ≠ DISC_EXECUTE_TX ∧ ixDisc ≠ DISC_EXECUTE_IX) := by
  unfold executeTxSafe at hOk
  split at hOk; · cases hOk
  rename_i hMem; split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hProt
  have hMemT : ms.isMember member = true := by cases hm : ms.isMember member <;> simp_all
  have hProtSafe : ∀ m ∈ cpiAccounts, m.pubkey = txPk → m.isWritable = false := by
    intro m hm hpk
    have hpT : checkProtectedAccounts cpiAccounts [txPk] = true := by
      cases hp : checkProtectedAccounts cpiAccounts [txPk] <;> simp_all
    have hall := List.all_eq_true.mp hpT m hm; simp [hpk] at hall; exact hall
  split at hOk
  · rename_i hAuth0; split at hOk; · cases hOk
    rename_i hProg; split at hOk; · cases hOk
    rename_i hDisc; injection hOk with hEq; injection hEq with hTxEq hDomEq; subst hTxEq; subst hDomEq
    refine ⟨hMemT, rfl, hProtSafe, by omega, ?_⟩
    intro _; refine ⟨by simp_all, ?_, ?_⟩ <;> intro h <;> simp [h] at hDisc
  · rename_i hAuthPos; injection hOk with hEq; injection hEq with hTxEq hDomEq; subst hTxEq; subst hDomEq
    refine ⟨hMemT, rfl, hProtSafe, ?_, by omega⟩
    intro _ ck h; cases h

/-! ### 6. Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`) -/
def VAULT_PK : Pubkey := 1001
def sumF (l : List Pubkey) (f : Pubkey → Nat) : Nat := (l.map f).sum
private theorem le_sumF {l : List Pubkey} {f : Pubkey → Nat} {u : Pubkey} (hu : u ∈ l) : f u ≤ sumF l f := by
  induction l with
  | nil => cases hu
  | cons a t ih =>
    simp only [sumF, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | ht
    · omega
    · have := ih ht; unfold sumF at this; omega
private theorem sumF_update {l : List Pubkey} (hNd : l.Nodup) {f : Pubkey → Nat} {u : Pubkey}
    (hu : u ∈ l) (v : Nat) : sumF l (fun p => if p = u then v else f p) + f u = sumF l f + v := by
  induction l with
  | nil => cases hu
  | cons a t ih =>
    have ⟨hNotIn, hNdT⟩ := List.nodup_cons.mp hNd
    simp only [sumF, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | ht
    · have hRest : t.map (fun p => if p = u then v else f p) = t.map f :=
        List.map_congr_left fun x hx => by have hne : x ≠ u := fun h => hNotIn (h ▸ hx); simp [hne]
      simp [hRest]; omega
    · have hne : a ≠ u := fun h => hNotIn (h ▸ ht)
      simp [hne]; have := ih hNdT ht; unfold sumF at this; omega
structure EcoState where
  ms          : Ms
  users       : List Pubkey
  vaultBal    : Nat
  liabilities : Pubkey → Nat
  userBal     : Pubkey → Nat
  paused      : Bool
inductive EcoAction where
  | deposit (user : Pubkey) (amt : Nat) | claimMatured (user : Pubkey)
  | memberConfigThreshold (newThr : Nat) | noop
def ecoStep (s : EcoState) (a : EcoAction) : RuntimeResult EcoState :=
  match a with
  | .deposit u amt =>
      if !(u ∈ s.users) then .error (.ProgramError 4)
      else if s.userBal u < amt then .error (.InsufficientLamports (s.userBal u) amt)
      else .ok { s with vaultBal := s.vaultBal + amt,
                        liabilities := fun p => if p = u then s.liabilities u + amt else s.liabilities p,
                        userBal := fun p => if p = u then s.userBal u - amt else s.userBal p }
  | .claimMatured u =>
      if s.paused then .error (.ProgramError 1)
      else if !(u ∈ s.users) then .error (.ProgramError 4)
      else if s.liabilities u = 0 then .error (.ProgramError 2)
      else if s.vaultBal < s.liabilities u then .error (.InsufficientLamports s.vaultBal (s.liabilities u))
      else .ok { s with vaultBal := s.vaultBal - s.liabilities u,
                        liabilities := fun p => if p = u then 0 else s.liabilities p,
                        userBal := fun p => if p = u then s.userBal u + s.liabilities u else s.userBal p }
  | .memberConfigThreshold newThr =>
      match changeThreshold s.ms newThr with
      | .error _ => .error (.ProgramError 3)
      | .ok ms'  => .ok { s with ms := ms' }
  | .noop => .ok s
def EcoInv (s : EcoState) : Prop :=
  MsInv s.ms ∧ s.users.Nodup ∧ s.vaultBal ≥ sumF s.users s.liabilities ∧
  (∀ u, u ∉ s.users → s.liabilities u = 0)
def squadsV3Eco : DeFiEcosystem EcoState EcoAction := {
  sys := { init := EcoInv, step := ecoStep }
  isPermissionless := fun a => match a with
    | .deposit _ _ | .claimMatured _ | .noop => True | .memberConfigThreshold _ => False
  netValue         := fun u s => s.userBal u + s.liabilities u
  vaultBal         := fun s v => if v = VAULT_PK then s.vaultBal else 0
  vaultLiabilities := fun s v => if v = VAULT_PK then sumF s.users s.liabilities else 0
  maturedClaim     := fun u v s => if v = VAULT_PK then s.liabilities u else 0
  receivedValue    := fun u s s' => s'.userBal u - s.userBal u
}
private theorem ecoStep_preserves_inv (s : EcoState) (a : EcoAction) (s' : EcoState)
    (hInv : EcoInv s) (hStep : ecoStep s a = .ok s') : EcoInv s' := by
  rcases hInv with ⟨hMs, hNd, hSolv, hZero⟩
  cases a with
  | deposit u amt =>
    dsimp [ecoStep] at hStep; split at hStep; · cases hStep
    rename_i hIn; split at hStep; · cases hStep
    injection hStep with hEq; subst hEq
    have hu : u ∈ s.users := by simpa using hIn
    have hSum := sumF_update hNd (f := s.liabilities) hu (s.liabilities u + amt)
    refine ⟨hMs, hNd, by dsimp; omega, fun p hp => ?_⟩
    have hne : p ≠ u := fun h => hp (h ▸ hu); dsimp; simp [hne, hZero p hp]
  | claimMatured u =>
    dsimp [ecoStep] at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    rename_i hIn
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    injection hStep with hEq; subst hEq
    have hu : u ∈ s.users := by simpa using hIn
    have hSum := sumF_update hNd (f := s.liabilities) hu 0
    have hLe := le_sumF (f := s.liabilities) hu
    refine ⟨hMs, hNd, by dsimp; omega, fun p hp => ?_⟩
    have hne : p ≠ u := fun h => hp (h ▸ hu); dsimp; simp [hne, hZero p hp]
  | memberConfigThreshold newThr =>
    dsimp [ecoStep] at hStep
    cases hc : changeThreshold s.ms newThr with
    | error _ => rw [hc] at hStep; cases hStep
    | ok ms' => rw [hc] at hStep; injection hStep with hEq; subst hEq
                exact ⟨(changeThreshold_preserves_inv hMs hc).1, hNd, hSolv, hZero⟩
  | noop => dsimp [ecoStep] at hStep; injection hStep with hEq; subst hEq; exact ⟨hMs, hNd, hSolv, hZero⟩
/-- **Law I (`NoRiskFreeExtraction`)** -/
theorem squadsV3_law1_noRiskFreeExtraction (attacker : Pubkey) :
    NoRiskFreeExtraction squadsV3Eco attacker := by
  have hReachInv := inductive_invariant squadsV3Eco.sys EcoInv (fun _ h => h) ecoStep_preserves_inv
  apply noRiskFreeExtraction_of_step squadsV3Eco EcoInv attacker hReachInv ecoStep_preserves_inv
  intro s a s' _ hPerm hStep
  cases a with
  | deposit u amt =>
    dsimp [squadsV3Eco, ecoStep] at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    rename_i hBal; injection hStep with hEq; subst hEq
    dsimp [squadsV3Eco]; by_cases h : attacker = u <;> simp [h] <;> omega
  | claimMatured u =>
    dsimp [squadsV3Eco, ecoStep] at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    injection hStep with hEq; subst hEq
    dsimp [squadsV3Eco]; by_cases h : attacker = u <;> simp [h] <;> omega
  | memberConfigThreshold _ => exact False.elim hPerm
  | noop => dsimp [squadsV3Eco, ecoStep] at hStep; injection hStep with hEq; subst hEq; exact Nat.le_refl _
/-- **Law II (`GlobalVaultSolvency`)** -/
theorem squadsV3_law2_globalVaultSolvency : GlobalVaultSolvency squadsV3Eco := by
  apply globalVaultSolvency_of_inv squadsV3Eco EcoInv (fun _ h => h) ecoStep_preserves_inv
  intro s v hInv; dsimp [squadsV3Eco]; by_cases hv : v = VAULT_PK <;> simp [hv, hInv.2.2.1]
/-- **Law III (`VaultLiveness`)** -/
theorem squadsV3_law3_vaultLiveness :
    VaultLiveness squadsV3Eco (fun s => s.paused = false) := by
  apply vaultLiveness_of_inv squadsV3Eco EcoInv (fun s => s.paused = false)
    (fun _ h => h) ecoStep_preserves_inv
  intro s u v hInv hUnp hPos
  dsimp [squadsV3Eco] at hPos
  by_cases hv : v = VAULT_PK
  · simp [hv] at hPos
    have hu : u ∈ s.users := Classical.byContradiction fun hNot => by
      have := hInv.2.2.2 u hNot; omega
    have hGe : s.vaultBal ≥ s.liabilities u := Nat.le_trans (le_sumF hu) hInv.2.2.1
    refine ⟨.claimMatured u, { s with
      vaultBal := s.vaultBal - s.liabilities u,
      liabilities := fun p => if p = u then 0 else s.liabilities p,
      userBal := fun p => if p = u then s.userBal u + s.liabilities u else s.userBal p },
      trivial, ?_, ?_⟩
    · dsimp [squadsV3Eco, ecoStep]; simp [hUnp, hu, Nat.ne_of_gt hPos, Nat.not_lt.mpr hGe]
    · dsimp [squadsV3Eco]; simp [hv]
  · simp [hv] at hPos

end Solana.Protocols.SquadsV3
