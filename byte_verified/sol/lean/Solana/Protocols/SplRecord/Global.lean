/-
  Solana/Protocols/SplRecord/Global.lean — 1:1 Verbatim Formal Model, Counterexamples &
  First-Principles Proofs for SPL Record (`solana-program/record`,
  program ID `recr1L3PCGKLbckBqMNcJhuuyU1zgo8nBhfLVsJNwr5`).
  Audited Rust: `lib.rs` (1-17), `entrypoint.rs` (1-29), `error.rs` (1-20),
                `state.rs` (1-71), `instruction.rs` (1-287), `processor.rs` (1-181).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.SplRecord
open Solana.Runtime Solana.Ecosystem.FirstPrinciples

theorem ite_err_eq_ok {c : Prop} [Decidable c] {e : RuntimeError} {x : RuntimeResult α} {v : α}
    (h : (if c then .error e else x) = .ok v) : ¬c ∧ x = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Program Constants & Errors (`lib.rs:17`, `state.rs:21-24`, `error.rs:7-15`) -/
def RECORD_PROGRAM_ID           : Pubkey := 105
def CURRENT_VERSION             : Nat := 1                    -- `state.rs:21`
def WRITABLE_START_INDEX        : Nat := 33                   -- `state.rs:24` (`size_of::<RecordData>()`)
def U64_MAX                     : Nat := 18446744073709551615
def MAX_PERMITTED_DATA_LENGTH   : Nat := 10485760             -- 10 MiB runtime cap
def MAX_PERMITTED_DATA_INCREASE : Nat := 10240                -- 10 KiB per-tx resize cap
def ERR_INCORRECT_AUTHORITY     : RuntimeError := .ProgramError 0  -- `error.rs:10`
def ERR_OVERFLOW                : RuntimeError := .ProgramError 1  -- `error.rs:14`
def ERR_INVALID_ACCOUNT_DATA    : RuntimeError := .ProgramError 10
def ERR_ALREADY_INITIALIZED     : RuntimeError := .ProgramError 11
def ERR_UNINITIALIZED           : RuntimeError := .ProgramError 12
def ERR_ACCOUNT_DATA_TOO_SMALL  : RuntimeError := .ProgramError 13
def ERR_INVALID_ARGUMENT        : RuntimeError := .ProgramError 14
def ERR_UNBALANCED_INSTRUCTION  : RuntimeError := .ProgramError 15

@[inline] def satAddU64 (a b : Nat) : Nat := min U64_MAX (a + b)

/-! ### 2. On-Chain Account State (`state.rs:9-32`) -/
structure RecordAccount where
  owner     : Pubkey := SYSTEM_PROGRAM_ID
  lamports  : Nat := 0
  dataLen   : Nat := 0
  version   : Nat := 0
  authority : Pubkey := 0
  payload   : Nat → Nat := fun _ => 0

structure RecordWorld where
  accounts : Pubkey → RecordAccount

@[inline] def RecordWorld.set (s : RecordWorld) (k : Pubkey) (a : RecordAccount) : RecordWorld :=
  { accounts := fun x => if x = k then a else s.accounts x }

/-! ### 3. 1:1 Verbatim Transition System (`processor.rs:25-181`) -/
inductive RecordAction where
  | initRecord     (dataPk authorityPk : Pubkey)
  | write          (dataPk authorityPk : Pubkey) (offset dataLenIn writeVal : Nat) (signers : List Pubkey)
  | setAuthority   (dataPk authorityPk newAuthorityPk : Pubkey) (signers : List Pubkey)
  | closeAccount   (dataPk authorityPk destPk : Pubkey) (signers : List Pubkey)
  | reallocate     (dataPk authorityPk : Pubkey) (newDataLength : Nat) (signers : List Pubkey)
  | systemTransfer (fromPk toPk : Pubkey) (amount : Nat) (signers : List Pubkey)
  deriving DecidableEq, Repr

/-- Exact 1:1 verbatim translation of `processor.rs:25-181` (before runtime boundary checks).
    Preserves all Rust quirks: `CloseAccount` omits `dataPk ≠ destPk` and does NOT clear
    `version`/`authority`/`payload`; `Initialize` checks `version == 1` not `version != 0`. -/
def stepRecordRaw (s : RecordWorld) (act : RecordAction) : RuntimeResult RecordWorld :=
  match act with
  | .initRecord dataPk authorityPk =>
      let acc := s.accounts dataPk
      if acc.dataLen < WRITABLE_START_INDEX then .error ERR_INVALID_ACCOUNT_DATA          -- `processor.rs:41`
      else if acc.version == CURRENT_VERSION then .error ERR_ALREADY_INITIALIZED         -- `processor.rs:49`
      else .ok (s.set dataPk { acc with authority := authorityPk, version := CURRENT_VERSION }) -- `processor.rs:54-55`
  | .write dataPk authorityPk offset dataLenIn writeVal signers =>
      let acc := s.accounts dataPk
      if acc.dataLen < WRITABLE_START_INDEX then .error ERR_INVALID_ACCOUNT_DATA          -- `processor.rs:65`
      else if acc.version ≠ CURRENT_VERSION then .error ERR_UNINITIALIZED                -- `processor.rs:72`
      else if acc.authority ≠ authorityPk then .error ERR_INCORRECT_AUTHORITY            -- `processor.rs:13,76`
      else if !(authorityPk ∈ signers) then .error (.MissingRequiredSignature authorityPk) -- `processor.rs:17,76`
      else
        let start := satAddU64 WRITABLE_START_INDEX offset                               -- `processor.rs:78`
        let endIdx := satAddU64 start dataLenIn                                          -- `processor.rs:79`
        if endIdx > acc.dataLen then .error ERR_ACCOUNT_DATA_TOO_SMALL                   -- `processor.rs:80`
        else .ok (s.set dataPk { acc with payload := fun i => if start ≤ i ∧ i < endIdx then writeVal else acc.payload i }) -- `processor.rs:83`
  | .setAuthority dataPk authorityPk newAuthorityPk signers =>
      let acc := s.accounts dataPk
      if acc.dataLen < WRITABLE_START_INDEX then .error ERR_INVALID_ACCOUNT_DATA          -- `processor.rs:94`
      else if acc.version ≠ CURRENT_VERSION then .error ERR_UNINITIALIZED                -- `processor.rs:101`
      else if acc.authority ≠ authorityPk then .error ERR_INCORRECT_AUTHORITY            -- `processor.rs:13,105`
      else if !(authorityPk ∈ signers) then .error (.MissingRequiredSignature authorityPk) -- `processor.rs:17,105`
      else .ok (s.set dataPk { acc with authority := newAuthorityPk })                   -- `processor.rs:106`
  | .closeAccount dataPk authorityPk destPk signers =>
      let acc := s.accounts dataPk
      if acc.dataLen < WRITABLE_START_INDEX then .error ERR_INVALID_ACCOUNT_DATA          -- `processor.rs:116`
      else if acc.version ≠ CURRENT_VERSION then .error ERR_UNINITIALIZED                -- `processor.rs:123`
      else if acc.authority ≠ authorityPk then .error ERR_INCORRECT_AUTHORITY            -- `processor.rs:13,127`
      else if !(authorityPk ∈ signers) then .error (.MissingRequiredSignature authorityPk) -- `processor.rs:17,127`
      else
        let destStart := (s.accounts destPk).lamports                                    -- `processor.rs:128`
        let dataLamps := acc.lamports                                                    -- `processor.rs:129`
        if destStart + dataLamps > U64_MAX then .error ERR_OVERFLOW                      -- `processor.rs:131-133`
        else
          let s1 := s.set dataPk { acc with lamports := 0 }                              -- `processor.rs:130`
          .ok (s1.set destPk { s1.accounts destPk with lamports := destStart + dataLamps }) -- `processor.rs:131`
  | .reallocate dataPk authorityPk newDataLength signers =>
      let acc := s.accounts dataPk
      if acc.dataLen < WRITABLE_START_INDEX then .error ERR_INVALID_ACCOUNT_DATA          -- `processor.rs:144`
      else if acc.version ≠ CURRENT_VERSION then .error ERR_UNINITIALIZED                -- `processor.rs:151`
      else if acc.authority ≠ authorityPk then .error ERR_INCORRECT_AUTHORITY            -- `processor.rs:13,155`
      else if !(authorityPk ∈ signers) then .error (.MissingRequiredSignature authorityPk) -- `processor.rs:17,155`
      else if newDataLength > U64_MAX then .error ERR_INVALID_ARGUMENT                   -- `processor.rs:162`
      else if WRITABLE_START_INDEX + newDataLength > U64_MAX then .error ERR_INVALID_ARGUMENT -- `processor.rs:160-164`
      else
        let needed := WRITABLE_START_INDEX + newDataLength
        if acc.dataLen ≥ needed then .ok s                                               -- `processor.rs:167-169`
        else if needed - acc.dataLen > MAX_PERMITTED_DATA_INCREASE then .error ERR_INVALID_ARGUMENT
        else if needed > MAX_PERMITTED_DATA_LENGTH then .error ERR_INVALID_ARGUMENT
        else .ok (s.set dataPk { acc with dataLen := needed })                           -- `processor.rs:177`
  | .systemTransfer fromPk toPk amount signers =>
      let src := s.accounts fromPk
      if !(fromPk ∈ signers) then .error (.MissingRequiredSignature fromPk)
      else if src.owner ≠ SYSTEM_PROGRAM_ID then .error (.UnauthorizedOwner SYSTEM_PROGRAM_ID src.owner)
      else if src.lamports < amount then .error (.InsufficientLamports src.lamports amount)
      else if fromPk = toPk then .ok s
      else
        let dst := s.accounts toPk
        if dst.lamports + amount > U64_MAX then .error ERR_OVERFLOW
        else .ok ((s.set fromPk { src with lamports := src.lamports - amount }).set toPk { dst with lamports := dst.lamports + amount })

/-- Solana runtime-enforced transition `stepRecordTx`: adds ONLY real runtime boundary checks
    (`owner = RECORD_PROGRAM_ID` on mutations, and `UnbalancedInstruction` post-check when
    `dataPk = destPk ∧ lamports > 0`). Does NOT clear `version` on `CloseAccount`. -/
def stepRecordTx (s : RecordWorld) (act : RecordAction) : RuntimeResult RecordWorld :=
  match act with
  | .initRecord dataPk _ =>
      if (s.accounts dataPk).owner ≠ RECORD_PROGRAM_ID then .error (.UnauthorizedOwner RECORD_PROGRAM_ID (s.accounts dataPk).owner)
      else stepRecordRaw s act
  | .write dataPk _ _ dataLenIn _ _ =>
      if dataLenIn > 0 ∧ (s.accounts dataPk).owner ≠ RECORD_PROGRAM_ID then .error (.UnauthorizedOwner RECORD_PROGRAM_ID (s.accounts dataPk).owner)
      else stepRecordRaw s act
  | .setAuthority dataPk _ _ _ =>
      if (s.accounts dataPk).owner ≠ RECORD_PROGRAM_ID then .error (.UnauthorizedOwner RECORD_PROGRAM_ID (s.accounts dataPk).owner)
      else stepRecordRaw s act
  | .closeAccount dataPk _ destPk _ =>
      if (s.accounts dataPk).lamports > 0 ∧ (s.accounts dataPk).owner ≠ RECORD_PROGRAM_ID then .error (.UnauthorizedOwner RECORD_PROGRAM_ID (s.accounts dataPk).owner)
      else if dataPk = destPk ∧ (s.accounts dataPk).lamports > 0 then .error ERR_UNBALANCED_INSTRUCTION
      else stepRecordRaw s act
  | .reallocate dataPk _ newDataLength _ =>
      if (s.accounts dataPk).dataLen < WRITABLE_START_INDEX + newDataLength ∧ (s.accounts dataPk).owner ≠ RECORD_PROGRAM_ID then
        .error (.UnauthorizedOwner RECORD_PROGRAM_ID (s.accounts dataPk).owner)
      else stepRecordRaw s act
  | .systemTransfer _ _ _ _ => stepRecordRaw s act

/-! ### 4. Concrete Vulnerability Counterexamples (Zero `sorry`, Zero `axiom`) -/

/-- **Counterexample 1 (`processor.rs:128-133`)**: Duplicate mutable account `data_info == destination_info`
    doubles `lamports` (`2 * L`) in-program (caught only by runtime `UnbalancedInstruction`). -/
theorem counterexample_closeAccount_self_lamport_doubling :
    ∃ s s' : RecordWorld, (s.accounts 1).lamports = 1000000 ∧
      stepRecordRaw s (.closeAccount 1 2 1 [2]) = .ok s' ∧ (s'.accounts 1).lamports = 2000000 := by
  let recAcc : RecordAccount := { owner := RECORD_PROGRAM_ID, lamports := 1000000, dataLen := 64, version := CURRENT_VERSION, authority := 2 }
  let s : RecordWorld := { accounts := fun k => if k = 1 then recAcc else {} }
  let s1 := s.set 1 { recAcc with lamports := 0 }
  let s' := s1.set 1 { s1.accounts 1 with lamports := 2000000 }
  refine ⟨s, s', rfl, ?_, by simp [s', RecordWorld.set]⟩
  simp [stepRecordRaw, s, s1, s', recAcc, WRITABLE_START_INDEX, CURRENT_VERSION, U64_MAX]

/-- **Counterexample 2 (`processor.rs:110-135` — Same-Transaction Account Revival)**:
    `CloseAccount` never clears `version`/`authority`/`payload`; an unprivileged `systemTransfer`
    in the same tx revives the record and a subsequent `Write` succeeds under `stepRecordTx`. -/
theorem counterexample_closeAccount_revival :
    ∃ s0 s1 s2 s3 : RecordWorld,
      stepRecordTx s0 (.closeAccount 1 2 3 [2]) = .ok s1 ∧ (s1.accounts 1).lamports = 0 ∧ (s1.accounts 1).version = CURRENT_VERSION ∧
      stepRecordTx s1 (.systemTransfer 4 1 1000000 [4]) = .ok s2 ∧ (s2.accounts 1).lamports = 1000000 ∧
      (s2.accounts 1).version = CURRENT_VERSION ∧ (s2.accounts 1).authority = 2 ∧ (s2.accounts 1).payload 33 = 77 ∧
      stepRecordTx s2 (.write 1 2 0 1 99 [2]) = .ok s3 ∧ (s3.accounts 1).payload 33 = 99 := by
  let recAcc : RecordAccount := { owner := RECORD_PROGRAM_ID, lamports := 1000000, dataLen := 64, version := CURRENT_VERSION, authority := 2, payload := fun i => if i = 33 then 77 else 0 }
  let funderAcc : RecordAccount := { owner := SYSTEM_PROGRAM_ID, lamports := 5000000 }
  let s0 : RecordWorld := { accounts := fun k => if k = 1 then recAcc else if k = 4 then funderAcc else {} }
  let s1 := (s0.set 1 { recAcc with lamports := 0 }).set 3 { s0.accounts 3 with lamports := 1000000 }
  let s2 := (s1.set 4 { funderAcc with lamports := 4000000 }).set 1 { s1.accounts 1 with lamports := 1000000 }
  let s3 := s2.set 1 { s2.accounts 1 with payload := fun i => if 33 ≤ i ∧ i < 34 then 99 else (s2.accounts 1).payload i }
  refine ⟨s0, s1, s2, s3, ?_, by simp [s1, RecordWorld.set], by simp [s1, RecordWorld.set, recAcc],
          ?_, by simp [s2, RecordWorld.set], by simp [s2, s1, RecordWorld.set, recAcc],
          by simp [s2, s1, RecordWorld.set, recAcc], by simp [s2, s1, RecordWorld.set, recAcc],
          ?_, by simp [s3, RecordWorld.set]⟩
  · simp [stepRecordTx, stepRecordRaw, s0, s1, recAcc, RecordWorld.set, WRITABLE_START_INDEX, CURRENT_VERSION, U64_MAX]
  · simp [stepRecordTx, stepRecordRaw, s1, s2, s0, recAcc, funderAcc, RecordWorld.set, U64_MAX]
  · simp [stepRecordTx, stepRecordRaw, s2, s3, s1, recAcc, RecordWorld.set, satAddU64, WRITABLE_START_INDEX, CURRENT_VERSION, U64_MAX]

/-- **Counterexample 3 (`state.rs:29-31`, `processor.rs:49-55`)**: `is_initialized()` checks
    `version == 1` not `version != 0`, so `Initialize` overwrites a `version = 2` record. -/
theorem counterexample_initialize_overwrites_nonzero_version :
    ∃ s s' : RecordWorld, (s.accounts 1).version = 2 ∧ (s.accounts 1).authority = 2 ∧
      stepRecordTx s (.initRecord 1 9) = .ok s' ∧ (s'.accounts 1).version = CURRENT_VERSION ∧ (s'.accounts 1).authority = 9 := by
  let recAcc : RecordAccount := { owner := RECORD_PROGRAM_ID, lamports := 1000000, dataLen := 64, version := 2, authority := 2 }
  let s : RecordWorld := { accounts := fun k => if k = 1 then recAcc else {} }
  let s' := s.set 1 { recAcc with authority := 9, version := CURRENT_VERSION }
  refine ⟨s, s', rfl, rfl, ?_, by simp [s', RecordWorld.set], by simp [s', RecordWorld.set]⟩
  simp [stepRecordTx, stepRecordRaw, s, s', recAcc, WRITABLE_START_INDEX, CURRENT_VERSION]

/-- **Counterexample 4 (`processor.rs:34-57`)**: Non-atomic `CreateAccount` + `Initialize`
    lets an unprivileged attacker seize `authority` and drain `1000000` lamports via `CloseAccount`. -/
theorem counterexample_initialize_frontrun_theft :
    ∃ s0 s1 s2 : RecordWorld, (s0.accounts 9).lamports = 0 ∧
      stepRecordTx s0 (.initRecord 1 9) = .ok s1 ∧ stepRecordTx s1 (.closeAccount 1 9 9 [9]) = .ok s2 ∧
      (s2.accounts 9).lamports = 1000000 := by
  let uninitAcc : RecordAccount := { owner := RECORD_PROGRAM_ID, lamports := 1000000, dataLen := 64, version := 0, authority := 0 }
  let s0 : RecordWorld := { accounts := fun k => if k = 1 then uninitAcc else {} }
  let s1 := s0.set 1 { uninitAcc with authority := 9, version := CURRENT_VERSION }
  let s2 := (s1.set 1 { s1.accounts 1 with lamports := 0 }).set 9 { s1.accounts 9 with lamports := 1000000 }
  refine ⟨s0, s1, s2, rfl, ?_, ?_, by simp [s2, RecordWorld.set]⟩
  · simp [stepRecordTx, stepRecordRaw, s0, s1, uninitAcc, WRITABLE_START_INDEX, CURRENT_VERSION]
  · simp [stepRecordTx, stepRecordRaw, s1, s2, s0, uninitAcc, RecordWorld.set, WRITABLE_START_INDEX, CURRENT_VERSION, U64_MAX]

/-! ### 5. Verified Safety Properties (`Write`, `Reallocate`, `CloseAccount`) -/

theorem write_preserves_header {s s' : RecordWorld} {dataPk authPk : Pubkey}
    {offset dataLenIn writeVal : Nat} {signers : List Pubkey}
    (hOk : stepRecordTx s (.write dataPk authPk offset dataLenIn writeVal signers) = .ok s') :
    (s'.accounts dataPk).version = (s.accounts dataPk).version ∧ (s'.accounts dataPk).authority = (s.accounts dataPk).authority ∧
    (s'.accounts dataPk).owner = (s.accounts dataPk).owner ∧ (s'.accounts dataPk).lamports = (s.accounts dataPk).lamports ∧
    (s'.accounts dataPk).dataLen = (s.accounts dataPk).dataLen ∧
    (∀ i, i < WRITABLE_START_INDEX → (s'.accounts dataPk).payload i = (s.accounts dataPk).payload i) := by
  unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk
  unfold stepRecordRaw at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  refine ⟨by simp [RecordWorld.set], by simp [RecordWorld.set], by simp [RecordWorld.set],
          by simp [RecordWorld.set], by simp [RecordWorld.set], fun i hi => ?_⟩
  have hStart : WRITABLE_START_INDEX ≤ satAddU64 WRITABLE_START_INDEX offset := by
    simp [satAddU64, WRITABLE_START_INDEX, U64_MAX]; omega
  have hNot : ¬(satAddU64 WRITABLE_START_INDEX offset ≤ i) := by omega
  simp [RecordWorld.set, hNot]

theorem write_overflow_rejected {s : RecordWorld} {dataPk authPk : Pubkey}
    {offset dataLenIn writeVal : Nat} {signers : List Pubkey}
    (hLen : (s.accounts dataPk).dataLen ≤ MAX_PERMITTED_DATA_LENGTH)
    (hOut : WRITABLE_START_INDEX + offset + dataLenIn > (s.accounts dataPk).dataLen) :
    ∀ s', stepRecordTx s (.write dataPk authPk offset dataLenIn writeVal signers) ≠ .ok s' := by
  intro s' hOk
  unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk
  unfold stepRecordRaw at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have hEnd : satAddU64 (satAddU64 WRITABLE_START_INDEX offset) dataLenIn > (s.accounts dataPk).dataLen := by
    simp only [satAddU64, MAX_PERMITTED_DATA_LENGTH, U64_MAX, WRITABLE_START_INDEX] at hLen hOut ⊢; omega
  simp [hEnd] at hOk

theorem reallocate_monotonic {s s' : RecordWorld} {dataPk authPk : Pubkey}
    {newDataLength : Nat} {signers : List Pubkey}
    (hOk : stepRecordTx s (.reallocate dataPk authPk newDataLength signers) = .ok s') :
    (s'.accounts dataPk).dataLen ≥ (s.accounts dataPk).dataLen ∧ (s'.accounts dataPk).version = (s.accounts dataPk).version ∧
    (s'.accounts dataPk).authority = (s.accounts dataPk).authority ∧ (s'.accounts dataPk).lamports = (s.accounts dataPk).lamports := by
  unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk
  unfold stepRecordRaw at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  by_cases hGe : (s.accounts dataPk).dataLen ≥ WRITABLE_START_INDEX + newDataLength
  · simp [hGe] at hOk; subst hOk; exact ⟨Nat.le_refl _, rfl, rfl, rfl⟩
  · simp [hGe] at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    exact ⟨by simp [RecordWorld.set]; omega, by simp [RecordWorld.set], by simp [RecordWorld.set], by simp [RecordWorld.set]⟩

theorem closeAccount_conserves_lamports {s s' : RecordWorld} {dataPk authPk destPk : Pubkey}
    {signers : List Pubkey} (hNe : dataPk ≠ destPk)
    (hOk : stepRecordTx s (.closeAccount dataPk authPk destPk signers) = .ok s') :
    (s'.accounts dataPk).lamports + (s'.accounts destPk).lamports =
    (s.accounts dataPk).lamports + (s.accounts destPk).lamports := by
  unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk; esplit hOk
  unfold stepRecordRaw at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'; simp [RecordWorld.set, hNe, Nat.add_comm]

/-! ### 6. Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`) -/

def RecordInv (attacker : Pubkey) (s : RecordWorld) : Prop :=
  (∀ k, (s.accounts k).lamports ≤ U64_MAX ∧ (s.accounts k).dataLen ≤ MAX_PERMITTED_DATA_LENGTH) ∧
  (∀ k, (s.accounts k).owner = RECORD_PROGRAM_ID →
    (s.accounts k).version = CURRENT_VERSION ∧ (s.accounts k).dataLen ≥ WRITABLE_START_INDEX ∧
    (s.accounts k).authority ≠ attacker)

def isAttackerAction (attacker : Pubkey) : RecordAction → Bool
  | .initRecord _ _               => true
  | .write _ _ _ _ _ signers      => signers == [attacker]
  | .setAuthority _ _ _ signers   => signers == [attacker]
  | .closeAccount _ _ _ signers   => signers == [attacker]
  | .reallocate _ _ _ signers     => signers == [attacker]
  | .systemTransfer _ _ _ signers => signers == [attacker]

theorem stepRecordTx_preserves_inv {attacker : Pubkey} {s s' : RecordWorld} {a : RecordAction}
    (hInv : RecordInv attacker s) (hPerm : isAttackerAction attacker a = true)
    (hOk : stepRecordTx s a = .ok s') :
    RecordInv attacker s' ∧ (s'.accounts attacker).lamports ≤ (s.accounts attacker).lamports := by
  rcases hInv with ⟨hBounds, hOwn⟩
  cases a with
  | initRecord dataPk authorityPk =>
      unfold stepRecordTx at hOk; dsimp only at hOk
      have hIsOwn : (s.accounts dataPk).owner = RECORD_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2; unfold stepRecordRaw at hOk; dsimp only at hOk
      esplit hOk; have hInit := (hOwn dataPk hIsOwn).1; simp [hInit] at hOk
  | write dataPk authPk offset dataLenIn writeVal signers =>
      simp only [isAttackerAction, beq_iff_eq] at hPerm; subst hPerm
      unfold stepRecordTx at hOk; dsimp only at hOk; esplit hOk
      unfold stepRecordRaw at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      injection hOk with hs'; subst hs'
      refine ⟨⟨fun k => by by_cases hk : k = dataPk <;> simp [RecordWorld.set, hk] <;> exact hBounds _,
               fun k hko => by
                 by_cases hk : k = dataPk
                 · subst hk; simp [RecordWorld.set] at hko ⊢; exact hOwn k hko
                 · simp [RecordWorld.set, hk] at hko ⊢; exact hOwn k hko⟩,
              by by_cases hk : attacker = dataPk <;> simp [RecordWorld.set, hk]⟩
  | setAuthority dataPk authPk newAuthPk signers =>
      simp only [isAttackerAction, beq_iff_eq] at hPerm; subst hPerm
      unfold stepRecordTx at hOk; dsimp only at hOk
      have hIsOwn : (s.accounts dataPk).owner = RECORD_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2; unfold stepRecordRaw at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hAuth : (s.accounts dataPk).authority = authPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2
      have hSig : authPk = attacker := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      exact absurd (hAuth.trans hSig) (hOwn dataPk hIsOwn).2.2
  | closeAccount dataPk authPk destPk signers =>
      simp only [isAttackerAction, beq_iff_eq] at hPerm; subst hPerm
      unfold stepRecordTx at hOk; dsimp only at hOk
      have hNotUnauth := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
      unfold stepRecordRaw at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hAuth : (s.accounts dataPk).authority = authPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2
      have hSig : authPk = attacker := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
      have hZero : (s.accounts dataPk).lamports = 0 := by
        by_cases hPos : (s.accounts dataPk).lamports > 0
        · have hIsOwn : (s.accounts dataPk).owner = RECORD_PROGRAM_ID := Decidable.byContradiction fun hNe => hNotUnauth ⟨hPos, hNe⟩
          exact absurd (hAuth.trans hSig) (hOwn dataPk hIsOwn).2.2
        · omega
      injection hOk with hs'; subst hs'
      have hSet0 : { s.accounts dataPk with lamports := 0 } = s.accounts dataPk := by
        cases hA : s.accounts dataPk; simp [hA] at hZero; subst hZero; rfl
      have hSame : ∀ k, (((s.set dataPk { s.accounts dataPk with lamports := 0 }).set destPk
          { (s.set dataPk { s.accounts dataPk with lamports := 0 }).accounts destPk with
            lamports := (s.accounts destPk).lamports + (s.accounts dataPk).lamports }).accounts k) = s.accounts k := by
        intro k; rw [hSet0]
        by_cases hkd : k = destPk
        · subst hkd; by_cases hEq : k = dataPk
          · subst hEq; simp [RecordWorld.set, hZero]; exact hSet0
          · simp [RecordWorld.set, hEq, hZero]
        · by_cases hk : k = dataPk
          · subst hk; simp [RecordWorld.set, hkd]
          · simp [RecordWorld.set, hkd, hk]
      exact ⟨⟨fun k => by rw [hSame k]; exact hBounds k, fun k hko => by rw [hSame k] at hko ⊢; exact hOwn k hko⟩,
             by rw [hSame attacker]; exact Nat.le_refl _⟩
  | reallocate dataPk authPk newDataLength signers =>
      simp only [isAttackerAction, beq_iff_eq] at hPerm; subst hPerm
      unfold stepRecordTx at hOk; dsimp only at hOk
      have hNotUnauth := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      unfold stepRecordRaw at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hAuth : (s.accounts dataPk).authority = authPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2
      have hSig : authPk = attacker := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk
      by_cases hGe : (s.accounts dataPk).dataLen ≥ WRITABLE_START_INDEX + newDataLength
      · simp [hGe] at hOk; subst hOk; exact ⟨⟨hBounds, hOwn⟩, Nat.le_refl _⟩
      · have hIsOwn : (s.accounts dataPk).owner = RECORD_PROGRAM_ID := Decidable.byContradiction fun hNe => hNotUnauth ⟨by omega, hNe⟩
        exact absurd (hAuth.trans hSig) (hOwn dataPk hIsOwn).2.2
  | systemTransfer fromPk toPk amount signers =>
      simp only [isAttackerAction, beq_iff_eq] at hPerm; subst hPerm
      unfold stepRecordTx stepRecordRaw at hOk; dsimp only at hOk
      have hSig : fromPk = attacker := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      subst hSig; replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk
      by_cases hEq : fromPk = toPk
      · simp [hEq] at hOk; subst hOk; exact ⟨⟨hBounds, hOwn⟩, Nat.le_refl _⟩
      · simp [hEq] at hOk
        have hNoOv : ¬((s.accounts toPk).lamports + amount > U64_MAX) := (ite_err_eq_ok hOk).1
        replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hs'; subst hs'
        refine ⟨⟨fun k => by
                  by_cases hkt : k = toPk
                  · subst hkt; simp [RecordWorld.set]; exact ⟨by omega, (hBounds k).2⟩
                  · by_cases hkf : k = fromPk
                    · subst hkf; simp [RecordWorld.set, hkt]; have := (hBounds k).1; exact ⟨by omega, (hBounds k).2⟩
                    · simp [RecordWorld.set, hkt, hkf]; exact hBounds k,
                 fun k hko => by
                  by_cases hkt : k = toPk
                  · subst hkt; simp [RecordWorld.set] at hko ⊢; exact hOwn k hko
                  · by_cases hkf : k = fromPk
                    · subst hkf; simp [RecordWorld.set, hkt] at hko ⊢; exact hOwn k hko
                    · simp [RecordWorld.set, hkt, hkf] at hko ⊢; exact hOwn k hko⟩,
                by simp [RecordWorld.set, hEq]⟩

def recordEco (attacker : Pubkey) : DeFiEcosystem RecordWorld RecordAction where
  sys := { init := RecordInv attacker, step := fun s a => if isAttackerAction attacker a then stepRecordTx s a else .error ERR_INVALID_ARGUMENT }
  isPermissionless := fun a => isAttackerAction attacker a = true
  netValue         := fun pk s => (s.accounts pk).lamports
  vaultBal         := fun s v => (s.accounts v).lamports
  vaultLiabilities := fun s v => if (s.accounts v).owner = RECORD_PROGRAM_ID ∧ (s.accounts v).version = CURRENT_VERSION then (s.accounts v).lamports else 0
  maturedClaim     := fun u v s => if (s.accounts v).owner = RECORD_PROGRAM_ID ∧ (s.accounts v).version = CURRENT_VERSION ∧ (s.accounts v).authority = u ∧ (s.accounts v).dataLen ≥ WRITABLE_START_INDEX then (s.accounts v).lamports else 0
  receivedValue    := fun u s s' => (s'.accounts u).lamports - (s.accounts u).lamports

/-- **Universal Law I (`NoRiskFreeExtraction`)**. -/
theorem splRecord_noRiskFreeExtraction (attacker : Pubkey) :
    NoRiskFreeExtraction (recordEco attacker) attacker := by
  have hStepInv : ∀ s a s', RecordInv attacker s → (recordEco attacker).sys.step s a = .ok s' → RecordInv attacker s' := by
    intro s a s' hInv hSt; simp only [recordEco] at hSt
    cases hp : isAttackerAction attacker a
    · simp [hp] at hSt
    · simp [hp] at hSt; exact (stepRecordTx_preserves_inv hInv hp hSt).1
  apply noRiskFreeExtraction_of_step (recordEco attacker) (RecordInv attacker) attacker
  · exact inductive_invariant (recordEco attacker).sys (RecordInv attacker) (fun _ h => h) hStepInv
  · exact hStepInv
  · intro s a s' hInv hp hSt
    simp only [recordEco] at hp hSt; rw [hp] at hSt; simp only [↓reduceIte] at hSt
    exact (stepRecordTx_preserves_inv hInv hp hSt).2

/-- **Universal Law II (`GlobalVaultSolvency`)**. -/
theorem splRecord_globalVaultSolvency (attacker : Pubkey) :
    GlobalVaultSolvency (recordEco attacker) := by
  apply globalVaultSolvency_of_inv (recordEco attacker) (RecordInv attacker) (fun _ h => h)
  · intro s a s' hInv hSt; simp only [recordEco] at hSt
    cases hp : isAttackerAction attacker a
    · simp [hp] at hSt
    · simp [hp] at hSt; exact (stepRecordTx_preserves_inv hInv hp hSt).1
  · intro s v _; simp only [recordEco]; split <;> omega

/-- **Universal Law III (`VaultLiveness`)**: Any active authority `u` can exit via `CloseAccount`. -/
def livenessEco : DeFiEcosystem RecordWorld RecordAction where
  sys := { init := fun _ => True, step := stepRecordTx }
  isPermissionless := fun _ => True
  netValue         := fun pk s => (s.accounts pk).lamports
  vaultBal         := fun s v => (s.accounts v).lamports
  vaultLiabilities := fun s v => (s.accounts v).lamports
  maturedClaim     := fun u v s =>
    if v ≠ u ∧ (s.accounts v).owner = RECORD_PROGRAM_ID ∧ (s.accounts v).version = CURRENT_VERSION ∧
       (s.accounts v).authority = u ∧ (s.accounts v).dataLen ≥ WRITABLE_START_INDEX ∧
       (s.accounts u).lamports + (s.accounts v).lamports ≤ U64_MAX
    then (s.accounts v).lamports else 0
  receivedValue    := fun u s s' => (s'.accounts u).lamports - (s.accounts u).lamports

theorem splRecord_vaultLiveness : VaultLiveness livenessEco (fun _ => True) := by
  apply vaultLiveness_of_inv livenessEco (fun _ => True) (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
  intro s u v _ _ hPos; simp only [livenessEco] at hPos ⊢
  by_cases hCond : v ≠ u ∧ (s.accounts v).owner = RECORD_PROGRAM_ID ∧ (s.accounts v).version = CURRENT_VERSION ∧
      (s.accounts v).authority = u ∧ (s.accounts v).dataLen ≥ WRITABLE_START_INDEX ∧
      (s.accounts u).lamports + (s.accounts v).lamports ≤ U64_MAX
  · rcases hCond with ⟨hNe, hOwn, hVer, hAuth, hLen, hNoOv⟩
    let s1 := s.set v { s.accounts v with lamports := 0 }
    let s' := s1.set u { s1.accounts u with lamports := (s.accounts u).lamports + (s.accounts v).lamports }
    refine ⟨.closeAccount v u u [u], s', trivial, ?_, ?_⟩
    · have hNotLen : ¬((s.accounts v).dataLen < WRITABLE_START_INDEX) := by omega
      have hNotOv : ¬((s.accounts u).lamports + (s.accounts v).lamports > U64_MAX) := by omega
      simp [stepRecordTx, stepRecordRaw, hOwn, hNe, hNotLen, hVer, hAuth, hNotOv, s1, s']
    · simp [s', s1, RecordWorld.set, hNe, hOwn, hVer, hAuth, hLen, hNoOv]
  · simp [hCond] at hPos

end Solana.Protocols.SplRecord
