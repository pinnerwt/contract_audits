/-
  Solana/Protocols/Clockwork/Shared.lean — Shared State, 1:1 Verbatim `stepRaw` &
  Minimally Hardened `stepHardened` for Clockwork Thread Automation (`CLoCKyJ6...`).
  Audited Rust source: `/home/pgi/trading/audits/clockwork/programs/thread/src/`
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.Clockwork

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-- Pinned FeatureSet for Clockwork Thread Program (`anchor-lang 0.29.0`, SBPFv0). -/
def CLOCKWORK_FEATURES : FeatureSet := FeatureSet.v0

def CLOCKWORK_THREAD_PROGRAM_ID : Pubkey := 100
def ATTACKER_PROGRAM_ID         : Pubkey := 999

/-- `thread_exec.rs:18` -/
def TX_BASE_FEE_REIMBURSEMENT : Nat := 5000
/-- `thread_create.rs:13` -/
def MINIMUM_FEE : Nat := 1000
/-- Symbolic rent-exempt minimum for a `Thread` account (`thread_withdraw.rs:39`). -/
def MIN_RENT : Nat := 10000

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {x : RuntimeResult α} {y : α}
    (h : (if c then .error e else x) = .ok y) : ¬ c ∧ x = .ok y := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

/-! ### 1. State Model (1:1 with `programs/thread/src/state/thread.rs`) -/

inductive Trigger where
  | now
  | slot (targetSlot : Nat)
  | epoch (targetEpoch : Nat)
  | timestamp (targetTs : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Inner `SerializableInstruction` executed via `invoke_signed` (`thread_exec.rs:95`). -/
inductive InnerIx where
  | noop (closeTo : Option Pubkey)
  | assignSignatory (newOwner : Pubkey)
  | selfThreadDelete (closeTo : Pubkey)
  | reenterExec (workerPk : Pubkey)
  deriving DecidableEq, Repr, Inhabited

structure ThreadAccount where
  exists_         : Bool := false
  authority       : Pubkey := 0
  lamports        : Nat := 0
  fee             : Nat := MINIMUM_FEE
  paused          : Bool := false
  rateLimit       : Nat := 100
  trigger         : Trigger := .now
  hasInstructions : Bool := false
  firstIx         : InnerIx := .noop none
  nextIx          : Option InnerIx := none
  hasExecCtx      : Bool := false
  lastExecAt      : Nat := 0
  execsSinceSlot  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure WalletAccount where
  owner       : Pubkey := SYSTEM_PROGRAM_ID
  lamports    : Nat := 0
  dataIsEmpty : Bool := true
  deriving DecidableEq, Repr, Inhabited

structure WorkerAccount where
  exists_     : Bool := false
  signatory   : Pubkey := 0
  inPool0     : Bool := false
  feeLamports : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure ClockworkWorld where
  threads    : Pubkey → ThreadAccount
  wallets    : Pubkey → WalletAccount
  workers    : Pubkey → WorkerAccount
  threadKeys : List Pubkey := []
  slot       : Nat := 0
  epoch      : Nat := 0
  ts         : Nat := 0

def ClockworkWorld.setThread (w : ClockworkWorld) (k : Pubkey) (t : ThreadAccount) : ClockworkWorld :=
  { w with threads := fun p => if p = k then t else w.threads p }

def ClockworkWorld.setWallet (w : ClockworkWorld) (k : Pubkey) (a : WalletAccount) : ClockworkWorld :=
  { w with wallets := fun p => if p = k then a else w.wallets p }

def ClockworkWorld.setWorker (w : ClockworkWorld) (k : Pubkey) (wk : WorkerAccount) : ClockworkWorld :=
  { w with workers := fun p => if p = k then wk else w.workers p }

inductive ClockworkAction where
  | threadCreate (tPk auth payer : Pubkey) (amount : Nat) (hasIxs : Bool) (ix : InnerIx) (trig : Trigger) (signers : List Pubkey)
  | threadKickoff (tPk sig workerPk : Pubkey) (signers : List Pubkey)
  | threadExec (tPk sig workerPk : Pubkey) (signers : List Pubkey)
  | threadWithdraw (tPk auth payTo : Pubkey) (amount : Nat) (signers : List Pubkey)
  | threadDelete (tPk auth closeTo : Pubkey) (signers : List Pubkey)
  | threadPause (tPk auth : Pubkey) (signers : List Pubkey)
  | threadResume (tPk auth : Pubkey) (signers : List Pubkey)
  | threadUpdate (tPk auth : Pubkey) (newFee newRateLimit : Option Nat) (signers : List Pubkey)
  | attackerSweepOwned (acct dst : Pubkey)
  | advanceSlot (delta : Nat)
  deriving DecidableEq, Repr

/-! ### 2. Sum Helper for Owned Thread Lamports -/

def sumThreadsFor (f : Pubkey → ThreadAccount) (auth : Pubkey) : List Pubkey → Nat
  | [] => 0
  | k :: ks =>
      (if (f k).exists_ = true ∧ (f k).authority = auth then (f k).lamports else 0) +
      sumThreadsFor f auth ks

theorem sumThreadsFor_update_not_mem (f : Pubkey → ThreadAccount) (auth pk : Pubkey) (t : ThreadAccount) :
    ∀ ks, pk ∉ ks →
      sumThreadsFor (fun p => if p = pk then t else f p) auth ks = sumThreadsFor f auth ks
  | [], _ => rfl
  | k :: ks, hNotMem => by
      have hne : k ≠ pk := fun h => hNotMem (h ▸ List.mem_cons_self)
      have hnm : pk ∉ ks := fun h => hNotMem (List.mem_cons_of_mem k h)
      simp only [sumThreadsFor, hne, ↓reduceIte, sumThreadsFor_update_not_mem f auth pk t ks hnm]

theorem sumThreadsFor_update_mem (f : Pubkey → ThreadAccount) (auth pk : Pubkey) (t : ThreadAccount) :
    ∀ ks, ks.Nodup → pk ∈ ks →
      sumThreadsFor (fun p => if p = pk then t else f p) auth ks +
        (if (f pk).exists_ = true ∧ (f pk).authority = auth then (f pk).lamports else 0) =
      sumThreadsFor f auth ks +
        (if t.exists_ = true ∧ t.authority = auth then t.lamports else 0)
  | [], _, hMem => by cases hMem
  | k :: ks, hNd, hMem => by
      have ⟨hNotMem, hNd'⟩ := List.nodup_cons.mp hNd
      by_cases hk : k = pk
      · subst hk
        have hEq := sumThreadsFor_update_not_mem f auth k t ks hNotMem
        simp only [sumThreadsFor, ↓reduceIte, hEq]; omega
      · have hMem' : pk ∈ ks := by
          cases hMem with
          | head => exact absurd rfl hk
          | tail _ h => exact h
        have ih := sumThreadsFor_update_mem f auth pk t ks hNd' hMem'
        simp only [sumThreadsFor, hk, ↓reduceIte]; omega

theorem sumThreadsFor_setThread_le (f : Pubkey → ThreadAccount) (auth pk : Pubkey) (t : ThreadAccount) (ks : List Pubkey)
    (hNd : ks.Nodup) (hMem : pk ∈ ks)
    (hEx : t.exists_ = (f pk).exists_) (hAu : t.authority = (f pk).authority) (hLe : t.lamports ≤ (f pk).lamports) :
    sumThreadsFor (fun p => if p = pk then t else f p) auth ks ≤ sumThreadsFor f auth ks := by
  have h := sumThreadsFor_update_mem f auth pk t ks hNd hMem
  rw [hEx, hAu] at h; split at h <;> omega

/-! ### 3. Raw 1:1 Verbatim Transition System (`programs/thread/src/instructions/*.rs`) -/

def triggerActiveRaw (w : ClockworkWorld) (t : ThreadAccount) : Bool :=
  match t.trigger with
  | .now => !t.hasExecCtx                                -- `thread_kickoff.rs:146-149`
  | .slot s => decide (w.slot ≥ s)                       -- `thread_kickoff.rs:159` (NO `hasExecCtx` check! CW-2)
  | .epoch e => decide (w.epoch ≥ e)                     -- `thread_kickoff.rs:169` (NO `hasExecCtx` check! CW-2)
  | .timestamp ts => decide (w.ts ≥ ts)                  -- `thread_kickoff.rs:182` (NO `hasExecCtx` check! CW-2)

def stepRaw (w : ClockworkWorld) (act : ClockworkAction) : RuntimeResult ClockworkWorld :=
  match act with
  | .threadCreate tPk auth payer amount hasIxs ix trig signers =>
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !(payer ∈ signers) then .error (.MissingRequiredSignature payer)
      else if (w.threads tPk).exists_ then .error (.ProgramError 1)
      else if (w.wallets payer).lamports < amount + MIN_RENT then .error (.InsufficientLamports (w.wallets payer).lamports (amount + MIN_RENT))
      else
        let pWal := w.wallets payer
        let w1 := w.setWallet payer { pWal with lamports := pWal.lamports - (amount + MIN_RENT) }
        let w2 := w1.setThread tPk {
          exists_ := true, authority := auth, lamports := amount + MIN_RENT,
          fee := MINIMUM_FEE, paused := false, rateLimit := 100,
          trigger := trig, hasInstructions := hasIxs, firstIx := ix,
          nextIx := none, hasExecCtx := false, lastExecAt := 0, execsSinceSlot := 0 }
        .ok { w2 with threadKeys := if tPk ∈ w.threadKeys then w.threadKeys else tPk :: w.threadKeys }

  | .threadKickoff tPk sig workerPk signers =>
      let t := w.threads tPk; let wk := w.workers workerPk
      if !(sig ∈ signers) then .error (.MissingRequiredSignature sig)
      else if !t.exists_ || !wk.exists_ then .error (.AccountNotFound tPk)
      else if t.paused then .error (.ProgramError 6005)
      else if t.nextIx.isSome then .error (.ProgramError 6004)
      else if !triggerActiveRaw w t then .error (.ProgramError 6003)
      else if t.lamports < TX_BASE_FEE_REIMBURSEMENT then .error (.InsufficientLamports t.lamports TX_BASE_FEE_REIMBURSEMENT)
      else
        let nextIx' := if t.hasInstructions then some t.firstIx else none
        let sigWal := w.wallets sig
        let w1 := w.setThread tPk { t with
          lamports := t.lamports - TX_BASE_FEE_REIMBURSEMENT, nextIx := nextIx',
          hasExecCtx := true, lastExecAt := w.slot, execsSinceSlot := 0 }
        .ok (w1.setWallet sig { sigWal with lamports := sigWal.lamports + TX_BASE_FEE_REIMBURSEMENT })

  | .threadExec tPk sig workerPk signers =>
      let t := w.threads tPk; let wk := w.workers workerPk
      if !(sig ∈ signers) then .error (.MissingRequiredSignature sig)
      else if !t.exists_ || !wk.exists_ then .error (.AccountNotFound tPk)
      else if t.paused then .error (.ProgramError 6005)
      else if !t.hasExecCtx then .error (.ProgramError 6001)
      else if t.lastExecAt = w.slot && t.execsSinceSlot ≥ t.rateLimit then .error (.ProgramError 6006)
      else match t.nextIx with
      | none => .error (.ProgramError 6001)
      | some ix =>
          let sigPre := (w.wallets sig).lamports
          let shouldReimburse := w.slot > t.lastExecAt
          let nextExecs := if w.slot = t.lastExecAt then t.execsSinceSlot + 1 else 1
          let cpiRes : RuntimeResult (ClockworkWorld × Option InnerIx) :=
            match ix with
            | .noop closeTo =>
                .ok (w, match closeTo with | some d => some (.selfThreadDelete d) | none => none)
            | .assignSignatory newOwner =>
                let sw := w.wallets sig
                .ok (w.setWallet sig { sw with owner := newOwner }, none)
            | .selfThreadDelete closeTo =>
                let dst := w.wallets closeTo
                let w1 := w.setThread tPk { t with lamports := 0 }
                .ok (w1.setWallet closeTo { dst with lamports := dst.lamports + t.lamports }, none)
            | .reenterExec innerWkPk =>
                let iwk := w.workers innerWkPk
                if !iwk.exists_ then .error (.AccountNotFound innerWkPk)
                else if t.lastExecAt = w.slot && t.execsSinceSlot ≥ t.rateLimit then .error (.ProgramError 6006)
                else
                  let innerFee := if iwk.inPool0 then t.fee else 0
                  if t.lamports < innerFee then .error (.InsufficientLamports t.lamports innerFee)
                  else
                    let w1 := w.setThread tPk { t with lamports := t.lamports - innerFee, execsSinceSlot := nextExecs, nextIx := none }
                    .ok (w1.setWorker innerWkPk { iwk with feeLamports := iwk.feeLamports + innerFee }, none)
          match cpiRes with
          | .error e => .error e
          | .ok (wAfter, nextIx') =>
              if !(wAfter.wallets sig).dataIsEmpty then .error (.ProgramError 6008)
              else
                let sigPost := (wAfter.wallets sig).lamports
                let reimb := (sigPre - sigPost) + (if shouldReimburse then TX_BASE_FEE_REIMBURSEMENT else 0)
                let liveLamports := (wAfter.threads tPk).lamports
                let wkAfter := wAfter.workers workerPk
                let feeDue := if wkAfter.inPool0 then t.fee else 0
                if liveLamports < reimb then .error (.InsufficientLamports liveLamports reimb)
                else if liveLamports - reimb < feeDue then .error (.InsufficientLamports (liveLamports - reimb) feeDue)
                else
                  let tFinal := { t with
                    lamports := liveLamports - reimb - feeDue,
                    nextIx := nextIx', lastExecAt := w.slot, execsSinceSlot := nextExecs }
                  let sigWal := wAfter.wallets sig
                  let w1 := wAfter.setThread tPk tFinal
                  let w2 := w1.setWallet sig { sigWal with lamports := sigWal.lamports + reimb }
                  .ok (w2.setWorker workerPk { wkAfter with feeLamports := wkAfter.feeLamports + feeDue })

  | .threadWithdraw tPk auth payTo amount signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else if t.lamports < amount || !(t.lamports - amount > MIN_RENT) then .error (.ProgramError 6009)
      else
        let dst := w.wallets payTo
        let w1 := w.setThread tPk { t with lamports := t.lamports - amount }
        .ok (w1.setWallet payTo { dst with lamports := dst.lamports + amount })

  | .threadDelete tPk auth closeTo signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !t.exists_ || (auth ≠ t.authority && auth ≠ tPk) then .error (.ProgramError 2)
      else
        let dst := w.wallets closeTo
        let w1 := w.setThread tPk { t with lamports := 0 }
        .ok (w1.setWallet closeTo { dst with lamports := dst.lamports + t.lamports })

  | .threadPause tPk auth signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) || !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else .ok (w.setThread tPk { t with paused := true })

  | .threadResume tPk auth signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) || !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else .ok (w.setThread tPk { t with paused := false })

  | .threadUpdate tPk auth newFee newRateLimit signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) || !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else .ok (w.setThread tPk { t with fee := newFee.getD t.fee, rateLimit := newRateLimit.getD t.rateLimit })

  | .attackerSweepOwned acct dst =>
      let a := w.wallets acct
      if a.owner ≠ ATTACKER_PROGRAM_ID || acct = dst then .error (.UnauthorizedOwner ATTACKER_PROGRAM_ID a.owner)
      else
        let d := w.wallets dst
        let w1 := w.setWallet acct { a with lamports := 0 }
        .ok (w1.setWallet dst { d with lamports := d.lamports + a.lamports })

  | .advanceSlot delta => .ok { w with slot := w.slot + delta }

/-! ### 4. Minimally Hardened Transition System (Fixes CW-1, CW-2, CW-3, CW-4) -/

def triggerActiveHardened (w : ClockworkWorld) (t : ThreadAccount) : Bool :=
  !t.hasExecCtx && match t.trigger with
  | .now => true
  | .slot s => decide (w.slot ≥ s)
  | .epoch e => decide (w.epoch ≥ e)
  | .timestamp ts => decide (w.ts ≥ ts)

def stepHardened (w : ClockworkWorld) (act : ClockworkAction) : RuntimeResult ClockworkWorld :=
  match act with
  | .threadCreate tPk auth payer amount hasIxs ix trig signers =>
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !(payer ∈ signers) then .error (.MissingRequiredSignature payer)
      else if (w.threads tPk).exists_ then .error (.ProgramError 1)
      else if (w.wallets payer).lamports < amount + MIN_RENT then .error (.InsufficientLamports (w.wallets payer).lamports (amount + MIN_RENT))
      else
        let pWal := w.wallets payer
        let w1 := w.setWallet payer { pWal with lamports := pWal.lamports - (amount + MIN_RENT) }
        let w2 := w1.setThread tPk {
          exists_ := true, authority := auth, lamports := amount + MIN_RENT,
          fee := MINIMUM_FEE, paused := false, rateLimit := 100,
          trigger := trig, hasInstructions := hasIxs, firstIx := ix,
          nextIx := none, hasExecCtx := false, lastExecAt := 0, execsSinceSlot := 0 }
        .ok { w2 with threadKeys := if tPk ∈ w.threadKeys then w.threadKeys else tPk :: w.threadKeys }

  | .threadKickoff tPk sig workerPk signers =>
      let t := w.threads tPk; let wk := w.workers workerPk
      if !(sig ∈ signers) then .error (.MissingRequiredSignature sig)
      else if !t.exists_ || !wk.exists_ then .error (.AccountNotFound tPk)
      else if wk.signatory ≠ sig then .error (.ProgramError 2)
      else if t.paused then .error (.ProgramError 6005)
      else if t.nextIx.isSome then .error (.ProgramError 6004)
      else if !t.hasInstructions then .error (.ProgramError 6001)
      else if !triggerActiveHardened w t then .error (.ProgramError 6003)
      else if t.lamports < TX_BASE_FEE_REIMBURSEMENT + MIN_RENT then .error (.InsufficientLamports t.lamports (TX_BASE_FEE_REIMBURSEMENT + MIN_RENT))
      else
        let sigWal := w.wallets sig
        let w1 := w.setThread tPk { t with
          lamports := t.lamports - TX_BASE_FEE_REIMBURSEMENT, nextIx := some t.firstIx,
          hasExecCtx := true, lastExecAt := w.slot, execsSinceSlot := 0 }
        .ok (w1.setWallet sig { sigWal with lamports := sigWal.lamports + TX_BASE_FEE_REIMBURSEMENT })

  | .threadExec tPk sig workerPk signers =>
      let t := w.threads tPk; let wk := w.workers workerPk
      if !(sig ∈ signers) then .error (.MissingRequiredSignature sig)
      else if !t.exists_ || !wk.exists_ then .error (.AccountNotFound tPk)
      else if wk.signatory ≠ sig then .error (.ProgramError 2)
      else if t.paused then .error (.ProgramError 6005)
      else if !t.hasExecCtx then .error (.ProgramError 6001)
      else if t.lastExecAt = w.slot && t.execsSinceSlot ≥ t.rateLimit then .error (.ProgramError 6006)
      else match t.nextIx with
      | none => .error (.ProgramError 6001)
      | some (.reenterExec _) => .error (.ProgramError 6008)
      | some (.assignSignatory _) => .error (.ProgramError 6008)
      | some (.selfThreadDelete closeTo) =>
          if closeTo ≠ t.authority then .error (.ProgramError 2)
          else
            let dst := w.wallets closeTo
            let w1 := w.setThread tPk { t with exists_ := false, lamports := 0, nextIx := none }
            .ok (w1.setWallet closeTo { dst with lamports := dst.lamports + t.lamports })
      | some (.noop closeTo) =>
          let reimb := if w.slot > t.lastExecAt then TX_BASE_FEE_REIMBURSEMENT else 0
          let feeDue := if wk.inPool0 then t.fee else 0
          if t.lamports < reimb + feeDue + MIN_RENT then .error (.InsufficientLamports t.lamports (reimb + feeDue + MIN_RENT))
          else
            let nextIx' := match closeTo with | some _ => some (.selfThreadDelete t.authority) | none => none
            let nextExecs := if w.slot = t.lastExecAt then t.execsSinceSlot + 1 else 1
            let sigWal := w.wallets sig
            let w1 := w.setThread tPk { t with
              lamports := t.lamports - reimb - feeDue, nextIx := nextIx',
              lastExecAt := w.slot, execsSinceSlot := nextExecs }
            let w2 := w1.setWallet sig { sigWal with lamports := sigWal.lamports + reimb }
            .ok (w2.setWorker workerPk { wk with feeLamports := wk.feeLamports + feeDue })

  | .threadWithdraw tPk auth payTo amount signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else if t.lamports < amount + MIN_RENT then .error (.ProgramError 6009)
      else
        let dst := w.wallets payTo
        let w1 := w.setThread tPk { t with lamports := t.lamports - amount }
        .ok (w1.setWallet payTo { dst with lamports := dst.lamports + amount })

  | .threadDelete tPk auth closeTo signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !t.exists_ || auth ≠ t.authority then .error (.ProgramError 2)
      else
        let dst := w.wallets closeTo
        let w1 := w.setThread tPk { t with exists_ := false, lamports := 0, nextIx := none }
        .ok (w1.setWallet closeTo { dst with lamports := dst.lamports + t.lamports })

  | .threadPause tPk auth signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) || !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else .ok (w.setThread tPk { t with paused := true })

  | .threadResume tPk auth signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) || !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else .ok (w.setThread tPk { t with paused := false })

  | .threadUpdate tPk auth newFee newRateLimit signers =>
      let t := w.threads tPk
      if !(auth ∈ signers) || !t.exists_ || t.authority ≠ auth then .error (.ProgramError 2)
      else .ok (w.setThread tPk { t with fee := newFee.getD t.fee, rateLimit := newRateLimit.getD t.rateLimit })

  | .attackerSweepOwned acct dst =>
      let a := w.wallets acct
      if a.owner ≠ ATTACKER_PROGRAM_ID || acct = dst then .error (.UnauthorizedOwner ATTACKER_PROGRAM_ID a.owner)
      else
        let d := w.wallets dst
        let w1 := w.setWallet acct { a with lamports := 0 }
        .ok (w1.setWallet dst { d with lamports := d.lamports + a.lamports })

  | .advanceSlot delta => .ok { w with slot := w.slot + delta }

end Solana.Protocols.Clockwork
