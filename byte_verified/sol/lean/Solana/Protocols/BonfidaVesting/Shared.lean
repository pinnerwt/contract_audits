/-
  Solana/Protocols/BonfidaVesting/Shared.lean — Shared State, Schedule Math,
  1:1 Verbatim `stepVesting` & Hardened `stepVestingHardened` for Bonfida Token Vesting
  (`token-vesting` / `VestingbGKPFXCWuBvfkegQfZyiNwAJb9Ss623VQ5DA`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.BonfidaVesting

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-! ### 1. Program IDs, Constants & State (`state.rs`) -/

def VESTING_PROGRAM_ID        : Pubkey := 200  -- VestingbGKPFXCWuBvfkegQfZyiNwAJb9Ss623VQ5DA
def SPL_TOKEN_PROGRAM_ID      : Pubkey := 201  -- TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA
def SPL_TOKEN_2022_PROGRAM_ID : Pubkey := 202  -- TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
def U64_MAX                   : Nat    := 18446744073709551615
def vestingPda (seed : Nat)   : Pubkey := 1000 + seed -- off-curve PDA (`≥ 1000`); wallets `< 1000`

structure Schedule where
  releaseTime : Nat
  amount      : Nat
  deriving DecidableEq, Repr, Inhabited

structure VestingAccount where
  allocated   : Bool := false
  numSlots    : Nat  := 0
  initialized : Bool := false
  destination : Pubkey := 0
  mint        : Pubkey := 0
  schedules   : List Schedule := []
  deriving DecidableEq, Repr, Inhabited

structure TokenAccount where
  programOwner : Pubkey := 0
  initialized  : Bool   := false
  mint         : Pubkey := 0
  owner        : Pubkey := 0
  amount       : Nat    := 0
  hasDelegate  : Bool   := false
  hasCloseAuth : Bool   := false
  deriving DecidableEq, Repr, Inhabited

structure VestingWorld where
  vestings : Pubkey → VestingAccount
  tokens   : Pubkey → TokenAccount
  vaultOf  : Pubkey → Pubkey
  pdas     : List Pubkey
  clock    : Nat

@[inline] def VestingWorld.setVesting (s : VestingWorld) (pk : Pubkey) (v : VestingAccount) : VestingWorld :=
  { s with vestings := fun k => if k = pk then v else s.vestings k }

@[inline] def VestingWorld.setToken (s : VestingWorld) (pk : Pubkey) (t : TokenAccount) : VestingWorld :=
  { s with tokens := fun k => if k = pk then t else s.tokens k }

/-! ### 2. Schedule Math (`processor.rs:145-157, 230-235, 262-265`) -/

def sumSchedules : List Schedule → Nat
  | [] => 0
  | h :: t => h.amount + sumSchedules t

def checkedSumAux (acc : Nat) : List Schedule → Option Nat
  | [] => some acc
  | h :: t => if acc + h.amount > U64_MAX then none else checkedSumAux (acc + h.amount) t

def checkedSumSchedules (ss : List Schedule) : Option Nat := checkedSumAux 0 ss

def maturedAmount (now : Nat) : List Schedule → Nat
  | [] => 0
  | h :: t => (if now ≥ h.releaseTime then h.amount else 0) + maturedAmount now t

def zeroMatured (now : Nat) : List Schedule → List Schedule
  | [] => []
  | h :: t => { h with amount := if now ≥ h.releaseTime then 0 else h.amount } :: zeroMatured now t

theorem checkedSumAux_eq_some {acc : Nat} {ss : List Schedule} {n : Nat}
    (hAcc : acc ≤ U64_MAX) (h : checkedSumAux acc ss = some n) : n = acc + sumSchedules ss ∧ n ≤ U64_MAX := by
  induction ss generalizing acc with
  | nil => simp [checkedSumAux] at h; subst h; exact ⟨rfl, hAcc⟩
  | cons hd tl ih =>
      simp only [checkedSumAux] at h; split at h
      · cases h
      · rename_i hle; have ⟨heq, hmax⟩ := ih (by omega) h; simp only [sumSchedules]; omega

theorem checkedSumSchedules_eq_some {ss : List Schedule} {n : Nat}
    (h : checkedSumSchedules ss = some n) : n = sumSchedules ss ∧ n ≤ U64_MAX := by
  have ⟨heq, hmax⟩ := checkedSumAux_eq_some (Nat.zero_le _) h; omega

theorem sumSchedules_zeroMatured_add (now : Nat) (ss : List Schedule) :
    sumSchedules (zeroMatured now ss) + maturedAmount now ss = sumSchedules ss := by
  induction ss with
  | nil => rfl
  | cons hd tl ih => simp only [zeroMatured, sumSchedules, maturedAmount]; split <;> omega

theorem maturedAmount_le_sumSchedules (now : Nat) (ss : List Schedule) :
    maturedAmount now ss ≤ sumSchedules ss := by
  have h := sumSchedules_zeroMatured_add now ss; omega

def sumScheduledFor (f : Pubkey → VestingAccount) (dst : Pubkey) : List Pubkey → Nat
  | [] => 0
  | k :: ks => (if (f k).initialized ∧ (f k).destination = dst then sumSchedules (f k).schedules else 0) + sumScheduledFor f dst ks

theorem sumScheduledFor_congr {f g : Pubkey → VestingAccount} {dst : Pubkey} {ks : List Pubkey}
    (h : ∀ k ∈ ks, f k = g k) : sumScheduledFor f dst ks = sumScheduledFor g dst ks := by
  induction ks with
  | nil => rfl
  | cons x xs ih => simp only [sumScheduledFor, h x (List.mem_cons_self ..)]; rw [ih (fun k hk => h k (List.mem_cons_of_mem x hk))]

theorem sumScheduledFor_update {f : Pubkey → VestingAccount} {dst pk : Pubkey}
    {v : VestingAccount} {ks : List Pubkey} (hNodup : ks.Nodup) (hMem : pk ∈ ks) :
    let oldVal := if (f pk).initialized ∧ (f pk).destination = dst then sumSchedules (f pk).schedules else 0
    let newVal := if v.initialized ∧ v.destination = dst then sumSchedules v.schedules else 0
    sumScheduledFor (fun k => if k = pk then v else f k) dst ks + oldVal =
      sumScheduledFor f dst ks + newVal := by
  induction ks with
  | nil => cases hMem
  | cons x xs ih =>
      have ⟨hNotMem, hNd⟩ := List.nodup_cons.mp hNodup
      by_cases hx : x = pk
      · subst hx
        have hEq := sumScheduledFor_congr (f := fun k => if k = x then v else f k) (g := f) (dst := dst)
          (ks := xs) (fun k hk => by simp [show k ≠ x from fun he => hNotMem (he ▸ hk)])
        simp only [sumScheduledFor, ↓reduceIte, hEq]; omega
      · have hMem' : pk ∈ xs := by cases hMem with | head => exact absurd rfl hx | tail _ h => exact h
        have hRec := ih hNd hMem'; simp only [sumScheduledFor, hx, ↓reduceIte]; omega

/-! ### 3. Actions, SPL Transfer CPI, Verbatim `stepVesting` & Hardened `stepVestingHardened` -/

inductive VestingAction where
  | init (seed numSchedules : Nat)
  | create (seed : Nat) (splTokenProg vestingPk vestingTokenPk srcOwner srcTokenPk dstTokenPk mint : Pubkey)
      (schedules : List Schedule) (signers : List Pubkey)
  | unlock (seed : Nat) (splTokenProg vestingPk vestingTokenPk dstTokenPk : Pubkey)
  | changeDestination (seed : Nat) (vestingPk curDstPk curDstOwner newDstPk : Pubkey) (signers : List Pubkey)
  | advanceClock (dt : Nat)
  deriving DecidableEq, Repr

def splTransfer (progId srcPk dstPk authPk : Pubkey) (amt : Nat) (s : VestingWorld) : RuntimeResult VestingWorld :=
  let src := s.tokens srcPk; let dst := s.tokens dstPk
  if src.programOwner ≠ progId ∨ dst.programOwner ≠ progId then .error (.ProgramError 100)
  else if !src.initialized ∨ !dst.initialized then .error (.ProgramError 101)
  else if src.mint ≠ dst.mint then .error (.ProgramError 102)
  else if src.owner ≠ authPk then .error (.ProgramError 103)
  else if src.amount < amt then .error (.ProgramError 104)
  else if srcPk = dstPk then .ok s
  else .ok ((s.setToken srcPk { src with amount := src.amount - amt }).setToken dstPk { dst with amount := dst.amount + amt })

/-- **1:1 Verbatim `token-vesting` transition function** (`processor.rs:28-318`).
    Reproduces **BV-1** (`process_create` omits `spl_token_account == spl_token::id()` & token owner checks)
    and **BV-2** (`process_change_destination` omits `curDst.owner == spl_token::id()` & `newDstPk` checks). -/
def stepVesting (s : VestingWorld) (act : VestingAction) : RuntimeResult VestingWorld :=
  match act with
  | .init seed numSchedules =>
      let pk := vestingPda seed
      if (s.vestings pk).allocated then .error (.ProgramError 1)
      else .ok { (s.setVesting pk { allocated := true, numSlots := numSchedules }) with pdas := pk :: s.pdas }
  | .create seed splTokenProg vestingPk vestingTokenPk srcOwner srcTokenPk dstTokenPk mint schedules signers =>
      let expectedPk := vestingPda seed; let v := s.vestings vestingPk
      let vt := s.tokens vestingTokenPk; let src := s.tokens srcTokenPk
      if expectedPk ≠ vestingPk then .error (.ProgramError 2)
      else if !signers.contains srcOwner then .error (.MissingRequiredSignature srcOwner)
      else if !v.allocated ∨ v.initialized then .error (.ProgramError 3)
      else if !vt.initialized ∨ vt.owner ≠ expectedPk ∨ vt.hasDelegate ∨ vt.hasCloseAuth then .error (.ProgramError 5)
      else if v.numSlots ≠ schedules.length then .error (.ProgramError 8)
      else match checkedSumSchedules schedules with
        | none => .error (.ProgramError 9)
        | some total =>
            if !src.initialized ∨ src.amount < total then .error (.ProgramError 10)
            else
              let s1 := s.setVesting vestingPk { v with initialized := true, destination := dstTokenPk, mint := mint, schedules := schedules }
              if splTokenProg = SPL_TOKEN_PROGRAM_ID ∨ splTokenProg = SPL_TOKEN_2022_PROGRAM_ID then
                splTransfer splTokenProg srcTokenPk vestingTokenPk srcOwner total s1
              else .ok s1
  | .unlock seed splTokenProg vestingPk vestingTokenPk dstTokenPk =>
      let expectedPk := vestingPda seed; let v := s.vestings vestingPk; let vt := s.tokens vestingTokenPk
      if expectedPk ≠ vestingPk then .error (.ProgramError 20)
      else if splTokenProg ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 21)
      else if !v.initialized ∨ v.destination ≠ dstTokenPk then .error (.ProgramError 22)
      else if !vt.initialized ∨ vt.owner ≠ expectedPk then .error (.ProgramError 24)
      else
        let amt := maturedAmount s.clock v.schedules
        if amt = 0 then .error (.ProgramError 26)
        else match splTransfer SPL_TOKEN_PROGRAM_ID vestingTokenPk dstTokenPk expectedPk amt s with
          | .error e => .error e
          | .ok s1 => .ok (s1.setVesting vestingPk { v with schedules := zeroMatured s.clock v.schedules })
  | .changeDestination seed vestingPk curDstPk curDstOwner newDstPk signers =>
      let expectedPk := vestingPda seed; let v := s.vestings vestingPk; let cur := s.tokens curDstPk
      if expectedPk ≠ vestingPk then .error (.ProgramError 30)
      else if !v.initialized ∨ v.destination ≠ curDstPk then .error (.ProgramError 31)
      else if !signers.contains curDstOwner then .error (.MissingRequiredSignature curDstOwner)
      else if !cur.initialized ∨ cur.owner ≠ curDstOwner then .error (.ProgramError 33)
      else .ok (s.setVesting vestingPk { v with destination := newDstPk })
  | .advanceClock dt => .ok { s with clock := s.clock + dt }

/-- Minimal patch fixing BV-1 and BV-2: enforces `splTokenProg = SPL_TOKEN_PROGRAM_ID`,
    valid SPL token accounts, off-curve signer separation (`srcOwner < 1000`), and mint/vault checks. -/
def stepVestingHardened (s : VestingWorld) (act : VestingAction) : RuntimeResult VestingWorld :=
  match act with
  | .init seed numSchedules =>
      let pk := vestingPda seed
      if (s.vestings pk).allocated then .error (.ProgramError 1)
      else .ok { (s.setVesting pk { allocated := true, numSlots := numSchedules }) with pdas := pk :: s.pdas }
  | .create seed splTokenProg vestingPk vestingTokenPk srcOwner srcTokenPk dstTokenPk mint schedules signers =>
      let expectedPk := vestingPda seed; let v := s.vestings vestingPk
      let vt := s.tokens vestingTokenPk; let dst := s.tokens dstTokenPk
      if expectedPk ≠ vestingPk then .error (.ProgramError 2)
      else if splTokenProg ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 21)
      else if vestingTokenPk ≠ s.vaultOf vestingPk then .error (.ProgramError 27)
      else if !signers.contains srcOwner then .error (.MissingRequiredSignature srcOwner)
      else if srcOwner ≥ 1000 then .error (.ProgramError 29)
      else if !v.allocated then .error (.ProgramError 3)
      else if v.initialized then .error (.ProgramError 4)
      else if v.numSlots ≠ schedules.length then .error (.ProgramError 8)
      else if vt.programOwner ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 5)
      else if !vt.initialized then .error (.ProgramError 5)
      else if vt.owner ≠ expectedPk then .error (.ProgramError 6)
      else if vt.mint ≠ mint then .error (.ProgramError 6)
      else if vt.hasDelegate ∨ vt.hasCloseAuth then .error (.ProgramError 7)
      else if dst.programOwner ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 28)
      else if !dst.initialized then .error (.ProgramError 28)
      else if dst.mint ≠ mint then .error (.ProgramError 28)
      else if dstTokenPk = vestingTokenPk then .error (.ProgramError 28)
      else match checkedSumSchedules schedules with
        | none => .error (.ProgramError 9)
        | some total =>
            let s1 := s.setVesting vestingPk { v with initialized := true, destination := dstTokenPk, mint := mint, schedules := schedules }
            splTransfer SPL_TOKEN_PROGRAM_ID srcTokenPk vestingTokenPk srcOwner total s1
  | .unlock seed splTokenProg vestingPk vestingTokenPk dstTokenPk =>
      let expectedPk := vestingPda seed; let v := s.vestings vestingPk; let vt := s.tokens vestingTokenPk
      if expectedPk ≠ vestingPk then .error (.ProgramError 20)
      else if splTokenProg ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 21)
      else if vestingTokenPk ≠ s.vaultOf vestingPk then .error (.ProgramError 27)
      else if !v.initialized then .error (.ProgramError 22)
      else if v.destination ≠ dstTokenPk then .error (.ProgramError 23)
      else if vt.programOwner ≠ SPL_TOKEN_PROGRAM_ID ∨ !vt.initialized ∨ vt.owner ≠ expectedPk then .error (.ProgramError 24)
      else
        let amt := maturedAmount s.clock v.schedules
        if amt = 0 then .error (.ProgramError 26)
        else match splTransfer SPL_TOKEN_PROGRAM_ID vestingTokenPk dstTokenPk expectedPk amt s with
          | .error e => .error e
          | .ok s1 => .ok (s1.setVesting vestingPk { v with schedules := zeroMatured s.clock v.schedules })
  | .changeDestination seed vestingPk curDstPk curDstOwner newDstPk signers =>
      let expectedPk := vestingPda seed; let v := s.vestings vestingPk
      let cur := s.tokens curDstPk; let nxt := s.tokens newDstPk
      if expectedPk ≠ vestingPk then .error (.ProgramError 30)
      else if !v.initialized then .error (.ProgramError 31)
      else if v.destination ≠ curDstPk then .error (.ProgramError 32)
      else if !signers.contains curDstOwner then .error (.MissingRequiredSignature curDstOwner)
      else if cur.programOwner ≠ SPL_TOKEN_PROGRAM_ID ∨ !cur.initialized then .error (.ProgramError 33)
      else if cur.owner ≠ curDstOwner then .error (.ProgramError 34)
      else if nxt.programOwner ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 35)
      else if !nxt.initialized then .error (.ProgramError 35)
      else if nxt.mint ≠ v.mint then .error (.ProgramError 35)
      else if newDstPk = s.vaultOf vestingPk then .error (.ProgramError 35)
      else .ok (s.setVesting vestingPk { v with destination := newDstPk })
  | .advanceClock dt => .ok { s with clock := s.clock + dt }

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem splTransfer_spec {progId srcPk dstPk authPk : Pubkey} {amt : Nat} {s s' : VestingWorld}
    (hNe : srcPk ≠ dstPk) (hOk : splTransfer progId srcPk dstPk authPk amt s = .ok s') :
    (s.tokens srcPk).owner = authPk ∧ (s.tokens srcPk).amount ≥ amt ∧
    s'.vestings = s.vestings ∧ s'.vaultOf = s.vaultOf ∧ s'.pdas = s.pdas ∧ s'.clock = s.clock ∧
    (∀ k, (s'.tokens k).programOwner = (s.tokens k).programOwner ∧ (s'.tokens k).initialized = (s.tokens k).initialized ∧
          (s'.tokens k).mint = (s.tokens k).mint ∧ (s'.tokens k).owner = (s.tokens k).owner) ∧
    (s'.tokens srcPk).amount = (s.tokens srcPk).amount - amt ∧
    (s'.tokens dstPk).amount = (s.tokens dstPk).amount + amt ∧
    (∀ k, k ≠ srcPk → k ≠ dstPk → (s'.tokens k).amount = (s.tokens k).amount) := by
  unfold splTransfer at hOk; dsimp only at hOk
  have h1 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have h2 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have h3 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have h4 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have h5 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  simp only [hNe, ↓reduceIte] at hOk; injection hOk with hs'; subst hs'
  refine ⟨Decidable.not_not.mp h4, by omega, rfl, rfl, rfl, rfl, fun k => ?_, by simp [VestingWorld.setToken, hNe], by simp [VestingWorld.setToken], fun k ha hb => by simp [VestingWorld.setToken, ha, hb]⟩
  by_cases ha : k = dstPk
  · subst ha; simp [VestingWorld.setToken]
  · by_cases hb : k = srcPk
    · subst hb; simp [VestingWorld.setToken, ha]
    · simp [VestingWorld.setToken, ha, hb]

end Solana.Protocols.BonfidaVesting
