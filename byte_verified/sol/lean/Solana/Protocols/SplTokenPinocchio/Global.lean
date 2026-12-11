/-
  Solana/Protocols/SplTokenPinocchio/Global.lean — Differential First-Principles Verification
  of SPL Token Classic (`program/src/processor.rs`) vs. Pinocchio `p-token` (`pinocchio/program/src/`).
  Program ID: `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SplTokenPinocchio
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples
def PTOKEN_FEATURES : FeatureSet := FeatureSet.v2
def PTOKEN_U64_MAX : Nat := 18446744073709551615
def MULTISIG_LEN : Nat := 355
def TOKEN_PROG_ID : Pubkey := 10
def TOKEN_2022_PROG_ID : Pubkey := 22
abbrev perr (n : Nat) : RuntimeError := .ProgramError n
private theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c]
    {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  split at h
  · cases h
  · rename_i hn; exact ⟨hn, h⟩
/-! ### Part 1: Verbatim State (`pinocchio/interface/src/state/*.rs`) -/
structure MultisigAcc where
  key : Pubkey
  ownerProg : Pubkey
  dataLen : Nat
  m : Nat
  n : Nat
  isInitialized : Bool
  isSigner : Bool
  signers : List Pubkey
  deriving DecidableEq, Repr
structure PTokenMint where
  supply : Nat
  decimals : Nat
  isInitialized : Bool
  mintAuthority : Option Pubkey
  freezeAuthority : Option Pubkey
  deriving DecidableEq, Repr
structure PTokenAccount where
  owner : Pubkey
  amount : Nat
  lamports : Nat
  rentReserve : Nat
  isNative : Bool
  frozen : Bool
  closed : Bool
  delegate : Option Pubkey
  delegatedAmt : Nat
  staleDelegateKey : Pubkey
  closeAuthority : Option Pubkey
  deriving DecidableEq, Repr
structure PTokenState where
  mint : PTokenMint
  accA : PTokenAccount
  accB : PTokenAccount
  extLamports : Nat
  isNativeSys : Bool
  deriving DecidableEq, Repr
/-! ### Part 2: Verbatim `validate_owner` (Classic vs. Pinocchio) -/
/-- Classic `Processor::validate_owner` (`program/src/processor.rs:989-1023`). -/
def validateOwnerClassic (expectedOwner : Pubkey) (ownerAcc : MultisigAcc)
    (providedSigners : List (Pubkey × Bool)) : RuntimeResult Unit :=
  if expectedOwner ≠ ownerAcc.key then .error (perr 4)
  else if ownerAcc.ownerProg = TOKEN_PROG_ID ∧ ownerAcc.dataLen = MULTISIG_LEN then
    if !ownerAcc.isInitialized then .error (perr 10)
    else
      let validCount := (providedSigners.filter fun p => p.2 && (ownerAcc.signers.take ownerAcc.n).contains p.1).length
      if validCount < ownerAcc.m then .error (perr 11) else .ok ()
  else if !ownerAcc.isSigner then .error (perr 11)
  else .ok ()
/-- Pinocchio `validate_owner` (`pinocchio/program/src/processor/mod.rs:109-152`). -/
def validateOwnerPinocchio (expectedOwner : Pubkey) (ownerAcc : MultisigAcc)
    (providedSigners : List (Pubkey × Bool)) : RuntimeResult Unit :=
  if expectedOwner ≠ ownerAcc.key then .error (perr 4)
  else if ownerAcc.dataLen = MULTISIG_LEN ∧
          (ownerAcc.ownerProg = TOKEN_PROG_ID ∨ ownerAcc.ownerProg = TOKEN_2022_PROG_ID) then
    if !ownerAcc.isInitialized then .error (perr 10)
    else
      let validCount := (providedSigners.filter fun p => p.2 && (ownerAcc.signers.take ownerAcc.n).contains p.1).length
      if validCount < ownerAcc.m then .error (perr 11) else .ok ()
  else if !ownerAcc.isSigner then .error (perr 11)
  else .ok ()
/-! ### Part 3: Verbatim Pinocchio Instructions -/
def applyTransfer (s : PTokenState) (amt : Nat) (newDel : Option Pubkey) (newDelAmt : Nat) : PTokenState :=
  { s with
    accA := { s.accA with
      amount := s.accA.amount - amt, delegate := newDel, delegatedAmt := newDelAmt,
      lamports := (if s.accA.isNative then s.accA.lamports - amt else s.accA.lamports) },
    accB := { s.accB with
      amount := s.accB.amount + amt,
      lamports := (if s.accA.isNative then s.accB.lamports + amt else s.accB.lamports) } }
/-- `process_transfer` (`shared/transfer.rs:15-192`). -/
def stepTransfer (s : PTokenState) (caller : Pubkey) (amt : Nat)
    (selfTransfer : Bool) (checkedDec : Option Nat) : RuntimeResult PTokenState :=
  if s.accA.closed ∨ (!selfTransfer ∧ s.accB.closed) then .error (perr 10)
  else if s.accA.frozen ∨ (!selfTransfer ∧ s.accB.frozen) then .error (perr 17)
  else if s.accA.amount < amt then .error (perr 1)
  else if (match checkedDec with | some d => d != s.mint.decimals | none => false) = true then .error (perr 18)
  else if s.accA.delegate = some caller then
    if s.accA.delegatedAmt < amt then .error (perr 1)
    else if selfTransfer then .ok s
    else let remDel := s.accA.delegatedAmt - amt
      .ok (applyTransfer s amt (if remDel = 0 then none else s.accA.delegate) remDel)
  else if caller ≠ s.accA.owner then .error (perr 4)
  else if selfTransfer then .ok s
  else .ok (applyTransfer s amt s.accA.delegate s.accA.delegatedAmt)
/-- `process_mint_to` (`shared/mint_to.rs:15-76`). -/
def stepMintTo (s : PTokenState) (caller : Pubkey) (amt : Nat) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if s.accA.frozen then .error (perr 17)
  else if s.accA.isNative then .error (perr 10) else if s.mint.mintAuthority ≠ some caller then .error (perr 4)
  else if s.mint.supply + amt > PTOKEN_U64_MAX then .error (perr 14)
  else .ok { s with mint := { s.mint with supply := s.mint.supply + amt }, accA := { s.accA with amount := s.accA.amount + amt } }
/-- `process_burn` (`shared/burn.rs:18-98`). -/
def stepBurn (s : PTokenState) (caller : Pubkey) (amt : Nat) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if s.accA.frozen then .error (perr 17)
  else if s.accA.isNative then .error (perr 10) else if s.accA.amount < amt then .error (perr 1)
  else if caller ≠ s.accA.owner then .error (perr 4)
  else .ok { s with mint := { s.mint with supply := s.mint.supply - amt }, accA := { s.accA with amount := s.accA.amount - amt } }
/-- `process_approve` (`shared/approve.rs:14-84`). -/
def stepApprove (s : PTokenState) (caller del : Pubkey) (amt : Nat) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if s.accA.frozen then .error (perr 17)
  else if caller ≠ s.accA.owner then .error (perr 4)
  else .ok { s with accA := { s.accA with delegate := some del, delegatedAmt := amt, staleDelegateKey := del } }
/-- Classic `process_revoke` (`program/src/processor.rs:395-420`). -/
def stepRevokeClassic (s : PTokenState) (caller : Pubkey) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if s.accA.frozen then .error (perr 17)
  else if caller ≠ s.accA.owner then .error (perr 4)
  else .ok { s with accA := { s.accA with delegate := none, delegatedAmt := 0, staleDelegateKey := 0 } }
/-- Pinocchio `process_revoke` (`revoke.rs:13-54`): owner OR delegate; leaves `staleDelegateKey` non-zero. -/
def stepRevokePinocchio (s : PTokenState) (caller : Pubkey) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if s.accA.frozen then .error (perr 17)
  else if s.accA.delegate = some caller ∨ caller = s.accA.owner then
    .ok { s with accA := { s.accA with delegate := none, delegatedAmt := 0 } }
  else .error (perr 4)
/-- `process_toggle_account_state` (`shared/toggle_account_state.rs:13-52`). -/
def stepToggleFreeze (s : PTokenState) (caller : Pubkey) (freeze : Bool) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if freeze = s.accA.frozen then .error (perr 16)
  else if s.accA.isNative then .error (perr 10) else if s.mint.freezeAuthority ≠ some caller then .error (perr 4)
  else .ok { s with accA := { s.accA with frozen := freeze } }
/-- `process_sync_native` (`sync_native.rs:16-49`). -/
def stepSyncNative (s : PTokenState) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if !s.accA.isNative then .error (perr 19)
  else if s.accA.lamports < s.accA.rentReserve then .error (perr 14)
  else .ok { s with accA := { s.accA with amount := s.accA.lamports - s.accA.rentReserve } }
def applyUnwrap (s : PTokenState) (amt : Nat) (selfUnwrap : Bool) (newDel : Option Pubkey) (newDelAmt : Nat) : PTokenState :=
  { s with
    accA := { s.accA with
      amount := s.accA.amount - amt, delegate := newDel, delegatedAmt := newDelAmt,
      lamports := (if selfUnwrap then s.accA.lamports else s.accA.lamports - amt) },
    extLamports := (if selfUnwrap then s.extLamports else s.extLamports + amt) }
/-- `process_unwrap_lamports` (`unwrap_lamports.rs:17-110`). -/
def stepUnwrapLamports (s : PTokenState) (caller : Pubkey) (maybeAmt : Option Nat) (selfUnwrap : Bool) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if !s.accA.isNative then .error (perr 19)
  else let amt := maybeAmt.getD s.accA.amount
    if s.accA.amount < amt then .error (perr 1)
    else if s.accA.delegate = some caller then
      if s.accA.delegatedAmt < amt then .error (perr 1)
      else let remDel := s.accA.delegatedAmt - amt
        .ok (applyUnwrap s amt selfUnwrap (if remDel = 0 then none else s.accA.delegate) remDel)
    else if caller ≠ s.accA.owner then .error (perr 4)
    else .ok (applyUnwrap s amt selfUnwrap s.accA.delegate s.accA.delegatedAmt)
/-- `process_withdraw_excess_lamports` (`withdraw_excess_lamports.rs:16-98`). -/
def stepWithdrawExcess (s : PTokenState) (caller : Pubkey) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if s.accA.isNative then .error (perr 10)
  else if caller ≠ s.accA.owner then .error (perr 4) else if s.accA.lamports < s.accA.rentReserve then .error (perr 0)
  else let excess := s.accA.lamports - s.accA.rentReserve
    .ok { s with accA := { s.accA with lamports := s.accA.lamports - excess }, extLamports := s.extLamports + excess }
/-- `process_close_account` (`close_account.rs:15-62`). -/
def stepCloseAccount (s : PTokenState) (caller : Pubkey) : RuntimeResult PTokenState :=
  if s.accA.closed then .error (perr 10) else if !s.accA.isNative ∧ s.accA.amount ≠ 0 then .error (perr 11)
  else if caller ≠ s.accA.closeAuthority.getD s.accA.owner then .error (perr 4)
  else .ok { s with accA := { s.accA with closed := true, lamports := 0, amount := 0 }, extLamports := s.extLamports + s.accA.lamports }
/-! ### Part 4: Differential Theorems (Classic vs. Pinocchio) -/
theorem diff_revoke_delegate_self_revoke :
    ∃ s0 s1 : PTokenState,
      stepRevokeClassic s0 5 = .error (perr 4) ∧
      stepRevokePinocchio s0 5 = .ok s1 ∧
      s1.accA.delegate = none ∧ s1.accA.delegatedAmt = 0 ∧ s1.accA.staleDelegateKey = 5 := by
  let s0 : PTokenState := {
    mint := { supply := 1000, decimals := 6, isInitialized := true, mintAuthority := some 99, freezeAuthority := none }
    accA := { owner := 1, amount := 1000, lamports := 2000, rentReserve := 2000, isNative := false,
              frozen := false, closed := false, delegate := some 5, delegatedAmt := 500, staleDelegateKey := 5, closeAuthority := none }
    accB := { owner := 2, amount := 0, lamports := 2000, rentReserve := 2000, isNative := false,
              frozen := false, closed := false, delegate := none, delegatedAmt := 0, staleDelegateKey := 0, closeAuthority := none }
    extLamports := 0, isNativeSys := false }
  refine ⟨s0, { s0 with accA := { s0.accA with delegate := none, delegatedAmt := 0 } }, ?_, ?_, rfl, rfl, rfl⟩
  · simp [stepRevokeClassic, s0]
  · simp [stepRevokePinocchio, s0]
theorem diff_unwrap_lamports_self_desync_recoverable :
    ∃ s0 s1 s2 : PTokenState,
      stepUnwrapLamports s0 1 (some 400) true = .ok s1 ∧
      s1.accA.amount = 600 ∧ s1.accA.lamports = s0.accA.lamports ∧
      stepSyncNative s1 = .ok s2 ∧
      s2.accA.amount = 1000 ∧ s2.accA.lamports = s0.accA.lamports := by
  let s0 : PTokenState := {
    mint := { supply := 0, decimals := 9, isInitialized := true, mintAuthority := none, freezeAuthority := none }
    accA := { owner := 1, amount := 1000, lamports := 3000, rentReserve := 2000, isNative := true,
              frozen := false, closed := false, delegate := none, delegatedAmt := 0, staleDelegateKey := 0, closeAuthority := none }
    accB := { owner := 2, amount := 0, lamports := 2000, rentReserve := 2000, isNative := true,
              frozen := false, closed := false, delegate := none, delegatedAmt := 0, staleDelegateKey := 0, closeAuthority := none }
    extLamports := 0, isNativeSys := true }
  refine ⟨s0, { s0 with accA := { s0.accA with amount := 600 } }, s0, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · simp [stepUnwrapLamports, applyUnwrap, s0]
  · simp [stepSyncNative, s0]
theorem diff_validate_owner_t22_355byte_zero_signer :
    ∃ acc : MultisigAcc,
      validateOwnerClassic acc.key acc [] = .error (perr 11) ∧
      validateOwnerPinocchio acc.key acc [] = .ok () := by
  let acc : MultisigAcc := {
    key := 77, ownerProg := TOKEN_2022_PROG_ID, dataLen := MULTISIG_LEN,
    m := 0, n := 12, isInitialized := true, isSigner := false, signers := [] }
  refine ⟨acc, ?_, ?_⟩
  · simp [validateOwnerClassic, acc, TOKEN_PROG_ID, TOKEN_2022_PROG_ID]
  · simp [validateOwnerPinocchio, acc, MULTISIG_LEN, TOKEN_2022_PROG_ID]
/-! ### Part 5: Global Inductive Invariant & Unchecked-Arithmetic Safety -/
def PTokenInv (s : PTokenState) : Prop :=
  s.accA.isNative = s.isNativeSys ∧ s.accB.isNative = s.isNativeSys ∧
  (s.isNativeSys = false → s.accA.amount + s.accB.amount = s.mint.supply ∧ s.mint.supply ≤ PTOKEN_U64_MAX) ∧
  (s.isNativeSys = true →
    s.accA.frozen = false ∧ s.accB.frozen = false ∧
    (s.accA.closed = false → s.accA.lamports ≥ s.accA.amount + s.accA.rentReserve) ∧
    (s.accB.closed = false → s.accB.lamports ≥ s.accB.amount + s.accB.rentReserve)) ∧
  s.accA.lamports + s.accB.lamports + s.extLamports ≤ PTOKEN_U64_MAX ∧
  (s.accA.closed = true → s.accA.lamports = 0 ∧ s.accA.amount = 0) ∧
  (s.accB.closed = true → s.accB.lamports = 0 ∧ s.accB.amount = 0)
theorem unchecked_arithmetic_safe (s : PTokenState) (amt : Nat) (hInv : PTokenInv s)
    (hOpenA : s.accA.closed = false) (hAmt : amt ≤ s.accA.amount) :
    (s.isNativeSys = false → s.accB.amount + amt ≤ PTOKEN_U64_MAX ∧ amt ≤ s.mint.supply) ∧
    (s.isNativeSys = true →
      amt ≤ s.accA.lamports ∧ s.accB.lamports + amt ≤ PTOKEN_U64_MAX ∧ s.extLamports + amt ≤ PTOKEN_U64_MAX) := by
  rcases hInv with ⟨_, _, hNonNat, hNat, hLamSum, _, _⟩
  exact ⟨fun hF => by obtain ⟨_, _⟩ := hNonNat hF; omega,
         fun hT => by obtain ⟨_, _, hA, _⟩ := hNat hT; have := hA hOpenA; omega⟩
/-! ### Part 6: Transition System & All 3 Universal First-Principles Laws -/
inductive PTokenAction where
  | transfer (caller : Pubkey) (amt : Nat) (selfT : Bool) (dec : Option Nat)
  | mintTo (caller : Pubkey) (amt : Nat)
  | burn (caller : Pubkey) (amt : Nat)
  | approve (caller del : Pubkey) (amt : Nat)
  | revoke (caller : Pubkey)
  | toggleFreeze (caller : Pubkey) (freeze : Bool)
  | syncNative
  | unwrap (caller : Pubkey) (maybeAmt : Option Nat) (selfU : Bool)
  | withdrawExcess (caller : Pubkey)
  | close (caller : Pubkey)
  deriving DecidableEq, Repr
def ptokenStep (s : PTokenState) (a : PTokenAction) : RuntimeResult PTokenState := match a with
  | .transfer c amt st dec => stepTransfer s c amt st dec | .mintTo c amt => stepMintTo s c amt
  | .burn c amt => stepBurn s c amt | .approve c d amt => stepApprove s c d amt
  | .revoke c => stepRevokePinocchio s c | .toggleFreeze c fr => stepToggleFreeze s c fr
  | .syncNative => stepSyncNative s | .unwrap c ma su => stepUnwrapLamports s c ma su
  | .withdrawExcess c => stepWithdrawExcess s c | .close c => stepCloseAccount s c
def ptokenPerm (a : PTokenAction) : Prop := match a with | .mintTo _ _ | .toggleFreeze _ _ => False | _ => True
def ptokenNetValue (_ : Pubkey) (s : PTokenState) : Nat :=
  (if s.isNativeSys then 0 else s.accA.amount + s.accB.amount) + s.accA.lamports + s.accB.lamports + s.extLamports
private theorem applyTransfer_inv (s : PTokenState) (amt : Nat) (nd : Option Pubkey) (nda : Nat)
    (hInv : PTokenInv s) (hOA : s.accA.closed = false) (hOB : s.accB.closed = false)
    (hAmt : ¬ s.accA.amount < amt) : PTokenInv (applyTransfer s amt nd nda) := by
  rcases hInv with ⟨hNatA, hNatB, hNonNat, hNat, hLamSum, _, _⟩
  refine ⟨hNatA, hNatB, ?_, ?_, ?_, fun h => by (simp [applyTransfer, hOA] at h),
          fun h => by (simp [applyTransfer, hOB] at h)⟩
  · intro hF; obtain ⟨_, _⟩ := hNonNat hF; simp only [applyTransfer]; omega
  · intro hT; simp only [applyTransfer] at hT; obtain ⟨hFA, hFB, hLA, hLB⟩ := hNat hT
    have := hLA hOA; have := hLB hOB
    simp only [applyTransfer, hNatA, hT, ↓reduceIte]
    exact ⟨hFA, hFB, fun _ => by omega, fun _ => by omega⟩
  · simp only [applyTransfer, hNatA]; cases hS : s.isNativeSys
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hLamSum
    · have := (hNat hS).2.2.1 hOA; simp only [↓reduceIte]; omega
private theorem applyUnwrap_inv (s : PTokenState) (amt : Nat) (su : Bool) (nd : Option Pubkey) (nda : Nat)
    (hInv : PTokenInv s) (hT : s.isNativeSys = true) (hOA : s.accA.closed = false)
    (hAmt : ¬ s.accA.amount < amt) : PTokenInv (applyUnwrap s amt su nd nda) := by
  rcases hInv with ⟨hNatA, hNatB, _, hNat, hLamSum, _, hClB⟩
  obtain ⟨hFA, hFB, hLA, hLB⟩ := hNat hT; have := hLA hOA
  refine ⟨hNatA, hNatB, fun hF => by (simp only [applyUnwrap] at hF; rw [hT] at hF; cases hF), ?_, ?_,
          fun h => by (simp [applyUnwrap, hOA] at h), hClB⟩
  · intro _; exact ⟨hFA, hFB, fun _ => by simp only [applyUnwrap]; cases su <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega, hLB⟩
  · simp only [applyUnwrap]; cases su <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
theorem ptokenStep_preserves_inv (s : PTokenState) (a : PTokenAction) (s' : PTokenState)
    (hInv : PTokenInv s) (hStep : ptokenStep s a = .ok s') : PTokenInv s' := by
  have hInv0 := hInv
  rcases hInv with ⟨hNatA, hNatB, hNonNat, hNat, hLamSum, hClA, hClB⟩
  cases a with
  | transfer c amt st dec =>
    simp only [ptokenStep, stepTransfer] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have hOA : s.accA.closed = false := by cases hC : s.accA.closed <;> simp_all
    by_cases hDel : s.accA.delegate = some c <;>
    ( simp only [hDel, ↓reduceIte] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        have hOB : s.accB.closed = false := by cases hC : s.accB.closed <;> simp_all
        exact applyTransfer_inv s amt _ _ hInv0 hOA hOB h3
      · simp only [↓reduceIte] at hStep; cases hStep; exact hInv0 )
  | mintTo c amt =>
    simp only [ptokenStep, stepMintTo] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h5, hStep⟩ := ite_err_eq_ok hStep; cases hStep
    exact ⟨hNatA, hNatB, fun hF => by obtain ⟨_, _⟩ := hNonNat hF; dsimp only; omega,
           fun hT => absurd (by rw [hNatA, hT]) h3, hLamSum, fun hCA => absurd hCA h1, hClB⟩
  | burn c amt =>
    simp only [ptokenStep, stepBurn] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h4, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep
    exact ⟨hNatA, hNatB, fun hF => by obtain ⟨_, _⟩ := hNonNat hF; dsimp only; omega,
           fun hT => absurd (by rw [hNatA, hT]) h3, hLamSum, fun hCA => absurd hCA h1, hClB⟩
  | approve c d amt =>
    simp only [ptokenStep, stepApprove] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep; exact hInv0
  | revoke c =>
    simp only [ptokenStep, stepRevokePinocchio] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    split at hStep <;> cases hStep; exact hInv0
  | toggleFreeze c fr =>
    simp only [ptokenStep, stepToggleFreeze] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases hStep; exact ⟨hNatA, hNatB, hNonNat, fun hT => absurd (by rw [hNatA, hT]) h3, hLamSum, hClA, hClB⟩
  | syncNative =>
    simp only [ptokenStep, stepSyncNative] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h2, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep; cases hStep
    refine ⟨hNatA, hNatB, fun hF => absurd (by dsimp only at hF; simp [hNatA, hF]) h2, ?_, hLamSum, fun hCA => absurd hCA h1, hClB⟩
    intro hT; obtain ⟨hFA, hFB, _, hLB⟩ := hNat hT; exact ⟨hFA, hFB, fun _ => by dsimp only; omega, hLB⟩
  | unwrap c ma su =>
    simp only [ptokenStep, stepUnwrapLamports] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h2, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep
    have hT : s.isNativeSys = true := by cases hS : s.isNativeSys <;> simp_all
    have hOA : s.accA.closed = false := by cases hC : s.accA.closed <;> simp_all
    by_cases hDel : s.accA.delegate = some c <;>
    ( simp only [hDel, ↓reduceIte] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep
      exact applyUnwrap_inv s _ su _ _ hInv0 hT hOA h3 )
  | withdrawExcess c =>
    simp only [ptokenStep, stepWithdrawExcess] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h2, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h4, hStep⟩ := ite_err_eq_ok hStep; cases hStep
    exact ⟨hNatA, hNatB, hNonNat, fun hT => absurd (by rw [hNatA, hT]) h2, by dsimp only; omega, fun hCA => absurd hCA h1, hClB⟩
  | close c =>
    simp only [ptokenStep, stepCloseAccount] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h2, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep
    refine ⟨hNatA, hNatB, ?_, ?_, by dsimp only; omega, fun _ => ⟨rfl, rfl⟩, hClB⟩
    · intro hF; dsimp only at hF
      have hZ : s.accA.amount = 0 := if hEq : s.accA.amount = 0 then hEq else absurd ⟨by simp [hNatA, hF], hEq⟩ h2
      obtain ⟨_, _⟩ := hNonNat hF; dsimp only; omega
    · intro hT; dsimp only at hT; obtain ⟨hFA, hFB, _, hLB⟩ := hNat hT
      exact ⟨hFA, hFB, fun h => by (dsimp only at h; cases h), hLB⟩
def ptokenEco : DeFiEcosystem PTokenState PTokenAction := {
  sys := { init := PTokenInv, step := ptokenStep }, isPermissionless := ptokenPerm, netValue := ptokenNetValue
  vaultBal := fun s _ => if s.isNativeSys then s.accA.lamports else s.mint.supply
  vaultLiabilities := fun s _ =>
    if s.isNativeSys then s.accA.amount + (if s.accA.closed then 0 else s.accA.rentReserve) else s.accA.amount + s.accB.amount
  maturedClaim := fun u _ s =>
    if s.accA.owner = u ∧ s.accA.closed = false ∧ s.accA.frozen = false ∧ s.accB.closed = false ∧ s.accB.frozen = false
    then s.accA.amount else 0
  receivedValue := fun u s s' => if s.accA.owner = u then s'.accB.amount - s.accB.amount else 0
}
/-- **Law I (`NoRiskFreeExtraction`)**: No permissionless action sequence increases total system value. -/
theorem ptoken_noRiskFreeExtraction (attacker : Pubkey) : NoRiskFreeExtraction ptokenEco attacker := by
  apply noRiskFreeExtraction_of_step ptokenEco PTokenInv attacker
    (inductive_invariant _ PTokenInv (fun _ h => h) ptokenStep_preserves_inv) ptokenStep_preserves_inv
  intro s a s' ⟨hNatA, _, _, hNat, _, _, _⟩ hPerm hStep
  cases a with
  | mintTo _ _ | toggleFreeze _ _ => exact False.elim hPerm
  | transfer c amt st dec =>
    simp only [ptokenEco, ptokenStep, stepTransfer] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    by_cases hDel : s.accA.delegate = some c <;>
    ( simp only [hDel, ↓reduceIte] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        simp only [ptokenEco, ptokenNetValue, applyTransfer, hNatA]; cases hS : s.isNativeSys
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have hOA : s.accA.closed = false := by cases hC : s.accA.closed <;> simp_all
          have := (hNat hS).2.2.1 hOA; simp only [↓reduceIte]; omega
      · simp only [↓reduceIte] at hStep; cases hStep; exact Nat.le_refl _ )
  | burn c amt =>
    simp only [ptokenEco, ptokenStep, stepBurn] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep; simp only [ptokenEco, ptokenNetValue]; split <;> omega
  | approve c d amt =>
    simp only [ptokenEco, ptokenStep, stepApprove] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep; exact Nat.le_refl _
  | revoke c =>
    simp only [ptokenEco, ptokenStep, stepRevokePinocchio] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    split at hStep <;> cases hStep; exact Nat.le_refl _
  | syncNative =>
    simp only [ptokenEco, ptokenStep, stepSyncNative] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h2, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep
    have hT : s.isNativeSys = true := by cases hS : s.isNativeSys <;> simp_all
    simp only [ptokenEco, ptokenNetValue, hT, ↓reduceIte]; exact Nat.le_refl _
  | unwrap c ma su =>
    simp only [ptokenEco, ptokenStep, stepUnwrapLamports] at hStep
    obtain ⟨h1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h2, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨h3, hStep⟩ := ite_err_eq_ok hStep
    have hT : s.isNativeSys = true := by cases hS : s.isNativeSys <;> simp_all
    have hOA : s.accA.closed = false := by cases hC : s.accA.closed <;> simp_all
    have hLaA := (hNat hT).2.2.1 hOA
    by_cases hDel : s.accA.delegate = some c <;>
    ( simp only [hDel, ↓reduceIte] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep
      simp only [ptokenEco, ptokenNetValue, applyUnwrap, hT, ↓reduceIte]; cases su <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega )
  | withdrawExcess c =>
    simp only [ptokenEco, ptokenStep, stepWithdrawExcess] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨h4, hStep⟩ := ite_err_eq_ok hStep; cases hStep
    simp only [ptokenEco, ptokenNetValue]; split <;> omega
  | close c =>
    simp only [ptokenEco, ptokenStep, stepCloseAccount] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases hStep; simp only [ptokenEco, ptokenNetValue]; split <;> omega
/-- **Law II (`GlobalVaultSolvency`)**: Native lamports cover `amount + rentReserve`; non-native supply covers all balances. -/
theorem ptoken_globalVaultSolvency : GlobalVaultSolvency ptokenEco := by
  apply globalVaultSolvency_of_inv ptokenEco PTokenInv (fun _ h => h) ptokenStep_preserves_inv
  intro s _ ⟨_, _, hNonNat, hNat, _, hClA, _⟩
  simp only [ptokenEco]; cases hS : s.isNativeSys
  · simp only [Bool.false_eq_true, ↓reduceIte]; have := (hNonNat hS).1; omega
  · simp only [↓reduceIte]; cases hC : s.accA.closed
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := (hNat hS).2.2.1 hC; omega
    · simp only [↓reduceIte]; have := hClA hC; omega
def PTokenUnpaused (s : PTokenState) : Prop := s.accA.delegate ≠ some s.accA.owner
/-- **Law III (`VaultLiveness`)**: Every open, unfrozen, non-self-delegated owner can transfer out `accA.amount`. -/
theorem ptoken_vaultLiveness : VaultLiveness ptokenEco PTokenUnpaused := by
  apply vaultLiveness_of_inv ptokenEco PTokenInv PTokenUnpaused (fun _ h => h) ptokenStep_preserves_inv
  intro s u _ _ hUnp hPos
  unfold PTokenUnpaused at hUnp
  simp only [ptokenEco] at hPos
  split at hPos
  · rename_i hCond; obtain ⟨hOwn, hClA, hFzA, hClB, hFzB⟩ := hCond; subst hOwn
    refine ⟨.transfer s.accA.owner s.accA.amount false none,
            applyTransfer s s.accA.amount s.accA.delegate s.accA.delegatedAmt, trivial, ?_, ?_⟩
    · simp [ptokenEco, ptokenStep, stepTransfer, hClA, hClB, hFzA, hFzB, hUnp]
    · simp only [ptokenEco, applyTransfer, hClA, hClB, hFzA, hFzB, and_self, ↓reduceIte]; omega
  · omega
end Solana.Protocols.SplTokenPinocchio
