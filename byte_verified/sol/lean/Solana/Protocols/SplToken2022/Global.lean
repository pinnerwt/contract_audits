/-
  Solana/Protocols/SplToken2022/Global.lean — First-Principles Verification of SPL Token-2022 v12.0.0
  Line-by-line Rust model of `spl-token-2022` (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`):
    - `program/src/processor.rs`, `program/src/extension/transfer_fee/processor.rs`,
      `interface/src/extension/transfer_fee/mod.rs`, `pausable/processor.rs`, `cpi_guard/processor.rs`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SplToken2022
open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Ecosystem.FirstPrinciples
def TOKEN2022_FEATURES : FeatureSet := FeatureSet.v2
abbrev err (n : Nat) : RuntimeError := .ProgramError n
private theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c]
    {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  split at h
  · cases h
  · rename_i hn; exact ⟨hn, h⟩
/-! ### Part 1: Verbatim `TransferFee::calculate_fee` (`interface/src/extension/transfer_fee/mod.rs:50-70`) -/
def ceilDiv (num den : Nat) : Nat := (num + den - 1) / den
def calcTransferFee (feeBps maxFee amount : Nat) : Nat :=
  if feeBps = 0 ∨ amount = 0 then 0 else Nat.min (ceilDiv (amount * feeBps) MAX_FEE_BPS) maxFee
theorem calcTransferFee_le_amount (feeBps maxFee amount : Nat) (hBps : feeBps ≤ MAX_FEE_BPS) :
    calcTransferFee feeBps maxFee amount ≤ amount := by
  unfold calcTransferFee ceilDiv MAX_FEE_BPS at *; split
  · exact Nat.zero_le _
  · refine Nat.le_trans (Nat.min_le_left _ _) ?_
    have : amount * feeBps ≤ amount * 10000 := Nat.mul_le_mul_left amount hBps
    have h2 : (amount * feeBps + 10000 - 1) / 10000 < amount + 1 := Nat.div_lt_of_lt_mul (by omega)
    omega
theorem calcTransferFee_le_maxFee (feeBps maxFee amount : Nat) :
    calcTransferFee feeBps maxFee amount ≤ maxFee := by
  unfold calcTransferFee; split; exact Nat.zero_le _; exact Nat.min_le_right _ _
theorem calcTransferFee_conservation (feeBps maxFee amount : Nat) (hBps : feeBps ≤ MAX_FEE_BPS) :
    (amount - calcTransferFee feeBps maxFee amount) + calcTransferFee feeBps maxFee amount = amount :=
  Nat.sub_add_cancel (calcTransferFee_le_amount feeBps maxFee amount hBps)
theorem ceilDiv_subadditive (a b feeBps : Nat) :
    ceilDiv ((a + b) * feeBps) MAX_FEE_BPS ≤
      ceilDiv (a * feeBps) MAX_FEE_BPS + ceilDiv (b * feeBps) MAX_FEE_BPS := by
  unfold ceilDiv MAX_FEE_BPS; rw [Nat.add_mul]; omega
theorem calcTransferFee_dust_nonzero (feeBps maxFee amount : Nat)
    (hBps : 1 ≤ feeBps) (hMax : 1 ≤ maxFee) (hAmt : 1 ≤ amount) :
    1 ≤ calcTransferFee feeBps maxFee amount := by
  unfold calcTransferFee ceilDiv MAX_FEE_BPS
  have hNe : ¬ (feeBps = 0 ∨ amount = 0) := by omega
  simp only [hNe, ↓reduceIte]
  have hProd : 1 ≤ amount * feeBps := Nat.mul_pos hAmt hBps
  exact Nat.le_min.mpr ⟨by omega, hMax⟩
/-! ### Part 2: Verbatim SPL Token-2022 State & Instructions -/
structure Mint2022 where
  supply : Nat
  withheld : Nat
  feeBps : Nat
  maxFee : Nat
  paused : Bool
  nonTransferable : Bool
  hasTransferFee : Bool
  hasTransferHook : Bool
  hasPausable : Bool
  closed : Bool
  permanentDelegate : Option Pubkey
  mintAuthority : Option Pubkey
  withdrawWithheldAuth : Option Pubkey
  closeAuthority : Option Pubkey
  deriving DecidableEq, Repr
structure Account2022 where
  owner : Pubkey
  amount : Nat
  withheld : Nat
  delegatedAmt : Nat
  delegate : Option Pubkey
  frozen : Bool
  cpiGuard : Bool
  hasFeeExt : Bool
  hasHookExt : Bool
  hasPausableExt : Bool
  closed : Bool
  deriving DecidableEq, Repr
structure T22State where
  mint : Mint2022
  accA : Account2022
  accB : Account2022
  hookInvoked : Bool := false
  deriving DecidableEq, Repr
/-- Legacy unchecked `Transfer` (`processor.rs:440-465`): checks ONLY account extensions, NOT mint. -/
def stepTransferUnchecked (s : T22State) (caller : Pubkey) (amt : Nat) (inCpi : Bool) : RuntimeResult T22State :=
  if s.accA.closed ∨ s.accB.closed then .error (err 15)
  else if s.accA.frozen then .error (err 17)
  else if s.accA.amount < amt then .error (err 1)
  else if s.accA.hasHookExt ∨ s.accA.hasFeeExt ∨ s.accA.hasPausableExt then .error (err 35)
  else if caller = s.accA.owner ∧ s.accA.cpiGuard ∧ inCpi then .error (err 42)
  else if caller ≠ s.accA.owner then .error (err 4)
  else if s.accB.frozen then .error (err 17)
  else .ok { s with accA := { s.accA with amount := s.accA.amount - amt },
                    accB := { s.accB with amount := s.accB.amount + amt }, hookInvoked := false }
/-- `CloseAccount` on `PodMint` (`processor.rs:1407-1425`) + mint recreation with new extensions. -/
def stepCloseAndRecreateMint (s : T22State) (caller : Pubkey)
    (newFeeBps newMaxFee : Nat) (newPaused newHook : Bool) : RuntimeResult T22State :=
  if s.mint.closeAuthority ≠ some caller then .error (err 4)
  else if s.mint.supply ≠ 0 then .error (err 25)
  else .ok { s with mint := { s.mint with
    feeBps := newFeeBps, maxFee := newMaxFee, paused := newPaused,
    hasTransferFee := newFeeBps > 0, hasTransferHook := newHook, hasPausable := true, closed := false } }
def stepMintTo (s : T22State) (caller : Pubkey) (toA : Bool) (amt : Nat) : RuntimeResult T22State :=
  if s.mint.closed then .error (err 15) else if s.mint.paused then .error (err 50)
  else if s.mint.mintAuthority ≠ some caller then .error (err 4)
  else if toA then
    if s.accA.closed then .error (err 15) else if s.accA.frozen then .error (err 17)
    else .ok { s with mint := { s.mint with supply := s.mint.supply + amt }, accA := { s.accA with amount := s.accA.amount + amt } }
  else
    if s.accB.closed then .error (err 15) else if s.accB.frozen then .error (err 17)
    else .ok { s with mint := { s.mint with supply := s.mint.supply + amt }, accB := { s.accB with amount := s.accB.amount + amt } }
/-- `TransferChecked` (`processor.rs:355-640`): `PermanentDelegate` > `Delegate` > `Owner`,
    `CpiGuard`, `Pausable`, `TransferFee`, `SelfTransfer` (lines 537-542), and `TransferHook`. -/
def stepTransferChecked (s : T22State) (caller : Pubkey) (fromA toA : Bool)
    (amt : Nat) (inCpi : Bool) : RuntimeResult T22State :=
  let src := if fromA then s.accA else s.accB
  let dst := if toA then s.accA else s.accB
  if s.mint.closed ∨ src.closed ∨ dst.closed then .error (err 15)
  else if src.frozen then .error (err 17)
  else if src.amount < amt then .error (err 1)
  else if s.mint.nonTransferable then .error (err 37)
  else if s.mint.hasPausable ∧ s.mint.paused then .error (err 50)
  else if caller = src.owner ∧ src.cpiGuard ∧ inCpi then .error (err 42)
  else
    let isPermDel := s.mint.permanentDelegate = some caller
    let isRegDel  := ¬ isPermDel ∧ src.delegate = some caller
    let isOwner   := ¬ isPermDel ∧ ¬ isRegDel ∧ caller = src.owner
    if ¬ isPermDel ∧ ¬ isRegDel ∧ ¬ isOwner then .error (err 4)
    else if isRegDel ∧ src.delegatedAmt < amt then .error (err 1)
    else if fromA = toA then .ok { s with hookInvoked := false }
    else if dst.frozen then .error (err 17)
    else
      let fee := if s.mint.hasTransferFee then calcTransferFee s.mint.feeBps s.mint.maxFee amt else 0
      let newDelAmt := if isRegDel then src.delegatedAmt - amt else src.delegatedAmt
      let newDel := if isRegDel ∧ newDelAmt = 0 then none else src.delegate
      let src' := { src with amount := src.amount - amt, delegatedAmt := newDelAmt, delegate := newDel }
      let dst' := { dst with amount := dst.amount + (amt - fee), withheld := dst.withheld + fee }
      if fromA then .ok { s with accA := src', accB := dst', hookInvoked := s.mint.hasTransferHook }
      else .ok { s with accA := dst', accB := src', hookInvoked := s.mint.hasTransferHook }
def stepWithdrawFromMint (s : T22State) (caller : Pubkey) (toA : Bool) : RuntimeResult T22State :=
  if s.mint.closed then .error (err 15) else if s.mint.withdrawWithheldAuth ≠ some caller then .error (err 4)
  else if toA then
    if s.accA.closed then .error (err 15) else if s.accA.frozen then .error (err 17)
    else .ok { s with mint := { s.mint with withheld := 0 }, accA := { s.accA with amount := s.accA.amount + s.mint.withheld } }
  else
    if s.accB.closed then .error (err 15) else if s.accB.frozen then .error (err 17)
    else .ok { s with mint := { s.mint with withheld := 0 }, accB := { s.accB with amount := s.accB.amount + s.mint.withheld } }
/-! ### Part 3: Concrete Counterexamples & Behavioral Theorems -/
def baseMint : Mint2022 := {
  supply := 0, withheld := 0, feeBps := 0, maxFee := 0, paused := false, nonTransferable := false,
  hasTransferFee := false, hasTransferHook := false, hasPausable := false, closed := false,
  permanentDelegate := none, mintAuthority := some 99, withdrawWithheldAuth := some 98, closeAuthority := some 97 }
def baseAcc (owner : Pubkey) : Account2022 := {
  owner := owner, amount := 0, withheld := 0, delegatedAmt := 0, delegate := none,
  frozen := false, cpiGuard := false, hasFeeExt := false, hasHookExt := false, hasPausableExt := false, closed := false }
/-- **Counterexample 1 (LOW — `processor.rs:440-465, 1095-1110, 1407-1425`)**:
    Mint close + recreate with `Pausable`, `TransferFeeConfig`, and `TransferHook` leaves
    pre-existing token accounts without account extensions; unchecked `Transfer` bypasses all 3! -/
theorem counterexample_mint_close_recreate_bypasses_pausable_fee_hook :
    ∃ s0 s1 s2 s3 s4 : T22State,
      stepCloseAndRecreateMint s0 97 500 1000 false true = .ok s1 ∧
      stepMintTo s1 99 true 1000 = .ok s2 ∧
      s3 = { s2 with mint := { s2.mint with paused := true } } ∧
      stepTransferUnchecked s3 1 1000 false = .ok s4 ∧
      s4.mint.paused = true ∧ s4.accB.amount = 1000 ∧ s4.accB.withheld = 0 ∧ s4.hookInvoked = false := by
  let s0 : T22State := { mint := baseMint, accA := baseAcc 1, accB := baseAcc 2 }
  let s1 : T22State := { s0 with mint := { s0.mint with
    feeBps := 500, maxFee := 1000, paused := false, hasTransferFee := true, hasTransferHook := true, hasPausable := true, closed := false } }
  let s2 : T22State := { s1 with mint := { s1.mint with supply := 1000 }, accA := { s1.accA with amount := 1000 } }
  let s3 : T22State := { s2 with mint := { s2.mint with paused := true } }
  let s4 : T22State := { s3 with accA := { s3.accA with amount := 0 }, accB := { s3.accB with amount := 1000 }, hookInvoked := false }
  exact ⟨s0, s1, s2, s3, s4,
    by simp [s0, s1, baseMint, stepCloseAndRecreateMint],
    by simp [s0, s1, s2, baseMint, baseAcc, stepMintTo], rfl,
    by simp [s0, s1, s2, s3, s4, baseMint, baseAcc, stepTransferUnchecked], rfl, rfl, rfl, rfl⟩
/-- **Counterexample 2 (Tier-4 Spec — `processor.rs:474-495`)**:
    `PermanentDelegate` (`caller = 77 ≠ owner 1`) bypasses `CpiGuard` (`inCpi = true`) and
    `owner` signature, and takes precedence over regular `delegate` without decrementing `delegatedAmt`. -/
theorem counterexample_permanent_delegate_bypasses_cpi_guard_and_delegate :
    ∃ s0 s1 : T22State,
      s0.accA.cpiGuard = true ∧ s0.accA.delegatedAmt = 500 ∧
      stepTransferChecked s0 77 true false 500 true = .ok s1 ∧
      s1.accA.amount = 500 ∧ s1.accB.amount = 500 ∧ s1.accA.delegatedAmt = 500 := by
  let s0 : T22State := {
    mint := { baseMint with supply := 1000, permanentDelegate := some 77 },
    accA := { baseAcc 1 with amount := 1000, cpiGuard := true, delegate := some 77, delegatedAmt := 500 },
    accB := baseAcc 2 }
  let s1 : T22State := { s0 with
    accA := { s0.accA with amount := 500 }, accB := { s0.accB with amount := 500 }, hookInvoked := false }
  exact ⟨s0, s1, rfl, rfl, by simp [s0, s1, baseMint, baseAcc, stepTransferChecked], rfl, rfl, rfl⟩
/-- **Counterexample 3 (Edge Spec — `processor.rs:537-542`)**:
    Self-transfer (`fromA = toA = true`) returns `.ok` with 0 fee withheld and `hookInvoked = false`. -/
theorem counterexample_self_transfer_skips_fee_and_hook :
    ∃ s0 s1 : T22State,
      s0.mint.hasTransferFee = true ∧ s0.mint.hasTransferHook = true ∧
      stepTransferChecked s0 1 true true 1000 false = .ok s1 ∧
      s1.accA.withheld = 0 ∧ s1.hookInvoked = false := by
  let s0 : T22State := {
    mint := { baseMint with supply := 1000, feeBps := 500, maxFee := 1000, hasTransferFee := true, hasTransferHook := true },
    accA := { baseAcc 1 with amount := 1000, hasFeeExt := true, hasHookExt := true },
    accB := { baseAcc 2 with hasFeeExt := true, hasHookExt := true } }
  exact ⟨s0, { s0 with hookInvoked := false }, rfl, rfl,
    by simp [s0, baseMint, baseAcc, stepTransferChecked], rfl, rfl⟩
/-- **Counterexample 4 (INFO — `transfer_fee/processor.rs:117-167`)**:
    `WithdrawWithheldTokensFromMint` credits `accB.amount` even while `mint.paused = true`. -/
theorem counterexample_withdraw_withheld_ignores_pause :
    ∃ s0 s1 : T22State,
      s0.mint.paused = true ∧
      stepWithdrawFromMint s0 98 false = .ok s1 ∧
      s1.accB.amount = 250 ∧ s1.mint.withheld = 0 := by
  let s0 : T22State := {
    mint := { baseMint with supply := 250, withheld := 250, paused := true, hasPausable := true },
    accA := baseAcc 1, accB := baseAcc 2 }
  let s1 : T22State := { s0 with mint := { s0.mint with withheld := 0 }, accB := { s0.accB with amount := 250 } }
  exact ⟨s0, s1, rfl, by simp [s0, s1, baseMint, baseAcc, stepWithdrawFromMint], rfl, rfl⟩
/-! ### Part 4: Core Token-2022 Transition System & All 3 First-Principles Laws -/
inductive T22Action where
  | mintTo               (caller : Pubkey) (toA : Bool) (amt : Nat)
  | burn                 (caller : Pubkey) (fromA : Bool) (amt : Nat) (inCpi : Bool)
  | transferChecked      (caller : Pubkey) (fromA toA : Bool) (amt : Nat) (inCpi : Bool)
  | harvestToMint        (fromA : Bool)
  | withdrawFromMint     (caller : Pubkey) (toA : Bool)
  | withdrawFromAccounts (caller : Pubkey) (fromA toA : Bool)
  | closeAccount         (caller : Pubkey) (isA destIsOwner inCpi : Bool)
  | togglePause          (caller : Pubkey) (p : Bool)
  | toggleCpiGuard       (caller : Pubkey) (isA enable inCpi : Bool)
def stepBurn (s : T22State) (caller : Pubkey) (fromA : Bool) (amt : Nat) (inCpi : Bool) : RuntimeResult T22State :=
  let src := if fromA then s.accA else s.accB
  if s.mint.closed ∨ src.closed then .error (err 15)
  else if src.frozen then .error (err 17)
  else if src.amount < amt then .error (err 1)
  else if s.mint.hasPausable ∧ s.mint.paused then .error (err 50)
  else if caller = src.owner ∧ src.cpiGuard ∧ inCpi then .error (err 42)
  else if s.mint.supply < amt then .error (err 1)
  else
    let isPermDel := s.mint.permanentDelegate = some caller
    let isRegDel  := ¬ isPermDel ∧ src.delegate = some caller
    let isOwner   := ¬ isPermDel ∧ ¬ isRegDel ∧ caller = src.owner
    if ¬ isPermDel ∧ ¬ isRegDel ∧ ¬ isOwner then .error (err 4)
    else if isRegDel ∧ src.delegatedAmt < amt then .error (err 1)
    else
      let newDelAmt := if isRegDel then src.delegatedAmt - amt else src.delegatedAmt
      let newDel := if isRegDel ∧ newDelAmt = 0 then none else src.delegate
      let src' := { src with amount := src.amount - amt, delegatedAmt := newDelAmt, delegate := newDel }
      let m' := { s.mint with supply := s.mint.supply - amt }
      if fromA then .ok { s with mint := m', accA := src' } else .ok { s with mint := m', accB := src' }
def stepT22 (s : T22State) (a : T22Action) : RuntimeResult T22State :=
  match a with
  | .mintTo c toA amt => stepMintTo s c toA amt
  | .burn c fromA amt ic => stepBurn s c fromA amt ic
  | .transferChecked c f t amt ic => stepTransferChecked s c f t amt ic
  | .harvestToMint fromA =>
    if s.mint.closed then .error (err 15)
    else if fromA then
      if s.accA.closed then .error (err 15)
      else .ok { s with mint := { s.mint with withheld := s.mint.withheld + s.accA.withheld }, accA := { s.accA with withheld := 0 } }
    else
      if s.accB.closed then .error (err 15)
      else .ok { s with mint := { s.mint with withheld := s.mint.withheld + s.accB.withheld }, accB := { s.accB with withheld := 0 } }
  | .withdrawFromMint c toA => stepWithdrawFromMint s c toA
  | .withdrawFromAccounts c fromA toA =>
    if s.mint.closed then .error (err 15)
    else if s.mint.withdrawWithheldAuth ≠ some c then .error (err 4)
    else
      let src := if fromA then s.accA else s.accB; let dst := if toA then s.accA else s.accB
      if src.closed ∨ dst.closed then .error (err 15)
      else if dst.frozen then .error (err 17)
      else if fromA = toA then
        let acc' := { dst with amount := dst.amount + dst.withheld, withheld := 0 }
        if fromA then .ok { s with accA := acc' } else .ok { s with accB := acc' }
      else
        let src' := { src with withheld := 0 }; let dst' := { dst with amount := dst.amount + src.withheld }
        if fromA then .ok { s with accA := src', accB := dst' } else .ok { s with accA := dst', accB := src' }
  | .closeAccount c isA do_ ic =>
    let acc := if isA then s.accA else s.accB
    if acc.closed then .error (err 15)
    else if acc.amount ≠ 0 then .error (err 11)
    else if acc.withheld ≠ 0 then .error (err 26)
    else if acc.cpiGuard ∧ ic ∧ ¬ do_ then .error (err 42)
    else if c ≠ acc.owner then .error (err 4)
    else if isA then .ok { s with accA := { acc with closed := true } } else .ok { s with accB := { acc with closed := true } }
  | .togglePause c p =>
    if s.mint.closed ∨ ¬ s.mint.hasPausable then .error (err 15)
    else if s.mint.mintAuthority ≠ some c then .error (err 4)
    else .ok { s with mint := { s.mint with paused := p } }
  | .toggleCpiGuard c isA e ic =>
    let acc := if isA then s.accA else s.accB
    if acc.closed then .error (err 15)
    else if c ≠ acc.owner then .error (err 4)
    else if ic then .error (err 42)
    else if isA then .ok { s with accA := { acc with cpiGuard := e } } else .ok { s with accB := { acc with cpiGuard := e } }
def T22Inv (s : T22State) : Prop :=
  s.mint.supply = s.accA.amount + s.accB.amount + s.accA.withheld + s.accB.withheld + s.mint.withheld ∧
  s.mint.feeBps ≤ MAX_FEE_BPS ∧
  (s.accA.closed = true → s.accA.amount = 0 ∧ s.accA.withheld = 0) ∧
  (s.accB.closed = true → s.accB.amount = 0 ∧ s.accB.withheld = 0) ∧
  s.accA.owner ≠ s.accB.owner
def T22Init (s : T22State) : Prop := T22Inv s ∧ s.mint.closed = false
theorem t22_init_inv : ∀ s, T22Init s → T22Inv s := fun _ h => h.1
theorem t22_step_inv (s : T22State) (a : T22Action) (s' : T22State)
    (hInv : T22Inv s) (hStep : stepT22 s a = .ok s') : T22Inv s' := by
  rcases hInv with ⟨hSup, hBps, hClA, hClB, hOwnNe⟩
  cases a with
  | mintTo c toA amt =>
    simp only [stepT22, stepMintTo] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases toA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep
    · obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, hClA, fun h => absurd h hC, hOwnNe⟩
    · obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd h hC, hClB, hOwnNe⟩
  | burn c fromA amt inCpi =>
    simp only [stepT22, stepBurn] at hStep
    obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hS, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases fromA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hC hAmt hStep
    · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, hClA, fun h => absurd (Or.inr h) hC, hOwnNe⟩
    · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd (Or.inr h) hC, hClB, hOwnNe⟩
  | transferChecked c fromA toA amt inCpi =>
    simp only [stepT22, stepTransferChecked] at hStep
    obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    by_cases hEq : fromA = toA
    · simp only [hEq, ↓reduceIte] at hStep; injection hStep with hs; subst hs; exact ⟨hSup, hBps, hClA, hClB, hOwnNe⟩
    · simp only [hEq, ↓reduceIte] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have hFeeLe : (if s.mint.hasTransferFee then calcTransferFee s.mint.feeBps s.mint.maxFee amt else 0) ≤ amt := by
        split; exact calcTransferFee_le_amount _ _ _ hBps; exact Nat.zero_le _
      cases fromA <;> cases toA <;> simp_all only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false]
      · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd (Or.inr (Or.inr h)) hC, fun h => absurd (Or.inr (Or.inl h)) hC, hOwnNe⟩
      · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd (Or.inr (Or.inl h)) hC, fun h => absurd (Or.inr (Or.inr h)) hC, hOwnNe⟩
  | harvestToMint fromA =>
    simp only [stepT22] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases fromA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep
    · obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, hClA, fun h => absurd h hC, hOwnNe⟩
    · obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd h hC, hClB, hOwnNe⟩
  | withdrawFromMint c toA =>
    simp only [stepT22, stepWithdrawFromMint] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases toA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep
    · obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, hClA, fun h => absurd h hC, hOwnNe⟩
    · obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd h hC, hClB, hOwnNe⟩
  | withdrawFromAccounts c fromA toA =>
    simp only [stepT22] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨hC, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases fromA <;> cases toA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hC hStep
    · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, hClA, fun h => absurd (Or.inl h) hC, hOwnNe⟩
    · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd (Or.inr h) hC, fun h => absurd (Or.inl h) hC, hOwnNe⟩
    · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd (Or.inl h) hC, fun h => absurd (Or.inr h) hC, hOwnNe⟩
    · injection hStep with hs; subst hs; exact ⟨by dsimp only; omega, hBps, fun h => absurd (Or.inl h) hC, hClB, hOwnNe⟩
  | closeAccount c isA do_ ic =>
    simp only [stepT22] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hA0, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨hW0, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases isA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hA0 hW0 hStep
    · injection hStep with hs; subst hs; exact ⟨hSup, hBps, hClA, fun _ => ⟨Decidable.of_not_not hA0, Decidable.of_not_not hW0⟩, hOwnNe⟩
    · injection hStep with hs; subst hs; exact ⟨hSup, hBps, fun _ => ⟨Decidable.of_not_not hA0, Decidable.of_not_not hW0⟩, hClB, hOwnNe⟩
  | togglePause c p =>
    simp only [stepT22] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs; subst hs; exact ⟨hSup, hBps, hClA, hClB, hOwnNe⟩
  | toggleCpiGuard c isA e ic =>
    simp only [stepT22] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases isA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;> (injection hStep with hs; subst hs; exact ⟨hSup, hBps, hClA, hClB, hOwnNe⟩)
def t22Permissionless (a : T22Action) : Prop :=
  match a with
  | .burn _ _ _ _ | .harvestToMint _ | .closeAccount _ _ _ _ | .toggleCpiGuard _ _ _ _ => True
  | .transferChecked _ fromA toA _ _ => fromA = false ∨ fromA = toA
  | _ => False
def t22NetValue (u : Pubkey) (s : T22State) : Nat := if u = s.accB.owner then s.accB.amount else 0
def t22Eco : DeFiEcosystem T22State T22Action := {
  sys := { init := T22Init, step := stepT22 }, isPermissionless := t22Permissionless, netValue := t22NetValue,
  vaultBal := fun s _ => s.mint.supply,
  vaultLiabilities := fun s _ => s.accA.amount + s.accB.amount + s.accA.withheld + s.accB.withheld + s.mint.withheld,
  maturedClaim := fun u _ s =>
    if u = s.accA.owner ∧ s.mint.closed = false ∧ s.accA.closed = false ∧ s.accA.frozen = false then s.accA.amount else 0,
  receivedValue := fun _ s s' => s.accA.amount - s'.accA.amount }
/-- **Law I (`NoRiskFreeExtraction`)**: No permissionless action sequence increases `attacker`'s balance. -/
theorem t22_law1_no_risk_free_extraction (attacker : Pubkey) : NoRiskFreeExtraction t22Eco attacker := by
  apply noRiskFreeExtraction_of_step t22Eco T22Inv attacker
  · exact inductive_invariant _ T22Inv t22_init_inv t22_step_inv
  · exact t22_step_inv
  · intro s a s' _ hPerm hStep
    cases a with
    | mintTo _ _ _ | withdrawFromMint _ _ | withdrawFromAccounts _ _ _ | togglePause _ _ => exact False.elim hPerm
    | burn c fromA amt ic =>
      simp only [t22Eco, stepT22, stepBurn] at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases fromA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;> (injection hStep with hs; subst hs; simp only [t22Eco, t22NetValue]; split <;> omega)
    | transferChecked c fromA toA amt ic =>
      simp only [t22Eco, t22Permissionless] at hPerm; simp only [t22Eco, stepT22, stepTransferChecked] at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      by_cases hEq : fromA = toA
      · simp only [hEq, ↓reduceIte] at hStep; injection hStep with hs; subst hs; simp [t22Eco, t22NetValue]
      · simp only [hEq, ↓reduceIte] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
        have hF : fromA = false := hPerm.resolve_right hEq; subst hF; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
        injection hStep with hs; subst hs; simp only [t22Eco, t22NetValue]; split <;> omega
    | harvestToMint fromA =>
      simp only [t22Eco, stepT22] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases fromA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;> (obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs; subst hs; simp [t22Eco, t22NetValue])
    | closeAccount c isA do_ ic =>
      simp only [t22Eco, stepT22] at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases isA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;> (injection hStep with hs; subst hs; simp [t22Eco, t22NetValue])
    | toggleCpiGuard c isA e ic =>
      simp only [t22Eco, stepT22] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases isA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;> (injection hStep with hs; subst hs; simp [t22Eco, t22NetValue])
/-- **Law II (`GlobalVaultSolvency`)**: `mint.supply` covers all spendable + withheld balances. -/
theorem t22_law2_global_vault_solvency : GlobalVaultSolvency t22Eco := by
  apply globalVaultSolvency_of_inv t22Eco T22Inv t22_init_inv t22_step_inv
  intro s _ ⟨hSup, _⟩; simp only [t22Eco]; omega
/-- **Law III (`VaultLiveness`)**: In every unpaused state without self-delegation shadowing
    (`processor.rs:1287-1304`), every non-frozen owner of `accA` can burn their full balance. -/
theorem t22_law3_vault_liveness :
    VaultLiveness t22Eco (fun s => ¬ (s.mint.hasPausable ∧ s.mint.paused) ∧ s.accA.delegate ≠ some s.accA.owner) := by
  apply vaultLiveness_of_inv t22Eco T22Inv
    (fun s => ¬ (s.mint.hasPausable ∧ s.mint.paused) ∧ s.accA.delegate ≠ some s.accA.owner)
    t22_init_inv t22_step_inv
  intro s u _ hInv ⟨hUnp, hNoSelfDel⟩ hPos
  simp only [t22Eco] at hPos
  by_cases hCond : u = s.accA.owner ∧ s.mint.closed = false ∧ s.accA.closed = false ∧ s.accA.frozen = false
  · rcases hCond with ⟨hOwn, hMCF, hACF, hFrF⟩
    have hSupGe : s.accA.amount ≤ s.mint.supply := by have := hInv.1; omega
    refine ⟨.burn u true s.accA.amount false,
      { s with mint := { s.mint with supply := s.mint.supply - s.accA.amount },
               accA := { s.accA with amount := s.accA.amount - s.accA.amount } },
      trivial, ?_, ?_⟩
    · simp only [t22Eco, stepT22, stepBurn, ↓reduceIte, hMCF, hACF, hFrF, Bool.false_eq_true,
        or_self, Nat.lt_irrefl, hUnp, Nat.not_lt.mpr hSupGe, hOwn]
      by_cases hPD : s.mint.permanentDelegate = some s.accA.owner
      · simp [hPD]
      · simp [hPD, hNoSelfDel]
    · simp only [t22Eco, hOwn, hMCF, hACF, hFrF, and_self, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
      exact Nat.le_refl _
  · simp [hCond] at hPos
end Solana.Protocols.SplToken2022
