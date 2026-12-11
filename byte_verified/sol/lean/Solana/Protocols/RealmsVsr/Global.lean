/-
  Solana/Protocols/RealmsVsr/Global.lean — Realms Voter Stake Registry Formal Audit
  1:1 verbatim formalization of `blockworks-foundation/voter-stake-registry`:
    - `state/lockup.rs:11-220`, `state/deposit_entry.rs:46-379`
    - `instructions/deposit.rs:64-110`, `instructions/withdraw.rs:75-142`
    - `instructions/clawback.rs:22-101`, `instructions/reset_lockup.rs:24-60`
  Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`):
    1. Law I (`NoRiskFreeExtraction`): PROVED (`vsr_no_risk_free_extraction`) for permissionless actions.
    2. Law II (`GlobalVaultSolvency`): COUNTEREXAMPLE PROVED (`counterexample_clawback_cross_mint_violates_law2`).
    3. Law III (`VaultLiveness`): COUNTEREXAMPLE PROVED (`counterexample_vested_linearly_u64_overflow_violates_law3`)
       and conditional proof (`vsr_vault_liveness_when_safe`).
    4. Bonus Accounting Counterexample (`counterexample_linear_vesting_vote_weight_inflation`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.RealmsVsr
open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Ecosystem.FirstPrinciples
/-! ### 1. Constants & Core State (`state/lockup.rs`, `state/deposit_entry.rs`) -/
def SECS_PER_DAY : Nat := 86400
def SECS_PER_MONTH : Nat := 365 * SECS_PER_DAY / 12 -- 2_628_000
def MAX_LOCKUP_PERIODS : Nat := 365 * 200 -- 73_000
def U64_MAX : Nat := 18446744073709551615 -- 2^64 - 1
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {v : α}
    (h : (if c then .error e else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩
inductive LockupKind where | none | daily | monthly | cliff | constant deriving DecidableEq, Repr
def LockupKind.periodSecs : LockupKind → Nat
  | .none => 0 | .daily => SECS_PER_DAY | .monthly => SECS_PER_MONTH
  | .cliff => SECS_PER_DAY | .constant => SECS_PER_DAY
def LockupKind.strictness : LockupKind → Nat
  | .none => 0 | .daily => 1 | .monthly => 2 | .cliff => 3 | .constant => 3
structure Lockup where
  startTs : Nat
  endTs   : Nat
  kind    : LockupKind
  deriving DecidableEq, Repr
def Lockup.secondsLeft (l : Lockup) (currTs : Nat) : Nat :=
  let t := if l.kind == .constant then l.startTs else currTs
  if t ≥ l.endTs then 0 else l.endTs - t
def Lockup.expired (l : Lockup) (currTs : Nat) : Bool := l.secondsLeft currTs == 0
def Lockup.periodsTotal (l : Lockup) : Nat :=
  let ps := l.kind.periodSecs
  if ps == 0 then 0 else l.secondsLeft l.startTs / ps
def Lockup.periodsLeft (l : Lockup) (currTs : Nat) : Nat :=
  let ps := l.kind.periodSecs
  if ps == 0 then 0 else if currTs < l.startTs then l.periodsTotal else (l.secondsLeft currTs + (ps - 1)) / ps
def Lockup.periodCurrent (l : Lockup) (currTs : Nat) : Nat := l.periodsTotal - l.periodsLeft currTs
structure DepositEntry where
  lockup                : Lockup
  amountDeposited       : Nat
  amountInitiallyLocked : Nat
  isUsed                : Bool
  allowClawback         : Bool
  votingMintIdx         : Fin 2
  deriving DecidableEq, Repr
/-! ### 2. Exact Verbatim Vesting & Voting-Power Math (`state/deposit_entry.rs`) -/
/-- `state/deposit_entry.rs:308-324`: `vested_linearly` with `u64::checked_mul` overflow (`none`). -/
def DepositEntry.vestedLinearlyChecked (d : DepositEntry) (currTs : Nat) : Option Nat :=
  let pc := d.lockup.periodCurrent currTs
  let pt := d.lockup.periodsTotal
  if pc == 0 then some 0 else if pc ≥ pt then some d.amountInitiallyLocked
  else if d.amountInitiallyLocked * pc > U64_MAX then none else some ((d.amountInitiallyLocked * pc) / pt)
def DepositEntry.vestedLinearlyMath (d : DepositEntry) (currTs : Nat) : Nat :=
  let pc := d.lockup.periodCurrent currTs
  let pt := d.lockup.periodsTotal
  if pc == 0 then 0 else if pc ≥ pt then d.amountInitiallyLocked else (d.amountInitiallyLocked * pc) / pt
def DepositEntry.vestedChecked (d : DepositEntry) (currTs : Nat) : Option Nat :=
  if d.lockup.expired currTs then some d.amountInitiallyLocked
  else match d.lockup.kind with
    | .none => some d.amountInitiallyLocked | .daily | .monthly => d.vestedLinearlyChecked currTs | .cliff | .constant => some 0
def DepositEntry.vestedMath (d : DepositEntry) (currTs : Nat) : Nat :=
  if d.lockup.expired currTs then d.amountInitiallyLocked
  else match d.lockup.kind with
    | .none => d.amountInitiallyLocked | .daily | .monthly => d.vestedLinearlyMath currTs | .cliff | .constant => 0
theorem vestedMath_le_init (d : DepositEntry) (currTs : Nat) :
    d.vestedMath currTs ≤ d.amountInitiallyLocked := by
  have hLin : d.vestedLinearlyMath currTs ≤ d.amountInitiallyLocked := by
    unfold DepositEntry.vestedLinearlyMath; dsimp only
    split; · exact Nat.zero_le _
    split; · exact Nat.le_refl _
    rename_i h1 h2
    have hLe : d.amountInitiallyLocked * d.lockup.periodCurrent currTs ≤ d.lockup.periodsTotal * d.amountInitiallyLocked := by
      rw [Nat.mul_comm d.lockup.periodsTotal]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.div_le_of_le_mul hLe
  unfold DepositEntry.vestedMath; split
  · exact Nat.le_refl _
  · cases d.lockup.kind with | none => exact Nat.le_refl _ | daily | monthly => exact hLin | cliff | constant => exact Nat.zero_le _
def DepositEntry.amountLockedChecked (d : DepositEntry) (currTs : Nat) : Option Nat :=
  match d.vestedChecked currTs with
  | none => none | some v => if v ≤ d.amountInitiallyLocked then some (d.amountInitiallyLocked - v) else none
def DepositEntry.amountLockedMath (d : DepositEntry) (currTs : Nat) : Nat :=
  d.amountInitiallyLocked - d.vestedMath currTs
def DepositEntry.amountUnlockedChecked (d : DepositEntry) (currTs : Nat) : Option Nat :=
  match d.amountLockedChecked currTs with
  | none => none | some l => if l ≤ d.amountDeposited then some (d.amountDeposited - l) else none
def DepositEntry.amountUnlockedMath (d : DepositEntry) (currTs : Nat) : Nat :=
  d.amountDeposited - d.amountLockedMath currTs
/-- `state/deposit_entry.rs:184-291`: verbatim `voting_power_linear_vesting`. -/
def DepositEntry.votingPowerLinearVesting (d : DepositEntry) (currTs maxLockedWeight satSecs : Nat) : Nat :=
  let pl := d.lockup.periodsLeft currTs
  let pt := d.lockup.periodsTotal
  let ps := d.lockup.kind.periodSecs
  if pl == 0 || pt == 0 || satSecs == 0 then 0
  else
    let secsToClosestCliff := d.lockup.secondsLeft currTs - ps * (pl - 1)
    if secsToClosestCliff ≥ satSecs then maxLockedWeight -- BUG (`state/deposit_entry.rs:248-250`): omits `* pl / pt`!
    else
      let q := min ((satSecs - secsToClosestCliff + ps) / ps) pl
      (maxLockedWeight * (q * secsToClosestCliff + ((q * (q - 1)) / 2) * ps + (pl - q) * satSecs)) / (pt * satSecs)
/-- **Bonus Counterexample (`state/deposit_entry.rs:248-250`)**: 10x vote weight inflation after 9/10 periods vest. -/
theorem counterexample_linear_vesting_vote_weight_inflation :
    let d : DepositEntry := {
      lockup := { startTs := 0, endTs := 10 * SECS_PER_MONTH, kind := .monthly }
      amountDeposited := 100, amountInitiallyLocked := 1000, isUsed := true, allowClawback := false, votingMintIdx := ⟨0, by omega⟩
    }
    let currTs := 9 * SECS_PER_MONTH
    let trueLockedWeight := (1000 * d.lockup.periodsLeft currTs) / d.lockup.periodsTotal
    d.votingPowerLinearVesting currTs 1000 SECS_PER_DAY = 1000 ∧
    trueLockedWeight = 100 ∧
    d.votingPowerLinearVesting currTs 1000 SECS_PER_DAY = 10 * trueLockedWeight := by
  decide
/-! ### 3. Multi-Mint Protocol State & Verbatim Transitions -/
structure VsrState where
  vault0         : Pubkey
  vault1         : Pubkey
  vault0Bal      : Nat
  vault1Bal      : Nat
  voterAuthority : Pubkey
  realmAuthority : Pubkey
  userBal0       : Nat
  userBal1       : Nat
  d0             : DepositEntry
  d1             : DepositEntry
  engagedInVote  : Bool
  now            : Nat
  deriving DecidableEq, Repr
inductive VsrAction where
  | deposit     (idx : Fin 2) (amount : Nat)
  | withdraw    (idx : Fin 2) (amount : Nat) (voterSigned : Bool)
  | clawback    (entryIdx : Fin 2) (destVaultIdx : Fin 2) (realmAuthSigned : Bool)
  | resetLockup (idx : Fin 2) (kind : LockupKind) (periods : Nat) (voterSigned : Bool)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
/-- `instructions/deposit.rs:64-110` -/
def stepDeposit (s : VsrState) (idx : Fin 2) (amount : Nat) : RuntimeResult VsrState :=
  if amount == 0 then .ok s
  else if idx.val == 0 then
    if !s.d0.isUsed || s.d0.votingMintIdx.val != 0 || s.userBal0 < amount then .error (.ProgramError 6019)
    else match s.d0.vestedChecked s.now with
      | none => .error (.ProgramError 6029)
      | some v =>
        let ns := s.d0.lockup.startTs + s.d0.lockup.periodCurrent s.now * s.d0.lockup.kind.periodSecs
        .ok { s with vault0Bal := s.vault0Bal + amount, userBal0 := s.userBal0 - amount
                     d0 := { s.d0 with amountDeposited := s.d0.amountDeposited + amount
                                       amountInitiallyLocked := (s.d0.amountInitiallyLocked - v) + amount
                                       lockup := { s.d0.lockup with startTs := ns } } }
  else
    if !s.d1.isUsed || s.d1.votingMintIdx.val != 1 || s.userBal1 < amount then .error (.ProgramError 6019)
    else match s.d1.vestedChecked s.now with
      | none => .error (.ProgramError 6029)
      | some v =>
        let ns := s.d1.lockup.startTs + s.d1.lockup.periodCurrent s.now * s.d1.lockup.kind.periodSecs
        .ok { s with vault1Bal := s.vault1Bal + amount, userBal1 := s.userBal1 - amount
                     d1 := { s.d1 with amountDeposited := s.d1.amountDeposited + amount
                                       amountInitiallyLocked := (s.d1.amountInitiallyLocked - v) + amount
                                       lockup := { s.d1.lockup with startTs := ns } } }
/-- `instructions/withdraw.rs:75-142` -/
def stepWithdraw (s : VsrState) (idx : Fin 2) (amount : Nat) (voterSigned : Bool) : RuntimeResult VsrState :=
  if !voterSigned || s.engagedInVote then .error (.ProgramError 6023)
  else if idx.val == 0 then
    if !s.d0.isUsed || s.d0.votingMintIdx.val != 0 || s.vault0Bal < amount then .error (.ProgramError 6019)
    else match s.d0.amountUnlockedChecked s.now with
      | none => .error (.ProgramError 6029)
      | some u =>
        if amount > u || amount > s.d0.amountDeposited then .error (.ProgramError 6008)
        else .ok { s with vault0Bal := s.vault0Bal - amount, userBal0 := s.userBal0 + amount
                          d0 := { s.d0 with amountDeposited := s.d0.amountDeposited - amount } }
  else
    if !s.d1.isUsed || s.d1.votingMintIdx.val != 1 || s.vault1Bal < amount then .error (.ProgramError 6019)
    else match s.d1.amountUnlockedChecked s.now with
      | none => .error (.ProgramError 6029)
      | some u =>
        if amount > u || amount > s.d1.amountDeposited then .error (.ProgramError 6008)
        else .ok { s with vault1Bal := s.vault1Bal - amount, userBal1 := s.userBal1 + amount
                          d1 := { s.d1 with amountDeposited := s.d1.amountDeposited - amount } }
/-- `instructions/clawback.rs:22-30, 55-101` — verbatim: omits `destVaultIdx == entry.votingMintIdx`! -/
def stepClawback (s : VsrState) (entryIdx destVaultIdx : Fin 2) (realmAuthSigned : Bool) : RuntimeResult VsrState :=
  if !realmAuthSigned then .error (.ProgramError 6025)
  else
    let entry := if entryIdx.val == 0 then s.d0 else s.d1
    if !entry.isUsed || !entry.allowClawback then .error (.ProgramError 6021)
    else match entry.amountLockedChecked s.now with
      | none => .error (.ProgramError 6029)
      | some locked =>
        if entry.amountDeposited < locked then .error (.ProgramError 6029)
        else
          let entry' : DepositEntry := {
            entry with amountDeposited := entry.amountDeposited - locked, amountInitiallyLocked := 0
                       lockup := { startTs := s.now, endTs := s.now, kind := .none }, allowClawback := false }
          let s1 := if entryIdx.val == 0 then { s with d0 := entry' } else { s with d1 := entry' }
          if destVaultIdx.val == 0 then
            if s1.vault0Bal < locked then .error (.ProgramError 6029) else .ok { s1 with vault0Bal := s1.vault0Bal - locked }
          else
            if s1.vault1Bal < locked then .error (.ProgramError 6029) else .ok { s1 with vault1Bal := s1.vault1Bal - locked }
/-- `instructions/reset_lockup.rs:24-60` -/
def stepResetLockup (s : VsrState) (idx : Fin 2) (kind : LockupKind) (periods : Nat)
    (voterSigned : Bool) : RuntimeResult VsrState :=
  if !voterSigned || periods > MAX_LOCKUP_PERIODS then .error (.ProgramError 6010)
  else
    let entry := if idx.val == 0 then s.d0 else s.d1
    if !entry.isUsed || entry.allowClawback then .error (.ProgramError 6033)
    else if periods * kind.periodSecs < entry.lockup.secondsLeft s.now then .error (.ProgramError 6010)
    else if kind.strictness < entry.lockup.kind.strictness then .error (.ProgramError 6032)
    else
      let entry' : DepositEntry := {
        entry with amountInitiallyLocked := entry.amountDeposited
                   lockup := { startTs := s.now, endTs := s.now + periods * kind.periodSecs, kind := kind } }
      if idx.val == 0 then .ok { s with d0 := entry' } else .ok { s with d1 := entry' }
def vsrStep (s : VsrState) : VsrAction → RuntimeResult VsrState
  | .deposit i amt => stepDeposit s i amt | .withdraw i amt sig => stepWithdraw s i amt sig
  | .clawback ei vi sig => stepClawback s ei vi sig | .resetLockup i k p sig => stepResetLockup s i k p sig
  | .advanceTime dt => .ok { s with now := s.now + dt }
/-! ### 4. Inductive Invariant & Ecosystem Instantiation -/
def VsrInv (s : VsrState) : Prop :=
  s.vault0 ≠ s.vault1 ∧ s.d0.votingMintIdx.val = 0 ∧ s.d1.votingMintIdx.val = 1 ∧
  s.vault0Bal ≥ s.d0.amountDeposited ∧ s.vault1Bal ≥ s.d1.amountDeposited ∧
  s.d0.amountLockedMath s.now ≤ s.d0.amountDeposited ∧ s.d1.amountLockedMath s.now ≤ s.d1.amountDeposited
def vsrInit (s : VsrState) : Prop :=
  VsrInv s ∧ s.vault0Bal = s.d0.amountDeposited ∧ s.vault1Bal = s.d1.amountDeposited
def isPermissionlessVsr : VsrAction → Prop | .clawback _ _ _ => False | _ => True
def vsrEco : DeFiEcosystem VsrState VsrAction where
  sys              := { init := vsrInit, step := vsrStep }
  isPermissionless := isPermissionlessVsr
  netValue         := fun _ s => s.userBal0 + s.userBal1 + s.d0.amountDeposited + s.d1.amountDeposited
  vaultBal         := fun s v => if v = s.vault0 then s.vault0Bal else if v = s.vault1 then s.vault1Bal else 0
  vaultLiabilities := fun s v => if v = s.vault0 then s.d0.amountDeposited else if v = s.vault1 then s.d1.amountDeposited else 0
  maturedClaim     := fun u v s =>
    if u = s.voterAuthority then
      if v = s.vault0 then (if s.d0.isUsed then s.d0.amountUnlockedMath s.now else 0)
      else if v = s.vault1 then (if s.d1.isUsed then s.d1.amountUnlockedMath s.now else 0) else 0
    else 0
  receivedValue    := fun _ s s' => (s'.userBal0 - s.userBal0) + (s'.userBal1 - s.userBal1)
/-! ### 5. Law I (`NoRiskFreeExtraction`): PROVED for Permissionless Actions -/
theorem vsr_perm_no_gain (s s' : VsrState) (a : VsrAction)
    (hPerm : isPermissionlessVsr a) (hStep : vsrStep s a = .ok s') :
    vsrEco.netValue s.voterAuthority s' ≤ vsrEco.netValue s.voterAuthority s := by
  cases a with
  | clawback _ _ _ => exact False.elim hPerm
  | advanceTime dt => simp only [vsrStep, Except.ok.injEq] at hStep; subst hStep; exact Nat.le_refl _
  | resetLockup idx kind periods sig =>
      unfold vsrStep stepResetLockup at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      by_cases h0 : (idx.val == 0) = true <;> (simp [h0] at hStep; subst hStep; simp [vsrEco])
  | deposit idx amount =>
      unfold vsrStep stepDeposit at hStep
      by_cases hA : (amount == 0) = true
      · simp [hA] at hStep; subst hStep; exact Nat.le_refl _
      · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hStep
        by_cases h0 : (idx.val == 0) = true
        · simp only [h0, ↓reduceIte] at hStep; have ⟨hC, hStep⟩ := ite_err_eq_ok hStep
          have hGe : ¬ (s.userBal0 < amount) := fun h => hC (by simp [h])
          cases hm : s.d0.vestedChecked s.now with
          | none => rw [hm] at hStep; cases hStep
          | some v => rw [hm] at hStep; injection hStep with hEq; subst hEq; simp only [vsrEco]; omega
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hStep; have ⟨hC, hStep⟩ := ite_err_eq_ok hStep
          have hGe : ¬ (s.userBal1 < amount) := fun h => hC (by simp [h])
          cases hm : s.d1.vestedChecked s.now with
          | none => rw [hm] at hStep; cases hStep
          | some v => rw [hm] at hStep; injection hStep with hEq; subst hEq; simp only [vsrEco]; omega
  | withdraw idx amount sig =>
      unfold vsrStep stepWithdraw at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      by_cases h0 : (idx.val == 0) = true
      · simp only [h0, ↓reduceIte] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
        cases hm : s.d0.amountUnlockedChecked s.now with
        | none => rw [hm] at hStep; cases hStep
        | some u =>
          rw [hm] at hStep; have ⟨hC, hStep⟩ := ite_err_eq_ok hStep
          have hLe : ¬ (amount > s.d0.amountDeposited) := fun h => hC (by simp [h])
          injection hStep with hEq; subst hEq; simp only [vsrEco]; omega
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
        cases hm : s.d1.amountUnlockedChecked s.now with
        | none => rw [hm] at hStep; cases hStep
        | some u =>
          rw [hm] at hStep; have ⟨hC, hStep⟩ := ite_err_eq_ok hStep
          have hLe : ¬ (amount > s.d1.amountDeposited) := fun h => hC (by simp [h])
          injection hStep with hEq; subst hEq; simp only [vsrEco]; omega
theorem vsr_no_risk_free_extraction (attacker : Pubkey) : NoRiskFreeExtraction vsrEco attacker := by
  intro s₀ s' _ hPerm
  induction hPerm with
  | refl => exact Nat.le_refl _
  | step _ hP hSt ih => exact Nat.le_trans (vsr_perm_no_gain _ _ _ hP hSt) ih
/-! ### 6. Law II (`GlobalVaultSolvency`): COUNTEREXAMPLE PROVED (`clawback.rs`) -/
theorem counterexample_clawback_cross_mint_violates_law2 : ¬ GlobalVaultSolvency vsrEco := by
  intro hLaw2
  let s0 : VsrState := {
    vault0 := 1, vault1 := 2, vault0Bal := 100, vault1Bal := 100
    voterAuthority := 10, realmAuthority := 20, userBal0 := 0, userBal1 := 0
    d0 := { lockup := { startTs := 0, endTs := SECS_PER_DAY, kind := .cliff }, amountDeposited := 100
            amountInitiallyLocked := 100, isUsed := true, allowClawback := true, votingMintIdx := ⟨0, by omega⟩ }
    d1 := { lockup := { startTs := 0, endTs := 0, kind := .none }, amountDeposited := 100
            amountInitiallyLocked := 0, isUsed := true, allowClawback := false, votingMintIdx := ⟨1, by omega⟩ }
    engagedInVote := false, now := 0
  }
  have hInit : vsrInit s0 := ⟨⟨by decide, rfl, rfl, Nat.le_refl _, Nat.le_refl _, by decide, by decide⟩, rfl, rfl⟩
  let s1 : VsrState := {
    s0 with vault1Bal := 0
            d0 := { s0.d0 with amountDeposited := 0, amountInitiallyLocked := 0
                               lockup := { startTs := 0, endTs := 0, kind := .none }, allowClawback := false }
  }
  have hStep : vsrEco.sys.step s0 (.clawback ⟨0, by omega⟩ ⟨1, by omega⟩ true) = .ok s1 := rfl
  have hSolv := hLaw2 s1 2 (Reachable.step (Reachable.init hInit) hStep)
  have hBad : ¬ (vsrEco.vaultBal s1 2 ≥ vsrEco.vaultLiabilities s1 2) := by decide
  exact hBad hSolv
/-! ### 7. Law III (`VaultLiveness`): COUNTEREXAMPLE & CONDITIONAL PROOF -/
theorem counterexample_vested_linearly_u64_overflow_violates_law3 :
    ¬ VaultLiveness vsrEco (fun s => s.engagedInVote = false) := by
  intro hLaw3
  let d0 : DepositEntry := {
    lockup := { startTs := 0, endTs := 365 * SECS_PER_DAY, kind := .daily }
    amountDeposited := 100000000000000000, amountInitiallyLocked := 100000000000000000
    isUsed := true, allowClawback := false, votingMintIdx := ⟨0, by omega⟩
  }
  let s : VsrState := {
    vault0 := 1, vault1 := 2, vault0Bal := 100000000000000000, vault1Bal := 0
    voterAuthority := 10, realmAuthority := 20, userBal0 := 0, userBal1 := 0, d0 := d0
    d1 := { lockup := { startTs := 0, endTs := 0, kind := .none }, amountDeposited := 0
            amountInitiallyLocked := 0, isUsed := false, allowClawback := false, votingMintIdx := ⟨1, by omega⟩ }
    engagedInVote := false, now := 185 * SECS_PER_DAY
  }
  have hInit : vsrInit s := ⟨⟨by decide, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.sub_le _ _, by decide⟩, rfl, rfl⟩
  have hPos : vsrEco.maturedClaim 10 1 s > 0 := by decide
  rcases hLaw3 s 10 1 (Reachable.init hInit) rfl hPos with ⟨a, s', hPerm, hStep, hRec⟩
  have hRecPos : (s'.userBal0 - s.userBal0) + (s'.userBal1 - s.userBal1) > 0 := Nat.lt_of_lt_of_le hPos hRec
  have hNone : d0.amountUnlockedChecked (185 * SECS_PER_DAY) = none := by decide
  cases a with
  | clawback _ _ _ => exact False.elim hPerm
  | advanceTime dt => simp only [vsrEco, vsrStep, Except.ok.injEq] at hStep; subst hStep; dsimp only at hRecPos; omega
  | resetLockup idx kind periods sig =>
      unfold vsrEco vsrStep stepResetLockup at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      by_cases h0 : (idx.val == 0) = true <;> (simp [h0] at hStep; subst hStep; dsimp only at hRecPos; omega)
  | deposit idx amount =>
      unfold vsrEco vsrStep stepDeposit at hStep; dsimp only at hStep
      by_cases hA : (amount == 0) = true
      · simp [hA] at hStep; subst hStep; omega
      · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hStep
        by_cases h0 : (idx.val == 0) = true
        · simp only [h0, ↓reduceIte] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
          cases hm : s.d0.vestedChecked s.now with
          | none => rw [hm] at hStep; cases hStep
          | some v => rw [hm] at hStep; injection hStep with hEq; subst hEq; dsimp only at hRecPos; omega
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
          cases hm : s.d1.vestedChecked s.now with
          | none => rw [hm] at hStep; cases hStep
          | some v => rw [hm] at hStep; injection hStep with hEq; subst hEq; dsimp only at hRecPos; omega
  | withdraw idx amount sig =>
      unfold vsrEco vsrStep stepWithdraw at hStep; dsimp only at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      by_cases h0 : (idx.val == 0) = true
      · simp only [h0, ↓reduceIte] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
        have hEqS : s.d0.amountUnlockedChecked s.now = none := hNone
        rw [hEqS] at hStep; cases hStep
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hStep
        have ⟨hC, _⟩ := ite_err_eq_ok hStep; exact hC (by simp [s])
def NoU64Overflow (s : VsrState) : Prop :=
  s.d0.amountInitiallyLocked * MAX_LOCKUP_PERIODS ≤ U64_MAX ∧ s.d0.lockup.periodsTotal ≤ MAX_LOCKUP_PERIODS ∧
  s.d1.amountInitiallyLocked * MAX_LOCKUP_PERIODS ≤ U64_MAX ∧ s.d1.lockup.periodsTotal ≤ MAX_LOCKUP_PERIODS
theorem amountUnlockedChecked_eq_math (d : DepositEntry) (currTs : Nat)
    (hNoOv : d.amountInitiallyLocked * MAX_LOCKUP_PERIODS ≤ U64_MAX)
    (hMaxP : d.lockup.periodsTotal ≤ MAX_LOCKUP_PERIODS)
    (hLock : d.amountLockedMath currTs ≤ d.amountDeposited) :
    d.amountUnlockedChecked currTs = some (d.amountUnlockedMath currTs) := by
  have hV : d.vestedChecked currTs = some (d.vestedMath currTs) := by
    unfold DepositEntry.vestedChecked DepositEntry.vestedMath; split; · rfl
    cases d.lockup.kind with
    | none | cliff | constant => rfl
    | daily | monthly =>
      unfold DepositEntry.vestedLinearlyChecked DepositEntry.vestedLinearlyMath; dsimp only
      split; · rfl
      split; · rfl
      rename_i h1 h2
      have hNotGt : ¬ (d.amountInitiallyLocked * d.lockup.periodCurrent currTs > U64_MAX) := by
        have := Nat.le_trans (Nat.mul_le_mul_left _ (show d.lockup.periodCurrent currTs ≤ MAX_LOCKUP_PERIODS by omega)) hNoOv
        omega
      simp [hNotGt]
  unfold DepositEntry.amountUnlockedChecked DepositEntry.amountLockedChecked
  rw [hV]; simp only [vestedMath_le_init d currTs, ↓reduceIte]
  change (if d.amountLockedMath currTs ≤ d.amountDeposited then some (d.amountUnlockedMath currTs) else none) = _
  simp [hLock]
theorem vsr_vault_liveness_when_safe (s : VsrState) (u v : Pubkey)
    (hInv : VsrInv s) (hNoOv : NoU64Overflow s) (hNotEng : s.engagedInVote = false)
    (hPos : vsrEco.maturedClaim u v s > 0) :
    ∃ a s', vsrEco.isPermissionless a ∧ vsrEco.sys.step s a = .ok s' ∧
      vsrEco.receivedValue u s s' ≥ vsrEco.maturedClaim u v s := by
  rcases hInv with ⟨hNe, hIdx0, hIdx1, hSolv0, hSolv1, hLock0, hLock1⟩
  rcases hNoOv with ⟨hOv0, hMp0, hOv1, hMp1⟩
  simp only [vsrEco] at hPos
  by_cases hu : u = s.voterAuthority
  · by_cases hv0 : v = s.vault0
    · by_cases hU : s.d0.isUsed = true
      · let amt := s.d0.amountUnlockedMath s.now
        let s' : VsrState := { s with vault0Bal := s.vault0Bal - amt, userBal0 := s.userBal0 + amt
                                      d0 := { s.d0 with amountDeposited := s.d0.amountDeposited - amt } }
        have hChk := amountUnlockedChecked_eq_math s.d0 s.now hOv0 hMp0 hLock0
        have hAmtLe : amt ≤ s.d0.amountDeposited := Nat.sub_le _ _
        refine ⟨.withdraw ⟨0, by omega⟩ amt true, s', trivial, ?_, ?_⟩
        · have h1 : ¬ (s.vault0Bal < amt) := by omega
          have h3 : ¬ (amt > s.d0.amountDeposited) := by omega
          simp [vsrEco, vsrStep, stepWithdraw, hNotEng, hU, hIdx0, hChk, h1, h3, s', amt]
        · simp [vsrEco, hu, hv0, hU, s', amt]
      · simp [hu, hv0, hU] at hPos
    · by_cases hv1 : v = s.vault1
      · by_cases hU : s.d1.isUsed = true
        · let amt := s.d1.amountUnlockedMath s.now
          let s' : VsrState := { s with vault1Bal := s.vault1Bal - amt, userBal1 := s.userBal1 + amt
                                        d1 := { s.d1 with amountDeposited := s.d1.amountDeposited - amt } }
          have hChk := amountUnlockedChecked_eq_math s.d1 s.now hOv1 hMp1 hLock1
          have hAmtLe : amt ≤ s.d1.amountDeposited := Nat.sub_le _ _
          refine ⟨.withdraw ⟨1, by omega⟩ amt true, s', trivial, ?_, ?_⟩
          · have h1 : ¬ (s.vault1Bal < amt) := by omega
            have h3 : ¬ (amt > s.d1.amountDeposited) := by omega
            simp [vsrEco, vsrStep, stepWithdraw, hNotEng, hU, hIdx1, hChk, h1, h3, s', amt]
          · simp [vsrEco, hu, hv1, hNe.symm, hU, s', amt]
        · simp [hu, hv1, hNe.symm, hU] at hPos
      · simp [hu, hv0, hv1] at hPos
  · simp [hu] at hPos
end Solana.Protocols.RealmsVsr
