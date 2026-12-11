/-
  Solana/Protocols/Clockwork/Global.lean — First-Principles Proofs & Machine-Checked
  Counterexamples for Clockwork Thread Automation (`CLoCKyJ6...`).
  Instantiates all 3 Universal Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`):
    - Proves 4 concrete counterexample theorems on `stepRaw` (CW-1, CW-2, CW-3, CW-4).
    - Proves all 3 Universal Laws on `stepHardened`.
-/

import Solana.Protocols.Clockwork.Shared

namespace Solana.Protocols.Clockwork

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. First-Principles Ecosystem & Machine-Checked Counterexamples (CW-1..CW-4) -/

def ATTACKER    : Pubkey := 10
def VICTIM_SIG  : Pubkey := 20
def VICTIM_AUTH : Pubkey := 30
def WORKER_0    : Pubkey := 40
def THREAD_0    : Pubkey := 50

def isPerm (attacker : Pubkey) : ClockworkAction → Prop
  | .threadCreate _ auth payer _ _ _ _ signers => auth = attacker ∧ payer = attacker ∧ ∀ k ∈ signers, k = attacker
  | .threadKickoff _ sig _ signers | .threadExec _ sig _ signers =>
      (sig = attacker ∧ ∀ k ∈ signers, k = attacker) ∨ (sig = VICTIM_SIG ∧ ∀ k ∈ signers, k = VICTIM_SIG)
  | .threadWithdraw _ auth _ _ signers | .threadDelete _ auth _ signers
  | .threadPause _ auth signers | .threadResume _ auth signers | .threadUpdate _ auth _ _ signers =>
      auth = attacker ∧ ∀ k ∈ signers, k = attacker
  | .attackerSweepOwned _ _ | .advanceSlot _ => True

def mkRawEco (initPred : ClockworkWorld → Prop) : DeFiEcosystem ClockworkWorld ClockworkAction where
  sys              := { init := initPred, step := stepRaw }
  isPermissionless := isPerm ATTACKER
  netValue         := fun u w => (w.wallets u).lamports + sumThreadsFor w.threads u w.threadKeys
  vaultBal         := fun w tPk => (w.threads tPk).lamports
  vaultLiabilities := fun w tPk => if (w.threads tPk).exists_ then MIN_RENT else 0
  maturedClaim     := fun u tPk w =>
    let t := w.threads tPk
    if t.exists_ ∧ !t.paused ∧ t.hasExecCtx ∧ t.nextIx = some (.selfThreadDelete u) then t.lamports else 0
  receivedValue    := fun u w w' => (w'.wallets u).lamports - (w.wallets u).lamports

/-- **COUNTEREXAMPLE CW-1 (CRITICAL — Law I `NoRiskFreeExtraction` Violated)**:
    `thread_exec.rs:88-107` injects `signatory` for `PAYER_PUBKEY` and only checks `data_is_empty()`.
    A malicious thread runs `system_program::assign(PAYER_PUBKEY, ATTACKER_PROGRAM_ID)` and sweeps 100% of `VICTIM_SIG`'s SOL. -/
theorem counterexample_cw1_payer_assign_violates_noExtraction :
    let w0 : ClockworkWorld := {
      threads := fun k => if k = THREAD_0 then {
          exists_ := true, authority := ATTACKER, lamports := 50_000, fee := 1_000, rateLimit := 10,
          hasInstructions := true, firstIx := .assignSignatory ATTACKER_PROGRAM_ID,
          nextIx := some (.assignSignatory ATTACKER_PROGRAM_ID), hasExecCtx := true, lastExecAt := 1 } else {}
      wallets := fun k =>
        if k = VICTIM_SIG then { owner := SYSTEM_PROGRAM_ID, lamports := 1_000_000 }
        else if k = ATTACKER then { owner := SYSTEM_PROGRAM_ID } else {}
      workers := fun k => if k = WORKER_0 then { exists_ := true, signatory := VICTIM_SIG, inPool0 := true } else {}
      threadKeys := [THREAD_0], slot := 1 }
    ¬ NoRiskFreeExtraction (mkRawEco (fun w => w = w0)) ATTACKER := by
  intro w0 hLaw; let eco := mkRawEco (fun w => w = w0)
  let wA := w0.setWallet VICTIM_SIG { owner := ATTACKER_PROGRAM_ID, lamports := 1_000_000 }
  let w1 := ((wA.setThread THREAD_0 {
      exists_ := true, authority := ATTACKER, lamports := 49_000, fee := 1_000, rateLimit := 10,
      hasInstructions := true, firstIx := .assignSignatory ATTACKER_PROGRAM_ID,
      hasExecCtx := true, lastExecAt := 1, execsSinceSlot := 1 }).setWallet VICTIM_SIG
      { owner := ATTACKER_PROGRAM_ID, lamports := 1_000_000 }).setWorker WORKER_0
      { exists_ := true, signatory := VICTIM_SIG, inPool0 := true, feeLamports := 1_000 }
  have h1 : eco.sys.step w0 (.threadExec THREAD_0 VICTIM_SIG WORKER_0 [VICTIM_SIG]) = .ok w1 := by
    simp [eco, mkRawEco, stepRaw, w1, wA, w0, ClockworkWorld.setThread, ClockworkWorld.setWallet,
          ClockworkWorld.setWorker, THREAD_0, VICTIM_SIG, WORKER_0, ATTACKER, ATTACKER_PROGRAM_ID, SYSTEM_PROGRAM_ID]; rfl
  let w2 := (w1.setWallet VICTIM_SIG { owner := ATTACKER_PROGRAM_ID }).setWallet ATTACKER
              { owner := SYSTEM_PROGRAM_ID, lamports := 1_000_000 }
  have h2 : eco.sys.step w1 (.attackerSweepOwned VICTIM_SIG ATTACKER) = .ok w2 := by
    simp [eco, mkRawEco, stepRaw, w2, w1, wA, w0, ClockworkWorld.setWallet, ClockworkWorld.setThread,
          ClockworkWorld.setWorker, VICTIM_SIG, ATTACKER, ATTACKER_PROGRAM_ID, SYSTEM_PROGRAM_ID]
  have hp1 : eco.isPermissionless (.threadExec THREAD_0 VICTIM_SIG WORKER_0 [VICTIM_SIG]) :=
    Or.inr ⟨rfl, fun k hk => by simp at hk; exact hk⟩
  have hp2 : eco.isPermissionless (.attackerSweepOwned VICTIM_SIG ATTACKER) := trivial
  have hLe := hLaw w0 w2 (Reachable.init rfl)
    (ReachablePermissionless.step (ReachablePermissionless.step ReachablePermissionless.refl hp1 h1) hp2 h2)
  simp [mkRawEco, w2, w1, wA, w0, ClockworkWorld.setWallet, ClockworkWorld.setThread,
        ClockworkWorld.setWorker, sumThreadsFor, ATTACKER, VICTIM_SIG, THREAD_0] at hLe

/-- **COUNTEREXAMPLE CW-2 (CRITICAL — Law I `NoRiskFreeExtraction` Violated)**:
    `thread_kickoff.rs:158-273` omits `hasExecCtx == false` on `Trigger::Slot`, omits
    `worker.has_one = signatory`, and pays `5_000` lamports even when `hasInstructions = false`. -/
theorem counterexample_cw2_kickoff_drain_violates_noExtraction :
    let w0 : ClockworkWorld := {
      threads := fun k => if k = THREAD_0 then {
          exists_ := true, authority := VICTIM_AUTH, lamports := 50_000, fee := 1_000, rateLimit := 1,
          trigger := .slot 1, hasExecCtx := true, lastExecAt := 1, execsSinceSlot := 1 } else {}
      wallets := fun k => if k = ATTACKER then { owner := SYSTEM_PROGRAM_ID } else {}
      workers := fun k => if k = WORKER_0 then { exists_ := true, signatory := VICTIM_SIG, inPool0 := true } else {}
      threadKeys := [THREAD_0], slot := 1 }
    ¬ NoRiskFreeExtraction (mkRawEco (fun w => w = w0)) ATTACKER := by
  intro w0 hLaw; let eco := mkRawEco (fun w => w = w0)
  let w1 := (w0.setThread THREAD_0 {
      exists_ := true, authority := VICTIM_AUTH, lamports := 45_000, fee := 1_000, rateLimit := 1,
      trigger := .slot 1, hasExecCtx := true, lastExecAt := 1 }).setWallet ATTACKER
      { owner := SYSTEM_PROGRAM_ID, lamports := 5_000 }
  have h1 : eco.sys.step w0 (.threadKickoff THREAD_0 ATTACKER WORKER_0 [ATTACKER]) = .ok w1 := by
    simp [eco, mkRawEco, stepRaw, triggerActiveRaw, w1, w0, ClockworkWorld.setThread, ClockworkWorld.setWallet,
          THREAD_0, ATTACKER, WORKER_0, TX_BASE_FEE_REIMBURSEMENT]; exact ⟨rfl, rfl⟩
  have hp1 : eco.isPermissionless (.threadKickoff THREAD_0 ATTACKER WORKER_0 [ATTACKER]) :=
    Or.inl ⟨rfl, fun k hk => by simp at hk; exact hk⟩
  have hLe := hLaw w0 w1 (Reachable.init rfl) (ReachablePermissionless.step ReachablePermissionless.refl hp1 h1)
  simp [mkRawEco, w1, w0, ClockworkWorld.setWallet, ClockworkWorld.setThread, sumThreadsFor, ATTACKER, VICTIM_AUTH, THREAD_0] at hLe

/-- **COUNTEREXAMPLE CW-3 (HIGH — Self-CPI Reentrancy + Missing `.reload()` Bypasses `rate_limit`)**:
    With `rateLimit = 1`, `thread_exec.rs:74-105,181-232` debits `2 * fee` (`2000` lamports)
    in a single slot while final `execsSinceSlot` is overwritten back to `1`. -/
theorem counterexample_cw3_reentrancy_bypasses_rate_limit :
    let w0 : ClockworkWorld := {
      threads := fun k => if k = THREAD_0 then {
          exists_ := true, authority := VICTIM_AUTH, lamports := 50_000, fee := 1_000,
          paused := false, rateLimit := 1, trigger := .now, hasInstructions := true,
          firstIx := .reenterExec WORKER_0, nextIx := some (.reenterExec WORKER_0),
          hasExecCtx := true, lastExecAt := 1, execsSinceSlot := 0 } else {}
      wallets := fun k => if k = VICTIM_SIG then { owner := SYSTEM_PROGRAM_ID, lamports := 10_000, dataIsEmpty := true } else {}
      workers := fun k => if k = WORKER_0 then { exists_ := true, signatory := VICTIM_SIG, inPool0 := true, feeLamports := 0 } else {}
      threadKeys := [THREAD_0], slot := 1 }
    ∃ w1, stepRaw w0 (.threadExec THREAD_0 VICTIM_SIG WORKER_0 [VICTIM_SIG]) = .ok w1 ∧
      (w1.workers WORKER_0).feeLamports = 2_000 ∧ (w1.threads THREAD_0).execsSinceSlot = 1 := by
  intro w0
  let wA := (w0.setThread THREAD_0 {
      exists_ := true, authority := VICTIM_AUTH, lamports := 49_000, fee := 1_000,
      paused := false, rateLimit := 1, trigger := .now, hasInstructions := true,
      firstIx := .reenterExec WORKER_0, nextIx := none, hasExecCtx := true, lastExecAt := 1, execsSinceSlot := 1 }).setWorker WORKER_0
      { exists_ := true, signatory := VICTIM_SIG, inPool0 := true, feeLamports := 1_000 }
  let w1 := ((wA.setThread THREAD_0 {
      exists_ := true, authority := VICTIM_AUTH, lamports := 48_000, fee := 1_000,
      paused := false, rateLimit := 1, trigger := .now, hasInstructions := true,
      firstIx := .reenterExec WORKER_0, nextIx := none, hasExecCtx := true, lastExecAt := 1, execsSinceSlot := 1 }).setWallet VICTIM_SIG
      { owner := SYSTEM_PROGRAM_ID, lamports := 10_000, dataIsEmpty := true }).setWorker WORKER_0
      { exists_ := true, signatory := VICTIM_SIG, inPool0 := true, feeLamports := 2_000 }
  refine ⟨w1, ?_, by simp [w1, ClockworkWorld.setWorker], by simp [w1, ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread]⟩
  simp [stepRaw, w1, wA, w0, ClockworkWorld.setThread, ClockworkWorld.setWallet, ClockworkWorld.setWorker,
        THREAD_0, VICTIM_SIG, WORKER_0]
  exact ⟨rfl, rfl⟩

/-- **COUNTEREXAMPLE CW-4 (HIGH — `ThreadResponse.close_to` Permanent Panic DoS)**:
    `thread_exec.rs:162-175,208-232` schedules `selfThreadDelete` which drains `thread.lamports`
    to `0`, causing the post-CPI `fee` debit (`0 - 1000`) to ALWAYS fail for any Pool-0 worker. -/
theorem counterexample_cw4_close_to_permanent_panic :
    let w0 : ClockworkWorld := {
      threads := fun k => if k = THREAD_0 then {
          exists_ := true, authority := VICTIM_AUTH, lamports := 50_000, fee := 1_000,
          paused := false, rateLimit := 10, trigger := .now, hasInstructions := true,
          firstIx := .selfThreadDelete VICTIM_AUTH, nextIx := some (.selfThreadDelete VICTIM_AUTH),
          hasExecCtx := true, lastExecAt := 1, execsSinceSlot := 0 } else {}
      wallets := fun k => if k = VICTIM_SIG then { owner := SYSTEM_PROGRAM_ID, lamports := 10_000, dataIsEmpty := true } else {}
      workers := fun k => if k = WORKER_0 then { exists_ := true, signatory := VICTIM_SIG, inPool0 := true, feeLamports := 0 } else {}
      threadKeys := [THREAD_0], slot := 1 }
    ∀ sig signers w1, stepRaw w0 (.threadExec THREAD_0 sig WORKER_0 signers) ≠ .ok w1 := by
  intro w0 sig signers w1 hOk
  unfold stepRaw at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  by_cases hs : sig = VICTIM_SIG <;> by_cases ha : sig = VICTIM_AUTH <;>
    (simp only [VICTIM_SIG, VICTIM_AUTH] at hs ha;
     simp [hs, ha, w0, THREAD_0, WORKER_0, VICTIM_AUTH, VICTIM_SIG, ClockworkWorld.setWallet, ClockworkWorld.setThread] at hOk)

/-! ### 2. Hardened Invariant & Proofs of ALL 3 Universal First-Principles Laws -/

def HardenedInv (w : ClockworkWorld) : Prop :=
  w.threadKeys.Nodup ∧
  (∀ tPk, (w.threads tPk).exists_ = true → tPk ∈ w.threadKeys) ∧
  (∀ tPk, (w.threads tPk).exists_ = true → (w.threads tPk).lamports ≥ MIN_RENT) ∧
  (∀ k, (w.wallets k).owner ≠ ATTACKER_PROGRAM_ID) ∧
  (∀ wkPk, (w.workers wkPk).exists_ = true → (w.workers wkPk).signatory ≠ ATTACKER) ∧
  (w.workers WORKER_0).exists_ = true ∧ (w.workers WORKER_0).signatory = VICTIM_SIG

theorem stepHardened_preserves {w w' : ClockworkWorld} {act : ClockworkAction}
    (hInv : HardenedInv w) (hOk : stepHardened w act = .ok w') :
    HardenedInv w' := by
  rcases hInv with ⟨hNd, hMem, hRent, hOwn, hWkSig, hW0Ex, hW0Sig⟩
  cases act with
  | threadCreate tPk auth payer amount hasIxs ix trig signers =>
      unfold stepHardened at hOk; dsimp only at hOk
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hw'; subst hw'
      refine ⟨by by_cases hm : tPk ∈ w.threadKeys <;> simp [hm, hNd], ?_, ?_, ?_, hWkSig, hW0Ex, hW0Sig⟩
      · intro k hk; dsimp only [ClockworkWorld.setThread, ClockworkWorld.setWallet] at hk ⊢
        by_cases hkt : k = tPk
        · subst hkt; split <;> simp_all
        · simp only [hkt, ↓reduceIte] at hk; by_cases hm : tPk ∈ w.threadKeys <;> simp [hm, hMem k hk]
      · intro k hk; dsimp only [ClockworkWorld.setThread, ClockworkWorld.setWallet] at hk ⊢
        by_cases hkt : k = tPk; · subst hkt; simp
        · simp only [hkt, ↓reduceIte] at hk ⊢; exact hRent k hk
      · intro k; dsimp only [ClockworkWorld.setThread, ClockworkWorld.setWallet]; by_cases hkp : k = payer <;> simp [hkp, hOwn]
  | threadKickoff tPk sig workerPk signers =>
      unfold stepHardened at hOk; dsimp only at hOk
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hw'; subst hw'
      refine ⟨hNd, ?_, ?_, ?_, hWkSig, hW0Ex, hW0Sig⟩
      · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk
        by_cases hkt : k = tPk; · subst hkt; simp only [↓reduceIte] at hk; exact hMem k hk
        · simp only [hkt, ↓reduceIte] at hk; exact hMem k hk
      · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk ⊢
        by_cases hkt : k = tPk; · subst hkt; simp; omega
        · simp only [hkt, ↓reduceIte] at hk ⊢; exact hRent k hk
      · intro k; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread]; by_cases hks : k = sig <;> simp [hks, hOwn]
  | threadExec tPk sig workerPk signers =>
      unfold stepHardened at hOk; dsimp only at hOk
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      cases hNxt : (w.threads tPk).nextIx with
      | none => simp [hNxt] at hOk
      | some ix =>
          simp only [hNxt] at hOk
          cases ix with
          | reenterExec _ => simp at hOk
          | assignSignatory _ => simp at hOk
          | selfThreadDelete closeTo =>
              esplit hOk; injection hOk with hw'; subst hw'
              refine ⟨hNd, ?_, ?_, ?_, hWkSig, hW0Ex, hW0Sig⟩
              · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk
                by_cases hkt : k = tPk; · simp [hkt] at hk
                · simp only [hkt, ↓reduceIte] at hk; exact hMem k hk
              · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk ⊢
                by_cases hkt : k = tPk; · simp [hkt] at hk
                · simp only [hkt, ↓reduceIte] at hk ⊢; exact hRent k hk
              · intro k; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread]; by_cases hkc : k = closeTo <;> simp [hkc, hOwn]
          | noop closeTo =>
              dsimp only at hOk; have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
              injection hOk with hw'; subst hw'
              refine ⟨hNd, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro k hk; dsimp only [ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk
                by_cases hkt : k = tPk; · subst hkt; simp only [↓reduceIte] at hk; exact hMem k hk
                · simp only [hkt, ↓reduceIte] at hk; exact hMem k hk
              · intro k hk; dsimp only [ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk ⊢
                by_cases hkt : k = tPk; · subst hkt; simp only [↓reduceIte]; omega
                · simp only [hkt, ↓reduceIte] at hk ⊢; exact hRent k hk
              · intro k; dsimp only [ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread]; by_cases hks : k = sig <;> simp [hks, hOwn]
              · intro k hk; dsimp only [ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk ⊢
                by_cases hkw : k = workerPk; · subst hkw; simp only [↓reduceIte] at hk ⊢; exact hWkSig k hk
                · simp only [hkw, ↓reduceIte] at hk ⊢; exact hWkSig k hk
              · dsimp only [ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread]
                by_cases hw : WORKER_0 = workerPk; · subst hw; simp [hW0Ex]
                · simp [hw, hW0Ex]
              · dsimp only [ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread]
                by_cases hw : WORKER_0 = workerPk; · subst hw; simp [hW0Sig]
                · simp [hw, hW0Sig]
  | threadWithdraw tPk auth payTo amount signers =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hw'; subst hw'
      refine ⟨hNd, ?_, ?_, ?_, hWkSig, hW0Ex, hW0Sig⟩
      · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk
        by_cases hkt : k = tPk; · subst hkt; simp only [↓reduceIte] at hk; exact hMem k hk
        · simp only [hkt, ↓reduceIte] at hk; exact hMem k hk
      · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk ⊢
        by_cases hkt : k = tPk; · subst hkt; simp; omega
        · simp only [hkt, ↓reduceIte] at hk ⊢; exact hRent k hk
      · intro k; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread]; by_cases hkp : k = payTo <;> simp [hkp, hOwn]
  | threadDelete tPk auth closeTo signers =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hw'; subst hw'
      refine ⟨hNd, ?_, ?_, ?_, hWkSig, hW0Ex, hW0Sig⟩
      · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk
        by_cases hkt : k = tPk; · simp [hkt] at hk
        · simp only [hkt, ↓reduceIte] at hk; exact hMem k hk
      · intro k hk; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread] at hk ⊢
        by_cases hkt : k = tPk; · simp [hkt] at hk
        · simp only [hkt, ↓reduceIte] at hk ⊢; exact hRent k hk
      · intro k; dsimp only [ClockworkWorld.setWallet, ClockworkWorld.setThread]; by_cases hkc : k = closeTo <;> simp [hkc, hOwn]
  | threadPause tPk auth signers | threadResume tPk auth signers | threadUpdate tPk auth _ _ signers =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; injection hOk with hw'; subst hw'
      refine ⟨hNd, ?_, ?_, hOwn, hWkSig, hW0Ex, hW0Sig⟩
      · intro k hk; dsimp only [ClockworkWorld.setThread] at hk
        by_cases hkt : k = tPk; · subst hkt; simp only [↓reduceIte] at hk; exact hMem k hk
        · simp only [hkt, ↓reduceIte] at hk; exact hMem k hk
      · intro k hk; dsimp only [ClockworkWorld.setThread] at hk ⊢
        by_cases hkt : k = tPk; · subst hkt; simp only [↓reduceIte] at hk ⊢; exact hRent k hk
        · simp only [hkt, ↓reduceIte] at hk ⊢; exact hRent k hk
  | attackerSweepOwned acct dst =>
      unfold stepHardened at hOk; dsimp only at hOk; have hCond := (ite_err_eq_ok hOk).1
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hCond
      exact absurd (Decidable.not_not.mp hCond.1) (hOwn acct)
  | advanceSlot delta =>
      unfold stepHardened at hOk; injection hOk with hw'; subst hw'
      exact ⟨hNd, hMem, hRent, hOwn, hWkSig, hW0Ex, hW0Sig⟩

def hardenedEco (initPred : ClockworkWorld → Prop) : DeFiEcosystem ClockworkWorld ClockworkAction where
  sys              := { init := initPred, step := stepHardened }
  isPermissionless := isPerm ATTACKER
  netValue         := fun u w => (w.wallets u).lamports + sumThreadsFor w.threads u w.threadKeys
  vaultBal         := fun w tPk => (w.threads tPk).lamports
  vaultLiabilities := fun w tPk => if (w.threads tPk).exists_ then MIN_RENT else 0
  maturedClaim     := fun u tPk w =>
    let t := w.threads tPk
    if t.exists_ ∧ !t.paused ∧ t.hasExecCtx ∧ t.authority = u ∧
       t.nextIx = some (.selfThreadDelete u) ∧
       (t.lastExecAt ≠ w.slot ∨ t.execsSinceSlot < t.rateLimit)
    then t.lamports else 0
  receivedValue    := fun u w w' => (w'.wallets u).lamports - (w.wallets u).lamports

/-- **Law II (`GlobalVaultSolvency`) — PROVED for Hardened Clockwork**. -/
theorem hardened_globalVaultSolvency (initPred : ClockworkWorld → Prop)
    (hInit : ∀ w, initPred w → HardenedInv w) :
    GlobalVaultSolvency (hardenedEco initPred) := by
  apply globalVaultSolvency_of_inv (hardenedEco initPred) HardenedInv hInit
    (fun _ _ _ h1 h2 => stepHardened_preserves h1 h2)
  intro w tPk hInv; simp only [hardenedEco]
  by_cases hx : (w.threads tPk).exists_ = true
  · simp [hx]; exact hInv.2.2.1 tPk hx
  · simp [hx]

/-- **Law I (`NoRiskFreeExtraction`) — PROVED for Hardened Clockwork**. -/
theorem hardened_noRiskFreeExtraction (initPred : ClockworkWorld → Prop)
    (hInit : ∀ w, initPred w → HardenedInv w) :
    NoRiskFreeExtraction (hardenedEco initPred) ATTACKER := by
  apply noRiskFreeExtraction_of_step (hardenedEco initPred) HardenedInv ATTACKER
    (inductive_invariant _ HardenedInv hInit (fun _ _ _ h1 h2 => stepHardened_preserves h1 h2))
    (fun _ _ _ h1 h2 => stepHardened_preserves h1 h2)
  intro w act w' hInv hPerm hOk
  dsimp only [hardenedEco] at hOk
  rcases hInv with ⟨hNd, hMem, _, hOwn, hWkSig, _, _⟩
  cases act with
  | threadCreate tPk auth payer amount hasIxs ix trig signers =>
      rcases hPerm with ⟨rfl, rfl, _⟩
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hNotEx : (w.threads tPk).exists_ = false := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      injection hOk with hw'; subst hw'
      simp only [hardenedEco, ClockworkWorld.setThread, ClockworkWorld.setWallet, ↓reduceIte]
      by_cases hm : tPk ∈ w.threadKeys
      · simp only [hm, ↓reduceIte]
        have hUpd := sumThreadsFor_update_mem w.threads ATTACKER tPk
          { exists_ := true, authority := ATTACKER, lamports := amount + MIN_RENT, fee := MINIMUM_FEE,
            paused := false, rateLimit := 100, trigger := trig, hasInstructions := hasIxs, firstIx := ix,
            nextIx := none, hasExecCtx := false, lastExecAt := 0, execsSinceSlot := 0 } w.threadKeys hNd hm
        simp only [hNotEx, Bool.false_eq_true, false_and, ↓reduceIte, true_and] at hUpd; omega
      · simp only [hm, ↓reduceIte, sumThreadsFor, true_and]
        rw [sumThreadsFor_update_not_mem w.threads ATTACKER tPk _ w.threadKeys hm]; omega
  | threadKickoff tPk sig workerPk signers =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk
      have hBoth := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hBoth
      have hSigEq : (w.workers workerPk).signatory = sig := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hw'; subst hw'
      have hSigNe : sig ≠ ATTACKER := hSigEq ▸ hWkSig workerPk hBoth.2
      simp only [hardenedEco, ClockworkWorld.setWallet, ClockworkWorld.setThread, Ne.symm hSigNe, ↓reduceIte]
      apply Nat.add_le_add_left; apply sumThreadsFor_setThread_le _ _ _ _ _ hNd (hMem tPk hBoth.1)
      · rfl
      · rfl
      · exact Nat.sub_le _ _
  | threadExec tPk sig workerPk signers =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk
      have hBoth := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hBoth
      have hSigEq : (w.workers workerPk).signatory = sig := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; esplit hOk
      have hSigNe : sig ≠ ATTACKER := hSigEq ▸ hWkSig workerPk hBoth.2
      cases hNxt : (w.threads tPk).nextIx with
      | none => simp [hNxt] at hOk
      | some ix =>
          simp only [hNxt] at hOk
          cases ix with
          | reenterExec _ => simp at hOk
          | assignSignatory _ => simp at hOk
          | selfThreadDelete closeTo =>
              have hClose : closeTo = (w.threads tPk).authority := Decidable.not_not.mp (ite_err_eq_ok hOk).1
              replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hw'; subst hw'
              have hUpd := sumThreadsFor_update_mem w.threads ATTACKER tPk
                { (w.threads tPk) with exists_ := false, lamports := 0, nextIx := none } w.threadKeys hNd (hMem tPk hBoth.1)
              simp only [hardenedEco, ClockworkWorld.setWallet, ClockworkWorld.setThread]
              simp only [hBoth.1, true_and, Bool.false_eq_true, false_and, ↓reduceIte] at hUpd
              by_cases hA : ATTACKER = closeTo
              · rw [← hA] at hClose; simp only [← hA, ← hClose, ↓reduceIte] at hUpd ⊢; omega
              · simp only [hA, ↓reduceIte]; split at hUpd <;> omega
          | noop closeTo =>
              dsimp only at hOk; esplit hOk; injection hOk with hw'; subst hw'
              simp only [hardenedEco, ClockworkWorld.setWorker, ClockworkWorld.setWallet, ClockworkWorld.setThread, Ne.symm hSigNe, ↓reduceIte]
              apply Nat.add_le_add_left; apply sumThreadsFor_setThread_le _ _ _ _ _ hNd (hMem tPk hBoth.1) <;> try rfl
              exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  | threadWithdraw tPk auth payTo amount signers =>
      rcases hPerm with ⟨rfl, _⟩
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk
      have hAuth := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at hAuth
      have hAuthEq : (w.threads tPk).authority = ATTACKER := Decidable.not_not.mp hAuth.2
      have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hw'; subst hw'
      have hUpd := sumThreadsFor_update_mem w.threads ATTACKER tPk
        { (w.threads tPk) with lamports := (w.threads tPk).lamports - amount } w.threadKeys hNd (hMem tPk hAuth.1)
      simp only [hardenedEco, ClockworkWorld.setWallet, ClockworkWorld.setThread, hAuth.1, hAuthEq, and_self, ↓reduceIte] at hUpd ⊢
      by_cases hp : ATTACKER = payTo
      · rw [← hp]; simp only [↓reduceIte]; omega
      · simp only [hp, ↓reduceIte]; omega
  | threadDelete tPk auth closeTo signers =>
      rcases hPerm with ⟨rfl, _⟩
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk
      have hAuth := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at hAuth
      have hAuthEq : ATTACKER = (w.threads tPk).authority := Decidable.not_not.mp hAuth.2
      injection hOk with hw'; subst hw'
      have hUpd := sumThreadsFor_update_mem w.threads ATTACKER tPk
        { (w.threads tPk) with exists_ := false, lamports := 0, nextIx := none } w.threadKeys hNd (hMem tPk hAuth.1)
      simp only [hardenedEco, ClockworkWorld.setWallet, ClockworkWorld.setThread, hAuth.1, ← hAuthEq, and_self, Bool.false_eq_true, false_and, ↓reduceIte] at hUpd ⊢
      by_cases hc : ATTACKER = closeTo
      · rw [← hc]; simp only [↓reduceIte]; omega
      · simp only [hc, ↓reduceIte]; omega
  | threadPause tPk auth signers | threadResume tPk auth signers | threadUpdate tPk auth _ _ signers =>
      unfold stepHardened at hOk; dsimp only at hOk
      have hC := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at hC
      injection hOk with hw'; subst hw'; simp only [hardenedEco, ClockworkWorld.setThread]
      apply Nat.add_le_add_left; apply sumThreadsFor_setThread_le _ _ _ _ _ hNd (hMem tPk hC.1.2) <;> try rfl
      exact Nat.le_refl _
  | attackerSweepOwned acct dst =>
      unfold stepHardened at hOk; dsimp only at hOk
      have hC := (ite_err_eq_ok hOk).1
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hC
      exact absurd (Decidable.not_not.mp hC.1) (hOwn acct)
  | advanceSlot delta =>
      unfold stepHardened at hOk; injection hOk with hw'; subst hw'; exact Nat.le_refl _

/-- **Law III (`VaultLiveness`) — PROVED for Hardened Clockwork**:
    Every unpaused thread scheduled with `close_to` (`selfThreadDelete u`) has a succeeding
    permissionless `threadExec` delivering `t.lamports ≥ maturedClaim`. -/
theorem hardened_vaultLiveness (initPred : ClockworkWorld → Prop)
    (hInit : ∀ w, initPred w → HardenedInv w) :
    VaultLiveness (hardenedEco initPred) (fun _ => True) := by
  apply vaultLiveness_of_inv (hardenedEco initPred) HardenedInv (fun _ => True) hInit
    (fun _ _ _ h1 h2 => stepHardened_preserves h1 h2)
  intro w u tPk hInv _ hPos
  rcases hInv with ⟨_, _, _, _, _, hW0Ex, hW0Sig⟩
  simp only [hardenedEco] at hPos
  split at hPos
  · rename_i hCond
    rcases hCond with ⟨hEx, hNotPaused, hExecCtx, hAuth, hNxt, hRate⟩
    have hPausedF : (w.threads tPk).paused = false := by revert hNotPaused; cases (w.threads tPk).paused <;> simp
    have hNotRateF : ((w.threads tPk).lastExecAt = w.slot && (w.threads tPk).execsSinceSlot ≥ (w.threads tPk).rateLimit) = false := by
      cases hRate with
      | inl hNe => simp [hNe]
      | inr hLt => simp [Nat.not_le_of_lt hLt]
    let w1 := w.setThread tPk { (w.threads tPk) with exists_ := false, lamports := 0, nextIx := none }
    let w' := w1.setWallet u { (w.wallets u) with lamports := (w.wallets u).lamports + (w.threads tPk).lamports }
    refine ⟨.threadExec tPk VICTIM_SIG WORKER_0 [VICTIM_SIG], w',
            Or.inr ⟨rfl, fun k hk => by simp at hk; exact hk⟩, ?_, ?_⟩
    · simp only [hardenedEco, stepHardened, List.mem_singleton, decide_true, Bool.not_true,
                 Bool.false_eq_true, ↓reduceIte, hEx, hW0Ex, Bool.false_or, hW0Sig, ne_eq,
                 not_true_eq_false, hPausedF, hExecCtx, hNotRateF, hNxt, hAuth, w', w1]
    · simp only [hardenedEco, w', w1, ClockworkWorld.setWallet, ClockworkWorld.setThread, ↓reduceIte,
                 hEx, hNotPaused, hExecCtx, hAuth, hNxt, hRate, and_self]
      omega
  · omega

end Solana.Protocols.Clockwork
