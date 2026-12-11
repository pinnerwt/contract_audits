/-
  Solana/Protocols/BonfidaVesting/Global.lean — First-Principles Proofs & Counterexamples
  for Bonfida Token Vesting (`token-vesting` / `VestingbGKPFXCWuBvfkegQfZyiNwAJb9Ss623VQ5DA`).
  Instantiates all 3 Universal Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`):
    - Proves 4 concrete counterexample theorems on the 1:1 verbatim `stepVesting` (BV-1, BV-2, BV-3).
    - Proves all 3 Universal Laws on the minimally patched `stepVestingHardened`.
-/

import Solana.Protocols.BonfidaVesting.Shared

namespace Solana.Protocols.BonfidaVesting

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. First-Principles Ecosystem & Machine-Checked Counterexamples (BV-1, BV-2, BV-3) -/

def isPerm (attacker : Pubkey) : VestingAction → Prop
  | .init _ _ => True
  | .create _ _ _ _ srcOwner _ _ _ _ signers => ∀ k ∈ signers, k = attacker ∧ srcOwner = attacker
  | .unlock _ _ _ _ _ => True
  | .changeDestination _ _ _ curDstOwner _ signers => ∀ k ∈ signers, k = attacker ∧ curDstOwner = attacker
  | .advanceClock _ => True

def ATTACKER       : Pubkey := 10
def ATTACKER_ATA   : Pubkey := 11
def FAKE_SRC       : Pubkey := 12
def FAKE_PROG      : Pubkey := 999
def MINT_A         : Pubkey := 50
def VAULT_0        : Pubkey := 60
def VICTIM_ATA     : Pubkey := 70
def WALLET_NON_SPL : Pubkey := 80

def rawInitWorld (vaultBal : Nat) (vaultProg : Pubkey) : VestingWorld :=
  { vestings := fun _ => {}
    tokens := fun k =>
      if k = VAULT_0 then { programOwner := vaultProg, initialized := true, mint := MINT_A, owner := vestingPda 0, amount := vaultBal }
      else if k = ATTACKER_ATA then { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := MINT_A, owner := ATTACKER, amount := 0 }
      else if k = FAKE_SRC then { programOwner := FAKE_PROG, initialized := true, mint := MINT_A, owner := ATTACKER, amount := 1_000_000 }
      else if k = VICTIM_ATA then { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := MINT_A, owner := 20, amount := 1_000_000 }
      else {}
    vaultOf := fun _ => VAULT_0, pdas := [], clock := 100 }

def mkRawEco (initPred : VestingWorld → Prop) (attacker : Pubkey) : DeFiEcosystem VestingWorld VestingAction :=
  { sys := { init := initPred, step := stepVesting }, isPermissionless := isPerm attacker
    netValue := fun u s => if u = ATTACKER then (s.tokens ATTACKER_ATA).amount else 0
    vaultBal := fun s v => (s.tokens (s.vaultOf v)).amount
    vaultLiabilities := fun s v => if (s.vestings v).initialized then sumSchedules (s.vestings v).schedules else 0
    maturedClaim := fun u v s =>
      let va := s.vestings v
      if va.initialized ∧ (s.tokens va.destination).owner = u then maturedAmount s.clock va.schedules else 0
    receivedValue := fun u s s' =>
      if u = ATTACKER then (s'.tokens ATTACKER_ATA).amount - (s.tokens ATTACKER_ATA).amount
      else (s'.tokens VICTIM_ATA).amount - (s.tokens VICTIM_ATA).amount }

/-- **COUNTEREXAMPLE 1 (BV-1 — Law II `GlobalVaultSolvency` Violated)**:
    `FAKE_PROG` in `process_create` (`processor.rs:82,164-181`) creates a 0-backed vesting contract. -/
theorem counterexample_bv1_unbacked_violates_solvency :
    ¬ GlobalVaultSolvency (mkRawEco (fun s => s = rawInitWorld 0 SPL_TOKEN_PROGRAM_ID) ATTACKER) := by
  intro hSolv; let s0 := rawInitWorld 0 SPL_TOKEN_PROGRAM_ID; let eco := mkRawEco (fun s => s = s0) ATTACKER
  let s1 := { (s0.setVesting (vestingPda 0) { allocated := true, numSlots := 1 }) with pdas := [vestingPda 0] }
  have h1 : eco.sys.step s0 (.init 0 1) = .ok s1 := by simp [eco, mkRawEco, stepVesting, s1, s0, rawInitWorld, vestingPda]
  let sch := [Schedule.mk 0 1_000_000]
  let s2 := s1.setVesting (vestingPda 0) { allocated := true, numSlots := 1, initialized := true, destination := ATTACKER_ATA, mint := MINT_A, schedules := sch }
  have h2 : eco.sys.step s1 (.create 0 FAKE_PROG (vestingPda 0) VAULT_0 ATTACKER FAKE_SRC ATTACKER_ATA MINT_A sch [ATTACKER]) = .ok s2 := by
    simp [eco, mkRawEco, stepVesting, s2, s1, s0, rawInitWorld, VestingWorld.setVesting, vestingPda, checkedSumSchedules, checkedSumAux, sch, U64_MAX, FAKE_PROG, SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_2022_PROGRAM_ID, VAULT_0, FAKE_SRC, ATTACKER, ATTACKER_ATA, MINT_A]
  have hBound := hSolv s2 (vestingPda 0) (Reachable.step (Reachable.step (Reachable.init rfl) h1) h2)
  simp [mkRawEco, s2, s1, s0, rawInitWorld, VestingWorld.setVesting, sch, sumSchedules, VAULT_0] at hBound

/-- **COUNTEREXAMPLE 2 (BV-1 + BV-3 — Law I `NoRiskFreeExtraction` Violated)**:
    Pre-funded vault stolen permissionlessly via `Init` + `Create(FAKE_PROG)` + `Unlock`. -/
theorem counterexample_bv1_prefunded_theft_violates_noExtraction :
    ¬ NoRiskFreeExtraction (mkRawEco (fun s => s = rawInitWorld 1_000_000 SPL_TOKEN_PROGRAM_ID) ATTACKER) ATTACKER := by
  intro hLaw; let s0 := rawInitWorld 1_000_000 SPL_TOKEN_PROGRAM_ID; let eco := mkRawEco (fun s => s = s0) ATTACKER
  let s1 := { (s0.setVesting (vestingPda 0) { allocated := true, numSlots := 1 }) with pdas := [vestingPda 0] }
  have h1 : eco.sys.step s0 (.init 0 1) = .ok s1 := by simp [eco, mkRawEco, stepVesting, s1, s0, rawInitWorld, vestingPda]
  let sch := [Schedule.mk 0 1_000_000]
  let s2 := s1.setVesting (vestingPda 0) { allocated := true, numSlots := 1, initialized := true, destination := ATTACKER_ATA, mint := MINT_A, schedules := sch }
  have h2 : eco.sys.step s1 (.create 0 FAKE_PROG (vestingPda 0) VAULT_0 ATTACKER FAKE_SRC ATTACKER_ATA MINT_A sch [ATTACKER]) = .ok s2 := by
    simp [eco, mkRawEco, stepVesting, s2, s1, s0, rawInitWorld, VestingWorld.setVesting, vestingPda, checkedSumSchedules, checkedSumAux, sch, U64_MAX, FAKE_PROG, SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_2022_PROGRAM_ID, VAULT_0, FAKE_SRC, ATTACKER, ATTACKER_ATA, MINT_A]
  let s3_tok := (s2.setToken VAULT_0 { (s2.tokens VAULT_0) with amount := 0 }).setToken ATTACKER_ATA { (s2.tokens ATTACKER_ATA) with amount := 1_000_000 }
  let s3 := s3_tok.setVesting (vestingPda 0) { allocated := true, numSlots := 1, initialized := true, destination := ATTACKER_ATA, mint := MINT_A, schedules := [Schedule.mk 0 0] }
  have h3 : eco.sys.step s2 (.unlock 0 SPL_TOKEN_PROGRAM_ID (vestingPda 0) VAULT_0 ATTACKER_ATA) = .ok s3 := by
    simp [eco, mkRawEco, stepVesting, splTransfer, s3, s3_tok, s2, s1, s0, rawInitWorld, VestingWorld.setVesting, VestingWorld.setToken, vestingPda, maturedAmount, zeroMatured, sch, SPL_TOKEN_PROGRAM_ID, VAULT_0, ATTACKER_ATA, ATTACKER, MINT_A]
  have hp1 : eco.isPermissionless (.init 0 1) := trivial
  have hp2 : eco.isPermissionless (.create 0 FAKE_PROG (vestingPda 0) VAULT_0 ATTACKER FAKE_SRC ATTACKER_ATA MINT_A sch [ATTACKER]) := by intro k hk; simp at hk; exact ⟨hk, rfl⟩
  have hp3 : eco.isPermissionless (.unlock 0 SPL_TOKEN_PROGRAM_ID (vestingPda 0) VAULT_0 ATTACKER_ATA) := trivial
  have hLe := hLaw s0 s3 (Reachable.init rfl) (ReachablePermissionless.step (ReachablePermissionless.step (ReachablePermissionless.step ReachablePermissionless.refl hp1 h1) hp2 h2) hp3 h3)
  simp [mkRawEco, s3, s3_tok, s2, s1, s0, rawInitWorld, VestingWorld.setVesting, VestingWorld.setToken, ATTACKER, ATTACKER_ATA, VAULT_0] at hLe

/-- **COUNTEREXAMPLE 3 (BV-1 — Token-2022 Permanent Freeze, Law III Violated)**:
    Token-2022 accepted in `process_create` is permanently rejected in `process_unlock` (`processor.rs:204`). -/
theorem counterexample_bv1_token2022_permanent_freeze :
    let s0 : VestingWorld :=
      { vestings := fun k => if k = vestingPda 0 then { allocated := true, numSlots := 1, initialized := true, destination := VICTIM_ATA, mint := MINT_A, schedules := [Schedule.mk 0 1_000_000] } else {}
        tokens := fun k => if k = VAULT_0 then { programOwner := SPL_TOKEN_2022_PROGRAM_ID, initialized := true, mint := MINT_A, owner := vestingPda 0, amount := 1_000_000 } else {}
        vaultOf := fun _ => VAULT_0, pdas := [vestingPda 0], clock := 100 }
    ∀ prog vPk vtPk dstPk s', stepVesting s0 (.unlock 0 prog vPk vtPk dstPk) ≠ .ok s' := by
  intro s0 prog vPk vtPk dstPk s' hOk; unfold stepVesting at hOk; dsimp only at hOk
  by_cases hv : vestingPda 0 = vPk
  · subst hv; by_cases hp : prog = SPL_TOKEN_PROGRAM_ID
    · subst hp; by_cases hd : dstPk = VICTIM_ATA
      · subst hd; by_cases hvt : vtPk = VAULT_0
        · subst hvt; simp [s0, maturedAmount, splTransfer, SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_2022_PROGRAM_ID, VAULT_0, VICTIM_ATA] at hOk
        · simp [s0, hvt] at hOk
      · simp [s0, Ne.symm hd] at hOk
    · simp [hp] at hOk
  · simp [hv] at hOk

/-- **COUNTEREXAMPLE 4 (BV-2 — `ChangeDestination` Permanent Freeze)**:
    Setting `newDstPk = WALLET_NON_SPL` succeeds (`processor.rs:313`) and permanently bricks `Unlock` and `ChangeDestination`. -/
theorem counterexample_bv2_change_dest_permanent_freeze :
    let s0 : VestingWorld :=
      { vestings := fun k => if k = vestingPda 0 then { allocated := true, numSlots := 1, initialized := true, destination := VICTIM_ATA, mint := MINT_A, schedules := [Schedule.mk 0 1_000_000] } else {}
        tokens := fun k =>
          if k = VAULT_0 then { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := MINT_A, owner := vestingPda 0, amount := 1_000_000 }
          else if k = VICTIM_ATA then { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := MINT_A, owner := 20, amount := 0 }
          else {}
        vaultOf := fun _ => VAULT_0, pdas := [vestingPda 0], clock := 100 }
    ∃ s1, stepVesting s0 (.changeDestination 0 (vestingPda 0) VICTIM_ATA 20 WALLET_NON_SPL [20]) = .ok s1 ∧
      (∀ prog vPk vtPk dstPk s', stepVesting s1 (.unlock 0 prog vPk vtPk dstPk) ≠ .ok s') ∧
      (∀ vPk cPk cOwn nPk sigs s', stepVesting s1 (.changeDestination 0 vPk cPk cOwn nPk sigs) ≠ .ok s') := by
  intro s0
  let s1 := s0.setVesting (vestingPda 0) { allocated := true, numSlots := 1, initialized := true, destination := WALLET_NON_SPL, mint := MINT_A, schedules := [Schedule.mk 0 1_000_000] }
  refine ⟨s1, by simp [stepVesting, s1, s0, VestingWorld.setVesting, VICTIM_ATA, VAULT_0], ?_, ?_⟩
  · intro prog vPk vtPk dstPk s' hOk; unfold stepVesting at hOk; dsimp only at hOk
    by_cases hv : vestingPda 0 = vPk
    · subst hv; by_cases hp : prog = SPL_TOKEN_PROGRAM_ID
      · subst hp; by_cases hd : dstPk = WALLET_NON_SPL
        · subst hd; by_cases hvt : vtPk = VAULT_0
          · subst hvt; simp [s1, s0, VestingWorld.setVesting, maturedAmount, splTransfer, SPL_TOKEN_PROGRAM_ID, VAULT_0, VICTIM_ATA, WALLET_NON_SPL] at hOk
          · by_cases hvt2 : vtPk = VICTIM_ATA
            · subst hvt2; simp [s1, s0, VestingWorld.setVesting, VAULT_0, VICTIM_ATA, vestingPda] at hOk
            · simp [s1, s0, VestingWorld.setVesting, hvt, hvt2] at hOk
        · simp [s1, s0, VestingWorld.setVesting, Ne.symm hd] at hOk
      · simp [hp] at hOk
    · simp [hv] at hOk
  · intro vPk cPk cOwn nPk sigs s' hOk; unfold stepVesting at hOk; dsimp only at hOk
    by_cases hv : vestingPda 0 = vPk
    · subst hv; by_cases hc : cPk = WALLET_NON_SPL
      · subst hc; simp [s1, s0, VestingWorld.setVesting, VAULT_0, VICTIM_ATA, WALLET_NON_SPL] at hOk
        by_cases hmem : cOwn ∈ sigs <;> simp [hmem] at hOk
      · simp [s1, s0, VestingWorld.setVesting, Ne.symm hc] at hOk
    · simp [hv] at hOk

/-! ### 2. Hardened Protocol Invariant & Proof of All 3 Universal First-Principles Laws -/

def HardenedInv (s : VestingWorld) : Prop :=
  s.pdas.Nodup ∧ (∀ k, (s.vestings k).allocated ↔ k ∈ s.pdas) ∧
  (∀ k, (s.vestings k).initialized → (s.vestings k).allocated) ∧
  (∀ k1 k2, k1 ≠ k2 → s.vaultOf k1 ≠ s.vaultOf k2) ∧
  (∀ k, (s.tokens (s.vaultOf k)).owner = k) ∧
  (∀ k, (s.vestings k).allocated → ∃ seed, k = vestingPda seed) ∧
  (∀ k, (s.vestings k).initialized →
    let v := s.vestings k; let vt := s.tokens (s.vaultOf k); let dst := s.tokens v.destination
    vt.programOwner = SPL_TOKEN_PROGRAM_ID ∧ vt.initialized = true ∧ vt.mint = v.mint ∧
    dst.programOwner = SPL_TOKEN_PROGRAM_ID ∧ dst.initialized = true ∧ dst.mint = v.mint ∧
    v.destination ≠ s.vaultOf k ∧ vt.amount ≥ sumSchedules v.schedules)

theorem stepVestingHardened_preserves {s s' : VestingWorld} {act : VestingAction}
    (hInv : HardenedInv s) (hOk : stepVestingHardened s act = .ok s') :
    HardenedInv s' ∧ (∀ k, (s'.tokens k).owner = (s.tokens k).owner) := by
  rcases hInv with ⟨hNd, hAllocMem, hInitAlloc, hInj, hOwn, hAllocPda, hV⟩
  cases act with
  | init seed numSchedules =>
      unfold stepVestingHardened at hOk; dsimp only at hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNotIn : vestingPda seed ∉ s.pdas := fun hm => ‹¬ _› ((hAllocMem _).mpr hm)
      refine ⟨⟨List.nodup_cons.mpr ⟨hNotIn, hNd⟩, fun k => ?_, fun k hk => ?_, hInj, hOwn, fun k hk => ?_, fun k hk => ?_⟩, fun _ => rfl⟩
      · by_cases h : k = vestingPda seed <;> simp [VestingWorld.setVesting, h, hAllocMem k]
      · by_cases h : k = vestingPda seed
        · subst h; simp [VestingWorld.setVesting] at hk
        · simp [VestingWorld.setVesting, h] at hk ⊢; exact hInitAlloc k hk
      · by_cases h : k = vestingPda seed
        · exact ⟨seed, h⟩
        · simp [VestingWorld.setVesting, h] at hk; exact hAllocPda k hk
      · by_cases h : k = vestingPda seed
        · subst h; simp [VestingWorld.setVesting] at hk
        · simp [VestingWorld.setVesting, h] at hk ⊢; exact hV k hk
  | create seed splProg vPk vtPk srcOwn srcPk dstPk mint schedules signers =>
      unfold stepVestingHardened at hOk; dsimp only at hOk
      have hPda : vestingPda seed = vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk
      have hVtEq : vtPk = s.vaultOf vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk
      have hSrcLt : srcOwn < 1000 := Nat.lt_of_not_le (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hAllocV : (s.vestings vPk).allocated = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk
      have hVtProg : (s.tokens vtPk).programOwner = SPL_TOKEN_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hVtInit : (s.tokens vtPk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
      have hVtMint : (s.tokens vtPk).mint = mint := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk
      have hDstProg : (s.tokens dstPk).programOwner = SPL_TOKEN_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hDstInit : (s.tokens dstPk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hDstMint : (s.tokens dstPk).mint = mint := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hDstNeVt : dstPk ≠ vtPk := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      cases hSum : checkedSumSchedules schedules with
      | none => simp [hSum] at hOk
      | some total =>
          simp only [hSum] at hOk; have ⟨htot, _⟩ := checkedSumSchedules_eq_some hSum
          have hSrcNeVt : srcPk ≠ vtPk := by
            intro heq; unfold splTransfer at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
            have h1 : (s.tokens srcPk).owner = srcOwn := Decidable.not_not.mp (ite_err_eq_ok hOk).1
            rw [heq, hVtEq, hOwn vPk, ← hPda] at h1
            have hlt : vestingPda seed < 1000 := h1 ▸ hSrcLt; exact Nat.not_lt_of_le (Nat.le_add_right 1000 seed) hlt
          rcases splTransfer_spec hSrcNeVt hOk with ⟨hSrcOwn, _, hVe, hVo, hPd, _, hMeta, _, hVtBal, hOther⟩
          dsimp only [VestingWorld.setVesting] at hSrcOwn hVo hPd hMeta hVtBal hOther
          have hSrcNotVault : ∀ k, (s.vestings k).allocated → s.vaultOf k ≠ srcPk := by
            intro k hka heq; rcases hAllocPda k hka with ⟨sd, hkd⟩
            have h1 := hOwn k; rw [heq, hSrcOwn, hkd] at h1
            have hlt : vestingPda sd < 1000 := h1.symm ▸ hSrcLt; exact Nat.not_lt_of_le (Nat.le_add_right 1000 sd) hlt
          refine ⟨⟨hPd ▸ hNd, fun k => ?_, fun k hk => ?_, hVo ▸ hInj, fun k => by rw [hVo]; exact (hMeta _).2.2.2.trans (hOwn _), fun k hk => ?_, fun k hk => ?_⟩, fun k => (hMeta k).2.2.2⟩
          · rw [hVe, hPd]; by_cases h : k = vPk
            · rw [h]; simp [VestingWorld.setVesting, hAllocV]; exact (hAllocMem _).mp hAllocV
            · simp [VestingWorld.setVesting, h, hAllocMem k]
          · rw [hVe] at hk ⊢; by_cases h : k = vPk
            · rw [h]; simp [VestingWorld.setVesting]; exact hAllocV
            · simp [VestingWorld.setVesting, h] at hk ⊢; exact hInitAlloc k hk
          · rw [hVe] at hk; by_cases h : k = vPk
            · exact ⟨seed, h.trans hPda.symm⟩
            · simp [VestingWorld.setVesting, h] at hk; exact hAllocPda k hk
          · rw [hVe] at hk ⊢; rw [hVo]; by_cases h : k = vPk
            · rw [h]; simp only [VestingWorld.setVesting, ↓reduceIte, ← hVtEq]
              have mVt := hMeta vtPk; have mDst := hMeta dstPk
              exact ⟨mVt.1.trans hVtProg, mVt.2.1.trans hVtInit, mVt.2.2.1.trans hVtMint,
                     mDst.1.trans hDstProg, mDst.2.1.trans hDstInit, mDst.2.2.1.trans hDstMint, hDstNeVt, by rw [hVtBal]; omega⟩
            · simp only [VestingWorld.setVesting, h, ↓reduceIte] at hk ⊢
              rcases hV k hk with ⟨hp1, hi1, hm1, hp2, hi2, hm2, hne, hbal⟩
              have mVt := hMeta (s.vaultOf k); have mDst := hMeta (s.vestings k).destination
              have hKeep := hOther (s.vaultOf k) (hSrcNotVault k (hInitAlloc k hk)) (hVtEq ▸ hInj k vPk h)
              exact ⟨mVt.1.trans hp1, mVt.2.1.trans hi1, mVt.2.2.1.trans hm1, mDst.1.trans hp2, mDst.2.1.trans hi2, mDst.2.2.1.trans hm2, hne, by omega⟩
  | unlock seed splProg vPk vtPk dstPk =>
      unfold stepVestingHardened at hOk; dsimp only at hOk
      have hPda : vestingPda seed = vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk
      have hVtEq : vtPk = s.vaultOf vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hInitV : (s.vestings vPk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hDstEq : (s.vestings vPk).destination = dstPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; esplit hOk
      cases hTr : splTransfer SPL_TOKEN_PROGRAM_ID vtPk dstPk (vestingPda seed) (maturedAmount s.clock (s.vestings vPk).schedules) s with
      | error _ => simp [hTr] at hOk
      | ok s1 =>
          simp only [hTr] at hOk; injection hOk with hs'; subst hs'
          rcases hV vPk hInitV with ⟨hp1, hi1, hm1, hp2, hi2, hm2, hDstNeVt, hBalV⟩
          have hVtNeDst : vtPk ≠ dstPk := by rw [hVtEq, ← hDstEq]; exact Ne.symm hDstNeVt
          rcases splTransfer_spec hVtNeDst hTr with ⟨_, _, hVe, hVo, hPd, _, hMeta, hVtBal, hDstBal, hOther⟩
          refine ⟨⟨hPd ▸ hNd, fun k => ?_, fun k hk => ?_, hVo ▸ hInj, fun k => by dsimp only [VestingWorld.setVesting]; rw [hVo]; exact (hMeta _).2.2.2.trans (hOwn _), fun k hk => ?_, fun k hk => ?_⟩, fun k => (hMeta k).2.2.2⟩
          · dsimp only [VestingWorld.setVesting]; rw [hPd]; by_cases h : k = vPk
            · rw [h]; simp [hInitAlloc _ hInitV]; exact (hAllocMem _).mp (hInitAlloc _ hInitV)
            · simp [h, hVe, hAllocMem k]
          · by_cases h : k = vPk
            · rw [h]; simp [VestingWorld.setVesting]; exact hInitAlloc _ hInitV
            · simp [VestingWorld.setVesting, h, hVe] at hk ⊢; exact hInitAlloc k hk
          · by_cases h : k = vPk
            · exact ⟨seed, h.trans hPda.symm⟩
            · simp [VestingWorld.setVesting, h, hVe] at hk; exact hAllocPda k hk
          · by_cases h : k = vPk
            · rw [h]; have hSum := sumSchedules_zeroMatured_add s.clock (s.vestings vPk).schedules
              have mVt := hMeta vtPk; have mDst := hMeta dstPk
              rw [← hVtEq] at hBalV
              simp only [VestingWorld.setVesting, ↓reduceIte, hVo, ← hVtEq, hDstEq]
              exact ⟨mVt.1.trans (hVtEq ▸ hp1), mVt.2.1.trans (hVtEq ▸ hi1), mVt.2.2.1.trans (hVtEq ▸ hm1),
                     mDst.1.trans (hDstEq ▸ hp2), mDst.2.1.trans (hDstEq ▸ hi2), mDst.2.2.1.trans (hDstEq ▸ hm2), Ne.symm hVtNeDst, by omega⟩
            · simp only [VestingWorld.setVesting, h, ↓reduceIte, hVe, hVo] at hk ⊢
              rcases hV k hk with ⟨kp1, ki1, km1, kp2, ki2, km2, kne, kbal⟩
              have mVt := hMeta (s.vaultOf k); have mDst := hMeta (s.vestings k).destination
              have hGe : (s1.tokens (s.vaultOf k)).amount ≥ (s.tokens (s.vaultOf k)).amount := by
                by_cases hD : s.vaultOf k = dstPk
                · rw [hD, hDstBal]; omega
                · rw [hOther _ (hVtEq ▸ hInj k vPk h) hD]; exact Nat.le_refl _
              exact ⟨mVt.1.trans kp1, mVt.2.1.trans ki1, mVt.2.2.1.trans km1, mDst.1.trans kp2, mDst.2.1.trans ki2, mDst.2.2.1.trans km2, kne, by omega⟩
  | changeDestination seed vPk curPk curOwn newPk sigs =>
      unfold stepVestingHardened at hOk; dsimp only at hOk
      have hPda : vestingPda seed = vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hInitV : (s.vestings vPk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      have hNxtProg : (s.tokens newPk).programOwner = SPL_TOKEN_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hNxtInit : (s.tokens newPk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hNxtMint : (s.tokens newPk).mint = (s.vestings vPk).mint := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hNxtNeVt : newPk ≠ s.vaultOf vPk := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      injection hOk with hs'; subst hs'
      refine ⟨⟨hNd, fun k => ?_, fun k hk => ?_, hInj, hOwn, fun k hk => ?_, fun k hk => ?_⟩, fun _ => rfl⟩
      · by_cases h : k = vPk
        · rw [h]; simp [VestingWorld.setVesting, hInitAlloc _ hInitV]; exact (hAllocMem _).mp (hInitAlloc _ hInitV)
        · simp [VestingWorld.setVesting, h, hAllocMem k]
      · by_cases h : k = vPk
        · rw [h]; simp [VestingWorld.setVesting]; exact hInitAlloc _ hInitV
        · simp [VestingWorld.setVesting, h] at hk ⊢; exact hInitAlloc k hk
      · by_cases h : k = vPk
        · exact ⟨seed, h.trans hPda.symm⟩
        · simp [VestingWorld.setVesting, h] at hk; exact hAllocPda k hk
      · by_cases h : k = vPk
        · rw [h]; rcases hV vPk hInitV with ⟨hp1, hi1, hm1, _, _, _, _, hbal⟩
          simp only [VestingWorld.setVesting, ↓reduceIte]; exact ⟨hp1, hi1, hm1, hNxtProg, hNxtInit, hNxtMint, hNxtNeVt, hbal⟩
        · simp only [VestingWorld.setVesting, h, ↓reduceIte] at hk ⊢; exact hV k hk
  | advanceClock dt =>
      unfold stepVestingHardened at hOk; injection hOk with hs'; subst hs'
      exact ⟨⟨hNd, hAllocMem, hInitAlloc, hInj, hOwn, hAllocPda, hV⟩, fun _ => rfl⟩

def hardenedEco (initPred : VestingWorld → Prop) (attacker : Pubkey) : DeFiEcosystem VestingWorld VestingAction :=
  { sys := { init := initPred, step := stepVestingHardened }, isPermissionless := isPerm attacker
    netValue := fun _ s => (s.tokens ATTACKER_ATA).amount + sumScheduledFor s.vestings ATTACKER_ATA s.pdas
    vaultBal := fun s v => (s.tokens (s.vaultOf v)).amount
    vaultLiabilities := fun s v => if (s.vestings v).initialized then sumSchedules (s.vestings v).schedules else 0
    maturedClaim := fun u v s =>
      let va := s.vestings v
      if va.initialized ∧ (s.tokens va.destination).owner = u then maturedAmount s.clock va.schedules else 0
    receivedValue := fun u s s' =>
      let dst := (s.vestings (vestingPda 0)).destination
      if (s.tokens dst).owner = u then (s'.tokens dst).amount - (s.tokens dst).amount else 0 }

/-- **Law II (`GlobalVaultSolvency`) — PROVED for Hardened Protocol**. -/
theorem hardened_globalVaultSolvency (initPred : VestingWorld → Prop) (attacker : Pubkey)
    (hInit : ∀ s, initPred s → HardenedInv s) : GlobalVaultSolvency (hardenedEco initPred attacker) := by
  apply globalVaultSolvency_of_inv (hardenedEco initPred attacker) HardenedInv hInit (fun _ _ _ hi h => (stepVestingHardened_preserves hi h).1)
  intro s v hi; simp only [hardenedEco]; split
  · rename_i hinit; exact (hi.2.2.2.2.2.2 v hinit).2.2.2.2.2.2.2
  · exact Nat.zero_le _

/-- **Law I (`NoRiskFreeExtraction`) — PROVED for Hardened Protocol**. -/
theorem hardened_noRiskFreeExtraction (initPred : VestingWorld → Prop)
    (hInit : ∀ s, initPred s → HardenedInv s ∧ (∀ pk, (s.tokens pk).owner = ATTACKER → pk = ATTACKER_ATA)) :
    NoRiskFreeExtraction (hardenedEco initPred ATTACKER) ATTACKER := by
  let Inv := fun s => HardenedInv s ∧ (∀ pk, (s.tokens pk).owner = ATTACKER → pk = ATTACKER_ATA)
  have hStepInv : ∀ s act s', Inv s → (hardenedEco initPred ATTACKER).sys.step s act = .ok s' → Inv s' := fun s act s' ⟨hi, hU⟩ hst =>
    let ⟨hi', hOwnEq⟩ := stepVestingHardened_preserves hi hst
    ⟨hi', fun pk ho => hU pk ((hOwnEq pk).symm.trans ho)⟩
  apply noRiskFreeExtraction_of_step (hardenedEco initPred ATTACKER) Inv ATTACKER
    (inductive_invariant _ Inv hInit hStepInv) hStepInv
  intro s act s' ⟨hi, hUniq⟩ hPerm hst
  change stepVestingHardened s act = .ok s' at hst
  rcases hi with ⟨hNd, hAllocMem, hInitAlloc, hInj, hOwn, hAllocPda, hV⟩
  cases act with
  | init seed numSchedules =>
      unfold stepVestingHardened at hst; dsimp only at hst; esplit hst; injection hst with hs'; subst hs'
      have hNotIn : vestingPda seed ∉ s.pdas := fun hm => ‹¬ _› ((hAllocMem _).mpr hm)
      have hC := sumScheduledFor_congr (f := fun k => if k = vestingPda seed then { allocated := true, numSlots := numSchedules } else s.vestings k)
        (g := s.vestings) (dst := ATTACKER_ATA) (ks := s.pdas) (fun k hk => by simp [show k ≠ vestingPda seed from fun he => hNotIn (he ▸ hk)])
      simp [hardenedEco, VestingWorld.setVesting, sumScheduledFor, hC]
  | create seed _ vPk vtPk srcOwn srcPk dstPk mint schedules signers =>
      unfold stepVestingHardened at hst; dsimp only at hst
      have hPda : vestingPda seed = vPk := Decidable.not_not.mp (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      esplit hst
      have hVtEq : vtPk = s.vaultOf vPk := Decidable.not_not.mp (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      have hSig : srcOwn ∈ signers := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2
      have hSrcLt : srcOwn < 1000 := Nat.lt_of_not_le (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      have hAllocV : (s.vestings vPk).allocated = true := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2
      have hNotInit : (s.vestings vPk).initialized = false := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2
      esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst
      have hSrcAtt : srcOwn = ATTACKER := (hPerm srcOwn hSig).2
      cases hSum : checkedSumSchedules schedules with
      | none => simp [hSum] at hst
      | some total =>
          simp only [hSum] at hst; have ⟨htot, _⟩ := checkedSumSchedules_eq_some hSum
          have hNe : srcPk ≠ vtPk := by
            intro he; unfold splTransfer at hst; dsimp only at hst; esplit hst; esplit hst; esplit hst
            have h1 : (s.tokens srcPk).owner = srcOwn := Decidable.not_not.mp (ite_err_eq_ok hst).1
            rw [he, hVtEq, hOwn vPk, ← hPda] at h1
            have hlt : vestingPda seed < 1000 := h1 ▸ hSrcLt; exact Nat.not_lt_of_le (Nat.le_add_right 1000 seed) hlt
          rcases splTransfer_spec hNe hst with ⟨hSrcOwn, hSrcGe, hVe, _, hPd, _, _, hSrcBal, _, _⟩
          dsimp only [VestingWorld.setVesting] at hSrcOwn hSrcGe hPd hSrcBal
          have hSrcEq : srcPk = ATTACKER_ATA := hUniq srcPk (hSrcAtt ▸ hSrcOwn)
          rw [hSrcEq] at hSrcBal hSrcGe
          have hUpd := sumScheduledFor_update (f := s.vestings) (dst := ATTACKER_ATA) (pk := vPk)
            (v := { (s.vestings vPk) with initialized := true, destination := dstPk, mint := mint, schedules := schedules }) hNd ((hAllocMem vPk).mp hAllocV)
          simp only [hardenedEco, hVe, hPd, hSrcBal]
          simp only [VestingWorld.setVesting, hNotInit, Bool.false_eq_true, false_and, ↓reduceIte, true_and] at hUpd ⊢
          split at hUpd <;> omega
  | unlock seed _ vPk vtPk dstPk =>
      unfold stepVestingHardened at hst; dsimp only at hst; esplit hst; esplit hst
      have hVtEq : vtPk = s.vaultOf vPk := Decidable.not_not.mp (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      have hInitV : (s.vestings vPk).initialized = true := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2
      have hDstEq : (s.vestings vPk).destination = dstPk := Decidable.not_not.mp (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      esplit hst; esplit hst
      cases hTr : splTransfer SPL_TOKEN_PROGRAM_ID vtPk dstPk (vestingPda seed) (maturedAmount s.clock (s.vestings vPk).schedules) s with
      | error _ => simp [hTr] at hst
      | ok _ =>
          simp only [hTr] at hst; injection hst with hs'; subst hs'
          have hVtNeDst : vtPk ≠ dstPk := by rw [hVtEq, ← hDstEq]; exact Ne.symm (hV vPk hInitV).2.2.2.2.2.2.1
          rcases splTransfer_spec hVtNeDst hTr with ⟨_, _, hVe, _, hPd, _, _, hVtBal, hDstBal, hOther⟩
          have hUpd := sumScheduledFor_update (f := s.vestings) (dst := ATTACKER_ATA) (pk := vPk)
            (v := { (s.vestings vPk) with schedules := zeroMatured s.clock (s.vestings vPk).schedules }) hNd ((hAllocMem vPk).mp (hInitAlloc vPk hInitV))
          have hSum := sumSchedules_zeroMatured_add s.clock (s.vestings vPk).schedules
          simp only [hardenedEco, VestingWorld.setVesting, hVe, hPd, hInitV, hDstEq, true_and] at hUpd ⊢
          by_cases hD : ATTACKER_ATA = dstPk
          · rw [← hD] at hDstBal; rw [hDstBal]; simp only [← hD, ↓reduceIte] at hUpd ⊢; omega
          · by_cases hVt : ATTACKER_ATA = vtPk
            · rw [← hVt] at hVtBal; rw [hVtBal]; simp only [Ne.symm hD, ↓reduceIte] at hUpd; omega
            · rw [hOther _ hVt hD]; simp only [Ne.symm hD, ↓reduceIte] at hUpd; omega
  | changeDestination _ vPk curPk curOwn newPk sigs =>
      unfold stepVestingHardened at hst; dsimp only at hst; esplit hst
      have hInitV : (s.vestings vPk).initialized = true := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2
      have hDstEq : (s.vestings vPk).destination = curPk := Decidable.not_not.mp (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      have hSig : curOwn ∈ sigs := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2; esplit hst
      have hCurOwn : (s.tokens curPk).owner = curOwn := Decidable.not_not.mp (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      esplit hst; esplit hst; esplit hst; esplit hst; injection hst with hs'; subst hs'
      have hCurEq : curPk = ATTACKER_ATA := hUniq curPk ((hPerm curOwn hSig).2 ▸ hCurOwn)
      have hUpd := sumScheduledFor_update (f := s.vestings) (dst := ATTACKER_ATA) (pk := vPk)
        (v := { (s.vestings vPk) with destination := newPk }) hNd ((hAllocMem vPk).mp (hInitAlloc vPk hInitV))
      simp only [hardenedEco, VestingWorld.setVesting, hInitV, hDstEq, hCurEq, true_and, ↓reduceIte] at hUpd ⊢
      split at hUpd <;> omega
  | advanceClock _ => unfold stepVestingHardened at hst; injection hst with hs'; subst hs'; exact Nat.le_refl _

/-- **Law III (`VaultLiveness`) — PROVED for Hardened Protocol (`v = vestingPda 0`)**. -/
theorem hardened_vaultLiveness (initPred : VestingWorld → Prop) (attacker : Pubkey)
    (hInit : ∀ s, initPred s → HardenedInv s) :
    ∀ s u, Reachable (hardenedEco initPred attacker).sys s →
      (hardenedEco initPred attacker).maturedClaim u (vestingPda 0) s > 0 →
      ∃ a s', (hardenedEco initPred attacker).isPermissionless a ∧
        (hardenedEco initPred attacker).sys.step s a = .ok s' ∧
        (hardenedEco initPred attacker).receivedValue u s s' ≥
          (hardenedEco initPred attacker).maturedClaim u (vestingPda 0) s := by
  intro s u hReach hPos
  have hi := inductive_invariant _ HardenedInv hInit (fun _ _ _ h1 h2 => (stepVestingHardened_preserves h1 h2).1) s hReach
  simp only [hardenedEco] at hPos; split at hPos
  · rename_i hCond; rcases hCond with ⟨hInitV, hOwnU⟩
    rcases hi with ⟨_, _, _, _, hOwn, _, hV⟩
    rcases hV (vestingPda 0) hInitV with ⟨hp1, hi1, hm1, hp2, hi2, hm2, hDstNeVt, hBal⟩
    have hMatLe := maturedAmount_le_sumSchedules s.clock (s.vestings (vestingPda 0)).schedules
    have hAmtNe0 : ¬ (maturedAmount s.clock (s.vestings (vestingPda 0)).schedules = 0) := by omega
    have hNotLt : ¬ ((s.tokens (s.vaultOf (vestingPda 0))).amount < maturedAmount s.clock (s.vestings (vestingPda 0)).schedules) := by omega
    let v := s.vestings (vestingPda 0); let vtPk := s.vaultOf (vestingPda 0)
    let dstPk := v.destination; let amt := maturedAmount s.clock v.schedules
    have hVtNeDst : vtPk ≠ dstPk := Ne.symm hDstNeVt
    have hOwnVt : (s.tokens vtPk).owner = vestingPda 0 := hOwn (vestingPda 0)
    let s1 := (s.setToken vtPk { (s.tokens vtPk) with amount := (s.tokens vtPk).amount - amt }).setToken dstPk { (s.tokens dstPk) with amount := (s.tokens dstPk).amount + amt }
    let s' := s1.setVesting (vestingPda 0) { v with schedules := zeroMatured s.clock v.schedules }
    refine ⟨.unlock 0 SPL_TOKEN_PROGRAM_ID (vestingPda 0) vtPk dstPk, s', trivial, ?_, ?_⟩
    · simp only [hardenedEco, stepVestingHardened, splTransfer, s', s1, v, vtPk, dstPk, amt,
                 hInitV, hp1, hi1, hm1, hp2, hi2, hm2, hOwnVt, hVtNeDst, hAmtNe0, hNotLt,
                 ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true, or_self, ↓reduceIte]
    · simp only [hardenedEco, s', s1, v, dstPk, amt, hInitV, hOwnU, VestingWorld.setVesting, VestingWorld.setToken, ↓reduceIte, and_self]; omega
  · omega

end Solana.Protocols.BonfidaVesting
