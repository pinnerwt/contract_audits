/-
  Solana/Protocols/SplStake/Global.lean — First-Principles Global Proofs & Counterexample
  for Solana Foundation Native/BPF Stake Program (`spl-stake` v5.1.0).

  Proves:
    1. Law I  (`NoRiskFreeExtraction`) — no unauthorized extraction or authority/lockup hijack
    2. Law II (`GlobalVaultSolvency`)  — `lamports ≥ accountLiability` for every stake account (constant Rent)
    3. Law III (`VaultLiveness`)       — every unlocked, matured claim is 100% withdrawable when unpaused
    4. Concrete counterexample: `MoveStake` (`processor.rs:1366-1371`) under rising `Rent` violates
       `lamports ≥ delegatedStake + rentReserve` on an under-rented `Inactive` destination.
-/

import Solana.Protocols.SplStake.Shared

namespace Solana.Protocols.SplStake

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-! ### 1. Solvency, Isolation & First-Principles Ecosystem -/

def accountLiability (acc : StakeAccount) (rentReserve : Nat) : Nat :=
  match acc.status with
  | .uninitialized => 0
  | .initialized | .inactiveStake => rentReserve
  | .activating | .fullyActive | .deactivating => acc.delegatedStake + rentReserve

def AccountSolvent (acc : StakeAccount) (rentReserve : Nat) : Prop :=
  acc.lamports ≥ accountLiability acc rentReserve

def AttackerIsolated (attacker : Pubkey) (s : StakeWorld) : Prop :=
  ∀ pk,
    (pk = attacker ∧ (s.accounts pk).status = .uninitialized → (s.accounts pk).lamports = 0) ∧
    ((s.accounts pk).status ≠ .uninitialized →
      (s.accounts pk).authorized.staker ≠ attacker ∧
      (s.accounts pk).authorized.withdrawer ≠ attacker ∧
      (s.accounts pk).lockup.custodian ≠ attacker)

def StakeInv (attacker : Pubkey) (s : StakeWorld) : Prop :=
  (∀ pk, AccountSolvent (s.accounts pk) s.rentReserve) ∧ AttackerIsolated attacker s

def StakePerm (attacker : Pubkey) : StakeAction → Prop
  | .initStake _ auth lockup =>
      auth.staker ≠ attacker ∧ auth.withdrawer ≠ attacker ∧ lockup.custodian ≠ attacker
  | .authorize _ newAuth _ _ _ => newAuth ≠ attacker
  | .setLockup _ _ _ newCust _ => newCust ≠ some attacker
  | .split _ dst _ signers => dst = attacker → ∀ k, signers.contains k = true → k = attacker
  | .withdraw _ dst _ signers _ => dst = attacker → ∀ k, signers.contains k = true → k = attacker
  | _ => True

def stakeMaturedClaim (u v : Pubkey) (s : StakeWorld) : Nat :=
  let acc := s.accounts v
  if u = acc.authorized.withdrawer ∧ !acc.lockup.isInForce s.clockEpoch s.clockTimestamp none then
    match acc.status with
    | .initialized | .inactiveStake => acc.lamports
    | .fullyActive => acc.lamports - (acc.delegatedStake + s.rentReserve)
    | _ => 0
  else 0

def stakeEcosystem (attacker : Pubkey) (initPred : StakeWorld → Prop) :
    DeFiEcosystem StakeWorld StakeAction where
  sys              := { init := initPred, step := stepStake }
  isPermissionless := StakePerm attacker
  netValue         := fun u s => s.wallets u
  vaultBal         := fun s v => (s.accounts v).lamports
  vaultLiabilities := fun s v => accountLiability (s.accounts v) s.rentReserve
  maturedClaim     := stakeMaturedClaim
  receivedValue    := fun u s s' => s'.wallets u - s.wallets u

/-! ### 2. Inductive Preservation & All 3 Universal First-Principles Laws -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

private theorem setAcc_solv {s : StakeWorld} {pk : Pubkey} {acc : StakeAccount}
    (hAll : ∀ k, AccountSolvent (s.accounts k) s.rentReserve) (hNew : AccountSolvent acc s.rentReserve) :
    ∀ k, AccountSolvent ((s.setAcc pk acc).accounts k) (s.setAcc pk acc).rentReserve := by
  intro k; simp only [StakeWorld.setAcc]; split
  · exact hNew
  · exact hAll k

private theorem setAcc2_solv {s : StakeWorld} {pk1 pk2 : Pubkey} {a1 a2 : StakeAccount}
    (hAll : ∀ k, AccountSolvent (s.accounts k) s.rentReserve)
    (h1 : AccountSolvent a1 s.rentReserve) (h2 : AccountSolvent a2 s.rentReserve) :
    ∀ k, AccountSolvent (((s.setAcc pk1 a1).setAcc pk2 a2).accounts k) ((s.setAcc pk1 a1).setAcc pk2 a2).rentReserve :=
  setAcc_solv (setAcc_solv hAll h1) h2

private theorem setAcc_iso {attacker : Pubkey} {s : StakeWorld} {pk : Pubkey} {acc : StakeAccount}
    (hAll : AttackerIsolated attacker s)
    (h1 : pk = attacker ∧ acc.status = .uninitialized → acc.lamports = 0)
    (h2 : acc.status ≠ .uninitialized →
          acc.authorized.staker ≠ attacker ∧ acc.authorized.withdrawer ≠ attacker ∧ acc.lockup.custodian ≠ attacker) :
    AttackerIsolated attacker (s.setAcc pk acc) := by
  intro k; simp only [StakeWorld.setAcc]; split
  · rename_i heq; subst heq; exact ⟨h1, h2⟩
  · exact hAll k

/-- Unified preservation theorem: EVERY `stepStake` preserves global solvency, and every `StakePerm`
    action preserves `AttackerIsolated` and never increases `attacker`'s wallet balance. -/
theorem stepStake_preserves (attacker : Pubkey) (s : StakeWorld) (act : StakeAction) (s' : StakeWorld)
    (hSolv : ∀ pk, AccountSolvent (s.accounts pk) s.rentReserve)
    (hOk : stepStake s act = .ok s') :
    (∀ pk, AccountSolvent (s'.accounts pk) s'.rentReserve) ∧
    (AttackerIsolated attacker s → StakePerm attacker act →
      AttackerIsolated attacker s' ∧ s'.wallets attacker ≤ s.wallets attacker) := by
  unfold stepStake at hOk
  have hRew : s.epochRewardsActive = false := by
    cases h : s.epochRewardsActive
    · rfl
    · simp only [h, ↓reduceIte] at hOk; cases hOk
  simp only [hRew, Bool.false_eq_true, ↓reduceIte] at hOk
  cases act with
  | initStake pk auth lockup =>
    dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    refine ⟨setAcc_solv hSolv (by simp only [AccountSolvent, accountLiability]; omega), fun hIso hP => ?_⟩
    exact ⟨setAcc_iso hIso (fun ⟨_, h⟩ => by cases h) (fun _ => hP), Nat.le_refl _⟩
  | authorize pk newAuth authType signers cust =>
    dsimp only at hOk; esplit hOk
    have hNe : (s.accounts pk).status ≠ .uninitialized := by
      intro h; simp [h] at *
    cases authType with
    | staker =>
      dsimp only at hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨setAcc_solv hSolv (hSolv pk), fun hIso hP => ?_⟩
      have ⟨_, hWd, hCu⟩ := (hIso pk).2 hNe
      exact ⟨setAcc_iso hIso (fun ⟨_, h⟩ => absurd h hNe) (fun _ => ⟨hP, hWd, hCu⟩), Nat.le_refl _⟩
    | withdrawer =>
      dsimp only at hOk; split at hOk
      · cases cust with
        | none => cases hOk
        | some c =>
          dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
          refine ⟨setAcc_solv hSolv (hSolv pk), fun hIso hP => ?_⟩
          have ⟨hSt, _, hCu⟩ := (hIso pk).2 hNe
          exact ⟨setAcc_iso hIso (fun ⟨_, h⟩ => absurd h hNe) (fun _ => ⟨hSt, hP, hCu⟩), Nat.le_refl _⟩
      · esplit hOk; injection hOk with hs'; subst hs'
        refine ⟨setAcc_solv hSolv (hSolv pk), fun hIso hP => ?_⟩
        have ⟨hSt, _, hCu⟩ := (hIso pk).2 hNe
        exact ⟨setAcc_iso hIso (fun ⟨_, h⟩ => absurd h hNe) (fun _ => ⟨hSt, hP, hCu⟩), Nat.le_refl _⟩
  | setLockup pk newTs newEpoch newCust signers =>
    dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    have hNe : (s.accounts pk).status ≠ .uninitialized := by
      intro h; simp [h] at *
    refine ⟨setAcc_solv hSolv (hSolv pk), fun hIso hP => ?_⟩
    have ⟨hSt, hWd, hCu⟩ := (hIso pk).2 hNe
    have hNewCu : newCust.getD (s.accounts pk).lockup.custodian ≠ attacker := by
      cases newCust with | none => exact hCu | some c => exact fun hc => hP (by subst hc; rfl)
    exact ⟨setAcc_iso hIso (fun ⟨_, h⟩ => absurd h hNe) (fun _ => ⟨hSt, hWd, hNewCu⟩), Nat.le_refl _⟩
  | delegate pk voter voteCredits signers =>
    dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
    have hp := hSolv pk
    have hNe : (s.accounts pk).status ≠ .uninitialized := by
      intro h; simp [h] at *
    cases hSt : (s.accounts pk).status <;> simp only [hSt] at hOk
    · exact absurd hSt hNe
    · injection hOk with hs'; subst hs'
      exact ⟨setAcc_solv hSolv (by simp only [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, h⟩ => by cases h) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · injection hOk with hs'; subst hs'
      exact ⟨setAcc_solv hSolv (by simp only [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, h⟩ => by cases h) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · cases hOk
    · split at hOk
      · esplit hOk; injection hOk with hs'; subst hs'
        exact ⟨setAcc_solv hSolv (by simp only [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
          fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, h⟩ => by cases h) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
      · cases hOk
    · injection hOk with hs'; subst hs'
      exact ⟨setAcc_solv hSolv (by simp only [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, h⟩ => by cases h) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
  | split src dst lamports signers =>
    dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    have hNeSD : src ≠ dst := by intro heq; simp [heq] at *
    have hNoUAtt : StakePerm attacker (.split src dst lamports signers) →
        (s.accounts src).status = .uninitialized → dst = attacker → False :=
      fun hP hU hDA => hNeSD ((hP hDA src (by simp_all)).trans hDA.symm)
    split at hOk
    · esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨setAcc2_solv hSolv ?_ (by simp [AccountSolvent, accountLiability]), fun hIso hP =>
        ⟨setAcc_iso (setAcc_iso hIso (fun ⟨hA, hU⟩ => absurd hA (hNoUAtt hP hU)) (fun h => (hIso src).2 h))
          (fun _ => rfl) (fun h => absurd rfl h), Nat.le_refl _⟩⟩
      have hSrcS := hSolv src
      cases hs : (s.accounts src).status <;> simp_all [AccountSolvent, accountLiability] <;> omega
    · split at hOk
      · esplit hOk; injection hOk with hs'; subst hs'
        refine ⟨setAcc2_solv hSolv ?_ ?_, fun hIso hP =>
          ⟨setAcc_iso (setAcc_iso hIso (fun ⟨hA, hU⟩ => absurd hA (hNoUAtt hP hU)) (fun h => (hIso src).2 h))
            (fun ⟨hA, hU⟩ => by have := (hIso src).1 ⟨hA, hU⟩; dsimp only; omega) (fun h => (hIso src).2 h), Nat.le_refl _⟩⟩ <;>
          (have hSrcS := hSolv src; cases hs : (s.accounts src).status <;> simp_all [AccountSolvent, accountLiability] <;> omega)
      · esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
        have hNe : (s.accounts src).status ≠ .uninitialized := by cases h : (s.accounts src).status <;> simp_all
        refine ⟨setAcc2_solv hSolv ?_ ?_, fun hIso _ =>
          ⟨setAcc_iso (setAcc_iso hIso (fun ⟨_, hU⟩ => absurd hU hNe) (fun _ => (hIso src).2 hNe))
            (fun ⟨_, hU⟩ => absurd hU hNe) (fun _ => (hIso src).2 hNe), Nat.le_refl _⟩⟩ <;>
          (have hSrcS := hSolv src; cases hs : (s.accounts src).status <;> simp_all [AccountSolvent, accountLiability] <;> omega)
  | withdraw src dst lamports signers cust =>
    dsimp only at hOk; esplit hOk; have hp := hSolv src
    cases hSt : (s.accounts src).status <;> simp only [hSt] at hOk hp
    · esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability]), fun hIso hP => ?_⟩
      refine ⟨setAcc_iso hIso (fun ⟨hA, _⟩ => by have := (hIso src).1 ⟨hA, hSt⟩; dsimp only; omega) (fun h => absurd rfl h), ?_⟩
      simp only [StakeWorld.setWallet]; split
      · rename_i heq; subst heq; have := (hIso src).1 ⟨hP rfl src (by simp_all), hSt⟩; omega
      · exact Nat.le_refl _
    all_goals
      esplit hOk; esplit hOk
      have hNe : (s.accounts src).status ≠ .uninitialized := by simp [hSt]
      split at hOk
      · esplit hOk; injection hOk with hs'; subst hs'
        refine ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability]), fun hIso hP => ?_⟩
        have hNoAtt : dst ≠ attacker := fun hDA => ((hIso src).2 hNe).2.1 (hP hDA _ (by simp_all))
        refine ⟨setAcc_iso hIso (fun _ => rfl) (fun h => absurd rfl h), ?_⟩
        simp only [StakeWorld.setWallet]; split
        · rename_i heq; exact absurd heq.symm hNoAtt
        · exact Nat.le_refl _
      · esplit hOk; injection hOk with hs'; subst hs'
        refine ⟨setAcc_solv hSolv (by simp only [AccountSolvent, accountLiability, hSt] at hp ⊢; omega), fun hIso hP => ?_⟩
        have hNoAtt : dst ≠ attacker := fun hDA => ((hIso src).2 hNe).2.1 (hP hDA _ (by simp_all))
        refine ⟨setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso src).2 hNe), ?_⟩
        simp only [StakeWorld.setWallet]; split
        · rename_i heq; exact absurd heq.symm hNoAtt
        · exact Nat.le_refl _
  | deactivate pk signers =>
    dsimp only at hOk; have hp := hSolv pk
    cases hSt : (s.accounts pk).status <;> simp only [hSt] at hOk
    · cases hOk
    · cases hOk
    · esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNe : (s.accounts pk).status ≠ .uninitialized := by simp [hSt]
      exact ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNe : (s.accounts pk).status ≠ .uninitialized := by simp [hSt]
      exact ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNe : (s.accounts pk).status ≠ .uninitialized := by simp [hSt]
      exact ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · cases hOk
  | deactivateDelinquent pk voter delElig =>
    dsimp only at hOk; have hp := hSolv pk
    cases hSt : (s.accounts pk).status <;> simp only [hSt] at hOk
    · cases hOk
    · cases hOk
    · esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNe : (s.accounts pk).status ≠ .uninitialized := by simp [hSt]
      exact ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNe : (s.accounts pk).status ≠ .uninitialized := by simp [hSt]
      exact ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNe : (s.accounts pk).status ≠ .uninitialized := by simp [hSt]
      exact ⟨setAcc_solv hSolv (by simp [AccountSolvent, accountLiability, hSt] at hp ⊢; omega),
        fun hIso _ => ⟨setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso pk).2 hNe), Nat.le_refl _⟩⟩
    · cases hOk
  | merge dst src signers =>
    dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    have hd := hSolv dst; have hs := hSolv src
    have hDstNe : (s.accounts dst).status ≠ .uninitialized := by cases h : (s.accounts dst).status <;> simp_all
    cases hDs : (s.accounts dst).status <;> cases hSs : (s.accounts src).status <;> simp only [hDs, hSs] at hOk hd hs
    all_goals try (cases hOk; done)
    all_goals try (
      injection hOk with hs'
      subst hs'
      exact ⟨setAcc2_solv hSolv (by simp only [AccountSolvent, accountLiability, hDs, hSs] at hd hs ⊢; omega)
               (by simp [AccountSolvent, accountLiability]),
        fun hIso _ => ⟨setAcc_iso (setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso dst).2 hDstNe))
          (fun _ => rfl) (fun h => absurd rfl h), Nat.le_refl _⟩⟩)
    all_goals (
      esplit hOk
      split at hOk
      · cases hOk
      · injection hOk with hs'
        subst hs'
        exact ⟨setAcc2_solv hSolv (by simp only [AccountSolvent, accountLiability, hDs, hSs] at hd hs ⊢; omega)
                 (by simp [AccountSolvent, accountLiability]),
          fun hIso _ => ⟨setAcc_iso (setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso dst).2 hDstNe))
            (fun _ => rfl) (fun h => absurd rfl h), Nat.le_refl _⟩⟩)
  | moveStake src dst amount signers =>
    dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    have hs := hSolv src; have hd := hSolv dst
    have hSrcAct : (s.accounts src).status = .fullyActive := by cases h : (s.accounts src).status <;> simp_all
    have hSrcNe : (s.accounts src).status ≠ .uninitialized := by simp [hSrcAct]
    have hDstNe : (s.accounts dst).status ≠ .uninitialized := by cases h : (s.accounts dst).status <;> simp_all
    simp only [hSrcAct, AccountSolvent, accountLiability] at hs
    split at hOk
    · esplit hOk; esplit hOk; split at hOk
      · cases hOk
      · injection hOk with hs'; subst hs'
        have hDstAct : (s.accounts dst).status = .fullyActive := by cases h : (s.accounts dst).status <;> simp_all
        simp only [hDstAct, AccountSolvent, accountLiability] at hd
        refine ⟨setAcc2_solv hSolv (by simp only [AccountSolvent, accountLiability, hDstAct]; omega)
                 (by split <;> simp only [AccountSolvent, accountLiability, hSrcAct] <;> omega), fun hIso _ => ?_⟩
        refine ⟨setAcc_iso (setAcc_iso hIso (fun ⟨_, hU⟩ => absurd hU hDstNe) (fun _ => (hIso dst).2 hDstNe)) ?_ ?_, Nat.le_refl _⟩
        · split
          · exact fun ⟨_, hU⟩ => by cases hU
          · exact fun ⟨_, hU⟩ => absurd hU hSrcNe
        · split <;> intro _ <;> exact (hIso src).2 hSrcNe
    · esplit hOk; injection hOk with hs'; subst hs'
      have hDstRent : (s.accounts dst).lamports ≥ s.rentReserve := by
        cases h : (s.accounts dst).status <;> simp_all [AccountSolvent, accountLiability]
      refine ⟨setAcc2_solv hSolv (by simp only [AccountSolvent, accountLiability]; omega)
               (by split <;> simp only [AccountSolvent, accountLiability, hSrcAct] <;> omega), fun hIso _ => ?_⟩
      refine ⟨setAcc_iso (setAcc_iso hIso (fun ⟨_, hU⟩ => by cases hU) (fun _ => (hIso dst).2 hDstNe)) ?_ ?_, Nat.le_refl _⟩
      · split
        · exact fun ⟨_, hU⟩ => by cases hU
        · exact fun ⟨_, hU⟩ => absurd hU hSrcNe
      · split <;> intro _ <;> exact (hIso src).2 hSrcNe
  | moveLamports src dst amount signers =>
    dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    have hs := hSolv src; have hd := hSolv dst
    have hSrcNe : (s.accounts src).status ≠ .uninitialized := by cases h : (s.accounts src).status <;> simp_all
    have hDstNe : (s.accounts dst).status ≠ .uninitialized := by cases h : (s.accounts dst).status <;> simp_all
    refine ⟨setAcc2_solv hSolv ?_ ?_, fun hIso _ =>
      ⟨setAcc_iso (setAcc_iso hIso (fun ⟨_, hU⟩ => absurd hU hSrcNe) (fun _ => (hIso src).2 hSrcNe))
        (fun ⟨_, hU⟩ => absurd hU hDstNe) (fun _ => (hIso dst).2 hDstNe), Nat.le_refl _⟩⟩
    · cases h : (s.accounts src).status <;> simp_all [AccountSolvent, accountLiability] <;> omega
    · cases h : (s.accounts dst).status <;> simp_all [AccountSolvent, accountLiability] <;> omega

/-- **Law I (`NoRiskFreeExtraction`)**: No finite permissionless sequence increases `attacker`'s wallet. -/
theorem law1_noRiskFreeExtraction (attacker : Pubkey) (initPred : StakeWorld → Prop)
    (hInit : ∀ s, initPred s → StakeInv attacker s)
    (hStepAll : ∀ s a s', StakeInv attacker s → stepStake s a = .ok s' → StakeInv attacker s') :
    NoRiskFreeExtraction (stakeEcosystem attacker initPred) attacker := by
  apply noRiskFreeExtraction_of_step (stakeEcosystem attacker initPred) (StakeInv attacker) attacker
  · exact inductive_invariant _ _ hInit hStepAll
  · exact hStepAll
  · intro s a s' hInv hPerm hOk
    exact ((stepStake_preserves attacker s a s' hInv.1 hOk).2 hInv.2 hPerm).2

/-- **Law II (`GlobalVaultSolvency`)**: Every stake account covers its delegation + rent reserve. -/
theorem law2_globalVaultSolvency (attacker : Pubkey) (initPred : StakeWorld → Prop)
    (hInit : ∀ s, initPred s → ∀ pk, AccountSolvent (s.accounts pk) s.rentReserve) :
    GlobalVaultSolvency (stakeEcosystem attacker initPred) :=
  globalVaultSolvency_of_inv (stakeEcosystem attacker initPred)
    (fun s => ∀ pk, AccountSolvent (s.accounts pk) s.rentReserve)
    hInit (fun s a s' hS hOk => (stepStake_preserves attacker s a s' hS hOk).1) (fun _ v h => h v)

/-- **Law III (`VaultLiveness`)**: When `epochRewardsActive = false`, every user `u` with a positive
    unlocked matured claim against `v` (`u ≠ v`) can withdraw `≥ maturedClaim` permissionlessly. -/
theorem law3_vaultLiveness (attacker : Pubkey) (initPred : StakeWorld → Prop)
    (hInit : ∀ s, initPred s → StakeInv attacker s)
    (hStepAll : ∀ s a s', StakeInv attacker s → stepStake s a = .ok s' → StakeInv attacker s') :
    VaultLiveness (stakeEcosystem attacker initPred)
      (fun s => s.epochRewardsActive = false ∧ s.rentReserve > 0 ∧ ∀ v, (s.accounts v).authorized.withdrawer ≠ v) := by
  apply vaultLiveness_of_inv (stakeEcosystem attacker initPred) (StakeInv attacker) _ hInit hStepAll
  intro s u v hInv ⟨hNotRew, hRentPos, hNeSelf⟩ hPos
  dsimp only [stakeEcosystem] at hPos ⊢
  dsimp only [stakeMaturedClaim] at hPos
  split at hPos
  · rename_i hCond; rcases hCond with ⟨hEqU, hNotLock⟩
    have hNotLockF : (s.accounts v).lockup.isInForce s.clockEpoch s.clockTimestamp none = false := by simpa using hNotLock
    have hNeV : v ≠ (s.accounts v).authorized.withdrawer := fun h => hNeSelf v h.symm
    have hUAtt : u ≠ attacker := by
      have hNeU : (s.accounts v).status ≠ .uninitialized := fun hU => by simp [hU] at hPos
      rw [hEqU]; exact (hInv.2 v).2 hNeU |>.2.1
    refine ⟨.withdraw v u (stakeMaturedClaim u v s) [u] none,
      (s.setAcc v (match (s.accounts v).status with
        | .initialized | .inactiveStake => { s.accounts v with status := .uninitialized, lamports := 0, delegatedStake := 0 }
        | _ => { s.accounts v with lamports := (s.accounts v).lamports - stakeMaturedClaim u v s })).setWallet u (s.wallets u + stakeMaturedClaim u v s),
      fun hEq => absurd hEq hUAtt, ?_, by simp only [StakeWorld.setWallet, ↓reduceIte]; omega⟩
    have hSolv := hInv.1 v
    have hClaimDef : stakeMaturedClaim u v s = match (s.accounts v).status with
      | .initialized | .inactiveStake => (s.accounts v).lamports
      | .fullyActive => (s.accounts v).lamports - ((s.accounts v).delegatedStake + s.rentReserve)
      | _ => 0 := by simp [stakeMaturedClaim, hEqU, hNotLock]
    rw [hClaimDef]
    cases hSt : (s.accounts v).status <;> simp only [hSt] at hPos hSolv ⊢
    · omega
    · simp [stepStake, hNotRew, hNeV, hSt, hEqU, hNotLockF]
    · omega
    · have hLt : (s.accounts v).lamports - ((s.accounts v).delegatedStake + s.rentReserve) ≠ (s.accounts v).lamports := by
        simp only [AccountSolvent, accountLiability, hSt] at hSolv; omega
      have hLe : ¬ ((s.accounts v).lamports - ((s.accounts v).delegatedStake + s.rentReserve) +
          ((s.accounts v).delegatedStake + s.rentReserve) > (s.accounts v).lamports) := by
        simp only [AccountSolvent, accountLiability, hSt] at hSolv; omega
      simp [stepStake, hNotRew, hNeV, hSt, hEqU, hNotLockF, hLt, hLe]
    · omega
    · simp [stepStake, hNotRew, hNeV, hSt, hEqU, hNotLockF]
  · omega

/-! ### 3. Counterexample: `MoveStake` Solvency Gap Under Rising `Rent` (`processor.rs:1366-1371`) -/

/-- **Counterexample (`processor.rs:1366-1371`, Low/Informational)**:
    If cluster `Rent` rises above an existing `Inactive` destination's balance (`2_000_000 < 3_000_000`),
    `MoveStake` checks only `postDstLamports ≥ rentReserve` (`1_002_000_000 ≥ 3_000_000`), NOT
    `postDstLamports ≥ delegatedStake + rentReserve` (`1_003_000_000`), violating `AccountSolvent`. -/
theorem counterexample_moveStake_rising_rent_solvency_gap :
    let auth : Authorized := { staker := 10, withdrawer := 11 }
    let lock : Lockup := { unixTimestamp := 0, epoch := 0, custodian := 12 }
    let srcAcc : StakeAccount := {
      status := .fullyActive, lamports := 2_003_000_000, delegatedStake := 2_000_000_000,
      voter := 99, creditsObserved := 100, deactivationEpoch := EPOCH_MAX, authorized := auth, lockup := lock }
    let dstAcc : StakeAccount := {
      status := .initialized, lamports := 2_000_000, delegatedStake := 0,
      voter := 0, creditsObserved := 0, deactivationEpoch := EPOCH_MAX, authorized := auth, lockup := lock }
    let s : StakeWorld := {
      accounts := fun k => if k = 1 then srcAcc else if k = 2 then dstAcc else default,
      wallets := fun _ => 0, clockEpoch := 50, clockTimestamp := 1000,
      rentReserve := 3_000_000, minDelegation := LAMPORTS_PER_SOL, epochRewardsActive := false }
    ∃ s', stepStake s (.moveStake 1 2 LAMPORTS_PER_SOL [10]) = .ok s' ∧
      (s'.accounts 2).status = .fullyActive ∧ ¬ AccountSolvent (s'.accounts 2) s'.rentReserve := by
  intro auth lock srcAcc dstAcc s
  let newDst : StakeAccount := {
    status := .fullyActive, lamports := 1_002_000_000, delegatedStake := LAMPORTS_PER_SOL,
    voter := 99, creditsObserved := 100, deactivationEpoch := EPOCH_MAX, authorized := auth, lockup := lock }
  let newSrc : StakeAccount := {
    status := .fullyActive, lamports := 1_003_000_000, delegatedStake := 1_000_000_000,
    voter := 99, creditsObserved := 100, deactivationEpoch := EPOCH_MAX, authorized := auth, lockup := lock }
  refine ⟨(s.setAcc 2 newDst).setAcc 1 newSrc, ?_, ?_, ?_⟩
  · simp [stepStake, s, srcAcc, dstAcc, newDst, newSrc, auth, lock, metasCanMerge, Lockup.isInForce, LAMPORTS_PER_SOL]
  · simp [StakeWorld.setAcc, newDst]
  · simp [AccountSolvent, accountLiability, StakeWorld.setAcc, s, newDst, LAMPORTS_PER_SOL]

end Solana.Protocols.SplStake
