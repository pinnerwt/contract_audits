/-
  Solana/Protocols/SplStake/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for Solana Foundation Native/BPF Stake Program (`spl-stake` v5.1.0, `Stake11111111111111111111111111111111111111`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplStake.Global

namespace Solana.Protocols.SplStake.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.SplStake

/-- Pinned target `FeatureSet` for `spl-stake` v5.1.0 (`Stake11111111111111111111111111111111111111`, SBPFv2). -/
def SPL_STAKE_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Asset Risk Classification (Native Lamports / `Tier0_Safe`) -/

/-- `spl-stake` operates exclusively on native SOL lamports (zero SPL Token / Token-2022 CPIs).
    Classic SPL Token LSTs backed by native stake accounts (with `freezeAuthority = none`) are `Tier0_Safe`. -/
theorem splStake_backed_classic_lst_tier0 (lstMint : Mint)
    (hKind : lstMint.programKind = .splToken) (hFreeze : lstMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint lstMint) = .tier0Safe ∧ isSafeMint lstMint := by
  have hTier : RiskTier.ofProfile (classifyMint lstMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint lstMint hTier⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-- **CPI Spec 1 (`DelegateStake`)**: Preserves global solvency, leaves `pk`'s lamports/authorities/lockup
    and all unrelated accounts & wallets unchanged. -/
theorem cpi_delegate_spec {s s' : StakeWorld} {pk voter : Pubkey} {voteCredits : Nat} {signers : List Pubkey}
    (hSolv : ∀ k, AccountSolvent (s.accounts k) s.rentReserve)
    (hOk : stepStake s (.delegate pk voter voteCredits signers) = .ok s') :
    (∀ k, AccountSolvent (s'.accounts k) s'.rentReserve) ∧
    (s'.accounts pk).lamports = (s.accounts pk).lamports ∧
    (s'.accounts pk).authorized = (s.accounts pk).authorized ∧
    (s'.accounts pk).lockup = (s.accounts pk).lockup ∧
    (∀ k, k ≠ pk → s'.accounts k = s.accounts k) ∧ (∀ w, s'.wallets w = s.wallets w) := by
  have hSolv' := (stepStake_preserves 0 s _ s' hSolv hOk).1
  unfold stepStake at hOk; esplit hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
  cases hSt : (s.accounts pk).status <;> simp only [hSt] at hOk
  · simp at *
  · injection hOk with hs'; subst hs'
    exact ⟨hSolv', by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc],
           fun k hne => by simp [StakeWorld.setAcc, hne], fun _ => rfl⟩
  · injection hOk with hs'; subst hs'
    exact ⟨hSolv', by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc],
           fun k hne => by simp [StakeWorld.setAcc, hne], fun _ => rfl⟩
  · cases hOk
  · split at hOk
    · esplit hOk; injection hOk with hs'; subst hs'
      exact ⟨hSolv', by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc],
             fun k hne => by simp [StakeWorld.setAcc, hne], fun _ => rfl⟩
    · cases hOk
  · injection hOk with hs'; subst hs'
    exact ⟨hSolv', by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc],
           fun k hne => by simp [StakeWorld.setAcc, hne], fun _ => rfl⟩

/-- **CPI Spec 2 (`Split`)**: Preserves global solvency, conserves `src.lamports + dst.lamports`,
    copies `src.lockup` & `src.authorized` to `dst` (zero lockup bypass), and frames unrelated accounts. -/
theorem cpi_split_spec {s s' : StakeWorld} {src dst : Pubkey} {lamports : Nat} {signers : List Pubkey}
    (hSolv : ∀ k, AccountSolvent (s.accounts k) s.rentReserve)
    (hOk : stepStake s (.split src dst lamports signers) = .ok s') :
    (∀ k, AccountSolvent (s'.accounts k) s'.rentReserve) ∧
    (s'.accounts src).lamports + (s'.accounts dst).lamports = (s.accounts src).lamports + (s.accounts dst).lamports ∧
    (s'.accounts dst).lockup = (s.accounts src).lockup ∧
    (s'.accounts dst).authorized = (s.accounts src).authorized ∧
    (∀ k, k ≠ src → k ≠ dst → s'.accounts k = s.accounts k) ∧ (∀ w, s'.wallets w = s.wallets w) := by
  have hSolv' := (stepStake_preserves 0 s _ s' hSolv hOk).1
  unfold stepStake at hOk; esplit hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have hNe : src ≠ dst := by intro heq; simp [heq] at *
  have hNeSym : dst ≠ src := hNe.symm
  have hLe : lamports ≤ (s.accounts src).lamports := by
    by_cases hGt : lamports > (s.accounts src).lamports
    · simp_all
    · omega
  split at hOk
  · rename_i hEqB; have hEq : lamports = (s.accounts src).lamports := by simpa using hEqB
    esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    refine ⟨hSolv', ?_, by simp [StakeWorld.setAcc, hNeSym], by simp [StakeWorld.setAcc, hNeSym],
            fun k h1 h2 => by simp [StakeWorld.setAcc, h1, h2], fun _ => rfl⟩
    simp only [StakeWorld.setAcc, ↓reduceIte, hNeSym]; omega
  · split at hOk
    · esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨hSolv', ?_, by simp [StakeWorld.setAcc, hNeSym], by simp [StakeWorld.setAcc, hNeSym],
              fun k h1 h2 => by simp [StakeWorld.setAcc, h1, h2], fun _ => rfl⟩
      simp only [StakeWorld.setAcc, ↓reduceIte, hNeSym]; omega
    · esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨hSolv', ?_, by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc],
              fun k h1 h2 => by simp [StakeWorld.setAcc, h1, h2], fun _ => rfl⟩
      simp only [StakeWorld.setAcc, ↓reduceIte, hNe]; omega

/-- **CPI Spec 3 (`Withdraw`)**: Preserves global solvency, conserves `src.lamports + wallets dst`,
    credits `wallets dst` by `lamports`, and leaves all unrelated accounts & wallets unchanged. -/
theorem cpi_withdraw_spec {s s' : StakeWorld} {src dst : Pubkey} {lamports : Nat}
    {signers : List Pubkey} {cust : Option Pubkey}
    (hSolv : ∀ k, AccountSolvent (s.accounts k) s.rentReserve)
    (hOk : stepStake s (.withdraw src dst lamports signers cust) = .ok s') :
    (∀ k, AccountSolvent (s'.accounts k) s'.rentReserve) ∧
    (s'.accounts src).lamports + s'.wallets dst = (s.accounts src).lamports + s.wallets dst ∧
    s'.wallets dst = s.wallets dst + lamports ∧
    (∀ k, k ≠ src → s'.accounts k = s.accounts k) ∧ (∀ w, w ≠ dst → s'.wallets w = s.wallets w) := by
  have hSolv' := (stepStake_preserves 0 s _ s' hSolv hOk).1
  unfold stepStake at hOk; esplit hOk; dsimp only at hOk; esplit hOk
  cases hSt : (s.accounts src).status <;> simp only [hSt] at hOk
  · esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    refine ⟨hSolv', ?_, by simp [StakeWorld.setWallet, StakeWorld.setAcc],
            fun k hne => by simp [StakeWorld.setWallet, StakeWorld.setAcc, hne],
            fun w hne => by simp [StakeWorld.setWallet, StakeWorld.setAcc, hne]⟩
    simp only [StakeWorld.setWallet, StakeWorld.setAcc, ↓reduceIte]; omega
  all_goals
    esplit hOk; esplit hOk; split at hOk
    · rename_i hEqB; have hEq : lamports = (s.accounts src).lamports := by simpa using hEqB
      esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨hSolv', ?_, by simp [StakeWorld.setWallet, StakeWorld.setAcc],
              fun k hne => by simp [StakeWorld.setWallet, StakeWorld.setAcc, hne],
              fun w hne => by simp [StakeWorld.setWallet, StakeWorld.setAcc, hne]⟩
      simp only [StakeWorld.setWallet, StakeWorld.setAcc, ↓reduceIte]; omega
    · esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨hSolv', ?_, by simp [StakeWorld.setWallet, StakeWorld.setAcc],
              fun k hne => by simp [StakeWorld.setWallet, StakeWorld.setAcc, hne],
              fun w hne => by simp [StakeWorld.setWallet, StakeWorld.setAcc, hne]⟩
      simp only [StakeWorld.setWallet, StakeWorld.setAcc, ↓reduceIte]; omega

/-- **CPI Spec 4 (`Merge`)**: Preserves global solvency, drains `src` to `uninitialized` (`lamports = 0`),
    transfers all `src.lamports` to `dst`, and leaves all unrelated accounts & wallets unchanged. -/
theorem cpi_merge_spec {s s' : StakeWorld} {dst src : Pubkey} {signers : List Pubkey}
    (hSolv : ∀ k, AccountSolvent (s.accounts k) s.rentReserve)
    (hOk : stepStake s (.merge dst src signers) = .ok s') :
    (∀ k, AccountSolvent (s'.accounts k) s'.rentReserve) ∧
    (s'.accounts src).status = .uninitialized ∧ (s'.accounts src).lamports = 0 ∧
    (s'.accounts dst).lamports = (s.accounts dst).lamports + (s.accounts src).lamports ∧
    (∀ k, k ≠ src → k ≠ dst → s'.accounts k = s.accounts k) ∧ (∀ w, s'.wallets w = s.wallets w) := by
  have hSolv' := (stepStake_preserves 0 s _ s' hSolv hOk).1
  unfold stepStake at hOk; esplit hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have hNe : dst ≠ src := by intro heq; simp [heq] at *
  cases hDs : (s.accounts dst).status <;> cases hSs : (s.accounts src).status <;> simp only [hDs, hSs] at hOk
  all_goals try (cases hOk; done)
  all_goals try (
    injection hOk with hs'; subst hs'
    exact ⟨hSolv', by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc, hNe],
           fun k h1 h2 => by simp [StakeWorld.setAcc, h1, h2], fun _ => rfl⟩)
  all_goals (
    esplit hOk; split at hOk
    · cases hOk
    · injection hOk with hs'; subst hs'
      exact ⟨hSolv', by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc], by simp [StakeWorld.setAcc, hNe],
             fun k h1 h2 => by simp [StakeWorld.setAcc, h1, h2], fun _ => rfl⟩)

/-- **CPI Spec 5 (`MoveLamports`)**: Preserves global solvency, conserves `src.lamports + dst.lamports`,
    preserves `delegatedStake` on both accounts, and leaves unrelated accounts & wallets unchanged. -/
theorem cpi_moveLamports_spec {s s' : StakeWorld} {src dst : Pubkey} {amount : Nat} {signers : List Pubkey}
    (hSolv : ∀ k, AccountSolvent (s.accounts k) s.rentReserve)
    (hOk : stepStake s (.moveLamports src dst amount signers) = .ok s') :
    (∀ k, AccountSolvent (s'.accounts k) s'.rentReserve) ∧
    (s'.accounts src).lamports + (s'.accounts dst).lamports = (s.accounts src).lamports + (s.accounts dst).lamports ∧
    (s'.accounts src).delegatedStake = (s.accounts src).delegatedStake ∧
    (s'.accounts dst).delegatedStake = (s.accounts dst).delegatedStake ∧
    (∀ k, k ≠ src → k ≠ dst → s'.accounts k = s.accounts k) ∧ (∀ w, s'.wallets w = s.wallets w) := by
  have hSolv' := (stepStake_preserves 0 s _ s' hSolv hOk).1
  unfold stepStake at hOk; esplit hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  have hNe : src ≠ dst := by intro heq; simp [heq] at *
  refine ⟨hSolv', ?_, by simp [StakeWorld.setAcc, hNe], by simp [StakeWorld.setAcc],
          fun k h1 h2 => by simp [StakeWorld.setAcc, h1, h2], fun _ => rfl⟩
  simp only [StakeWorld.setAcc, ↓reduceIte, hNe]
  have hs := hSolv src
  cases h : (s.accounts src).status <;> simp_all [AccountSolvent, accountLiability] <;> omega

/-! ### 3. Re-Exported Rising-Rent Caveat for Downstream Integrators -/

/-- Re-export: `MoveStake` (`processor.rs:1366-1371`) into an under-rented `Inactive` destination
    can violate `AccountSolvent` if cluster `Rent` increases after initialization. -/
abbrev integrator_caveat_moveStake_rising_rent := @counterexample_moveStake_rising_rent_solvency_gap

end Solana.Protocols.SplStake.CpiSpec
