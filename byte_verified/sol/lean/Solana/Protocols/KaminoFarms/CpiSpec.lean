/-
  Solana/Protocols/KaminoFarms/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Kamino Farms (`kfarms`).

  Provides reusable CPI contract theorems (postconditions + non-interference frame
  conditions on unrelated users & SPL token accounts) + `TokenRiskProfile` classification
  + re-exported counterexamples for external integrators (e.g., Kamino Lend, vaults).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.KaminoFarms.Global

namespace Solana.Protocols.KaminoFarms.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.KaminoFarms

/-- Pinned target `FeatureSet` for Kamino Farms (`kfarms`). -/
def KFARMS_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Staking Mint Immunity**: `handler_stake.rs:97` and `handler_withdraw_unstaked_deposits.rs:89`
  strictly enforce `Program<'info, Token>` (legacy `Tokenkeg`, `.splToken`).
  Therefore staked farm tokens are structurally immune to Token-2022 `TransferFee`,
  `TransferHook`, and `PermanentDelegate` (`isSafeMint stakeMint`).
-/
theorem kfarms_stake_mint_immune_to_token2022 (stakeMint : Mint)
    (hKind : stakeMint.programKind = .splToken) :
    (classifyMint stakeMint).hasTransferFee = false ∧
    (classifyMint stakeMint).hasTransferHook = false ∧
    (classifyMint stakeMint).hasPermanentDelegate = false ∧
    (classifyMint stakeMint).isNonTransferable = false ∧
    isSafeMint stakeMint := by
  simp [classifyMint, hKind]; exact Or.inl hKind

/--
  **Reward Mint Validation (`utils/constraints.rs:47-95`)**:
  `validateRewardTokenExtensions m = true` guarantees no `TransferHook` CPI reentrancy and
  no `NonTransferable` extension, while `PermanentDelegate` IS explicitly whitelisted (line 39).
-/
theorem kfarms_reward_mint_validated_blocks_hook_and_nontransferable (rm : Mint)
    (hVal : validateRewardTokenExtensions rm = true) :
    (classifyMint rm).hasTransferHook = false ∧
    (classifyMint rm).isNonTransferable = false := by
  unfold validateRewardTokenExtensions at hVal
  cases hk : rm.programKind <;> simp [classifyMint, hk] at hVal ⊢
  exact ⟨by cases h : rm.extensions.transferHook <;> simp_all, hVal.2⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications (Postconditions + Frame Conditions) -/

/-- **CPI Spec 1 (`cpi::stake`)**: Preserves `FarmInvariants`, unrelated users, and
    all SPL token accounts outside `{userAta, farmVault}`. -/
theorem cpi_stake_spec
    {s s' : KfarmsState} {userPk ownerPk userAta : Pubkey} {amount issuedAmt ts : Nat}
    (hInv : FarmInvariants s)
    (hNeRew : userAta ≠ s.farm.reward.rewardsVault)
    (hOk  : stepKfarms s (.stake userPk ownerPk userAta amount issuedAmt ts) = .ok s') :
    FarmInvariants s' ∧
    (∀ otherPk, otherPk ≠ userPk → s'.users otherPk = s.users otherPk) ∧
    (∀ pk, pk ≠ userAta → pk ≠ s.farm.farmVault → s'.tokens.accounts pk = s.tokens.accounts pk) := by
  unfold stepKfarms at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hNeAta, hOk⟩ := ite_err_eq_ok hOk
  cases hu : s.users userPk with | none => rw [hu] at hOk; cases hOk | some u =>
  rw [hu] at hOk; dsimp only [bind, Except.bind] at hOk
  cases hrg : refreshGlobalReward s.farm issuedAmt ts with | error _ => rw [hrg] at hOk; cases hOk | ok f1 =>
  rw [hrg] at hOk; dsimp only at hOk
  cases ht : liftTok (transferChecked s.tokens .splToken
    userAta f1.tokenMint f1.farmVault ownerPk true amount f1.tokenDecimals) with
  | error _ => rw [ht] at hOk; cases hOk
  | ok out =>
    rw [ht] at hOk; dsimp only at hOk
    have hRg := refreshGlobalReward_conserves_accounting hrg
    have hZeroFee : ∀ m, s.tokens.mints f1.tokenMint = some m → validateRewardTokenExtensions m = true := by
      intro m hm; have htc := liftTok_eq_ok ht; unfold transferChecked at htc; simp [hm] at htc
      cases hmk : m.programKind
      · simp [validateRewardTokenExtensions, hmk]
      · cases hs1 : s.tokens.accounts userAta <;> cases hd1 : s.tokens.accounts f1.farmVault <;>
        simp [hs1, hd1, hmk] at htc; all_goals (split at htc <;> cases htc)
    obtain ⟨_, ⟨dst, dst', hDst, hDst', hDstAmt⟩, hFrame⟩ :=
      transferChecked_exact_dst_and_src (by rw [hRg.2.1]; exact hNeAta) hZeroFee (liftTok_eq_ok ht)
    rcases hInv with ⟨hT, hL, hNeV, ⟨fa, hFa, hFaLe⟩, ⟨ra, hRa, hRaLe⟩⟩
    rw [hRg.2.1, hFa] at hDst; injection hDst with hEq; subst hEq
    have hRewSolv : ∃ acc, out.newState.accounts f1.reward.rewardsVault = some acc ∧
        f1.reward.rewardsAvailable + f1.reward.rewardsIssuedUnclaimed ≤ acc.amount := by
      rw [hRg.2.2.1]
      exact ⟨ra, by rw [hFrame _ (Ne.symm hNeRew) (by rw [hRg.2.1]; exact Ne.symm hNeV)]; exact hRa, by omega⟩
    split at hOk <;> (
      cases hc : convertAmountToStake _ _ _ with | error _ => rw [hc] at hOk; cases hOk | ok g =>
      rw [hc] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hs'; subst hs'
      refine ⟨⟨by simpa [KfarmsState.setUser, hRg.2.2.2.2.2.2.1] using hT,
               by simpa [KfarmsState.setUser, hRg.2.2.2.2.2.2.2.1] using hL,
               by simpa [KfarmsState.setUser, hRg.2.1, hRg.2.2.1] using hNeV,
               ⟨dst', by simp [KfarmsState.setUser, hDst'], by simp only [KfarmsState.setUser]; omega⟩,
               hRewSolv⟩,
              fun otherPk hne => by simp [KfarmsState.setUser, hne],
              fun pk h1 h2 => hFrame pk h1 (by rw [hRg.2.1]; exact h2)⟩)

/-- **CPI Spec 2 (`cpi::unstake`)**: Preserves `FarmInvariants`, conserves stake+pending+slashed,
    sets cooldown `ts + withdrawalCooldownPeriod`, preserves unrelated users, and leaves `tokens` unchanged. -/
theorem cpi_unstake_spec
    {s s' : KfarmsState} {userPk : Pubkey} {reqShares effPenaltyBps issuedAmt ts : Nat}
    (hInv : FarmInvariants s)
    (hOk  : stepKfarms s (.unstake userPk reqShares effPenaltyBps issuedAmt ts) = .ok s') :
    FarmInvariants s' ∧
    s'.farm.totalStakedAmount + s'.farm.totalPendingAmount + s'.farm.slashedAmountCurrent =
      s.farm.totalStakedAmount + s.farm.totalPendingAmount + s.farm.slashedAmountCurrent ∧
    (∃ u', s'.users userPk = some u' ∧ u'.pendingWithdrawalUnstakeTs = ts + s.farm.withdrawalCooldownPeriod) ∧
    (∀ otherPk, otherPk ≠ userPk → s'.users otherPk = s.users otherPk) ∧
    s'.tokens = s.tokens := by
  obtain ⟨hInv', hCons, hCool⟩ := unstake_preserves_invariants_and_cooldown hInv hOk
  refine ⟨hInv', hCons, hCool, ?_, ?_⟩
  all_goals (
    unfold stepKfarms at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hu : s.users userPk with | none => rw [hu] at hOk; cases hOk | some u =>
    rw [hu] at hOk; dsimp only [bind, Except.bind] at hOk
    cases hrg : refreshGlobalReward s.farm issuedAmt ts with | error _ => rw [hrg] at hOk; cases hOk | ok f1 =>
    rw [hrg] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hp : applyEarlyWithdrawalPenalty effPenaltyBps _ with | error _ => rw [hp] at hOk; cases hOk | ok pair =>
    rw [hp] at hOk; dsimp only at hOk
    cases hc : convertAmountToStake _ _ _ with | error _ => rw [hc] at hOk; cases hOk | ok g =>
    rw [hc] at hOk; dsimp only at hOk; injection hOk with hs'; subst hs'
    first | (intro otherPk hne; simp [KfarmsState.setUser, hne]) | rfl)

/-- **CPI Spec 3 (`cpi::withdraw_unstaked_deposits`)**: Preserves `FarmInvariants`, enforces
    cooldown `u.pendingWithdrawalUnstakeTs ≤ ts`, preserves unrelated users, and preserves all
    SPL token accounts outside `{farmVault, userAta}`. -/
theorem cpi_withdraw_unstaked_spec
    {s s' : KfarmsState} {userPk userAta : Pubkey} {ts : Nat}
    (hInv : FarmInvariants s)
    (hOk  : stepKfarms s (.withdrawUnstaked userPk userAta ts) = .ok s') :
    FarmInvariants s' ∧
    (∃ u, s.users userPk = some u ∧ u.pendingWithdrawalUnstakeTs ≤ ts) ∧
    (∀ otherPk, otherPk ≠ userPk → s'.users otherPk = s.users otherPk) ∧
    (∀ pk, pk ≠ s.farm.farmVault → pk ≠ userAta → s'.tokens.accounts pk = s.tokens.accounts pk) := by
  obtain ⟨hInv', hCool⟩ := withdrawUnstaked_preserves_invariants hInv hOk
  unfold stepKfarms at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNeAta, hOk⟩ := ite_err_eq_ok hOk
  cases hu : s.users userPk with | none => rw [hu] at hOk; cases hOk | some u =>
  rw [hu] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only [bind, Except.bind] at hOk
  cases ht : liftTok (transferChecked s.tokens .splToken _ _ _ _ _ _ _) with
  | error _ => rw [ht] at hOk; cases hOk
  | ok out =>
    rw [ht] at hOk; dsimp only at hOk; injection hOk with hs'; subst hs'
    have hZF : ∀ m, s.tokens.mints s.farm.tokenMint = some m → validateRewardTokenExtensions m = true := by
      intro m hm; have htc := liftTok_eq_ok ht; unfold transferChecked at htc; simp [hm] at htc
      cases hmk : m.programKind
      · simp [validateRewardTokenExtensions, hmk]
      · cases hs1 : s.tokens.accounts s.farm.farmVault <;> cases hd1 : s.tokens.accounts userAta <;>
        simp [hs1, hd1, hmk] at htc; all_goals (split at htc <;> cases htc)
    exact ⟨hInv', by simpa [hu] using hCool, fun otherPk hne => by simp [KfarmsState.setUser, hne],
      (transferChecked_exact_dst_and_src (Ne.symm hNeAta) hZF (liftTok_eq_ok ht)).2.2⟩

/-! ### 3. Re-Exported Counterexamples for External Integrators -/

/-- Re-export: `reward_user_once` (`farm_operations.rs:732-754`) breaks `RewardVaultSolvency`. -/
abbrev cpi_caveat_reward_user_once_insolvency :=
  @counterexample_reward_user_once_breaks_reward_vault_solvency

/-- Re-export: Whitelisted `PermanentDelegate` (`utils/constraints.rs:39`) drains `rewards_vault`. -/
abbrev cpi_caveat_permanent_delegate_drains_reward_vault :=
  @counterexample_permanent_delegate_drains_reward_vault

/-- Re-export: Unchecked `is_farm_frozen` (`farm_operations.rs:1018`) burns stake on `unstake`. -/
abbrev cpi_caveat_frozen_farm_unchecked_unstake :=
  @counterexample_frozen_farm_unchecked_unstake_burns_stake

end Solana.Protocols.KaminoFarms.CpiSpec
