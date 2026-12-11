/-
  Solana/Protocols/Quarry/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Quarry (`quarry-mine`, `quarry-merge-mine`,
  `quarry-mint-wrapper`, `quarry-redeemer`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.Quarry.Global

namespace Solana.Protocols.Quarry.CpiSpec

open Solana.Runtime Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.Quarry

/-- Pinned target `FeatureSet` for Quarry programs (`v5.3.0`). -/
def QUARRY_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Legacy SPL Token Immunity (All 4 Programs)**:
  `quarry-mine` (`lib.rs:521`), `quarry-merge-mine` (`lib.rs:192,270,295,402`),
  `quarry-mint-wrapper` (`lib.rs:234`), and `quarry-redeemer` (`lib.rs:141`) all
  strictly enforce `Program<'info, Token>` (legacy `Tokenkeg`, `.splToken`).
  Therefore all Quarry vaults and mints are structurally immune to Token-2022
  `TransferFee`, `TransferHook` CPI reentrancy, and `PermanentDelegate` (`isSafeMint`).
-/
theorem quarry_mints_immune_to_token2022 (m : Mint) (hKind : m.programKind = .splToken) :
    (classifyMint m).hasTransferFee = false ∧
    (classifyMint m).hasTransferHook = false ∧
    (classifyMint m).hasPermanentDelegate = false ∧
    (classifyMint m).isNonTransferable = false ∧
    isSafeMint m := by
  simp [classifyMint, hKind]; exact Or.inl hKind

/-! ### 2. Caller-Facing CPI Hoare Specifications (Postconditions + Frame Conditions) -/

/-- **CPI Spec 1 (`quarry_mint_wrapper::cpi::perform_mint`)**:
    Enforces `rewardMintSupply ≤ hardCap`, decrements both `minterAllowance` and
    `totalAllowance` by `amount`, increments `rewardMintSupply` by `amount`, and
    requires `minterAllowance > 0` even when `amount = 0`. -/
theorem cpi_perform_mint_spec {mw mw' : MintWrapperState} {amount : Nat}
    (hAlw : mw.totalAllowance ≥ mw.minterAllowance)
    (hOk : stepPerformMint mw amount = .ok mw') :
    mw.minterAllowance > 0 ∧
    mw'.rewardMintSupply ≤ mw'.hardCap ∧
    mw'.totalAllowance ≥ mw'.minterAllowance ∧
    mw'.rewardMintSupply = mw.rewardMintSupply + amount ∧
    mw'.minterAllowance + amount = mw.minterAllowance ∧
    mw'.hardCap = mw.hardCap := by
  unfold stepPerformMint at hOk
  obtain ⟨hPos, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hLe, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hCap', hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hTot, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hEq; subst hEq; dsimp only
  exact ⟨by omega, by omega, by omega, rfl, by omega, rfl⟩

/-- **CPI Spec 2 (`quarry_redeemer::cpi::redeem_tokens`)**:
    Preserves `QuarryInv`, burns `amount` IOU 1:1 for `amount` redemption tokens,
    and frames `merge`, `mintWrapper`, and `primaryMiner` untouched. -/
theorem cpi_redeem_tokens_spec {s s' : QuarryState} {amount : Nat}
    (hInv : QuarryInv s)
    (hOk : stepRedeemTokens s amount = .ok s') :
    QuarryInv s' ∧
    s'.userIouBal + amount = s.userIouBal ∧
    s'.userRedeemBal = s.userRedeemBal + amount ∧
    s'.redeemer.redemptionVaultBal + amount = s.redeemer.redemptionVaultBal ∧
    s'.redeemer.iouMintSupply + amount = s.redeemer.iouMintSupply ∧
    s'.merge = s.merge ∧ s'.mintWrapper = s.mintWrapper ∧ s'.primaryMiner = s.primaryMiner := by
  have hInv' := stepQuarry_preserves_inv hInv (a := .redeemTokens amount) hOk
  unfold stepRedeemTokens at hOk
  obtain ⟨hU, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hV, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hSup, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only
  exact ⟨hInv', by omega, rfl, by omega, by omega, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`quarry_merge_mine::cpi::stake_primary_miner`)**:
    Preserves `QuarryInv`, transfers `amount` from `userPrimaryBal` into `primaryVaultBal`,
    maintains `mmPrimaryBalance = primaryMiner.balance`, and frames `replicaMiner`,
    `mintWrapper`, and `redeemer` untouched. -/
theorem cpi_stake_primary_spec {s s' : QuarryState} {amount : Nat}
    (hInv : QuarryInv s)
    (hOk : stepStakePrimary s amount = .ok s') :
    QuarryInv s' ∧
    s'.primaryVaultBal = s.primaryVaultBal + amount ∧
    s'.merge.mmPrimaryBalance = s.merge.mmPrimaryBalance + amount ∧
    s'.userPrimaryBal + amount = s.userPrimaryBal ∧
    s'.replicaMiner = s.replicaMiner ∧ s'.mintWrapper = s.mintWrapper ∧ s'.redeemer = s.redeemer := by
  have hInv' := stepQuarry_preserves_inv hInv (a := .stakePrimary amount) hOk
  unfold stepStakePrimary at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  rcases ite_ok_eq_ok hOk with ⟨hz, rfl⟩ | ⟨_, hOk⟩
  · subst hz; exact ⟨hInv', by omega, by omega, by omega, rfl, rfl, rfl⟩
  · obtain ⟨hLe, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hEq; subst hEq; dsimp only
    exact ⟨hInv', rfl, rfl, by omega, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`quarry_merge_mine::cpi::unstake_primary_miner`)**:
    Preserves `QuarryInv`, requires `mmReplicaBalance = 0`, returns `amount` to
    `userPrimaryBal`, and frames `replicaMiner`, `mintWrapper`, and `redeemer` untouched. -/
theorem cpi_unstake_primary_spec {s s' : QuarryState} {amount : Nat}
    (hInv : QuarryInv s)
    (hOk : stepUnstakePrimary s amount = .ok s') :
    QuarryInv s' ∧
    s.merge.mmReplicaBalance = 0 ∧
    s'.userPrimaryBal = s.userPrimaryBal + amount ∧
    s'.primaryVaultBal + amount = s.primaryVaultBal ∧
    s'.replicaMiner = s.replicaMiner ∧ s'.mintWrapper = s.mintWrapper ∧ s'.redeemer = s.redeemer := by
  have hInv' := stepQuarry_preserves_inv hInv (a := .unstakePrimary amount) hOk
  unfold stepUnstakePrimary at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hZero, hOk⟩ := ite_err_eq_ok hOk
  rcases ite_ok_eq_ok hOk with ⟨hz, rfl⟩ | ⟨_, hOk⟩
  · subst hz; exact ⟨hInv', by omega, by omega, by omega, rfl, rfl, rfl⟩
  · obtain ⟨hBounds, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only
    exact ⟨hInv', by omega, rfl, by omega, rfl, rfl, rfl⟩

/-! ### 3. Re-Exported Integrator Warnings (Counterexamples) -/

/-- Integrator Warning 1: Any paused third-party Replica Rewarder permanently freezes
    Primary LP withdrawal in `quarry-merge-mine` even when the Primary Rewarder is unpaused. -/
theorem cpi_warning_replica_pause_freezes_primary :
    ¬ VaultLiveness quarryEco (fun s => s.primaryRewarder.isPaused = false) :=
  quarry_law3_primary_liveness_refuted

/-- Integrator Warning 2: `quarry_mine::Payroll::sanity_check` can spuriously revert
    with `UpperboundExceeded` when `miner.rewards_earned ≥ 1` unless `update_quarry_rewards`
    is called first. -/
theorem cpi_warning_sanity_check_off_by_one :
    let q : QuarryPool := ⟨10 ^ 12, 0, 576247267536447296791024, 365000000000000, 100, 1000000⟩
    let m : Miner := ⟨1, 0, 1000000⟩
    ∃ amt, calcRewardsEarned q m 6 = .ok amt ∧ sanityCheck q m amt 6 = .error .UpperboundExceeded :=
  counterexample_sanity_check_reverts_when_rewards_earned_pos

end Solana.Protocols.Quarry.CpiSpec
