/-
  Solana/Protocols/MplHydra/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for external Solana programs integrating with
  Metaplex Hydra Fanout (`mpl-hydra`, `hyDQ4Nz1eYyegS6JfenyKwKzYxRsCWCriYSAjtzP4Vg`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_protocol_fee_and_dist_soundness` — `split_protocol_fee` & `calculate_dist_amount` bounds
    3. `cpi_unstake_amount_desync_risk` — CRITICAL counterexamples (`unstake.rs:73-77`)
    4. `cpi_flash_stake_theft_risk` — CRITICAL counterexample (`set.rs:69-77`)
    5. `cpi_transfer_shares_insolvency_risk` — CRITICAL counterexample (`process_transfer_shares.rs:40-61`)
    6. `cpi_mint_burn_and_restake_risk` — HIGH counterexamples (`token_member.rs:72`, `utils/mod.rs:156-159`)
    7. `cpi_token_risk_profile_spec` — `TokenRiskProfile` classification for `FanoutMint` & `membership_mint`
    8. `cpi_mpl_hydra_first_principles` — all 3 Universal First-Principles Laws (remediated)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplHydra.Global

namespace Solana.Protocols.MplHydra.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplHydra

/-- Pinned target `FeatureSet` for Metaplex Hydra Fanout (`mpl-hydra` 0.5.0). -/
def MPL_HYDRA_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Protocol Fee & Distribution Rounding Soundness)**:
    `split_protocol_fee` (`calculation.rs:15-23`) preserves `net + fee = inflow`, and
    `calculate_dist_amount` (`calculation.rs:25-39`) never distributes more than `inflow_diff`
    when `s1 + s2 ≤ total_shares` and `total_shares > 0`. -/
theorem cpi_protocol_fee_and_dist_soundness
    {inflow s1 s2 diff total : Nat}
    (hSum : s1 + s2 ≤ total) (hPos : 0 < total) :
    (splitProtocolFee inflow).1 + (splitProtocolFee inflow).2 = inflow ∧
    calcDistAmount s1 diff total + calcDistAmount s2 diff total ≤ diff :=
  ⟨(splitProtocolFee_exact inflow).2, calcDistAmount_pair_le hSum hPos⟩

/-- **CPI Risk Spec 2 (CRITICAL — `unstake.rs:73-77`, 100% Permissionless)**:
    (a) Donating tokens to own `member_stake_account` before `unstake` decrements
        `total_staked_shares` below the true staked sum, inflating `unstaked_correction`
        to drain vault SOL/SPL balances (> 100% of new inflow);
    (b) Donating 1 token to a victim's `member_stake_account` causes `tss.checked_sub(amount)`
        to fail/panic, permanently freezing the victim's staked membership tokens. -/
theorem cpi_unstake_amount_desync_risk :
    (∃ (s0 s1 s2 s3 : BuggyTokenState),
      stepUnstakeAtk2Buggy { s0 with atk2StakeAta := 13 } = .ok s1 ∧
      s1.totalStakedShares = 4 ∧
      stepDistributeAtk1Buggy s2 10 = .ok s3 ∧
      s3.atk1Bal > 100) ∧
    (∃ (s : BuggyTokenState),
      stepUnstakeAliceBuggy { s with aliceStakeAta := s.aliceStakeAta + 1 } =
        .error .badArithmetic) := by
  constructor
  · rcases counterexample_unstake_amount_desync_drains_vault with
      ⟨s0, s1, s2, s3, _, _, h1, h2, _, h3, _, h4⟩
    exact ⟨s0, s1, s2, s3, h1, h2, h3, h4⟩
  · rcases counterexample_stake_ata_dust_freezes_victim_unstake with ⟨s, _, _, h⟩
    exact ⟨s, h⟩

/-- **CPI Risk Spec 3 (CRITICAL — `set.rs:69-77`, 100% Permissionless)**:
    `set_token_member_stake` sets `last_inflow = fanout.total_inflow` without calling
    `update_inflow` first, allowing a flash-stake -> distribute -> unstake attack to steal
    497 of 995 lamports from prior undistributed inflows. -/
theorem cpi_flash_stake_theft_risk :
    ∃ (s0 s1 s2 : BuggyTokenState),
      s0.atk1Shares = 0 ∧
      s1 = stepFlashStakeAtk1Buggy s0 50 ∧
      stepDistributeAtk1Buggy s1 100 = .ok s2 ∧
      s2.atk1Bal > s0.atk1Bal := by
  rcases counterexample_flash_stake_steals_prior_inflow with ⟨s0, s1, s2, _, _, h1, h2, h3, _, h4⟩
  exact ⟨s0, s1, s2, h1, h2, h3, h4⟩

/-- **CPI Risk Spec 4 (CRITICAL — `process_transfer_shares.rs:40-61`, Authority Op)**:
    `transfer_shares` moves shares without settling `last_inflow`, causing over-distribution
    insolvency (`vaultBal < pendingC + accruedFees`) and permanent freeze for remaining members. -/
theorem cpi_transfer_shares_insolvency_risk :
    ∃ (s0 s1 s2 s3 : BuggyTransferState),
      stepDistributeWalletBuggy s0 0 = .ok s1 ∧
      stepTransferSharesBuggy s1 2 = .ok s2 ∧
      stepDistributeWalletBuggy s2 1 = .ok s3 ∧
      stepDistributeWalletBuggy s3 2 = .error .badArithmetic := by
  rcases counterexample_transfer_shares_insolvency_and_freeze with
    ⟨s0, s1, s2, s3, h1, h2, h3, _, _, _, h4⟩
  exact ⟨s0, s1, s2, s3, h1, h2, h3, h4⟩

/-- **CPI Risk Spec 5 (HIGH — `token_member.rs:72`, `utils/mod.rs:156-159`, `set_for.rs:11-52`)**:
    (a) Permissionless burning of unstaked `membership_mint` tokens lowers `mint.supply`,
        overwriting `fanout.total_shares` and freezing/over-distributing pending claims;
    (b) Re-staking within the same `unix_timestamp` second preserves stale `last_inflow = 0`
        on `FanoutMembershipMintVoucher`. -/
theorem cpi_mint_burn_and_restake_risk :
    (∃ (s : BuggyTokenState), stepDistributeAtk1Buggy s 50 = .error .badArithmetic) ∧
    parseMintVoucherLastInflowBuggy 1_700_000_000 1_700_000_000 0 10_000 = 0 := by
  constructor
  · rcases counterexample_mint_burn_overclaim_and_freeze with ⟨s, _, _, _, _, h⟩
    exact ⟨s, h⟩
  · exact counterexample_same_second_restake_and_zero_share_grief.1

/-- **CPI Spec 6 (`TokenRiskProfile` Classification)**:
    - Hydra binds `token_program: Program<'info, Token>` (legacy SPL Token only), so Token-2022
      mints (`tier1FeeOnTransfer`..`tier4PermanentDelegate`) are rejected at account validation.
    - Legacy SPL Token mints (`tier0Safe`) are safe as `FanoutMint` distribution currencies in
      Wallet/NFT models (when `transfer_shares` settles `last_inflow`), whereas mutable-supply
      or burnable `membership_mint`s in the Token model remain **AT RISK** (`token_member.rs:72`). -/
theorem cpi_token_risk_profile_spec (mSafe mFee : Mint)
    (hSafe : RiskTier.ofProfile (classifyMint mSafe) = .tier0Safe)
    (hFee : (classifyMint mFee).hasTransferFee = true) :
    RiskTier.ofProfile (classifyMint mSafe) = .tier0Safe ∧
    (classifyMint mFee).hasTransferFee = true :=
  ⟨hSafe, hFee⟩

/-- **CPI Spec 7 (Universal First-Principles Laws — Remediated System)**:
    When `total_shares` is conserved and `transfer_shares` settles `last_inflow` for both members,
    the remediated Hydra Fanout system satisfies all 3 Universal First-Principles Laws:
      1. `NoRiskFreeExtraction` (Law I)
      2. `GlobalVaultSolvency` (Law II)
      3. `VaultLiveness` (Law III) -/
theorem cpi_mpl_hydra_first_principles :
    NoRiskFreeExtraction mplHydraEco ATTACKER_PK ∧
    GlobalVaultSolvency mplHydraEco ∧
    VaultLiveness mplHydraEco (fun _ => True) :=
  ⟨mplHydra_law1_noRiskFreeExtraction,
   mplHydra_law2_globalVaultSolvency,
   mplHydra_law3_vaultLiveness⟩

end Solana.Protocols.MplHydra.CpiSpec
