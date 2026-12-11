/-
  Solana/Protocols/DualStakingOptions/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Dual Finance Staking Options (`4yx1NJ4Vqf2zT1oVLk4SySBhhDJXmXFt88ncm4gPxtL7`, Anchor 0.27.0):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_fee_and_lot_math_spec` — floor fee & lot math bounds (`fee ≤ payment`, `lots * lotSize ≤ amount`)
    3. `cpi_modify_expiration_reverse_rug_risk` — HIGH counterexample (`modify_expiration.rs:6-48`)
    4. `cpi_withdraw_all_quote_redirect_and_overflow_risk` — MEDIUM counterexamples (`withdraw.rs:146-150, 228-254`)
    5. `cpi_issue_dust_and_zero_lot_risk` — LOW counterexample (`issue.rs:9-35`, `config.rs:33`)
    6. `cpi_spl_token_tier0_only_spec` — classic SPL Token (`Program<'info, Token>`) pinning
    7. `cpi_dual_so_first_principles` — all 3 Universal First-Principles Laws for the remediated core
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.DualStakingOptions.Global

namespace Solana.Protocols.DualStakingOptions.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.DualStakingOptions

/-- Pinned target `FeatureSet` for Dual Finance Staking Options (`staking_options` v0.1.1). -/
def DUAL_SO_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Fee & Lot Rounding Bounds)**:
    `calcExerciseFeeU64`, `calcWithdrawAllFeeSafe`, and `calcIssueLots` never exceed their inputs:
    fees never exceed payment/quote totals, and minted lot backing never exceeds `amount`. -/
theorem cpi_fee_and_lot_math_spec
    {payment exFee totalQuote feeBps wFee amount lotSize lots : Nat} {ex1 ex2 : Bool}
    (hEx : calcExerciseFeeU64 payment ex1 = .ok exFee)
    (hWd : calcWithdrawAllFeeSafe totalQuote feeBps ex2 = .ok wFee)
    (hIs : calcIssueLots amount lotSize = .ok lots) :
    exFee ≤ payment ∧ wFee ≤ totalQuote ∧ lots * lotSize ≤ amount :=
  ⟨calcExerciseFeeU64_le hEx, calcWithdrawAllFeeSafe_le hWd, calcIssueLots_backing_le hIs⟩

/-- **CPI Risk Spec 2 (HIGH — `modify_expiration.rs:6-48` & `withdraw.rs:92-191`)**:
    `modify_expiration` omits `reverse_option_mint.supply == 0`. After a user exercises
    reversibly (`option_mint.supply` drops to `0`), `state.authority` can force-expire the SO,
    blocking `reverse_exercise` (Law III violation) and draining `quote_vault` via `withdraw_all`. -/
theorem cpi_modify_expiration_reverse_rug_risk :
    ∃ (s0 s1 s2 s3 : ReversibleSoState),
      stepExerciseReversible s0 100 = .ok s1 ∧
      stepModifyExpirationBuggy s1 1 0 = .ok s2 ∧
      stepReverseExercise s2 100 = .error .expired ∧
      stepWithdrawAllBuggy s2 1 777 350 = .ok s3 ∧
      s2.aliceReverseOptions = 100 ∧ s3.quoteVault = 0 := by
  rcases counterexample_modify_expiration_rugs_reverse_options with
    ⟨s1, s2, s3, h1, h2, h3, h4, hRev, hQV, _⟩
  exact ⟨_, s1, s2, s3, h1, h2, h3, h4, hRev, hQV⟩

/-- **CPI Risk Spec 3 (MEDIUM — `withdraw.rs:146-150, 228-254`)**:
    (a) `WithdrawAll` omits `quote_account.key() == state.quote_account`, allowing `state.authority`
        to redirect quote proceeds away from the configured treasury;
    (b) `total_quote_tokens.checked_mul(fee_bps)` in `u64` overflows when `quote_vault > u64::MAX / fee_bps`,
        permanently freezing `quote_vault` since no partial-withdraw path exists. -/
theorem cpi_withdraw_all_quote_redirect_and_overflow_risk :
    (∃ (s s' : ReversibleSoState),
      stepWithdrawAllBuggy s 1 777 350 = .ok s' ∧ (777 : Pubkey) ≠ s.configuredQuoteAccount) ∧
    (60000000000000000 ≤ U64_MAX ∧
      calcWithdrawAllFeeU64 60000000000000000 350 false = .error .mathOverflow) := by
  constructor
  · rcases counterexample_withdraw_all_redirects_quote_account with ⟨s', hOk, hNe, _⟩
    exact ⟨_, s', hOk, hNe⟩
  · exact counterexample_withdraw_all_u64_overflow_freezes_quote_vault

/-- **CPI Risk Spec 4 (LOW — `issue.rs:9-35` & `config.rs:33`)**:
    `issue` subtracts raw `amount` from `options_available` while minting `amount / lot_size` lots
    (stranding `amount % lot_size` dust until expiration), and `lot_size = 0` panics `issue`. -/
theorem cpi_issue_dust_and_zero_lot_risk :
    calcIssueLots 150 100 = .ok 1 ∧ 1 * 100 < 150 ∧ calcIssueLots 150 0 = .error .mathOverflow :=
  counterexample_issue_dust_and_zero_lot_size

/-- **CPI Spec 5 (`TokenRiskProfile` Classic SPL Token Pinning)**:
    Every instruction in `staking_options` pins `Program<'info, anchor_spl::token::Token>`
    (classic SPL Token `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only).
    Token-2022 mints (`TransferFee`, `TransferHook`, `PermanentDelegate`, `NonTransferable`)
    are rejected at Anchor account validation; classic SPL Token mints without a freeze authority
    are `tier0Safe` (exact delivery, zero CPI reentrancy). -/
theorem cpi_spl_token_tier0_only_spec (mint : Mint)
    (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 6 (All 3 Universal First-Principles Laws)**:
    The remediated Dual Staking Options core satisfies `NoRiskFreeExtraction`,
    `GlobalVaultSolvency`, and `VaultLiveness` (for both `base_vault` and `quote_vault`
    while active and before `option_expiration`). -/
theorem cpi_dual_so_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction dualSoEco attacker ∧
    GlobalVaultSolvency dualSoEco ∧
    VaultLiveness dualSoEco (fun s => s.closed = false ∧ s.now ≤ s.optionExpiration) :=
  ⟨dual_so_law1_no_risk_free_extraction attacker,
   dual_so_law2_global_vault_solvency,
   dual_so_law3_vault_liveness⟩

end Solana.Protocols.DualStakingOptions.CpiSpec
