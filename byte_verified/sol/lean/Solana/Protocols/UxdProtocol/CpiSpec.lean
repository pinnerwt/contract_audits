/-
  Solana/Protocols/UxdProtocol/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  UXD Protocol (`uxd` v8.3.0, Anchor 0.26.0, classic SPL Token):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_fee_and_share_rounding_spec` — floor fee & share math never allows rounding extraction
    3. `cpi_credix_exchange_yield_theft_risk` — CRITICAL counterexample (`exchange_liquidity_with_credix_lp_depository.rs:123-180`)
    4. `cpi_router_program_id_mismatch_risk` — HIGH counterexample (`mint.rs:402, 439` & `redeem.rs:400`)
    5. `cpi_credix_redeem_outflow_bypass_risk` — MEDIUM counterexample (`redeem_from_credix_lp_depository.rs:29-36`)
    6. `cpi_spl_token_tier0_only_spec` — classic SPL Token (`Program<'info, Token>`) pinning (`Tier0` safe)
    7. `cpi_uxd_first_principles` — all 3 Universal First-Principles Laws for the remediated core
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.UxdProtocol.Global

namespace Solana.Protocols.UxdProtocol.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.UxdProtocol

/-- Pinned target `FeatureSet` for UXD Protocol (`uxd` v8.3.0). -/
def UXD_PROTOCOL_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Fee & Share Rounding Soundness)**:
    `calculate_amount_less_fees` and `compute_shares_amount_for_value_floor` +
    `compute_value_for_shares_amount_floor` always round down against the caller,
    preventing rounding-arbitrage extraction in both mint and redeem paths. -/
theorem cpi_fee_and_share_rounding_spec
    {amount feeBps netAmt v S V shares val : Nat}
    (hFee : calculateAmountLessFees amount feeBps = .ok netAmt)
    (hSh  : computeSharesForValueFloor v S V = .ok shares)
    (hVal : computeValueForSharesFloor shares S V = .ok val) :
    netAmt ≤ amount ∧ val ≤ v :=
  ⟨calculateAmountLessFees_le hFee, roundtrip_value_for_shares_le hSh hVal⟩

/-- **CPI Risk Spec 2 (CRITICAL — `exchange_liquidity_with_credix_lp_depository.rs:123-180`)**:
    Permissionless liquidity exchange prices Credix LP shares using
    `available_shares / redeemable_amount_under_management` instead of Credix NAV.
    Any unprivileged caller can extract 100% of uncollected Credix yield & accrued fees. -/
theorem cpi_credix_exchange_yield_theft_risk :
    ∃ (s0 s1 : CredixExchangeState),
      exchangeLiquidityBuggy s0 1000000 = .ok s1 ∧
      exchangeUserNetValue s1 > exchangeUserNetValue s0 := by
  rcases counterexample_exchange_liquidity_steals_yield with ⟨s1, hOk, _, _, hGt⟩
  exact ⟨_, s1, hOk, hGt⟩

/-- **CPI Risk Spec 3 (HIGH — `mint.rs:402, 439` & `redeem.rs:400`)**:
    Router `mint` and `redeem` pass `mercurial_vault_program` / `credix_program` instead of
    `uxd_program` as `cpi_program` when self-CPIing into Mercurial and Credix depository
    instructions, causing unconditional CPI failure whenever allocated `amount > 0`. -/
theorem cpi_router_program_id_mismatch_risk (amount : Nat) (hPos : 0 < amount) :
    dispatchUxdSelfCpi (routerCpiProgramActual .mintMercurial) .mintMercurial amount = .error .invalidProgramId ∧
    dispatchUxdSelfCpi (routerCpiProgramActual .mintCredix) .mintCredix amount = .error .invalidProgramId ∧
    dispatchUxdSelfCpi (routerCpiProgramActual .redeemMercurial) .redeemMercurial amount = .error .invalidProgramId :=
  counterexample_router_cpi_program_mismatch_dos amount hPos

/-- **CPI Risk Spec 4 (MEDIUM — `redeem_from_credix_lp_depository.rs:29-36` & `redeem.rs:196-202`)**:
    Direct Credix redeem omits the `authority` signer constraint and bypasses the router's
    `outflow_limit_per_epoch` rate limiter; and `slots_per_epoch = 0` bricks router `redeem`. -/
theorem cpi_credix_redeem_outflow_bypass_risk :
    (routerOutflowCheck 1000000 100000 500 1000 0 100 100 500000 = .error .maximumOutflowAmount ∧
     directCredixRedeemCheck false 500000 500000 1000000 = .ok 500000) ∧
    (∀ supply limitAmt limitBps outf lSlot cSlot amt,
      routerOutflowCheck supply limitAmt limitBps 0 outf lSlot cSlot amt = .error .mathOverflow) :=
  ⟨counterexample_credix_redeem_bypasses_outflow_limit,
   counterexample_zero_slots_per_epoch_bricks_redeem⟩

/-- **CPI Spec 5 (`TokenRiskProfile` Classic SPL Token Pinning)**:
    All UXD instructions pin `Program<'info, anchor_spl::token::Token>` (classic SPL Token only)
    and production builds whitelist USDC (`EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v`).
    Classic SPL Token mints have zero Token-2022 `TransferFee`, `TransferHook`, or
    `PermanentDelegate` exposure (`tier0Safe` when `freezeAuthority = none`; USDC is
    `tier2FreezeOrNonTransferable` due to Circle's freeze authority). -/
theorem cpi_spl_token_tier0_only_spec (mint : Mint)
    (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 6 (All 3 Universal First-Principles Laws)**:
    The remediated UXD core protocol satisfies `NoRiskFreeExtraction`, `GlobalVaultSolvency`,
    and `VaultLiveness` (when unfrozen and `slotsPerEpoch > 0`). -/
theorem cpi_uxd_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction uxdEco attacker ∧
    GlobalVaultSolvency uxdEco ∧
    VaultLiveness uxdEco (fun s => s.isFrozen = false) :=
  ⟨uxd_law1_no_risk_free_extraction attacker,
   uxd_law2_global_vault_solvency,
   uxd_law3_vault_liveness⟩

end Solana.Protocols.UxdProtocol.CpiSpec
