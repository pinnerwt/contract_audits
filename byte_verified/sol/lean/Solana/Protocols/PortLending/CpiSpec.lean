/-
  Solana/Protocols/PortLending/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Programs:
    - Lending: `Port7uDYB3wk6GJAw4KT1WpTeMtSu9bTcChBHkX2LfR` (`FeatureSet.v2`)
    - Staking: `stkarvwmSzv2BygN5e2LeTwimTczLWHCKPKGC2zVLiq` (`FeatureSet.v2`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.PortLending.Global

namespace Solana.Protocols.PortLending.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.PortLending

def PORT_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Theorem (`token-lending/program/Cargo.toml:20`, `staking/program/Cargo.toml:19`)**:
    Both Port Lending and Port Staking link legacy `spl-token = "3.1.0"` and invoke
    `spl_token::instruction::{transfer, mint_to, burn}` without Token-2022 transfer-fee
    accounting. Legacy SPL Token mints with `freezeAuthority = none` achieve `tier0Safe`;
    Token-2022 mints with `TransferFee` or `PermanentDelegate` are AT RISK. -/
theorem port_mint_risk_profile (m : Mint) :
    (m.programKind = .splToken → m.freezeAuthority = none →
      RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m) ∧
    (m.programKind = .token2022 → m.extensions.permanentDelegate.isSome = true →
      RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) := by
  constructor
  · intro hk hf
    have hT : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
      simp [RiskTier.ofProfile, classifyMint, hk, hf]
    exact ⟨hT, tier0_implies_isSafeMint _ hT⟩
  · intro hk hpd
    simp [RiskTier.ofProfile, classifyMint, hk, hpd]

/-- **CPI Spec 1 (`DepositReserveLiquidity`, `processor.rs:495-626`)**:
    Preserves `GlobalSolvencyInv`, increases `actualVaultBalance` by `liqAmt`,
    leaves `borrowedAmount` and staking state unchanged, and marks reserve stale. -/
theorem cpi_deposit_liquidity_spec {w w' : PortWorld} {liqAmt : Nat} {srcEq : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepDepositLiquidity w liqAmt srcEq = .ok w') :
    GlobalSolvencyInv w' ∧
    w'.actualVaultBalance = w.actualVaultBalance + liqAmt ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w'.stakingPool = w.stakingPool ∧
    w'.reserve.isStale = true := by
  have ⟨hG, hV⟩ := stepDepositLiquidity_preserves_solvency hInv hOk
  unfold stepDepositLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hV, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`RedeemReserveCollateral`, `processor.rs:628-757`)**:
    Preserves `GlobalSolvencyInv`, burns `collAmt` cTokens, leaves `borrowedAmount`
    and staking state unchanged, and marks reserve stale. -/
theorem cpi_redeem_collateral_spec {w w' : PortWorld} {collAmt : Nat} {dstEq : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepRedeemCollateral w collAmt dstEq = .ok w') :
    GlobalSolvencyInv w' ∧
    w'.reserve.collateralMintSupply = w.reserve.collateralMintSupply - collAmt ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w'.stakingPool = w.stakingPool ∧
    w'.reserve.isStale = true := by
  have ⟨hG, hC⟩ := stepRedeemCollateral_preserves_solvency hInv hOk
  unfold stepRedeemCollateral at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hC, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`RepayObligationLiquidity`, `processor.rs:1599-1698`)**:
    Preserves `GlobalSolvencyInv`, increases `actualVaultBalance` by `repayAmt`,
    leaves `collateralMintSupply` and staking state unchanged, and marks reserve stale. -/
theorem cpi_repay_spec {w w' : PortWorld} {repayAmt settleAmt : Nat} {srcEq : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepRepay w repayAmt settleAmt srcEq = .ok w') :
    GlobalSolvencyInv w' ∧
    w'.actualVaultBalance = w.actualVaultBalance + repayAmt ∧
    w'.reserve.collateralMintSupply = w.reserve.collateralMintSupply ∧
    w'.stakingPool = w.stakingPool ∧
    w'.reserve.isStale = true := by
  have ⟨hG, hV⟩ := stepRepay_preserves_solvency hInv hOk
  unfold stepRepay at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hV, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`LiquidateObligation`, `processor.rs:1701-1927`)**:
    Safe for BOTH distinct and same-reserve (`sameReserve = true`) liquidations because
    Port only packs `repay_reserve` (`processor.rs:1873`) and treats `withdraw_reserve`
    as read-only (`processor.rs:1764, 1903`). -/
theorem cpi_liquidate_spec {w w' : PortWorld} {repayAmt settleAmt : Nat} {sameReserve : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepLiquidate w repayAmt settleAmt sameReserve = .ok w') :
    GlobalSolvencyInv w' ∧
    w'.actualVaultBalance = w.actualVaultBalance + repayAmt ∧
    w'.reserve.collateralMintSupply = w.reserve.collateralMintSupply ∧
    w'.reserve.isStale = true := by
  have ⟨hG, hV⟩ := stepLiquidate_preserves_solvency hInv hOk
  unfold stepLiquidate at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hV, rfl, rfl⟩

/-- **CPI Spec 5 (`FlashLoan` Reentrancy Hazard, `processor.rs:1930-2106`)**:
    UNSAFE under arbitrary `flash_loan_receiver_program_id` CPI reentrancy!
    Callers MUST NOT rely on `GlobalSolvencyInv` holding across `FlashLoan` without
    a reentrancy lock on `reserve` (proved by `counterexample_flashloan_reentrancy_vault_drain`). -/
theorem cpi_flashloan_reentrancy_breaks_solvency :
    ∃ w0 w1 w2 w3 w4 w5,
      GlobalSolvencyInv w0 ∧
      stepFlashLoanEnter w0 1000 10 = .ok w1 ∧
      stepDepositLiquidity w1 1010 false = .ok w2 ∧
      stepFlashLoanExit w2 = .ok w3 ∧
      stepRefreshReserve w3 = .ok w4 ∧
      stepRedeemCollateral w4 1000 false = .ok w5 ∧
      ¬ GlobalSolvencyInv w3 ∧
      w5.actualVaultBalance = 0 := by
  let w0 : PortWorld := {
    reserve := { availableAmount := 1000, borrowedAmount := 0,
                 collateralMintSupply := 1000, isStale := false }
    actualVaultBalance := 1000, attackerLiq := 10, attackerCTokens := 0
    flashActive := false, flashAmount := 0, flashFee := 0, flashBalBefore := 0
    stakingPool := ⟨1, 0, 0, 0, 100, 100, 0⟩, stakeAccount := ⟨0, 0, 0⟩, attackerReward := 0 }
  obtain ⟨w1, w2, w3, w4, w5, h1, h2, h3, h4, h5, hBroken, _, hZero⟩ :=
    counterexample_flashloan_reentrancy_vault_drain
  refine ⟨w0, w1, w2, w3, w4, w5, ?_, h1, h2, h3, h4, h5, ?_, hZero⟩
  · exact ⟨by decide, by decide, by decide⟩
  · intro hS; have := hS.1; omega

/-- **CPI Spec 6 (`Staking::ChangeRewardSupply` Unchecked Token Program, `staking/processor.rs:336-441`)**:
    UNSAFE for any permissionless caller: passing a spoofed `token_program_info` (`isRealTokenProg = false`)
    inflates `ratePerSlot` with 0 tokens deposited and drains `rewardVaultBal` via `ClaimReward`. -/
theorem cpi_staking_change_reward_unsafe :
    ∃ w0 w1 w2,
      stepStakingChangeRewardSupply w0 9900 0 false = .ok w1 ∧
      stepStakingClaim w1 10 = .ok w2 ∧
      w2.attackerReward = 1000 ∧
      w2.stakingPool.rewardVaultBal = 0 := by
  obtain ⟨w1, w2, h1, h2, _, hAtt, hZero⟩ := counterexample_staking_fake_token_program_drain
  exact ⟨_, w1, w2, h1, h2, hAtt, hZero⟩

end Solana.Protocols.PortLending.CpiSpec
