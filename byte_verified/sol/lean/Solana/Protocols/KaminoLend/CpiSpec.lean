/-
  Solana/Protocols/KaminoLend/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Program: `KLend2g3cP87fffoy8q1mQqGKjrxjC8boSyAYavgmjD` (`FeatureSet.v2`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.KaminoLend.Global

namespace Solana.Protocols.KaminoLend.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.KaminoLend

def KLEND_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Theorem 1 (`handler_deposit_reserve_liquidity.rs:145`)**:
    Under `GlobalInv w`, the reserve collateral (cToken) mint is legacy SPL Token with no
    freeze authority, hence `RiskTier.tier0Safe` and `SplToken.isSafeMint`. -/
theorem klend_collateral_mint_tier0_safe {w : KlendWorld} (hInv : GlobalInv w) :
    RiskTier.ofProfile (classifyMint w.collMintInfo) = .tier0Safe ∧
    isSafeMint w.collMintInfo := by
  have hKind : w.collMintInfo.programKind = .splToken := hInv.2.2.2.2.2.1
  have hFrz  : w.collMintInfo.freezeAuthority = none  := hInv.2.2.2.2.2.2.1
  have hTier : RiskTier.ofProfile (classifyMint w.collMintInfo) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFrz]
  exact ⟨hTier, tier0_implies_isSafeMint _ hTier⟩

/-- **Token Risk Theorem 2 (`utils/constraints.rs:42-162`)**:
    Under `GlobalInv w`, `w.liqMintInfo` NEVER has `TransferHook` or `NonTransferable`;
    it is `tier0Safe` when `permanentDelegate = none ∧ freezeAuthority = none ∧ transferFee = none`,
    and `tier4PermanentDelegate` whenever a Token-2022 mint sets `permanentDelegate = some d`. -/
theorem klend_liquidity_mint_risk_tier {w : KlendWorld} (hInv : GlobalInv w) :
    (classifyMint w.liqMintInfo).hasTransferHook = false ∧
    (classifyMint w.liqMintInfo).isNonTransferable = false ∧
    (w.liqMintInfo.extensions.permanentDelegate = none →
      w.liqMintInfo.freezeAuthority = none →
      w.liqMintInfo.extensions.transferFee = none →
      RiskTier.ofProfile (classifyMint w.liqMintInfo) = .tier0Safe ∧ isSafeMint w.liqMintInfo) ∧
    (w.liqMintInfo.programKind = .token2022 →
      w.liqMintInfo.extensions.permanentDelegate.isSome = true →
      RiskTier.ofProfile (classifyMint w.liqMintInfo) = .tier4PermanentDelegate) := by
  have hChk := hInv.2.2.2.2.2.2.2.1
  unfold checkSupportedLiquidityMint at hChk
  cases hk : w.liqMintInfo.programKind with
  | splToken =>
    refine ⟨by simp [classifyMint, hk], by simp [classifyMint, hk], ?_, ?_⟩
    · intro _ hFrz _
      have hT : RiskTier.ofProfile (classifyMint w.liqMintInfo) = .tier0Safe := by
        simp [RiskTier.ofProfile, classifyMint, hk, hFrz]
      exact ⟨hT, tier0_implies_isSafeMint _ hT⟩
    · intro hAbs; simp at hAbs
  | token2022 =>
    simp only [hk, Bool.and_eq_true, Bool.not_eq_true'] at hChk
    have hHookNone : w.liqMintInfo.extensions.transferHook = none := by
      cases hh : w.liqMintInfo.extensions.transferHook <;> simp_all
    have hNotNT : w.liqMintInfo.extensions.nonTransferable = false := hChk.2
    refine ⟨by simp [classifyMint, hk, hHookNone], by simp [classifyMint, hk, hNotNT], ?_, ?_⟩
    · intro hPD hFrz hTF
      have hT : RiskTier.ofProfile (classifyMint w.liqMintInfo) = .tier0Safe := by
        simp [RiskTier.ofProfile, classifyMint, hk, hPD, hFrz, hTF, hHookNone, hNotNT]
      exact ⟨hT, tier0_implies_isSafeMint _ hT⟩
    · intro _ hPD
      simp [RiskTier.ofProfile, classifyMint, hk, hPD]

/-- **CPI Spec 1 (`cpi::deposit_reserve_liquidity`)**. -/
theorem cpi_deposit_liquidity_spec {w w' : KlendWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepDepositLiquidity w amt = .ok w') :
    GlobalInv w' ∧
    w'.reserve.totalSupply ≥ w.reserve.totalSupply ∧
    w'.vaultBalance ≥ w.vaultBalance ∧
    w'.obligation = w.obligation ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w'.reserve.cumulativeRateBps = w.reserve.cumulativeRateBps := by
  have ⟨hG, hSup⟩ := stepDepositLiquidity_preserves_inv hInv hOk
  unfold stepDepositLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hSup, Nat.le_add_right _ _, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`cpi::redeem_reserve_collateral`)**. -/
theorem cpi_redeem_collateral_spec {w w' : KlendWorld} {coll : Nat}
    (hInv : GlobalInv w) (hOk : stepRedeemCollateral w coll = .ok w') :
    GlobalInv w' ∧
    w'.reserve.collateralSupply = w.reserve.collateralSupply - coll ∧
    w'.obligation = w.obligation ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w'.reserve.cumulativeRateBps = w.reserve.cumulativeRateBps := by
  have hG := stepRedeemCollateral_preserves_inv hInv hOk
  unfold stepRedeemCollateral at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`cpi::borrow_obligation_liquidity`)**. -/
theorem cpi_borrow_spec {w w' : KlendWorld} {bAmt oFee : Nat}
    (hInv : GlobalInv w) (hOk : stepBorrow w bAmt oFee = .ok w') :
    GlobalInv w' ∧
    w'.reserve.totalSupply = w.reserve.totalSupply ∧
    w'.reserve.collateralSupply = w.reserve.collateralSupply ∧
    w'.obligation.depositedColl = w.obligation.depositedColl := by
  have ⟨hG, hSup⟩ := stepBorrow_preserves_inv hInv hOk
  unfold stepBorrow at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hSup, rfl, rfl⟩

/-- **CPI Spec 4 (`cpi::repay_obligation_liquidity`)**. -/
theorem cpi_repay_spec {w w' : KlendWorld} {rAmt sAmt : Nat}
    (hInv : GlobalInv w) (hOk : stepRepay w rAmt sAmt = .ok w') :
    GlobalInv w' ∧
    w'.reserve.totalSupply ≥ w.reserve.totalSupply ∧
    w'.obligation.borrowedAmt = w.obligation.borrowedAmt - sAmt ∧
    w'.reserve.collateralSupply = w.reserve.collateralSupply ∧
    w'.obligation.depositedColl = w.obligation.depositedColl := by
  have ⟨hG, hSup⟩ := stepRepay_preserves_inv hInv hOk
  unfold stepRepay at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hSup, rfl, rfl, rfl⟩

/-- **CPI Spec 5 (`cpi::liquidate_obligation`)**. -/
theorem cpi_liquidate_spec {w w' : KlendWorld} {rAmt sAmt wColl : Nat}
    (hInv : GlobalInv w) (hOk : stepLiquidate w rAmt sAmt wColl = .ok w') :
    GlobalInv w' ∧
    w.obligation.adjDebtValue ≥ w.obligation.unhealthyBorrowVal ∧
    w'.obligation.borrowedAmt = w.obligation.borrowedAmt - sAmt ∧
    w'.obligation.depositedColl = w.obligation.depositedColl - wColl ∧
    w'.reserve.collateralSupply = w.reserve.collateralSupply := by
  have ⟨hG, hUn⟩ := stepLiquidate_preserves_inv hInv hOk
  unfold stepLiquidate at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hUn, rfl, rfl, rfl⟩

end Solana.Protocols.KaminoLend.CpiSpec
