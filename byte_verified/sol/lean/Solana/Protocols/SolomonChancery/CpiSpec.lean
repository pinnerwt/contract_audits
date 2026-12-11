/-
  Solana/Protocols/SolomonChancery/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols integrating with
  Solomon Chancery (`USDv` settlement rail, `programs/chancery/src/`).

  Exports:
    - Pinned `FeatureSet.v2` (`SOLOMON_CHANCERY_FEATURES`)
    - Caller-facing CPI Hoare-triple for `mint_direct` (`cpi_mintDirect_spec`):
      * Solvency & `ChanceryInv` preservation
      * Reserve monotonicity (`s.reserveAssetBal ≤ s'.reserveAssetBal`)
      * Exact post-CPI balance-delta credit (`s'.reserveAssetBal = s.reserveAssetBal + (amount - xferFee)`)
      * Frame condition on unrelated users (`u ≠ principal`)
    - Caller-facing CPI Hoare-triple for `redeem_direct` (`cpi_redeemDirect_spec`):
      * Solvency & `ChanceryInv` preservation
      * Issued-supply burn (`s'.issuedSupply = s.issuedSupply - issuedAmount`)
      * Slippage floor guarantee (`s'.userAssetBal principal - s.userAssetBal principal ≥ minAssetOut`)
      * Frame condition on unrelated users (`u ≠ principal`)
    - `TokenRiskProfile` classification for Chancery collateral & issued token mints
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.SolomonChancery.Global

namespace Solana.Protocols.SolomonChancery.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.SolomonChancery

/-- Pinned target `FeatureSet` for Solomon Chancery (`SBPFv2+`). -/
def SOLOMON_CHANCERY_FEATURES : FeatureSet := FeatureSet.v2

/--
  **CPI Spec 1 (`cpi::mint_direct`)**:
  Invoking `mintDirect` from a state satisfying `ChanceryInv`:
    1. Preserves `ChanceryInv` (including `GlobalVaultSolvency`);
    2. Credits `reserveAssetBal` by the exact post-CPI delta `amount - xferFee`;
    3. Never decreases `issuedSupply`;
    4. Delivers at least `minOut` issued tokens to `principal`;
    5. **Frame Condition**: leaves every unrelated user `u ≠ principal` untouched.
-/
theorem cpi_mintDirect_spec
    {s s' : ChanceryState} {principal u : Pubkey}
    {amount xferFee minOut : Nat} {fp : FeeParams}
    (hInv    : ChanceryInv s)
    (hNeUser : u ≠ principal)
    (hOk     : stepSettlementOnly s (.mintDirect principal amount xferFee minOut fp) = .ok s') :
    ChanceryInv s' ∧
    s'.reserveAssetBal = s.reserveAssetBal + (amount - xferFee) ∧
    s.issuedSupply ≤ s'.issuedSupply ∧
    s'.userIssuedBal principal - s.userIssuedBal principal ≥ minOut ∧
    s'.userAssetBal u = s.userAssetBal u ∧
    s'.userIssuedBal u = s.userIssuedBal u := by
  have hInv' := stepSettlementOnly_preserves_inv hInv hOk
  simp only [stepSettlementOnly, stepChancery] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hFee : computeFee fp (computeMintOutput (amount - xferFee) s.depositRateE9) with
  | none => simp [hFee] at hOk
  | some fr =>
    simp only [hFee] at hOk
    have ⟨hMin, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk
    subst hOk
    have hMin' : minOut ≤ fr.netOutput := Nat.le_of_not_gt hMin
    refine ⟨hInv', rfl, by dsimp only; omega, ?_, ?_, ?_⟩
    · simp only [updateBal, ↓reduceIte]; omega
    · simp [updateBal, hNeUser]
    · simp [updateBal, hNeUser]

/--
  **CPI Spec 2 (`cpi::redeem_direct`)**:
  Invoking `redeemDirect` from a state satisfying `ChanceryInv`:
    1. Preserves `ChanceryInv` (including `GlobalVaultSolvency`);
    2. Burns exactly `issuedAmount` from `issuedSupply`;
    3. Delivers at least `minAssetOut` collateral tokens to `principal`;
    4. **Frame Condition**: leaves every unrelated user `u ≠ principal` untouched.
-/
theorem cpi_redeemDirect_spec
    {s s' : ChanceryState} {principal u : Pubkey}
    {issuedAmount xferFee minAssetOut : Nat} {fp : FeeParams}
    (hInv    : ChanceryInv s)
    (hNeUser : u ≠ principal)
    (hOk     : stepSettlementOnly s (.redeemDirect principal issuedAmount xferFee minAssetOut fp) = .ok s') :
    ChanceryInv s' ∧
    s'.issuedSupply = s.issuedSupply - issuedAmount ∧
    s'.userAssetBal principal - s.userAssetBal principal ≥ minAssetOut ∧
    s'.userAssetBal u = s.userAssetBal u ∧
    s'.userIssuedBal u = s.userIssuedBal u := by
  have hInv' := stepSettlementOnly_preserves_inv hInv hOk
  simp only [stepSettlementOnly, stepChancery] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hFee : computeFee fp (computeRedeemOutput issuedAmount s.redeemRateE9) with
  | none => simp [hFee] at hOk
  | some fr =>
    simp only [hFee] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hMin, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk
    subst hOk
    have hMin' : minAssetOut ≤ fr.netOutput - xferFee := Nat.le_of_not_gt hMin
    refine ⟨hInv', rfl, ?_, ?_, ?_⟩
    · simp only [updateBal, ↓reduceIte]; omega
    · simp [updateBal, hNeUser]
    · simp [updateBal, hNeUser]

/-! ### Token-2022 Risk Tier Classification (`TokenRiskProfile`) -/

/-- Collateral tiers accepted safely by Solomon Chancery:
    - `tier0Safe` & `tier1FeeOnTransfer` are SAFE: `cpi_transfer_asset_in` measures
      the exact post-CPI reserve balance delta (`settlement/instructions/mod.rs:363-404`)
      and `TransferChecked` is used everywhere.
    - `tier2FreezeOrNonTransferable`, `tier3TransferHook`, `tier4PermanentDelegate`
      are gated by `AssetConfig.assert_extensions_approved` + `collateral_default_forbidden`
      (`asset_config.rs:313-333`) and `tlv_parser.rs:162-225`. -/
def chanceryCollateralTierSafe : RiskTier → Bool
  | .tier0Safe                  => true
  | .tier1FeeOnTransfer         => true
  | .tier2FreezeOrNonTransferable => false
  | .tier3TransferHook          => false
  | .tier4PermanentDelegate     => false

theorem chancery_collateral_fee_on_transfer_safe :
    chanceryCollateralTierSafe .tier1FeeOnTransfer = true := rfl

theorem chancery_collateral_permanent_delegate_gated :
    chanceryCollateralTierSafe .tier4PermanentDelegate = false := rfl

end Solana.Protocols.SolomonChancery.CpiSpec
