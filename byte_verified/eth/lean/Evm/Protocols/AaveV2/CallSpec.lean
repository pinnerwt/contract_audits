/-
  Evm/Protocols/AaveV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Aave V2 LendingPool
  Exports `AaveV2CallSpec` (pinned to `HardforkConfig.cancun`) and `aavev2_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`.
  Source-verified (`LendingPool.sol:86-91, 104-290, 425-564`, `LendingPoolCollateralManager.sol:81-316`):
    - Upgradeable `InitializableImmutableAdminUpgradeabilityProxy` (`tier4UpgradeableAdmin`)
    - FlashLoan callback (`LendingPool.sol:509-512`) has no global `nonReentrant` mutex on `LendingPool`
    - Real seam: oracle shock exhausts `userCollateral = 0` while leaving `userDebt > 0` unbacked bad debt
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.AaveV2.Global

namespace Evm.Protocols.AaveV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def aaveV2ATokenSpec : TokenSpec :=
  { tokenAddr := AAVE_V2_ATOKEN_ADDR, decimals := 18, flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Aave V2 (`LendingPool` + `LendingPoolCollateralManager`). -/
structure AaveV2CallSpec where
  hardfork              : HardforkConfig   := HardforkConfig.cancun
  aTokenSpec            : TokenSpec        := aaveV2ATokenSpec
  aTokenRiskTier        : RiskTier         := classifyToken aaveV2ATokenSpec
  debtTokenSafeReq      : TokenSpec → Prop := fun t => isSafeErc20 t
  isUpgradeable         : Bool             := true  -- `InitializableImmutableAdminUpgradeabilityProxy`
  hasOracleBadDebtSeam  : Bool             := true  -- `LendingPoolCollateralManager.sol:303-310`
  preservesGlobalInv    : ∀ s a s', GlobalInv s → aaveV2System.step s a = .ok s' → GlobalInv s'
  preservesSolvency     : ∀ s, Reachable aaveV2System s →
    isSafeErc20 s.debtToken ∧ s.liquidityIndex ≥ RAY ∧ s.actualUnderlying ≥ s.accountedLiquidity
  frameDebtToken        : ∀ s a s', aaveV2System.step s a = .ok s' → s'.debtToken = s.debtToken

private theorem aavev2_frame_debtToken (s : AaveV2World)
    (a : Action2 SupplyBorrowAction LiquidateFlashAction) (s' : AaveV2World)
    (hStep : aaveV2System.step s a = .ok s') : s'.debtToken = s.debtToken := by
  cases a with
  | a x => cases x with
    | deposit _ _ =>
      dsimp only [aaveV2System, compose2, stepSupplyBorrow] at hStep
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | withdraw _ _ | borrow _ _ =>
      dsimp only [aaveV2System, compose2, stepSupplyBorrow] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | repay _ _ _ =>
      dsimp only [aaveV2System, compose2, stepSupplyBorrow] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
  | b x => cases x with
    | liquidationCall _ _ _ =>
      dsimp only [aaveV2System, compose2, stepLiquidateFlash] at hStep
      repeat (first | contradiction | (injection hStep with hEq; subst hEq; rfl) | split at hStep)
    | flashLoan _ _ | oracleUpdate _ _ =>
      dsimp only [aaveV2System, compose2, stepLiquidateFlash] at hStep
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `AaveV2CallSpec` instance for `Evm.Ecosystem.CrossProtocolTop105`. -/
def canonicalAaveV2CallSpec : AaveV2CallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepSupplyBorrow_preserves s x s' hInv hStep
    | b x => exact stepLiquidateFlash_preserves s x s' hInv hStep
  preservesSolvency  := aavev2_solvency_inductive
  frameDebtToken     := aavev2_frame_debtToken

/-- Risk & hardfork classification (`Cancun`, upgradeable `tier4UpgradeableAdmin`, `isSafeErc20` aToken). -/
theorem aavev2_risk_classification :
    canonicalAaveV2CallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalAaveV2CallSpec.aTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalAaveV2CallSpec.aTokenSpec.flags.isUpgradeable = true ∧
    isSafeErc20 canonicalAaveV2CallSpec.aTokenSpec := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop105`. -/
theorem aavev2_cross_protocol_seam :
    ∃ s3 s4, Reachable aaveV2System s3 ∧
      aaveV2System.step s3 (.b (.liquidationCall (addr 0xA11CE) (addr 0xB0B) 35)) = .ok s4 ∧
      s4.userCollateral (addr 0xB0B) = 0 ∧ s4.userDebt (addr 0xB0B) > 0 :=
  counterexample_aavev2_oracle_bad_debt_seam

end Evm.Protocols.AaveV2
