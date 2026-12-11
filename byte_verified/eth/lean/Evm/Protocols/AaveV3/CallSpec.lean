/-
  Evm/Protocols/AaveV3/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Aave V3

  Exports `AaveCallSpec` pinned to `HardforkConfig.cancun` for `Evm.Ecosystem.CrossProtocol`:
    - Token risk requirements (`tier0Safe` for debt & collateral vs LST/blacklistable `tier4UpgradeableAdmin`)
    - Solvency & liquidity-index Hoare-triple preservation across all 4 Aave V3 subsystems
    - Frame condition (token specs invariant across runtime actions)
    - FlashLoan non-extraction & atomic reentrancy boundary (`FlashLoanLogic.sol:186-188`)
-/

import Evm.Hardforks
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.AaveV3.Global

namespace Evm.Protocols.AaveV3

open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Pinned EVM hardfork for Aave V3 mainnet execution (`EIP-1153` / `EIP-6780` active). -/
abbrev aaveHardfork : HardforkConfig := HardforkConfig.cancun

/-- Caller-facing Assume-Guarantee specification for Aave V3 Pool. -/
structure AaveCallSpec where
  hardfork            : HardforkConfig
  debtTokenSafe       : TokenSpec → Prop
  collateralTokenSafe : TokenSpec → Prop
  preservesSolvency   : ∀ s a s', GlobalInv s → aaveSystem.step s a = .ok s' → GlobalInv s'
  frameTokenSpecs     : ∀ s a s', aaveSystem.step s a = .ok s' →
                          s'.debtToken = s.debtToken ∧ s'.collateralToken = s.collateralToken
  flashLoanGuarantee  : ∀ s s' receiver amount, debtTokenSafe s.debtToken →
                          stepFlashLoan s (.flashLoanSimple receiver amount) = .ok s' →
                          s'.actualUnderlying ≥ s.actualUnderlying ∧
                          s'.accountedLiquidity ≥ s.accountedLiquidity ∧
                          s'.liquidityIndex ≥ s.liquidityIndex
  reentrancyBoundary  : ∀ s a s', GlobalInv s → aaveSystem.step s a = .ok s' → s'.flashLoanActive = none

private theorem aave_frame_tokenSpecs (s : AaveWorld) (a : AaveAction) (s' : AaveWorld)
    (hStep : aaveSystem.step s a = .ok s') :
    s'.debtToken = s.debtToken ∧ s'.collateralToken = s.collateralToken := by
  cases a with
  | a x => cases x with
    | supply _ _ =>
      unfold aaveSystem compose4 stepSupply at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | withdraw _ _ =>
      unfold aaveSystem compose4 stepSupply at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
  | b x => cases x with
    | borrow _ _ =>
      unfold aaveSystem compose4 stepBorrow at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | repay _ _ =>
      unfold aaveSystem compose4 stepBorrow at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
  | c x => cases x with
    | liquidate _ _ _ =>
      unfold aaveSystem compose4 stepLiquidate at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
  | d x => cases x with
    | flashLoanSimple _ _ =>
      unfold aaveSystem compose4 stepFlashLoan at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩

/-- Verified canonical `AaveCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def aaveV3CallSpec : AaveCallSpec where
  hardfork            := aaveHardfork
  debtTokenSafe       := fun t => classifyToken t = .tier0Safe
  collateralTokenSafe := fun t => classifyToken t = .tier0Safe
  preservesSolvency   := by
    intro s a s' hInv hStep
    cases a with
    | a x => exact stepSupply_preserves s x s' hInv hStep
    | b x => exact stepBorrow_preserves s x s' hInv hStep
    | c x => exact stepLiquidate_preserves s x s' hInv hStep
    | d x => exact stepFlashLoan_preserves s x s' hInv hStep
  frameTokenSpecs     := aave_frame_tokenSpecs
  flashLoanGuarantee  := by
    intro s s' recv amt hTier hStep
    have h := flashLoanSimple_non_extraction s s' recv amt (tier0_implies_safe_and_immutable s.debtToken hTier).1 hStep
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  reentrancyBoundary  := by
    intro s a s' hInv hStep
    cases a with
    | a x => exact (stepSupply_preserves s x s' hInv hStep).2.2.2
    | b x => exact (stepBorrow_preserves s x s' hInv hStep).2.2.2
    | c x => exact (stepLiquidate_preserves s x s' hInv hStep).2.2.2
    | d x => exact (stepFlashLoan_preserves s x s' hInv hStep).2.2.2

/-- Risk classification theorem for Aave V3's major mainnet assets (`tier0Safe` vs `tier4UpgradeableAdmin`). -/
theorem aave_token_risk_boundaries :
    aaveV3CallSpec.debtTokenSafe specWeth ∧
    aaveV3CallSpec.collateralTokenSafe specWstEth ∧
    classifyToken specStEth = .tier4UpgradeableAdmin ∧
    classifyToken specWBeth = .tier4UpgradeableAdmin ∧
    classifyToken specUsdc  = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Evm.Protocols.AaveV3
