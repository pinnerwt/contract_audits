/-
  Evm/Protocols/AaveV2/Global.lean — Formal Model & Verification of Aave V2 LendingPool
  Verbatim Solidity 0.6.12 (`audits/evm-next105/aave-v2/contracts/`):
    - `protocol/lendingpool/LendingPool.sol:104-129` (`deposit`), `L142-184` (`withdraw`),
      `L201-222, 855-930` (`borrow`, `_executeBorrow`), `L236-290` (`repay`),
      `L425-452` (`liquidationCall` via `delegatecall`), `L483-564` (`flashLoan`).
    - `protocol/lendingpool/LendingPoolCollateralManager.sol:39, 81-316`
      (`LIQUIDATION_CLOSE_FACTOR_PERCENT = 5000`, `liquidationCall`, `_calculateAvailableCollateralToLiquidate`).
    - `protocol/libraries/logic/GenericLogic.sol:28, 55-116, 242-250` (`balanceDecreaseAllowed`, HF).
    - `protocol/libraries/logic/ValidationLogic.sol:170-183, 223-249` (`validateBorrow`, `validateRepay`).
    - `protocol/libraries/logic/ReserveLogic.sol:143-156` (`cumulateToLiquidityIndex`).
    - `protocol/libraries/math/WadRayMath.sol:13-17, 87-110` (`WAD`, `RAY`, `rayMul`, `rayDiv`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.AaveV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def WAD                       : Nat     := 1000000000000000000          -- `WadRayMath.sol:13`
def RAY                       : Nat     := 1000000000000000000000000000 -- `WadRayMath.sol:16`
def HALF_RAY                  : Nat     := RAY / 2                      -- `WadRayMath.sol:17`
def BPS                       : Nat     := 10000                        -- `PercentageMath.sol`
def FLASHLOAN_PREMIUM_TOTAL   : Nat     := 9                            -- `LendingPool.sol:89` (0.09%)
def LIQUIDATION_CLOSE_FACTOR  : Nat     := 5000                         -- `LendingPoolCollateralManager.sol:39`
def LTV_BPS                   : Nat     := 7500                         -- 75% max borrow LTV
def LIQUIDATION_THRESHOLD_BPS : Nat     := 8000                         -- 80% liquidation threshold
def LIQUIDATION_BONUS_BPS     : Nat     := 10500                        -- 105% (5% liquidation bonus)
def AAVE_V2_ATOKEN_ADDR       : Address := addr 0xA2A7
@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
def rayMul (a b : Nat) : Nat := if a == 0 || b == 0 then 0 else (a * b + HALF_RAY) / RAY -- `WadRayMath.sol:87-95`
def rayDiv (a b : Nat) : Nat := if b == 0 then 0 else (a * RAY + b / 2) / b              -- `WadRayMath.sol:103-110`

/-! ### Multi-Account State (`LendingPoolStorage.sol`, `LendingPool.sol`) -/

structure AaveV2World where
  actualUnderlying   : Nat           -- `IERC20(asset).balanceOf(aToken)`
  accountedLiquidity : Nat           -- Accounted reserve liquidity (`aToken` underlying backing)
  liquidityIndex     : Nat           -- `reserve.liquidityIndex` (`ReserveLogic.sol:173`, starts at `RAY`)
  totalVariableDebt  : Nat           -- `IVariableDebtToken.totalSupply()` (`ReserveLogic.sol:215-217`)
  userCollateral     : Address → Nat -- `IAToken(collateralAsset).balanceOf(user)` (`LendingPoolCollateralManager.sol:120`)
  userDebt           : Address → Nat -- `IVariableDebtToken(debtAsset).balanceOf(user)` (`LendingPool.sol:244`)
  collPrice          : Nat           -- `oracle.getAssetPrice(collateralAsset)` (`LendingPoolCollateralManager.sol:286`)
  debtPrice          : Nat           -- `oracle.getAssetPrice(debtAsset)` (`LendingPoolCollateralManager.sol:287`)
  debtToken          : TokenSpec     -- Underlying ERC-20 asset specification

/-! ### Raw Subsystems (`stepSupplyBorrow`, `stepLiquidateFlash`) — Zero Wrapper Guards -/

inductive SupplyBorrowAction where
  | deposit  (user : Address) (amount : Nat)
  | withdraw (user : Address) (amount : Nat)
  | borrow   (user : Address) (amount : Nat)
  | repay    (payer borrower : Address) (amount : Nat)

inductive LiquidateFlashAction where
  | liquidationCall (liquidator borrower : Address) (debtToCover : Nat)
  | flashLoan       (receiver : Address) (amount : Nat)
  | oracleUpdate    (newCollPrice newDebtPrice : Nat)

def stepSupplyBorrow (s : AaveV2World) : SupplyBorrowAction → RuntimeResult AaveV2World
  | .deposit user amount => -- `LendingPool.sol:104-129`, `AToken.sol:144-159`
    if amount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
    else .ok { s with actualUnderlying := s.actualUnderlying + deliveredAmount s.debtToken amount,
                      accountedLiquidity := s.accountedLiquidity + amount,
                      userCollateral := updMap s.userCollateral user (s.userCollateral user + amount) }
  | .withdraw user amount => -- `LendingPool.sol:142-184`, `GenericLogic.sol:55-116`
    if amount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
    else if amount > s.userCollateral user || amount > s.accountedLiquidity || amount > s.actualUnderlying then
      .error .InsufficientBalance
    else
      let remColl := s.userCollateral user - amount
      if s.userDebt user > 0 && (remColl * s.collPrice * LIQUIDATION_THRESHOLD_BPS) / BPS < s.userDebt user * s.debtPrice then
        .error (.Revert "VL_TRANSFER_NOT_ALLOWED")
      else .ok { s with actualUnderlying := s.actualUnderlying - amount, accountedLiquidity := s.accountedLiquidity - amount,
                        userCollateral := updMap s.userCollateral user remColl }
  | .borrow user amount => -- `LendingPool.sol:201-222, 855-930`, `ValidationLogic.sol:170-183`
    if amount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
    else if amount > s.accountedLiquidity || amount > s.actualUnderlying then .error (.Revert "INSUFFICIENT_LIQUIDITY")
    else
      let newDebt := s.userDebt user + amount
      if newDebt * s.debtPrice * BPS > s.userCollateral user * s.collPrice * LTV_BPS then
        .error (.Revert "VL_COLLATERAL_CANNOT_COVER_NEW_BORROW")
      else .ok { s with actualUnderlying := s.actualUnderlying - amount, accountedLiquidity := s.accountedLiquidity - amount,
                        totalVariableDebt := s.totalVariableDebt + amount, userDebt := updMap s.userDebt user newDebt }
  | .repay _ borrower amount => -- `LendingPool.sol:236-290`, `ValidationLogic.sol:223-249`
    if amount == 0 || s.userDebt borrower == 0 then .error (.Revert "VL_INVALID_AMOUNT")
    else
      let payback := min amount (s.userDebt borrower)
      if payback > s.totalVariableDebt then .error (.Revert "MATH_ERROR")
      else .ok { s with actualUnderlying := s.actualUnderlying + deliveredAmount s.debtToken payback,
                        accountedLiquidity := s.accountedLiquidity + payback,
                        totalVariableDebt := s.totalVariableDebt - payback,
                        userDebt := updMap s.userDebt borrower (s.userDebt borrower - payback) }

def stepLiquidateFlash (s : AaveV2World) : LiquidateFlashAction → RuntimeResult AaveV2World
  | .liquidationCall _ borrower debtToCover => -- `LendingPool.sol:425-452`, `LendingPoolCollateralManager.sol:81-316`
    if s.userDebt borrower == 0 || s.userCollateral borrower == 0 || s.collPrice == 0 || s.debtPrice == 0 then
      .error (.Revert "LPCM_INVALID_LIQUIDATION")
    else if (s.userCollateral borrower * s.collPrice * LIQUIDATION_THRESHOLD_BPS) / BPS ≥ s.userDebt borrower * s.debtPrice then
      .error (.Revert "LPCM_HEALTH_FACTOR_NOT_BELOW_THRESHOLD")
    else
      let desiredDebt := min debtToCover ((s.userDebt borrower * LIQUIDATION_CLOSE_FACTOR) / BPS)
      if desiredDebt == 0 then .error (.Revert "LPCM_ZERO_DEBT_TO_COVER")
      else
        let maxColl := (s.debtPrice * desiredDebt * LIQUIDATION_BONUS_BPS) / (s.collPrice * BPS)
        let (collSeized, actualDebt) :=
          if maxColl > s.userCollateral borrower then
            (s.userCollateral borrower, min desiredDebt ((s.collPrice * s.userCollateral borrower * BPS) / (s.debtPrice * LIQUIDATION_BONUS_BPS)))
          else (maxColl, desiredDebt)
        if actualDebt > s.totalVariableDebt || actualDebt > s.userDebt borrower then .error (.Revert "MATH_ERROR")
        else .ok { s with actualUnderlying := s.actualUnderlying + deliveredAmount s.debtToken actualDebt,
                          accountedLiquidity := s.accountedLiquidity + actualDebt,
                          totalVariableDebt := s.totalVariableDebt - actualDebt,
                          userDebt := updMap s.userDebt borrower (s.userDebt borrower - actualDebt),
                          userCollateral := updMap s.userCollateral borrower (s.userCollateral borrower - collSeized) }
  | .flashLoan _ amount => -- `LendingPool.sol:483-564`, `ReserveLogic.sol:143-156`
    if amount == 0 || amount > s.accountedLiquidity || amount > s.actualUnderlying then
      .error (.Revert "LP_INVALID_FLASHLOAN")
    else
      let premium := (amount * FLASHLOAN_PREMIUM_TOTAL) / BPS
      let indexDelta := if s.accountedLiquidity == 0 then 0 else (premium * s.liquidityIndex) / s.accountedLiquidity
      .ok { s with actualUnderlying := s.actualUnderlying - amount + deliveredAmount s.debtToken (amount + premium),
                   accountedLiquidity := s.accountedLiquidity + premium, liquidityIndex := s.liquidityIndex + indexDelta }
  | .oracleUpdate newCollPrice newDebtPrice => -- External `IPriceOracleGetter` feed update
    if newCollPrice == 0 || newDebtPrice == 0 then .error (.Revert "ORACLE_ZERO_PRICE")
    else .ok { s with collPrice := newCollPrice, debtPrice := newDebtPrice }

/-! ### Initial State, Global Invariant & Wrapper-Free Composition -/

def GlobalInv (s : AaveV2World) : Prop :=
  isSafeErc20 s.debtToken ∧ s.liquidityIndex ≥ RAY ∧
  s.collPrice > 0 ∧ s.debtPrice > 0 ∧ s.actualUnderlying ≥ s.accountedLiquidity

abbrev initAaveV2 : AaveV2World → Prop := GlobalInv

def aaveV2System : EvmSystem AaveV2World (Action2 SupplyBorrowAction LiquidateFlashAction) :=
  compose2 initAaveV2 stepSupplyBorrow stepLiquidateFlash

private theorem ite_err_eq_ok {α : Type} {c : Bool} {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : c = false ∧ t = .ok v := by
  cases hc : c <;> simp [hc] at h; exact ⟨rfl, h⟩

private theorem ite_prop_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {t : RuntimeResult α} {v : α} (h : (if P then .error e else t) = .ok v) : ¬ P ∧ t = .ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

theorem stepSupplyBorrow_preserves (s : AaveV2World) (x : SupplyBorrowAction) (s' : AaveV2World)
    (hInv : GlobalInv s) (hStep : stepSupplyBorrow s x = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hIdx, hCp, hDp, hSolv⟩
  cases x with
  | deposit _ amt =>
    unfold stepSupplyBorrow at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    have hDel := safeErc20_exact_delivery s.debtToken amt hSafe
    exact ⟨hSafe, hIdx, hCp, hDp, by dsimp only; omega⟩
  | withdraw _ amt =>
    unfold stepSupplyBorrow at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    exact ⟨hSafe, hIdx, hCp, hDp, by dsimp only; omega⟩
  | borrow _ amt =>
    unfold stepSupplyBorrow at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    exact ⟨hSafe, hIdx, hCp, hDp, by dsimp only; omega⟩
  | repay _ borrower amt =>
    unfold stepSupplyBorrow at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep; injection hStep with hEq; subst hEq
    have hDel := safeErc20_exact_delivery s.debtToken (min amt (s.userDebt borrower)) hSafe
    exact ⟨hSafe, hIdx, hCp, hDp, by dsimp only; omega⟩

theorem stepLiquidateFlash_preserves (s : AaveV2World) (x : LiquidateFlashAction) (s' : AaveV2World)
    (hInv : GlobalInv s) (hStep : stepLiquidateFlash s x = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hIdx, hCp, hDp, hSolv⟩
  cases x with
  | liquidationCall _ _ _ =>
    unfold stepLiquidateFlash at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    refine ⟨hSafe, hIdx, hCp, hDp, ?_⟩
    dsimp only; rw [safeErc20_exact_delivery s.debtToken _ hSafe]; omega
  | flashLoan _ amt =>
    unfold stepLiquidateFlash at hStep; have ⟨hG, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    have hDel := safeErc20_exact_delivery s.debtToken (amt + (amt * FLASHLOAN_PREMIUM_TOTAL) / BPS) hSafe
    exact ⟨hSafe, by dsimp only; omega, hCp, hDp, by dsimp only; omega⟩
  | oracleUpdate _ _ =>
    unfold stepLiquidateFlash at hStep; have ⟨hG, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hG
    exact ⟨hSafe, hIdx, by dsimp only; omega, by dsimp only; omega, hSolv⟩

/-- **(a) Aave V2 Solvency**: Under `isSafeErc20 s.debtToken`, every reachable state of
    Aave V2 `LendingPool` preserves `actualUnderlying ≥ accountedLiquidity` and `liquidityIndex ≥ RAY`
    (wrapper-free `compose2_inductive_invariant`). -/
theorem aavev2_solvency_inductive :
    ∀ s, Reachable aaveV2System s →
      isSafeErc20 s.debtToken ∧ s.liquidityIndex ≥ RAY ∧ s.actualUnderlying ≥ s.accountedLiquidity := by
  intro s hR
  have hG := compose2_inductive_invariant initAaveV2 GlobalInv
    stepSupplyBorrow stepLiquidateFlash (fun _ h => h)
    stepSupplyBorrow_preserves stepLiquidateFlash_preserves s hR
  exact ⟨hG.1, hG.2.1, hG.2.2.2.2⟩

/-! ### (b) Real Seam: Oracle Shock Leaves Unbacked Bad Debt (`LendingPoolCollateralManager.sol:146-148, 222-225, 303-310`) -/

private def ceBorrower   : Address := addr 0xB0B
private def ceLiquidator : Address := addr 0xA11CE
private def ceS0 : AaveV2World := ⟨1000, 1000, RAY, 0, fun _ => 0, fun _ => 0, 100, 100, specWeth⟩
private def ceS1 : AaveV2World := ⟨1100, 1100, RAY, 0, updMap (fun _ => 0) ceBorrower 100, fun _ => 0, 100, 100, specWeth⟩
private def ceS2 : AaveV2World := ⟨1030, 1030, RAY, 70, ceS1.userCollateral, updMap (fun _ => 0) ceBorrower 70, 100, 100, specWeth⟩
private def ceS3 : AaveV2World := { ceS2 with collPrice := 20 }
private def ceS4 : AaveV2World :=
  { ceS3 with actualUnderlying := 1049, accountedLiquidity := 1049, totalVariableDebt := 51,
              userDebt := updMap ceS3.userDebt ceBorrower 51, userCollateral := updMap ceS3.userCollateral ceBorrower 0 }

/-- **Counterexample Theorem**: After a collateral price crash (`collPrice`: `100 → 20`),
    `LendingPoolCollateralManager.sol:303-310` caps collateral seized at `userCollateralBalance`
    and scales `debtAmountNeeded` down to `19`, exhausting `userCollateral = 0` while leaving
    `userDebt = 51 > 0` unbacked bad debt with no protocol deficit write-off in Aave V2. -/
theorem counterexample_aavev2_oracle_bad_debt_seam :
    ∃ s3 s4, Reachable aaveV2System s3 ∧
      aaveV2System.step s3 (.b (.liquidationCall (addr 0xA11CE) (addr 0xB0B) 35)) = .ok s4 ∧
      s4.userCollateral (addr 0xB0B) = 0 ∧ s4.userDebt (addr 0xB0B) > 0 := by
  have hR0 : Reachable aaveV2System ceS0 :=
    .init ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl _, by simp [ceS0], by simp [ceS0], Nat.le_refl _⟩
  have hR1 : Reachable aaveV2System ceS1 := .step (a := .a (.deposit ceBorrower 100)) hR0 (by
    simp [aaveV2System, compose2, stepSupplyBorrow, deliveredAmount, specWeth, ceS0, ceS1])
  have hR2 : Reachable aaveV2System ceS2 := .step (a := .a (.borrow ceBorrower 70)) hR1 (by
    simp [aaveV2System, compose2, stepSupplyBorrow, ceS1, ceS2, updMap, BPS, LTV_BPS])
  have hR3 : Reachable aaveV2System ceS3 := .step (a := .b (.oracleUpdate 20 100)) hR2 (by
    simp [aaveV2System, compose2, stepLiquidateFlash, ceS2, ceS3])
  have hStep4 : aaveV2System.step ceS3 (.b (.liquidationCall ceLiquidator ceBorrower 35)) = .ok ceS4 := by
    simp [aaveV2System, compose2, stepLiquidateFlash, deliveredAmount, specWeth, ceS3, ceS2, ceS1, ceS4,
          updMap, BPS, LIQUIDATION_THRESHOLD_BPS, LIQUIDATION_CLOSE_FACTOR, LIQUIDATION_BONUS_BPS]
  refine ⟨ceS3, ceS4, hR3, hStep4, by simp [ceS4, updMap, ceBorrower], by simp [ceS4, updMap, ceBorrower]⟩

end Evm.Protocols.AaveV2
