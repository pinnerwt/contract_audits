/-
  Evm/Protocols/MorphoBlue/Global.lean — Formal Model & Verification of Morpho Blue
  Verbatim Lean 4 translation of `SharesMathLib.sol`, `MathLib.sol`, `ConstantsLib.sol`,
  and `Morpho.sol` (`supply`, `withdraw`, `borrow`, `repay`, `supplyCollateral`,
  `withdrawCollateral`, `liquidate`, `flashLoan`, `_isHealthy`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.MorphoBlue
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim `MathLib` / `SharesMathLib` (`src/libraries/*.sol`) -/

def WAD : Nat := 1000000000000000000                                -- MathLib.sol:4
def ORACLE_PRICE_SCALE : Nat := 1000000000000000000000000000000000000 -- ConstantsLib.sol:8 (1e36)
def LIQUIDATION_CURSOR : Nat := 300000000000000000                  -- ConstantsLib.sol:11 (0.3e18)
def MAX_LIQ_INCENTIVE : Nat := 1150000000000000000                  -- ConstantsLib.sol:14 (1.15e18)
def VIRTUAL_SHARES : Nat := 1000000                                 -- SharesMathLib.sol:20 (1e6)
def VIRTUAL_ASSETS : Nat := 1                                       -- SharesMathLib.sol:24

@[inline] def mulDivDown (x y d : Nat) : Nat := (x * y) / d         -- MathLib.sol:27-29
@[inline] def mulDivUp (x y d : Nat) : Nat := (x * y + (d - 1)) / d -- MathLib.sol:32-34
@[inline] def wMulDown (x y : Nat) : Nat := mulDivDown x y WAD      -- MathLib.sol:12-14
@[inline] def wDivDown (x y : Nat) : Nat := mulDivDown x WAD y      -- MathLib.sol:17-19
@[inline] def wDivUp (x y : Nat) : Nat := mulDivUp x WAD y          -- MathLib.sol:22-24

@[inline] def toSharesDown (a tA tS : Nat) : Nat := mulDivDown a (tS + VIRTUAL_SHARES) (tA + VIRTUAL_ASSETS) -- SharesMathLib.sol:27
@[inline] def toAssetsDown (s tA tS : Nat) : Nat := mulDivDown s (tA + VIRTUAL_ASSETS) (tS + VIRTUAL_SHARES) -- SharesMathLib.sol:32
@[inline] def toSharesUp   (a tA tS : Nat) : Nat := mulDivUp   a (tS + VIRTUAL_SHARES) (tA + VIRTUAL_ASSETS) -- SharesMathLib.sol:37
@[inline] def toAssetsUp   (s tA tS : Nat) : Nat := mulDivUp   s (tA + VIRTUAL_ASSETS) (tS + VIRTUAL_SHARES) -- SharesMathLib.sol:42

/-- `Morpho.sol:366-369`: `min(MAX_LIQ_INCENTIVE, WAD.wDivDown(WAD - CURSOR.wMulDown(WAD - lltv)))`. -/
def liqIncentiveFactor (lltv : Nat) : Nat :=
  min MAX_LIQ_INCENTIVE (wDivDown WAD (WAD - wMulDown LIQUIDATION_CURSOR (WAD - lltv)))

/-! ### 2. Multi-Account Adversarial Market State (`Morpho.sol:58-70`) -/

structure MorphoWorld where
  totalSupplyAssets : Nat
  totalSupplyShares : Nat
  totalBorrowAssets : Nat
  totalBorrowShares : Nat
  actualLoanBal     : Nat
  actualCollBal     : Nat
  accountedColl     : Nat
  supplyShares      : Address → Nat
  borrowShares      : Address → Nat
  collateral        : Address → Nat
  lltv              : Nat
  oraclePrice       : Nat
  loanToken         : TokenSpec
  collToken         : TokenSpec

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- `Morpho.sol:515-539`: `_isHealthy` rounds in favor of the protocol. -/
def isHealthy (s : MorphoWorld) (borrower : Address) : Bool :=
  let bShares := s.borrowShares borrower
  if bShares == 0 then true
  else
    let borrowed := toAssetsUp bShares s.totalBorrowAssets s.totalBorrowShares
    let maxBorrow := wMulDown (mulDivDown (s.collateral borrower) s.oraclePrice ORACLE_PRICE_SCALE) s.lltv
    decide (maxBorrow ≥ borrowed)

/-! ### 3. Raw Subsystem A: Supply / Withdraw / Borrow / Repay (`Morpho.sol:169-298`) -/

inductive MarketCoreAction where
  | supply   (onBehalf : Address) (assets : Nat)
  | withdraw (onBehalf : Address) (assets : Nat)
  | borrow   (onBehalf : Address) (assets : Nat)
  | repay    (onBehalf : Address) (assets : Nat)

def stepMarketCore (s : MorphoWorld) (act : MarketCoreAction) : RuntimeResult MorphoWorld :=
  match act with
  | .supply onBehalf assets => -- Morpho.sol:169-197
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else
      let shares := toSharesDown assets s.totalSupplyAssets s.totalSupplyShares
      .ok { s with
        supplyShares := updMap s.supplyShares onBehalf (s.supplyShares onBehalf + shares),
        totalSupplyShares := s.totalSupplyShares + shares, totalSupplyAssets := s.totalSupplyAssets + assets,
        actualLoanBal := s.actualLoanBal + deliveredAmount s.loanToken assets }
  | .withdraw onBehalf assets => -- Morpho.sol:200-230
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else
      let shares := toSharesUp assets s.totalSupplyAssets s.totalSupplyShares
      if shares > s.supplyShares onBehalf || shares > s.totalSupplyShares ||
         assets > s.totalSupplyAssets || assets > s.actualLoanBal then .error .InsufficientBalance
      else if s.totalBorrowAssets > s.totalSupplyAssets - assets then .error (.Revert "INSUFFICIENT_LIQUIDITY") -- Morpho.sol:223
      else .ok { s with
        supplyShares := updMap s.supplyShares onBehalf (s.supplyShares onBehalf - shares),
        totalSupplyShares := s.totalSupplyShares - shares, totalSupplyAssets := s.totalSupplyAssets - assets,
        actualLoanBal := s.actualLoanBal - assets }
  | .borrow onBehalf assets => -- Morpho.sol:235-266
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else if assets > s.actualLoanBal then .error .InsufficientBalance
    else
      let shares := toSharesUp assets s.totalBorrowAssets s.totalBorrowShares
      let s' : MorphoWorld := { s with
        borrowShares := updMap s.borrowShares onBehalf (s.borrowShares onBehalf + shares),
        totalBorrowShares := s.totalBorrowShares + shares, totalBorrowAssets := s.totalBorrowAssets + assets,
        actualLoanBal := s.actualLoanBal - assets }
      if !isHealthy s' onBehalf then .error .UnhealthyPosition                                       -- Morpho.sol:258
      else if s'.totalBorrowAssets > s'.totalSupplyAssets then .error (.Revert "INSUFFICIENT_LIQUIDITY") -- Morpho.sol:259
      else .ok s'
  | .repay onBehalf assets => -- Morpho.sol:269-298
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else
      let shares := toSharesDown assets s.totalBorrowAssets s.totalBorrowShares
      if shares > s.borrowShares onBehalf || shares > s.totalBorrowShares then .error .InsufficientBalance
      else .ok { s with
        borrowShares := updMap s.borrowShares onBehalf (s.borrowShares onBehalf - shares),
        totalBorrowShares := s.totalBorrowShares - shares, totalBorrowAssets := s.totalBorrowAssets - assets, -- Morpho.sol:288
        actualLoanBal := s.actualLoanBal + deliveredAmount s.loanToken assets }

/-! ### 4. Raw Subsystem B: Collateral / Liquidate / FlashLoan (`Morpho.sol:303-432`) -/

inductive CollLiqFlashAction where
  | supplyCollateral   (onBehalf : Address) (assets : Nat)
  | withdrawCollateral (onBehalf : Address) (assets : Nat)
  | liquidate          (borrower : Address) (seizedAssets : Nat)
  | flashLoan          (assets : Nat)

def stepCollLiqFlash (s : MorphoWorld) (act : CollLiqFlashAction) : RuntimeResult MorphoWorld :=
  match act with
  | .supplyCollateral onBehalf assets => -- Morpho.sol:303-320 (no balanceBefore/After!)
    if assets = 0 then .error (.Revert "ZERO_ASSETS")
    else .ok { s with
      collateral := updMap s.collateral onBehalf (s.collateral onBehalf + assets),
      accountedColl := s.accountedColl + assets, actualCollBal := s.actualCollBal + deliveredAmount s.collToken assets }
  | .withdrawCollateral onBehalf assets => -- Morpho.sol:323-342
    if assets = 0 then .error (.Revert "ZERO_ASSETS")
    else if assets > s.collateral onBehalf || assets > s.actualCollBal then .error .InsufficientBalance
    else
      let s' : MorphoWorld := { s with
        collateral := updMap s.collateral onBehalf (s.collateral onBehalf - assets),
        accountedColl := s.accountedColl - assets, actualCollBal := s.actualCollBal - assets }
      if !isHealthy s' onBehalf then .error .UnhealthyPosition else .ok s' -- Morpho.sol:337
  | .liquidate borrower seizedAssets => -- Morpho.sol:347-417 (seizedAssets > 0 branch)
    if seizedAssets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else if isHealthy s borrower then .error (.Revert "HEALTHY_POSITION") -- Morpho.sol:363
    else if seizedAssets > s.collateral borrower || seizedAssets > s.actualCollBal then .error .InsufficientBalance
    else
      let seizedQuoted := mulDivUp seizedAssets s.oraclePrice ORACLE_PRICE_SCALE -- Morpho.sol:372
      let repaidShares := toSharesUp (wDivUp seizedQuoted (liqIncentiveFactor s.lltv)) s.totalBorrowAssets s.totalBorrowShares
      let repaidAssets := toAssetsUp repaidShares s.totalBorrowAssets s.totalBorrowShares -- Morpho.sol:382
      if repaidShares > s.borrowShares borrower || repaidShares > s.totalBorrowShares then .error .InsufficientBalance
      else
        let newBorShares := s.borrowShares borrower - repaidShares
        let newTotBorShares := s.totalBorrowShares - repaidShares
        let newTotBorAssets := s.totalBorrowAssets - repaidAssets -- Morpho.sol:386 zeroFloorSub
        let newColl := s.collateral borrower - seizedAssets
        let baseLoanBal := s.actualLoanBal + deliveredAmount s.loanToken repaidAssets
        if newColl == 0 then -- Morpho.sol:392-403: Bad-debt socialization!
          let badDebtAssets := min newTotBorAssets (toAssetsUp newBorShares newTotBorAssets newTotBorShares)
          .ok { s with
            borrowShares := updMap s.borrowShares borrower 0, totalBorrowShares := newTotBorShares - newBorShares,
            totalBorrowAssets := newTotBorAssets - badDebtAssets, totalSupplyAssets := s.totalSupplyAssets - badDebtAssets,
            collateral := updMap s.collateral borrower 0, accountedColl := s.accountedColl - seizedAssets,
            actualLoanBal := baseLoanBal, actualCollBal := s.actualCollBal - seizedAssets }
        else
          .ok { s with
            borrowShares := updMap s.borrowShares borrower newBorShares, totalBorrowShares := newTotBorShares,
            totalBorrowAssets := newTotBorAssets, collateral := updMap s.collateral borrower newColl,
            accountedColl := s.accountedColl - seizedAssets, actualLoanBal := baseLoanBal,
            actualCollBal := s.actualCollBal - seizedAssets }
  | .flashLoan assets => -- Morpho.sol:422-432 (zero-fee flash loan)
    if assets = 0 then .error (.Revert "ZERO_ASSETS")
    else if assets > s.actualLoanBal then .error .InsufficientBalance
    else .ok { s with actualLoanBal := (s.actualLoanBal - assets) + deliveredAmount s.loanToken assets }

/-! ### 5. Solvency Invariant & Wrapper-Free `compose2` Inductive Proof -/

def SafeMarketInv (s : MorphoWorld) : Prop :=
  isSafeErc20 s.loanToken ∧ isSafeErc20 s.collToken ∧ s.lltv < WAD ∧ s.oraclePrice > 0 ∧
  s.totalBorrowAssets ≤ s.totalSupplyAssets ∧
  s.actualLoanBal + s.totalBorrowAssets ≥ s.totalSupplyAssets ∧
  s.actualCollBal ≥ s.accountedColl

theorem stepMarketCore_preserves (s : MorphoWorld) (a : MarketCoreAction) (s' : MorphoWorld)
    (hInv : SafeMarketInv s) (hStep : stepMarketCore s a = .ok s') : SafeMarketInv s' := by
  rcases hInv with ⟨hLoan, hColl, hLltv, hPrice, hBorLeSup, hSolv, hCollSolv⟩
  cases a with
  | supply _ assets =>
    simp only [stepMarketCore] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.loanToken assets hLoan
    refine ⟨hLoan, hColl, hLltv, hPrice, ?_, ?_, hCollSolv⟩ <;> dsimp only <;> omega
  | withdraw _ assets =>
    simp only [stepMarketCore] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hLoan, hColl, hLltv, hPrice, ?_, ?_, hCollSolv⟩ <;> dsimp only <;> omega
  | borrow _ assets =>
    simp only [stepMarketCore] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hLoan, hColl, hLltv, hPrice, ?_, ?_, hCollSolv⟩ <;> dsimp only <;> omega
  | repay _ assets =>
    simp only [stepMarketCore] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.loanToken assets hLoan
    refine ⟨hLoan, hColl, hLltv, hPrice, ?_, ?_, hCollSolv⟩ <;> dsimp only <;> omega

theorem stepCollLiqFlash_preserves (s : MorphoWorld) (a : CollLiqFlashAction) (s' : MorphoWorld)
    (hInv : SafeMarketInv s) (hStep : stepCollLiqFlash s a = .ok s') : SafeMarketInv s' := by
  rcases hInv with ⟨hLoan, hColl, hLltv, hPrice, hBorLeSup, hSolv, hCollSolv⟩
  cases a with
  | supplyCollateral _ assets =>
    simp only [stepCollLiqFlash] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.collToken assets hColl
    refine ⟨hLoan, hColl, hLltv, hPrice, hBorLeSup, hSolv, ?_⟩; dsimp only; omega
  | withdrawCollateral _ assets =>
    simp only [stepCollLiqFlash] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hLoan, hColl, hLltv, hPrice, hBorLeSup, hSolv, ?_⟩; dsimp only; omega
  | liquidate _ _ =>
    simp only [stepCollLiqFlash] at hStep; repeat (split at hStep; · contradiction)
    split at hStep
    · injection hStep with hEq; subst hEq; refine ⟨hLoan, hColl, hLltv, hPrice, ?_, ?_, ?_⟩
      · dsimp only; generalize toAssetsUp _ _ _ = r; generalize toAssetsUp _ _ _ = b; omega
      · dsimp only; rw [safeErc20_exact_delivery _ _ hLoan]; generalize toAssetsUp _ _ _ = r; generalize toAssetsUp _ _ _ = b; omega
      · dsimp only; omega
    · injection hStep with hEq; subst hEq; refine ⟨hLoan, hColl, hLltv, hPrice, ?_, ?_, ?_⟩
      · dsimp only; generalize toAssetsUp _ _ _ = r; omega
      · dsimp only; rw [safeErc20_exact_delivery _ _ hLoan]; generalize toAssetsUp _ _ _ = r; omega
      · dsimp only; omega
  | flashLoan assets =>
    simp only [stepCollLiqFlash] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.loanToken assets hLoan
    refine ⟨hLoan, hColl, hLltv, hPrice, hBorLeSup, ?_, hCollSolv⟩; dsimp only; omega

/-- **Theorem (Morpho Blue Safe-Token Solvency — Wrapper-Free `compose2`)**:
    Under `isSafeErc20` tokens, any interleaving of all 8 Morpho Blue operations preserves
    `actualLoanBal + totalBorrowAssets ≥ totalSupplyAssets` and `actualCollBal ≥ accountedColl`. -/
theorem morpho_safe_solvency_inductive (init : MorphoWorld → Prop)
    (hInit : ∀ s, init s → SafeMarketInv s) :
    ∀ s, Reachable (compose2 init stepMarketCore stepCollLiqFlash) s → SafeMarketInv s :=
  compose2_inductive_invariant init SafeMarketInv stepMarketCore stepCollLiqFlash
    hInit stepMarketCore_preserves stepCollLiqFlash_preserves

/-! ### 6. Virtual-Shares Anti-Inflation Bound (`SharesMathLib.sol:20-29`) -/

theorem virtual_shares_anti_inflation_bound (assets totalAssets totalShares : Nat)
    (h : totalAssets + VIRTUAL_ASSETS ≤ assets * (totalShares + VIRTUAL_SHARES)) :
    toSharesDown assets totalAssets totalShares ≥ 1 := by
  unfold toSharesDown mulDivDown; exact Nat.div_pos h (by unfold VIRTUAL_ASSETS; omega)

theorem virtual_shares_zero_requires_million_x_donation (assets totalAssets totalShares : Nat)
    (hzero : toSharesDown assets totalAssets totalShares = 0) :
    totalAssets + VIRTUAL_ASSETS > assets * (totalShares + VIRTUAL_SHARES) := by
  unfold toSharesDown mulDivDown at hzero
  have hpos : totalAssets + VIRTUAL_ASSETS > 0 := by unfold VIRTUAL_ASSETS; omega
  exact (Nat.div_eq_zero_iff.mp hzero).resolve_left (by omega)

/-! ### 7. Machine-Checked Real Seams / Counterexample Theorems -/

/-- **Counterexample Seam 1 (Permissionless Weird-ERC20 Collateral Shortfall)**:
    `Morpho.createMarket` (`Morpho.sol:150-164`) is permissionless and `supplyCollateral`
    (`Morpho.sol:303-320`) does NOT check `balanceBefore/After`. Supplying a rebasing token
    like Lido `stETH` (`specStEth`) breaks `actualCollBal ≥ accountedColl` immediately! -/
theorem counterexample_morpho_rebasing_collateral_shortfall :
    ∃ s₀ s₁, s₀.actualCollBal = s₀.accountedColl ∧
      stepCollLiqFlash s₀ (.supplyCollateral (addr 1) 1000) = .ok s₁ ∧
      s₁.actualCollBal < s₁.accountedColl := by
  let s₀ : MorphoWorld := {
    totalSupplyAssets := 0, totalSupplyShares := 0, totalBorrowAssets := 0, totalBorrowShares := 0,
    actualLoanBal := 0, actualCollBal := 0, accountedColl := 0,
    supplyShares := fun _ => 0, borrowShares := fun _ => 0, collateral := fun _ => 0,
    lltv := 860000000000000000, oraclePrice := ORACLE_PRICE_SCALE,
    loanToken := specWeth, collToken := specStEth }
  refine ⟨s₀, { s₀ with
    collateral := updMap s₀.collateral (addr 1) (s₀.collateral (addr 1) + 1000),
    accountedColl := 1000, actualCollBal := 999 }, rfl, ?_, by decide⟩
  simp [stepCollLiqFlash, deliveredAmount, specStEth, s₀]

/-- **Counterexample Seam 2 (Bad-Debt Socialization Reduces Supplier Claim Value)**:
    When collateral oracle price drops below `1/LLTV` (50% LST slashing/depeg at 86% LLTV),
    `Morpho.liquidate` (`Morpho.sol:392-403`) zeroes `position.collateral` and subtracts
    `badDebtAssets` from `totalSupplyAssets` while leaving `totalSupplyShares` unchanged —
    strictly reducing lender Bob's withdrawable assets per share (1000 → 680)! -/
theorem counterexample_morpho_bad_debt_socialization :
    ∃ (s₀ s₁ : MorphoWorld) (bob : Address), SafeMarketInv s₀ ∧
      stepCollLiqFlash s₀ (.liquidate (addr 1) 1000) = .ok s₁ ∧
      toAssetsDown (s₁.supplyShares bob) s₁.totalSupplyAssets s₁.totalSupplyShares <
      toAssetsDown (s₀.supplyShares bob) s₀.totalSupplyAssets s₀.totalSupplyShares := by
  let alice := addr 1; let bob := addr 2
  let s₀ : MorphoWorld := {
    totalSupplyAssets := 1000, totalSupplyShares := 1000 * VIRTUAL_SHARES,
    totalBorrowAssets := 800,  totalBorrowShares := 800 * VIRTUAL_SHARES,
    actualLoanBal := 200, actualCollBal := 1000, accountedColl := 1000,
    supplyShares := updMap (fun _ => 0) bob (1000 * VIRTUAL_SHARES),
    borrowShares := updMap (fun _ => 0) alice (800 * VIRTUAL_SHARES),
    collateral   := updMap (fun _ => 0) alice 1000,
    lltv := 860000000000000000, oraclePrice := ORACLE_PRICE_SCALE / 2,
    loanToken := specWeth, collToken := specWstEth }
  let s₁ : MorphoWorld := { s₀ with
    borrowShares := updMap s₀.borrowShares alice 0,
    totalBorrowShares := 0, totalBorrowAssets := 0, totalSupplyAssets := 680,
    collateral := updMap s₀.collateral alice 0,
    accountedColl := 0, actualLoanBal := 680, actualCollBal := 0 }
  have hCol : s₀.collateral alice = 1000 := by simp [s₀, updMap]
  have hBS : s₀.borrowShares alice = 800000000 := by simp [s₀, updMap, VIRTUAL_SHARES]
  have hH : isHealthy s₀ alice = false := by simp only [isHealthy]; rw [hBS, hCol]; decide
  have hLif : liqIncentiveFactor s₀.lltv = 1043841336116910229 := by decide
  have hSQ : mulDivUp 1000 s₀.oraclePrice ORACLE_PRICE_SCALE = 500 := by decide
  have hRS : toSharesUp (wDivUp 500 1043841336116910229) s₀.totalBorrowAssets s₀.totalBorrowShares = 480000000 := by decide
  have hRA : toAssetsUp 480000000 s₀.totalBorrowAssets s₀.totalBorrowShares = 480 := by decide
  refine ⟨s₀, s₁, bob, ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · change stepCollLiqFlash s₀ (.liquidate alice 1000) = .ok s₁
    have hDel : deliveredAmount s₀.loanToken 480 = 480 := by simp [s₀, specWeth, deliveredAmount]
    have hBD : min (800 - 480) (toAssetsUp (800000000 - 480000000) (800 - 480) (800 * VIRTUAL_SHARES - 480000000)) = 320 := by decide
    simp only [stepCollLiqFlash]; rw [hH, hLif, hSQ, hRS, hRA, hCol, hBS, hDel]
    dsimp only [s₀, s₁]; rw [hBD]; rfl
  · simp only [s₁, s₀, updMap, beq_self_eq_true, ↓reduceIte]; decide

end Evm.Protocols.MorphoBlue
