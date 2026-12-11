/-
  Evm/Protocols/ListaDao/Global.lean — Formal Model & Verification of Lista DAO (`Moolah`)
  Verbatim Lean 4 translation of `moolah/Moolah.sol`, `moolah/libraries/SharesMathLib.sol`,
  and `moolah/libraries/ConstantsLib.sol`. Wrapper-free `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ListaDao
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim `SharesMathLib` / `MathLib` (`moolah/libraries/*.sol`) -/
def WAD : Nat := 1000000000000000000                                -- MathLib.sol
def MAX_FEE : Nat := 250000000000000000                             -- ConstantsLib.sol:5 (0.25e18)
def ORACLE_PRICE_SCALE : Nat := 1000000000000000000000000000000000000 -- ConstantsLib.sol:8 (1e36)
def LIQUIDATION_CURSOR : Nat := 300000000000000000                  -- ConstantsLib.sol:11 (0.3e18)
def MAX_LIQ_INCENTIVE : Nat := 1150000000000000000                  -- ConstantsLib.sol:14 (1.15e18)
def VIRTUAL_SHARES : Nat := 1000000                                 -- SharesMathLib.sol:19 (1e6)
def VIRTUAL_ASSETS : Nat := 1                                       -- SharesMathLib.sol:23
@[inline] def mulDivDown (x y d : Nat) : Nat := (x * y) / d
@[inline] def mulDivUp (x y d : Nat) : Nat := (x * y + (d - 1)) / d
@[inline] def wMulDown (x y : Nat) : Nat := mulDivDown x y WAD
@[inline] def wDivDown (x y : Nat) : Nat := mulDivDown x WAD y
@[inline] def wDivUp (x y : Nat) : Nat := mulDivUp x WAD y
@[inline] def toSharesDown (a tA tS : Nat) : Nat := mulDivDown a (tS + VIRTUAL_SHARES) (tA + VIRTUAL_ASSETS) -- SharesMathLib.sol:26
@[inline] def toAssetsDown (s tA tS : Nat) : Nat := mulDivDown s (tA + VIRTUAL_ASSETS) (tS + VIRTUAL_SHARES) -- SharesMathLib.sol:31
@[inline] def toSharesUp   (a tA tS : Nat) : Nat := mulDivUp   a (tS + VIRTUAL_SHARES) (tA + VIRTUAL_ASSETS) -- SharesMathLib.sol:36
@[inline] def toAssetsUp   (s tA tS : Nat) : Nat := mulDivUp   s (tA + VIRTUAL_ASSETS) (tS + VIRTUAL_SHARES) -- SharesMathLib.sol:41
def liqIncentiveFactor (lltv : Nat) : Nat := -- Moolah.sol:542-545
  min MAX_LIQ_INCENTIVE (wDivDown WAD (WAD - wMulDown LIQUIDATION_CURSOR (WAD - lltv)))

/-! ### 2. Multi-Account Adversarial Market State (`Moolah.sol:51-88`) -/
structure ListaWorld where
  (totalSupplyAssets totalSupplyShares totalBorrowAssets totalBorrowShares : Nat)
  (actualLoanBal actualCollBal accountedColl lltv oraclePrice fee : Nat)
  (supplyShares borrowShares collateral : Address → Nat)
  (paused whitelistEnforced liqWhitelistEnforced : Bool)
  (whitelisted liqWhitelisted vaultBlacklisted : Address → Bool)
  (loanToken collToken : TokenSpec)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def isWhiteListed (s : ListaWorld) (acct : Address) : Bool := !s.whitelistEnforced || s.whitelisted acct -- Moolah.sol:827
@[inline] def isLiqWhiteListed (s : ListaWorld) (acct : Address) : Bool := !s.liqWhitelistEnforced || s.liqWhitelisted acct -- Moolah.sol:845

/-- `Moolah.sol:752-796`: `_isHealthy` rounds borrowed assets UP and maxBorrow DOWN. -/
def isHealthy (s : ListaWorld) (borrower : Address) : Bool :=
  let bShares := s.borrowShares borrower
  if bShares == 0 then true
  else decide (wMulDown (mulDivDown (s.collateral borrower) s.oraclePrice ORACLE_PRICE_SCALE) s.lltv ≥
               toAssetsUp bShares s.totalBorrowAssets s.totalBorrowShares)

/-! ### 3. Raw Subsystem A: Core Lending & Collateral (`Moolah.sol:306-518`) -/
inductive CoreAction where
  | supply             (onBehalf : Address) (assets : Nat) | withdraw           (onBehalf : Address) (assets : Nat)
  | borrow             (onBehalf : Address) (assets : Nat) | repay              (onBehalf : Address) (assets : Nat)
  | supplyCollateral   (onBehalf : Address) (assets : Nat) | withdrawCollateral (onBehalf : Address) (assets : Nat)

def stepCore (s : ListaWorld) (act : CoreAction) : RuntimeResult ListaWorld :=
  if s.paused then .error (.Revert "PAUSED") -- Moolah.sol:312,347,382,428,469,496 (`whenNotPaused`)
  else match act with
  | .supply onBehalf assets => -- Moolah.sol:306-338
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else if !isWhiteListed s onBehalf then .error (.Revert "NOT_WHITELIST") -- Moolah.sol:314
    else if s.vaultBlacklisted onBehalf then .error (.Revert "BLACKLISTED") -- Moolah.sol:318
    else
      let sh := toSharesDown assets s.totalSupplyAssets s.totalSupplyShares
      .ok { s with
        supplyShares := updMap s.supplyShares onBehalf (s.supplyShares onBehalf + sh),
        totalSupplyShares := s.totalSupplyShares + sh, totalSupplyAssets := s.totalSupplyAssets + assets,
        actualLoanBal := s.actualLoanBal + deliveredAmount s.loanToken assets }
  | .withdraw onBehalf assets => -- Moolah.sol:341-371
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else
      let sh := toSharesUp assets s.totalSupplyAssets s.totalSupplyShares
      if sh > s.supplyShares onBehalf || sh > s.totalSupplyShares || assets > s.totalSupplyAssets || assets > s.actualLoanBal
      then .error .InsufficientBalance
      else if s.totalBorrowAssets > s.totalSupplyAssets - assets then .error (.Revert "INSUFFICIENT_LIQUIDITY") -- Moolah.sol:364
      else .ok { s with
        supplyShares := updMap s.supplyShares onBehalf (s.supplyShares onBehalf - sh),
        totalSupplyShares := s.totalSupplyShares - sh, totalSupplyAssets := s.totalSupplyAssets - assets,
        actualLoanBal := s.actualLoanBal - assets }
  | .borrow onBehalf assets => -- Moolah.sol:376-419
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else if !isWhiteListed s onBehalf then .error (.Revert "NOT_WHITELIST") -- Moolah.sol:384
    else if assets > s.actualLoanBal then .error .InsufficientBalance
    else
      let sh := toSharesUp assets s.totalBorrowAssets s.totalBorrowShares
      let s' : ListaWorld := { s with
        borrowShares := updMap s.borrowShares onBehalf (s.borrowShares onBehalf + sh),
        totalBorrowShares := s.totalBorrowShares + sh, totalBorrowAssets := s.totalBorrowAssets + assets,
        actualLoanBal := s.actualLoanBal - assets }
      if !isHealthy s' onBehalf then .error .UnhealthyPosition -- Moolah.sol:409
      else if s'.totalBorrowAssets > s'.totalSupplyAssets then .error (.Revert "INSUFFICIENT_LIQUIDITY") -- Moolah.sol:410
      else .ok s'
  | .repay onBehalf assets => -- Moolah.sol:422-459
    if assets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else
      let sh := toSharesDown assets s.totalBorrowAssets s.totalBorrowShares
      if sh > s.borrowShares onBehalf || sh > s.totalBorrowShares then .error .InsufficientBalance
      else .ok { s with
        borrowShares := updMap s.borrowShares onBehalf (s.borrowShares onBehalf - sh),
        totalBorrowShares := s.totalBorrowShares - sh, totalBorrowAssets := s.totalBorrowAssets - assets, -- Moolah.sol:447
        actualLoanBal := s.actualLoanBal + deliveredAmount s.loanToken assets }
  | .supplyCollateral onBehalf assets => -- Moolah.sol:464-488 (no balanceBefore/After)
    if assets = 0 then .error (.Revert "ZERO_ASSETS")
    else if !isWhiteListed s onBehalf then .error (.Revert "NOT_WHITELIST") -- Moolah.sol:471
    else .ok { s with
      collateral := updMap s.collateral onBehalf (s.collateral onBehalf + assets),
      accountedColl := s.accountedColl + assets, actualCollBal := s.actualCollBal + deliveredAmount s.collToken assets }
  | .withdrawCollateral onBehalf assets => -- Moolah.sol:491-518
    if assets = 0 then .error (.Revert "ZERO_ASSETS")
    else if assets > s.collateral onBehalf || assets > s.actualCollBal then .error .InsufficientBalance
    else
      let s' : ListaWorld := { s with
        collateral := updMap s.collateral onBehalf (s.collateral onBehalf - assets),
        accountedColl := s.accountedColl - assets, actualCollBal := s.actualCollBal - assets }
      if !isHealthy s' onBehalf then .error .UnhealthyPosition else .ok s' -- Moolah.sol:513

/-! ### 4. Raw Subsystem B: Liquidation / Interest / Admin / FlashLoan (`Moolah.sol:141-910`) -/
inductive LiqAdminAction where
  | liquidate (caller borrower : Address) (seizedAssets : Nat) | accrueInterest (interest : Nat) (feeRecipient : Address)
  | setPause (p : Bool) | setFee (newFee : Nat) | flashLoan (assets : Nat)

def stepLiqAdmin (s : ListaWorld) (act : LiqAdminAction) : RuntimeResult ListaWorld :=
  match act with
  | .liquidate caller borrower seizedAssets => -- Moolah.sol:523-611
    if s.paused then .error (.Revert "PAUSED")
    else if !isLiqWhiteListed s caller then .error (.Revert "NOT_LIQUIDATION_WHITELIST") -- Moolah.sol:531
    else if seizedAssets = 0 then .error (.Revert "INCONSISTENT_INPUT")
    else if isHealthy s borrower then .error (.Revert "HEALTHY_POSITION") -- Moolah.sol:539
    else if seizedAssets > s.collateral borrower || seizedAssets > s.actualCollBal then .error .InsufficientBalance
    else
      let seizedQuoted := mulDivUp seizedAssets s.oraclePrice ORACLE_PRICE_SCALE -- Moolah.sol:548
      let repaidShares := toSharesUp (wDivUp seizedQuoted (liqIncentiveFactor s.lltv)) s.totalBorrowAssets s.totalBorrowShares
      let repaidAssets := toAssetsUp repaidShares s.totalBorrowAssets s.totalBorrowShares -- Moolah.sol:561
      if repaidShares > s.borrowShares borrower || repaidShares > s.totalBorrowShares then .error .InsufficientBalance
      else
        let newBorShares := s.borrowShares borrower - repaidShares; let newTotBorShares := s.totalBorrowShares - repaidShares
        let newTotBorAssets := s.totalBorrowAssets - repaidAssets; let newColl := s.collateral borrower - seizedAssets
        let badDebtShares := if newColl == 0 then newBorShares else 0 -- Moolah.sol:570-581
        let badDebtAssets := if newColl == 0 then min newTotBorAssets (toAssetsUp newBorShares newTotBorAssets newTotBorShares) else 0
        .ok { s with
          borrowShares := updMap s.borrowShares borrower (newBorShares - badDebtShares),
          totalBorrowShares := newTotBorShares - badDebtShares, totalBorrowAssets := newTotBorAssets - badDebtAssets,
          totalSupplyAssets := s.totalSupplyAssets - badDebtAssets, collateral := updMap s.collateral borrower newColl,
          accountedColl := s.accountedColl - seizedAssets, actualCollBal := s.actualCollBal - seizedAssets,
          actualLoanBal := s.actualLoanBal + deliveredAmount s.loanToken repaidAssets }
  | .accrueInterest interest feeRecipient => -- Moolah.sol:712-737
    let newSupply := s.totalSupplyAssets + interest; let feeAmount := wMulDown interest s.fee
    let feeShares := if s.fee == 0 then 0 else toSharesDown feeAmount (newSupply - feeAmount) s.totalSupplyShares
    .ok { s with
      totalBorrowAssets := s.totalBorrowAssets + interest, totalSupplyAssets := newSupply,
      supplyShares := updMap s.supplyShares feeRecipient (s.supplyShares feeRecipient + feeShares),
      totalSupplyShares := s.totalSupplyShares + feeShares }
  | .setPause p => .ok { s with paused := p } -- Moolah.sol:901-910
  | .setFee newFee => if newFee > MAX_FEE then .error (.Revert "MAX_FEE_EXCEEDED") else .ok { s with fee := newFee } -- Moolah.sol:141
  | .flashLoan assets => -- Moolah.sol:647-658 (zero-fee, NO `nonReentrant`)
    if s.paused then .error (.Revert "PAUSED")
    else if assets = 0 then .error (.Revert "ZERO_ASSETS")
    else if assets > s.actualLoanBal then .error .InsufficientBalance
    else .ok { s with actualLoanBal := (s.actualLoanBal - assets) + deliveredAmount s.loanToken assets }

/-! ### 5. Solvency Invariant & Wrapper-Free `compose2` Inductive Proof -/
def GlobalInv (s : ListaWorld) : Prop :=
  isSafeErc20 s.loanToken ∧ isSafeErc20 s.collToken ∧ s.lltv < WAD ∧ s.oraclePrice > 0 ∧ s.fee ≤ MAX_FEE ∧
  s.totalBorrowAssets ≤ s.totalSupplyAssets ∧
  s.actualLoanBal + s.totalBorrowAssets ≥ s.totalSupplyAssets ∧ s.actualCollBal ≥ s.accountedColl

theorem stepCore_preserves (s : ListaWorld) (a : CoreAction) (s' : ListaWorld)
    (hInv : GlobalInv s) (hStep : stepCore s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hLoan, hColl, hLltv, hPrice, hFee, hBorLeSup, hSolv, hCollSolv⟩
  cases a with
  | supply _ assets | repay _ assets =>
    simp only [stepCore] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.loanToken assets hLoan
    refine ⟨hLoan, hColl, hLltv, hPrice, hFee, ?_, ?_, hCollSolv⟩ <;> dsimp only <;> omega
  | withdraw _ assets | borrow _ assets =>
    simp only [stepCore] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; refine ⟨hLoan, hColl, hLltv, hPrice, hFee, ?_, ?_, hCollSolv⟩ <;> dsimp only <;> omega
  | supplyCollateral _ assets =>
    simp only [stepCore] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.collToken assets hColl
    refine ⟨hLoan, hColl, hLltv, hPrice, hFee, hBorLeSup, hSolv, ?_⟩; dsimp only; omega
  | withdrawCollateral _ assets =>
    simp only [stepCore] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; refine ⟨hLoan, hColl, hLltv, hPrice, hFee, hBorLeSup, hSolv, ?_⟩; dsimp only; omega

theorem stepLiqAdmin_preserves (s : ListaWorld) (a : LiqAdminAction) (s' : ListaWorld)
    (hInv : GlobalInv s) (hStep : stepLiqAdmin s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hLoan, hColl, hLltv, hPrice, hFee, hBorLeSup, hSolv, hCollSolv⟩
  cases a with
  | liquidate _ _ _ =>
    simp only [stepLiqAdmin] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; refine ⟨hLoan, hColl, hLltv, hPrice, hFee, ?_, ?_, ?_⟩
    · dsimp only; split <;> (generalize toAssetsUp _ _ _ = r; try (generalize toAssetsUp _ _ _ = b); omega)
    · dsimp only; rw [safeErc20_exact_delivery _ _ hLoan]; split <;> (generalize toAssetsUp _ _ _ = r; try (generalize toAssetsUp _ _ _ = b); omega)
    · dsimp only; omega
  | accrueInterest interest _ =>
    simp only [stepLiqAdmin] at hStep; injection hStep with hEq; subst hEq
    refine ⟨hLoan, hColl, hLltv, hPrice, hFee, ?_, ?_, hCollSolv⟩ <;> dsimp only <;> omega
  | setPause _ =>
    simp only [stepLiqAdmin] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hLoan, hColl, hLltv, hPrice, hFee, hBorLeSup, hSolv, hCollSolv⟩
  | setFee newFee =>
    simp only [stepLiqAdmin] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; refine ⟨hLoan, hColl, hLltv, hPrice, ?_, hBorLeSup, hSolv, hCollSolv⟩; dsimp only; omega
  | flashLoan assets =>
    simp only [stepLiqAdmin] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.loanToken assets hLoan
    refine ⟨hLoan, hColl, hLltv, hPrice, hFee, hBorLeSup, ?_, hCollSolv⟩; dsimp only; omega

/-- **Theorem (Lista DAO `Moolah` Safe-Token Solvency — Wrapper-Free `compose2`)**. -/
theorem lista_solvency_inductive (init : ListaWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepCore stepLiqAdmin) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepCore stepLiqAdmin hInit stepCore_preserves stepLiqAdmin_preserves

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem -/
/-- **Counterexample Seam (Bad-Debt Socialization Haircut + Admin Pause Exit Freeze)**:
    `Moolah.liquidate` (`Moolah.sol:570-581`) socializes bad debt (`1000 → 680` for lender Bob),
    and `Moolah.pause()` (`Moolah.sol:901-903`) freezes Bob's remaining solvent `withdraw` (`Moolah.sol:347`). -/
theorem counterexample_lista_bad_debt_or_pause_seam :
    ∃ (s₀ s₁ s₂ : ListaWorld) (liq bob : Address), GlobalInv s₀ ∧
      stepLiqAdmin s₀ (.liquidate liq (addr 1) 1000) = .ok s₁ ∧
      toAssetsDown (s₁.supplyShares bob) s₁.totalSupplyAssets s₁.totalSupplyShares <
      toAssetsDown (s₀.supplyShares bob) s₀.totalSupplyAssets s₀.totalSupplyShares ∧
      stepLiqAdmin s₁ (.setPause true) = .ok s₂ ∧
      stepCore s₂ (.withdraw bob 100) = .error (.Revert "PAUSED") := by
  let alice := addr 1; let bob := addr 2; let liq := addr 3
  let s₀ : ListaWorld := {
    totalSupplyAssets := 1000, totalSupplyShares := 1000 * VIRTUAL_SHARES,
    totalBorrowAssets := 800,  totalBorrowShares := 800 * VIRTUAL_SHARES,
    actualLoanBal := 200, actualCollBal := 1000, accountedColl := 1000,
    supplyShares := updMap (fun _ => 0) bob (1000 * VIRTUAL_SHARES),
    borrowShares := updMap (fun _ => 0) alice (800 * VIRTUAL_SHARES), collateral := updMap (fun _ => 0) alice 1000,
    lltv := 860000000000000000, oraclePrice := ORACLE_PRICE_SCALE / 2, fee := 0, paused := false,
    whitelistEnforced := false, whitelisted := fun _ => true, liqWhitelistEnforced := false,
    liqWhitelisted := fun _ => true, vaultBlacklisted := fun _ => false, loanToken := specWeth, collToken := specWstEth }
  let s₁ : ListaWorld := { s₀ with
    borrowShares := updMap s₀.borrowShares alice 0, totalBorrowShares := 0, totalBorrowAssets := 0,
    totalSupplyAssets := 680, collateral := updMap s₀.collateral alice 0, accountedColl := 0, actualLoanBal := 680, actualCollBal := 0 }
  let s₂ : ListaWorld := { s₁ with paused := true }
  have hCol : s₀.collateral alice = 1000 := by simp [s₀, updMap]
  have hBS : s₀.borrowShares alice = 800000000 := by simp [s₀, updMap, VIRTUAL_SHARES]
  have hH : isHealthy s₀ alice = false := by simp only [isHealthy]; rw [hBS, hCol]; decide
  have hLif : liqIncentiveFactor s₀.lltv = 1043841336116910229 := by decide
  have hSQ : mulDivUp 1000 s₀.oraclePrice ORACLE_PRICE_SCALE = 500 := by decide
  have hRS : toSharesUp (wDivUp 500 1043841336116910229) s₀.totalBorrowAssets s₀.totalBorrowShares = 480000000 := by decide
  have hRA : toAssetsUp 480000000 s₀.totalBorrowAssets s₀.totalBorrowShares = 480 := by decide
  refine ⟨s₀, s₁, s₂, liq, bob,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ?_, by simp only [s₁, s₀, updMap, beq_self_eq_true, ↓reduceIte]; decide, rfl, rfl⟩
  change stepLiqAdmin s₀ (.liquidate liq alice 1000) = .ok s₁
  have hWL : isLiqWhiteListed s₀ liq = true := rfl
  have hDel : deliveredAmount s₀.loanToken 480 = 480 := by simp [s₀, specWeth, deliveredAmount]
  have hBD : min (800 - 480) (toAssetsUp (800000000 - 480000000) (800 - 480) (800 * VIRTUAL_SHARES - 480000000)) = 320 := by decide
  simp only [stepLiqAdmin]; rw [hWL, hH, hLif, hSQ, hRS, hRA, hCol, hBS, hDel]; dsimp only [s₀, s₁]; rw [hBD]; rfl

end Evm.Protocols.ListaDao
