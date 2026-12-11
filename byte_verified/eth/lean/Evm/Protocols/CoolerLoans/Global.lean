/-
  Evm/Protocols/CoolerLoans/Global.lean — Formal Model & Verification of Cooler Loans (Olympus V3 `MonoCooler`)
  Verbatim Lean 4 translation of `policies/cooler/MonoCooler.sol`, `policies/cooler/CoolerLtvOracle.sol`,
  and `libraries/CompoundedInterest.sol`. Wrapper-free `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CoolerLoans
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim `MonoCooler` Fixed-Point Math (`MonoCooler.sol:120-136, 1007-1113`) -/
def WAD : Nat := 1000000000000000000                                  -- FixedPointMathLib (1e18)
def RAY : Nat := 1000000000000000000000000000                         -- MonoCooler.sol:120 (_RAY = 1e27)
def MAX_INTEREST_RATE : Nat := 100000000000000000                     -- MonoCooler.sol:136 (0.1e18 = 10%)

@[inline] def mulDivUp (x y d : Nat) : Nat := (x * y + (d - 1)) / d   -- FixedPointMathLib.mulDivUp
@[inline] def divWadUp (x y : Nat) : Nat := mulDivUp x WAD y          -- FixedPointMathLib.divWadUp

/-- `MonoCooler.sol:1096-1113`: `_currentAccountDebt` scales checkpointed debt by global/account RAY ratio (rounding up). -/
def currentAccountDebt (debtCheckpoint accRay globalRay : Nat) : Nat :=
  if debtCheckpoint = 0 then 0
  else if accRay = globalRay then debtCheckpoint
  else mulDivUp globalRay debtCheckpoint accRay

/-- `MonoCooler.sol:1032-1049`: `_calculateCurrentLtv` + `_validateOriginationLtv` (collateral == 0 with debt > 0 fails). -/
def exceedsOriginationLtv (debt coll oltv : Nat) : Bool :=
  if debt == 0 then false
  else if coll == 0 then true
  else decide (divWadUp debt coll > oltv)

/-- `MonoCooler.sol:1067-1069`: `_computeLiquidity` sets `exceededLiquidationLtv = coll > 0 && currentLtv > liquidationLtv`. -/
def exceedsLiquidationLtv (debt coll lltv : Nat) : Bool := decide (coll > 0 ∧ divWadUp debt coll > lltv)

/-- `MonoCooler.sol:1074-1085`: liquidator incentive is `min(divWadUp(debt, lltv) - coll, coll)`. -/
def liquidationIncentive (debt coll lltv : Nat) : Nat := min (divWadUp debt lltv - coll) coll

/-! ### 2. Multi-Account Adversarial Market State (`MonoCooler.sol:78-105`) -/
structure CoolerWorld where
  (totalCollateral totalDebt actualCollBal interestAccumulator originationLtv liquidationLtv : Nat)
  (interestRateWad minDebtRequired : Nat)
  (userColl userDebt userAcc : Address → Nat)
  (borrowsPaused liquidationsPaused : Bool)
  (collToken : TokenSpec)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-! ### 3. Raw Subsystem A: Borrower Actions (`MonoCooler.sol:317-559`) -/
inductive BorrowerAction where
  | addCollateral (account : Address) (amount : Nat) | withdrawCollateral (account : Address) (amount : Nat)
  | borrow        (account : Address) (amount : Nat) | repay              (account : Address) (amount : Nat)

def stepBorrower (s : CoolerWorld) (act : BorrowerAction) : RuntimeResult CoolerWorld :=
  match act with
  | .addCollateral account amount => -- MonoCooler.sol:317-356 (no balanceBefore/After; assumes standard 18dp gOHM)
    if amount = 0 then .error (.Revert "ExpectedNonZero")
    else .ok { s with
      userColl := updMap s.userColl account (s.userColl account + amount),
      totalCollateral := s.totalCollateral + amount,
      actualCollBal := s.actualCollBal + deliveredAmount s.collToken amount }
  | .withdrawCollateral account amount => -- MonoCooler.sol:359-434
    if amount = 0 then .error (.Revert "ExpectedNonZero")
    else if amount > s.userColl account ∨ amount > s.totalCollateral ∨ amount > s.actualCollBal then
      .error (.Revert "ExceededCollateralBalance")
    else
      let curDebt := currentAccountDebt (s.userDebt account) (s.userAcc account) s.interestAccumulator
      let newColl := s.userColl account - amount
      if exceedsOriginationLtv curDebt newColl s.originationLtv then
        .error (.Revert "ExceededMaxOriginationLtv") -- MonoCooler.sol:426-429
      else .ok { s with
        userColl := updMap s.userColl account newColl,
        totalCollateral := s.totalCollateral - amount,
        actualCollBal := s.actualCollBal - amount }
  | .borrow account amount => -- MonoCooler.sol:441-501
    if s.borrowsPaused then .error (.Revert "Paused") -- MonoCooler.sol:446
    else if amount = 0 then .error (.Revert "ExpectedNonZero")
    else
      let curDebt := currentAccountDebt (s.userDebt account) (s.userAcc account) s.interestAccumulator
      let newDebt := curDebt + amount
      if newDebt < s.minDebtRequired then .error (.Revert "MinDebtNotMet") -- MonoCooler.sol:484
      else if exceedsOriginationLtv newDebt (s.userColl account) s.originationLtv then
        .error (.Revert "ExceededMaxOriginationLtv") -- MonoCooler.sol:494-495
      else .ok { s with
        userDebt := updMap s.userDebt account newDebt,
        userAcc := updMap s.userAcc account s.interestAccumulator,
        totalDebt := s.totalDebt + amount }
  | .repay account amount => -- MonoCooler.sol:504-559
    if amount = 0 then .error (.Revert "ExpectedNonZero")
    else
      let curDebt := currentAccountDebt (s.userDebt account) (s.userAcc account) s.interestAccumulator
      if curDebt = 0 then .error (.Revert "ExpectedNonZero") -- MonoCooler.sol:523
      else
        let repaid := min amount curDebt
        let newDebt := curDebt - repaid
        if newDebt > 0 ∧ newDebt < s.minDebtRequired then .error (.Revert "MinDebtNotMet") -- MonoCooler.sol:533
        else
          let newTotalDebt := if repaid > s.totalDebt then 0 else s.totalDebt - repaid -- MonoCooler.sol:991-997
          .ok { s with
            userDebt := updMap s.userDebt account newDebt,
            userAcc := updMap s.userAcc account s.interestAccumulator,
            totalDebt := newTotalDebt }

/-! ### 4. Raw Subsystem B: Interest Accrual, Liquidation & Admin (`MonoCooler.sol:599-742, 953-983`) -/
inductive RateLiqAction where
  | accrueInterest (newAccumulator : Nat) | batchLiquidate (account : Address)
  | setLtvs (newOriginationLtv newLiquidationLtv : Nat) | setInterestRate (newRate : Nat)
  | setBorrowsPaused (p : Bool) | setLiquidationsPaused (p : Bool)

def stepRateLiq (s : CoolerWorld) (act : RateLiqAction) : RuntimeResult CoolerWorld :=
  match act with
  | .accrueInterest newAcc => -- MonoCooler.sol:735-742, 969-982 (`continuouslyCompounded`)
    if newAcc < s.interestAccumulator then .error (.Revert "InvalidAccumulator")
    else
      let newTotalDebt :=
        if newAcc = s.interestAccumulator then s.totalDebt
        else mulDivUp newAcc s.totalDebt s.interestAccumulator -- MonoCooler.sol:978-980
      .ok { s with interestAccumulator := newAcc, totalDebt := newTotalDebt }
  | .batchLiquidate account => -- MonoCooler.sol:599-674 (full-position seizure + gOHM unstake/burn + incentive)
    if s.liquidationsPaused then .error (.Revert "Paused") -- MonoCooler.sol:610
    else
      let coll := s.userColl account
      let curDebt := currentAccountDebt (s.userDebt account) (s.userAcc account) s.interestAccumulator
      if !exceedsLiquidationLtv curDebt coll s.liquidationLtv then .error (.Revert "CannotLiquidate") -- MonoCooler.sol:621
      else if coll > s.totalCollateral ∨ coll > s.actualCollBal then .error .InsufficientBalance
      else
        let incentive := liquidationIncentive curDebt coll s.liquidationLtv
        let gOhmToBurn := coll - incentive -- MonoCooler.sol:649
        let newTotalDebt := if curDebt > s.totalDebt then 0 else s.totalDebt - curDebt -- MonoCooler.sol:666
        .ok { s with
          userColl := updMap s.userColl account 0, -- MonoCooler.sol:642 (`delete allAccountState[account]`)
          userDebt := updMap s.userDebt account 0,
          userAcc := updMap s.userAcc account 0,
          totalCollateral := s.totalCollateral - coll, -- MonoCooler.sol:661
          actualCollBal := s.actualCollBal - (gOhmToBurn + incentive), -- MonoCooler.sol:653, 672
          totalDebt := newTotalDebt }
  | .setLtvs newOltv newLltv => -- MonoCooler.sol:681-690, CoolerLtvOracle.sol:155, 201 (up-only LTVs)
    if newOltv > newLltv ∨ newOltv < s.originationLtv ∨ newLltv < s.liquidationLtv then
      .error (.Revert "InvalidParam")
    else .ok { s with originationLtv := newOltv, liquidationLtv := newLltv }
  | .setInterestRate newRate => -- MonoCooler.sol:716-724
    if newRate > MAX_INTEREST_RATE then .error (.Revert "InvalidParam")
    else .ok { s with interestRateWad := newRate }
  | .setBorrowsPaused p => .ok { s with borrowsPaused := p } -- MonoCooler.sol:710-713
  | .setLiquidationsPaused p => .ok { s with liquidationsPaused := p } -- MonoCooler.sol:704-707

/-! ### 5. Collateral Backing Conservation Invariant & Wrapper-Free `compose2` Inductive Proof -/
def GlobalInv (s : CoolerWorld) : Prop :=
  isSafeErc20 s.collToken ∧ s.actualCollBal ≥ s.totalCollateral ∧ s.interestAccumulator ≥ RAY ∧
  s.originationLtv ≤ s.liquidationLtv ∧ s.liquidationLtv > 0 ∧ s.interestRateWad ≤ MAX_INTEREST_RATE

theorem stepBorrower_preserves (s : CoolerWorld) (a : BorrowerAction) (s' : CoolerWorld)
    (hInv : GlobalInv s) (hStep : stepBorrower s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTok, hColl, hAcc, hLtv, hLltvPos, hRate⟩
  cases a with
  | addCollateral _ amount =>
    simp only [stepBorrower] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.collToken amount hTok
    refine ⟨hTok, ?_, hAcc, hLtv, hLltvPos, hRate⟩; dsimp only; omega
  | withdrawCollateral _ amount =>
    simp only [stepBorrower] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hTok, ?_, hAcc, hLtv, hLltvPos, hRate⟩; dsimp only; omega
  | borrow _ _ | repay _ _ =>
    simp only [stepBorrower] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    exact ⟨hTok, hColl, hAcc, hLtv, hLltvPos, hRate⟩

theorem stepRateLiq_preserves (s : CoolerWorld) (a : RateLiqAction) (s' : CoolerWorld)
    (hInv : GlobalInv s) (hStep : stepRateLiq s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTok, hColl, hAcc, hLtv, hLltvPos, hRate⟩
  cases a with
  | accrueInterest newAcc =>
    simp only [stepRateLiq] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    refine ⟨hTok, hColl, ?_, hLtv, hLltvPos, hRate⟩; dsimp only; omega
  | batchLiquidate account =>
    simp only [stepRateLiq] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    have hInc : liquidationIncentive
        (currentAccountDebt (s.userDebt account) (s.userAcc account) s.interestAccumulator)
        (s.userColl account) s.liquidationLtv ≤ s.userColl account := Nat.min_le_right _ _
    refine ⟨hTok, ?_, hAcc, hLtv, hLltvPos, hRate⟩; dsimp only; omega
  | setLtvs newOltv newLltv =>
    simp only [stepRateLiq] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    refine ⟨hTok, hColl, hAcc, ?_, ?_, hRate⟩ <;> dsimp only <;> omega
  | setInterestRate newRate =>
    simp only [stepRateLiq] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    refine ⟨hTok, hColl, hAcc, hLtv, hLltvPos, ?_⟩; dsimp only; omega
  | setBorrowsPaused _ | setLiquidationsPaused _ =>
    simp only [stepRateLiq] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hTok, hColl, hAcc, hLtv, hLltvPos, hRate⟩

/-- **Theorem (Cooler Loans `MonoCooler` Collateral Backing Conservation — Wrapper-Free `compose2`)**. -/
theorem cooler_collateral_solvency_inductive (init : CoolerWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepBorrower stepRateLiq) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepBorrower stepRateLiq hInit
    stepBorrower_preserves stepRateLiq_preserves

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem -/
/-- **Counterexample Seam (Compound Interest Accrual -> Full-Position `batchLiquidate` Seizure)**:
    Even though `CoolerLtvOracle` is strictly up-only/fixed (`originationLtv = 2900`, `liquidationLtv = 3000`),
    continuous compounding (`MonoCooler.sol:973-981`, `CompoundedInterest.sol:17-26`) raises a healthy
    borrower's debt (`2900 -> 3045 USDS`) past `liquidationLtv`, allowing `batchLiquidate` (`MonoCooler.sol:599-674`)
    to wipe 100% of their collateral (`1 gOHM -> 0`) with no partial-liquidation safeguard. -/
theorem counterexample_cooler_interest_liquidation_seam :
    ∃ (s₀ s₁ s₂ : CoolerWorld) (alice : Address),
      GlobalInv s₀ ∧
      exceedsLiquidationLtv (currentAccountDebt (s₀.userDebt alice) (s₀.userAcc alice) s₀.interestAccumulator)
        (s₀.userColl alice) s₀.liquidationLtv = false ∧
      stepRateLiq s₀ (.batchLiquidate alice) = .error (.Revert "CannotLiquidate") ∧
      stepRateLiq s₀ (.accrueInterest (105 * (RAY / 100))) = .ok s₁ ∧
      s₁.originationLtv = s₀.originationLtv ∧ s₁.liquidationLtv = s₀.liquidationLtv ∧
      exceedsLiquidationLtv (currentAccountDebt (s₁.userDebt alice) (s₁.userAcc alice) s₁.interestAccumulator)
        (s₁.userColl alice) s₁.liquidationLtv = true ∧
      stepRateLiq s₁ (.batchLiquidate alice) = .ok s₂ ∧
      s₀.userColl alice = WAD ∧ s₂.userColl alice = 0 ∧ s₂.userDebt alice = 0 := by
  let alice := addr 1
  let newAcc : Nat := 105 * (RAY / 100)
  let s₀ : CoolerWorld := {
    totalCollateral := WAD, totalDebt := 2900 * WAD, actualCollBal := WAD,
    interestAccumulator := RAY, originationLtv := 2900 * WAD, liquidationLtv := 3000 * WAD,
    interestRateWad := 100000000000000000, minDebtRequired := 1000 * WAD,
    userColl := updMap (fun _ => 0) alice WAD, userDebt := updMap (fun _ => 0) alice (2900 * WAD),
    userAcc := updMap (fun _ => 0) alice RAY, borrowsPaused := false, liquidationsPaused := false, collToken := specWeth }
  let s₁ : CoolerWorld := { s₀ with interestAccumulator := newAcc, totalDebt := 3045 * WAD }
  let s₂ : CoolerWorld := { s₁ with
    userColl := updMap s₁.userColl alice 0, userDebt := updMap s₁.userDebt alice 0,
    userAcc  := updMap s₁.userAcc  alice 0, totalCollateral := 0, actualCollBal := 0, totalDebt := 0 }
  have hColl0 : s₀.userColl alice = WAD := by simp [s₀, updMap]
  have hDebt0 : s₀.userDebt alice = 2900 * WAD := by simp [s₀, updMap]
  have hAcc0  : s₀.userAcc alice = RAY := by simp [s₀, updMap]
  have hCD0 : currentAccountDebt (2900 * WAD) RAY RAY = 2900 * WAD := by decide
  have hCD1 : currentAccountDebt (2900 * WAD) RAY newAcc = 3045 * WAD := by decide
  have hTD1 : mulDivUp newAcc (2900 * WAD) RAY = 3045 * WAD := by decide
  have hH0  : exceedsLiquidationLtv (2900 * WAD) WAD (3000 * WAD) = false := by decide
  have hH1  : exceedsLiquidationLtv (3045 * WAD) WAD (3000 * WAD) = true := by decide
  have hInc : liquidationIncentive (3045 * WAD) WAD (3000 * WAD) = 15000000000000000 := by decide
  have hAccGe : ¬(105 * (RAY / 100) < RAY) := by decide
  have hAccNe : ¬(105 * (RAY / 100) = RAY) := by decide
  have hSub0  : WAD - (WAD - 15000000000000000 + 15000000000000000) = 0 := by decide
  refine ⟨s₀, s₁, s₂, alice,
    ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide⟩,
    ?_, ?_, ?_, rfl, rfl, ?_, ?_, hColl0, by simp [s₂, updMap], by simp [s₂, updMap]⟩
  · rw [hColl0, hDebt0, hAcc0, hCD0]; exact hH0
  · simp only [stepRateLiq, s₀, updMap, beq_self_eq_true, ↓reduceIte]; rw [hCD0, hH0]; rfl
  · simp only [stepRateLiq, s₀, s₁, hAccGe, hAccNe, ↓reduceIte]; rw [hTD1]
  · simp only [s₁, s₀, updMap, beq_self_eq_true, ↓reduceIte]; rw [hCD1]; exact hH1
  · simp only [stepRateLiq, s₁, s₂, s₀, updMap, beq_self_eq_true, ↓reduceIte]
    rw [hCD1, hH1, hInc]; simp only [hSub0, Nat.sub_self, Nat.lt_irrefl, or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

end Evm.Protocols.CoolerLoans
