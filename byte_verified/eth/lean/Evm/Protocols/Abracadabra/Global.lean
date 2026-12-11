/-
  Evm/Protocols/Abracadabra/Global.lean — Formal Verification of Abracadabra (`CauldronV4.sol`)

  Audited Solidity source (`/home/pgi/trading/audits/evm-next105/abracadabra/src/`):
    - `cauldrons/CauldronV4.sol` (lines 81-119, 164-220, 265-361, 427-449, 559-630)

  Composes raw borrow/collateral/accrue actions (`stepBorrow`) and oracle/liquidation/cook
  actions (`stepLiquidate`) via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Abracadabra
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive AbraAccount where | alice | bob | liquidator | feeTo deriving DecidableEq, Repr, Inhabited
def AbraAccount.toAddr : AbraAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .liquidator => addr 0x110D | .feeTo => addr 0xFEE0

def WAD : Nat := 10 ^ 18
def BPS : Nat := 10000
def LIQ_MULT_PREC : Nat := 100000
def BORROW_FEE_PREC : Nat := 100000
def specMim : TokenSpec := { tokenAddr := addr 0x99D8, flags := {} }
def specCollateral : TokenSpec := { tokenAddr := addr 0xC02a, flags := {} }

/-- Global Abracadabra `CauldronV4` state (`CauldronV4.sol:70-119`). -/
structure AbraWorld where
  totalCollateralShare : Nat
  totalBorrowElastic   : Nat
  totalBorrowBase      : Nat
  userCollShare        : AbraAccount → Nat
  userBorrowPart       : AbraAccount → Nat
  exchangeRate         : Nat
  mcrBps               : Nat
  liqMultiplier        : Nat
  borrowOpeningFee     : Nat
  blacklistedCallee    : Address → Bool
  collToken            : TokenSpec

def updNat (f : AbraAccount → Nat) (a : AbraAccount) (v : Nat) : AbraAccount → Nat := fun x => if x == a then v else f x
def sumAccts (f : AbraAccount → Nat) : Nat := f .alice + f .bob + f .liquidator + f .feeTo

/-! ### Verbatim CauldronV4 & BoringRebase Math (`CauldronV4.sol:192-209, 304-305, 340, 583-589`) -/

def ceilDiv (a b : Nat) : Nat := if b == 0 then 0 else (a + b - 1) / b
def rebaseAddPart (elastic base amount : Nat) : Nat :=
  if base == 0 then amount else if elastic == 0 then 0 else ceilDiv (amount * base) elastic
def rebaseSubAmount (elastic base part : Nat) : Nat :=
  if base == 0 then 0 else ceilDiv (part * elastic) base
def toElasticFloor (elastic base part : Nat) : Nat :=
  if base == 0 then 0 else (part * elastic) / base

def isSolventCheck (collShare borrowPart totalElastic totalBase exchangeRate mcrBps : Nat) : Bool :=
  if borrowPart == 0 then true
  else if collShare == 0 || totalBase == 0 then false
  else decide (collShare * (WAD / BPS) * mcrBps ≥ (borrowPart * totalElastic * exchangeRate) / totalBase)

def liqCollShare (borrowAmount liqMult exchangeRate : Nat) : Nat :=
  (borrowAmount * liqMult * exchangeRate) / (LIQ_MULT_PREC * WAD)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive BorrowAction where
  | addCollateral (to : AbraAccount) (share : Nat)
  | removeCollateral (user : AbraAccount) (share : Nat)
  | borrow (user : AbraAccount) (amount : Nat)
  | repay (to : AbraAccount) (part : Nat)
  | accrue (interestPerSec elapsed : Nat)
  deriving DecidableEq, Repr

inductive LiquidateAction where
  | updateExchangeRate (newRate : Nat)
  | liquidate (user : AbraAccount) (maxBorrowPart : Nat)
  | cookCall (callee : Address)
  deriving DecidableEq, Repr

/-- Collateral, borrow, repay, and interest accrual (`CauldronV4.sol:164-188, 265-361`). -/
def stepBorrow (s : AbraWorld) (act : BorrowAction) : RuntimeResult AbraWorld :=
  match act with
  | .addCollateral to share => -- `CauldronV4.sol:265-276`
      .ok { s with totalCollateralShare := s.totalCollateralShare + share
                   userCollShare := updNat s.userCollShare to (s.userCollShare to + share) }
  | .removeCollateral user share => -- `CauldronV4.sol:281-296` + `solvent` (`:216-220`)
      if share > s.userCollShare user || share > s.totalCollateralShare then .error (.Revert "Cauldron: underflow")
      else
        let newColl := s.userCollShare user - share
        if !isSolventCheck newColl (s.userBorrowPart user) s.totalBorrowElastic s.totalBorrowBase s.exchangeRate s.mcrBps then
          .error (.Revert "Cauldron: user insolvent")
        else .ok { s with totalCollateralShare := s.totalCollateralShare - share
                          userCollShare := updNat s.userCollShare user newColl }
  | .borrow user amount => -- `CauldronV4.sol:303-332` + `solvent` (`:216-220`)
      let totalAmount := amount + (amount * s.borrowOpeningFee) / BORROW_FEE_PREC
      let part := rebaseAddPart s.totalBorrowElastic s.totalBorrowBase totalAmount
      let newElastic := s.totalBorrowElastic + totalAmount
      let newBase := s.totalBorrowBase + part
      let newUserPart := s.userBorrowPart user + part
      if !isSolventCheck (s.userCollShare user) newUserPart newElastic newBase s.exchangeRate s.mcrBps then
        .error (.Revert "Cauldron: user insolvent")
      else .ok { s with totalBorrowElastic := newElastic, totalBorrowBase := newBase
                        userBorrowPart := updNat s.userBorrowPart user newUserPart }
  | .repay to part => -- `CauldronV4.sol:335-361`
      if part > s.userBorrowPart to || part > s.totalBorrowBase then .error (.Revert "Cauldron: underflow")
      else
        let amount := rebaseSubAmount s.totalBorrowElastic s.totalBorrowBase part
        if amount > s.totalBorrowElastic then .error (.Revert "Cauldron: elastic underflow")
        else .ok { s with totalBorrowElastic := s.totalBorrowElastic - amount
                          totalBorrowBase := s.totalBorrowBase - part
                          userBorrowPart := updNat s.userBorrowPart to (s.userBorrowPart to - part) }
  | .accrue interestPerSec elapsed => -- `CauldronV4.sol:164-188`
      if elapsed == 0 || s.totalBorrowBase == 0 then .ok s
      else .ok { s with totalBorrowElastic := s.totalBorrowElastic + (s.totalBorrowElastic * interestPerSec * elapsed) / WAD }

/-- Oracle update, liquidation, and cook callee-blacklist (`CauldronV4.sol:226-236, 427-449, 559-630`). -/
def stepLiquidate (s : AbraWorld) (act : LiquidateAction) : RuntimeResult AbraWorld :=
  match act with
  | .updateExchangeRate newRate => .ok { s with exchangeRate := newRate }
  | .liquidate user maxBorrowPart => -- `CauldronV4.sol:559-630`
      if isSolventCheck (s.userCollShare user) (s.userBorrowPart user) s.totalBorrowElastic s.totalBorrowBase s.exchangeRate s.mcrBps then
        .error (.Revert "Cauldron: all are solvent")
      else
        let avail := s.userBorrowPart user
        let borrowPart := if maxBorrowPart > avail then avail else maxBorrowPart
        let borrowAmount := toElasticFloor s.totalBorrowElastic s.totalBorrowBase borrowPart
        if borrowAmount == 0 then .error (.Revert "Cauldron: all are solvent")
        else
          let collShare := liqCollShare borrowAmount s.liqMultiplier s.exchangeRate
          if collShare > s.userCollShare user then .error (.Revert "Cauldron: collateral underflow")
          else if borrowAmount > s.totalBorrowElastic || borrowPart > s.totalBorrowBase || collShare > s.totalCollateralShare then
            .error (.Revert "Cauldron: underflow")
          else .ok { s with
            totalCollateralShare := s.totalCollateralShare - collShare
            totalBorrowElastic := s.totalBorrowElastic - borrowAmount, totalBorrowBase := s.totalBorrowBase - borrowPart
            userCollShare := updNat s.userCollShare user (s.userCollShare user - collShare)
            userBorrowPart := updNat s.userBorrowPart user (avail - borrowPart) }
  | .cookCall callee => -- `CauldronV4.sol:444`
      if s.blacklistedCallee callee then .error (.Revert "Cauldron: can't call") else .ok s

/-! ### Global Invariant & Wrapper-Free Composition -/
def AbraGlobalInv (s : AbraWorld) : Prop :=
  sumAccts s.userCollShare = s.totalCollateralShare ∧ sumAccts s.userBorrowPart = s.totalBorrowBase ∧ s.mcrBps ≤ BPS
def abraSystem (init : AbraWorld → Prop) : EvmSystem AbraWorld (Action2 BorrowAction LiquidateAction) :=
  compose2 init stepBorrow stepLiquidate
private theorem sum_upd_add (f : AbraAccount → Nat) (a : AbraAccount) (d : Nat) :
    sumAccts (updNat f a (f a + d)) = sumAccts f + d := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem sum_upd_sub (f : AbraAccount → Nat) (a : AbraAccount) (d : Nat) (h : d ≤ f a) :
    sumAccts (updNat f a (f a - d)) + d = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega

theorem stepBorrow_preserves_inv (s : AbraWorld) (act : BorrowAction) (s' : AbraWorld)
    (hInv : AbraGlobalInv s) (hStep : stepBorrow s act = .ok s') : AbraGlobalInv s' := by
  rcases hInv with ⟨hColl, hBorrow, hMcr⟩
  cases act with
  | addCollateral to share =>
      simp only [stepBorrow] at hStep; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userCollShare to share; exact ⟨by dsimp; omega, hBorrow, hMcr⟩
  | removeCollateral user share =>
      simp only [stepBorrow] at hStep
      rcases ite_err_eq_ok hStep with ⟨hG, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hLe : share ≤ s.userCollShare user := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hG; omega
      have hSub := sum_upd_sub s.userCollShare user share hLe; exact ⟨by dsimp; omega, hBorrow, hMcr⟩
  | borrow user amount =>
      simp only [stepBorrow] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userBorrowPart user
        (rebaseAddPart s.totalBorrowElastic s.totalBorrowBase (amount + (amount * s.borrowOpeningFee) / BORROW_FEE_PREC))
      exact ⟨hColl, by dsimp only at hAdd ⊢; omega, hMcr⟩
  | repay to part =>
      simp only [stepBorrow] at hStep
      rcases ite_err_eq_ok hStep with ⟨hG, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hLe : part ≤ s.userBorrowPart to := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hG; omega
      have hSub := sum_upd_sub s.userBorrowPart to part hLe; exact ⟨hColl, by dsimp; omega, hMcr⟩
  | accrue interestPerSec elapsed =>
      simp only [stepBorrow] at hStep
      by_cases hZ : (elapsed == 0 || s.totalBorrowBase == 0) = true
      · simp only [hZ, ite_true] at hStep; injection hStep with hEq; subst hEq; exact ⟨hColl, hBorrow, hMcr⟩
      · simp only [hZ, Bool.false_eq_true, ite_false] at hStep; injection hStep with hEq; subst hEq; exact ⟨hColl, hBorrow, hMcr⟩

theorem stepLiquidate_preserves_inv (s : AbraWorld) (act : LiquidateAction) (s' : AbraWorld)
    (hInv : AbraGlobalInv s) (hStep : stepLiquidate s act = .ok s') : AbraGlobalInv s' := by
  rcases hInv with ⟨hColl, hBorrow, hMcr⟩
  cases act with
  | updateExchangeRate newRate =>
      simp only [stepLiquidate] at hStep; injection hStep with hEq; subst hEq; exact ⟨hColl, hBorrow, hMcr⟩
  | liquidate user maxBorrowPart =>
      simp only [stepLiquidate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hCG, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hLeC : liqCollShare (toElasticFloor s.totalBorrowElastic s.totalBorrowBase
          (if maxBorrowPart > s.userBorrowPart user then s.userBorrowPart user else maxBorrowPart))
          s.liqMultiplier s.exchangeRate ≤ s.userCollShare user := by omega
      have hLeB : (if maxBorrowPart > s.userBorrowPart user then s.userBorrowPart user else maxBorrowPart) ≤ s.userBorrowPart user := by
        split <;> omega
      have hSubC := sum_upd_sub s.userCollShare user _ hLeC; have hSubB := sum_upd_sub s.userBorrowPart user _ hLeB
      exact ⟨by dsimp only at hSubC ⊢; omega, by dsimp only at hSubB ⊢; omega, hMcr⟩
  | cookCall callee =>
      simp only [stepLiquidate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hColl, hBorrow, hMcr⟩

/-- **Cauldron Borrow & Collateral Share Conservation Theorem** (`CauldronV4.sol:82-87`). -/
theorem abracadabra_solvency_inductive (init : AbraWorld → Prop)
    (hInit : ∀ s, init s → AbraGlobalInv s) :
    ∀ s, Reachable (abraSystem init) s → AbraGlobalInv s :=
  compose2_inductive_invariant init AbraGlobalInv stepBorrow stepLiquidate
    hInit stepBorrow_preserves_inv stepLiquidate_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Collateral Crash Unbacked Bad-Debt Seam) -/

def witnessAbraState : AbraWorld := {
  totalCollateralShare := 110 * WAD, totalBorrowElastic := 100 * WAD, totalBorrowBase := 100 * WAD
  userCollShare := fun a => if a == .alice then 110 * WAD else 0
  userBorrowPart := fun a => if a == .alice then 100 * WAD else 0
  exchangeRate := 2 * WAD, mcrBps := 8000, liqMultiplier := 110000, borrowOpeningFee := 500
  blacklistedCallee := fun a => a == addr 0xBE470, collToken := specCollateral }

theorem witnessAbraState_valid : AbraGlobalInv witnessAbraState := ⟨by decide, by decide, by decide⟩

/-- **Counterexample — Collateral Crash Unbacked Bad-Debt Seam** (`CauldronV4.sol:578-594`):
    1. Full liquidation (`maxBorrowPart = 100 WAD`) reverts on collateral underflow (`CauldronV4.sol:593`).
    2. Partial liquidation (`maxBorrowPart = 50 WAD`) seizes all `110 WAD` collateral, preserving
       `AbraGlobalInv` while leaving permanent unbacked bad debt (`userCollShare = 0 ∧ userBorrowPart > 0`). -/
theorem counterexample_abracadabra_bad_debt_seam :
    stepLiquidate witnessAbraState (.liquidate .alice (100 * WAD)) =
      .error (.Revert "Cauldron: collateral underflow") ∧
    ∃ s1,
      stepLiquidate witnessAbraState (.liquidate .alice (50 * WAD)) = .ok s1 ∧
      AbraGlobalInv s1 ∧ s1.userCollShare .alice = 0 ∧ s1.userBorrowPart .alice > 0 := by
  have hIns : isSolventCheck (110 * WAD) (100 * WAD) (100 * WAD) (100 * WAD) (2 * WAD) 8000 = false := by decide
  have hElFull : toElasticFloor (100 * WAD) (100 * WAD) (100 * WAD) = 100 * WAD := by decide
  have hCollFull : liqCollShare (100 * WAD) 110000 (2 * WAD) = 220 * WAD := by decide
  have hElHalf : toElasticFloor (100 * WAD) (100 * WAD) (50 * WAD) = 50 * WAD := by decide
  have hCollHalf : liqCollShare (50 * WAD) 110000 (2 * WAD) = 110 * WAD := by decide
  constructor
  · simp only [stepLiquidate, witnessAbraState, beq_self_eq_true, ↓reduceIte, hIns, hElFull, hCollFull,
               show ¬(100 * WAD > 100 * WAD) by decide, show (100 * WAD == 0) = false by decide,
               show 220 * WAD > 110 * WAD by decide, Bool.false_eq_true]
  · let s1 : AbraWorld := { witnessAbraState with
      totalCollateralShare := 0, totalBorrowElastic := 50 * WAD, totalBorrowBase := 50 * WAD
      userCollShare := updNat witnessAbraState.userCollShare .alice 0
      userBorrowPart := updNat witnessAbraState.userBorrowPart .alice (50 * WAD) }
    refine ⟨s1, ?_, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩
    simp only [stepLiquidate, witnessAbraState, s1, beq_self_eq_true, ↓reduceIte, hIns, hElHalf, hCollHalf,
               show (50 * WAD == 0) = false by decide, show ¬(110 * WAD > 110 * WAD) by decide,
               show ¬(50 * WAD > 100 * WAD) by decide, show 110 * WAD - 110 * WAD = 0 by decide,
               show 100 * WAD - 50 * WAD = 50 * WAD by decide, Bool.false_eq_true, Bool.or_self, decide_false]

end Evm.Protocols.Abracadabra
