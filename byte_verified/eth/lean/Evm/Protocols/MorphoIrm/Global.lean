/-
  Evm/Protocols/MorphoIrm/Global.lean — Formal Verification of Morpho Blue AdaptiveCurveIRM (#162)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/morpho-vaults/src/adaptive-curve-irm/`):
    - `AdaptiveCurveIrm.sol`: `MORPHO` (`:33`), `rateAtTarget` (`:38`), constructor `morpho != address(0)` (`:44-48`),
      `borrowRateView` (`:53-56`), `borrowRate` with `require(msg.sender == MORPHO)` (`:59-72`),
      `_borrowRate` (`:76-130`), `_curve` (`:136-141`), `_newRateAtTarget` (`:145-149`).
    - `libraries/ConstantsLib.sol`: `CURVE_STEEPNESS = 4 ether` (`:10`), `ADJUSTMENT_SPEED = 50 ether / 365 days` (`:16`),
      `TARGET_UTILIZATION = 0.9 ether` (`:20`), `INITIAL_RATE_AT_TARGET = 0.04 ether / 365 days` (`:24`),
      `MIN_RATE_AT_TARGET = 0.001 ether / 365 days` (`:28`), `MAX_RATE_AT_TARGET = 2.0 ether / 365 days` (`:32`).
    - `libraries/ExpLib.sol`: `LN_2_INT` (`:12`), `LN_WEI_INT` (`:15`), `WEXP_UPPER_BOUND` (`:19`), `WEXP_UPPER_VALUE` (`:22`), `wExp` (`:25-48`).
    - `libraries/MathLib.sol`: `WAD_INT` (`:6`), `wMulToZero` (`:14-16`), `wDivToZero` (`:19-21`).
    - `libraries/UtilsLib.sol`: `bound` (`:11-18`). `libraries/ErrorsLib.sol`: `ZERO_ADDRESS` (`:10`), `NOT_MORPHO` (`:13`).
  Composes raw `stepIrm` + `stepMarket` via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.MorphoIrm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
@[inline] def updNat {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x == k then v else m x
abbrev WAD_INT                : Int := 1000000000000000000   -- `MathLib.sol:6`
abbrev YEAR                   : Int := 31536000              -- `365 days`
abbrev CURVE_STEEPNESS        : Int := 4000000000000000000   -- `ConstantsLib.sol:10` (4e18)
abbrev ADJUSTMENT_SPEED       : Int := 1585489599188         -- `50 ether / 365 days` (`ConstantsLib.sol:16`)
abbrev TARGET_UTILIZATION     : Int := 900000000000000000    -- `ConstantsLib.sol:20` (0.9e18)
abbrev INITIAL_RATE_AT_TARGET : Int := 1268391679            -- `0.04 ether / 365 days` (`ConstantsLib.sol:24`)
abbrev MIN_RATE_AT_TARGET     : Int := 31709791              -- `0.001 ether / 365 days` (`ConstantsLib.sol:28`)
abbrev MAX_RATE_AT_TARGET     : Int := 63419583967           -- `2.0 ether / 365 days` (`ConstantsLib.sol:32`)
abbrev LN_2_INT               : Int := 693147180559945309    -- `ExpLib.sol:12`
abbrev LN_WEI_INT             : Int := -41446531673892822312 -- `ExpLib.sol:15`
abbrev WEXP_UPPER_BOUND       : Int := 93859467695000404319  -- `ExpLib.sol:19`
abbrev WEXP_UPPER_VALUE       : Int := 57716089161558943949701069502944508345128422502756744429568 -- `ExpLib.sol:22`
@[inline] def wMulToZero (x y : Int) : Int := Int.tdiv (x * y) WAD_INT -- `MathLib.sol:14-16`
@[inline] def wDivToZero (x y : Int) : Int := Int.tdiv (x * WAD_INT) y -- `MathLib.sol:19-21`
@[inline] def bound (x low high : Int) : Int := let z := if high < x then high else x; if z < low then low else z
/-- `ExpLib.wExp` (`ExpLib.sol:25-48`): 2nd-order Taylor approximation of `exp(x)` in WAD. -/
def wExp (x : Int) : Int :=
  if x < LN_WEI_INT then 0 else if x ≥ WEXP_UPPER_BOUND then WEXP_UPPER_VALUE
  else
    let adj := if x < 0 then -(Int.tdiv LN_2_INT 2) else Int.tdiv LN_2_INT 2
    let q := Int.tdiv (x + adj) LN_2_INT; let r := x - q * LN_2_INT
    let expR := WAD_INT + r + Int.tdiv (Int.tdiv (r * r) WAD_INT) 2
    if q ≥ 0 then expR * (2 ^ q.toNat) else Int.tdiv expR (2 ^ (-q).toNat)
/-- `AdaptiveCurveIrm._curve` (`:136-141`) & `_newRateAtTarget` (`:145-149`). -/
def curve (rateAtTarget err : Int) : Int :=
  let coeff := if err < 0 then WAD_INT - wDivToZero WAD_INT CURVE_STEEPNESS else CURVE_STEEPNESS - WAD_INT
  wMulToZero (wMulToZero coeff err + WAD_INT) rateAtTarget
def newRateAtTarget (startRateAtTarget linearAdaptation : Int) : Int :=
  bound (wMulToZero startRateAtTarget (wExp linearAdaptation)) MIN_RATE_AT_TARGET MAX_RATE_AT_TARGET
/-- `AdaptiveCurveIrm._borrowRate` (`AdaptiveCurveIrm.sol:76-130`): returns `(avgRate, endRateAtTarget)`. -/
def computeBorrowRate (startRateAtTarget : Int) (totalBorrow totalSupply lastUpd ts : Nat) : Int × Int :=
  let util : Int := if totalSupply > 0 then Int.tdiv ((totalBorrow : Int) * WAD_INT) (totalSupply : Int) else 0
  let norm : Int := if util > TARGET_UTILIZATION then WAD_INT - TARGET_UTILIZATION else TARGET_UTILIZATION
  let err : Int := wDivToZero (util - TARGET_UTILIZATION) norm
  if startRateAtTarget == 0 then (curve INITIAL_RATE_AT_TARGET err, INITIAL_RATE_AT_TARGET)
  else
    let lin := wMulToZero ADJUSTMENT_SPEED err * ((ts - lastUpd : Nat) : Int)
    if lin == 0 then (curve startRateAtTarget err, startRateAtTarget)
    else
      let endR := newRateAtTarget startRateAtTarget lin
      let midR := newRateAtTarget startRateAtTarget (Int.tdiv lin 2)
      (curve (Int.tdiv (startRateAtTarget + endR + 2 * midR) 4) err, endR)
/-- Multi-market adversarial state of `AdaptiveCurveIrm` + Morpho Blue market accounting. -/
structure MorphoIrmWorld where
  morpho            : Address   -- `AdaptiveCurveIrm.MORPHO` immutable (`:33`)
  rateAtTarget      : Nat → Int -- `mapping(Id => int256) public rateAtTarget` (`:38`)
  totalSupplyAssets : Nat → Nat -- `Market.totalSupplyAssets` (`:79`)
  totalBorrowAssets : Nat → Nat -- `Market.totalBorrowAssets` (`:79`)
  lastUpdate        : Nat → Nat -- `Market.lastUpdate` (`:101`)
  lastAvgRate       : Nat → Int -- Last returned `avgRate` per market (`:71`)
  timestamp         : Nat       -- Current `block.timestamp` (`:101`)
def borrowRateView (s : MorphoIrmWorld) (m : Nat) : Int :=
  (computeBorrowRate (s.rateAtTarget m) (s.totalBorrowAssets m) (s.totalSupplyAssets m) (s.lastUpdate m) s.timestamp).1
inductive IrmAction where | borrowRate (caller : Address) (marketId : Nat) deriving DecidableEq, Repr
inductive MarketAction where
  | supply (marketId : Nat) (amount : Nat) | borrow (marketId : Nat) (amount : Nat)
  | repay  (marketId : Nat) (amount : Nat) | withdraw (marketId : Nat) (amount : Nat) | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: raw `AdaptiveCurveIrm.borrowRate` (`AdaptiveCurveIrm.sol:59-72`). -/
def stepIrm (s : MorphoIrmWorld) (act : IrmAction) : RuntimeResult MorphoIrmWorld :=
  match act with
  | .borrowRate caller m =>
      if caller != s.morpho then .error (.Revert "not Morpho")
      else if s.timestamp < s.lastUpdate m then .error (.Revert "timestamp underflow")
      else
        let (avgRate, endRate) := computeBorrowRate (s.rateAtTarget m) (s.totalBorrowAssets m) (s.totalSupplyAssets m) (s.lastUpdate m) s.timestamp
        .ok { s with rateAtTarget := updNat s.rateAtTarget m endRate, lastAvgRate := updNat s.lastAvgRate m avgRate, lastUpdate := updNat s.lastUpdate m s.timestamp }

/-- Subsystem B: raw Morpho Blue market utilization & timestamp evolution. -/
def stepMarket (s : MorphoIrmWorld) (act : MarketAction) : RuntimeResult MorphoIrmWorld :=
  match act with
  | .supply m amt => .ok { s with totalSupplyAssets := updNat s.totalSupplyAssets m (s.totalSupplyAssets m + amt) }
  | .borrow m amt =>
      if s.totalBorrowAssets m + amt > s.totalSupplyAssets m then .error (.Revert "insufficient liquidity")
      else .ok { s with totalBorrowAssets := updNat s.totalBorrowAssets m (s.totalBorrowAssets m + amt) }
  | .repay m amt =>
      if amt > s.totalBorrowAssets m then .error (.Revert "repay underflow")
      else .ok { s with totalBorrowAssets := updNat s.totalBorrowAssets m (s.totalBorrowAssets m - amt) }
  | .withdraw m amt =>
      if amt > s.totalSupplyAssets m then .error (.Revert "withdraw underflow")
      else if s.totalBorrowAssets m > s.totalSupplyAssets m - amt then .error (.Revert "insufficient liquidity")
      else .ok { s with totalSupplyAssets := updNat s.totalSupplyAssets m (s.totalSupplyAssets m - amt) }
  | .advanceTime dt => .ok { s with timestamp := s.timestamp + dt }

/-- Global invariant: `MORPHO != 0`, `rateAtTarget ∈ {0} ∪ [MIN_RATE_AT_TARGET, MAX_RATE_AT_TARGET]`,
    `totalBorrowAssets ≤ totalSupplyAssets`, `lastUpdate ≤ timestamp`, `lastAvgRate ∈ [0, 4 * MAX_RATE_AT_TARGET]`,
    and strict `MORPHO`-only state mutation guard. -/
def MorphoIrmGlobalInv (s : MorphoIrmWorld) : Prop :=
  s.morpho ≠ addr 0 ∧
  (∀ m, s.rateAtTarget m = 0 ∨ (MIN_RATE_AT_TARGET ≤ s.rateAtTarget m ∧ s.rateAtTarget m ≤ MAX_RATE_AT_TARGET)) ∧
  (∀ m, s.totalBorrowAssets m ≤ s.totalSupplyAssets m) ∧ (∀ m, s.lastUpdate m ≤ s.timestamp) ∧
  (∀ m, 0 ≤ s.lastAvgRate m ∧ s.lastAvgRate m ≤ 4 * MAX_RATE_AT_TARGET) ∧
  (∀ caller m s', caller ≠ s.morpho → stepIrm s (.borrowRate caller m) ≠ .ok s')

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h
theorem morpho_only_guard (s : MorphoIrmWorld) :
    ∀ caller m s', caller ≠ s.morpho → stepIrm s (.borrowRate caller m) ≠ .ok s' := by
  intro caller m s' hNe hOk; simp only [stepIrm] at hOk; rcases ite_err_eq_ok hOk with ⟨hEq, _⟩; exact hNe (by simpa using hEq)
private theorem bound_mem (x low high : Int) (hLH : low ≤ high) : low ≤ bound x low high ∧ bound x low high ≤ high := by
  unfold bound; dsimp only; split <;> split <;> omega

private theorem tdiv_nonneg_le {a b k : Int} (ha0 : 0 ≤ a) (hb : 0 < b) (hab : a ≤ k * b) : 0 ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ k := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha0]; exact ⟨Int.ediv_nonneg ha0 (by omega), Int.ediv_le_of_le_mul hb hab⟩

private theorem tdiv_neg_ge {a b k : Int} (ha : a ≤ 0) (hb : 0 < b) (hab : -(k * b) ≤ a) : -k ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ 0 := by
  have hpos := tdiv_nonneg_le (a := -a) (b := b) (k := k) (by omega) hb (by omega)
  have hneg : Int.tdiv (-a) b = -Int.tdiv a b := Int.neg_tdiv a b; omega

private theorem curve_bounds (r err : Int) (hr0 : 0 ≤ r) (hrMax : r ≤ MAX_RATE_AT_TARGET)
    (heLo : -WAD_INT ≤ err) (heHi : err ≤ WAD_INT) : 0 ≤ curve r err ∧ curve r err ≤ 4 * MAX_RATE_AT_TARGET := by
  unfold curve wMulToZero wDivToZero
  by_cases hNeg : err < 0
  · simp only [hNeg, ↓reduceIte]
    have hC : WAD_INT - Int.tdiv (WAD_INT * WAD_INT) CURVE_STEEPNESS = 750000000000000000 := by decide
    have hW0 : 750000000000000000 ≤ WAD_INT := by decide
    have hW1 : WAD_INT * MAX_RATE_AT_TARGET ≤ 4 * MAX_RATE_AT_TARGET * WAD_INT := by decide
    rw [hC]
    have hT := tdiv_neg_ge (a := 750000000000000000 * err) (b := WAD_INT) (k := 750000000000000000)
      (Int.mul_nonpos_of_nonneg_of_nonpos (by decide) (by omega)) (by decide)
      (by have := Int.mul_le_mul_of_nonneg_left heLo (by decide : (0 : Int) ≤ 750000000000000000); omega)
    have hM := Int.mul_le_mul_of_nonneg_right (show Int.tdiv (750000000000000000 * err) WAD_INT + WAD_INT ≤ WAD_INT by omega) hr0
    have hM2 := Int.mul_le_mul_of_nonneg_left hrMax (by decide : (0 : Int) ≤ WAD_INT)
    exact tdiv_nonneg_le (Int.mul_nonneg (by omega) hr0) (by decide) (by omega)
  · simp only [hNeg, ↓reduceIte]
    have hC : CURVE_STEEPNESS - WAD_INT = 3000000000000000000 := by decide
    have hW4 : 3000000000000000000 + WAD_INT = 4 * WAD_INT := by decide
    have hEq : 4 * WAD_INT * MAX_RATE_AT_TARGET = 4 * MAX_RATE_AT_TARGET * WAD_INT := by decide
    rw [hC]
    have hT := tdiv_nonneg_le (a := 3000000000000000000 * err) (b := WAD_INT) (k := 3000000000000000000)
      (Int.mul_nonneg (by decide) (by omega)) (by decide) (Int.mul_le_mul_of_nonneg_left heHi (by decide))
    have hM := Int.mul_le_mul_of_nonneg_right (show Int.tdiv (3000000000000000000 * err) WAD_INT + WAD_INT ≤ 4 * WAD_INT by omega) hr0
    have hM2 := Int.mul_le_mul_of_nonneg_left hrMax (by decide : (0 : Int) ≤ 4 * WAD_INT)
    exact tdiv_nonneg_le (Int.mul_nonneg (by omega) hr0) (by decide) (by omega)

theorem computeBorrowRate_bounds (startRate : Int) (b sup lu ts : Nat)
    (hStart : startRate = 0 ∨ (MIN_RATE_AT_TARGET ≤ startRate ∧ startRate ≤ MAX_RATE_AT_TARGET)) (hBS : b ≤ sup) :
    let res := computeBorrowRate startRate b sup lu ts
    (0 ≤ res.1 ∧ res.1 ≤ 4 * MAX_RATE_AT_TARGET) ∧ (MIN_RATE_AT_TARGET ≤ res.2 ∧ res.2 ≤ MAX_RATE_AT_TARGET) := by
  unfold computeBorrowRate; dsimp only
  have hUtil : 0 ≤ (if sup > 0 then Int.tdiv ((b : Int) * WAD_INT) (sup : Int) else 0) ∧
      (if sup > 0 then Int.tdiv ((b : Int) * WAD_INT) (sup : Int) else 0) ≤ WAD_INT := by
    split
    · rename_i hSup
      have h1 : (b : Int) * WAD_INT ≤ (sup : Int) * WAD_INT := Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
      exact tdiv_nonneg_le (a := (b : Int) * WAD_INT) (b := (sup : Int)) (k := WAD_INT)
        (Int.mul_nonneg (by omega) (by decide)) (by omega) (by rw [Int.mul_comm WAD_INT (sup : Int)]; exact h1)
    · exact ⟨by omega, by decide⟩
  generalize hUdef : (if sup > 0 then Int.tdiv ((b : Int) * WAD_INT) (sup : Int) else 0) = u at hUtil ⊢
  have hErr : -WAD_INT ≤ wDivToZero (u - TARGET_UTILIZATION) (if u > TARGET_UTILIZATION then WAD_INT - TARGET_UTILIZATION else TARGET_UTILIZATION) ∧
      wDivToZero (u - TARGET_UTILIZATION) (if u > TARGET_UTILIZATION then WAD_INT - TARGET_UTILIZATION else TARGET_UTILIZATION) ≤ WAD_INT := by
    unfold wDivToZero
    by_cases hU : u > TARGET_UTILIZATION
    · simp only [hU, ↓reduceIte]
      have h1 := Int.mul_le_mul_of_nonneg_right (show u - TARGET_UTILIZATION ≤ WAD_INT - TARGET_UTILIZATION by omega) (by decide : (0 : Int) ≤ WAD_INT)
      have hB := tdiv_nonneg_le (a := (u - TARGET_UTILIZATION) * WAD_INT) (b := WAD_INT - TARGET_UTILIZATION) (k := WAD_INT)
        (Int.mul_nonneg (by omega) (by decide)) (by decide) (by rw [Int.mul_comm WAD_INT (WAD_INT - TARGET_UTILIZATION)]; exact h1); omega
    · simp only [hU, ↓reduceIte]
      have h1 := Int.mul_le_mul_of_nonneg_right (show -TARGET_UTILIZATION ≤ u - TARGET_UTILIZATION by omega) (by decide : (0 : Int) ≤ WAD_INT)
      have hEq : -TARGET_UTILIZATION * WAD_INT = -(WAD_INT * TARGET_UTILIZATION) := by decide
      have hB := tdiv_neg_ge (a := (u - TARGET_UTILIZATION) * WAD_INT) (b := TARGET_UTILIZATION) (k := WAD_INT)
        (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by decide)) (by decide) (by omega); omega
  generalize hEdef : wDivToZero (u - TARGET_UTILIZATION) (if u > TARGET_UTILIZATION then WAD_INT - TARGET_UTILIZATION else TARGET_UTILIZATION) = err at hErr ⊢
  have hMin0 : (0 : Int) ≤ MIN_RATE_AT_TARGET := by decide
  by_cases hZ : (startRate == 0) = true
  · simp only [hZ, ↓reduceIte]; exact ⟨curve_bounds INITIAL_RATE_AT_TARGET err (by decide) (by decide) hErr.1 hErr.2, by decide, by decide⟩
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
    have hSR : MIN_RATE_AT_TARGET ≤ startRate ∧ startRate ≤ MAX_RATE_AT_TARGET := hStart.resolve_left (fun h0 => hZ (by simp [h0]))
    by_cases hLin : (wMulToZero ADJUSTMENT_SPEED err * ((ts - lu : Nat) : Int) == 0) = true
    · simp only [hLin, ↓reduceIte]; exact ⟨curve_bounds startRate err (by omega) hSR.2 hErr.1 hErr.2, hSR⟩
    · simp only [hLin, Bool.false_eq_true, ↓reduceIte]
      have hEnd := bound_mem (wMulToZero startRate (wExp (wMulToZero ADJUSTMENT_SPEED err * ((ts - lu : Nat) : Int)))) MIN_RATE_AT_TARGET MAX_RATE_AT_TARGET (by decide)
      have hMid := bound_mem (wMulToZero startRate (wExp (Int.tdiv (wMulToZero ADJUSTMENT_SPEED err * ((ts - lu : Nat) : Int)) 2))) MIN_RATE_AT_TARGET MAX_RATE_AT_TARGET (by decide)
      have hAvg := tdiv_nonneg_le (a := startRate + newRateAtTarget startRate (wMulToZero ADJUSTMENT_SPEED err * ((ts - lu : Nat) : Int)) +
          2 * newRateAtTarget startRate (Int.tdiv (wMulToZero ADJUSTMENT_SPEED err * ((ts - lu : Nat) : Int)) 2))
        (b := 4) (k := MAX_RATE_AT_TARGET) (by unfold newRateAtTarget; omega) (by decide) (by unfold newRateAtTarget; omega)
      exact ⟨curve_bounds _ err hAvg.1 hAvg.2 hErr.1 hErr.2, hEnd⟩

theorem stepIrm_preserves_inv (s : MorphoIrmWorld) (act : IrmAction) (s' : MorphoIrmWorld)
    (hInv : MorphoIrmGlobalInv s) (hStep : stepIrm s act = .ok s') : MorphoIrmGlobalInv s' := by
  rcases hInv with ⟨hM, hR, hBS, hLU, hAvg, _⟩
  cases act with
  | borrowRate caller m =>
      simp only [stepIrm] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hCB := computeBorrowRate_bounds (s.rateAtTarget m) (s.totalBorrowAssets m) (s.totalSupplyAssets m) (s.lastUpdate m) s.timestamp (hR m) (hBS m)
      exact ⟨hM, fun k => by by_cases hk : k = m <;> simp [updNat, hk]; exact Or.inr hCB.2; exact hR k, hBS,
        fun k => by by_cases hk : k = m <;> simp [updNat, hk]; exact hLU k,
        fun k => by by_cases hk : k = m <;> simp [updNat, hk]; exact hCB.1; exact hAvg k, morpho_only_guard _⟩

theorem stepMarket_preserves_inv (s : MorphoIrmWorld) (act : MarketAction) (s' : MorphoIrmWorld)
    (hInv : MorphoIrmGlobalInv s) (hStep : stepMarket s act = .ok s') : MorphoIrmGlobalInv s' := by
  rcases hInv with ⟨hM, hR, hBS, hLU, hAvg, _⟩
  cases act with
  | supply m amt => simp only [stepMarket] at hStep; injection hStep with hEq; subst hEq; exact ⟨hM, hR, fun k => by by_cases hk : k = m <;> simp [updNat, hk]; have := hBS m; omega; exact hBS k, hLU, hAvg, morpho_only_guard _⟩
  | borrow m amt => simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨hOk, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hM, hR, fun k => by by_cases hk : k = m <;> simp [updNat, hk]; omega; exact hBS k, hLU, hAvg, morpho_only_guard _⟩
  | repay m amt => simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hM, hR, fun k => by by_cases hk : k = m <;> simp [updNat, hk]; have := hBS m; omega; exact hBS k, hLU, hAvg, morpho_only_guard _⟩
  | withdraw m amt => simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hOk, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hM, hR, fun k => by by_cases hk : k = m <;> simp [updNat, hk]; omega; exact hBS k, hLU, hAvg, morpho_only_guard _⟩
  | advanceTime dt => simp only [stepMarket] at hStep; injection hStep with hEq; subst hEq; exact ⟨hM, hR, hBS, fun k => by have := hLU k; dsimp only; omega, hAvg, morpho_only_guard _⟩

/-- **Theorem 1 (Morpho AdaptiveCurveIRM Rate Bounds & MORPHO-Only Auth — Wrapper-Free `compose2`)**. -/
theorem morpho_irm_bounds_and_auth_inductive (init : MorphoIrmWorld → Prop) (hInit : ∀ s, init s → MorphoIrmGlobalInv s) :
    ∀ s, Reachable (compose2 init stepIrm stepMarket) s → MorphoIrmGlobalInv s :=
  compose2_inductive_invariant init MorphoIrmGlobalInv stepIrm stepMarket hInit stepIrm_preserves_inv stepMarket_preserves_inv

def mkIrmInit (morpho : Address) : MorphoIrmWorld :=
  { morpho := morpho, rateAtTarget := fun _ => 0, totalSupplyAssets := fun m => if m == 0 then 1000 else 0,
    totalBorrowAssets := fun m => if m == 0 then 1000 else 0, lastUpdate := fun _ => 1000, lastAvgRate := fun _ => 0, timestamp := 1000 }

/-- **Theorem 2 (Counterexample — Non-MORPHO Revert, Stale `lastUpdate` Jump to `MAX_RATE_AT_TARGET` & 800% APR 4× Steepness Spike)**. -/
theorem counterexample_morpho_irm_max_rate_spike_and_stale_jump :
    ∃ (morpho attacker : Address) (s1 s2 s3 s4 : MorphoIrmWorld),
      let s0 := mkIrmInit morpho
      MorphoIrmGlobalInv s0 ∧ stepIrm s0 (.borrowRate attacker 0) = .error (.Revert "not Morpho") ∧
      stepIrm s0 (.borrowRate morpho 0) = .ok s1 ∧ s1.rateAtTarget 0 = INITIAL_RATE_AT_TARGET ∧
      s1.lastAvgRate 0 = 4 * INITIAL_RATE_AT_TARGET ∧ stepMarket s1 (.advanceTime 2592000) = .ok s2 ∧
      s2.rateAtTarget 0 = INITIAL_RATE_AT_TARGET ∧ borrowRateView s2 0 > MAX_RATE_AT_TARGET ∧
      stepIrm s2 (.borrowRate morpho 0) = .ok s3 ∧ s3.rateAtTarget 0 = MAX_RATE_AT_TARGET ∧
      stepIrm s3 (.borrowRate morpho 0) = .ok s4 ∧ s4.lastAvgRate 0 = 4 * MAX_RATE_AT_TARGET := by
  let morpho := addr 0xBBBBB; let attacker := addr 0xBAD01; let s0 := mkIrmInit morpho
  let r1 := computeBorrowRate 0 1000 1000 1000 1000
  let s1 : MorphoIrmWorld := { s0 with rateAtTarget := updNat s0.rateAtTarget 0 r1.2, lastAvgRate := updNat s0.lastAvgRate 0 r1.1, lastUpdate := updNat s0.lastUpdate 0 1000 }
  let s2 : MorphoIrmWorld := { s1 with timestamp := 2593000 }
  let r3 := computeBorrowRate r1.2 1000 1000 1000 2593000
  let s3 : MorphoIrmWorld := { s2 with rateAtTarget := updNat s2.rateAtTarget 0 r3.2, lastAvgRate := updNat s2.lastAvgRate 0 r3.1, lastUpdate := updNat s2.lastUpdate 0 2593000 }
  let r4 := computeBorrowRate r3.2 1000 1000 2593000 2593000
  let s4 : MorphoIrmWorld := { s3 with rateAtTarget := updNat s3.rateAtTarget 0 r4.2, lastAvgRate := updNat s3.lastAvgRate 0 r4.1, lastUpdate := updNat s3.lastUpdate 0 2593000 }
  refine ⟨morpho, attacker, s1, s2, s3, s4,
    ⟨by decide, fun _ => Or.inl rfl, fun m => by simp [mkIrmInit], fun _ => Nat.le_refl _, fun _ => ⟨by simp [mkIrmInit], by simp [mkIrmInit]; decide⟩, morpho_only_guard _⟩,
    by simp [mkIrmInit, stepIrm, morpho, attacker, addr], by simp [s0, s1, r1, mkIrmInit, stepIrm],
    by simp [s1, r1, updNat]; decide, by simp [s1, r1, updNat]; decide, by simp [s1, s2, s0, mkIrmInit, stepMarket],
    by simp [s2, s1, r1, updNat]; decide, by simp [s2, s1, s0, r1, mkIrmInit, borrowRateView, updNat]; decide,
    by simp [s2, s3, s1, s0, r3, mkIrmInit, stepIrm, updNat], by simp [s3, r3, r1, updNat]; decide,
    by simp [s3, s4, s2, s1, s0, r4, mkIrmInit, stepIrm, updNat], by simp [s4, r4, r3, r1, updNat]; decide⟩
end Evm.Protocols.MorphoIrm
