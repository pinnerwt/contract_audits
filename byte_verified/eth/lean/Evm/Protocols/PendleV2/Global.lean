/-
  Evm/Protocols/PendleV2/Global.lean — Formal Verification of Pendle V2 Yield Tokenization

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next20/pendle-v2/contracts/core/`):
    - `YieldContracts/PendleYieldToken.sol` (L40-63, 90-140, 243-254, 301-377, 403-413)
    - `YieldContracts/InterestManagerYT.sol` (L63-80), `StandardizedYield/SYUtils.sol` (L4-21)
    - `libraries/MiniHelpers.sol` (L4-15), `Market/PendleMarketV7.sol` (L47-67, 172-246, 354-360)

  Composes raw subsystems (`stepPY` + `stepRate`) via `Evm.Runtime.compose2_inductive_invariant`.
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.PendleV2

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive PendleAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def PendleAccount.toAddr : PendleAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def ONE : Nat := 10 ^ 18  -- `SYUtils.sol:5`

/-- Global Pendle V2 Yield-Tokenization state (`PendleYieldToken` + underlying SY rate). -/
structure PendleWorld where
  syBacking      : Nat
  ptSupply       : Nat
  ytSupply       : Nat
  pyIndexStored  : Nat
  syExchangeRate : Nat
  expiry         : Nat
  blockTimestamp : Nat
  syToken        : TokenSpec
  ptBal          : PendleAccount → Nat
  ytBal          : PendleAccount → Nat
  syBal          : PendleAccount → Nat

def sumBal (f : PendleAccount → Nat) : Nat := f .alice + f .bob + f .attacker + f .treasury
def updBal (f : PendleAccount → Nat) (a : PendleAccount) (v : Nat) : PendleAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Math (`SYUtils.sol:7-17`, `MiniHelpers.sol:5-7`, `PendleYieldToken.sol:403-413`) -/

def isExpired (s : PendleWorld) : Bool := decide (s.expiry ≤ s.blockTimestamp)

/-- Monotonic max-ratchet (`PendleYieldToken.sol:406`): `max(SY.exchangeRate(), _pyIndexStored)`. -/
def pyIndexCurrentVal (s : PendleWorld) : Nat := max s.syExchangeRate s.pyIndexStored

/-- `SYUtils.syToAsset` (`SYUtils.sol:7-9`) & `SYUtils.assetToSy` (`SYUtils.sol:15-17`). -/
def syToAsset (index syAmount : Nat) : Nat := (syAmount * index) / ONE
def assetToSy (index assetAmount : Nat) : Nat := (assetAmount * ONE) / index

/-- `InterestManagerYT._distributeInterestPrivate` (`InterestManagerYT.sol:68, 76`). -/
def ytInterestFor (principal prevIndex curIndex : Nat) : Nat :=
  if curIndex ≤ prevIndex then 0
  else (principal * (curIndex - prevIndex) * ONE) / (prevIndex * curIndex)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive PYAction where
  | mintPY   (caller : PendleAccount) (syAmount : Nat)
  | redeemPY (caller : PendleAccount) (pyAmount : Nat)
  deriving DecidableEq, Repr

inductive RateAction where
  | updateSyRate (newRate : Nat)
  | advanceTime  (dt : Nat)
  deriving DecidableEq, Repr

/-- Raw `mintPY` / `redeemPY` transitions (`PendleYieldToken.sol:90-140, 301-363`). -/
def stepPY (s : PendleWorld) (act : PYAction) : RuntimeResult PendleWorld :=
  match act with
  | .mintPY caller syAmount => -- `PendleYieldToken.sol:90-105, 301-317, 348-351, 374-377`
      if isExpired s then .error (.Revert "YCExpired")
      else if syAmount == 0 then .error (.Revert "YCNoFloatingSy")
      else if syAmount > s.syBal caller then .error .InsufficientBalance
      else
        let idx := pyIndexCurrentVal s
        let pyOut := syToAsset idx syAmount
        .ok { s with
          syBacking := s.syBacking + syAmount, ptSupply := s.ptSupply + pyOut
          ytSupply := s.ytSupply + pyOut, pyIndexStored := idx
          ptBal := updBal s.ptBal caller (s.ptBal caller + pyOut)
          ytBal := updBal s.ytBal caller (s.ytBal caller + pyOut)
          syBal := updBal s.syBal caller (s.syBal caller - syAmount) }
  | .redeemPY caller pyAmount => -- `PendleYieldToken.sol:131-140, 323-363`
      if pyAmount == 0 then .error (.Revert "YCNothingToRedeem")
      else if pyAmount > s.ptBal caller then .error .InsufficientBalance
      else if !isExpired s && pyAmount > s.ytBal caller then .error .InsufficientBalance
      else
        let idx := pyIndexCurrentVal s
        let syOut := assetToSy idx pyAmount
        if syOut > s.syBacking then .error .InsufficientBalance
        else
          let newYtSupply := if isExpired s then s.ytSupply else s.ytSupply - pyAmount
          let newYtBal := if isExpired s then s.ytBal else updBal s.ytBal caller (s.ytBal caller - pyAmount)
          .ok { s with
            syBacking := s.syBacking - syOut, ptSupply := s.ptSupply - pyAmount
            ytSupply := newYtSupply, pyIndexStored := idx
            ptBal := updBal s.ptBal caller (s.ptBal caller - pyAmount)
            ytBal := newYtBal, syBal := updBal s.syBal caller (s.syBal caller + syOut) }

/-- Raw external SY exchange-rate and block-timestamp transitions. -/
def stepRate (s : PendleWorld) (act : RateAction) : RuntimeResult PendleWorld :=
  match act with
  | .updateSyRate newRate =>
      if newRate == 0 then .error (.Revert "SY_ZERO_RATE")
      else .ok { s with syExchangeRate := newRate }
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-! ### Global Invariant & Wrapper-Free Composition -/

def PendleGlobalInv (s : PendleWorld) : Prop :=
  s.pyIndexStored > 0 ∧ s.syExchangeRate > 0 ∧
  (s.blockTimestamp < s.expiry → s.ptSupply = s.ytSupply) ∧
  s.syBacking * s.pyIndexStored ≥ s.ptSupply * ONE ∧
  sumBal s.ptBal = s.ptSupply ∧ sumBal s.ytBal = s.ytSupply

def pendleSystem (init : PendleWorld → Prop) : EvmSystem PendleWorld (Action2 PYAction RateAction) :=
  compose2 init stepPY stepRate

private theorem sum_upd_add (f : PendleAccount → Nat) (a : PendleAccount) (d : Nat) :
    sumBal (updBal f a (f a + d)) = sumBal f + d := by
  cases a <;> simp [sumBal, updBal] <;> omega

private theorem sum_upd_sub (f : PendleAccount → Nat) (a : PendleAccount) (d : Nat) (h : d ≤ f a) :
    sumBal (updBal f a (f a - d)) + d = sumBal f := by
  cases a <;> simp [sumBal, updBal] <;> omega

private theorem bal_le_sum (f : PendleAccount → Nat) (a : PendleAccount) : f a ≤ sumBal f := by
  cases a <;> simp [sumBal] <;> omega

theorem stepPY_preserves_inv (s : PendleWorld) (act : PYAction) (s' : PendleWorld)
    (hInv : PendleGlobalInv s) (hStep : stepPY s act = .ok s') : PendleGlobalInv s' := by
  rcases hInv with ⟨hIdxPos, hRatePos, hParity, hBack, hPtSum, hYtSum⟩
  cases act with
  | mintPY caller syAmount =>
      simp only [stepPY] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [PendleGlobalInv]
      have hIdxGe : s.pyIndexStored ≤ pyIndexCurrentVal s := Nat.le_max_right _ _
      have hBackGe := Nat.mul_le_mul_left s.syBacking hIdxGe
      have hDivMul : syToAsset (pyIndexCurrentVal s) syAmount * ONE ≤ syAmount * pyIndexCurrentVal s :=
        Nat.div_mul_le_self (syAmount * pyIndexCurrentVal s) ONE
      have hBack' : (s.syBacking + syAmount) * pyIndexCurrentVal s ≥
          (s.ptSupply + syToAsset (pyIndexCurrentVal s) syAmount) * ONE := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      have hPtSum' := sum_upd_add s.ptBal caller (syToAsset (pyIndexCurrentVal s) syAmount)
      have hYtSum' := sum_upd_add s.ytBal caller (syToAsset (pyIndexCurrentVal s) syAmount)
      exact ⟨by omega, hRatePos, fun hLt => by have := hParity hLt; omega, hBack',
        by omega, by omega⟩
  | redeemPY caller pyAmount =>
      simp only [stepPY] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPtBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hYtGuard, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [PendleGlobalInv]
      have hIdxGe : s.pyIndexStored ≤ pyIndexCurrentVal s := Nat.le_max_right _ _
      have hBackGe := Nat.mul_le_mul_left s.syBacking hIdxGe
      have hSyOutLe : assetToSy (pyIndexCurrentVal s) pyAmount * pyIndexCurrentVal s ≤ pyAmount * ONE :=
        Nat.div_mul_le_self (pyAmount * ONE) (pyIndexCurrentVal s)
      have hPtLeSup : pyAmount ≤ s.ptSupply := by have := bal_le_sum s.ptBal caller; omega
      have hBack' : (s.syBacking - assetToSy (pyIndexCurrentVal s) pyAmount) * pyIndexCurrentVal s ≥
          (s.ptSupply - pyAmount) * ONE := by rw [Nat.sub_mul, Nat.sub_mul]; omega
      have hPtSub := sum_upd_sub s.ptBal caller pyAmount (by omega)
      refine ⟨by omega, hRatePos, ?_, hBack', by omega, ?_⟩
      · intro hLt
        have hExpF : isExpired s = false := by simp [isExpired]; omega
        have hPar := hParity hLt; simp only [hExpF, Bool.false_eq_true, ↓reduceIte]; omega
      · by_cases hExp : isExpired s = true
        · simp only [hExp, ↓reduceIte]; exact hYtSum
        · have hExpF : isExpired s = false := Bool.eq_false_iff.mpr hExp
          have hYtLe : pyAmount ≤ s.ytBal caller := by simp [hExpF] at hYtGuard; omega
          have hYtSub := sum_upd_sub s.ytBal caller pyAmount hYtLe
          have hYtLeSup : pyAmount ≤ s.ytSupply := by have := bal_le_sum s.ytBal caller; omega
          simp only [hExpF, Bool.false_eq_true, ↓reduceIte]; omega

theorem stepRate_preserves_inv (s : PendleWorld) (act : RateAction) (s' : PendleWorld)
    (hInv : PendleGlobalInv s) (hStep : stepRate s act = .ok s') : PendleGlobalInv s' := by
  rcases hInv with ⟨hIdxPos, hRatePos, hParity, hBack, hPtSum, hYtSum⟩
  cases act with
  | updateSyRate newRate =>
      simp only [stepRate] at hStep; rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩
      injection hStep with hEq; subst hEq; simp only [PendleGlobalInv]
      exact ⟨hIdxPos, by simp at hNe; omega, hParity, hBack, hPtSum, hYtSum⟩
  | advanceTime dt =>
      simp only [stepRate] at hStep; injection hStep with hEq; subst hEq; simp only [PendleGlobalInv]
      exact ⟨hIdxPos, hRatePos, fun hLt => hParity (by omega), hBack, hPtSum, hYtSum⟩

/-- **Inductive PT/YT Supply Parity & SY Backing Conservation Theorem**:
    Pre-expiry `ptSupply = ytSupply`, `syBacking * pyIndexStored ≥ ptSupply * ONE`, and whenever
    `syExchangeRate ≥ pyIndexStored`, `syBacking * syExchangeRate ≥ ptSupply * ONE` (and `≥ ptSupply`). -/
theorem pendle_py_parity_inductive (init : PendleWorld → Prop)
    (hInit : ∀ s, init s → PendleGlobalInv s) :
    ∀ s, Reachable (pendleSystem init) s →
      PendleGlobalInv s ∧
      (s.syExchangeRate ≥ s.pyIndexStored →
        s.syBacking * s.syExchangeRate ≥ s.ptSupply * ONE ∧
        s.syBacking * s.syExchangeRate ≥ s.ptSupply) := by
  intro s hReach
  have hInv := compose2_inductive_invariant init PendleGlobalInv stepPY stepRate
    hInit stepPY_preserves_inv stepRate_preserves_inv s hReach
  refine ⟨hInv, fun hRateGe => ?_⟩
  have h1 := Nat.mul_le_mul_left s.syBacking hRateGe
  have h2 : s.ptSupply ≤ s.ptSupply * ONE := Nat.le_mul_of_pos_right _ (by decide)
  exact ⟨by have := hInv.2.2.2.1; omega, by have := hInv.2.2.2.1; omega⟩

/-! ### Machine-Checked Counterexample: Monotonic `pyIndex` Ratchet on Underlying LST Slashing -/

def witnessPendleInit : PendleWorld := {
  syBacking := 100 * ONE, ptSupply := 120 * ONE, ytSupply := 120 * ONE
  pyIndexStored := 12 * 10 ^ 17, syExchangeRate := 12 * 10 ^ 17
  expiry := 1000, blockTimestamp := 100, syToken := specWstEth
  ptBal := fun a => if a == .alice then 120 * ONE else 0
  ytBal := fun a => if a == .alice then 120 * ONE else 0, syBal := fun _ => 0 }

theorem witnessPendleInit_valid : PendleGlobalInv witnessPendleInit :=
  ⟨by decide, by decide, fun _ => rfl, by decide, by decide, by decide⟩

/-- **Counterexample (`PendleYieldToken.sol:358, 406`, `InterestManagerYT.sol:68, 76`)**:
    On a 25% LST slashing event (`syExchangeRate: 1.20 → 0.90`), `pyIndexCurrent` stays ratcheted
    at `1.20`: YT receives `0` yield, `redeemPY` prices PT at `1 / 1.20` (`100 SY` for `120 PT`),
    and PT redemption value in ETH drops to `90 ETH < 120 ETH` face value. -/
theorem counterexample_pendle_pyindex_ratchet_slashing_shortfall :
    ∃ s1 s2,
      stepRate witnessPendleInit (.updateSyRate (9 * 10 ^ 17)) = .ok s1 ∧
      stepPY s1 (.redeemPY .alice (120 * ONE)) = .ok s2 ∧
      PendleGlobalInv s1 ∧ PendleGlobalInv s2 ∧
      s1.syExchangeRate < s1.pyIndexStored ∧
      pyIndexCurrentVal s1 = witnessPendleInit.pyIndexStored ∧
      ytInterestFor (120 * ONE) witnessPendleInit.pyIndexStored (pyIndexCurrentVal s1) = 0 ∧
      s1.syBacking * s1.syExchangeRate < s1.ptSupply * ONE ∧
      syToAsset s1.syExchangeRate (assetToSy (pyIndexCurrentVal s1) (120 * ONE)) < 120 * ONE := by
  let s1 : PendleWorld := { witnessPendleInit with syExchangeRate := 9 * 10 ^ 17 }
  have h1 : stepRate witnessPendleInit (.updateSyRate (9 * 10 ^ 17)) = .ok s1 := by simp [stepRate, s1]
  have hInv1 := stepRate_preserves_inv witnessPendleInit _ s1 witnessPendleInit_valid h1
  let s2 : PendleWorld := { s1 with
    syBacking := s1.syBacking - assetToSy (pyIndexCurrentVal s1) (120 * ONE)
    ptSupply := s1.ptSupply - 120 * ONE, ytSupply := s1.ytSupply - 120 * ONE
    pyIndexStored := pyIndexCurrentVal s1
    ptBal := updBal s1.ptBal .alice (s1.ptBal .alice - 120 * ONE)
    ytBal := updBal s1.ytBal .alice (s1.ytBal .alice - 120 * ONE)
    syBal := updBal s1.syBal .alice (s1.syBal .alice + assetToSy (pyIndexCurrentVal s1) (120 * ONE)) }
  have h2 : stepPY s1 (.redeemPY .alice (120 * ONE)) = .ok s2 := by
    simp [stepPY, s1, s2, witnessPendleInit, isExpired, pyIndexCurrentVal, assetToSy, ONE]
  have hInv2 := stepPY_preserves_inv s1 _ s2 hInv1 h2
  exact ⟨s1, s2, h1, h2, hInv1, hInv2, by decide, by decide, by decide, by decide, by decide⟩

end Evm.Protocols.PendleV2
