/-
  Evm/Protocols/PancakeSwapV3/Global.lean — Formal Model & Verification of PancakeSwap V3
  Verbatim Solidity 0.7.6 (`audits/evm-next20/pancake-v3/projects/v3-core/contracts/PancakeV3Pool.sol`):
    - L56-94 (`PROTOCOL_FEE_SP = 65536`, `PROTOCOL_FEE_DENOMINATOR = 10000`, `Slot0`, `ProtocolFees`)
    - L113-125 (`lock`, `onlyFactoryOrFactoryOwner`), L281-309 (`initialize`, default `feeProtocol`)
    - L480-564 (`mint` `'M0'`/`'M1'`, `collect`, `burn`), L617-819 (`swap`, `delta`, `sqrtPriceX96`, `'IIA'`)
    - L822-865 (`flash`, `'F0'`/`'F1'`), L868-900 (`setFeeProtocol` 0 or 1000..4000, `collectProtocol`)
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.PancakeSwapV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

def PROTOCOL_FEE_DENOMINATOR : Nat := 10000   -- `PancakeV3Pool.sol:58`
def MIN_PROTOCOL_FEE         : Nat := 1000    -- `PancakeV3Pool.sol:870` (10%)
def MAX_PROTOCOL_FEE         : Nat := 4000    -- `PancakeV3Pool.sol:870` (40%)
def FEE_PIPS_DENOMINATOR     : Nat := 1000000 -- `PancakeV3Pool.sol:831` (`1e6`)

structure PancakeV3World where
  reserve0      : Nat
  reserve1      : Nat
  protocolFees0 : Nat
  protocolFees1 : Nat
  tokensOwed0   : Nat
  tokensOwed1   : Nat
  feePips       : Nat
  feeProtocol0  : Nat
  feeProtocol1  : Nat
  sqrtPriceX96  : Nat
  liquidity     : Nat
  unlocked      : Bool
  factory       : Address
  factoryOwner  : Address
  token0        : TokenSpec
  token1        : TokenSpec
  deriving DecidableEq, Repr

inductive PoolAction where
  | mint (caller : Address) (amount0 amount1 sent0 sent1 liqDelta : Nat)
  | burn (caller : Address) (amount0 amount1 liqDelta : Nat)
  | collect (caller recipient : Address) (req0 req1 : Nat)
  | swap (caller recipient : Address) (zeroForOne : Bool) (amountIn feeAmt amountOut sentIn newSqrtPrice : Nat)
  | flash (caller recipient : Address) (amount0 amount1 repay0 repay1 : Nat)
  | negativeRebase0 (slashAmt : Nat)
  deriving DecidableEq, Repr

inductive ProtocolFeeAction where
  | setFeeProtocol (caller : Address) (fp0 fp1 : Nat)
  | collectProtocol (caller recipient : Address) (req0 req1 : Nat)
  deriving DecidableEq, Repr

def validFeeProtocol (fp : Nat) : Bool :=
  fp == 0 || (fp >= MIN_PROTOCOL_FEE && fp <= MAX_PROTOCOL_FEE)

def stepPool (s : PancakeV3World) (act : PoolAction) : RuntimeResult PancakeV3World := match act with
  | .mint _ amount0 amount1 sent0 sent1 liqDelta => -- `PancakeV3Pool.sol:480-509`
      if !s.unlocked then .error (.Revert "LOK")
      else if liqDelta == 0 then .error (.Revert "ZeroLiquidity")
      else let actual0 := deliveredAmount s.token0 sent0; let actual1 := deliveredAmount s.token1 sent1
           if actual0 < amount0 then .error (.Revert "M0")
           else if actual1 < amount1 then .error (.Revert "M1")
           else .ok { s with reserve0 := s.reserve0 + actual0, reserve1 := s.reserve1 + actual1, liquidity := s.liquidity + liqDelta }
  | .burn _ amount0 amount1 liqDelta => -- `PancakeV3Pool.sol:539-564`
      if !s.unlocked then .error (.Revert "LOK")
      else if liqDelta > s.liquidity then .error .ArithmeticOverflow
      else if s.protocolFees0 + s.tokensOwed0 + amount0 > s.reserve0 then .error .InsufficientBalance
      else if s.protocolFees1 + s.tokensOwed1 + amount1 > s.reserve1 then .error .InsufficientBalance
      else .ok { s with liquidity := s.liquidity - liqDelta, tokensOwed0 := s.tokensOwed0 + amount0, tokensOwed1 := s.tokensOwed1 + amount1 }
  | .collect _ _ req0 req1 => -- `PancakeV3Pool.sol:512-535`
      if !s.unlocked then .error (.Revert "LOK")
      else let amt0 := min req0 s.tokensOwed0; let amt1 := min req1 s.tokensOwed1
           if amt0 > s.reserve0 || amt1 > s.reserve1 then .error .InsufficientBalance
           else .ok { s with tokensOwed0 := s.tokensOwed0 - amt0, tokensOwed1 := s.tokensOwed1 - amt1, reserve0 := s.reserve0 - amt0, reserve1 := s.reserve1 - amt1 }
  | .swap _ _ zeroForOne amountIn feeAmt amountOut sentIn newSqrtPrice => -- `PancakeV3Pool.sol:617-819`
      if !s.unlocked then .error (.Revert "LOK")
      else if amountIn + feeAmt == 0 then .error (.Revert "AS")
      else if newSqrtPrice == 0 then .error (.Revert "SPL")
      else if zeroForOne then
        let delta := (feeAmt * s.feeProtocol0) / PROTOCOL_FEE_DENOMINATOR; let actualIn := deliveredAmount s.token0 sentIn
        if amountOut + s.protocolFees1 + s.tokensOwed1 > s.reserve1 then .error .InsufficientBalance
        else if actualIn < amountIn + feeAmt then .error (.Revert "IIA") -- `L808`
        else .ok { s with reserve0 := s.reserve0 + actualIn, reserve1 := s.reserve1 - amountOut, protocolFees0 := s.protocolFees0 + delta, sqrtPriceX96 := newSqrtPrice }
      else
        let delta := (feeAmt * s.feeProtocol1) / PROTOCOL_FEE_DENOMINATOR; let actualIn := deliveredAmount s.token1 sentIn
        if amountOut + s.protocolFees0 + s.tokensOwed0 > s.reserve0 then .error .InsufficientBalance
        else if actualIn < amountIn + feeAmt then .error (.Revert "IIA") -- `L814`
        else .ok { s with reserve1 := s.reserve1 + actualIn, reserve0 := s.reserve0 - amountOut, protocolFees1 := s.protocolFees1 + delta, sqrtPriceX96 := newSqrtPrice }
  | .flash _ _ amount0 amount1 repay0 repay1 => -- `PancakeV3Pool.sol:822-865`
      if !s.unlocked then .error (.Revert "LOK")
      else if s.liquidity == 0 then .error (.Revert "L")
      else if amount0 > s.reserve0 || amount1 > s.reserve1 then .error .InsufficientBalance
      else let fee0 := (amount0 * s.feePips + (FEE_PIPS_DENOMINATOR - 1)) / FEE_PIPS_DENOMINATOR
           let fee1 := (amount1 * s.feePips + (FEE_PIPS_DENOMINATOR - 1)) / FEE_PIPS_DENOMINATOR
           let bal0After := s.reserve0 - amount0 + deliveredAmount s.token0 repay0
           let bal1After := s.reserve1 - amount1 + deliveredAmount s.token1 repay1
           if bal0After < s.reserve0 + fee0 then .error (.Revert "F0") -- `L844`
           else if bal1After < s.reserve1 + fee1 then .error (.Revert "F1") -- `L845`
           else let paid0 := bal0After - s.reserve0; let paid1 := bal1After - s.reserve1
                .ok { s with reserve0 := bal0After, reserve1 := bal1After,
                             protocolFees0 := s.protocolFees0 + (paid0 * s.feeProtocol0) / PROTOCOL_FEE_DENOMINATOR,
                             protocolFees1 := s.protocolFees1 + (paid1 * s.feeProtocol1) / PROTOCOL_FEE_DENOMINATOR }
  | .negativeRebase0 slashAmt => -- Spontaneous negative rebase on rebasing `token0`
      if !s.token0.flags.isRebasing then .error (.Revert "NotRebasing")
      else if slashAmt == 0 || slashAmt > s.reserve0 then .error (.Revert "InvalidRebase")
      else .ok { s with reserve0 := s.reserve0 - slashAmt }

def stepProtocolFee (s : PancakeV3World) (act : ProtocolFeeAction) : RuntimeResult PancakeV3World := match act with
  | .setFeeProtocol caller fp0 fp1 => -- `PancakeV3Pool.sol:868-877`
      if !s.unlocked then .error (.Revert "LOK")
      else if caller != s.factory && caller != s.factoryOwner then .error .Unauthorized
      else if !(validFeeProtocol fp0 && validFeeProtocol fp1) then .error (.Revert "InvalidFeeProtocol")
      else .ok { s with feeProtocol0 := fp0, feeProtocol1 := fp1 }
  | .collectProtocol caller _ req0 req1 => -- `PancakeV3Pool.sol:880-900`
      if !s.unlocked then .error (.Revert "LOK")
      else if caller != s.factory && caller != s.factoryOwner then .error .Unauthorized
      else let raw0 := min req0 s.protocolFees0; let raw1 := min req1 s.protocolFees1
           let amt0 := if raw0 > 0 && raw0 == s.protocolFees0 then raw0 - 1 else raw0 -- `L889`
           let amt1 := if raw1 > 0 && raw1 == s.protocolFees1 then raw1 - 1 else raw1 -- `L894`
           if amt0 > s.reserve0 || amt1 > s.reserve1 then .error .InsufficientBalance
           else .ok { s with protocolFees0 := s.protocolFees0 - amt0, protocolFees1 := s.protocolFees1 - amt1, reserve0 := s.reserve0 - amt0, reserve1 := s.reserve1 - amt1 }

def initSafePool (s : PancakeV3World) : Prop :=
  isSafeErc20 s.token0 ∧ isSafeErc20 s.token1 ∧ s.unlocked = true ∧
  s.reserve0 = 0 ∧ s.reserve1 = 0 ∧ s.protocolFees0 = 0 ∧ s.protocolFees1 = 0 ∧
  s.tokensOwed0 = 0 ∧ s.tokensOwed1 = 0 ∧ s.feeProtocol0 ≤ MAX_PROTOCOL_FEE ∧ s.feeProtocol1 ≤ MAX_PROTOCOL_FEE

def initAnyPool (s : PancakeV3World) : Prop :=
  s.unlocked = true ∧ s.reserve0 = 0 ∧ s.reserve1 = 0 ∧ s.protocolFees0 = 0 ∧ s.protocolFees1 = 0 ∧
  s.tokensOwed0 = 0 ∧ s.tokensOwed1 = 0 ∧ s.feeProtocol0 ≤ MAX_PROTOCOL_FEE ∧ s.feeProtocol1 ≤ MAX_PROTOCOL_FEE

def GlobalInv (s : PancakeV3World) : Prop :=
  isSafeErc20 s.token0 ∧ isSafeErc20 s.token1 ∧ s.unlocked = true ∧
  s.feeProtocol0 ≤ MAX_PROTOCOL_FEE ∧ s.feeProtocol1 ≤ MAX_PROTOCOL_FEE ∧
  s.reserve0 ≥ s.protocolFees0 + s.tokensOwed0 ∧ s.reserve1 ≥ s.protocolFees1 + s.tokensOwed1

def pancakeV3SafeSystem : EvmSystem PancakeV3World (Action2 PoolAction ProtocolFeeAction) :=
  compose2 initSafePool stepPool stepProtocolFee

def pancakeV3System : EvmSystem PancakeV3World (Action2 PoolAction ProtocolFeeAction) :=
  compose2 initAnyPool stepPool stepProtocolFee

theorem protocolFee_le_base (base fp : Nat) (hfp : fp ≤ MAX_PROTOCOL_FEE) :
    (base * fp) / PROTOCOL_FEE_DENOMINATOR ≤ base := by
  have hle : base * fp ≤ base * PROTOCOL_FEE_DENOMINATOR :=
    Nat.mul_le_mul_left base (by simp only [MAX_PROTOCOL_FEE, PROTOCOL_FEE_DENOMINATOR] at *; omega)
  have hdiv := Nat.div_le_div_right (c := PROTOCOL_FEE_DENOMINATOR) hle
  rwa [Nat.mul_div_cancel _ (by decide : 0 < PROTOCOL_FEE_DENOMINATOR)] at hdiv

theorem flash_solvency_aux (res bal pf ow fp : Nat) (hge : res ≤ bal) (hr : pf + ow ≤ res)
    (hfp : fp ≤ MAX_PROTOCOL_FEE) : bal ≥ pf + ((bal - res) * fp) / PROTOCOL_FEE_DENOMINATOR + ow := by
  have hd := protocolFee_le_base (bal - res) fp hfp; omega

theorem stepPool_preserves_inv (s : PancakeV3World) (act : PoolAction) (s' : PancakeV3World)
    (hInv : GlobalInv s) (hst : stepPool s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hs0, hs1, hunl, hfp0, hfp1, hr0, hr1⟩
  cases act with
  | mint _ amount0 amount1 sent0 sent1 liqDelta =>
    unfold stepPool at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'; exact ⟨hs0, hs1, hunl, hfp0, hfp1, by dsimp; omega, by dsimp; omega⟩
  | burn _ amount0 amount1 liqDelta =>
    unfold stepPool at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨hb0, hst⟩ := ite_err_eq_ok hst; have ⟨hb1, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'; exact ⟨hs0, hs1, hunl, hfp0, hfp1, by dsimp; omega, by dsimp; omega⟩
  | collect _ _ req0 req1 =>
    unfold stepPool at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'; exact ⟨hs0, hs1, hunl, hfp0, hfp1, by dsimp; omega, by dsimp; omega⟩
  | swap _ _ zeroForOne amountIn feeAmt amountOut sentIn newSqrtPrice =>
    unfold stepPool at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    cases zeroForOne
    · simp only [Bool.false_eq_true, ↓reduceIte] at hst
      have ⟨ho, hst⟩ := ite_err_eq_ok hst; have ⟨hi, hst⟩ := ite_err_eq_ok hst
      injection hst with hs'; subst hs'; have hd := protocolFee_le_base feeAmt s.feeProtocol1 hfp1
      exact ⟨hs0, hs1, hunl, hfp0, hfp1, by dsimp; omega, by dsimp; omega⟩
    · simp only [↓reduceIte] at hst
      have ⟨ho, hst⟩ := ite_err_eq_ok hst; have ⟨hi, hst⟩ := ite_err_eq_ok hst
      injection hst with hs'; subst hs'; have hd := protocolFee_le_base feeAmt s.feeProtocol0 hfp0
      exact ⟨hs0, hs1, hunl, hfp0, hfp1, by dsimp; omega, by dsimp; omega⟩
  | flash _ _ amount0 amount1 repay0 repay1 =>
    unfold stepPool at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hf0, hst⟩ := ite_err_eq_ok hst
    have ⟨hf1, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact ⟨hs0, hs1, hunl, hfp0, hfp1,
      flash_solvency_aux _ _ _ _ _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.not_lt.mp hf0)) hr0 hfp0,
      flash_solvency_aux _ _ _ _ _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.not_lt.mp hf1)) hr1 hfp1⟩
  | negativeRebase0 _ =>
    unfold stepPool at hst; rcases hs0 with ⟨_, hreb, _, _⟩; simp [hreb] at hst

theorem stepProtocolFee_preserves_inv (s : PancakeV3World) (act : ProtocolFeeAction)
    (s' : PancakeV3World) (hInv : GlobalInv s) (hst : stepProtocolFee s act = .ok s') :
    GlobalInv s' := by
  rcases hInv with ⟨hs0, hs1, hunl, hfp0, hfp1, hr0, hr1⟩
  cases act with
  | setFeeProtocol caller fp0 fp1 =>
    unfold stepProtocolFee at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨hv, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have h0 : fp0 ≤ MAX_PROTOCOL_FEE := by
      have : validFeeProtocol fp0 = true := by cases h : validFeeProtocol fp0 <;> simp_all
      simp only [validFeeProtocol, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    have h1 : fp1 ≤ MAX_PROTOCOL_FEE := by
      have : validFeeProtocol fp1 = true := by cases h : validFeeProtocol fp1 <;> simp_all
      simp only [validFeeProtocol, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    exact ⟨hs0, hs1, hunl, h0, h1, hr0, hr1⟩
  | collectProtocol caller _ req0 req1 =>
    unfold stepProtocolFee at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact ⟨hs0, hs1, hunl, hfp0, hfp1, by dsimp; split <;> omega, by dsimp; split <;> omega⟩

/-- **Theorem (a): Reserve & Protocol-Fee Solvency (`compose2_inductive_invariant`)**. -/
theorem pancakev3_solvency_inductive :
    ∀ s, Reachable pancakeV3SafeSystem s → s.reserve0 ≥ s.protocolFees0 ∧ s.reserve1 ≥ s.protocolFees1 := by
  intro s hr
  have hInv := compose2_inductive_invariant initSafePool GlobalInv stepPool stepProtocolFee
    (fun s hi => by rcases hi with ⟨h0, h1, hu, r0, r1, p0, p1, o0, o1, f0, f1⟩; exact ⟨h0, h1, hu, f0, f1, by omega, by omega⟩)
    stepPool_preserves_inv stepProtocolFee_preserves_inv s hr
  rcases hInv with ⟨_, _, _, _, _, hr0, hr1⟩; exact ⟨by omega, by omega⟩

def rebasingPoolInit : PancakeV3World := {
  reserve0 := 0, reserve1 := 0, protocolFees0 := 0, protocolFees1 := 0, tokensOwed0 := 0, tokensOwed1 := 0,
  feePips := 2500, feeProtocol0 := 3200, feeProtocol1 := 3200, sqrtPriceX96 := 1000, liquidity := 0,
  unlocked := true, factory := addr 1, factoryOwner := addr 2,
  token0 := { tokenAddr := addr 0xae7a, flags := { isRebasing := true } },
  token1 := { tokenAddr := addr 0xC02a, flags := {} }
}

def fotPoolInit : PancakeV3World := {
  rebasingPoolInit with
  reserve0 := 10000, reserve1 := 10000, liquidity := 10000,
  token0 := { tokenAddr := addr 0xF070, flags := { feeBps := 100 } }
}

/-- **Theorem (b): Rebasing/FoT Token Shortfall + Spot Price Oracle Manipulation Seam**. -/
theorem counterexample_pancakev3_rebasing_shortfall :
    (∃ sBad, Reachable pancakeV3System sBad ∧ sBad.reserve0 < sBad.protocolFees0 ∧
      stepProtocolFee sBad (.collectProtocol (addr 1) (addr 9) sBad.protocolFees0 0) = .error .InsufficientBalance) ∧
    (stepPool fotPoolInit (.swap (addr 3) (addr 3) true 900 100 500 1000 950) = .error (.Revert "IIA")) ∧
    (∃ s0 s1, Reachable pancakeV3System s0 ∧ s0.sqrtPriceX96 = 1000 ∧
      stepPool s0 (.swap (addr 3) (addr 3) true 900 100 500 1001 10000) = .ok s1 ∧ s1.sqrtPriceX96 = 10000) := by
  have hr0 : Reachable pancakeV3System rebasingPoolInit :=
    Reachable.init ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
  let s1 := { rebasingPoolInit with reserve0 := 1000, reserve1 := 1000, liquidity := 1000 }
  have hStep1 : stepPool rebasingPoolInit (.mint (addr 3) 1000 1000 1001 1000 1000) = .ok s1 := by
    simp [stepPool, s1, rebasingPoolInit, deliveredAmount]
  have hr1 : Reachable pancakeV3System s1 := Reachable.step (a := .a (.mint (addr 3) 1000 1000 1001 1000 1000)) hr0 hStep1
  let s2 := { s1 with reserve0 := 2000, reserve1 := 500, protocolFees0 := 32, sqrtPriceX96 := 10000 }
  have hStep2 : stepPool s1 (.swap (addr 3) (addr 3) true 900 100 500 1001 10000) = .ok s2 := by
    simp [stepPool, s1, s2, rebasingPoolInit, deliveredAmount, PROTOCOL_FEE_DENOMINATOR]
  have hr2 : Reachable pancakeV3System s2 := Reachable.step (a := .a (.swap (addr 3) (addr 3) true 900 100 500 1001 10000)) hr1 hStep2
  let sBad := { s2 with reserve0 := 10 }
  have hStep3 : stepPool s2 (.negativeRebase0 1990) = .ok sBad := by
    simp [stepPool, sBad, s2, s1, rebasingPoolInit]
  have hrBad : Reachable pancakeV3System sBad := Reachable.step (a := .a (.negativeRebase0 1990)) hr2 hStep3
  have hCol : stepProtocolFee sBad (.collectProtocol (addr 1) (addr 9) sBad.protocolFees0 0) = .error .InsufficientBalance := by
    simp [stepProtocolFee, sBad, s2, s1, rebasingPoolInit]
  have hFot : stepPool fotPoolInit (.swap (addr 3) (addr 3) true 900 100 500 1000 950) = .error (.Revert "IIA") := by
    simp [stepPool, fotPoolInit, rebasingPoolInit, deliveredAmount]
  exact ⟨⟨sBad, hrBad, by decide, hCol⟩, hFot, ⟨s1, s2, hr1, rfl, hStep2, rfl⟩⟩

end Evm.Protocols.PancakeSwapV3
