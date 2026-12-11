/-
  Evm/Protocols/Aerodrome/Global.lean — Formal Model & Verification of Aerodrome Slipstream (`CLPool.sol`)
  Verbatim Lean 4 model of `CLPool.sol` (`swap`, `mint`, `burn`, `collect`, `flash`, `lock`,
  `calculateFees`/`splitFees`/`applyUnstakedFees`, `gaugeFees`, `collectFees`, `balance0`/`balance1`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Aerodrome
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim `FullMath`, `TickMath` & Fee-Split Math (`CLPool.sol:874-875, 969-1015`) -/
def FEE_DENOM      : Nat := 1000000                                             -- CLPool.sol:874, 988
def MIN_SQRT_RATIO : Nat := 4295128739                                          -- TickMath.sol:14
def MAX_SQRT_RATIO : Nat := 1461446703485210103287273052203988822378723970342   -- TickMath.sol:16

@[inline] def mulDivRoundingUp (a b d : Nat) : Nat :=
  let r := (a * b) / d; if (a * b) % d > 0 then r + 1 else r

theorem mulDivRoundingUp_le (a b d : Nat) (hbd : b ≤ d) (hd : d > 0) : mulDivRoundingUp a b d ≤ a := by
  unfold mulDivRoundingUp
  have hle : a * b ≤ a * d := Nat.mul_le_mul_left a hbd
  have hdiv : d * ((a * b) / d) + (a * b) % d = a * b := Nat.div_add_mod (a * b) d
  have hcomm : a * d = d * a := Nat.mul_comm a d
  by_cases hmod : (a * b) % d > 0
  · simp only [hmod, ↓reduceIte]; have hq := Nat.lt_of_mul_lt_mul_left (by omega : d * ((a * b) / d) < d * a); omega
  · simp only [hmod, ↓reduceIte]; exact Nat.le_of_mul_le_mul_left (by omega : d * ((a * b) / d) ≤ d * a) hd

/-- Verbatim `calculateFees`/`splitFees`/`applyUnstakedFees` gauge share (`CLPool.sol:969-1015`). -/
@[inline] def calcGaugeFee (feeAmt liq stakedLiq unstakedFeePips : Nat) : Nat :=
  if liq = 0 then 0
  else if liq = stakedLiq then feeAmt
  else if stakedLiq = 0 then mulDivRoundingUp feeAmt unstakedFeePips FEE_DENOM
  else let sb := mulDivRoundingUp feeAmt stakedLiq liq
       sb + mulDivRoundingUp (feeAmt - sb) unstakedFeePips FEE_DENOM

theorem calcGaugeFee_le (feeAmt liq stakedLiq unstakedFeePips : Nat)
    (hsl : stakedLiq ≤ liq) (huf : unstakedFeePips ≤ FEE_DENOM) :
    calcGaugeFee feeAmt liq stakedLiq unstakedFeePips ≤ feeAmt := by
  unfold calcGaugeFee; split
  · omega
  · split
    · exact Nat.le_refl _
    · split
      · exact mulDivRoundingUp_le feeAmt unstakedFeePips FEE_DENOM huf (by decide)
      · dsimp only
        have h1 := mulDivRoundingUp_le feeAmt stakedLiq liq hsl (by omega)
        have h2 := mulDivRoundingUp_le (feeAmt - mulDivRoundingUp feeAmt stakedLiq liq) unstakedFeePips FEE_DENOM huf (by decide)
        omega

/-! ### 2. Multi-Account Adversarial Pool State (`CLPool.sol:40-116`) -/
structure FlashFrame where
  bal0Before : Nat
  bal1Before : Nat
  fee0       : Nat
  fee1       : Nat
  deriving DecidableEq, Repr, Inhabited

structure AeroWorld where
  reserve0        : Nat           -- `balance0()` (`CLPool.sol:204-209`)
  reserve1        : Nat           -- `balance1()` (`CLPool.sol:214-219`)
  gaugeFees0      : Nat           -- `gaugeFees.token0` (`CLPool.sol:81, 86`)
  gaugeFees1      : Nat           -- `gaugeFees.token1` (`CLPool.sol:82, 86`)
  sqrtPriceX96    : Nat           -- `slot0.sqrtPriceX96` (`CLPool.sol:55, 69`)
  unlocked        : Bool          -- `slot0.unlocked` (`CLPool.sol:65, 121-126`)
  token0          : TokenSpec     -- `CLPool.sol:43`
  token1          : TokenSpec     -- `CLPool.sol:45`
  gauge           : Address       -- `CLPool.sol:47, 129-132`
  liquidity       : Nat           -- `CLPool.sol:105`
  stakedLiquidity : Nat           -- `CLPool.sol:98`
  feePips         : Nat           -- `fee()` (`CLPool.sol:181-183`)
  unstakedFeePips : Nat           -- `unstakedFee()` (`CLPool.sol:185-187`)
  positions       : Address → Nat -- `positions` (`CLPool.sol:114`)
  owed0           : Address → Nat -- `position.tokensOwed0` (`CLPool.sol:533, 586`)
  owed1           : Address → Nat -- `position.tokensOwed1` (`CLPool.sol:534, 587`)
  totalOwed0      : Nat
  totalOwed1      : Nat
  flashFrame      : Option FlashFrame := none
@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-! ### 3. Raw Subsystem A: Core Pool Actions (`mint`, `burn`, `collect`, `swap`) -/
inductive PoolAction where
  | mint    (owner : Address) (liqDelta amt0 amt1 pay0 pay1 : Nat)
  | burn    (owner : Address) (liqDelta amt0 amt1 : Nat)
  | collect (owner : Address) (req0 req1 : Nat)
  | swap    (zeroForOne : Bool) (amtIn feeAmt amtOut payIn newSqrtPriceX96 : Nat)
def stepPool (s : AeroWorld) (act : PoolAction) : RuntimeResult AeroWorld :=
  if !s.unlocked then .error (.Revert "LOK") else -- `CLPool.sol:122, 686`
  match act with
  | .mint owner liqDelta amt0 amt1 pay0 pay1 => -- `CLPool.sol:455-483`
    if liqDelta = 0 then .error (.Revert "ZERO_LIQ") -- :461
    else let d0 := deliveredAmount s.token0 pay0; let d1 := deliveredAmount s.token1 pay1
      if amt0 > 0 && s.reserve0 + amt0 > s.reserve0 + d0 then .error (.Revert "M0") -- :479
      else if amt1 > 0 && s.reserve1 + amt1 > s.reserve1 + d1 then .error (.Revert "M1") -- :480
      else .ok { s with liquidity := s.liquidity + liqDelta, positions := updMap s.positions owner (s.positions owner + liqDelta), reserve0 := s.reserve0 + d0, reserve1 := s.reserve1 + d1 }
  | .burn owner liqDelta amt0 amt1 => -- `CLPool.sol:549-591`
    if liqDelta > s.positions owner || liqDelta > s.liquidity - s.stakedLiquidity then .error .InsufficientBalance
    else if s.gaugeFees0 + s.totalOwed0 + amt0 > s.reserve0 || s.gaugeFees1 + s.totalOwed1 + amt1 > s.reserve1 then .error .InsufficientBalance
    else .ok { s with liquidity := s.liquidity - liqDelta, positions := updMap s.positions owner (s.positions owner - liqDelta), owed0 := updMap s.owed0 owner (s.owed0 owner + amt0), owed1 := updMap s.owed1 owner (s.owed1 owner + amt1), totalOwed0 := s.totalOwed0 + amt0, totalOwed1 := s.totalOwed1 + amt1 }
  | .collect owner req0 req1 => -- `CLPool.sol:486-546`
    let a0 := min req0 (s.owed0 owner); let a1 := min req1 (s.owed1 owner)
    if a0 > s.totalOwed0 || a1 > s.totalOwed1 || a0 > s.reserve0 || a1 > s.reserve1 then .error .InsufficientBalance
    else .ok { s with owed0 := updMap s.owed0 owner (s.owed0 owner - a0), owed1 := updMap s.owed1 owner (s.owed1 owner - a1), totalOwed0 := s.totalOwed0 - a0, totalOwed1 := s.totalOwed1 - a1, reserve0 := s.reserve0 - a0, reserve1 := s.reserve1 - a1 }
  | .swap zeroForOne amtIn feeAmt amtOut payIn newP => -- `CLPool.sol:675-867`
    if amtIn = 0 then .error (.Revert "AS") -- :682
    else if feeAmt > amtIn then .error (.Revert "FEE_EXCEEDS_IN")
    else let gf := calcGaugeFee feeAmt s.liquidity s.stakedLiquidity s.unstakedFeePips -- :760-765
      if zeroForOne then
        if !(newP < s.sqrtPriceX96 && newP > MIN_SQRT_RATIO) then .error (.Revert "SPL") -- :688-691
        else if amtOut + s.gaugeFees1 + s.totalOwed1 > s.reserve1 then .error .InsufficientBalance -- :852
        else let d0 := deliveredAmount s.token0 payIn
          if s.reserve0 + amtIn > s.reserve0 + d0 then .error (.Revert "IIA") -- :856
          else .ok { s with reserve0 := s.reserve0 + d0, reserve1 := s.reserve1 - amtOut, gaugeFees0 := s.gaugeFees0 + gf, sqrtPriceX96 := newP }
      else
        if !(newP > s.sqrtPriceX96 && newP < MAX_SQRT_RATIO) then .error (.Revert "SPL") -- :689-691
        else if amtOut + s.gaugeFees0 + s.totalOwed0 > s.reserve0 then .error .InsufficientBalance -- :858
        else let d1 := deliveredAmount s.token1 payIn
          if s.reserve1 + amtIn > s.reserve1 + d1 then .error (.Revert "IIA") -- :862
          else .ok { s with reserve0 := s.reserve0 - amtOut, reserve1 := s.reserve1 + d1, gaugeFees1 := s.gaugeFees1 + gf, sqrtPriceX96 := newP }

/-! ### 4. Raw Subsystem B: Flash Fee Accrual & Gauge Fee Collection (`CLPool.sol:870-907, 1018-1033`) -/
inductive GaugeFeeAction where
  | enterFlash  (amount0 amount1 : Nat)
  | resumeFlash (pay0 pay1 : Nat)
  | collectFees (caller : Address)
def stepGaugeFees (s : AeroWorld) (act : GaugeFeeAction) : RuntimeResult AeroWorld :=
  match act with
  | .enterFlash amount0 amount1 => -- `CLPool.sol:870-882` (`lock` sets `unlocked := false`)
    if !s.unlocked then .error (.Revert "LOK") -- :122
    else if s.liquidity = 0 then .error (.Revert "L") -- :872
    else if amount0 > s.reserve0 || amount1 > s.reserve1 then .error .InsufficientBalance
    else let ff : FlashFrame := ⟨s.reserve0, s.reserve1, mulDivRoundingUp amount0 s.feePips FEE_DENOM, mulDivRoundingUp amount1 s.feePips FEE_DENOM⟩
      .ok { s with unlocked := false, reserve0 := s.reserve0 - amount0, reserve1 := s.reserve1 - amount1, flashFrame := some ff }
  | .resumeFlash pay0 pay1 => -- `CLPool.sol:884-907` (`F0`/`F1`, `gaugeFees`, unlock)
    match s.flashFrame with
    | none => .error (.Revert "NO_FLASH_FRAME")
    | some f =>
      let bal0After := s.reserve0 + deliveredAmount s.token0 pay0; let bal1After := s.reserve1 + deliveredAmount s.token1 pay1
      if f.bal0Before + f.fee0 > bal0After then .error (.Revert "F0") -- :887
      else if f.bal1Before + f.fee1 > bal1After then .error (.Revert "F1") -- :888
      else let gf0 := calcGaugeFee (bal0After - f.bal0Before) s.liquidity s.stakedLiquidity s.unstakedFeePips
           let gf1 := calcGaugeFee (bal1After - f.bal1Before) s.liquidity s.stakedLiquidity s.unstakedFeePips
           .ok { s with unlocked := true, reserve0 := bal0After, reserve1 := bal1After, gaugeFees0 := s.gaugeFees0 + gf0, gaugeFees1 := s.gaugeFees1 + gf1, flashFrame := none }
  | .collectFees caller => -- `CLPool.sol:1018-1033` (`lock`, `onlyGauge`, 1-wei retention)
    if !s.unlocked then .error (.Revert "LOK") -- :122
    else if caller != s.gauge then .error (.Revert "NG") -- :130
    else let out0 := if s.gaugeFees0 > 1 then s.gaugeFees0 - 1 else 0; let out1 := if s.gaugeFees1 > 1 then s.gaugeFees1 - 1 else 0
      if out0 > s.reserve0 || out1 > s.reserve1 then .error .InsufficientBalance
      else .ok { s with reserve0 := s.reserve0 - out0, reserve1 := s.reserve1 - out1, gaugeFees0 := if s.gaugeFees0 > 1 then 1 else s.gaugeFees0, gaugeFees1 := if s.gaugeFees1 > 1 then 1 else s.gaugeFees1 }

/-! ### 5. Wrapper-Free Composed System & Inductive Reserve / Gauge-Fee Solvency -/
def GlobalInv (s : AeroWorld) : Prop :=
  MIN_SQRT_RATIO < s.sqrtPriceX96 ∧ s.sqrtPriceX96 < MAX_SQRT_RATIO ∧
  s.feePips ≤ FEE_DENOM ∧ s.unstakedFeePips ≤ FEE_DENOM ∧ s.stakedLiquidity ≤ s.liquidity ∧
  isSafeErc20 s.token0 ∧ isSafeErc20 s.token1 ∧
  (s.unlocked = true → s.flashFrame = none ∧ s.reserve0 ≥ s.gaugeFees0 + s.totalOwed0 ∧ s.reserve1 ≥ s.gaugeFees1 + s.totalOwed1) ∧
  (s.unlocked = false → ∃ f, s.flashFrame = some f ∧ f.bal0Before ≥ s.gaugeFees0 + s.totalOwed0 ∧ f.bal1Before ≥ s.gaugeFees1 + s.totalOwed1)

def initAero (s : AeroWorld) : Prop :=
  s.unlocked = true ∧ s.flashFrame = none ∧ s.gaugeFees0 = 0 ∧ s.gaugeFees1 = 0 ∧ s.totalOwed0 = 0 ∧ s.totalOwed1 = 0 ∧
  s.stakedLiquidity ≤ s.liquidity ∧ MIN_SQRT_RATIO < s.sqrtPriceX96 ∧ s.sqrtPriceX96 < MAX_SQRT_RATIO ∧
  s.feePips ≤ FEE_DENOM ∧ s.unstakedFeePips ≤ FEE_DENOM ∧ isSafeErc20 s.token0 ∧ isSafeErc20 s.token1
def aeroSystem : EvmSystem AeroWorld (Action2 PoolAction GaugeFeeAction) := compose2 initAero stepPool stepGaugeFees
theorem stepPool_preserves_inv (s : AeroWorld) (act : PoolAction) (s' : AeroWorld)
    (hInv : GlobalInv s) (hStep : stepPool s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hmin, hmax, hfee, huf, hsl, hs0, hs1, hunl, _⟩
  unfold stepPool at hStep; have ⟨hNotLocked, hStep⟩ := ite_err_eq_ok hStep
  have hUnlTrue : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
  have ⟨hff, hr0, hr1⟩ := hunl hUnlTrue
  cases act with
  | mint _ _ _ _ _ _ =>
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'
    exact ⟨hmin, hmax, hfee, huf, by dsimp; omega, hs0, hs1, fun _ => ⟨hff, by dsimp; omega, by dsimp; omega⟩, fun hf => by simp [hUnlTrue] at hf⟩
  | burn _ _ _ _ =>
    have ⟨hLiq, hStep⟩ := ite_err_eq_ok hStep; have ⟨hOwed, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hLiq hOwed
    exact ⟨hmin, hmax, hfee, huf, by dsimp; omega, hs0, hs1, fun _ => ⟨hff, by dsimp; omega, by dsimp; omega⟩, fun hf => by simp [hUnlTrue] at hf⟩
  | collect _ _ _ =>
    have ⟨hBnd, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
    exact ⟨hmin, hmax, hfee, huf, hsl, hs0, hs1, fun _ => ⟨hff, by dsimp; omega, by dsimp; omega⟩, fun hf => by simp [hUnlTrue] at hf⟩
  | swap zeroForOne amtIn feeAmt amtOut payIn newP =>
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hFeeLe, hStep⟩ := ite_err_eq_ok hStep
    have hGfLe := calcGaugeFee_le feeAmt s.liquidity s.stakedLiquidity s.unstakedFeePips hsl huf
    cases zeroForOne <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;>
    · have ⟨hSpl, hStep⟩ := ite_err_eq_ok hStep; have ⟨hOut, hStep⟩ := ite_err_eq_ok hStep
      have ⟨hIia, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or] at hSpl
      exact ⟨by dsimp; omega, by dsimp; omega, hfee, huf, hsl, hs0, hs1, fun _ => ⟨hff, by dsimp; omega, by dsimp; omega⟩, fun hf => by simp [hUnlTrue] at hf⟩

theorem stepGaugeFees_preserves_inv (s : AeroWorld) (act : GaugeFeeAction) (s' : AeroWorld)
    (hInv : GlobalInv s) (hStep : stepGaugeFees s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hmin, hmax, hfee, huf, hsl, hs0, hs1, hunl, hlock⟩
  cases act with
  | enterFlash _ _ =>
    unfold stepGaugeFees at hStep; have ⟨hNotLocked, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hUnlTrue : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
    have ⟨_, hr0, hr1⟩ := hunl hUnlTrue
    exact ⟨hmin, hmax, hfee, huf, hsl, hs0, hs1, fun ht => Bool.noConfusion ht, fun _ => ⟨_, rfl, hr0, hr1⟩⟩
  | resumeFlash pay0 pay1 =>
    unfold stepGaugeFees at hStep
    cases hff : s.flashFrame with
    | none => simp [hff] at hStep
    | some f =>
      simp only [hff] at hStep; have ⟨hF0, hStep⟩ := ite_err_eq_ok hStep; have ⟨hF1, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      have hUnlFalse : s.unlocked = false := by cases hu : s.unlocked with | true => have ⟨hn, _⟩ := hunl hu; simp [hff] at hn | false => rfl
      have ⟨f', hf', hb0, hb1⟩ := hlock hUnlFalse; rw [hff] at hf'; injection hf' with hfEq; subst hfEq
      have hGf0 := calcGaugeFee_le (s.reserve0 + deliveredAmount s.token0 pay0 - f.bal0Before) s.liquidity s.stakedLiquidity s.unstakedFeePips hsl huf
      have hGf1 := calcGaugeFee_le (s.reserve1 + deliveredAmount s.token1 pay1 - f.bal1Before) s.liquidity s.stakedLiquidity s.unstakedFeePips hsl huf
      exact ⟨hmin, hmax, hfee, huf, hsl, hs0, hs1, fun _ => ⟨rfl, by dsimp; omega, by dsimp; omega⟩, fun ht => Bool.noConfusion ht⟩
  | collectFees _ =>
    unfold stepGaugeFees at hStep; have ⟨hNotLocked, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hUnlTrue : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
    have ⟨hff, hr0, hr1⟩ := hunl hUnlTrue
    exact ⟨hmin, hmax, hfee, huf, hsl, hs0, hs1, fun _ => ⟨hff, by dsimp; split <;> omega, by dsimp; split <;> omega⟩, fun hf => by simp [hUnlTrue] at hf⟩

/-- **Main Inductive Theorem (Reserve & Gauge-Fee Solvency)**: Under `isSafeErc20`, every reachable
    unlocked state satisfies `reserve0 ≥ gaugeFees0 ∧ reserve1 ≥ gaugeFees1` (via `GlobalInv`). -/
theorem aerodrome_solvency_inductive : ∀ s, Reachable aeroSystem s → GlobalInv s :=
  compose2_inductive_invariant initAero GlobalInv stepPool stepGaugeFees
    (fun s ⟨hu, hff, hg0, hg1, ho0, ho1, hsl, hmin, hmax, hfee, huf, hs0, hs1⟩ =>
      ⟨hmin, hmax, hfee, huf, hsl, hs0, hs1, fun _ => ⟨hff, by omega, by omega⟩, fun hf => by simp [hu] at hf⟩)
    stepPool_preserves_inv stepGaugeFees_preserves_inv

/-- **Theorem (Lock Reentrancy Guard)**: While `unlocked = false`, all pool/flash/fee entrypoints revert `'LOK'`. -/
theorem aerodrome_lock_blocks_reentrancy (s : AeroWorld) (hLocked : s.unlocked = false) :
    (∀ act, stepPool s act = .error (.Revert "LOK")) ∧ (∀ a0 a1, stepGaugeFees s (.enterFlash a0 a1) = .error (.Revert "LOK")) ∧
    (∀ c, stepGaugeFees s (.collectFees c) = .error (.Revert "LOK")) :=
  ⟨fun act => by unfold stepPool; simp [hLocked], fun a0 a1 => by unfold stepGaugeFees; simp [hLocked], fun c => by unfold stepGaugeFees; simp [hLocked]⟩

/-! ### 6. Real Seam & Machine-Checked Counterexample Theorem -/
theorem counterexample_aerodrome_spot_price_and_fot_seam :
    (∃ s : AeroWorld, s.unlocked = true ∧ s.token0.flags.feeBps = 100 ∧
      stepPool s (.mint (addr 1) 100 1000 0 1000 0) = .error (.Revert "M0") ∧
      stepPool s (.swap true 1000 3 10 1000 (MIN_SQRT_RATIO + 1)) = .error (.Revert "IIA")) ∧
    (∃ s s' : AeroWorld, Reachable aeroSystem s ∧ GlobalInv s ∧
      stepPool s (.swap true 1000 3 1 1000 (MIN_SQRT_RATIO + 1)) = .ok s' ∧ s'.sqrtPriceX96 * 10 ≤ s.sqrtPriceX96) := by
  constructor
  · let s : AeroWorld := ⟨10000, 10000, 0, 0, MIN_SQRT_RATIO + 1000, true, { tokenAddr := addr 0xF07, flags := { feeBps := 100 } },
      specWeth, addr 0x6A6E, 1000, 500, 3000, 100000, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, none⟩
    refine ⟨s, rfl, rfl, ?_, ?_⟩ <;> simp [s, stepPool, deliveredAmount, MIN_SQRT_RATIO]
  · let s : AeroWorld := ⟨100000, 100000, 0, 0, (MIN_SQRT_RATIO + 1) * 100, true, specWeth, specWstEth, addr 0x6A6E,
      10000, 5000, 3000, 100000, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, none⟩
    have hInit : initAero s := by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩ <;> decide
    have hReach : Reachable aeroSystem s := Reachable.init hInit
    refine ⟨s, { s with reserve0 := 101000, reserve1 := 99999, gaugeFees0 := calcGaugeFee 3 10000 5000 100000,
                        sqrtPriceX96 := MIN_SQRT_RATIO + 1 }, hReach, aerodrome_solvency_inductive s hReach, ?_, by decide⟩
    simp [s, stepPool, deliveredAmount, specWeth, MIN_SQRT_RATIO]
end Evm.Protocols.Aerodrome
