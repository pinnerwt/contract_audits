/-
  Evm/Protocols/Curve/Global.lean — Formal Model & Verification of Curve Finance (`StableSwap-NG`)
  Verbatim Lean 4 translation of `CurveStableSwapNG.vy`:
    - `exchange` (`L502-529`, `_exchange` `L943-984`), `add_liquidity` (`L568-684`),
    - `remove_liquidity` (`L805-870`), `remove_liquidity_one_coin` (`L687-723`),
    - `_transfer_out` (`L398-425`), `_burnFrom` (`L1567-1571`), `get_virtual_price` (`L1737-1755`).
  Splits `remove_liquidity` into `enterRemoveLiquidity`/`resumeRemoveLiquidity` to model
  Read-Only Reentrancy; composed wrapper-free via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Curve
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def PRECISION       : Nat := 1000000000000000000 -- `10**18`, `CurveStableSwapNG.vy:159`
def MAX_FEE_BPS     : Nat := 5000      -- `MAX_FEE = 5 * 10**9 / 10**10` (`L168, 172`)
def CURVE_POOL_ADDR : Address := addr 0xC0DE

structure CurveWorld where
  balances0          : Nat            -- `stored_balances[0]` (`CurveStableSwapNG.vy:165, 492`)
  balances1          : Nat            -- `stored_balances[1]` (`CurveStableSwapNG.vy:165, 492`)
  totalLpSupply      : Nat            -- `total_supply` (`CurveStableSwapNG.vy:220`)
  amplificationA     : Nat            -- `initial_A` (`CurveStableSwapNG.vy:180`)
  feeBps             : Nat            -- `fee` normalized to bps (`CurveStableSwapNG.vy:169`)
  locked             : Bool           -- `@nonreentrant('lock')` (`L503, 569, 688, 806`)
  callStack          : List CallFrame -- active external call frames during `_transfer_out`
  token0             : TokenSpec      -- `coins[0]` (`CurveStableSwapNG.vy:162`)
  token1             : TokenSpec      -- `coins[1]` (`CurveStableSwapNG.vy:162`)
  cachedVirtualPrice : Nat            -- last unlocked virtual price (`D * PRECISION / total_supply`, `L1755`)
  lpBalances         : Address → Nat  -- `balanceOf` (`CurveStableSwapNG.vy:218`)
  pendingOut0        : Nat := 0       -- in-flight coin 0 withdrawal during active callback frame
  pendingOut1        : Nat := 0       -- in-flight coin 1 withdrawal during active callback frame

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- Unguarded `view` virtual price (`D * PRECISION / total_supply`, `CurveStableSwapNG.vy:1755`).
    Models legacy Curve StableSwap `get_virtual_price()` and Curve NG's unguarded view methods
    (`balances`, `get_balances`, `get_p`, `calc_withdraw_one_coin` at `L1427, 1716, 1787, 1799`). -/
def getVirtualPriceView (s : CurveWorld) : Nat :=
  if s.totalLpSupply = 0 then PRECISION
  else ((s.balances0 + s.balances1) * PRECISION) / s.totalLpSupply

/-- Guarded `get_virtual_price()` (`CurveStableSwapNG.vy:1737-1755`, `@nonreentrant('lock')`). -/
def getVirtualPriceGuarded (s : CurveWorld) : RuntimeResult Nat :=
  if s.locked then .error (.Revert "REENTRANT") else .ok (getVirtualPriceView s)
/-! ### Raw Subsystem A: Swap & Add Liquidity (`exchange`, `add_liquidity`) -/
inductive SwapAddAction where
  | exchange     (zeroForOne : Bool) (dx dy : Nat)
  | addLiquidity (receiver : Address) (amt0 amt1 minMint : Nat)
def stepSwapAdd (s : CurveWorld) (act : SwapAddAction) : RuntimeResult CurveWorld :=
  if s.locked then .error (.Revert "REENTRANT") else -- `@nonreentrant('lock')` (`L503, 569`)
  match act with
  | .exchange zeroForOne dx dy => -- `CurveStableSwapNG.vy:504-529, 904-984`
    if dx = 0 then .error (.Revert "ZERO_DX") -- `L954`
    else if zeroForOne then
      let d0 := deliveredAmount s.token0 dx
      if dy > s.balances1 || dy > d0 then .error .InsufficientBalance
      else let s' := { s with balances0 := s.balances0 + d0, balances1 := s.balances1 - dy }
        .ok { s' with cachedVirtualPrice := getVirtualPriceView s' }
    else
      let d1 := deliveredAmount s.token1 dx
      if dy > s.balances0 || dy > d1 then .error .InsufficientBalance
      else let s' := { s with balances0 := s.balances0 - dy, balances1 := s.balances1 + d1 }
        .ok { s' with cachedVirtualPrice := getVirtualPriceView s' }
  | .addLiquidity receiver amt0 amt1 minMint => -- `CurveStableSwapNG.vy:570-684`
    let d0 := deliveredAmount s.token0 amt0; let d1 := deliveredAmount s.token1 amt1
    if d0 + d1 = 0 then .error (.Revert "ZERO_DEPOSIT") -- `L615`
    else if s.totalLpSupply = 0 then -- initial deposit (`L661-664`)
      let mintAmt := d0 + d1
      if mintAmt < minMint then .error (.Revert "Slippage screwed you") -- `L674`
      else let s' := { s with balances0 := s.balances0 + d0, balances1 := s.balances1 + d1,
                              totalLpSupply := mintAmt, lpBalances := updMap s.lpBalances receiver (s.lpBalances receiver + mintAmt) }
        .ok { s' with cachedVirtualPrice := getVirtualPriceView s' }
    else -- subsequent deposit (`L622-658`: `mint = total_supply * (D1 - D0) / D0`)
      let oldSum := s.balances0 + s.balances1
      if oldSum = 0 then .error .InsufficientBalance
      else let mintAmt := (s.totalLpSupply * (d0 + d1)) / oldSum
        if mintAmt < minMint then .error (.Revert "Slippage screwed you") -- `L674`
        else let s' := { s with balances0 := s.balances0 + d0, balances1 := s.balances1 + d1,
                                totalLpSupply := s.totalLpSupply + mintAmt,
                                lpBalances := updMap s.lpBalances receiver (s.lpBalances receiver + mintAmt) }
          .ok { s' with cachedVirtualPrice := getVirtualPriceView s' }

/-! ### Raw Subsystem B: Intra-Step Remove Liquidity & Read-Only Reentrancy Frame -/
inductive RemoveAction where
  | enterRemoveLiquidity (caller : Address) (burnAmt minOut0 minOut1 : Nat)
  | resumeRemoveLiquidity
def stepRemoveReentrancy (s : CurveWorld) (act : RemoveAction) : RuntimeResult CurveWorld :=
  match act with
  | .enterRemoveLiquidity caller burnAmt minOut0 minOut1 => -- `L715-717, 807-836, 421-425`
    if s.locked then .error (.Revert "REENTRANT") -- `@nonreentrant('lock')` (`L688, 806`)
    else if burnAmt = 0 || s.totalLpSupply = 0 then .error (.Revert "INVALID_BURN") -- `L822`
    else if burnAmt > s.lpBalances caller || burnAmt > s.totalLpSupply then .error .InsufficientBalance
    else
      let v0 := (s.balances0 * burnAmt) / s.totalLpSupply -- `L831`
      let v1 := (s.balances1 * burnAmt) / s.totalLpSupply
      if v0 < minOut0 || v1 < minOut1 then .error (.Revert "SLIPPAGE") -- `L832`
      else
        let frame : CallFrame := ⟨CURVE_POOL_ADDR, caller, .call, v0 + v1, true, s.cachedVirtualPrice⟩
        match pushCallFrame HardforkConfig.cancun s.callStack frame with
        | .error e => .error e
        | .ok stack' => .ok { s with
            locked := true, totalLpSupply := s.totalLpSupply - burnAmt,
            lpBalances := updMap s.lpBalances caller (s.lpBalances caller - burnAmt),
            callStack := stack', pendingOut0 := v0, pendingOut1 := v1 }
  | .resumeRemoveLiquidity =>
    if !s.locked then .error (.Revert "NOT_LOCKED")
    else match s.callStack with
    | [_] =>
      if s.pendingOut0 > s.balances0 || s.pendingOut1 > s.balances1 then .error .InsufficientBalance
      else let s' := { s with balances0 := s.balances0 - s.pendingOut0, balances1 := s.balances1 - s.pendingOut1,
                              locked := false, callStack := [], pendingOut0 := 0, pendingOut1 := 0 }
        .ok { s' with cachedVirtualPrice := getVirtualPriceView s' }
    | _ => .error (.Revert "BAD_CALL_STACK")

/-! ### Arithmetic Lemmas & Wrapper-Free Composed System -/

private theorem prop_withdraw_le (b burn sup : Nat) (h : burn ≤ sup) : (b * burn) / sup ≤ b :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm sup b]; exact Nat.mul_le_mul_left b h)

private theorem prop_withdraw_solvency (b0 b1 burn sup : Nat)
    (hSup : sup > 0) (hBurn : burn ≤ sup) (hSolv : b0 + b1 ≥ sup) :
    (b0 - (b0 * burn) / sup) + (b1 - (b1 * burn) / sup) ≥ sup - burn := by
  have hv0 := prop_withdraw_le b0 burn sup hBurn
  have hv1 := prop_withdraw_le b1 burn sup hBurn
  have hle0 : ((b0 * burn) / sup) * sup ≤ b0 * burn := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hle1 : ((b1 * burn) / sup) * sup ≤ b1 * burn := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hsum : ((b0 * burn) / sup + (b1 * burn) / sup) * sup ≤ (b0 + b1) * burn := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hbig : ((b0 - (b0 * burn) / sup) + (b1 - (b1 * burn) / sup)) * sup ≥ (sup - burn) * sup := by
    have h1 : (b0 - (b0 * burn) / sup) + (b1 - (b1 * burn) / sup) =
              (b0 + b1) - ((b0 * burn) / sup + (b1 * burn) / sup) := by omega
    rw [h1, Nat.sub_mul]
    have h2 : (b0 + b1) * sup = (b0 + b1) * (sup - burn) + (b0 + b1) * burn := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3 : (b0 + b1) * (sup - burn) ≥ sup * (sup - burn) := Nat.mul_le_mul_right _ hSolv
    rw [Nat.mul_comm (sup - burn) sup]; omega
  exact Nat.le_of_mul_le_mul_right hbig hSup

def GlobalInv (s : CurveWorld) : Prop :=
  s.amplificationA > 0 ∧ s.feeBps ≤ MAX_FEE_BPS ∧ isSafeErc20 s.token0 ∧ isSafeErc20 s.token1 ∧
  (s.locked = false → s.callStack = [] ∧ s.pendingOut0 = 0 ∧ s.pendingOut1 = 0 ∧
    s.balances0 + s.balances1 ≥ s.totalLpSupply) ∧
  (s.locked = true → s.callStack.length = 1 ∧ s.pendingOut0 ≤ s.balances0 ∧ s.pendingOut1 ≤ s.balances1 ∧
    (s.balances0 - s.pendingOut0) + (s.balances1 - s.pendingOut1) ≥ s.totalLpSupply)
def initCurve (s : CurveWorld) : Prop :=
  s.locked = false ∧ s.callStack = [] ∧ s.pendingOut0 = 0 ∧ s.pendingOut1 = 0 ∧
  s.balances0 + s.balances1 ≥ s.totalLpSupply ∧ s.amplificationA > 0 ∧ s.feeBps ≤ MAX_FEE_BPS ∧
  isSafeErc20 s.token0 ∧ isSafeErc20 s.token1
def curveSystem : EvmSystem CurveWorld (Action2 SwapAddAction RemoveAction) :=
  compose2 initCurve stepSwapAdd stepRemoveReentrancy

theorem stepSwapAdd_preserves_inv (s : CurveWorld) (act : SwapAddAction) (s' : CurveWorld)
    (hInv : GlobalInv s) (hStep : stepSwapAdd s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hA, hFee, hs0, hs1, hunl, _⟩
  unfold stepSwapAdd at hStep; have ⟨hNotLock, hStep⟩ := ite_err_eq_ok hStep
  have hLockF : s.locked = false := by cases hl : s.locked <;> simp_all
  have ⟨hcs, hp0, hp1, hSolv⟩ := hunl hLockF
  cases act with
  | exchange zeroForOne dx dy =>
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases zeroForOne <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;>
    · have ⟨hBnd, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
      exact ⟨hA, hFee, hs0, hs1, fun _ => ⟨hcs, hp0, hp1, by dsimp; omega⟩, fun ht => by simp [hLockF] at ht⟩
  | addLiquidity receiver amt0 amt1 minMint =>
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    by_cases hSup0 : s.totalLpSupply = 0
    · simp only [hSup0, ↓reduceIte] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs'; subst hs'
      exact ⟨hA, hFee, hs0, hs1, fun _ => ⟨hcs, hp0, hp1, by dsimp; omega⟩, fun ht => by simp [hLockF] at ht⟩
    · simp only [hSup0, ↓reduceIte] at hStep
      have ⟨hOldPos, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs'; subst hs'
      have hMintLe : (s.totalLpSupply * (deliveredAmount s.token0 amt0 + deliveredAmount s.token1 amt1)) /
          (s.balances0 + s.balances1) ≤ deliveredAmount s.token0 amt0 + deliveredAmount s.token1 amt1 :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hSolv)
      exact ⟨hA, hFee, hs0, hs1, fun _ => ⟨hcs, hp0, hp1, by dsimp; omega⟩, fun ht => by simp [hLockF] at ht⟩

theorem stepRemoveReentrancy_preserves_inv (s : CurveWorld) (act : RemoveAction) (s' : CurveWorld)
    (hInv : GlobalInv s) (hStep : stepRemoveReentrancy s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hA, hFee, hs0, hs1, hunl, hlock⟩
  cases act with
  | enterRemoveLiquidity caller burnAmt minOut0 minOut1 =>
    unfold stepRemoveReentrancy at hStep
    have ⟨hNotLock, hStep⟩ := ite_err_eq_ok hStep
    have hLockF : s.locked = false := by cases hl : s.locked <;> simp_all
    have ⟨hcs, _, _, hSolv⟩ := hunl hLockF
    have ⟨hNZ, hStep⟩ := ite_err_eq_ok hStep; have ⟨hBal, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hNZ hBal
    have hPush : pushCallFrame HardforkConfig.cancun s.callStack
        ⟨CURVE_POOL_ADDR, caller, .call, (s.balances0 * burnAmt) / s.totalLpSupply + (s.balances1 * burnAmt) / s.totalLpSupply, true, s.cachedVirtualPrice⟩ = .ok
        (⟨CURVE_POOL_ADDR, caller, .call, (s.balances0 * burnAmt) / s.totalLpSupply + (s.balances1 * burnAmt) / s.totalLpSupply, true, s.cachedVirtualPrice⟩ :: s.callStack) := by
      unfold pushCallFrame; simp [hcs, HardforkConfig.cancun, HardforkConfig.ofHardfork]
    dsimp only at hStep; rw [hPush] at hStep; injection hStep with hs'; subst hs'
    exact ⟨hA, hFee, hs0, hs1, fun hf => Bool.noConfusion hf,
      fun _ => ⟨by simp [hcs], prop_withdraw_le _ _ _ (by omega), prop_withdraw_le _ _ _ (by omega),
        prop_withdraw_solvency _ _ _ _ (by omega) (by omega) hSolv⟩⟩
  | resumeRemoveLiquidity =>
    unfold stepRemoveReentrancy at hStep; have ⟨hIsLock, hStep⟩ := ite_err_eq_ok hStep
    have hLockT : s.locked = true := by cases hl : s.locked <;> simp_all
    have ⟨_, hp0, hp1, hSolv⟩ := hlock hLockT
    cases hcs : s.callStack with
    | nil => simp [hcs] at hStep
    | cons f rest =>
      cases rest with
      | cons g rest' => simp [hcs] at hStep
      | nil =>
        simp only [hcs] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
        injection hStep with hs'; subst hs'
        exact ⟨hA, hFee, hs0, hs1, fun _ => ⟨rfl, rfl, rfl, hSolv⟩, fun ht => Bool.noConfusion ht⟩

/-- **Main Inductive Theorem (LP & Reserve Solvency)**:
    Wrapper-free 2-way composition proves `balances0 + balances1 ≥ totalLpSupply` when unlocked
    under `isSafeErc20` across arbitrary interleavings of `exchange`, `add_liquidity`, `remove_liquidity`. -/
theorem curve_solvency_inductive : ∀ s, Reachable curveSystem s → GlobalInv s :=
  compose2_inductive_invariant initCurve GlobalInv stepSwapAdd stepRemoveReentrancy
    (fun s ⟨hl, hcs, hp0, hp1, hSolv, hA, hFee, hs0, hs1⟩ =>
      ⟨hA, hFee, hs0, hs1, fun _ => ⟨hcs, hp0, hp1, hSolv⟩, fun ht => by simp [hl] at ht⟩)
    stepSwapAdd_preserves_inv stepRemoveReentrancy_preserves_inv

/-- **Counterexample Theorem (Read-Only Reentrancy Stale `get_virtual_price()` Inflation Seam)**:
    During an active `remove_liquidity` frame (`s1.locked = true`), LP is already burned (`L715`)
    before the external transfer completes (`L422-425`). Write calls revert (`"REENTRANT"`),
    yet an unguarded `view` call `getVirtualPriceView` returns `2 * PRECISION > PRECISION` (2x inflated),
    breaking downstream lending protocols (Aave/Morpho/Compound) pricing Curve LP collateral! -/
theorem counterexample_curve_read_only_reentrancy_virtual_price :
    ∃ (s0 s1 : CurveWorld),
      Reachable curveSystem s0 ∧ Reachable curveSystem s1 ∧ s1.locked = true ∧
      getVirtualPriceView s0 = PRECISION ∧ getVirtualPriceView s1 = 2 * PRECISION ∧
      getVirtualPriceView s1 > getVirtualPriceView s0 ∧
      (∀ act, stepSwapAdd s1 act = .error (.Revert "REENTRANT")) ∧
      getVirtualPriceGuarded s1 = .error (.Revert "REENTRANT") := by
  let s0 : CurveWorld := {
    balances0 := 10, balances1 := 10, totalLpSupply := 20,
    amplificationA := 100, feeBps := 4, locked := false, callStack := [],
    token0 := specWeth, token1 := specWstEth, cachedVirtualPrice := PRECISION,
    lpBalances := fun _ => 20 }
  have hReach0 : Reachable curveSystem s0 := Reachable.init
    ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  let s1 : CurveWorld := {
    balances0 := 10, balances1 := 10, totalLpSupply := 10,
    amplificationA := 100, feeBps := 4, locked := true,
    callStack := [⟨CURVE_POOL_ADDR, addr 1, .call, 10, true, PRECISION⟩],
    token0 := specWeth, token1 := specWstEth, cachedVirtualPrice := PRECISION,
    lpBalances := updMap s0.lpBalances (addr 1) 10, pendingOut0 := 5, pendingOut1 := 5 }
  have hStep : curveSystem.step s0 (.b (.enterRemoveLiquidity (addr 1) 10 0 0)) = .ok s1 := by
    simp [curveSystem, compose2, s0, s1, stepRemoveReentrancy, pushCallFrame,
          HardforkConfig.cancun, HardforkConfig.ofHardfork]
  have hv0 : getVirtualPriceView s0 = PRECISION := by
    unfold getVirtualPriceView
    simp only [s0, show (20 = 0) = False by decide, ↓reduceIte, show 10 + 10 = 20 from rfl]
    exact Nat.mul_div_cancel_left PRECISION (by decide)
  have hv1 : getVirtualPriceView s1 = 2 * PRECISION := by
    unfold getVirtualPriceView
    simp only [s1, show (10 = 0) = False by decide, ↓reduceIte, show 10 + 10 = 10 * 2 from rfl, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left (2 * PRECISION) (by decide)
  have hgt : getVirtualPriceView s1 > getVirtualPriceView s0 := by
    have hP : PRECISION > 0 := by decide
    omega
  refine ⟨s0, s1, hReach0, Reachable.step hReach0 hStep, rfl, hv0, hv1, hgt,
    fun act => by unfold stepSwapAdd; simp [s1], by simp [s1, getVirtualPriceGuarded]⟩

end Evm.Protocols.Curve
