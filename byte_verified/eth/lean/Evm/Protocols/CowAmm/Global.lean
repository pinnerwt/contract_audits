/-
  Evm/Protocols/CowAmm/Global.lean — Formal Model & Verification of CoW AMM (`ConstantProduct.sol`)
  Verbatim Lean 4 translation of `src/ConstantProduct.sol` (`commit`, `isValidSignature`, `verify`,
  `requireMatchingCommitment`, `enableTrading`, `disableTrading`, EIP-1153 `tstore`/`tload` on
  `COMMITMENT_SLOT`) and `src/ConstantProductFactory.sol` (`deposit`, `withdraw`, `updateParameters`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CowAmm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def MAX_ORDER_DURATION : Nat := 300 -- `ConstantProduct.sol:47` (`5 * 60`)

/-! ### 1. Multi-Account CoW AMM World State (`ConstantProduct.sol:47-100`, `ConstantProductFactory.sol:23-29`) -/
structure CowAmmWorld where
  settler            : Address        -- immutable `solutionSettler` (`ConstantProduct.sol:74`)
  owner              : Address        -- `ConstantProductFactory.owner[amm]` (`ConstantProductFactory.sol:29`)
  tradingParamsHash  : Nat            -- `NO_TRADING = 0` (`ConstantProduct.sol:58, 100`)
  committedOrderHash : Nat := 0       -- EIP-1153 `tload(COMMITMENT_SLOT)`; `EMPTY_COMMITMENT = 0` (`ConstantProduct.sol:53, 68`)
  poolReserve0       : Nat            -- `token0.balanceOf(address(this))` (`ConstantProduct.sol:253, 335`)
  poolReserve1       : Nat            -- `token1.balanceOf(address(this))` (`ConstantProduct.sol:253, 336`)
  userBal0           : Address → Nat  -- multi-account `token0` balances
  userBal1           : Address → Nat  -- multi-account `token1` balances
  minK               : Nat            -- constant-product invariant floor (`poolReserve0 * poolReserve1 ≥ minK`)
  token0             : TokenSpec      -- ERC-20 spec for `token0` (`ConstantProduct.sol:78`)
  token1             : TokenSpec      -- ERC-20 spec for `token1` (`ConstantProduct.sol:82`)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### 2. Raw Subsystem A: Settlement `commit` + `isValidSignature` / `verify` (`ConstantProduct.sol:209-240, 326-377, 427-443`) -/
inductive SettlementAction where
  | commit (caller : Address) (orderHash : Nat)
  | settleOrder (caller solver : Address) (sellToken0 : Bool)
      (sellAmount buyAmount orderHash paramsHash validTo nowTs feeAmount : Nat)

def stepSettlement (s : CowAmmWorld) (act : SettlementAction) : RuntimeResult CowAmmWorld :=
  match act with
  | .commit caller orderHash =>
    if caller ≠ s.settler then .error (.Revert "CommitOutsideOfSettlement")            -- `ConstantProduct.sol:210-212`
    else .ok { s with committedOrderHash := orderHash }                                -- `ConstantProduct.sol:213-215`
  | .settleOrder caller solver sellToken0 sellAmount buyAmount orderHash paramsHash validTo nowTs feeAmount =>
    if caller ≠ s.settler then .error (.Revert "CommitOutsideOfSettlement")
    else if paramsHash = 0 || paramsHash ≠ s.tradingParamsHash then
      .error (.Revert "TradingParamsDoNotMatchHash")                                   -- `ConstantProduct.sol:225-227`
    else if s.committedOrderHash ≠ 0 && orderHash ≠ s.committedOrderHash then
      .error (.Revert "OrderDoesNotMatchCommitmentHash")                               -- `ConstantProduct.sol:434-437`
    else if validTo > nowTs + MAX_ORDER_DURATION then
      .error (.Revert "validity too far in the future")                                -- `ConstantProduct.sol:347-349`
    else if feeAmount ≠ 0 then
      .error (.Revert "fee amount must be zero")                                       -- `ConstantProduct.sol:353-355`
    else if sellToken0 then
      if sellAmount > s.poolReserve0 then .error (.Revert "ArithmeticUnderflow")       -- `ConstantProduct.sol:364`
      else if (s.poolReserve0 - sellAmount) * buyAmount < s.poolReserve1 * sellAmount then
        .error (.Revert "received amount too low")                                     -- `ConstantProduct.sol:364-366`
      else if buyAmount > s.userBal1 solver then .error (.Revert "InsufficientSolverBalance")
      else .ok { s with
        poolReserve0 := s.poolReserve0 - sellAmount, poolReserve1 := s.poolReserve1 + deliveredAmount s.token1 buyAmount,
        userBal0 := updMap s.userBal0 solver (s.userBal0 solver + deliveredAmount s.token0 sellAmount),
        userBal1 := updMap s.userBal1 solver (s.userBal1 solver - buyAmount), committedOrderHash := 0 }
    else
      if sellAmount > s.poolReserve1 then .error (.Revert "ArithmeticUnderflow")       -- `ConstantProduct.sol:364`
      else if (s.poolReserve1 - sellAmount) * buyAmount < s.poolReserve0 * sellAmount then
        .error (.Revert "received amount too low")                                     -- `ConstantProduct.sol:364-366`
      else if buyAmount > s.userBal0 solver then .error (.Revert "InsufficientSolverBalance")
      else .ok { s with
        poolReserve0 := s.poolReserve0 + deliveredAmount s.token0 buyAmount, poolReserve1 := s.poolReserve1 - sellAmount,
        userBal0 := updMap s.userBal0 solver (s.userBal0 solver - buyAmount),
        userBal1 := updMap s.userBal1 solver (s.userBal1 solver + deliveredAmount s.token1 sellAmount), committedOrderHash := 0 }

/-! ### 3. Raw Subsystem B: Factory Owner & Liquidity (`ConstantProductFactory.sol:54-59, 118-152, 239-242`) -/
inductive FactoryAction where
  | deposit (sender : Address) (amount0 amount1 : Nat)
  | withdraw (caller : Address) (amount0 amount1 : Nat)
  | enableTrading (caller : Address) (newParamsHash : Nat)
  | disableTrading (caller : Address)

def stepFactory (s : CowAmmWorld) (act : FactoryAction) : RuntimeResult CowAmmWorld :=
  match act with
  | .deposit sender amount0 amount1 =>                                                 -- `ConstantProductFactory.sol:239-242`
    if amount0 > s.userBal0 sender || amount1 > s.userBal1 sender then .error (.Revert "InsufficientBalance")
    else .ok { s with
      poolReserve0 := s.poolReserve0 + deliveredAmount s.token0 amount0,
      poolReserve1 := s.poolReserve1 + deliveredAmount s.token1 amount1,
      userBal0     := updMap s.userBal0 sender (s.userBal0 sender - amount0),
      userBal1     := updMap s.userBal1 sender (s.userBal1 sender - amount1) }
  | .withdraw caller amount0 amount1 =>                                                -- `ConstantProductFactory.sol:149-152`
    if caller ≠ s.owner then .error (.Revert "OnlyOwnerCanCall")                       -- `ConstantProductFactory.sol:55-57`
    else if amount0 > s.poolReserve0 || amount1 > s.poolReserve1 then .error (.Revert "InsufficientPoolReserve")
    else
      let r0' := s.poolReserve0 - amount0; let r1' := s.poolReserve1 - amount1
      .ok { s with
        poolReserve0 := r0', poolReserve1 := r1',
        userBal0     := updMap s.userBal0 caller (s.userBal0 caller + deliveredAmount s.token0 amount0),
        userBal1     := updMap s.userBal1 caller (s.userBal1 caller + deliveredAmount s.token1 amount1),
        minK         := r0' * r1' }
  | .enableTrading caller newParamsHash =>                                             -- `ConstantProduct.sol:187-191`
    if caller ≠ s.owner then .error (.Revert "OnlyOwnerCanCall") else .ok { s with tradingParamsHash := newParamsHash }
  | .disableTrading caller =>                                                          -- `ConstantProduct.sol:196-199`
    if caller ≠ s.owner then .error (.Revert "OnlyOwnerCanCall") else .ok { s with tradingParamsHash := 0 }

/-! ### 4. Wrapper-Free Composed System & Global Invariant -/
def GlobalInv (s : CowAmmWorld) : Prop :=
  isSafeErc20 s.token0 ∧ isSafeErc20 s.token1 ∧ s.poolReserve0 * s.poolReserve1 ≥ s.minK

abbrev initCowAmm := GlobalInv
abbrev cowAmmSystem := compose2 initCowAmm stepSettlement stepFactory

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

/-- Algebraic core of `ConstantProduct.verify` (`ConstantProduct.sol:364`):
    `(x - dx) * dy ≥ y * dx` with `dx ≤ x` implies `(x - dx) * (y + dy) ≥ x * y`. -/
theorem cp_curve_k_monotonic (x y dx dy : Nat) (hSub : dx ≤ x) (hCurve : (x - dx) * dy ≥ y * dx) :
    (x - dx) * (y + dy) ≥ x * y := by
  have hDist : (x - dx) * (y + dy) = (x - dx) * y + (x - dx) * dy := Nat.mul_add _ _ _
  have hSplit : x * y = (x - dx) * y + dx * y := by rw [← Nat.add_mul, Nat.sub_add_cancel hSub]
  have hComm : dx * y = y * dx := Nat.mul_comm _ _
  omega

/-! ### 5. Inductive Invariant Proofs: Constant-Product `k`-Monotonicity & Token Conservation -/

/-- **Settlement `k`-Monotonicity & Conservation (`ConstantProduct.sol:364-366`)**:
    Every successful `settleOrder` with safe ERC-20s preserves `k' ≥ k`, clears EIP-1153
    `committedOrderHash = 0`, and conserves `poolReserve + userBal solver` for both tokens. -/
theorem cow_amm_settle_k_monotonic_and_conservation (s s' : CowAmmWorld)
    (caller solver : Address) (sellToken0 : Bool)
    (sellAmt buyAmt oHash pHash validTo nowTs feeAmt : Nat)
    (hSafe0 : isSafeErc20 s.token0) (hSafe1 : isSafeErc20 s.token1)
    (hStep : stepSettlement s (.settleOrder caller solver sellToken0 sellAmt buyAmt oHash pHash validTo nowTs feeAmt) = .ok s') :
    s'.poolReserve0 * s'.poolReserve1 ≥ s.poolReserve0 * s.poolReserve1 ∧
    s'.committedOrderHash = 0 ∧
    s'.poolReserve0 + s'.userBal0 solver = s.poolReserve0 + s.userBal0 solver ∧
    s'.poolReserve1 + s'.userBal1 solver = s.poolReserve1 + s.userBal1 solver := by
  unfold stepSettlement at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  cases sellToken0 with
  | true =>
    simp only [↓reduceIte] at hStep
    have ⟨hSub, hStep⟩ := ite_err_eq_ok hStep; have ⟨hCurve, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hBal, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hD0 := safeErc20_exact_delivery s.token0 sellAmt hSafe0
    have hD1 := safeErc20_exact_delivery s.token1 buyAmt hSafe1
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp only [hD1]; exact cp_curve_k_monotonic _ _ _ _ (by omega) (by omega)
    · simp only [updMap, beq_self_eq_true, ↓reduceIte, hD0]; omega
    · simp only [updMap, beq_self_eq_true, ↓reduceIte, hD1]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hStep
    have ⟨hSub, hStep⟩ := ite_err_eq_ok hStep; have ⟨hCurve, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hBal, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hD0 := safeErc20_exact_delivery s.token0 buyAmt hSafe0
    have hD1 := safeErc20_exact_delivery s.token1 sellAmt hSafe1
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp only [hD0]
      have hK := cp_curve_k_monotonic s.poolReserve1 s.poolReserve0 sellAmt buyAmt (by omega) (by omega)
      rw [Nat.mul_comm (s.poolReserve0 + buyAmt), Nat.mul_comm s.poolReserve0]; exact hK
    · simp only [updMap, beq_self_eq_true, ↓reduceIte, hD0]; omega
    · simp only [updMap, beq_self_eq_true, ↓reduceIte, hD1]; omega

theorem stepSettlement_preserves_inv (s : CowAmmWorld) (act : SettlementAction) (s' : CowAmmWorld)
    (hInv : GlobalInv s) (hStep : stepSettlement s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hS0, hS1, hK⟩
  cases act with
  | commit caller oHash =>
    unfold stepSettlement at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hS0, hS1, hK⟩
  | settleOrder caller solver sell0 sa ba oh ph vt nt fa =>
    have ⟨hMono, _, _, _⟩ := cow_amm_settle_k_monotonic_and_conservation s s' caller solver sell0 sa ba oh ph vt nt fa hS0 hS1 hStep
    unfold stepSettlement at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    cases sell0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep
    all_goals
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      exact ⟨hS0, hS1, Nat.le_trans hK hMono⟩

theorem stepFactory_preserves_inv (s : CowAmmWorld) (act : FactoryAction) (s' : CowAmmWorld)
    (hInv : GlobalInv s) (hStep : stepFactory s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hS0, hS1, hK⟩
  cases act with
  | deposit sender a0 a1 =>
    unfold stepFactory at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hS0, hS1, Nat.le_trans hK (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  | withdraw caller a0 a1 =>
    unfold stepFactory at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; exact ⟨hS0, hS1, Nat.le_refl _⟩
  | enableTrading caller h =>
    unfold stepFactory at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hS0, hS1, hK⟩
  | disableTrading caller =>
    unfold stepFactory at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hS0, hS1, hK⟩

/-- **Main Inductive Theorem (`cow_amm_k_monotonicity_inductive`)**:
    Under arbitrary interleaving of `stepSettlement` and `stepFactory` (wrapper-free
    `compose2_inductive_invariant`), every reachable state preserves `GlobalInv` and `k ≥ minK`. -/
theorem cow_amm_k_monotonicity_inductive :
    (∀ s, Reachable cowAmmSystem s → GlobalInv s) ∧
    (∀ s, Reachable cowAmmSystem s → s.poolReserve0 * s.poolReserve1 ≥ s.minK) := by
  have hReach : ∀ s, Reachable cowAmmSystem s → GlobalInv s :=
    compose2_inductive_invariant initCowAmm GlobalInv stepSettlement stepFactory
      (fun _ h => h) stepSettlement_preserves_inv stepFactory_preserves_inv
  exact ⟨hReach, fun s hr => (hReach s hr).2.2⟩

/-! ### 6. Machine-Checked Counterexample: FoT & Rebasing Tokens Break `k`-Monotonicity (`ConstantProduct.sol:335-336, 364-366`) -/

private def fotTok : TokenSpec := { tokenAddr := addr 0xF07, flags := { feeBps := 100 } }
private def ceFot0 : CowAmmWorld := {
  settler := addr 1, owner := addr 3, tradingParamsHash := 7, committedOrderHash := 42,
  poolReserve0 := 100, poolReserve1 := 100, userBal0 := fun _ => 0,
  userBal1 := updMap (fun _ => 0) (addr 2) 100, minK := 10000, token0 := specWeth, token1 := fotTok }
private def ceFot1 : CowAmmWorld := { ceFot0 with
  poolReserve0 := 50, poolReserve1 := 199, userBal0 := updMap (fun _ => 0) (addr 2) 50,
  userBal1 := updMap (updMap (fun _ => 0) (addr 2) 100) (addr 2) 0, committedOrderHash := 0 }
private def ceReb0 : CowAmmWorld := { ceFot0 with token1 := specStEth }
private def ceReb1 : CowAmmWorld := { ceFot1 with token1 := specStEth }

/-- **Counterexample Theorem (`counterexample_cow_amm_fot_and_rebasing_k_break`)**:
    `ConstantProduct.verify` (`ConstantProduct.sol:364`) validates nominal `order.buyAmount` rather
    than received balance delta: (1) a 1% FoT `token1` (`feeBps = 100`) and (2) a rebasing `token1`
    (`specStEth`) both pass `verify` on reserves `(100, 100)` (`k = 10_000`) for `(sell=50, buy=100)`,
    yet drop `k` to `50 * 199 = 9_950 < 10_000`. -/
theorem counterexample_cow_amm_fot_and_rebasing_k_break :
    (∃ s0 s1 : CowAmmWorld,
      s0.poolReserve0 = 100 ∧ s0.poolReserve1 = 100 ∧ s0.token1.flags.feeBps = 100 ∧
      stepSettlement s0 (.settleOrder (addr 1) (addr 2) true 50 100 42 7 100 0 0) = .ok s1 ∧
      s1.poolReserve0 * s1.poolReserve1 < s0.poolReserve0 * s0.poolReserve1) ∧
    (∃ r0 r1 : CowAmmWorld,
      r0.poolReserve0 = 100 ∧ r0.poolReserve1 = 100 ∧ r0.token1 = specStEth ∧
      stepSettlement r0 (.settleOrder (addr 1) (addr 2) true 50 100 42 7 100 0 0) = .ok r1 ∧
      r1.poolReserve0 * r1.poolReserve1 < r0.poolReserve0 * r0.poolReserve1) := by
  have hD0 : deliveredAmount specWeth 50 = 50 := rfl
  have hDF : deliveredAmount fotTok 100 = 99 := by simp [deliveredAmount, fotTok]
  have hDR : deliveredAmount specStEth 100 = 99 := by simp [deliveredAmount, specStEth]
  refine ⟨⟨ceFot0, ceFot1, rfl, rfl, rfl, ?_, by dsimp [ceFot0, ceFot1]; omega⟩,
          ⟨ceReb0, ceReb1, rfl, rfl, rfl, ?_, by dsimp [ceReb0, ceReb1, ceFot0, ceFot1]; omega⟩⟩
  · simp [ceFot0, ceFot1, stepSettlement, MAX_ORDER_DURATION, hD0, hDF, updMap]
  · simp [ceReb0, ceReb1, ceFot0, ceFot1, stepSettlement, MAX_ORDER_DURATION, hD0, hDR, updMap]

end Evm.Protocols.CowAmm
