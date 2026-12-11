/-
  Evm/Protocols/BalancerV3/Global.lean — Formal Verification of Balancer V3 (`Vault.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/balancer-v3/pkg/vault/contracts/`):
    - `Vault.sol:3`: `pragma solidity ^0.8.24` (EIP-1153 `TLOAD`/`TSTORE`, Cancun hardfork)
    - `Vault.sol:96-135`: `modifier transient()` (`_nonZeroDeltaCount().tload() != 0` -> `BalanceNotSettled`) & `unlock`
    - `Vault.sol:138-163`: `settle(token, amountHint)` (`_supplyCredit`) & `sendTo(token, to, amount)` (`_takeDebt`)
    - `Vault.sol:197-500`: `swap` / `_swap` (`onlyWhenUnlocked`, `_takeDebt(tokenIn)`, `_supplyCredit(tokenOut)`)
    - `Vault.sol:507-1045`: `addLiquidity` / `_addLiquidity` & `removeLiquidity` / `_removeLiquidity`
    - `VaultCommon.sol:52-120`: `onlyWhenUnlocked` / `_ensureUnlocked`, `_supplyCredit`, `_takeDebt`, `_accountDelta`
  Composes raw `stepUnlockSession` + `stepPoolLiquidity` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.BalancerV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

/-- Global Balancer V3 singleton transient-accounting Vault state (`Vault.sol`, `VaultCommon.sol`). -/
structure BalancerV3World where
  vaultBal0 : Nat       -- `_reservesOf[token0]` / `token0.balanceOf(vault)` (`Vault.sol:139-141, 160`)
  vaultBal1 : Nat       -- `_reservesOf[token1]` / `token1.balanceOf(vault)` (`Vault.sol:139-141, 160`)
  poolBal0  : Nat       -- `_poolTokenBalances[pool][0]` raw balance (`Vault.sol:466-488, 750-758, 1014-1022`)
  poolBal1  : Nat       -- `_poolTokenBalances[pool][1]` raw balance (`Vault.sol:466-488, 750-758, 1014-1022`)
  delta0    : Int       -- EIP-1153 `_tokenDeltas().tGet(token0)` (`> 0` debt, `< 0` credit, `VaultCommon.sol:98-120`)
  delta1    : Int       -- EIP-1153 `_tokenDeltas().tGet(token1)` (`VaultCommon.sol:98-120`)
  unlocked  : Bool      -- EIP-1153 `_isUnlocked().tload()` (`Vault.sol:97-111`, `VaultCommon.sol:58`)
  token0    : TokenSpec -- Pool token 0 ERC-20 specification
  token1    : TokenSpec -- Pool token 1 ERC-20 specification

/-- EIP-1153 `_nonZeroDeltaCount().tload()` (`Vault.sol:107`, `VaultCommon.sol:108-116`). -/
def nonZeroDeltaCount (s : BalancerV3World) : Nat :=
  (if s.delta0 == 0 then 0 else 1) + (if s.delta1 == 0 then 0 else 1)

inductive UnlockSessionAction where
  | enterUnlock                          -- `unlock` entry (`Vault.sol:96-101, 133-135`)
  | swap0To1 (amountIn amountOut : Nat)  -- `swap` token0 -> token1 (`Vault.sol:197-291, 450-475`)
  | swap1To0 (amountIn amountOut : Nat)  -- `swap` token1 -> token0 (`Vault.sol:197-291, 450-475`)
  | settle0 (amount amountHint : Nat)    -- `settle(token0, amountHint)` (`Vault.sol:138-155`)
  | settle1 (amount amountHint : Nat)    -- `settle(token1, amountHint)` (`Vault.sol:138-155`)
  | sendTo0 (amount : Nat)               -- `sendTo(token0, to, amount)` (`Vault.sol:158-163`)
  | sendTo1 (amount : Nat)               -- `sendTo(token1, to, amount)` (`Vault.sol:158-163`)
  | exitUnlock                           -- `unlock` exit (`Vault.sol:106-112`, `BalanceNotSettled`)
  deriving DecidableEq, Repr

inductive PoolLiquidityAction where
  | addLiquidity (amt0 amt1 : Nat)       -- `addLiquidity` (`Vault.sol:507-774`)
  | removeLiquidity (amt0 amt1 : Nat)    -- `removeLiquidity` (`Vault.sol:781-1045`)
  deriving DecidableEq, Repr

/-- Subsystem A: raw EIP-1153 transient unlock session (`enterUnlock`/`swap`/`settle`/`sendTo`/`exitUnlock`). -/
def stepUnlockSession (s : BalancerV3World) (act : UnlockSessionAction) : RuntimeResult BalancerV3World :=
  match act with
  | .enterUnlock =>
      if s.unlocked then .error (.Revert "AlreadyUnlocked")
      else .ok { s with unlocked := true }
  | .swap0To1 amountIn amountOut =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")  -- `VaultCommon.sol:58-60`
      else if amountIn == 0 then .error (.Revert "AmountGivenZero")  -- `Vault.sol:207-209`
      else if amountOut > s.poolBal1 then .error (.Revert "PoolBalanceUnderflow")  -- `Vault.sol:473`
      else
        .ok { s with
          poolBal0 := s.poolBal0 + amountIn, poolBal1 := s.poolBal1 - amountOut
          delta0 := s.delta0 + (amountIn : Int), delta1 := s.delta1 - (amountOut : Int) }
  | .swap1To0 amountIn amountOut =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")
      else if amountIn == 0 then .error (.Revert "AmountGivenZero")
      else if amountOut > s.poolBal0 then .error (.Revert "PoolBalanceUnderflow")
      else
        .ok { s with
          poolBal0 := s.poolBal0 - amountOut, poolBal1 := s.poolBal1 + amountIn
          delta0 := s.delta0 - (amountOut : Int), delta1 := s.delta1 + (amountIn : Int) }
  | .settle0 amount amountHint =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")  -- `Vault.sol:138`
      else
        let delivered := deliveredAmount s.token0 amount
        let credit := min delivered amountHint  -- `Vault.sol:142-154`
        .ok { s with vaultBal0 := s.vaultBal0 + delivered, delta0 := s.delta0 - (credit : Int) }
  | .settle1 amount amountHint =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")
      else
        let delivered := deliveredAmount s.token1 amount
        let credit := min delivered amountHint
        .ok { s with vaultBal1 := s.vaultBal1 + delivered, delta1 := s.delta1 - (credit : Int) }
  | .sendTo0 amount =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")  -- `Vault.sol:158`
      else if amount > s.vaultBal0 then .error .InsufficientBalance  -- `Vault.sol:160`
      else .ok { s with vaultBal0 := s.vaultBal0 - amount, delta0 := s.delta0 + (amount : Int) }
  | .sendTo1 amount =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")
      else if amount > s.vaultBal1 then .error .InsufficientBalance
      else .ok { s with vaultBal1 := s.vaultBal1 - amount, delta1 := s.delta1 + (amount : Int) }
  | .exitUnlock =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")
      else if nonZeroDeltaCount s != 0 then .error (.Revert "BalanceNotSettled")  -- `Vault.sol:107-109`
      else .ok { s with unlocked := false }

/-- Subsystem B: raw pool liquidity actions (`addLiquidity` `Vault.sol:507-774`, `removeLiquidity` `Vault.sol:781-1045`). -/
def stepPoolLiquidity (s : BalancerV3World) (act : PoolLiquidityAction) : RuntimeResult BalancerV3World :=
  match act with
  | .addLiquidity amt0 amt1 =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")  -- `Vault.sol:511`
      else
        .ok { s with
          poolBal0 := s.poolBal0 + amt0, poolBal1 := s.poolBal1 + amt1
          delta0 := s.delta0 + (amt0 : Int), delta1 := s.delta1 + (amt1 : Int) }
  | .removeLiquidity amt0 amt1 =>
      if !s.unlocked then .error (.Revert "VaultIsNotUnlocked")  -- `Vault.sol:785`
      else if amt0 > s.poolBal0 then .error (.Revert "PoolBalanceUnderflow")  -- `Vault.sol:1016`
      else if amt1 > s.poolBal1 then .error (.Revert "PoolBalanceUnderflow")
      else
        .ok { s with
          poolBal0 := s.poolBal0 - amt0, poolBal1 := s.poolBal1 - amt1
          delta0 := s.delta0 - (amt0 : Int), delta1 := s.delta1 - (amt1 : Int) }

/-- Global transient-delta conservation & Vault solvency invariant. -/
def BalancerV3GlobalInv (s : BalancerV3World) : Prop :=
  ((s.vaultBal0 : Int) + s.delta0 ≥ (s.poolBal0 : Int)) ∧
  ((s.vaultBal1 : Int) + s.delta1 ≥ (s.poolBal1 : Int)) ∧
  (s.unlocked = false → s.delta0 = 0 ∧ s.delta1 = 0)

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

private theorem unlocked_true_of_not_bang {b : Bool} (h : ¬ ((!b) = true)) : b = true := by
  cases b <;> simp_all

theorem stepUnlockSession_preserves_inv (s : BalancerV3World) (act : UnlockSessionAction) (s' : BalancerV3World)
    (hInv : BalancerV3GlobalInv s) (hStep : stepUnlockSession s act = .ok s') : BalancerV3GlobalInv s' := by
  rcases hInv with ⟨h0, h1, _⟩
  cases act with
  | enterUnlock =>
      simp only [stepUnlockSession] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨h0, h1, fun h => by cases h⟩
  | swap0To1 amtIn amtOut =>
      simp only [stepUnlockSession] at hStep
      rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hOut, hStep⟩; injection hStep with hEq; subst hEq
      have hUnl := unlocked_true_of_not_bang hU
      dsimp [BalancerV3GlobalInv]; exact ⟨by omega, by omega, fun h => by rw [hUnl] at h; cases h⟩
  | swap1To0 amtIn amtOut =>
      simp only [stepUnlockSession] at hStep
      rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hOut, hStep⟩; injection hStep with hEq; subst hEq
      have hUnl := unlocked_true_of_not_bang hU
      dsimp [BalancerV3GlobalInv]; exact ⟨by omega, by omega, fun h => by rw [hUnl] at h; cases h⟩
  | settle0 amt hint =>
      simp only [stepUnlockSession] at hStep; rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩
      injection hStep with hEq; subst hEq; have hUnl := unlocked_true_of_not_bang hU
      have hMin := Nat.min_le_left (deliveredAmount s.token0 amt) hint
      dsimp [BalancerV3GlobalInv]; exact ⟨by omega, h1, fun h => by rw [hUnl] at h; cases h⟩
  | settle1 amt hint =>
      simp only [stepUnlockSession] at hStep; rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩
      injection hStep with hEq; subst hEq; have hUnl := unlocked_true_of_not_bang hU
      have hMin := Nat.min_le_left (deliveredAmount s.token1 amt) hint
      dsimp [BalancerV3GlobalInv]; exact ⟨h0, by omega, fun h => by rw [hUnl] at h; cases h⟩
  | sendTo0 amt =>
      simp only [stepUnlockSession] at hStep
      rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; have hUnl := unlocked_true_of_not_bang hU
      dsimp [BalancerV3GlobalInv]; exact ⟨by omega, h1, fun h => by rw [hUnl] at h; cases h⟩
  | sendTo1 amt =>
      simp only [stepUnlockSession] at hStep
      rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; have hUnl := unlocked_true_of_not_bang hU
      dsimp [BalancerV3GlobalInv]; exact ⟨h0, by omega, fun h => by rw [hUnl] at h; cases h⟩
  | exitUnlock =>
      simp only [stepUnlockSession] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCnt, hStep⟩
      injection hStep with hEq; subst hEq
      have hZero : nonZeroDeltaCount s = 0 := by
        cases h : (nonZeroDeltaCount s != 0)
        · simpa [bne] using h
        · exact absurd h hCnt
      have hd0 : s.delta0 = 0 := by
        unfold nonZeroDeltaCount at hZero; by_cases h : s.delta0 = 0
        · exact h
        · have : (s.delta0 == 0) = false := beq_false_of_ne h; simp [this] at hZero
      have hd1 : s.delta1 = 0 := by
        unfold nonZeroDeltaCount at hZero; by_cases h : s.delta1 = 0
        · exact h
        · have : (s.delta1 == 0) = false := beq_false_of_ne h; simp [this] at hZero
      exact ⟨h0, h1, fun _ => ⟨hd0, hd1⟩⟩

theorem stepPoolLiquidity_preserves_inv (s : BalancerV3World) (act : PoolLiquidityAction) (s' : BalancerV3World)
    (hInv : BalancerV3GlobalInv s) (hStep : stepPoolLiquidity s act = .ok s') : BalancerV3GlobalInv s' := by
  rcases hInv with ⟨h0, h1, _⟩
  cases act with
  | addLiquidity amt0 amt1 =>
      simp only [stepPoolLiquidity] at hStep; rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩
      injection hStep with hEq; subst hEq; have hUnl := unlocked_true_of_not_bang hU
      dsimp [BalancerV3GlobalInv]; exact ⟨by omega, by omega, fun h => by rw [hUnl] at h; cases h⟩
  | removeLiquidity amt0 amt1 =>
      simp only [stepPoolLiquidity] at hStep
      rcases ite_err_eq_ok hStep with ⟨hU, hStep⟩; rcases ite_err_eq_ok hStep with ⟨h0le, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨h1le, hStep⟩; injection hStep with hEq; subst hEq
      have hUnl := unlocked_true_of_not_bang hU
      dsimp [BalancerV3GlobalInv]; exact ⟨by omega, by omega, fun h => by rw [hUnl] at h; cases h⟩

def balancerV3System (init : BalancerV3World → Prop) :
    EvmSystem BalancerV3World (Action2 UnlockSessionAction PoolLiquidityAction) :=
  compose2 init stepUnlockSession stepPoolLiquidity

/-- **Theorem 1 (Transient-Delta Conservation & Vault Solvency — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepUnlockSession` and `stepPoolLiquidity`, `BalancerV3GlobalInv`
    holds for every reachable state, and upon exiting `unlock` (`delta0 = 0 ∧ delta1 = 0`),
    the Vault is strictly solvent (`vaultBal0 ≥ poolBal0 ∧ vaultBal1 ≥ poolBal1`). -/
theorem balancerv3_solvency_inductive (init : BalancerV3World → Prop)
    (hInit : ∀ s, init s → BalancerV3GlobalInv s) :
    ∀ s, Reachable (balancerV3System init) s →
      BalancerV3GlobalInv s ∧ (s.delta0 = 0 ∧ s.delta1 = 0 → s.vaultBal0 ≥ s.poolBal0 ∧ s.vaultBal1 ≥ s.poolBal1) := by
  intro s hReach
  have hInv := compose2_inductive_invariant init BalancerV3GlobalInv stepUnlockSession stepPoolLiquidity
    hInit stepUnlockSession_preserves_inv stepPoolLiquidity_preserves_inv s hReach
  exact ⟨hInv, fun ⟨hd0, hd1⟩ => by rcases hInv with ⟨h0, h1, _⟩; omega⟩

/-- Concrete witness: solvent locked Vault with rebasing `stETH` (`token0`) and standard `WETH` (`token1`). -/
def rebasingBalancerVault : BalancerV3World :=
  { vaultBal0 := 1000, vaultBal1 := 1000, poolBal0 := 1000, poolBal1 := 1000
    delta0 := 0, delta1 := 0, unlocked := false
    token0 := Evm.Protocols.TokenRisk.specStEth, token1 := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Real Seam / Counterexample — Transient-Delta Unsettled Exit & Rebasing `settle` Short-Delivery)**:
    (1) Mid-unlock after `swap0To1 100 90`, `unlocked = true` and `vaultBal0 = 1000 < 1100 = poolBal0`
        (unbalanced transient delta exposes unguarded external views), while `exitUnlock` reverts `BalanceNotSettled`.
    (2) After `sendTo1 90` and `settle0 100 100` with rebasing `stETH`, 1-wei short-delivery (`delivered = 99`)
        leaves `delta0 = 1`, `vaultBal0 = 1099 < 1100 = poolBal0`, and `exitUnlock` STILL reverts `BalanceNotSettled`. -/
theorem counterexample_balancerv3_transient_delta_and_rebasing_seam :
    ∃ s1 s2 s3 s4,
      BalancerV3GlobalInv rebasingBalancerVault ∧
      stepUnlockSession rebasingBalancerVault .enterUnlock = .ok s1 ∧
      stepUnlockSession s1 (.swap0To1 100 90) = .ok s2 ∧
      s2.unlocked = true ∧ s2.vaultBal0 < s2.poolBal0 ∧
      stepUnlockSession s2 .exitUnlock = .error (.Revert "BalanceNotSettled") ∧
      stepUnlockSession s2 (.sendTo1 90) = .ok s3 ∧
      stepUnlockSession s3 (.settle0 100 100) = .ok s4 ∧
      s4.delta0 = 1 ∧ s4.vaultBal0 < s4.poolBal0 ∧
      stepUnlockSession s4 .exitUnlock = .error (.Revert "BalanceNotSettled") := by
  let s1 : BalancerV3World := { rebasingBalancerVault with unlocked := true }
  let s2 : BalancerV3World := { s1 with poolBal0 := 1100, poolBal1 := 910, delta0 := 100, delta1 := -90 }
  let s3 : BalancerV3World := { s2 with vaultBal1 := 910, delta1 := 0 }
  let s4 : BalancerV3World := { s3 with vaultBal0 := 1099, delta0 := 1 }
  refine ⟨s1, s2, s3, s4, ⟨by decide, by decide, fun _ => ⟨rfl, rfl⟩⟩,
    rfl, rfl, rfl, by decide, rfl, rfl, ?_, rfl, by decide, rfl⟩
  simp [s3, s4, s2, s1, rebasingBalancerVault, stepUnlockSession, deliveredAmount,
        Evm.Protocols.TokenRisk.specStEth]

end Evm.Protocols.BalancerV3
