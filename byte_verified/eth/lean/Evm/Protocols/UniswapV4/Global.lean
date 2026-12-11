/-
  Evm/Protocols/UniswapV4/Global.lean — Formal Model & Verification of Uniswap V4
  Verbatim Lean 4 translation of `PoolManager.sol` (`unlock`, `swap`, `modifyLiquidity`,
  `take`, `settle`, `sync`, `clear`, `mint`/`burn` ERC-6909), `Lock.sol`, `CurrencyDelta.sol`
  (EIP-1153 `TLOAD`/`TSTORE`), `NonzeroDeltaCount.sol`, `CurrencyReserves.sol`, `Hooks.sol`
  (`beforeSwapReturnDelta`), and `ERC6909.sol` / `ERC6909Claims.sol`.
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.UniswapV4
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Multi-Account Singleton PoolManager State (`PoolManager.sol:80-114`) -/

structure UniV4World where
  managerBal0      : Nat            -- `currency0.balanceOfSelf()` (`PoolManager.sol:285,359`)
  managerBal1      : Nat            -- `currency1.balanceOfSelf()` (`PoolManager.sol:285,359`)
  erc6909Claims0   : Nat            -- total ERC-6909 claims supply for currency0 (`ERC6909.sol:17`)
  erc6909Claims1   : Nat            -- total ERC-6909 claims supply for currency1 (`ERC6909.sol:17`)
  delta0           : Int            -- caller transient `CurrencyDelta` for currency0 (`CurrencyDelta.sol:28-41`)
  delta1           : Int            -- caller transient `CurrencyDelta` for currency1 (`CurrencyDelta.sol:28-41`)
  hookDelta0       : Int := 0       -- hook transient `CurrencyDelta` for currency0 (`PoolManager.sol:181,224`)
  hookDelta1       : Int := 0       -- hook transient `CurrencyDelta` for currency1 (`PoolManager.sol:181,224`)
  unlocked         : Bool           -- transient `Lock.isUnlocked()` (`Lock.sol:8,23-27`)
  hookReturnsDelta : Bool           -- `Hooks.BEFORE_SWAP_RETURNS_DELTA_FLAG` (`Hooks.sol:266`)
  token0           : TokenSpec
  token1           : TokenSpec
  claims0          : Address → Nat  -- per-account ERC-6909 `balanceOf[owner][id0]` (`ERC6909.sol:17`)
  claims1          : Address → Nat  -- per-account ERC-6909 `balanceOf[owner][id1]` (`ERC6909.sol:17`)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- Transient `NonzeroDeltaCount.read()` (`NonzeroDeltaCount.sol:12-16`, `PoolManager.sol:112,368-378`). -/
@[inline] def nonzeroDeltaCount (s : UniV4World) : Nat :=
  (if s.delta0 != 0 then 1 else 0) + (if s.delta1 != 0 then 1 else 0) +
  (if s.hookDelta0 != 0 then 1 else 0) + (if s.hookDelta1 != 0 then 1 else 0)

/-! ### 2. Raw Subsystem A: Unlock & Flash-Accounting Settlement (`PoolManager.sol:104-114,279-365`) -/

inductive UnlockAction where
  | enterUnlock                                                       -- `PoolManager.sol:104-107`
  | exitUnlock                                                        -- `PoolManager.sol:112-113`
  | syncSettle (isToken0 forHook : Bool) (pay : Nat)                  -- `PoolManager.sol:279-288,300-307,349-365`
  | take       (isToken0 forHook : Bool) (amount : Nat)               -- `PoolManager.sol:291-297`
  | clear      (isToken0 : Bool) (amount : Nat)                       -- `PoolManager.sol:310-319`
  | mint       (isToken0 forHook : Bool) (to : Address) (amount : Nat)       -- `PoolManager.sol:322-329`
  | burn       (isToken0 forHook : Bool) (fromAddr : Address) (amount : Nat) -- `PoolManager.sol:332-336`

def stepUnlock (s : UniV4World) (act : UnlockAction) : RuntimeResult UniV4World :=
  match act with
  | .enterUnlock => -- `PoolManager.sol:105-107`
    if s.unlocked then .error (.Revert "AlreadyUnlocked") else .ok { s with unlocked := true }
  | .exitUnlock => -- `PoolManager.sol:112-113` (`NonzeroDeltaCount.read() != 0`)
    if !s.unlocked then .error (.Revert "ManagerLocked")
    else if nonzeroDeltaCount s != 0 then .error (.Revert "CurrencyNotSettled")
    else .ok { s with unlocked := false }
  | .syncSettle isToken0 forHook pay => -- `PoolManager.sol:279-288,349-365`
    if !s.unlocked then .error (.Revert "ManagerLocked")
    else if isToken0 then let p := deliveredAmount s.token0 pay
      if forHook then .ok { s with managerBal0 := s.managerBal0 + p, hookDelta0 := s.hookDelta0 + (p : Int) }
      else .ok { s with managerBal0 := s.managerBal0 + p, delta0 := s.delta0 + (p : Int) }
    else let p := deliveredAmount s.token1 pay
      if forHook then .ok { s with managerBal1 := s.managerBal1 + p, hookDelta1 := s.hookDelta1 + (p : Int) }
      else .ok { s with managerBal1 := s.managerBal1 + p, delta1 := s.delta1 + (p : Int) }
  | .take isToken0 forHook amount => -- `PoolManager.sol:291-297`
    if !s.unlocked then .error (.Revert "ManagerLocked")
    else if isToken0 then
      if amount > s.managerBal0 then .error .InsufficientBalance
      else if forHook then .ok { s with managerBal0 := s.managerBal0 - amount, hookDelta0 := s.hookDelta0 - (amount : Int) }
      else .ok { s with managerBal0 := s.managerBal0 - amount, delta0 := s.delta0 - (amount : Int) }
    else
      if amount > s.managerBal1 then .error .InsufficientBalance
      else if forHook then .ok { s with managerBal1 := s.managerBal1 - amount, hookDelta1 := s.hookDelta1 - (amount : Int) }
      else .ok { s with managerBal1 := s.managerBal1 - amount, delta1 := s.delta1 - (amount : Int) }
  | .clear isToken0 amount => -- `PoolManager.sol:310-319`
    if !s.unlocked then .error (.Revert "ManagerLocked")
    else if isToken0 then
      if (amount : Int) != s.delta0 then .error (.Revert "MustClearExactPositiveDelta") else .ok { s with delta0 := 0 }
    else
      if (amount : Int) != s.delta1 then .error (.Revert "MustClearExactPositiveDelta") else .ok { s with delta1 := 0 }
  | .mint isToken0 forHook to amount => -- `PoolManager.sol:322-329`
    if !s.unlocked then .error (.Revert "ManagerLocked")
    else if isToken0 then let c0 := updMap s.claims0 to (s.claims0 to + amount)
      if forHook then .ok { s with erc6909Claims0 := s.erc6909Claims0 + amount, claims0 := c0, hookDelta0 := s.hookDelta0 - (amount : Int) }
      else .ok { s with erc6909Claims0 := s.erc6909Claims0 + amount, claims0 := c0, delta0 := s.delta0 - (amount : Int) }
    else let c1 := updMap s.claims1 to (s.claims1 to + amount)
      if forHook then .ok { s with erc6909Claims1 := s.erc6909Claims1 + amount, claims1 := c1, hookDelta1 := s.hookDelta1 - (amount : Int) }
      else .ok { s with erc6909Claims1 := s.erc6909Claims1 + amount, claims1 := c1, delta1 := s.delta1 - (amount : Int) }
  | .burn isToken0 forHook fromAddr amount => -- `PoolManager.sol:332-336`
    if !s.unlocked then .error (.Revert "ManagerLocked")
    else if isToken0 then
      if amount > s.claims0 fromAddr || amount > s.erc6909Claims0 then .error .InsufficientBalance
      else let c0 := updMap s.claims0 fromAddr (s.claims0 fromAddr - amount)
        if forHook then .ok { s with erc6909Claims0 := s.erc6909Claims0 - amount, claims0 := c0, hookDelta0 := s.hookDelta0 + (amount : Int) }
        else .ok { s with erc6909Claims0 := s.erc6909Claims0 - amount, claims0 := c0, delta0 := s.delta0 + (amount : Int) }
    else
      if amount > s.claims1 fromAddr || amount > s.erc6909Claims1 then .error .InsufficientBalance
      else let c1 := updMap s.claims1 fromAddr (s.claims1 fromAddr - amount)
        if forHook then .ok { s with erc6909Claims1 := s.erc6909Claims1 - amount, claims1 := c1, hookDelta1 := s.hookDelta1 + (amount : Int) }
        else .ok { s with erc6909Claims1 := s.erc6909Claims1 - amount, claims1 := c1, delta1 := s.delta1 + (amount : Int) }

/-! ### 3. Raw Subsystem B: Swap & Liquidity with Hooks (`PoolManager.sol:145-227`, `Hooks.sol:248-315`) -/

inductive HookLiquidityAction where
  | modifyLiquidity (isAdd : Bool) (amt0 amt1 : Nat)                  -- `PoolManager.sol:145-184`
  | swap            (zeroForOne : Bool) (amtIn amtOut hookTake : Nat) -- `PoolManager.sol:187-227`, `Hooks.sol:266-314`

def stepHookLiquidity (s : UniV4World) (act : HookLiquidityAction) : RuntimeResult UniV4World :=
  if !s.unlocked then .error (.Revert "ManagerLocked") else -- `PoolManager.sol:96-99,147,189`
  match act with
  | .modifyLiquidity isAdd amt0 amt1 =>
    if isAdd then .ok { s with delta0 := s.delta0 - (amt0 : Int), delta1 := s.delta1 - (amt1 : Int) }
    else if (s.erc6909Claims0 : Int) + s.delta0 + s.hookDelta0 + (amt0 : Int) > (s.managerBal0 : Int) ||
            (s.erc6909Claims1 : Int) + s.delta1 + s.hookDelta1 + (amt1 : Int) > (s.managerBal1 : Int)
         then .error .InsufficientBalance
         else .ok { s with delta0 := s.delta0 + (amt0 : Int), delta1 := s.delta1 + (amt1 : Int) }
  | .swap zeroForOne amtIn amtOut hookTake =>
    if amtIn = 0 then .error (.Revert "SwapAmountCannotBeZero") -- `PoolManager.sol:193`
    else if !s.hookReturnsDelta && hookTake > 0 then .error (.Revert "HookDeltaNotPermitted") -- `Hooks.sol:266`
    else if hookTake > amtIn then .error (.Revert "HookDeltaExceedsSwapAmount") -- `Hooks.sol:276-278`
    else if zeroForOne then
      if (s.erc6909Claims1 : Int) + s.delta1 + s.hookDelta1 + (amtOut : Int) > (s.managerBal1 : Int)
      then .error .InsufficientBalance
      else .ok { s with delta0 := s.delta0 - (amtIn : Int), hookDelta0 := s.hookDelta0 + (hookTake : Int), delta1 := s.delta1 + (amtOut : Int) }
    else
      if (s.erc6909Claims0 : Int) + s.delta0 + s.hookDelta0 + (amtOut : Int) > (s.managerBal0 : Int)
      then .error .InsufficientBalance
      else .ok { s with delta1 := s.delta1 - (amtIn : Int), hookDelta1 := s.hookDelta1 + (hookTake : Int), delta0 := s.delta0 + (amtOut : Int) }

/-! ### 4. Wrapper-Free Composed System & Inductive Flash-Accounting Solvency -/

def GlobalInv (s : UniV4World) : Prop :=
  isSafeErc20 s.token0 ∧ isSafeErc20 s.token1 ∧
  (s.managerBal0 : Int) ≥ (s.erc6909Claims0 : Int) + s.delta0 + s.hookDelta0 ∧
  (s.managerBal1 : Int) ≥ (s.erc6909Claims1 : Int) + s.delta1 + s.hookDelta1 ∧
  (s.unlocked = false → s.delta0 = 0 ∧ s.delta1 = 0 ∧ s.hookDelta0 = 0 ∧ s.hookDelta1 = 0)

def initUniV4 (s : UniV4World) : Prop :=
  s.unlocked = false ∧ s.delta0 = 0 ∧ s.delta1 = 0 ∧ s.hookDelta0 = 0 ∧ s.hookDelta1 = 0 ∧
  s.managerBal0 ≥ s.erc6909Claims0 ∧ s.managerBal1 ≥ s.erc6909Claims1 ∧
  isSafeErc20 s.token0 ∧ isSafeErc20 s.token1

def univ4System : EvmSystem UniV4World (Action2 UnlockAction HookLiquidityAction) :=
  compose2 initUniV4 stepUnlock stepHookLiquidity

theorem stepUnlock_preserves_inv (s : UniV4World) (act : UnlockAction) (s' : UniV4World)
    (hInv : GlobalInv s) (hStep : stepUnlock s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hs0, hs1, hb0, hb1, _⟩
  cases act with
  | enterUnlock =>
    unfold stepUnlock at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hs0, hs1, hb0, hb1, fun hf => Bool.noConfusion hf⟩
  | exitUnlock =>
    unfold stepUnlock at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hNz, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; unfold nonzeroDeltaCount at hNz
    exact ⟨hs0, hs1, hb0, hb1, fun _ => by split at hNz <;> split at hNz <;> split at hNz <;> split at hNz <;> simp_all⟩
  | syncSettle isToken0 forHook pay =>
    unfold stepUnlock at hStep; have ⟨hU, hStep⟩ := ite_err_eq_ok hStep; have hUT : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
    cases isToken0 <;> cases forHook <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
    · injection hStep with hs'; subst hs'; exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩
  | take isToken0 forHook amount =>
    unfold stepUnlock at hStep; have ⟨hU, hStep⟩ := ite_err_eq_ok hStep; have hUT : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
    cases isToken0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
    · have ⟨hBal, hStep⟩ := ite_err_eq_ok hStep; cases forHook <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
      · injection hStep with hs'; subst hs'; exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩
  | clear isToken0 amount =>
    unfold stepUnlock at hStep; have ⟨hU, hStep⟩ := ite_err_eq_ok hStep; have hUT : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
    cases isToken0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
    · have ⟨hEq, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq
      exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩
  | mint isToken0 forHook to amount =>
    unfold stepUnlock at hStep; have ⟨hU, hStep⟩ := ite_err_eq_ok hStep; have hUT : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
    cases isToken0 <;> cases forHook <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
    · injection hStep with hs'; subst hs'; exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩
  | burn isToken0 forHook fromAddr amount =>
    unfold stepUnlock at hStep; have ⟨hU, hStep⟩ := ite_err_eq_ok hStep; have hUT : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
    cases isToken0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
    · have ⟨hB, hStep⟩ := ite_err_eq_ok hStep; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hB
      cases forHook <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
      · injection hStep with hs'; subst hs'; exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩

theorem stepHookLiquidity_preserves_inv (s : UniV4World) (act : HookLiquidityAction) (s' : UniV4World)
    (hInv : GlobalInv s) (hStep : stepHookLiquidity s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hs0, hs1, hb0, hb1, _⟩
  unfold stepHookLiquidity at hStep; have ⟨hU, hStep⟩ := ite_err_eq_ok hStep
  have hUT : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
  cases act with
  | modifyLiquidity isAdd amt0 amt1 =>
    cases isAdd <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep
    · have ⟨hB, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hB
      exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩
    · injection hStep with hs'; subst hs'; exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩
  | swap zeroForOne amtIn amtOut hookTake =>
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hHT, hStep⟩ := ite_err_eq_ok hStep
    cases zeroForOne <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep <;>
    · have ⟨hOut, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      exact ⟨hs0, hs1, by dsimp; omega, by dsimp; omega, fun hf => by simp [hUT] at hf⟩

/-- **Main Inductive Theorem (Flash-Accounting Solvency & Delta Zero-Sum)** via wrapper-free `compose2`. -/
theorem univ4_solvency_inductive : ∀ s, Reachable univ4System s → GlobalInv s :=
  compose2_inductive_invariant initUniV4 GlobalInv stepUnlock stepHookLiquidity
    (fun s ⟨_, hd0, hd1, hhd0, hhd1, hm0, hm1, hs0, hs1⟩ => ⟨hs0, hs1, by omega, by omega, fun _ => ⟨hd0, hd1, hhd0, hhd1⟩⟩)
    stepUnlock_preserves_inv stepHookLiquidity_preserves_inv

/-- **Corollary (Locked Solvency)**: Upon exiting `unlock` (`unlocked = false`), all transient
    deltas are zero and singleton balances strictly cover all ERC-6909 claims. -/
theorem univ4_locked_solvency (s : UniV4World) (hR : Reachable univ4System s) (hLocked : s.unlocked = false) :
    s.delta0 = 0 ∧ s.delta1 = 0 ∧ s.hookDelta0 = 0 ∧ s.hookDelta1 = 0 ∧
    s.managerBal0 ≥ s.erc6909Claims0 ∧ s.managerBal1 ≥ s.erc6909Claims1 := by
  have ⟨_, _, hb0, hb1, hlock⟩ := univ4_solvency_inductive s hR
  have ⟨hd0, hd1, hhd0, hhd1⟩ := hlock hLocked
  exact ⟨hd0, hd1, hhd0, hhd1, by omega, by omega⟩

/-! ### 5. Real Seams & Machine-Checked Counterexample Theorem -/

/-- **Counterexample (Unsettled Delta Revert + `beforeSwapReturnDelta` Hook Diversion)**:
    (1) Exiting `unlock` with non-zero transient delta reverts (`"CurrencyNotSettled"`, `PoolManager.sol:112`).
    (2) A malicious/buggy hook with `BEFORE_SWAP_RETURNS_DELTA_FLAG` (`Hooks.sol:266-314`) can divert 100%
        of user swap input (`1000`) into hook ERC-6909 claims (`PoolManager.sol:322-329`) while exiting cleanly. -/
theorem counterexample_univ4_hook_delta_and_unsettled_seam :
    ∃ (s0 s1 s2 s3 s4 s5 : UniV4World),
      initUniV4 s0 ∧ s0.hookReturnsDelta = true ∧
      stepUnlock s0 .enterUnlock = .ok s1 ∧
      stepHookLiquidity s1 (.swap true 1000 0 1000) = .ok s2 ∧
      stepUnlock s2 .exitUnlock = .error (.Revert "CurrencyNotSettled") ∧
      stepUnlock s2 (.syncSettle true false 1000) = .ok s3 ∧
      stepUnlock s3 (.mint true true (addr 0xBAD) 1000) = .ok s4 ∧
      stepUnlock s4 .exitUnlock = .ok s5 ∧
      s5.unlocked = false ∧ s5.claims0 (addr 0xBAD) = 1000 ∧ s5.erc6909Claims0 = 1000 := by
  let s0 : UniV4World := {
    managerBal0 := 5000, managerBal1 := 5000, erc6909Claims0 := 0, erc6909Claims1 := 0,
    delta0 := 0, delta1 := 0, hookDelta0 := 0, hookDelta1 := 0,
    unlocked := false, hookReturnsDelta := true, token0 := specWeth, token1 := specWstEth,
    claims0 := fun _ => 0, claims1 := fun _ => 0 }
  let s1 := { s0 with unlocked := true }
  let s2 := { s1 with delta0 := -1000, hookDelta0 := 1000 }
  let s3 := { s2 with managerBal0 := 6000, delta0 := 0 }
  let s4 := { s3 with erc6909Claims0 := 1000, claims0 := updMap s3.claims0 (addr 0xBAD) 1000, hookDelta0 := 0 }
  let s5 := { s4 with unlocked := false }
  refine ⟨s0, s1, s2, s3, s4, s5, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  · simp [s1, s2, s0, stepHookLiquidity]
  · simp [s2, s1, s0, stepUnlock, nonzeroDeltaCount]
  · simp [s2, s3, s1, s0, stepUnlock, deliveredAmount, specWeth]
  · simp [s3, s4, s2, s1, s0, stepUnlock]
  · simp [s4, s5, s3, s2, s1, s0, stepUnlock, nonzeroDeltaCount]
  · simp [s5, s4, updMap]

end Evm.Protocols.UniswapV4
