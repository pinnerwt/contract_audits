/-
  Evm/Protocols/BalancerV2/Global.lean — Formal Verification of Balancer V2
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/balancer-v2/`):
    - `pkg/vault/contracts/Vault.sol:15, 60-78`: singleton `Vault` (`pragma solidity ^0.7.0`)
    - `pkg/vault/contracts/Swaps.sol:58-157`: `swap`/`batchSwap` (`nonReentrant`, `_receiveAsset`, `_sendAsset`)
    - `pkg/vault/contracts/PoolBalances.sol:44-65, 108-187, 232-295`: `joinPool`/`exitPool`/`_joinOrExit`
      (`nonReentrant`, `onExitPool` L214 -> `_processExitPoolTransfers` L154/L287 BEFORE `_set*PoolBalances` L164-172)
    - `pkg/vault/contracts/AssetTransfersHandler.sol:45-136`: `_receiveAsset` (L77 no balance-diff), `_sendAsset` (L99-110 ETH send)
    - `pkg/vault/contracts/FlashLoans.sol:38-84`: `flashLoan` (`nonReentrant`, `postLoanBalance >= preLoanBalance + fee`)
    - `pkg/vault/contracts/UserBalance.sol:46-150`: `manageUserBalance` (`nonReentrant`, internal balances)
    - `pkg/vault/contracts/AssetManagers.sol:44-175`: `managePoolBalance` (`cash` <-> `managed`)
    - `pkg/vault/contracts/PoolTokens.sol:86-130`: `getPoolTokens`/`getPoolTokenInfo` (unguarded `view`)
    - `pkg/pool-utils/contracts/BasePool.sol:289-402`: `onJoinPool` (`_mintPoolTokens` L337), `onExitPool` (`_burnPoolTokens` L398)
    - `pkg/pool-stable/contracts/ComposableStablePool.sol:1058-1090`: `getRate()` (unguarded `view`)
    - `pkg/pool-utils/contracts/lib/VaultReentrancyLib.sol:37-83`: `ensureNotInVaultContext` (`staticcall` to `manageUserBalance`)
  Composes raw `stepVaultSwapFlash` + `stepPoolLifecycle` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.BalancerV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

def WAD : Nat := 1000000000000000000

/-- Global Balancer V2 singleton Vault + multi-pool + multi-account state. -/
structure BalancerV2World where
  vaultBal         : Nat       -- `token.balanceOf(address(vault))` (singleton Vault actual balance)
  pool1Cash        : Nat       -- Pool 1 stored cash balance (`PoolTokens.sol:126`)
  pool1Managed     : Nat       -- Pool 1 managed balance (`AssetManagers.sol:99-175`)
  pool2Cash        : Nat       -- Pool 2 stored cash balance (multi-pool singleton Vault)
  pool1BptSupply   : Nat       -- Pool 1 BPT `totalSupply` (`BasePool.sol:337, 398`)
  aliceInternal    : Nat       -- `_internalTokenBalance[alice][token]` (`UserBalance.sol:46`)
  bobInternal      : Nat       -- `_internalTokenBalance[bob][token]` (`UserBalance.sol:46`)
  reentrancyLocked : Bool      -- `ReentrancyGuard._status == _ENTERED` (`PoolBalances.sol:114`)
  pendingExitCash  : Nat       -- Uncommitted `amountOut` mid-`exitPool` callback (`PoolBalances.sol:154-172`)
  token            : TokenSpec -- Underlying ERC-20 / WETH specification

def sumPoolCash (s : BalancerV2World) : Nat := s.pool1Cash + s.pool2Cash
def sumUserInternal (s : BalancerV2World) : Nat := s.aliceInternal + s.bobInternal
def getPool1TotalBalance (s : BalancerV2World) : Nat := s.pool1Cash + s.pool1Managed

/-- Unguarded `ComposableStablePool.getRate()` (`L1058-1090`): reads stored Vault balances / `totalSupply`. -/
def getRate (s : BalancerV2World) : Nat :=
  if s.pool1BptSupply == 0 then WAD else (getPool1TotalBalance s * WAD) / s.pool1BptSupply

inductive VaultSwapFlashAction where
  | swapPool1ToPool2 (amount : Nat)                     -- `Swaps.sol:58-157`
  | flashLoan (amount fee : Nat)                        -- `FlashLoans.sol:38-84`
  | manageUserDeposit (isAlice : Bool) (amt : Nat)      -- `UserBalance.sol:94-95, 120-128`
  | manageUserWithdraw (isAlice : Bool) (amt : Nat)     -- `UserBalance.sol:81-83, 130-139`
  | manageUserTransfer (aliceToBob : Bool) (amt : Nat)  -- `UserBalance.sol:106-107, 141-150`
  deriving DecidableEq, Repr

inductive PoolLifecycleAction where
  | joinPool1 (amtIn bptMinted : Nat)                   -- `PoolBalances.sol:44-55, 232-264`, `BasePool.sol:337`
  | exitPool1StartEthCallback (amtOut bptBurned : Nat)  -- `PoolBalances.sol:128-161`, `BasePool.sol:398`, `AssetTransfersHandler.sol:109`
  | exitPool1Finalize                                   -- `PoolBalances.sol:164-172` storing `finalBalances`
  | assetManagerWithdraw (amt : Nat)                    -- `AssetManagers.sol:99-122`
  | assetManagerDeposit (amt : Nat)                     -- `AssetManagers.sol:129-152`
  deriving DecidableEq, Repr

/-- Subsystem A: raw `Swaps` / `FlashLoans` / `UserBalance` transitions. -/
def stepVaultSwapFlash (s : BalancerV2World) (act : VaultSwapFlashAction) : RuntimeResult BalancerV2World :=
  if s.reentrancyLocked then .error (.Revert "BAL#400")  -- `ReentrancyGuard` (`Swaps.sol:67`, `FlashLoans.sol:43`, `UserBalance.sol:60`)
  else match act with
  | .swapPool1ToPool2 amount =>
      if amount == 0 then .error (.Revert "UNKNOWN_AMOUNT_IN_FIRST_SWAP")  -- `Swaps.sol:78`
      else if amount > s.pool1Cash then .error (.Revert "SUB_OVERFLOW")
      else .ok { s with pool1Cash := s.pool1Cash - amount, pool2Cash := s.pool2Cash + amount }
  | .flashLoan amount fee =>
      if amount > s.vaultBal then .error (.Revert "INSUFFICIENT_FLASH_LOAN_BALANCE")  -- `FlashLoans.sol:62`
      else let _ := fee; .ok s  -- Repays `amount + fee` & forwards `fee` (`FlashLoans.sol:74-81`)
  | .manageUserDeposit isAlice amt =>
      let deliv := deliveredAmount s.token amt  -- `AssetTransfersHandler.sol:77` (no balance-diff check)
      if isAlice then .ok { s with vaultBal := s.vaultBal + deliv, aliceInternal := s.aliceInternal + amt }
      else .ok { s with vaultBal := s.vaultBal + deliv, bobInternal := s.bobInternal + amt }
  | .manageUserWithdraw isAlice amt =>
      if amt > s.vaultBal then .error .InsufficientBalance
      else if isAlice then
        if amt > s.aliceInternal then .error (.Revert "INSUFFICIENT_INTERNAL_BALANCE") else .ok { s with vaultBal := s.vaultBal - amt, aliceInternal := s.aliceInternal - amt }
      else
        if amt > s.bobInternal then .error (.Revert "INSUFFICIENT_INTERNAL_BALANCE") else .ok { s with vaultBal := s.vaultBal - amt, bobInternal := s.bobInternal - amt }
  | .manageUserTransfer aliceToBob amt =>
      if aliceToBob then
        if amt > s.aliceInternal then .error (.Revert "INSUFFICIENT_INTERNAL_BALANCE") else .ok { s with aliceInternal := s.aliceInternal - amt, bobInternal := s.bobInternal + amt }
      else
        if amt > s.bobInternal then .error (.Revert "INSUFFICIENT_INTERNAL_BALANCE") else .ok { s with bobInternal := s.bobInternal - amt, aliceInternal := s.aliceInternal + amt }

/-- Subsystem B: raw `PoolBalances` (`joinPool`/`exitPool` callback split) & `AssetManagers`. -/
def stepPoolLifecycle (s : BalancerV2World) (act : PoolLifecycleAction) : RuntimeResult BalancerV2World :=
  match act with
  | .joinPool1 amtIn bptMinted =>
      if s.reentrancyLocked then .error (.Revert "BAL#400")  -- `PoolBalances.sol:114`
      else
        let deliv := deliveredAmount s.token amtIn  -- `AssetTransfersHandler.sol:77`
        .ok { s with vaultBal := s.vaultBal + deliv, pool1Cash := s.pool1Cash + amtIn, pool1BptSupply := s.pool1BptSupply + bptMinted }
  | .exitPool1StartEthCallback amtOut bptBurned =>
      if s.reentrancyLocked then .error (.Revert "BAL#400")  -- `PoolBalances.sol:114`
      else if amtOut > s.pool1Cash then .error (.Revert "SUB_OVERFLOW")  -- `PoolBalances.sol:293`
      else if amtOut > s.vaultBal then .error .InsufficientBalance       -- `AssetTransfersHandler.sol:106`
      else if bptBurned > s.pool1BptSupply then .error (.Revert "SUB_OVERFLOW")  -- `BasePool.sol:398`
      else  -- BPT burned & ETH sent while `pool1Cash` remains stale until `_set*PoolBalances` (`PoolBalances.sol:164-172`)
        .ok { s with vaultBal := s.vaultBal - amtOut, pool1BptSupply := s.pool1BptSupply - bptBurned
                     reentrancyLocked := true, pendingExitCash := amtOut }
  | .exitPool1Finalize =>
      if !s.reentrancyLocked then .error (.Revert "NOT_IN_EXIT")
      else if s.pendingExitCash > s.pool1Cash then .error (.Revert "SUB_OVERFLOW")
      else .ok { s with pool1Cash := s.pool1Cash - s.pendingExitCash, pendingExitCash := 0, reentrancyLocked := false }
  | .assetManagerWithdraw amt =>
      if s.reentrancyLocked then .error (.Revert "BAL#400")  -- `AssetManagers.sol:44`
      else if amt > s.pool1Cash then .error (.Revert "SUB_OVERFLOW")
      else if amt > s.vaultBal then .error .InsufficientBalance
      else .ok { s with vaultBal := s.vaultBal - amt, pool1Cash := s.pool1Cash - amt, pool1Managed := s.pool1Managed + amt }
  | .assetManagerDeposit amt =>
      if s.reentrancyLocked then .error (.Revert "BAL#400")
      else if amt > s.pool1Managed then .error (.Revert "SUB_OVERFLOW")
      else
        let deliv := deliveredAmount s.token amt  -- `AssetManagers.sol:145`
        .ok { s with vaultBal := s.vaultBal + deliv, pool1Cash := s.pool1Cash + amt, pool1Managed := s.pool1Managed - amt }

/-- Global singleton-Vault balance conservation invariant (for standard non-FoT/non-rebasing tokens). -/
def BalancerV2GlobalInv (s : BalancerV2World) : Prop :=
  s.token.flags.feeBps = 0 ∧ s.token.flags.isRebasing = false ∧
  s.pendingExitCash ≤ s.pool1Cash ∧
  (s.reentrancyLocked = false → s.pendingExitCash = 0) ∧
  s.vaultBal + s.pendingExitCash ≥ sumPoolCash s + sumUserInternal s

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

private theorem delivered_eq_of_std (t : TokenSpec) (amt : Nat)
    (hFee : t.flags.feeBps = 0) (hReb : t.flags.isRebasing = false) : deliveredAmount t amt = amt := by
  unfold deliveredAmount; simp [hFee, hReb]

theorem stepVaultSwapFlash_preserves_inv (s : BalancerV2World) (act : VaultSwapFlashAction) (s' : BalancerV2World)
    (hInv : BalancerV2GlobalInv s) (hStep : stepVaultSwapFlash s act = .ok s') : BalancerV2GlobalInv s' := by
  rcases hInv with ⟨hFee, hReb, hPendLe, hLockZero, hBal⟩
  simp only [stepVaultSwapFlash] at hStep; rcases ite_err_eq_ok hStep with ⟨hNotLock, hStep⟩
  have hPend0 : s.pendingExitCash = 0 := hLockZero (Bool.eq_false_iff.mpr hNotLock)
  cases act with
  | swapPool1ToPool2 amt =>
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAmtLe, hStep⟩
      injection hStep with hEq; subst hEq; dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *
      exact ⟨hFee, hReb, by omega, hLockZero, by omega⟩
  | flashLoan amt fee =>
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hFee, hReb, hPendLe, hLockZero, hBal⟩
  | manageUserDeposit isAlice amt =>
      have hDeliv := delivered_eq_of_std s.token amt hFee hReb
      cases isAlice <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;>
        (injection hStep with hEq; subst hEq; dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *;
         exact ⟨hFee, hReb, hPendLe, hLockZero, by omega⟩)
  | manageUserWithdraw isAlice amt =>
      rcases ite_err_eq_ok hStep with ⟨hBalLe, hStep⟩
      cases isAlice <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;>
        (rcases ite_err_eq_ok hStep with ⟨hIntLe, hStep⟩; injection hStep with hEq; subst hEq;
         dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *;
         exact ⟨hFee, hReb, hPendLe, hLockZero, by omega⟩)
  | manageUserTransfer aliceToBob amt =>
      cases aliceToBob <;> simp only [Bool.false_eq_true, ↓reduceIte] at hStep <;>
        (rcases ite_err_eq_ok hStep with ⟨hIntLe, hStep⟩; injection hStep with hEq; subst hEq;
         dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *;
         exact ⟨hFee, hReb, hPendLe, hLockZero, by omega⟩)

theorem stepPoolLifecycle_preserves_inv (s : BalancerV2World) (act : PoolLifecycleAction) (s' : BalancerV2World)
    (hInv : BalancerV2GlobalInv s) (hStep : stepPoolLifecycle s act = .ok s') : BalancerV2GlobalInv s' := by
  rcases hInv with ⟨hFee, hReb, hPendLe, hLockZero, hBal⟩
  cases act with
  | joinPool1 amtIn bptMinted =>
      simp only [stepPoolLifecycle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hDeliv := delivered_eq_of_std s.token amtIn hFee hReb
      dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *; exact ⟨hFee, hReb, by omega, hLockZero, by omega⟩
  | exitPool1StartEthCallback amtOut bptBurned =>
      simp only [stepPoolLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨hNotLock, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCashLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hVaultLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hPend0 : s.pendingExitCash = 0 := hLockZero (Bool.eq_false_iff.mpr hNotLock)
      dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *
      exact ⟨hFee, hReb, by omega, (fun h => by cases h), by omega⟩
  | exitPool1Finalize =>
      simp only [stepPoolLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPend, hStep⟩
      injection hStep with hEq; subst hEq; dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *
      exact ⟨hFee, hReb, Nat.zero_le _, (fun _ => rfl), by omega⟩
  | assetManagerWithdraw amt =>
      simp only [stepPoolLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨hNotLock, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hCashLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hVaultLe, hStep⟩
      injection hStep with hEq; subst hEq; have hPend0 : s.pendingExitCash = 0 := hLockZero (Bool.eq_false_iff.mpr hNotLock)
      dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *; exact ⟨hFee, hReb, by omega, hLockZero, by omega⟩
  | assetManagerDeposit amt =>
      simp only [stepPoolLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hDeliv := delivered_eq_of_std s.token amt hFee hReb
      dsimp [BalancerV2GlobalInv, sumPoolCash, sumUserInternal] at *; exact ⟨hFee, hReb, by omega, hLockZero, by omega⟩

def balancerV2System (init : BalancerV2World → Prop) :
    EvmSystem BalancerV2World (Action2 VaultSwapFlashAction PoolLifecycleAction) :=
  compose2 init stepVaultSwapFlash stepPoolLifecycle

/-- **Theorem 1 (Singleton-Vault Balance Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepVaultSwapFlash` and `stepPoolLifecycle`, `BalancerV2GlobalInv`
    holds for every reachable state, and whenever `reentrancyLocked = false`, `vaultBal ≥ sumPoolCash + sumUserInternal`. -/
theorem balancer_v2_solvency_inductive (init : BalancerV2World → Prop) (hInit : ∀ s, init s → BalancerV2GlobalInv s) :
    ∀ s, Reachable (balancerV2System init) s →
      BalancerV2GlobalInv s ∧ (s.reentrancyLocked = false → s.vaultBal ≥ sumPoolCash s + sumUserInternal s) := by
  intro s hReach
  have hInv := compose2_inductive_invariant init BalancerV2GlobalInv stepVaultSwapFlash stepPoolLifecycle
    hInit stepVaultSwapFlash_preserves_inv stepPoolLifecycle_preserves_inv s hReach
  exact ⟨hInv, fun hUnlock => by rcases hInv with ⟨_, _, _, hZ, hB⟩; have := hZ hUnlock; omega⟩

def witnessBalancerV2State : BalancerV2World :=
  { vaultBal := 1500, pool1Cash := 1000, pool1Managed := 0, pool2Cash := 500, pool1BptSupply := 1000
    aliceInternal := 0, bobInternal := 0, reentrancyLocked := false, pendingExitCash := 0
    token := Evm.Protocols.TokenRisk.specWeth }
def specFoTToken : TokenSpec := { tokenAddr := addr 0xF070, flags := { feeBps := 500 } }
def witnessFoTBalancerV2State : BalancerV2World := { witnessBalancerV2State with token := specFoTToken }

/-- **Theorem 2 (Real Seams / Counterexamples — Read-Only Reentrancy `getRate()` Inflation & FoT Insolvency)**:
    (1) During `exitPool` ETH callback (`PoolBalances.sol:128-172`, `BasePool.sol:398`, `AssetTransfersHandler.sol:109`),
        `reentrancyLocked = true` blocks mutators (`BAL#400`), yet unguarded `getRate()` inflates 2x (`WAD -> 2 * WAD`)
        and `vaultBal < sumPoolCash + sumUserInternal` until `exitPool1Finalize` commits `finalBalances`.
    (2) Depositing `100` of a 5% FoT token (`UserBalance.sol:120-128`, `AssetTransfersHandler.sol:77`) credits
        `aliceInternal = 100` while delivering `95`, breaking `vaultBal ≥ sumPoolCash + sumUserInternal`. -/
theorem counterexample_balancer_v2_readonly_reentrancy_and_fot_seam :
    ∃ sMid sFinal sFoT,
      BalancerV2GlobalInv witnessBalancerV2State ∧ getRate witnessBalancerV2State = WAD ∧
      stepPoolLifecycle witnessBalancerV2State (.exitPool1StartEthCallback 500 500) = .ok sMid ∧
      sMid.reentrancyLocked = true ∧
      stepVaultSwapFlash sMid (.swapPool1ToPool2 10) = .error (.Revert "BAL#400") ∧
      getRate sMid = 2 * WAD ∧ getRate sMid > getRate witnessBalancerV2State ∧
      sMid.vaultBal < sumPoolCash sMid + sumUserInternal sMid ∧
      stepPoolLifecycle sMid .exitPool1Finalize = .ok sFinal ∧ sFinal.reentrancyLocked = false ∧
      getRate sFinal = WAD ∧ sFinal.vaultBal ≥ sumPoolCash sFinal + sumUserInternal sFinal ∧
      stepVaultSwapFlash witnessFoTBalancerV2State (.manageUserDeposit true 100) = .ok sFoT ∧
      sFoT.vaultBal < sumPoolCash sFoT + sumUserInternal sFoT := by
  let sMid : BalancerV2World :=
    { witnessBalancerV2State with vaultBal := 1000, pool1BptSupply := 500, reentrancyLocked := true, pendingExitCash := 500 }
  let sFinal : BalancerV2World := { sMid with pool1Cash := 500, reentrancyLocked := false, pendingExitCash := 0 }
  let sFoT : BalancerV2World := { witnessFoTBalancerV2State with vaultBal := 1595, aliceInternal := 100 }
  have hR0 : getRate witnessBalancerV2State = WAD := by simp [getRate, getPool1TotalBalance, witnessBalancerV2State]
  have hRMid : getRate sMid = 2 * WAD := by simp [getRate, getPool1TotalBalance, sMid, witnessBalancerV2State]; omega
  have hRFin : getRate sFinal = WAD := by simp [getRate, getPool1TotalBalance, sFinal, sMid, witnessBalancerV2State]
  refine ⟨sMid, sFinal, sFoT,
    ⟨rfl, rfl, by simp [witnessBalancerV2State], (fun _ => rfl), by simp [witnessBalancerV2State, sumPoolCash, sumUserInternal]⟩,
    hR0, by simp [stepPoolLifecycle, witnessBalancerV2State, sMid], rfl, rfl, hRMid,
    by rw [hRMid, hR0]; unfold WAD; omega, by simp [sMid, witnessBalancerV2State, sumPoolCash, sumUserInternal],
    by simp [stepPoolLifecycle, sMid, sFinal, witnessBalancerV2State], rfl, hRFin,
    by simp [sFinal, sMid, witnessBalancerV2State, sumPoolCash, sumUserInternal],
    by simp [sFoT, witnessFoTBalancerV2State, witnessBalancerV2State, stepVaultSwapFlash, deliveredAmount, specFoTToken],
    by simp [sFoT, witnessFoTBalancerV2State, witnessBalancerV2State, sumPoolCash, sumUserInternal]⟩

end Evm.Protocols.BalancerV2
