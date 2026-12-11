/-
  Evm/Protocols/GnosisSafe/Global.lean — Formal Verification of Gnosis Safe (`Safe.sol` v1.5.0)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/safe/contracts/`):
    - `Safe.sol` (`execTransaction`:139-230, `checkSignatures`:301-307, `checkNSignatures`:312-412, `nonce`:75)
    - `base/OwnerManager.sol` (`setupOwners`:46-71, `addOwnerWithThreshold`:76-84, `removeOwner`:89-99,
      `changeThreshold`:148-155)
    - `base/ModuleManager.sol` (`preModuleExecution`:107-122, `enableModule`:142-150, `disableModule`:155-162,
      `execTransactionFromModule`:167-176)
    - `base/Executor.sol` (`execute`:22-44 — `CALL` vs `DELEGATECALL`), `base/GuardManager.sol` (`setGuard`:77-88)
    - `common/SelfAuthorized.sol` (`requireSelfCall`:15-17), `common/Singleton.sol` (`singleton` slot 0:16)
  Composes raw `stepExecTx` + `stepModuleOwner` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.GnosisSafe
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

def WAD : Nat := 10 ^ 18
def safeAddr : Address := addr 0x5AFE
def sentinelAddr : Address := addr 0x1 -- `SENTINEL_OWNERS` (`OwnerManager.sol:23`) & `SENTINEL_MODULES` (`ModuleManager.sol:74`)
def canonicalSingleton : Address := addr 0x5AFE0
def trustedModuleAddr : Address := addr 0x0D01E

/-- Verbatim `Enum.Operation` (`interfaces/Enum.sol:15-18`). -/
inductive SafeOp where | call | delegateCall deriving DecidableEq, Repr, Inhabited

/-- Global Gnosis Safe multi-sig smart-account state (`Safe.sol`, `OwnerManager.sol`, `ModuleManager.sol`). -/
structure SafeWorld where
  ownersCount     : Nat            -- `OwnerManager.ownerCount` (`OwnerManager.sol:34`)
  threshold       : Nat            -- `OwnerManager.threshold` (`OwnerManager.sol:39`)
  nonce           : Nat            -- `Safe.nonce` (`Safe.sol:75`, post-incremented at `Safe.sol:168`)
  safeEthBal      : Nat            -- Native ETH held by the Safe contract
  extEthTotal     : Nat            -- Aggregate external ETH received (conservation accounting)
  totalEthTracked : Nat            -- Total tracked ETH across Safe + external recipients
  moduleEnabled   : Address → Bool -- `ModuleManager.modules` membership (`ModuleManager.sol:80, 210-212`)
  guardEnabled    : Bool           -- Transaction guard set (`GuardManager.sol:77-88`, `Safe.sol:172-192`)
  txExecutedNonce : Nat → Bool     -- Set of nonces already consumed by `execTransaction` (`Safe.sol:168`)
  singletonSlot   : Address        -- Storage slot 0 `Singleton.singleton` (`Singleton.sol:16`)

def updAddrBool (f : Address → Bool) (a : Address) (v : Bool) : Address → Bool :=
  fun x => if x == a then v else f x
def updNatBool (f : Nat → Bool) (n : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x == n then v else f x

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

/-- Subsystem 1: Owner-signed `Safe.execTransaction` (`Safe.sol:139-230`, `checkNSignatures`:312-412). -/
inductive ExecTxAction where
  | execTransaction (validSigs sigBytesLen : Nat) (to : Address) (value : Nat)
                    (op : SafeOp) (newSingleton : Address)
  deriving DecidableEq, Repr

/-- Subsystem 2: `OwnerManager` (`OwnerManager.sol:76-155`) & `ModuleManager` (`ModuleManager.sol:142-176`). -/
inductive ModuleOwnerAction where
  | addOwnerWithThreshold     (caller : Address) (newThreshold : Nat)
  | removeOwner               (caller : Address) (newThreshold : Nat)
  | changeThreshold           (caller : Address) (newThreshold : Nat)
  | enableModule              (caller modAddr : Address)
  | disableModule             (caller modAddr : Address)
  | execTransactionFromModule (caller to : Address) (value : Nat) (op : SafeOp) (newSingleton : Address)
  deriving DecidableEq, Repr

/-- Raw `Safe.execTransaction` transition (`Safe.sol:139-230, 301-320`, `Executor.sol:22-44`). -/
def stepExecTx (s : SafeWorld) (act : ExecTxAction) : RuntimeResult SafeWorld :=
  match act with
  | .execTransaction validSigs sigBytesLen _to value op newSingleton =>
      if s.threshold == 0 then .error (.Revert "GS001") -- `Safe.sol:305`
      else if sigBytesLen < s.threshold * 65 || validSigs < s.threshold then .error (.Revert "GS020") -- `Safe.sol:319`
      else if value > s.safeEthBal then .error .InsufficientBalance
      else
        let nextSingleton := match op with | .call => s.singletonSlot | .delegateCall => newSingleton
        .ok { s with
          nonce := s.nonce + 1, txExecutedNonce := updNatBool s.txExecutedNonce s.nonce true
          safeEthBal := s.safeEthBal - value, extEthTotal := s.extEthTotal + value
          singletonSlot := nextSingleton }

/-- Raw `OwnerManager` + `ModuleManager` transitions (`OwnerManager.sol:76-155`, `ModuleManager.sol:107-176`). -/
def stepModuleOwner (s : SafeWorld) (act : ModuleOwnerAction) : RuntimeResult SafeWorld :=
  match act with
  | .addOwnerWithThreshold caller newThreshold => -- `OwnerManager.sol:76-84`, `SelfAuthorized.sol:16`
      if caller != safeAddr then .error (.Revert "GS031")
      else if s.threshold != newThreshold && newThreshold > s.ownersCount + 1 then .error (.Revert "GS201")
      else if s.threshold != newThreshold && newThreshold == 0 then .error (.Revert "GS202")
      else .ok { s with ownersCount := s.ownersCount + 1, threshold := newThreshold }
  | .removeOwner caller newThreshold => -- `OwnerManager.sol:89-99`
      if caller != safeAddr then .error (.Revert "GS031")
      else if s.ownersCount == 0 || s.ownersCount - 1 < newThreshold then .error (.Revert "GS201")
      else if s.threshold != newThreshold && newThreshold == 0 then .error (.Revert "GS202")
      else .ok { s with ownersCount := s.ownersCount - 1, threshold := newThreshold }
  | .changeThreshold caller newThreshold => -- `OwnerManager.sol:148-155`
      if caller != safeAddr then .error (.Revert "GS031")
      else if newThreshold > s.ownersCount then .error (.Revert "GS201")
      else if newThreshold == 0 then .error (.Revert "GS202")
      else .ok { s with threshold := newThreshold }
  | .enableModule caller modAddr => -- `ModuleManager.sol:142-150`
      if caller != safeAddr then .error (.Revert "GS031")
      else if modAddr == addr 0 || modAddr == sentinelAddr then .error (.Revert "GS101")
      else if s.moduleEnabled modAddr then .error (.Revert "GS102")
      else .ok { s with moduleEnabled := updAddrBool s.moduleEnabled modAddr true }
  | .disableModule caller modAddr => -- `ModuleManager.sol:155-162`
      if caller != safeAddr then .error (.Revert "GS031")
      else if modAddr == addr 0 || modAddr == sentinelAddr then .error (.Revert "GS101")
      else if !s.moduleEnabled modAddr then .error (.Revert "GS103")
      else .ok { s with moduleEnabled := updAddrBool s.moduleEnabled modAddr false }
  | .execTransactionFromModule caller _to value op newSingleton =>
      -- `ModuleManager.sol:117, 167-176`: ONLY checks allow-listed module (`GS104`);
      -- BYPASSES `threshold` signatures, `nonce++`, AND `Safe.sol` Transaction Guard (`guardEnabled`)!
      if caller == sentinelAddr || !s.moduleEnabled caller then .error (.Revert "GS104")
      else if value > s.safeEthBal then .error .InsufficientBalance
      else
        let nextSingleton := match op with | .call => s.singletonSlot | .delegateCall => newSingleton
        .ok { s with safeEthBal := s.safeEthBal - value, extEthTotal := s.extEthTotal + value
                     singletonSlot := nextSingleton }

/-! ### Global Invariant & Wrapper-Free Composition -/

/-- Global Safe Invariant: `1 ≤ threshold ≤ ownersCount`, strict nonce replay protection, and ETH conservation. -/
def SafeGlobalInv (s : SafeWorld) : Prop :=
  1 ≤ s.threshold ∧ s.threshold ≤ s.ownersCount ∧
  (∀ n, s.txExecutedNonce n = true → n < s.nonce) ∧
  s.safeEthBal + s.extEthTotal = s.totalEthTracked

def safeSystem (init : SafeWorld → Prop) :
    EvmSystem SafeWorld (Action2 ExecTxAction ModuleOwnerAction) :=
  compose2 init stepExecTx stepModuleOwner

theorem stepExecTx_preserves_inv (s : SafeWorld) (act : ExecTxAction) (s' : SafeWorld)
    (hInv : SafeGlobalInv s) (hStep : stepExecTx s act = .ok s') : SafeGlobalInv s' := by
  rcases hInv with ⟨hPos, hLe, hReplay, hEth⟩
  cases act with
  | execTransaction validSigs sigBytesLen to value op newSingleton =>
      simp only [stepExecTx] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨hPos, hLe, ?_, by simp only []; omega⟩
      intro n hn; simp only [updNatBool] at hn
      by_cases hEqN : (n == s.nonce) = true
      · have : n = s.nonce := beq_iff_eq.mp hEqN; simp only []; omega
      · simp [hEqN] at hn; have := hReplay n hn; simp only []; omega

theorem stepModuleOwner_preserves_inv (s : SafeWorld) (act : ModuleOwnerAction) (s' : SafeWorld)
    (hInv : SafeGlobalInv s) (hStep : stepModuleOwner s act = .ok s') : SafeGlobalInv s' := by
  rcases hInv with ⟨hPos, hLe, hReplay, hEth⟩
  cases act with
  | addOwnerWithThreshold caller newThreshold =>
      simp only [stepModuleOwner] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hMax, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩; injection hStep with hEq; subst hEq
      by_cases hSame : s.threshold = newThreshold
      · subst hSame; exact ⟨hPos, by simp only []; omega, hReplay, hEth⟩
      · have hNe : (s.threshold != newThreshold) = true := by simp [bne_iff_ne, hSame]
        simp [hNe] at hMax hNz; exact ⟨by simp only []; omega, by simp only []; omega, hReplay, hEth⟩
  | removeOwner caller newThreshold =>
      simp only [stepModuleOwner] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBound, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩; injection hStep with hEq; subst hEq
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBound
      by_cases hSame : s.threshold = newThreshold
      · subst hSame; exact ⟨hPos, by simp only []; omega, hReplay, hEth⟩
      · have hNe : (s.threshold != newThreshold) = true := by simp [bne_iff_ne, hSame]
        simp [hNe] at hNz; exact ⟨by simp only []; omega, by simp only []; omega, hReplay, hEth⟩
  | changeThreshold caller newThreshold =>
      simp only [stepModuleOwner] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hMax, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩; injection hStep with hEq; subst hEq
      simp only [beq_iff_eq] at hNz; exact ⟨by simp only []; omega, by simp only []; omega, hReplay, hEth⟩
  | enableModule caller modAddr | disableModule caller modAddr =>
      simp only [stepModuleOwner] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hPos, hLe, hReplay, hEth⟩
  | execTransactionFromModule caller to value op newSingleton =>
      simp only [stepModuleOwner] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hPos, hLe, hReplay, by simp only []; omega⟩

/-- **Inductive Threshold & Nonce Replay Protection Theorem** (`compose2_inductive_invariant`):
    Across all interleaved `execTransaction`, `OwnerManager`, and `ModuleManager` calls,
    `1 ≤ threshold ≤ ownersCount` and every executed nonce is strictly `< nonce` (preventing replay). -/
theorem safe_threshold_and_nonce_inductive (init : SafeWorld → Prop)
    (hInit : ∀ s, init s → SafeGlobalInv s) :
    ∀ s, Reachable (safeSystem init) s → SafeGlobalInv s :=
  compose2_inductive_invariant init SafeGlobalInv stepExecTx stepModuleOwner
    hInit stepExecTx_preserves_inv stepModuleOwner_preserves_inv

/-- **Strict Nonce Increment & Insufficient Signatures Revert (`Safe.sol:168, 319`)**:
    (1) `< threshold` signatures unconditionally revert with `GS020`.
    (2) Every successful `execTransaction` strictly increments `nonce` and marks the consumed nonce. -/
theorem safe_exec_sigs_and_nonce (s : SafeWorld) (validSigs sigBytesLen value : Nat)
    (to newSingleton : Address) (op : SafeOp) (hPos : 1 ≤ s.threshold) :
    (validSigs < s.threshold →
      stepExecTx s (.execTransaction validSigs sigBytesLen to value op newSingleton) = .error (.Revert "GS020")) ∧
    (∀ s', stepExecTx s (.execTransaction validSigs sigBytesLen to value op newSingleton) = .ok s' →
      s'.nonce = s.nonce + 1 ∧ s'.txExecutedNonce s.nonce = true) := by
  constructor
  · intro hLt
    have hNz : (s.threshold == 0) = false := by simp; omega
    have hBad : (decide (sigBytesLen < s.threshold * 65) || decide (validSigs < s.threshold)) = true := by
      simp [hLt]
    simp [stepExecTx, hNz, hBad]
  · intro s' hStep
    simp only [stepExecTx] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    exact ⟨rfl, by simp [updNatBool]⟩

/-! ### Machine-Checked Counterexample: Module Bypass + `Operation.DelegateCall` Storage-Mutation Seam -/

def witnessSafeState : SafeWorld := {
  ownersCount := 5, threshold := 3, nonce := 7, safeEthBal := 100 * WAD, extEthTotal := 0
  totalEthTracked := 100 * WAD, moduleEnabled := fun a => a == trustedModuleAddr
  guardEnabled := true, txExecutedNonce := fun n => n < 7, singletonSlot := canonicalSingleton }

theorem witnessSafeState_valid : SafeGlobalInv witnessSafeState :=
  ⟨by decide, by decide, by intro n hn; simpa [witnessSafeState] using hn, by simp [witnessSafeState]⟩

/-- **Counterexample — Safe Module Threshold/Nonce/Guard Bypass & `Operation.DelegateCall` Storage Mutation**
    (`ModuleManager.sol:117, 167-176`, `Executor.sol:29-34`, `Singleton.sol:16`):
    On a 3-of-5 Safe (`threshold = 3`, `nonce = 7`, `guardEnabled = true`, 100 ETH balance),
    `execTransaction` with 2 signatures reverts (`GS020`), YET an enabled module calling
    `execTransactionFromModule(..., Operation.DelegateCall)` with **0 signatures** drains all 100 ETH,
    leaves `nonce = 7` untouched, bypasses the Transaction Guard, and overwrites `singleton` (slot 0)! -/
theorem counterexample_safe_module_and_delegatecall_seam :
    let evilSingleton := addr 0xBAD5107
    stepExecTx witnessSafeState (.execTransaction 2 130 (addr 0xBAD) (100 * WAD) .call evilSingleton) =
      .error (.Revert "GS020") ∧
    ∃ sAfter,
      stepModuleOwner witnessSafeState
        (.execTransactionFromModule trustedModuleAddr (addr 0xBAD) (100 * WAD) .delegateCall evilSingleton) =
        .ok sAfter ∧
      sAfter.nonce = witnessSafeState.nonce ∧
      sAfter.safeEthBal = 0 ∧
      sAfter.singletonSlot = evilSingleton ∧
      sAfter.singletonSlot ≠ canonicalSingleton ∧
      SafeGlobalInv sAfter := by
  dsimp only
  let evilSingleton := addr 0xBAD5107
  let sAfter : SafeWorld := { witnessSafeState with
    safeEthBal := 0, extEthTotal := 100 * WAD, singletonSlot := evilSingleton }
  have hSub : 100 * WAD - 100 * WAD = 0 := by omega
  have hNotGt : ¬ (100 * WAD > 100 * WAD) := by omega
  have hModNe : (trustedModuleAddr == sentinelAddr) = false := by decide
  refine ⟨by simp [stepExecTx, witnessSafeState], sAfter, ?_, rfl, rfl, rfl, by decide, ?_⟩
  · simp [stepModuleOwner, witnessSafeState, sAfter, evilSingleton, hModNe, hNotGt, hSub]
  · exact ⟨by decide, by decide, by intro n hn; simpa [sAfter, witnessSafeState] using hn,
           by simp [sAfter, witnessSafeState]⟩

end Evm.Protocols.GnosisSafe
