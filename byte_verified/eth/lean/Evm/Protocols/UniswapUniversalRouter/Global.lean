/-
  Evm/Protocols/UniswapUniversalRouter/Global.lean — Formal Verification of Uniswap Universal Router
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/uni-router/contracts/`):
    `UniversalRouter.sol` (29-37, 40-46, 70-88, 95-97),
    `base/Dispatcher.sol` (47-49, 57-184, 237-274, 312-340),
    `modules/Payments.sol` (26-119), `modules/Permit2Payments.sol` (20-45),
    `base/Lock.sol` (8-31), `libraries/Locker.sol` (7-27), `libraries/Commands.sol` (6-49).
  Composes raw subsystems (`stepSession` + `stepDispatch`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.UniswapUniversalRouter
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def BPS_DENOM : Nat := 10_000          -- `BipsLibrary.BPS` (`Payments.sol:45, 49`)
def FULL_PREC_DENOM : Nat := 10^18     -- `Payments.sol:59, 62, 66`
def FLAG_ALLOW_REVERT : Nat := 0x80    -- `Commands.sol:8`
def COMMAND_TYPE_MASK : Nat := 0x7f    -- `Commands.sol:9`
def specWeth : TokenSpec := { tokenAddr := Evm.Vm.addr 0xc02a, flags := {} }
inductive RouterAccount where | router | user | mevSearcher | pool | feeRecipient deriving DecidableEq, Repr, Inhabited
/-- Global Uniswap Universal Router state (`UniversalRouter.sol`, `Lock.sol`, `Locker.sol`, `Payments.sol`). -/
structure RouterWorld where
  blockTimestamp           : Nat
  locker                   : Option RouterAccount -- EIP-1153 `Locker.tload(LOCKER_SLOT)` (`Locker.sol:9, 18-22`)
  ethBal                   : RouterAccount → Nat
  tokenBal                 : RouterAccount → Nat
  totalEthSupply           : Nat
  totalTokenSupply         : Nat
  permit2Allowance         : RouterAccount → Nat  -- `Permit2Payments.sol:20-22`
  lastExecOk               : Bool
  lastAllowRevertSwallowed : Bool
  tokenSpec                : TokenSpec
def updAcc (f : RouterAccount → Nat) (a : RouterAccount) (v : Nat) : RouterAccount → Nat := fun x => if x == a then v else f x
def sumAcc (f : RouterAccount → Nat) : Nat := f .router + f .user + f .mevSearcher + f .pool + f .feeRecipient
def transferAcc (f : RouterAccount → Nat) (src dst : RouterAccount) (amt : Nat) : RouterAccount → Nat :=
  if src == dst then f else updAcc (updAcc f src (f src - amt)) dst (f dst + amt)
inductive SessionAction where | beginExecute (caller : RouterAccount) (deadline msgValue : Nat) | endExecute | advanceTime (dt : Nat) deriving DecidableEq, Repr
inductive DispatchAction where
  | permit2TransferFrom (recipient : RouterAccount) (amount : Nat)
  | sweep (isEth : Bool) (recipient : RouterAccount) (amountMin : Nat)
  | payPortion (isEth : Bool) (recipient : RouterAccount) (bips : Nat)
  | swapOrSubPlan (amountIn amountOutMin poolOut : Nat) (allowRevert : Bool) deriving DecidableEq, Repr

/-- Raw session/lock/deadline subsystem (`UniversalRouter.sol:29-32, 40-46, 70`, `Lock.sol:14-25`, `Locker.sol:11-26`). -/
def stepSession (s : RouterWorld) (act : SessionAction) : RuntimeResult RouterWorld :=
  match act with
  | .beginExecute caller deadline msgValue =>
      if s.blockTimestamp > deadline then .error (.Revert "TransactionDeadlinePassed")
      else if caller != .router then
        if s.locker != none then .error (.Revert "ContractLocked")
        else if msgValue > s.ethBal caller then .error .InsufficientBalance
        else .ok { s with
          locker := some caller, ethBal := transferAcc s.ethBal caller .router msgValue,
          lastExecOk := true, lastAllowRevertSwallowed := false }
      else
        if s.locker == none then .error (.Revert "UnexpectedSelfCall")
        else if msgValue > s.ethBal .router then .error .InsufficientBalance
        else .ok s
  | .endExecute => if s.locker == none then .error (.Revert "NotLocked") else .ok { s with locker := none }
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Raw command dispatch subsystem (`Dispatcher.sol:57-184, 312-314`, `Payments.sol:42-86`, `Permit2Payments.sol:20-22`, `UniversalRouter.sol:82-86, 95-97`). -/
def stepDispatch (s : RouterWorld) (act : DispatchAction) : RuntimeResult RouterWorld :=
  match s.locker with
  | none => .error (.Revert "NotInExecuteContext")
  | some origSender =>
    match act with
    | .permit2TransferFrom recipient amount =>
        if amount > s.permit2Allowance origSender then .error (.Revert "InsufficientAllowance")
        else if amount > s.tokenBal origSender then .error .InsufficientBalance
        else .ok { s with
          permit2Allowance := updAcc s.permit2Allowance origSender (s.permit2Allowance origSender - amount),
          tokenBal := transferAcc s.tokenBal origSender recipient amount }
    | .sweep isEth recipient amountMin =>
        let bal := if isEth then s.ethBal .router else s.tokenBal .router
        if bal < amountMin then .error (.Revert (if isEth then "InsufficientETH" else "InsufficientToken"))
        else if isEth then .ok { s with ethBal := transferAcc s.ethBal .router recipient bal }
        else .ok { s with tokenBal := transferAcc s.tokenBal .router recipient bal }
    | .payPortion isEth recipient bips =>
        if bips > BPS_DENOM then .error (.Revert "InvalidBips")
        else
          let bal := if isEth then s.ethBal .router else s.tokenBal .router
          let amt := bal * bips / BPS_DENOM
          if isEth then .ok { s with ethBal := transferAcc s.ethBal .router recipient amt }
          else .ok { s with tokenBal := transferAcc s.tokenBal .router recipient amt }
    | .swapOrSubPlan amountIn amountOutMin poolOut allowRevert =>
        if poolOut < amountOutMin || amountIn > s.tokenBal .router || poolOut > s.tokenBal .pool then
          if allowRevert then .ok { s with lastExecOk := false, lastAllowRevertSwallowed := true }
          else .error (.Revert "ExecutionFailed")
        else
          let tb1 := transferAcc s.tokenBal .router .pool amountIn
          .ok { s with tokenBal := transferAcc tb1 .pool .router poolOut, lastExecOk := true }

/-- **Universal Router Global Conservation & Transient-Lock Invariant**. -/
def UniversalRouterGlobalInv (s : RouterWorld) : Prop :=
  sumAcc s.ethBal = s.totalEthSupply ∧ sumAcc s.tokenBal = s.totalTokenSupply ∧
  s.locker ≠ some .router ∧ s.tokenSpec.flags.feeBps = 0
def universalRouterSystem (init : RouterWorld → Prop) :
    EvmSystem RouterWorld (Action2 SessionAction DispatchAction) := compose2 init stepSession stepDispatch
private theorem transferAcc_sum (f : RouterAccount → Nat) (src dst : RouterAccount) (amt : Nat)
    (hLe : amt ≤ f src) : sumAcc (transferAcc f src dst amt) = sumAcc f := by
  cases src <;> cases dst <;> simp [transferAcc, sumAcc, updAcc] <;> omega
private theorem portion_le_bal (bal bips : Nat) (hBips : bips ≤ BPS_DENOM) :
    bal * bips / BPS_DENOM ≤ bal := by
  have hDiv := Nat.div_le_div_right (c := BPS_DENOM) (Nat.mul_le_mul_left bal hBips)
  have hPos : 0 < BPS_DENOM := by decide
  rw [Nat.mul_div_cancel bal hPos] at hDiv; exact hDiv

theorem stepSession_preserves_inv (s : RouterWorld) (act : SessionAction) (s' : RouterWorld)
    (hInv : UniversalRouterGlobalInv s) (hStep : stepSession s act = .ok s') : UniversalRouterGlobalInv s' := by
  rcases hInv with ⟨hEth, hTok, hLock, hFee⟩
  cases act with
  | beginExecute caller deadline msgValue =>
      simp only [stepSession] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      split at hStep
      · rename_i hNotRouter
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
        injection hStep with hEq; subst hEq
        have hLe : msgValue ≤ s.ethBal caller := by simp at hBal; omega
        have hNe : some caller ≠ some .router := by intro h; injection h with hc; subst hc; simp at hNotRouter
        exact ⟨by rw [transferAcc_sum _ _ _ _ hLe]; exact hEth, hTok, hNe, hFee⟩
      · rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq; exact ⟨hEth, hTok, hLock, hFee⟩
  | endExecute =>
      simp only [stepSession] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hEth, hTok, by simp, hFee⟩
  | advanceTime _ =>
      simp only [stepSession] at hStep; injection hStep with hEq; subst hEq; exact ⟨hEth, hTok, hLock, hFee⟩

theorem stepDispatch_preserves_inv (s : RouterWorld) (act : DispatchAction) (s' : RouterWorld)
    (hInv : UniversalRouterGlobalInv s) (hStep : stepDispatch s act = .ok s') : UniversalRouterGlobalInv s' := by
  rcases hInv with ⟨hEth, hTok, hLock, hFee⟩
  cases hL : s.locker with
  | none => simp [stepDispatch, hL] at hStep
  | some orig =>
    rw [hL] at hLock
    cases act with
    | permit2TransferFrom recipient amount =>
        simp only [stepDispatch, hL] at hStep
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
        injection hStep with hEq; subst hEq
        have hLe : amount ≤ s.tokenBal orig := by simp at hBal; omega
        exact ⟨hEth, by rw [transferAcc_sum _ _ _ _ hLe]; exact hTok, hLock, hFee⟩
    | sweep isEth recipient amountMin =>
        simp only [stepDispatch, hL] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        cases isEth
        · simp only [Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
          exact ⟨hEth, by rw [transferAcc_sum _ _ _ _ (Nat.le_refl _)]; exact hTok, hLock, hFee⟩
        · simp only [↓reduceIte] at hStep; injection hStep with hEq; subst hEq
          exact ⟨by rw [transferAcc_sum _ _ _ _ (Nat.le_refl _)]; exact hEth, hTok, hLock, hFee⟩
    | payPortion isEth recipient bips =>
        simp only [stepDispatch, hL] at hStep; rcases ite_err_eq_ok hStep with ⟨hBips, hStep⟩
        have hBipsLe : bips ≤ BPS_DENOM := by simp at hBips; omega
        cases isEth
        · simp only [Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
          exact ⟨hEth, by rw [transferAcc_sum _ _ _ _ (portion_le_bal _ _ hBipsLe)]; exact hTok, hLock, hFee⟩
        · simp only [↓reduceIte] at hStep; injection hStep with hEq; subst hEq
          exact ⟨by rw [transferAcc_sum _ _ _ _ (portion_le_bal _ _ hBipsLe)]; exact hEth, hTok, hLock, hFee⟩
    | swapOrSubPlan amountIn amountOutMin poolOut allowRevert =>
        simp only [stepDispatch, hL] at hStep
        split at hStep
        · cases allowRevert
          · simp at hStep
          · simp only [↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hEth, hTok, hLock, hFee⟩
        · rename_i hOk; injection hStep with hEq; subst hEq
          have hInLe : amountIn ≤ s.tokenBal .router := by simp at hOk; omega
          have hOutLe : poolOut ≤ s.tokenBal .pool := by simp at hOk; omega
          have hOutLe1 : poolOut ≤ transferAcc s.tokenBal .router .pool amountIn .pool := by
            simp [transferAcc, updAcc]; omega
          have hSum1 := transferAcc_sum s.tokenBal .router .pool amountIn hInLe
          have hSum2 := transferAcc_sum (transferAcc s.tokenBal .router .pool amountIn) .pool .router poolOut hOutLe1
          exact ⟨hEth, by dsimp only; rw [hSum2, hSum1]; exact hTok, hLock, hFee⟩

/-- **Inductive Closed-Universe ETH/ERC-20 Conservation & Lock Integrity Theorem** (`compose2_inductive_invariant`). -/
theorem universal_router_global_inv_inductive (init : RouterWorld → Prop)
    (hInit : ∀ s, init s → UniversalRouterGlobalInv s) :
    ∀ s, Reachable (universalRouterSystem init) s → UniversalRouterGlobalInv s :=
  compose2_inductive_invariant init UniversalRouterGlobalInv stepSession stepDispatch
    hInit stepSession_preserves_inv stepDispatch_preserves_inv

/-- **Deadline Enforcement Theorem** (`UniversalRouter.sol:29-32`). -/
theorem expired_deadline_always_reverts (s : RouterWorld) (caller : RouterAccount) (deadline msgValue : Nat)
    (hExp : s.blockTimestamp > deadline) :
    ∀ s', stepSession s (.beginExecute caller deadline msgValue) ≠ .ok s' := by
  intro s' h; simp [stepSession, hExp] at h

/-- **EIP-1153 External Reentrancy Lock Theorem** (`Lock.sol:14-18`, `Locker.sol:24-26`). -/
theorem external_reentrancy_blocked (s : RouterWorld) (orig caller : RouterAccount) (deadline msgValue : Nat)
    (hLocked : s.locker = some orig) (hExt : caller ≠ .router) :
    ∀ s', stepSession s (.beginExecute caller deadline msgValue) ≠ .ok s' := by
  intro s' h; have hNe : (caller != .router) = true := bne_iff_ne.mpr hExt
  simp only [stepSession, hLocked, hNe, ↓reduceIte] at h; split at h <;> simp at h

def wInitial : RouterWorld := {
  blockTimestamp := 1000, locker := none,
  ethBal := fun a => match a with | .router => 500 | .user => 1000 | _ => 0,
  tokenBal := fun a => match a with | .user => 1000 | .pool => 5000 | _ => 0,
  totalEthSupply := 1500, totalTokenSupply := 6000,
  permit2Allowance := fun a => if a == .user then 1000 else 0,
  lastExecOk := true, lastAllowRevertSwallowed := false, tokenSpec := specWeth }
theorem wInitial_valid : UniversalRouterGlobalInv wInitial := ⟨rfl, rfl, by simp [wInitial], rfl⟩
/-- **Real Seam 1 (`ALLOW_REVERT` Partial Failure Strands Input Tokens on Router for Permissionless MEV `SWEEP`)**
    (`UniversalRouter.sol:82-86, 95-97`, `Dispatcher.sol:102-112, 130-148`, `Payments.sol:75-86`). -/
theorem counterexample_allow_revert_strands_tokens_for_mev_sweep_seam :
    ∃ s1 s2 s3 s4 s5 s6 s7,
      stepSession  wInitial (.beginExecute .user 2000 0) = .ok s1 ∧
      stepDispatch s1 (.permit2TransferFrom .router 1000) = .ok s2 ∧
      stepDispatch s2 (.swapOrSubPlan 1000 900 500 true) = .ok s3 ∧
      stepSession  s3 .endExecute = .ok s4 ∧
      stepSession  s4 (.beginExecute .mevSearcher 2000 0) = .ok s5 ∧
      stepDispatch s5 (.sweep false .mevSearcher 1) = .ok s6 ∧
      stepSession  s6 .endExecute = .ok s7 ∧ UniversalRouterGlobalInv s7 ∧
      s7.tokenBal .user = 0 ∧ s7.tokenBal .router = 0 ∧ s7.tokenBal .mevSearcher = 1000 := by
  let s1 : RouterWorld := { wInitial with locker := some .user }
  let s2 : RouterWorld := { s1 with permit2Allowance := (fun _ => 0), tokenBal := (fun a => match a with | .router => 1000 | .pool => 5000 | _ => 0) }
  let s3 : RouterWorld := { s2 with lastExecOk := false, lastAllowRevertSwallowed := true }
  let s4 : RouterWorld := { s3 with locker := none }
  let s5 : RouterWorld := { s4 with locker := some .mevSearcher, lastExecOk := true, lastAllowRevertSwallowed := false }
  let s6 : RouterWorld := { s5 with tokenBal := (fun a => match a with | .mevSearcher => 1000 | .pool => 5000 | _ => 0) }
  let s7 : RouterWorld := { s6 with locker := none }
  have h1 : stepSession wInitial (.beginExecute .user 2000 0) = .ok s1 := by
    simp [stepSession, s1, wInitial]; funext a; cases a <;> rfl
  have h2 : stepDispatch s1 (.permit2TransferFrom .router 1000) = .ok s2 := by
    simp [stepDispatch, s1, s2, wInitial]; constructor <;> (funext a; cases a <;> rfl)
  have h3 : stepDispatch s2 (.swapOrSubPlan 1000 900 500 true) = .ok s3 := rfl
  have h4 : stepSession s3 .endExecute = .ok s4 := rfl
  have h5 : stepSession s4 (.beginExecute .mevSearcher 2000 0) = .ok s5 := by
    simp [stepSession, s4, s5, s3, s2, s1, wInitial]; funext a; cases a <;> rfl
  have h6 : stepDispatch s5 (.sweep false .mevSearcher 1) = .ok s6 := by
    simp [stepDispatch, s5, s6, s4, s3, s2, s1, wInitial]; funext a; cases a <;> rfl
  have h7 : stepSession s6 .endExecute = .ok s7 := rfl
  have hInv7 : UniversalRouterGlobalInv s7 :=
    stepSession_preserves_inv _ _ _ (stepDispatch_preserves_inv _ _ _ (stepSession_preserves_inv _ _ _
      (stepSession_preserves_inv _ _ _ (stepDispatch_preserves_inv _ _ _ (stepDispatch_preserves_inv _ _ _
        (stepSession_preserves_inv _ _ _ wInitial_valid h1) h2) h3) h4) h5) h6) h7
  exact ⟨s1, s2, s3, s4, s5, s6, s7, h1, h2, h3, h4, h5, h6, h7, hInv7, rfl, rfl, rfl⟩

/-- **Real Seam 2 (Permissionless `SWEEP` Steals Un-Swept ETH Residual Left on Router)** (`Dispatcher.sol:130-148`, `Payments.sol:75-80`). -/
theorem counterexample_permissionless_eth_sweep_seam :
    ∃ s1 s2 s3,
      stepSession wInitial (.beginExecute .mevSearcher 2000 0) = .ok s1 ∧
      stepDispatch s1 (.sweep true .mevSearcher 1) = .ok s2 ∧ stepSession s2 .endExecute = .ok s3 ∧
      UniversalRouterGlobalInv s3 ∧ s3.ethBal .router = 0 ∧ s3.ethBal .mevSearcher = 500 := by
  let s1 : RouterWorld := { wInitial with locker := some .mevSearcher }
  let s2 : RouterWorld := { s1 with ethBal := (fun a => match a with | .mevSearcher => 500 | .user => 1000 | _ => 0) }
  let s3 : RouterWorld := { s2 with locker := none }
  have h1 : stepSession wInitial (.beginExecute .mevSearcher 2000 0) = .ok s1 := by
    simp [stepSession, s1, wInitial]; funext a; cases a <;> rfl
  have h2 : stepDispatch s1 (.sweep true .mevSearcher 1) = .ok s2 := by
    simp [stepDispatch, s1, s2, wInitial]; funext a; cases a <;> rfl
  have h3 : stepSession s2 .endExecute = .ok s3 := rfl
  exact ⟨s1, s2, s3, h1, h2, h3,
    stepSession_preserves_inv _ _ _ (stepDispatch_preserves_inv _ _ _
      (stepSession_preserves_inv _ _ _ wInitial_valid h1) h2) h3, rfl, rfl⟩

end Evm.Protocols.UniswapUniversalRouter
