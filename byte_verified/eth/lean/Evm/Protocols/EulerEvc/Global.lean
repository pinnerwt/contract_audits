/-
  Evm/Protocols/EulerEvc/Global.lean — Formal Verification of Euler Ethereum Vault Connector (EVC)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/euler-evk/src/`):
    `EthereumVaultConnector.sol` (18-1234), `ExecutionContext.sol` (5-90), `Set.sol` (7-120).
  Composes raw subsystems (`stepAccount` + `stepExec`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.EulerEvc
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def SET_MAX_ELEMENTS : Nat := 10 -- `Set.sol:7`
inductive OwnerPrefix where | alice | bob deriving DecidableEq, Repr, Inhabited
inductive SubId where | sub0 | sub1 deriving DecidableEq, Repr, Inhabited
def SubId.toNat : SubId → Nat | .sub0 => 0 | .sub1 => 1

/-- 19-byte address prefix + 8-bit sub-account ID (`EthereumVaultConnector.sol:29,54-61,1182-1195`). -/
structure EvcAccount where
  prefixId : OwnerPrefix
  subId    : SubId
  deriving DecidableEq, Repr, Inhabited

def haveCommonOwner (a b : EvcAccount) : Bool := a.prefixId == b.prefixId
inductive EvcVault where | vaultA | vaultB | vaultC deriving DecidableEq, Repr, Inhabited
inductive EvcCaller where | owner (p : OwnerPrefix) | operator (opId : Nat) | vault (v : EvcVault)
  deriving DecidableEq, Repr, Inhabited

/-- Global Euler EVC state (`EthereumVaultConnector.sol:69-87`, `ExecutionContext.sol:22-33`). -/
structure EvcWorld where
  ownerRegistered             : OwnerPrefix → Bool         -- `ownerLookup[prefix].owner != 0` (`L78`)
  lockdownMode                : OwnerPrefix → Bool         -- `ownerLookup[prefix].isLockdownMode` (`L73`)
  operatorBitField            : OwnerPrefix → Nat → Nat    -- `operatorLookup[prefix][op]` (`L80`)
  controllers                 : EvcAccount → List EvcVault -- `accountControllers[acc]` (`L86`)
  collaterals                 : EvcAccount → List EvcVault -- `accountCollaterals[acc]` (`L84`)
  accountStatusChecks         : List EvcAccount            -- transient `accountStatusChecks` (`L698`)
  vaultStatusChecks           : List EvcVault              -- transient `vaultStatusChecks` (`L725`)
  checksDeferred              : Bool                       -- `ExecutionContext.sol:25`
  checksInProgress            : Bool                       -- `ExecutionContext.sol:26-27`
  controlCollateralInProgress : Bool                       -- `ExecutionContext.sol:28-29`
  accountSolvent              : EvcAccount → Bool          -- `IVault.checkAccountStatus` (`L945-950`)
  vaultHealthy                : EvcVault → Bool            -- `IVault.checkVaultStatus` (`L985-988`)

def setInsert [BEq α] (x : α) (xs : List α) : List α := if xs.contains x then xs else x :: xs
def setRemove [BEq α] (x : α) (xs : List α) : List α := xs.filter (fun y => !(y == x))
def updAcc [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β := fun x => if x = a then v else f x
def updOp (f : OwnerPrefix → Nat → Nat) (p : OwnerPrefix) (op v : Nat) : OwnerPrefix → Nat → Nat :=
  fun p' op' => if p' = p ∧ op' = op then v else f p' op'

/-- `isAccountOperatorAuthorizedInternal` (`L1205-1221`) & `authenticateCaller` (`L758-802`). -/
def isOperatorAuth (s : EvcWorld) (acc : EvcAccount) (opId : Nat) : Bool :=
  s.ownerRegistered acc.prefixId && ((s.operatorBitField acc.prefixId opId &&& (1 <<< acc.subId.toNat)) != 0)
def isAuthorized (s : EvcWorld) (caller : EvcCaller) (acc : EvcAccount) (allowOp : Bool) : Bool :=
  match caller with | .owner p => p == acc.prefixId | .operator opId => allowOp && isOperatorAuth s acc opId | .vault _ => false
def canMutate (s : EvcWorld) (caller : EvcCaller) (acc : EvcAccount) : Bool :=
  !(s.checksInProgress || s.controlCollateralInProgress) && isAuthorized s caller acc true && !s.lockdownMode acc.prefixId

/-- `checkAccountStatusInternal` (`L935-960`) & `requireAccountStatusCheck` (`L696-702`). -/
def accountCheckOk (ctrls : List EvcVault) (solvent : Bool) : Bool :=
  if ctrls.length == 0 then true else if ctrls.length > 1 then false else solvent
def applyAccountCheck (s : EvcWorld) (acc : EvcAccount) : RuntimeResult EvcWorld :=
  if s.checksDeferred then .ok { s with accountStatusChecks := setInsert acc s.accountStatusChecks }
  else if (s.controllers acc).length > 1 then .error (.Revert "EVC_ControllerViolation")
  else if !accountCheckOk (s.controllers acc) (s.accountSolvent acc) then .error (.Revert "EVC_AccountStatusCheckFailed")
  else .ok s

inductive AccountAction where
  | setOperator (caller prefixId : OwnerPrefix) (opId bitField : Nat)
  | setLockdown (caller prefixId : OwnerPrefix) (enabled : Bool)
  | enableCollateral (caller : EvcCaller) (acc : EvcAccount) (v : EvcVault)
  | disableCollateral (caller : EvcCaller) (acc : EvcAccount) (v : EvcVault)
  | enableController (caller : EvcCaller) (acc : EvcAccount) (v : EvcVault)
  | disableController (v : EvcVault) (acc : EvcAccount) deriving DecidableEq, Repr

inductive ExecAction where
  | beginBatch | borrowInBatch (caller : EvcCaller) (acc : EvcAccount) (v : EvcVault)
  | repayInBatch (acc : EvcAccount) (v : EvcVault) | requireAccountCheck (acc : EvcAccount)
  | requireVaultCheck (v : EvcVault) | forgiveAccountCheck (v : EvcVault) (acc : EvcAccount)
  | forgiveVaultCheck (v : EvcVault) | endBatch deriving DecidableEq, Repr

/-- Raw account/collateral/controller management subsystem (`L291-480`). -/
def stepAccount (s : EvcWorld) (act : AccountAction) : RuntimeResult EvcWorld := match act with
  | .setOperator caller p opId bf => -- `L343-359`
      if caller != p then .error (.Revert "EVC_NotAuthorized")
      else if s.operatorBitField p opId == bf then .error (.Revert "EVC_InvalidOperatorStatus")
      else .ok { s with ownerRegistered := updAcc s.ownerRegistered p true, operatorBitField := updOp s.operatorBitField p opId bf }
  | .setLockdown caller p en => -- `L291-303`
      if caller != p then .error (.Revert "EVC_NotAuthorized")
      else if !en && s.checksDeferred then .error (.Revert "EVC_NotAuthorized")
      else .ok { s with ownerRegistered := updAcc s.ownerRegistered p true, lockdownMode := updAcc s.lockdownMode p en }
  | .enableCollateral caller acc v => -- `L416-426`
      if !canMutate s caller acc then .error (.Revert "EVC_NotAuthorized")
      else if !(s.collaterals acc).contains v && (s.collaterals acc).length >= SET_MAX_ELEMENTS then .error (.Revert "TooManyElements")
      else applyAccountCheck { s with collaterals := updAcc s.collaterals acc (setInsert v (s.collaterals acc)) } acc
  | .disableCollateral caller acc v => -- `L429-437`
      if !canMutate s caller acc then .error (.Revert "EVC_NotAuthorized")
      else applyAccountCheck { s with collaterals := updAcc s.collaterals acc (setRemove v (s.collaterals acc)) } acc
  | .enableController caller acc v => -- `L462-472`
      if !canMutate s caller acc then .error (.Revert "EVC_NotAuthorized")
      else if !(s.controllers acc).contains v && (s.controllers acc).length >= SET_MAX_ELEMENTS then .error (.Revert "TooManyElements")
      else applyAccountCheck { s with controllers := updAcc s.controllers acc (setInsert v (s.controllers acc)) } acc
  | .disableController v acc => -- `L475-480`
      if s.checksInProgress || s.controlCollateralInProgress then .error (.Revert "EVC_ChecksReentrancy")
      else applyAccountCheck { s with controllers := updAcc s.controllers acc (setRemove v (s.controllers acc)) } acc

/-- Raw execution-context, batch, and deferred status-check subsystem (`L553-745, L916-1018`). -/
def stepExec (s : EvcWorld) (act : ExecAction) : RuntimeResult EvcWorld := match act with
  | .beginBatch => if s.checksInProgress || s.controlCollateralInProgress then .error (.Revert "EVC_ChecksReentrancy") else .ok { s with checksDeferred := true } -- `L600-602`
  | .borrowInBatch caller acc v => -- `L605-611, L737-745`
      if !s.checksDeferred then .error (.Revert "EVC_ChecksNotDeferred")
      else if !canMutate s caller acc then .error (.Revert "EVC_NotAuthorized")
      else .ok { s with accountSolvent := updAcc s.accountSolvent acc false, accountStatusChecks := setInsert acc s.accountStatusChecks, vaultStatusChecks := setInsert v s.vaultStatusChecks }
  | .repayInBatch acc v => .ok { s with accountSolvent := updAcc s.accountSolvent acc true, vaultHealthy := updAcc s.vaultHealthy v true }
  | .requireAccountCheck acc => applyAccountCheck s acc -- `L696-702`
  | .requireVaultCheck v => -- `L723-729`
      if s.checksDeferred then .ok { s with vaultStatusChecks := setInsert v s.vaultStatusChecks }
      else if !s.vaultHealthy v then .error (.Revert "EVC_VaultStatusCheckFailed") else .ok s
  | .forgiveAccountCheck v acc => -- `L705-713`: `onlyController(acc)` (`L133-148`)
      if s.checksInProgress then .error (.Revert "EVC_ChecksReentrancy")
      else if (s.controllers acc).length != 1 then .error (.Revert "EVC_ControllerViolation")
      else if s.controllers acc != [v] then .error (.Revert "EVC_NotAuthorized")
      else .ok { s with accountStatusChecks := setRemove acc s.accountStatusChecks }
  | .forgiveVaultCheck v => if s.checksInProgress then .error (.Revert "EVC_ChecksReentrancy") else .ok { s with vaultStatusChecks := setRemove v s.vaultStatusChecks } -- `L732-734`
  | .endBatch => -- `L613, L916-925, L1014-1018`: `restoreExecutionContext` + `checkStatusAll`
      if !s.checksDeferred then .error (.Revert "EVC_ChecksNotDeferred")
      else if !s.accountStatusChecks.all (fun a => accountCheckOk (s.controllers a) (s.accountSolvent a)) then .error (.Revert "EVC_AccountStatusCheckFailed")
      else if !s.vaultStatusChecks.all (fun v => s.vaultHealthy v) then .error (.Revert "EVC_VaultStatusCheckFailed")
      else .ok { s with checksDeferred := false, accountStatusChecks := [], vaultStatusChecks := [] }

/-- Core EVC Global Invariant: locks never leak, sets bounded by `SET_MAX_ELEMENTS`,
    no deferred checks linger outside batches, and any account with `> 1` controller
    MUST be inside a deferred batch AND queued in `accountStatusChecks`. -/
def EvcGlobalInv (s : EvcWorld) : Prop :=
  s.checksInProgress = false ∧ s.controlCollateralInProgress = false ∧
  (∀ acc, (s.controllers acc).length ≤ SET_MAX_ELEMENTS ∧ (s.collaterals acc).length ≤ SET_MAX_ELEMENTS) ∧
  (s.checksDeferred = false → s.accountStatusChecks = [] ∧ s.vaultStatusChecks = []) ∧
  (∀ acc, (s.controllers acc).length > 1 → s.checksDeferred = true ∧ acc ∈ s.accountStatusChecks)

private theorem ite_err_eq_ok {α : Type} {p : Prop} [Decidable p] {e : RuntimeError} {r : RuntimeResult α} {v : α}
    (h : (if p then .error e else r) = .ok v) : ¬p ∧ r = .ok v := by by_cases hp : p <;> simp_all
private theorem mem_setInsert_self [BEq α] [LawfulBEq α] (x : α) (xs : List α) : x ∈ setInsert x xs := by
  unfold setInsert; split <;> first | exact List.contains_iff_mem.mp ‹_› | exact List.mem_cons_self
private theorem mem_setInsert_of_mem [BEq α] [LawfulBEq α] {x y : α} {xs : List α} (h : y ∈ xs) : y ∈ setInsert x xs := by
  unfold setInsert; split <;> first | exact h | exact List.mem_cons_of_mem x h
private theorem len_setInsert_le [BEq α] (x : α) (xs : List α)
    (h : ¬(xs.contains x = true) → xs.length < SET_MAX_ELEMENTS) (hb : xs.length ≤ SET_MAX_ELEMENTS) :
    (setInsert x xs).length ≤ SET_MAX_ELEMENTS := by
  unfold setInsert; split <;> first | exact hb | (rename_i hnc; simp; have := h hnc; omega)
private theorem mem_setRemove_of_ne [BEq α] [LawfulBEq α] {x y : α} {xs : List α} (h : y ∈ xs) (hne : y ≠ x) :
    y ∈ setRemove x xs := by unfold setRemove; rw [List.mem_filter]; exact ⟨h, by simp [hne]⟩

private theorem applyAccountCheck_preserves {s s' : EvcWorld} {acc : EvcAccount}
    (hStep : applyAccountCheck s acc = .ok s') (hL : s.checksInProgress = false ∧ s.controlCollateralInProgress = false)
    (hB : ∀ a, (s.controllers a).length ≤ SET_MAX_ELEMENTS ∧ (s.collaterals a).length ≤ SET_MAX_ELEMENTS)
    (hN : s.checksDeferred = false → s.accountStatusChecks = [] ∧ s.vaultStatusChecks = [])
    (hC : ∀ a, a ≠ acc → (s.controllers a).length > 1 → s.checksDeferred = true ∧ a ∈ s.accountStatusChecks) : EvcGlobalInv s' := by
  unfold applyAccountCheck at hStep; cases hd : s.checksDeferred
  · simp [hd] at hStep; rcases ite_err_eq_ok hStep with ⟨hLen, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩
    injection hEq with hEq; subst hEq; refine ⟨hL.1, hL.2, hB, hN, fun a ha => ?_⟩
    by_cases hEqA : a = acc <;> first | (subst hEqA; omega) | exact hC a hEqA ha
  · simp [hd] at hStep; subst hStep; refine ⟨hL.1, hL.2, hB, (by intro h; cases h), fun a ha => ?_⟩
    by_cases hEqA : a = acc <;> first | (subst hEqA; exact ⟨rfl, mem_setInsert_self a s.accountStatusChecks⟩) | exact ⟨rfl, mem_setInsert_of_mem (hC a hEqA ha).2⟩

theorem stepAccount_preserves_inv (s : EvcWorld) (act : AccountAction) (s' : EvcWorld)
    (hInv : EvcGlobalInv s) (hStep : stepAccount s act = .ok s') : EvcGlobalInv s' := by
  rcases hInv with ⟨hCIP, hCCIP, hB, hN, hC⟩; cases act with
  | setOperator c p op bf | setLockdown c p en =>
      simp only [stepAccount] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩
      injection hEq with hEq; subst hEq; exact ⟨hCIP, hCCIP, hB, hN, hC⟩
  | enableCollateral c acc v =>
      simp only [stepAccount] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCap, hStep⟩
      refine applyAccountCheck_preserves hStep ⟨hCIP, hCCIP⟩ (fun a => ?_) hN (fun a _ => hC a)
      by_cases hEq : a = acc <;> first | (subst hEq; simp only [updAcc, ↓reduceIte]; exact ⟨(hB a).1, len_setInsert_le v _ (fun hnc => by simp at hCap; have := hCap (by simpa using hnc); omega) (hB a).2⟩) | (simp only [updAcc, hEq, ↓reduceIte]; exact hB a)
  | disableCollateral c acc v =>
      simp only [stepAccount] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      refine applyAccountCheck_preserves hStep ⟨hCIP, hCCIP⟩ (fun a => ?_) hN (fun a _ => hC a)
      by_cases hEq : a = acc <;> first | (subst hEq; simp only [updAcc, ↓reduceIte]; exact ⟨(hB a).1, Nat.le_trans (List.length_filter_le _ _) (hB a).2⟩) | (simp only [updAcc, hEq, ↓reduceIte]; exact hB a)
  | enableController c acc v =>
      simp only [stepAccount] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCap, hStep⟩
      refine applyAccountCheck_preserves hStep ⟨hCIP, hCCIP⟩ (fun a => ?_) hN (fun a hne ha => by simp only [updAcc, hne, ↓reduceIte] at ha; exact hC a ha)
      by_cases hEq : a = acc <;> first | (subst hEq; simp only [updAcc, ↓reduceIte]; exact ⟨len_setInsert_le v _ (fun hnc => by simp at hCap; have := hCap (by simpa using hnc); omega) (hB a).1, (hB a).2⟩) | (simp only [updAcc, hEq, ↓reduceIte]; exact hB a)
  | disableController v acc =>
      simp only [stepAccount] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      refine applyAccountCheck_preserves hStep ⟨hCIP, hCCIP⟩ (fun a => ?_) hN (fun a hne ha => by simp only [updAcc, hne, ↓reduceIte] at ha; exact hC a ha)
      by_cases hEq : a = acc <;> first | (subst hEq; simp only [updAcc, ↓reduceIte]; exact ⟨Nat.le_trans (List.length_filter_le _ _) (hB a).1, (hB a).2⟩) | (simp only [updAcc, hEq, ↓reduceIte]; exact hB a)

theorem stepExec_preserves_inv (s : EvcWorld) (act : ExecAction) (s' : EvcWorld)
    (hInv : EvcGlobalInv s) (hStep : stepExec s act = .ok s') : EvcGlobalInv s' := by
  rcases hInv with ⟨hCIP, hCCIP, hB, hN, hC⟩; cases act with
  | beginBatch => simp only [stepExec] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩; injection hEq with hEq; subst hEq; exact ⟨hCIP, hCCIP, hB, (by intro h; cases h), fun a ha => ⟨rfl, (hC a ha).2⟩⟩
  | borrowInBatch c acc v => simp only [stepExec] at hStep; rcases ite_err_eq_ok hStep with ⟨hd, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩; injection hEq with hEq; subst hEq; exact ⟨hCIP, hCCIP, hB, (by intro h; simp_all), fun a ha => ⟨(hC a ha).1, mem_setInsert_of_mem (hC a ha).2⟩⟩
  | repayInBatch acc v => simp only [stepExec] at hStep; injection hStep with hEq; subst hEq; exact ⟨hCIP, hCCIP, hB, hN, hC⟩
  | requireAccountCheck acc => exact applyAccountCheck_preserves hStep ⟨hCIP, hCCIP⟩ hB hN (fun a _ => hC a)
  | requireVaultCheck v =>
      simp only [stepExec] at hStep; cases hd : s.checksDeferred
      · simp [hd] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩; injection hEq with hEq; subst hEq; exact ⟨hCIP, hCCIP, hB, hN, hC⟩
      · simp [hd] at hStep; subst hStep; exact ⟨hCIP, hCCIP, hB, (by intro h; cases h), fun a ha => ⟨rfl, (hC a ha).2⟩⟩
  | forgiveAccountCheck v acc =>
      simp only [stepExec] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLen1, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩; injection hEq with hEq; subst hEq
      refine ⟨hCIP, hCCIP, hB, fun hd => by rcases hN hd with ⟨hA, hV⟩; exact ⟨by simp [setRemove, hA], hV⟩, fun a ha => ?_⟩
      dsimp at ha; have hne : a ≠ acc := by intro hEq; subst hEq; simp at hLen1; omega
      exact ⟨(hC a ha).1, mem_setRemove_of_ne (hC a ha).2 hne⟩
  | forgiveVaultCheck v => simp only [stepExec] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩; injection hEq with hEq; subst hEq; exact ⟨hCIP, hCCIP, hB, fun hd => by rcases hN hd with ⟨hA, hV⟩; exact ⟨hA, by simp [setRemove, hV]⟩, hC⟩
  | endBatch =>
      simp only [stepExec] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAccOk, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hEq⟩; injection hEq with hEq; subst hEq
      refine ⟨hCIP, hCCIP, hB, fun _ => ⟨rfl, rfl⟩, fun a ha => ?_⟩
      dsimp at ha; have hAll : s.accountStatusChecks.all (fun a => accountCheckOk (s.controllers a) (s.accountSolvent a)) = true := by
        cases h : s.accountStatusChecks.all (fun a => accountCheckOk (s.controllers a) (s.accountSolvent a)) <;> simp_all
      have hOk := List.all_eq_true.mp hAll a (hC a ha).2; unfold accountCheckOk at hOk
      have h0 : ((s.controllers a).length == 0) = false := beq_false_of_ne (by omega)
      simp [h0, ha] at hOk

/-- **Global Composed Inductive Invariant** via `compose2_inductive_invariant`. -/
theorem evc_global_invariant (init : EvcWorld → Prop) (hInit : ∀ s, init s → EvcGlobalInv s) :
    ∀ s, Reachable (compose2 init stepAccount stepExec) s → EvcGlobalInv s :=
  compose2_inductive_invariant init EvcGlobalInv stepAccount stepExec hInit stepAccount_preserves_inv stepExec_preserves_inv

/-- **Corollary (Single-Controller Isolation)**: Outside deferred batches, every account has `≤ 1` controller. -/
theorem evc_single_controller_outside_batch (s : EvcWorld) (hInv : EvcGlobalInv s)
    (hNoDef : s.checksDeferred = false) (acc : EvcAccount) : (s.controllers acc).length ≤ 1 := by
  by_cases hGt : (s.controllers acc).length > 1 <;> first | (have h := hInv.2.2.2.2 acc hGt; simp [hNoDef] at h) | omega

/-- **Machine-Checked Counterexample Seam (`forgiveAccountStatusCheck` + Mid-Batch Insolvency)**. -/
def aliceSub0 : EvcAccount := ⟨.alice, .sub0⟩
def witnessEvcState : EvcWorld :=
  { ownerRegistered := fun p => p == .alice, lockdownMode := fun _ => false, operatorBitField := fun _ _ => 0
    controllers := updAcc (fun _ => []) aliceSub0 [.vaultA], collaterals := updAcc (fun _ => []) aliceSub0 [.vaultB]
    accountStatusChecks := [], vaultStatusChecks := [], checksDeferred := false, checksInProgress := false
    controlCollateralInProgress := false, accountSolvent := fun _ => true, vaultHealthy := fun _ => true }

theorem counterexample_evc_forgive_insolvency_and_midbatch_seam :
    ∃ s1 s2 s3 s4,
      EvcGlobalInv witnessEvcState ∧ stepExec witnessEvcState .beginBatch = .ok s1 ∧ EvcGlobalInv s1 ∧
      stepExec s1 (.borrowInBatch (.owner .alice) aliceSub0 .vaultA) = .ok s2 ∧ EvcGlobalInv s2 ∧
      s2.checksDeferred = true ∧ s2.accountSolvent aliceSub0 = false ∧
      stepExec s2 .endBatch = .error (.Revert "EVC_AccountStatusCheckFailed") ∧
      stepExec s2 (.forgiveAccountCheck .vaultA aliceSub0) = .ok s3 ∧ EvcGlobalInv s3 ∧
      stepExec s3 .endBatch = .ok s4 ∧ EvcGlobalInv s4 ∧
      s4.checksDeferred = false ∧ s4.accountSolvent aliceSub0 = false := by
  have hInv0 : EvcGlobalInv witnessEvcState := ⟨rfl, rfl, fun a => by cases a with | mk p sub => cases p <;> cases sub <;> decide,
    fun _ => ⟨rfl, rfl⟩, fun a ha => by cases a with | mk p sub => cases p <;> cases sub <;> simp [witnessEvcState, updAcc, aliceSub0] at ha⟩
  let s1 := { witnessEvcState with checksDeferred := true }
  let s2 := { s1 with accountSolvent := updAcc s1.accountSolvent aliceSub0 false, accountStatusChecks := [aliceSub0], vaultStatusChecks := [.vaultA] }
  let s3 := { s2 with accountStatusChecks := [] }
  let s4 := { s3 with checksDeferred := false, accountStatusChecks := [], vaultStatusChecks := [] }
  have h1 : stepExec witnessEvcState .beginBatch = .ok s1 := rfl
  have h2 : stepExec s1 (.borrowInBatch (.owner .alice) aliceSub0 .vaultA) = .ok s2 := rfl
  have h3 : stepExec s2 (.forgiveAccountCheck .vaultA aliceSub0) = .ok s3 := rfl
  have h4 : stepExec s3 .endBatch = .ok s4 := rfl
  exact ⟨s1, s2, s3, s4, hInv0, h1, stepExec_preserves_inv _ _ _ hInv0 h1, h2,
         stepExec_preserves_inv _ _ _ (stepExec_preserves_inv _ _ _ hInv0 h1) h2, rfl, rfl, rfl, h3,
         stepExec_preserves_inv _ _ _ (stepExec_preserves_inv _ _ _ (stepExec_preserves_inv _ _ _ hInv0 h1) h2) h3, h4,
         stepExec_preserves_inv _ _ _ (stepExec_preserves_inv _ _ _ (stepExec_preserves_inv _ _ _ (stepExec_preserves_inv _ _ _ hInv0 h1) h2) h3) h4,
         rfl, rfl⟩

end Evm.Protocols.EulerEvc
