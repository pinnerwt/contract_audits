/-
  Evm/Protocols/ConnextEverclear/Global.lean — Formal Verification of Connext Amarok Bridge (#145)
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/connext/packages/deployments/contracts/contracts/core/connext/`):
    - `facets/BaseConnextFacet.sol`: `nonReentrant`/`nonXCallReentrant` (`:35-61`), role modifiers (`:66-104`), `whenNotPaused` (`:109-112`).
    - `facets/BridgeFacet.sol`: `xcall` (`:299-330, 574-711`), `execute` (`:446-478, 753-949`), `forceReceiveLocal` (`:543-557`), `_executePortalTransfer` (`:1024-1049`).
    - `facets/RoutersFacet.sol`: `setLiquidityFeeNumerator` (`:301-311`), `addRouterLiquidity` (`:446-464, 550-583`), `removeRouterLiquidity` (`:476-504, 592-631`).
    - `facets/InboxFacet.sol`: `handle` (`:113-136`), `_reconcile` (`:148-199`, unpaused). `facets/PortalFacet.sol`: `repayAavePortal` (`:98-143`).
    - `facets/ProposedOwnableFacet.sol`: `pause` (`onlyOwnerOrWatcher`, `:265-268`), `unpause` (`onlyOwnerOrAdmin`, `:270-273`).
    - `libraries/AssetLogic.sol`: `handleIncomingAsset` (`:55-77`, rejects FoT), `handleOutgoingAsset` (`:85-99`).
  Composes raw subsystems (`stepUserRouter` + `stepBridge`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.ConnextEverclear
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def updNat {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x == k then v else m x
/-- `DestinationTransferStatus` (`LibConnextStorage.sol:38-43`). -/
inductive TransferStatus where | None | Reconciled | Executed | Completed deriving DecidableEq, Repr

/-- Multi-account adversarial global state of Connext Amarok Diamond (`LibConnextStorage.sol`). -/
structure ConnextWorld where
  escrowBal             : Nat                  -- ERC-20 balance held by Connext Diamond
  totalXCalled          : Nat                  -- Cumulative canonical `xcall` inflow (`BridgeFacet.sol:664, 1082`)
  totalRouterAdded      : Nat                  -- Cumulative `addRouterLiquidity` inflow (`RoutersFacet.sol:576`)
  totalReconciledIn     : Nat                  -- Cumulative `InboxFacet.handle` credited tokens (`:132, 268`)
  totalExecutedOut      : Nat                  -- Cumulative escrow disbursed by fast/slow `execute` (`:963`)
  totalRouterRemoved    : Nat                  -- Cumulative `removeRouterLiquidity` outflow (`RoutersFacet.sol:628`)
  userBal               : Address → Nat        -- Multi-account external ERC-20 balances
  routerBal             : Address → Nat        -- `s.routerBalances[router][local]` (`RoutersFacet.sol:231`)
  approvedRouter        : Address → Bool       -- `s.routerConfigs[router].approved` (`RoutersFacet.sol:188`)
  portalApproved        : Address → Bool       -- `s.routerConfigs[router].portalApproved` (`RoutersFacet.sol:239`)
  transferStatus        : Nat → TransferStatus -- `s.transferStatus[transferId]` (`BridgeFacet.sol:217`)
  routedRouter          : Nat → Option Address -- `s.routedTransfers[transferId]` (`BridgeFacet.sol:213, 856`)
  receiveLocalOverride  : Nat → Bool           -- `s.receiveLocalOverride[transferId]` (`BridgeFacet.sol:553`)
  portalDebt            : Nat → Nat            -- `s.portalDebt[transferId]` (`BridgeFacet.sol:1041`)
  portalFeeDebt         : Nat → Nat            -- `s.portalFeeDebt[transferId]` (`BridgeFacet.sol:1044`)
  liquidityFeeNumerator : Nat                  -- `s.LIQUIDITY_FEE_NUMERATOR` (`[9500, 10000]`, `RoutersFacet.sol:305-307`)
  aavePortalFeeNum      : Nat                  -- `s.aavePortalFeeNumerator` (`PortalFacet.sol:82-87`)
  paused                : Bool                 -- `s._paused` (`BaseConnextFacet.sol:109-112`)
  owner                 : Address              -- Diamond `owner()` (`ProposedOwnableFacet.sol:80`)
  watcher               : Address              -- `Role.Watcher` (`ProposedOwnableFacet.sol:238, 265`)
  replica               : Address              -- Enrolled Connector Replica (`InboxFacet.sol:84-89`)
  token                 : TokenSpec            -- Local/canonical ERC-20 asset specification

inductive UserRouterAction where
  | xcall (caller : Address) (amount : Nat)                           -- `BridgeFacet.sol:299-330, 574-711`
  | addRouterLiquidity (caller router : Address) (amount : Nat)       -- `RoutersFacet.sol:446-464, 550-583`
  | removeRouterLiquidity (router to : Address) (amount : Nat)        -- `RoutersFacet.sol:498-504, 592-631`
  | forceReceiveLocal (tid : Nat)                                     -- `BridgeFacet.sol:543-557` (no `whenNotPaused`)
  deriving DecidableEq, Repr

inductive BridgeAction where
  | executeFast (caller to router : Address) (tid bridgedAmt : Nat)   -- `BridgeFacet.sol:446-478, 877-901`
  | executePortal (caller to router : Address) (tid bridgedAmt : Nat) -- `BridgeFacet.sol:887-897, 1024-1049`
  | executeSlow (caller to : Address) (tid bridgedAmt : Nat)          -- `BridgeFacet.sol:446-478, 824-828`
  | reconcile (caller : Address) (tid amount : Nat)                   -- `InboxFacet.sol:113-199` (no `whenNotPaused`)
  | pause (caller : Address) | unpause (caller : Address)             -- `ProposedOwnableFacet.sol:265-273`
  | setFeeNum (caller : Address) (num : Nat)                          -- `RoutersFacet.sol:301-311`
  deriving DecidableEq, Repr

/-- Raw user & router liquidity subsystem (`BridgeFacet.sol` + `RoutersFacet.sol` + `AssetLogic.sol:55-77`). -/
def stepUserRouter (s : ConnextWorld) (act : UserRouterAction) : RuntimeResult ConnextWorld :=
  match act with
  | .xcall caller amount =>
      if s.paused then .error (.Revert "BaseConnextFacet__whenNotPaused_paused")
      else if s.userBal caller < amount then .error .InsufficientBalance
      else if deliveredAmount s.token amount != amount then .error (.Revert "AssetLogic__handleIncomingAsset_feeOnTransferNotSupported")
      else .ok { s with escrowBal := s.escrowBal + amount, totalXCalled := s.totalXCalled + amount, userBal := updAddr s.userBal caller (s.userBal caller - amount) }
  | .addRouterLiquidity caller router amount =>
      if s.paused then .error (.Revert "BaseConnextFacet__whenNotPaused_paused")
      else if router == addr 0 then .error (.Revert "RoutersFacet__addLiquidityForRouter_routerEmpty")
      else if amount == 0 then .error (.Revert "RoutersFacet__addLiquidityForRouter_amountIsZero")
      else if !s.approvedRouter router then .error (.Revert "RoutersFacet__addLiquidityForRouter_badRouter")
      else if s.userBal caller < amount then .error .InsufficientBalance
      else if deliveredAmount s.token amount != amount then .error (.Revert "AssetLogic__handleIncomingAsset_feeOnTransferNotSupported")
      else .ok { s with escrowBal := s.escrowBal + amount, totalRouterAdded := s.totalRouterAdded + amount
                        routerBal := updAddr s.routerBal router (s.routerBal router + amount), userBal := updAddr s.userBal caller (s.userBal caller - amount) }
  | .removeRouterLiquidity router to amount =>
      if s.paused then .error (.Revert "BaseConnextFacet__whenNotPaused_paused")
      else if to == addr 0 then .error (.Revert "RoutersFacet__removeRouterLiquidity_recipientEmpty")
      else if amount == 0 then .error (.Revert "RoutersFacet__removeRouterLiquidity_amountIsZero")
      else if s.routerBal router < amount then .error (.Revert "RoutersFacet__removeRouterLiquidity_insufficientFunds")
      else if s.escrowBal < amount then .error .InsufficientBalance
      else .ok { s with escrowBal := s.escrowBal - amount, totalRouterRemoved := s.totalRouterRemoved + amount
                        routerBal := updAddr s.routerBal router (s.routerBal router - amount), userBal := updAddr s.userBal to (s.userBal to + deliveredAmount s.token amount) }
  | .forceReceiveLocal tid => .ok { s with receiveLocalOverride := updNat s.receiveLocalOverride tid true }

/-- Raw bridge execution, reconciliation & governance subsystem (`BridgeFacet` + `InboxFacet` + `ProposedOwnableFacet`). -/
def stepBridge (s : ConnextWorld) (act : BridgeAction) : RuntimeResult ConnextWorld :=
  match act with
  | .executeFast _caller to router tid bridgedAmt =>
      if s.paused then .error (.Revert "BaseConnextFacet__whenNotPaused_paused")
      else if s.transferStatus tid != .None then .error (.Revert "BridgeFacet__execute_badFastLiquidityStatus")
      else if !s.approvedRouter router then .error (.Revert "BridgeFacet__execute_notSupportedRouter")
      else let toSwap := (bridgedAmt * s.liquidityFeeNumerator) / 10000
        if s.routerBal router < toSwap then .error .InsufficientBalance
        else if s.escrowBal < toSwap then .error .InsufficientBalance
        else .ok { s with transferStatus := updNat s.transferStatus tid .Executed, routedRouter := updNat s.routedRouter tid (some router)
                          routerBal := updAddr s.routerBal router (s.routerBal router - toSwap), escrowBal := s.escrowBal - toSwap
                          totalExecutedOut := s.totalExecutedOut + toSwap, userBal := updAddr s.userBal to (s.userBal to + deliveredAmount s.token toSwap) }
  | .executePortal _caller to router tid bridgedAmt =>
      if s.paused then .error (.Revert "BaseConnextFacet__whenNotPaused_paused")
      else if s.transferStatus tid != .None then .error (.Revert "BridgeFacet__execute_badFastLiquidityStatus")
      else if !s.approvedRouter router then .error (.Revert "BridgeFacet__execute_notSupportedRouter")
      else if !s.portalApproved router then .error (.Revert "BridgeFacet__execute_notApprovedForPortals")
      else let toSwap := (bridgedAmt * s.liquidityFeeNumerator) / 10000
        if s.routerBal router >= toSwap then .error (.Revert "BridgeFacet__execute_useRouterLiquidity")
        else .ok { s with transferStatus := updNat s.transferStatus tid .Executed, routedRouter := updNat s.routedRouter tid (some router)
                          portalDebt := updNat s.portalDebt tid toSwap, portalFeeDebt := updNat s.portalFeeDebt tid ((s.aavePortalFeeNum * toSwap) / 10000)
                          userBal := updAddr s.userBal to (s.userBal to + deliveredAmount s.token toSwap) }
  | .executeSlow _caller to tid bridgedAmt =>
      if s.paused then .error (.Revert "BaseConnextFacet__whenNotPaused_paused")
      else if s.transferStatus tid != .Reconciled then .error (.Revert "BridgeFacet__execute_notReconciled")
      else if s.escrowBal < bridgedAmt then .error .InsufficientBalance
      else .ok { s with transferStatus := updNat s.transferStatus tid .Completed, escrowBal := s.escrowBal - bridgedAmt
                        totalExecutedOut := s.totalExecutedOut + bridgedAmt, userBal := updAddr s.userBal to (s.userBal to + deliveredAmount s.token bridgedAmt) }
  | .reconcile caller tid amount =>
      if caller != s.replica then .error (.Revert "InboxFacet__onlyReplica_notReplica")
      else match s.transferStatus tid with
      | .None => .ok { s with transferStatus := updNat s.transferStatus tid .Reconciled, escrowBal := s.escrowBal + amount, totalReconciledIn := s.totalReconciledIn + amount }
      | .Executed =>
          let nextRB := match s.routedRouter tid with | some r => updAddr s.routerBal r (s.routerBal r + amount) | none => s.routerBal
          .ok { s with transferStatus := updNat s.transferStatus tid .Completed, routerBal := nextRB, escrowBal := s.escrowBal + amount, totalReconciledIn := s.totalReconciledIn + amount }
      | .Reconciled | .Completed => .error (.Revert "InboxFacet__reconcile_alreadyReconciled")
  | .pause caller =>
      if caller != s.owner && caller != s.watcher then .error (.Revert "BaseConnextFacet__onlyOwnerOrWatcher_notOwnerOrWatcher") else .ok { s with paused := true }
  | .unpause caller =>
      if caller != s.owner then .error (.Revert "BaseConnextFacet__onlyOwnerOrAdmin_notOwnerOrAdmin") else .ok { s with paused := false }
  | .setFeeNum caller num =>
      if caller != s.owner then .error (.Revert "BaseConnextFacet__onlyOwnerOrAdmin_notOwnerOrAdmin")
      else if num < 9500 then .error (.Revert "RoutersFacet__setLiquidityFeeNumerator_tooSmall")
      else if num > 10000 then .error (.Revert "RoutersFacet__setLiquidityFeeNumerator_tooLarge")
      else .ok { s with liquidityFeeNumerator := num }

/-- Global invariant: exact escrow conservation, `[9500, 10000]` fee bounds, and `DestinationTransferStatus` replay guards. -/
def GlobalInv (s : ConnextWorld) : Prop :=
  (s.escrowBal + s.totalExecutedOut + s.totalRouterRemoved = s.totalXCalled + s.totalRouterAdded + s.totalReconciledIn) ∧
  (9500 ≤ s.liquidityFeeNumerator ∧ s.liquidityFeeNumerator ≤ 10000) ∧
  (∀ tid, s.transferStatus tid ≠ .None → ∀ c to r amt s',
    stepBridge s (.executeFast c to r tid amt) ≠ .ok s' ∧ stepBridge s (.executePortal c to r tid amt) ≠ .ok s') ∧
  (∀ tid, s.transferStatus tid ≠ .Reconciled → ∀ c to amt s', stepBridge s (.executeSlow c to tid amt) ≠ .ok s') ∧
  (∀ tid, (s.transferStatus tid = .Reconciled ∨ s.transferStatus tid = .Completed) → ∀ c amt s', stepBridge s (.reconcile c tid amt) ≠ .ok s')

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem replay_guards_hold (s : ConnextWorld) :
    (∀ tid, s.transferStatus tid ≠ .None → ∀ c to r amt s',
      stepBridge s (.executeFast c to r tid amt) ≠ .ok s' ∧ stepBridge s (.executePortal c to r tid amt) ≠ .ok s') ∧
    (∀ tid, s.transferStatus tid ≠ .Reconciled → ∀ c to amt s', stepBridge s (.executeSlow c to tid amt) ≠ .ok s') ∧
    (∀ tid, (s.transferStatus tid = .Reconciled ∨ s.transferStatus tid = .Completed) → ∀ c amt s', stepBridge s (.reconcile c tid amt) ≠ .ok s') := by
  refine ⟨fun tid hNe c to r amt s' => ⟨?_, ?_⟩, fun tid hNe c to amt s' hOk => ?_, fun tid hRC c amt s' hOk => ?_⟩
  · intro hOk; simp only [stepBridge] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hEq, _⟩; exact hNe (by simpa using hEq)
  · intro hOk; simp only [stepBridge] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hEq, _⟩; exact hNe (by simpa using hEq)
  · simp only [stepBridge] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hEq, _⟩; exact hNe (by simpa using hEq)
  · simp only [stepBridge] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    rcases hRC with hR | hC
    · simp [hR] at hOk
    · simp [hC] at hOk

theorem stepUserRouter_preserves_inv (s : ConnextWorld) (act : UserRouterAction) (s' : ConnextWorld)
    (hInv : GlobalInv s) (hStep : stepUserRouter s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCons, hFee, _⟩
  cases act with
  | xcall caller amount =>
    simp only [stepUserRouter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hFee, replay_guards_hold _⟩
  | addRouterLiquidity caller router amount =>
    simp only [stepUserRouter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hFee, replay_guards_hold _⟩
  | removeRouterLiquidity router to amount =>
    simp only [stepUserRouter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hFee, replay_guards_hold _⟩
  | forceReceiveLocal tid =>
    simp only [stepUserRouter] at hStep; injection hStep with hEq; subst hEq; exact ⟨hCons, hFee, replay_guards_hold _⟩

theorem stepBridge_preserves_inv (s : ConnextWorld) (act : BridgeAction) (s' : ConnextWorld)
    (hInv : GlobalInv s) (hStep : stepBridge s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCons, hFee, _⟩
  cases act with
  | executeFast caller to router tid bridgedAmt =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hFee, replay_guards_hold _⟩
  | executePortal caller to router tid bridgedAmt =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hCons, hFee, replay_guards_hold _⟩
  | executeSlow caller to tid bridgedAmt =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hFee, replay_guards_hold _⟩
  | reconcile caller tid amount =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; cases hSt : s.transferStatus tid <;> simp [hSt] at hStep <;> (subst hStep; exact ⟨by dsimp; omega, hFee, replay_guards_hold _⟩)
  | pause caller =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hCons, hFee, replay_guards_hold _⟩
  | unpause caller =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hCons, hFee, replay_guards_hold _⟩
  | setFeeNum caller num =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLo, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hHi, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hCons, by dsimp; omega, replay_guards_hold _⟩

/-- **Theorem 1 (Connext Amarok Escrow Conservation & Transfer Replay Protection — Wrapper-Free `compose2`)**. -/
theorem connext_solvency_and_replay_inductive
    (init : ConnextWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepUserRouter stepBridge) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepUserRouter stepBridge hInit stepUserRouter_preserves_inv stepBridge_preserves_inv

def specFot100Bps : TokenSpec := { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }

def mkConnextInit (tok : TokenSpec) (router user owner watcher replica : Address) : ConnextWorld :=
  { escrowBal := 0, totalXCalled := 0, totalRouterAdded := 0, totalReconciledIn := 0, totalExecutedOut := 0, totalRouterRemoved := 0
    userBal := fun a => if a == router || a == user then 1000 else 0, routerBal := fun _ => 0
    approvedRouter := fun a => a == router, portalApproved := fun a => a == router
    transferStatus := fun _ => .None, routedRouter := fun _ => none, receiveLocalOverride := fun _ => false
    portalDebt := fun _ => 0, portalFeeDebt := fun _ => 0, liquidityFeeNumerator := 9995, aavePortalFeeNum := 0
    paused := false, owner := owner, watcher := watcher, replica := replica, token := tok }

/-- **Theorem 2 (Counterexample — Watcher Pause Halt, Portal Unrepaid Debt & FoT Hard-Revert Seam)**. -/
theorem counterexample_connext_pause_portal_and_fot_seam :
    ∃ (router user owner watcher replica : Address) (s1 s2 s3 sPaused sRec sP1 sP2 : ConnextWorld),
      let s0 := mkConnextInit specWeth router user owner watcher replica
      let sFot0 := mkConnextInit specFot100Bps router user owner watcher replica
      GlobalInv s0 ∧ stepUserRouter s0 (.addRouterLiquidity router router 1000) = .ok s1 ∧
      stepBridge s1 (.executeFast router user router 1 1000) = .ok s2 ∧ stepBridge s2 (.reconcile replica 1 1000) = .ok s3 ∧
      s3.routerBal router = 1001 ∧ s3.transferStatus 1 = .Completed ∧
      stepBridge s3 (.executeFast router user router 1 1000) = .error (.Revert "BridgeFacet__execute_badFastLiquidityStatus") ∧
      stepBridge s3 (.reconcile replica 1 1000) = .error (.Revert "InboxFacet__reconcile_alreadyReconciled") ∧
      stepBridge s3 (.pause watcher) = .ok sPaused ∧ stepBridge sPaused (.reconcile replica 2 500) = .ok sRec ∧
      stepBridge sRec (.executeSlow router user 2 500) = .error (.Revert "BaseConnextFacet__whenNotPaused_paused") ∧
      stepUserRouter sRec (.removeRouterLiquidity router router 100) = .error (.Revert "BaseConnextFacet__whenNotPaused_paused") ∧
      stepBridge sRec (.unpause watcher) = .error (.Revert "BaseConnextFacet__onlyOwnerOrAdmin_notOwnerOrAdmin") ∧
      stepBridge s0 (.executePortal router user router 3 1000) = .ok sP1 ∧ stepBridge sP1 (.reconcile replica 3 1000) = .ok sP2 ∧
      sP2.portalDebt 3 = 999 ∧ sP2.routerBal router = 1000 ∧ ¬ isSafeErc20 sFot0.token ∧
      stepUserRouter sFot0 (.xcall user 1000) = .error (.Revert "AssetLogic__handleIncomingAsset_feeOnTransferNotSupported") := by
  let router := addr 0x1111; let user := addr 0x2222; let owner := addr 0x3333; let watcher := addr 0x4444; let replica := addr 0x5555
  let s0 := mkConnextInit specWeth router user owner watcher replica
  let sFot0 := mkConnextInit specFot100Bps router user owner watcher replica
  let s1 : ConnextWorld := { s0 with escrowBal := 1000, totalRouterAdded := 1000, routerBal := updAddr s0.routerBal router 1000, userBal := updAddr s0.userBal router 0 }
  let s2 : ConnextWorld := { s1 with transferStatus := updNat s1.transferStatus 1 .Executed, routedRouter := updNat s1.routedRouter 1 (some router), routerBal := updAddr s1.routerBal router 1, escrowBal := 1, totalExecutedOut := 999, userBal := updAddr s1.userBal user 1999 }
  let s3 : ConnextWorld := { s2 with transferStatus := updNat s2.transferStatus 1 .Completed, routerBal := updAddr s2.routerBal router 1001, escrowBal := 1001, totalReconciledIn := 1000 }
  let sPaused : ConnextWorld := { s3 with paused := true }
  let sRec : ConnextWorld := { sPaused with transferStatus := updNat sPaused.transferStatus 2 .Reconciled, escrowBal := 1501, totalReconciledIn := 1500 }
  let sP1 : ConnextWorld := { s0 with transferStatus := updNat s0.transferStatus 3 .Executed, routedRouter := updNat s0.routedRouter 3 (some router), portalDebt := updNat s0.portalDebt 3 999, portalFeeDebt := updNat s0.portalFeeDebt 3 0, userBal := updAddr s0.userBal user 1999 }
  let sP2 : ConnextWorld := { sP1 with transferStatus := updNat sP1.transferStatus 3 .Completed, routerBal := updAddr sP1.routerBal router 1000, escrowBal := 1000, totalReconciledIn := 1000 }
  refine ⟨router, user, owner, watcher, replica, s1, s2, s3, sPaused, sRec, sP1, sP2,
    ⟨rfl, by decide, replay_guards_hold _⟩,
    by simp [s0, s1, mkConnextInit, stepUserRouter, specWeth, deliveredAmount, router, addr],
    by simp [s1, s2, s0, mkConnextInit, stepBridge, specWeth, deliveredAmount, updAddr, router, user, addr],
    by simp [s2, s3, s1, s0, mkConnextInit, stepBridge, updNat, updAddr, router, replica],
    by simp [s3, updAddr, router], by simp [s3, updNat],
    by simp [s3, s2, s1, s0, mkConnextInit, stepBridge, updNat],
    by simp [s3, s2, s1, s0, mkConnextInit, stepBridge, updNat, replica],
    by simp [s3, sPaused, s2, s1, s0, mkConnextInit, stepBridge, watcher],
    by simp [sPaused, sRec, s3, s2, s1, s0, mkConnextInit, stepBridge, updNat, replica],
    by simp [sRec, sPaused, stepBridge], by simp [sRec, sPaused, stepUserRouter],
    by simp [sRec, sPaused, s3, s2, s1, s0, mkConnextInit, stepBridge, watcher, owner, addr],
    by simp [s0, sP1, mkConnextInit, stepBridge, specWeth, deliveredAmount, router, user, addr],
    by simp [sP1, sP2, s0, mkConnextInit, stepBridge, updNat, router, replica],
    by simp [sP2, sP1, updNat], by simp [sP2, updAddr, router],
    fun hSafe => by rcases hSafe with ⟨hFee, _⟩; simp [mkConnextInit, specFot100Bps] at hFee,
    by simp [mkConnextInit, stepUserRouter, specFot100Bps, deliveredAmount, user, router, addr]⟩

end Evm.Protocols.ConnextEverclear
