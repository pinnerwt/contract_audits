/-
  Evm/Protocols/ConnextEverclear/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Connext Amarok (#145)
  Exports `ConnextEverclearCallSpec`, `connext_everclear_callspec_risk_profile`, and
  `connext_everclear_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (`BridgeFacet`, `RoutersFacet`, `InboxFacet`, `PortalFacet`).
    - Asset Risk (`TokenRiskProfile`): `specWeth` (`tier0Safe`) satisfies exact escrow conservation & transfer replay
      protection; `AssetLogic.handleIncomingAsset` (`:55-77`) rejects FoT; Diamond + roles are `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `execute`/`addRouterLiquidity`/`removeRouterLiquidity`/`repayAavePortal` use `nonReentrant`
      (`:35-47`), while `xcall` uses `nonXCallReentrant` (`:49-61`), allowing `IXReceiver.xReceive` to re-enter `xcall`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ConnextEverclear.Global

namespace Evm.Protocols.ConnextEverclear
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Connext Amarok Bridge (`BridgeFacet` + `RoutersFacet` + `InboxFacet` + `PortalFacet`). -/
structure ConnextEverclearCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken       : TokenSpec      := specWeth
  canonicalRefRiskTier    : RiskTier       := classifyToken specWeth
  protocolAdminRiskTier   : RiskTier       := .tier4UpgradeableAdmin -- Diamond proxy + Owner/Admin/Watcher/Sequencer
  rejectsFeeOnTransfer    : Bool           := true                   -- `AssetLogic.handleIncomingAsset` (`:74-76`) reverts on FoT
  usesDualReentrancyLocks : Bool           := true                   -- `nonReentrant` (`:35`) vs `nonXCallReentrant` (`:49`)
  watcherPauseHaltSeam    : Bool           := true                   -- `Watcher` `pause()` halts `execute` & `removeRouterLiquidity`
  portalManualRepaySeam   : Bool           := true                   -- `reconcile` (`:176-196`) does not auto-repay Aave Portal debt
  deriving DecidableEq, Repr

def canonicalConnextEverclearSpec : ConnextEverclearCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**: Cancun, `specWeth` `tier0Safe`, Diamond/admin `tier4UpgradeableAdmin`. -/
theorem connext_everclear_callspec_risk_profile :
    canonicalConnextEverclearSpec.hardfork = HardforkConfig.cancun ∧
    canonicalConnextEverclearSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalConnextEverclearSpec.protocolAdminRiskTier = .tier4UpgradeableAdmin ∧
    canonicalConnextEverclearSpec.rejectsFeeOnTransfer = true ∧
    canonicalConnextEverclearSpec.watcherPauseHaltSeam = true ∧
    canonicalConnextEverclearSpec.portalManualRepaySeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for fast-path `executeFast`)**:
    Preserves `GlobalInv`, marks `transferStatus tid = .Executed` & `routedRouter tid = some router`,
    preserves `paused`/`owner`/`watcher`/`replica`/`token`, and deducts `toSwap` from `escrowBal` & `routerBal`. -/
theorem connext_executeFast_hoare_spec (s s' : ConnextWorld) (caller to router : Address)
    (tid bridgedAmt : Nat) (hInv : GlobalInv s)
    (hStep : stepBridge s (.executeFast caller to router tid bridgedAmt) = .ok s') :
    let toSwap := (bridgedAmt * s.liquidityFeeNumerator) / 10000
    GlobalInv s' ∧ s'.transferStatus tid = .Executed ∧ s'.routedRouter tid = some router ∧
    s'.paused = s.paused ∧ s'.owner = s.owner ∧ s'.watcher = s.watcher ∧
    s'.replica = s.replica ∧ s'.token = s.token ∧
    s'.escrowBal + toSwap = s.escrowBal ∧ s'.routerBal router + toSwap = s.routerBal router := by
  have hInv' := stepBridge_preserves_inv s (.executeFast caller to router tid bridgedAmt) s' hInv hStep
  simp only [stepBridge] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hRBal, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hEBal, hStep⟩; injection hStep with hEq; subst hEq
  exact ⟨hInv', by simp [updNat], by simp [updNat], rfl, rfl, rfl, rfl, rfl,
    by dsimp; omega, by simp [updAddr]; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Watcher Pause Halt, Portal Unrepaid Debt & FoT Revert)**. -/
theorem connext_everclear_cross_protocol_seam :
    ∃ (router user owner watcher replica : Address) (s1 s2 s3 sPaused sRec sP1 sP2 : ConnextWorld),
      let s0 := mkConnextInit specWeth router user owner watcher replica
      let sFot0 := mkConnextInit specFot100Bps router user owner watcher replica
      GlobalInv s0 ∧
      stepUserRouter s0 (.addRouterLiquidity router router 1000) = .ok s1 ∧
      stepBridge s1 (.executeFast router user router 1 1000) = .ok s2 ∧
      stepBridge s2 (.reconcile replica 1 1000) = .ok s3 ∧
      s3.routerBal router = 1001 ∧ s3.transferStatus 1 = .Completed ∧
      stepBridge s3 (.executeFast router user router 1 1000) = .error (.Revert "BridgeFacet__execute_badFastLiquidityStatus") ∧
      stepBridge s3 (.reconcile replica 1 1000) = .error (.Revert "InboxFacet__reconcile_alreadyReconciled") ∧
      stepBridge s3 (.pause watcher) = .ok sPaused ∧
      stepBridge sPaused (.reconcile replica 2 500) = .ok sRec ∧
      stepBridge sRec (.executeSlow router user 2 500) = .error (.Revert "BaseConnextFacet__whenNotPaused_paused") ∧
      stepUserRouter sRec (.removeRouterLiquidity router router 100) = .error (.Revert "BaseConnextFacet__whenNotPaused_paused") ∧
      stepBridge sRec (.unpause watcher) = .error (.Revert "BaseConnextFacet__onlyOwnerOrAdmin_notOwnerOrAdmin") ∧
      stepBridge s0 (.executePortal router user router 3 1000) = .ok sP1 ∧
      stepBridge sP1 (.reconcile replica 3 1000) = .ok sP2 ∧
      sP2.portalDebt 3 = 999 ∧ sP2.routerBal router = 1000 ∧
      ¬ isSafeErc20 sFot0.token ∧
      stepUserRouter sFot0 (.xcall user 1000) = .error (.Revert "AssetLogic__handleIncomingAsset_feeOnTransferNotSupported") :=
  counterexample_connext_pause_portal_and_fot_seam

end Evm.Protocols.ConnextEverclear
