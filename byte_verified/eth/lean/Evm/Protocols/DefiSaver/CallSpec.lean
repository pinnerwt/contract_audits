/-
  Evm/Protocols/DefiSaver/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for DeFi Saver
  Exports `DefiSaverCallSpec` for `Evm.Ecosystem.CrossProtocolTop45`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Solidity 0.8.24 + EIP-1153 `tstore`/`tload` in
      `StrategyPartialExecutionStorage.sol:56, 74, 151`).
    - Token Risk (`TokenRiskProfile`): `tier4UpgradeableAdmin` (`DFSRegistry` action resolution, `BotAuth`,
      pausable `SafeModuleAuth`, `delegatecall` in user DSProxy/Safe wallet at `RecipeExecutor.sol:515`).
    - Execution Boundary: `delegatecall` without `nonReentrant`, temporary FL wallet permission
      (`RecipeExecutor.sol:474-492`), and partial-execution trigger bypass (`RecipeExecutor.sol:286-288`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.DefiSaver.Global

namespace Evm.Protocols.DefiSaver

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for DeFi Saver smart-wallet proxy execution surface. -/
def specDefiSaverProxy : TokenSpec :=
  { tokenAddr := addr 0xDF51
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for DeFi Saver (`RecipeExecutor` / `StrategyExecutor`). -/
structure DefiSaverCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  proxySurface             : TokenSpec      := specDefiSaverProxy
  proxyRiskTier            : RiskTier       := classifyToken specDefiSaverProxy
  usesDelegateCall         : Bool           := true
  flCallbackNonReentrant   : Bool           := false
  partialExecSkipsTriggers : Bool           := true
  proxyAuthSupportsPause   : Bool           := false
  deriving DecidableEq, Repr

def canonicalDefiSaverSpec : DefiSaverCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    Pinned to `HardforkConfig.cancun` (EIP-1153 `tstore`/`tload`); `tier4UpgradeableAdmin`. -/
theorem defisaver_callspec_risk_profile :
    canonicalDefiSaverSpec.hardfork = HardforkConfig.cancun ∧
    canonicalDefiSaverSpec.proxyRiskTier = .tier4UpgradeableAdmin ∧
    canonicalDefiSaverSpec.usesDelegateCall = true ∧
    canonicalDefiSaverSpec.flCallbackNonReentrant = false ∧
    canonicalDefiSaverSpec.partialExecSkipsTriggers = true ∧
    canonicalDefiSaverSpec.proxyAuthSupportsPause = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `StrategyExecutor.executeStrategy`)**:
    Preserves `DefiSaverGlobalInv`, `subOwner`, `botCallerAllowed`, and `callStack`, while
    moving `pullAmt` to `lendingPoolBal` and incrementing `execCount`. -/
theorem defisaver_execute_hoare_spec (s s' : DefiSaverWorld) (caller : DefiSaverAccount)
    (pullAmt : Nat) (isOneTime isPartial : Bool)
    (hInv : DefiSaverGlobalInv s)
    (hStep : stepBotExec s (.executeStrategy caller pullAmt isOneTime isPartial) = .ok s') :
    DefiSaverGlobalInv s' ∧ s'.subOwner = s.subOwner ∧
    s'.botCallerAllowed = s.botCallerAllowed ∧ s'.callStack = s.callStack ∧
    s'.lendingPoolBal = s.lendingPoolBal + pullAmt ∧ s'.execCount = s.execCount + 1 := by
  have hInv' := stepBotExec_preserves_inv s (.executeStrategy caller pullAmt isOneTime isPartial) s' hInv hStep
  simp only [stepBotExec] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    Partial-execution trigger bypass + unlocked FL `delegatecall` frame + downstream lending revert seam. -/
theorem defisaver_cross_protocol_seam :
    ∃ sPart sNoTrig sBypass sFl sPaused,
      stepBotExec witnessDefiSaverState (.executeStrategy .bot (40 * WAD) true true) = .ok sPart ∧
      sPart.partialExecActive = true ∧ sPart.subActive = true ∧
      stepUserSub sPart (.setTriggerState false) = .ok sNoTrig ∧ sNoTrig.triggerMet = false ∧
      stepBotExec sNoTrig (.executeStrategy .bot (30 * WAD) true true) = .ok sBypass ∧
      sBypass.walletProxyBalance .alice = 30 * WAD ∧
      stepBotExec sBypass (.enterFlashLoanDelegate .bot (50 * WAD)) = .ok sFl ∧
      isReentrant sFl.callStack DefiSaverAccount.alice.toAddr = true ∧
      isLocked sFl.callStack DefiSaverAccount.alice.toAddr = false ∧
      DefiSaverGlobalInv sFl ∧
      stepUserSub sBypass (.setLendingPause true) = .ok sPaused ∧
      stepBotExec sPaused (.executeStrategy .bot (10 * WAD) true false) = .error (.Revert "DelegateCallReverted") :=
  counterexample_defisaver_delegatecall_and_trigger_seam

end Evm.Protocols.DefiSaver
