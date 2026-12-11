/-
  Evm/Protocols/DefiSaver/Global.lean — Formal Verification of DeFi Saver (`RecipeExecutor` / `StrategyExecutor`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next45/defisaver/contracts/`):
    - `core/strategy/StrategyExecutor.sol` (20-55), `StrategyExecutorCommon.sol` (29-68)
    - `core/strategy/SubStorage.sol` (33-38, 58-114), `BotAuth.sol` (9-29)
    - `core/strategy/WalletAuth.sol` (17-25), `ProxyAuth.sol` (8-22), `SafeModuleAuth.sol` (19-34)
    - `core/RecipeExecutor.sol` (260-335, 348-374, 442-493, 508-519)
    - `core/strategy/StrategyPartialExecutionStorage.sol` (47-96: EIP-1153 `tstore`/`tload`)
  Composes raw `stepUserSub` + `stepBotExec` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.DefiSaver
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive DefiSaverAccount where | alice | bob | bot | attacker deriving DecidableEq, Repr, Inhabited
def DefiSaverAccount.toAddr : DefiSaverAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .bot => addr 0xB07 | .attacker => addr 0xBAD
def WAD : Nat := 10 ^ 18

/-- Global DeFi Saver strategy & smart-wallet execution state (`StrategyExecutor`, `SubStorage`, `RecipeExecutor`). -/
structure DefiSaverWorld where
  subActive           : Bool                    -- `StoredSubData.isEnabled` (`SubStorage.sol:66, 100, 111`)
  subOwner            : DefiSaverAccount        -- `StoredSubData.walletAddr` (`SubStorage.sol:34, 66`)
  botCallerAllowed    : DefiSaverAccount → Bool -- `BotAuth.approvedCallers` (`BotAuth.sol:9, 15-17`)
  walletProxyBalance  : DefiSaverAccount → Nat  -- Smart wallet (DSProxy / Safe) token balance
  lendingPoolBal      : Nat                     -- Downstream lending protocol (Aave/Spark/Morpho) balance
  totalTrackedBalance : Nat                     -- Conservation total across wallets + lending pool
  triggerMet          : Bool                    -- `ITrigger.isTriggered` (`RecipeExecutor.sol:363-366`)
  subHashMatch        : Bool                    -- `keccak256(abi.encode(_sub)) == storedHash` (`StrategyExecutor.sol:37`)
  partialExecActive   : Bool                    -- `StrategyPartialExecutionStorage.isSubInPartialExecution` (`RecipeExecutor.sol:286`)
  lendingMarketPaused : Bool                    -- Downstream lending revert condition (`RecipeExecutor.sol:515-517`)
  execCount           : Nat                     -- Completed strategy executions
  callStack           : List CallFrame          -- Active EVM `delegatecall` / `call` frames (`RecipeExecutor.sol:515`)
  asset               : TokenSpec               -- Collateral / debt ERC-20 token profile

def sumWallets (f : DefiSaverAccount → Nat) : Nat := f .alice + f .bob + f .bot + f .attacker
def updBal (f : DefiSaverAccount → Nat) (a : DefiSaverAccount) (v : Nat) : DefiSaverAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive UserSubAction where
  | activateSub     (caller : DefiSaverAccount)
  | deactivateSub   (caller : DefiSaverAccount)
  | updateSubHash   (caller : DefiSaverAccount) (hashOk : Bool)
  | setTriggerState (met : Bool)
  | setLendingPause (paused : Bool)
  deriving DecidableEq, Repr

inductive BotExecAction where
  | executeStrategy        (caller : DefiSaverAccount) (pullAmt : Nat) (isOneTime isPartial : Bool)
  | enterFlashLoanDelegate (caller : DefiSaverAccount) (flAmt : Nat)
  | exitFlashLoanDelegate
  deriving DecidableEq, Repr

/-- Raw user & environment transitions (`SubStorage.sol:79-114`, trigger & lending market state). -/
def stepUserSub (s : DefiSaverWorld) (act : UserSubAction) : RuntimeResult DefiSaverWorld :=
  match act with
  | .activateSub caller => -- `SubStorage.sol:97-103`: `onlySubOwner`
      if caller != s.subOwner then .error (.Revert "SenderNotSubOwnerError")
      else .ok { s with subActive := true }
  | .deactivateSub caller => -- `SubStorage.sol:108-114`: `onlySubOwner`
      if caller != s.subOwner then .error (.Revert "SenderNotSubOwnerError")
      else .ok { s with subActive := false }
  | .updateSubHash caller hashOk => -- `SubStorage.sol:79-92`: `onlySubOwner`
      if caller != s.subOwner then .error (.Revert "SenderNotSubOwnerError")
      else .ok { s with subHashMatch := hashOk }
  | .setTriggerState met    => .ok { s with triggerMet := met }
  | .setLendingPause paused => .ok { s with lendingMarketPaused := paused }

/-- Raw bot execution transitions (`StrategyExecutor.sol:20-55`, `RecipeExecutor.sol:260-335, 467-519`). -/
def stepBotExec (s : DefiSaverWorld) (act : BotExecAction) : RuntimeResult DefiSaverWorld :=
  match act with
  | .executeStrategy caller pullAmt isOneTime isPartial =>
      if !s.botCallerAllowed caller then .error (.Revert "BotNotApproved") -- `StrategyExecutor.sol:28-30`
      else if !s.subHashMatch then .error (.Revert "SubDatHashMismatch")   -- `StrategyExecutor.sol:37-39`
      else if !s.subActive then .error (.Revert "SubNotEnabled")           -- `StrategyExecutor.sol:42-44`
      -- `RecipeExecutor.sol:286-288, 366`: skips `_requireTriggers` if already in partial execution!
      else if !s.partialExecActive && !s.triggerMet then .error (.Revert "TriggerNotActiveError")
      else if s.callStack.length ≥ HardforkConfig.cancun.maxCallDepth then .error .CallDepthExceeded
      -- `RecipeExecutor.sol:515-517`, `SafeModuleAuth.sol:31-33`: downstream lending action reverts
      else if s.lendingMarketPaused then .error (.Revert "DelegateCallReverted")
      else if pullAmt > s.walletProxyBalance s.subOwner then .error .InsufficientBalance
      else
        -- `RecipeExecutor.sol:291-302`: one-time + partial keeps `subActive = true` & sets `partialExecActive = true`
        let nextPartial := if isOneTime then isPartial else s.partialExecActive
        let nextActive  := if isOneTime && !isPartial then false else s.subActive
        .ok { s with
          subActive          := nextActive
          partialExecActive  := nextPartial
          walletProxyBalance := updBal s.walletProxyBalance s.subOwner (s.walletProxyBalance s.subOwner - pullAmt)
          lendingPoolBal     := s.lendingPoolBal + pullAmt
          execCount          := s.execCount + 1 }
  | .enterFlashLoanDelegate caller flAmt =>
      -- `RecipeExecutor.sol:467-493`: grants temporary wallet permission & delegatecalls into `subOwner` (NO `nonReentrant`)
      if !s.botCallerAllowed caller then .error (.Revert "BotNotApproved")
      else if !s.subHashMatch then .error (.Revert "SubDatHashMismatch")
      else if !s.subActive then .error (.Revert "SubNotEnabled")
      else
        let frame : CallFrame := {
          caller := caller.toAddr, callee := s.subOwner.toAddr, kind := .delegatecall
          value := flAmt, locked := false, cachedState := s.walletProxyBalance s.subOwner }
        match pushCallFrame HardforkConfig.cancun s.callStack frame with
        | .error e => .error e
        | .ok stk' => .ok { s with callStack := stk' }
  | .exitFlashLoanDelegate =>
      match s.callStack with
      | []      => .error (.Revert "EmptyCallStack")
      | _ :: tl => .ok { s with callStack := tl }

/-! ### Global Invariant & Wrapper-Free Composition -/
/-- Subscription Authorization, Proxy Balance Conservation & DelegateCall Target Integrity. -/
def DefiSaverGlobalInv (s : DefiSaverWorld) : Prop :=
  sumWallets s.walletProxyBalance + s.lendingPoolBal = s.totalTrackedBalance ∧
  s.callStack.length ≤ HardforkConfig.cancun.maxCallDepth ∧
  s.botCallerAllowed .attacker = false ∧
  ∀ f ∈ s.callStack, f.kind = .delegatecall → f.callee = s.subOwner.toAddr
def defiSaverSystem (init : DefiSaverWorld → Prop) :
    EvmSystem DefiSaverWorld (Action2 UserSubAction BotExecAction) :=
  compose2 init stepUserSub stepBotExec

private theorem sumWallets_upd_sub (f : DefiSaverAccount → Nat) (a : DefiSaverAccount) (d : Nat)
    (h : d ≤ f a) : sumWallets (updBal f a (f a - d)) + d = sumWallets f := by
  cases a <;> simp [sumWallets, updBal] <;> omega

theorem stepUserSub_preserves_inv (s : DefiSaverWorld) (act : UserSubAction) (s' : DefiSaverWorld)
    (hInv : DefiSaverGlobalInv s) (hStep : stepUserSub s act = .ok s') : DefiSaverGlobalInv s' := by
  rcases hInv with ⟨hBal, hDepth, hAtk, hFrames⟩
  cases act with
  | activateSub _ | deactivateSub _ | updateSubHash _ _ =>
      simp only [stepUserSub] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hBal, hDepth, hAtk, hFrames⟩
  | setTriggerState _ | setLendingPause _ =>
      simp only [stepUserSub] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hBal, hDepth, hAtk, hFrames⟩

theorem stepBotExec_preserves_inv (s : DefiSaverWorld) (act : BotExecAction) (s' : DefiSaverWorld)
    (hInv : DefiSaverGlobalInv s) (hStep : stepBotExec s act = .ok s') : DefiSaverGlobalInv s' := by
  rcases hInv with ⟨hBal, hDepth, hAtk, hFrames⟩
  cases act with
  | executeStrategy caller pullAmt isOneTime isPartial =>
      simp only [stepBotExec] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sumWallets_upd_sub s.walletProxyBalance s.subOwner pullAmt (by omega)
      exact ⟨by simp only []; omega, hDepth, hAtk, hFrames⟩
  | enterFlashLoanDelegate caller flAmt =>
      simp only [stepBotExec, pushCallFrame] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hMax : s.callStack.length ≥ HardforkConfig.cancun.maxCallDepth
      · simp [hMax] at hStep
      · simp only [hMax, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        refine ⟨hBal, by simp only [List.length_cons]; omega, hAtk, ?_⟩
        intro f hf hKind; simp only [List.mem_cons] at hf
        rcases hf with rfl | hMem
        · rfl
        · exact hFrames f hMem hKind
  | exitFlashLoanDelegate =>
      simp only [stepBotExec] at hStep
      cases hStk : s.callStack with
      | nil => simp [hStk] at hStep
      | cons hd tl =>
        simp [hStk] at hStep; subst hStep
        refine ⟨hBal, by simp only [hStk, List.length_cons] at hDepth; simp only []; omega, hAtk, ?_⟩
        intro f hf hKind; exact hFrames f (by simp [hStk, hf]) hKind

/-- **Inductive Subscription Authorization & Proxy Integrity Theorem** (`compose2_inductive_invariant`). -/
theorem defisaver_auth_inductive (init : DefiSaverWorld → Prop)
    (hInit : ∀ s, init s → DefiSaverGlobalInv s) :
    ∀ s, Reachable (defiSaverSystem init) s → DefiSaverGlobalInv s :=
  compose2_inductive_invariant init DefiSaverGlobalInv stepUserSub stepBotExec
    hInit stepUserSub_preserves_inv stepBotExec_preserves_inv

/-- **Direct Authorization Enforcement (`StrategyExecutor.sol:28-44`)**:
    Unauthorized callers, inactive subscriptions, or hash-mismatched subscriptions ALWAYS revert. -/
theorem defisaver_unauthorized_cannot_execute (s : DefiSaverWorld) (caller : DefiSaverAccount)
    (pullAmt : Nat) (isOneTime isPartial : Bool)
    (hBad : s.botCallerAllowed caller = false ∨ s.subHashMatch = false ∨ s.subActive = false) :
    ∃ e, stepBotExec s (.executeStrategy caller pullAmt isOneTime isPartial) = .error e := by
  simp only [stepBotExec]
  by_cases hBot : s.botCallerAllowed caller = false
  · exact ⟨.Revert "BotNotApproved", by simp [hBot]⟩
  · have hBotT : s.botCallerAllowed caller = true := by cases h : s.botCallerAllowed caller <;> simp_all
    by_cases hHash : s.subHashMatch = false
    · exact ⟨.Revert "SubDatHashMismatch", by simp [hBotT, hHash]⟩
    · have hHashT : s.subHashMatch = true := by cases h : s.subHashMatch <;> simp_all
      have hAct : s.subActive = false := by rcases hBad with h | h | h <;> simp_all
      exact ⟨.Revert "SubNotEnabled", by simp [hBotT, hHashT, hAct]⟩

/-! ### Machine-Checked Counterexample: Partial-Exec Trigger Bypass, DelegateCall FL & Lending Revert Seam -/

def witnessDefiSaverState : DefiSaverWorld := {
  subActive := true, subOwner := .alice, botCallerAllowed := fun a => a == .bot
  walletProxyBalance := fun a => if a == .alice then 100 * WAD else if a == .bob then 50 * WAD else 0
  lendingPoolBal := 0, totalTrackedBalance := 150 * WAD, triggerMet := true, subHashMatch := true
  partialExecActive := false, lendingMarketPaused := false, execCount := 0, callStack := []
  asset := Evm.Protocols.TokenRisk.specWstEth }

theorem witnessDefiSaverState_valid : DefiSaverGlobalInv witnessDefiSaverState :=
  ⟨by simp [sumWallets, witnessDefiSaverState]; omega, by decide, rfl, by intro f hf; cases hf⟩

/-- **Counterexample — DeFi Saver Partial-Execution Trigger Bypass, Unlocked `delegatecall` FL Frame &
    Downstream Lending Revert Liveness Seam**
    (`RecipeExecutor.sol:286-302, 323-335, 467-493, 515-517`, `StrategyPartialExecutionStorage.sol:79, 84-96`). -/
theorem counterexample_defisaver_delegatecall_and_trigger_seam :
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
      stepBotExec sPaused (.executeStrategy .bot (10 * WAD) true false) = .error (.Revert "DelegateCallReverted") := by
  let sPart : DefiSaverWorld := { witnessDefiSaverState with
    partialExecActive := true, lendingPoolBal := 40 * WAD, execCount := 1
    walletProxyBalance := updBal witnessDefiSaverState.walletProxyBalance .alice (60 * WAD) }
  let sNoTrig : DefiSaverWorld := { sPart with triggerMet := false }
  let sBypass : DefiSaverWorld := { sNoTrig with
    lendingPoolBal := 70 * WAD, execCount := 2
    walletProxyBalance := updBal sNoTrig.walletProxyBalance .alice (30 * WAD) }
  let flFrame : CallFrame :=
    { caller := DefiSaverAccount.bot.toAddr, callee := DefiSaverAccount.alice.toAddr
      kind := .delegatecall, value := 50 * WAD, locked := false, cachedState := 30 * WAD }
  let sFl : DefiSaverWorld := { sBypass with callStack := [flFrame] }
  let sPaused : DefiSaverWorld := { sBypass with lendingMarketPaused := true }
  have hDepth0 : ¬ (0 ≥ HardforkConfig.cancun.maxCallDepth) := by decide
  have hDepth1 : 1 ≤ HardforkConfig.cancun.maxCallDepth := by decide
  have h1 : ¬ (40 * WAD > 100 * WAD) := by omega
  have h2 : ¬ (30 * WAD > 60 * WAD) := by omega
  have hSub1 : 100 * WAD - 40 * WAD = 60 * WAD := by omega
  have hSub2 : 60 * WAD - 30 * WAD = 30 * WAD := by omega
  have hAdd1 : 40 * WAD + 30 * WAD = 70 * WAD := by omega
  exact ⟨sPart, sNoTrig, sBypass, sFl, sPaused,
    by simp [stepBotExec, witnessDefiSaverState, sPart, hDepth0, h1, hSub1], rfl, rfl, rfl, rfl,
    by simp [stepBotExec, sNoTrig, sPart, sBypass, witnessDefiSaverState, updBal, hDepth0, h2, hSub2, hAdd1],
    by simp [sBypass, updBal],
    by simp [stepBotExec, pushCallFrame, sBypass, sNoTrig, sPart, sFl, flFrame, witnessDefiSaverState, updBal, hDepth0],
    by simp [isReentrant, sFl, flFrame], by simp [isLocked, sFl, flFrame],
    ⟨by simp [sumWallets, sFl, sBypass, sNoTrig, sPart, witnessDefiSaverState, updBal]; omega,
     by simpa [sFl] using hDepth1, rfl, by intro f hf _; simp only [sFl, List.mem_singleton] at hf; subst hf; rfl⟩,
    rfl, by simp [stepBotExec, sPaused, sBypass, sNoTrig, sPart, witnessDefiSaverState, hDepth0]⟩
end Evm.Protocols.DefiSaver
