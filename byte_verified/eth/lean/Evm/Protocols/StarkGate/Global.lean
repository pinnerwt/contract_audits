/-
  Evm/Protocols/StarkGate/Global.lean — Formal Verification of Starknet StarkGate Bridge (#159)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/starkgate/src/solidity/`):
    - `StarknetTokenBridge.sol`: `acceptDeposit` (`:156-162`, no FoT delta check), `enrollToken` (`:185-201`),
      `isServicingToken` (`:207-210`), `deactivate` (`:239-243`), `deposit` (`:293-320`), `enableWithdrawalLimit` (`:349-352`),
      `disableWithdrawalLimit` (`:357-360`), `setMaxTotalBalance` (`:368-372`), `getMaxTotalBalance` (`:376-379`),
      `maxDeposit` (`:383-385`, deprecated), `consumeMessage` (`:475-488`), `withdraw` (`:490-512`),
      `depositCancelRequest` (`:524-538`), `depositReclaim` (`:597-612`).
    - `StarknetERC20Bridge.sol` (`:6-10`), `LegacyBridge.sol` (`:102-138`), `StarknetEthBridge.sol` (`:16-35`).
    - `WithdrawalLimit.sol`: `DEFAULT_WITHDRAW_LIMIT_PCT = 5` (`:12`), `calculateIntradayAllowance` (`:34-44`),
      `getRemainingIntradayAllowance` (`:72-77`), `consumeWithdrawQuota` (`:83-87`).
    - `StarknetTokenStorage.sol`: `TokenStatus` (`:15-20`), `TokenSettings` (`:22-28`). `Fees.sol`: `checkFee` (`:25-28`).
  Composes raw subsystems (`stepUser` + `stepL2Admin`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.StarkGate
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def updNat {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x == k then v else m x
/-- `StarknetTokenStorage.TokenStatus` (`StarknetTokenStorage.sol:15-20`). -/
inductive TokenStatus where | Unknown | Pending | Active | Deactivated deriving DecidableEq, Repr
/-- Pending L1→L2 deposit & L2→L1 withdrawal messages (`StarknetTokenBridge.sol:451-508, 524-612`). -/
structure DepositMsg where
  sender : Address
  amount : Nat
  cancelReqAt : Option Nat := none
  deriving DecidableEq, Repr
structure WithdrawMsg where
  recipient : Address
  amount : Nat
  deriving DecidableEq, Repr
/-- Multi-account adversarial global state of StarkGate L1 Bridge + Messaging + WithdrawalLimit. -/
structure StarkGateWorld where
  escrowBal              : Nat                      -- L1 bridge ERC-20 / ETH balance
  l2BridgedSupply        : Nat                      -- Total L1-backed liability (pending deposits + L2 supply + pending withdrawals)
  l2MintedSupply         : Nat                      -- Active minted supply on Starknet L2
  totalDeposited         : Nat                      -- Cumulative nominal deposits accepted on L1
  totalWithdrawn         : Nat                      -- Cumulative L2→L1 withdrawals disbursed on L1
  totalReclaimed         : Nat                      -- Cumulative cancelled L1→L2 deposits reclaimed on L1
  userBal                : Address → Nat            -- Multi-account external L1 balances
  pendingL1ToL2          : Nat → Option DepositMsg  -- Nonce → unconsumed L1→L2 deposit message
  l2ToL1Msgs             : Nat → Option WithdrawMsg -- MsgId → unconsumed L2→L1 withdrawal message
  nextNonce              : Nat                      -- Monotonic L1→L2 message nonce
  tokenStatus            : TokenStatus              -- `TokenSettings.tokenStatus` (`StarknetTokenStorage.sol:23`)
  maxTotalBalance        : Nat                      -- `TokenSettings.maxTotalBalance` (`0` = unlimited, `:376-379`)
  withdrawalLimitApplied : Bool                     -- `TokenSettings.withdrawalLimitApplied` (`:27, 349-360`)
  withdrawLimitPct       : Nat                      -- `WithdrawalLimit.getWithdrawLimitPct` (default `5`, `WithdrawalLimit.sol:12`)
  quotaDay               : Nat                      -- Last UTC day (`timestamp / 86400`) where quota was initialized
  quotaInitialized       : Bool                     -- Whether intraday quota is initialized for `quotaDay`
  remainingQuota         : Nat                      -- Remaining intraday withdrawal quota (`WithdrawalLimit.sol:60-77`)
  timestamp              : Nat                      -- Current L1 `block.timestamp`
  cancelDelay            : Nat                      -- `IStarknetMessaging` L1→L2 cancellation delay (5 days)
  manager                : Address                  -- `StarkgateManager` (`onlyManager`, `:132-135`)
  appGovernor            : Address                  -- `onlyAppGovernor` (`setMaxTotalBalance`, `:368`)
  securityAgent          : Address                  -- `onlySecurityAgent` (`enableWithdrawalLimit`, `:349`)
  securityAdmin          : Address                  -- `onlySecurityAdmin` (`disableWithdrawalLimit`, `:357`)
  token                  : TokenSpec                -- Bridged ERC-20 / ETH specification
@[inline] def isServicing (st : TokenStatus) : Bool := st == .Pending || st == .Active
/-- `WithdrawalLimit.getRemainingIntradayAllowance` (`WithdrawalLimit.sol:34-44, 72-77`). -/
@[inline] def effectiveQuota (s : StarkGateWorld) : Nat :=
  if s.quotaInitialized && s.quotaDay == s.timestamp / 86400 then s.remainingQuota else (s.escrowBal * s.withdrawLimitPct) / 100
inductive UserAction where
  | deposit (caller : Address) (amount : Nat)                      -- `StarknetTokenBridge.sol:156-162, 293-320`
  | depositCancelRequest (caller : Address) (nonce : Nat)          -- `StarknetTokenBridge.sol:524-538`
  | depositReclaim (caller : Address) (nonce : Nat)                -- `StarknetTokenBridge.sol:597-612`
  | withdraw (msgId : Nat) (recipient : Address)                   -- `StarknetTokenBridge.sol:475-508`
  deriving DecidableEq, Repr
inductive L2AdminAction where
  | l2ProcessDeposit (nonce : Nat)                                       -- L2 consumes L1→L2 deposit & mints
  | l2InitiateWithdraw (msgId : Nat) (recipient : Address) (amount : Nat) -- L2 burns & emits L2→L1 message
  | deactivate (caller : Address) | setMaxTotalBalance (caller : Address) (cap : Nat)
  | enableWithdrawalLimit (caller : Address) | disableWithdrawalLimit (caller : Address)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
/-- Raw L1 user subsystem (`deposit`, `depositCancelRequest`, `depositReclaim`, `withdraw`). -/
def stepUser (s : StarkGateWorld) (act : UserAction) : RuntimeResult StarkGateWorld :=
  match act with
  | .deposit caller amount =>
      if !isServicing s.tokenStatus then .error (.Revert "TOKEN_NOT_SERVICED")
      else if amount == 0 then .error (.Revert "ZERO_DEPOSIT")
      else if s.maxTotalBalance != 0 && s.escrowBal + amount > s.maxTotalBalance then .error (.Revert "MAX_BALANCE_EXCEEDED")
      else if s.userBal caller < amount then .error .InsufficientBalance
      else .ok { s with escrowBal := s.escrowBal + deliveredAmount s.token amount, l2BridgedSupply := s.l2BridgedSupply + amount
                        totalDeposited := s.totalDeposited + amount, userBal := updAddr s.userBal caller (s.userBal caller - amount)
                        pendingL1ToL2 := updNat s.pendingL1ToL2 s.nextNonce (some { sender := caller, amount := amount, cancelReqAt := none }), nextNonce := s.nextNonce + 1 }
  | .depositCancelRequest caller nonce =>
      match s.pendingL1ToL2 nonce with
      | none => .error (.Revert "NO_MESSAGE_TO_CANCEL")
      | some msg =>
          if msg.sender != caller then .error (.Revert "ONLY_DEPOSITOR")
          else if msg.cancelReqAt != none then .error (.Revert "CANCELLATION_ALREADY_REQUESTED")
          else .ok { s with pendingL1ToL2 := updNat s.pendingL1ToL2 nonce (some { msg with cancelReqAt := some s.timestamp }) }
  | .depositReclaim caller nonce =>
      match s.pendingL1ToL2 nonce with
      | none => .error (.Revert "NO_MESSAGE_TO_CANCEL")
      | some msg =>
          if msg.sender != caller then .error (.Revert "ONLY_DEPOSITOR")
          else match msg.cancelReqAt with
          | none => .error (.Revert "MESSAGE_CANCELLATION_NOT_ALLOWED_YET")
          | some reqAt =>
              if s.timestamp < reqAt + s.cancelDelay then .error (.Revert "MESSAGE_CANCELLATION_NOT_ALLOWED_YET")
              else if s.escrowBal < msg.amount then .error .InsufficientBalance
              else if s.l2BridgedSupply < msg.amount then .error .InsufficientBalance
              else .ok { s with escrowBal := s.escrowBal - msg.amount, l2BridgedSupply := s.l2BridgedSupply - msg.amount
                                totalReclaimed := s.totalReclaimed + msg.amount
                                userBal := updAddr s.userBal caller (s.userBal caller + deliveredAmount s.token msg.amount)
                                pendingL1ToL2 := updNat s.pendingL1ToL2 nonce none }
  | .withdraw msgId recipient =>
      if recipient == addr 0 then .error (.Revert "INVALID_RECIPIENT")
      else match s.l2ToL1Msgs msgId with
      | none => .error (.Revert "NO_MESSAGE_TO_CONSUME")
      | some wm =>
          if wm.recipient != recipient then .error (.Revert "NO_MESSAGE_TO_CONSUME")
          else let today := s.timestamp / 86400; let quota := effectiveQuota s
            if s.withdrawalLimitApplied && quota < wm.amount then .error (.Revert "EXCEEDS_GLOBAL_WITHDRAW_LIMIT")
            else if s.escrowBal < wm.amount then .error .InsufficientBalance
            else if s.l2BridgedSupply < wm.amount then .error .InsufficientBalance
            else .ok { s with escrowBal := s.escrowBal - wm.amount, l2BridgedSupply := s.l2BridgedSupply - wm.amount
                              totalWithdrawn := s.totalWithdrawn + wm.amount
                              userBal := updAddr s.userBal recipient (s.userBal recipient + deliveredAmount s.token wm.amount)
                              l2ToL1Msgs := updNat s.l2ToL1Msgs msgId none
                              quotaDay := if s.withdrawalLimitApplied then today else s.quotaDay
                              quotaInitialized := if s.withdrawalLimitApplied then true else s.quotaInitialized
                              remainingQuota := if s.withdrawalLimitApplied then quota - wm.amount else s.remainingQuota }
/-- Raw L2 sequencer & governance subsystem (`l2ProcessDeposit`, `l2InitiateWithdraw`, `deactivate`, limits). -/
def stepL2Admin (s : StarkGateWorld) (act : L2AdminAction) : RuntimeResult StarkGateWorld :=
  match act with
  | .l2ProcessDeposit nonce =>
      match s.pendingL1ToL2 nonce with
      | none => .error (.Revert "NO_PENDING_DEPOSIT")
      | some msg => .ok { s with pendingL1ToL2 := updNat s.pendingL1ToL2 nonce none, l2MintedSupply := s.l2MintedSupply + msg.amount }
  | .l2InitiateWithdraw msgId recipient amount =>
      if amount == 0 then .error (.Revert "ZERO_WITHDRAWAL")
      else if s.l2ToL1Msgs msgId != none then .error (.Revert "MSG_ID_EXISTS")
      else if s.l2MintedSupply < amount then .error .InsufficientBalance
      else .ok { s with l2MintedSupply := s.l2MintedSupply - amount, l2ToL1Msgs := updNat s.l2ToL1Msgs msgId (some { recipient := recipient, amount := amount }) }
  | .deactivate caller => if caller != s.manager then .error (.Revert "ONLY_MANAGER") else if s.tokenStatus == .Unknown then .error (.Revert "UNKNOWN_TOKEN") else .ok { s with tokenStatus := .Deactivated }
  | .setMaxTotalBalance caller cap => if caller != s.appGovernor then .error (.Revert "ONLY_APP_GOVERNOR") else if cap == 0 then .error (.Revert "INVALID_MAX_TOTAL_BALANCE") else .ok { s with maxTotalBalance := cap }
  | .enableWithdrawalLimit caller => if caller != s.securityAgent then .error (.Revert "ONLY_SECURITY_AGENT") else .ok { s with withdrawalLimitApplied := true }
  | .disableWithdrawalLimit caller => if caller != s.securityAdmin then .error (.Revert "ONLY_SECURITY_ADMIN") else .ok { s with withdrawalLimitApplied := false }
  | .advanceTime dt => .ok { s with timestamp := s.timestamp + dt }
/-- Global invariant for standard ERC-20 / ETH (`isSafeErc20`): exact L1 escrow solvency (`escrowBal = l2BridgedSupply`),
    cumulative accounting conservation, `withdrawLimitPct ≤ 100`, and single-consumption replay guards. -/
def GlobalInv (s : StarkGateWorld) : Prop :=
  isSafeErc20 s.token ∧ s.escrowBal = s.l2BridgedSupply ∧
  s.escrowBal + s.totalWithdrawn + s.totalReclaimed = s.totalDeposited ∧ s.withdrawLimitPct ≤ 100 ∧
  (∀ mid, s.l2ToL1Msgs mid = none → ∀ r s', stepUser s (.withdraw mid r) ≠ .ok s') ∧
  (∀ n, s.pendingL1ToL2 n = none → ∀ c s', stepUser s (.depositReclaim c n) ≠ .ok s')
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h
theorem replay_guards_hold (s : StarkGateWorld) :
    (∀ mid, s.l2ToL1Msgs mid = none → ∀ r s', stepUser s (.withdraw mid r) ≠ .ok s') ∧
    (∀ n, s.pendingL1ToL2 n = none → ∀ c s', stepUser s (.depositReclaim c n) ≠ .ok s') := by
  refine ⟨fun mid hNone r s' hOk => ?_, fun n hNone c s' hOk => ?_⟩
  · simp only [stepUser] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; simp only [hNone] at hOk; cases hOk
  · simp only [stepUser, hNone] at hOk; cases hOk
theorem stepUser_preserves_inv (s : StarkGateWorld) (act : UserAction) (s' : StarkGateWorld)
    (hInv : GlobalInv s) (hStep : stepUser s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hCons, hPct, _⟩
  cases act with
  | deposit caller amount =>
    simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    have hDel := safeErc20_exact_delivery s.token amount hSafe; exact ⟨hSafe, by dsimp; omega, by dsimp; omega, hPct, replay_guards_hold _⟩
  | depositCancelRequest caller nonce =>
    simp only [stepUser] at hStep; cases hMsg : s.pendingL1ToL2 nonce with
    | none => simp only [hMsg] at hStep; cases hStep
    | some msg => simp only [hMsg] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
  | depositReclaim caller nonce =>
    simp only [stepUser] at hStep; cases hMsg : s.pendingL1ToL2 nonce with
    | none => simp only [hMsg] at hStep; cases hStep
    | some msg =>
      simp only [hMsg] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; cases hReq : msg.cancelReqAt with
      | none => simp only [hReq] at hStep; cases hStep
      | some reqAt => simp only [hReq] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSup, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, by dsimp; omega, by dsimp; omega, hPct, replay_guards_hold _⟩
  | withdraw msgId recipient =>
    simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; cases hMsg : s.l2ToL1Msgs msgId with
    | none => simp only [hMsg] at hStep; cases hStep
    | some wm => simp only [hMsg] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSup, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, by dsimp; omega, by dsimp; omega, hPct, replay_guards_hold _⟩
theorem stepL2Admin_preserves_inv (s : StarkGateWorld) (act : L2AdminAction) (s' : StarkGateWorld)
    (hInv : GlobalInv s) (hStep : stepL2Admin s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hCons, hPct, _⟩
  cases act with
  | l2ProcessDeposit nonce =>
    simp only [stepL2Admin] at hStep; cases hMsg : s.pendingL1ToL2 nonce with
    | none => simp only [hMsg] at hStep; cases hStep
    | some msg => simp only [hMsg] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
  | l2InitiateWithdraw msgId recipient amount => simp only [stepL2Admin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
  | deactivate caller => simp only [stepL2Admin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
  | setMaxTotalBalance caller cap => simp only [stepL2Admin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
  | enableWithdrawalLimit caller => simp only [stepL2Admin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
  | disableWithdrawalLimit caller => simp only [stepL2Admin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
  | advanceTime dt => simp only [stepL2Admin] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCons, hPct, replay_guards_hold _⟩
/-- **Theorem 1 (StarkGate L1 Escrow Solvency & L2 Message Single-Consumption — Wrapper-Free `compose2`)**. -/
theorem starkgate_solvency_and_replay_inductive
    (init : StarkGateWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepUser stepL2Admin) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepUser stepL2Admin hInit stepUser_preserves_inv stepL2Admin_preserves_inv
def specFot100Bps : TokenSpec := { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }
def mkStarkGateInit (tok : TokenSpec) (user mgr gov agent admin : Address) : StarkGateWorld :=
  { escrowBal := 0, l2BridgedSupply := 0, l2MintedSupply := 0, totalDeposited := 0, totalWithdrawn := 0, totalReclaimed := 0
    userBal := fun a => if a == user then 2000 else 0, pendingL1ToL2 := fun _ => none, l2ToL1Msgs := fun _ => none
    nextNonce := 0, tokenStatus := .Active, maxTotalBalance := 0, withdrawalLimitApplied := false, withdrawLimitPct := 5
    quotaDay := 0, quotaInitialized := false, remainingQuota := 0, timestamp := 1000, cancelDelay := 432000
    manager := mgr, appGovernor := gov, securityAgent := agent, securityAdmin := admin, token := tok }
/-- **Theorem 2 (Counterexample — FoT Short-Delivery Insolvency, 5% Daily Withdrawal Limit Halt & Deactivate/Cap Seam)**. -/
theorem counterexample_starkgate_fot_solvency_and_limit_seams :
    ∃ (user mgr gov agent admin : Address) (s1 s2 s3 sLim sCap sDeact sW sF1 sF2 sF3 : StarkGateWorld),
      let s0 := mkStarkGateInit specWeth user mgr gov agent admin; let sF0 := mkStarkGateInit specFot100Bps user mgr gov agent admin
      GlobalInv s0 ∧ stepUser s0 (.deposit user 1000) = .ok s1 ∧ stepL2Admin s1 (.l2ProcessDeposit 0) = .ok s2 ∧
      stepL2Admin s2 (.l2InitiateWithdraw 1 user 100) = .ok s3 ∧ stepL2Admin s3 (.enableWithdrawalLimit agent) = .ok sLim ∧
      stepUser sLim (.withdraw 1 user) = .error (.Revert "EXCEEDS_GLOBAL_WITHDRAW_LIMIT") ∧
      stepL2Admin sLim (.disableWithdrawalLimit agent) = .error (.Revert "ONLY_SECURITY_ADMIN") ∧
      stepL2Admin s3 (.setMaxTotalBalance gov 500) = .ok sCap ∧ stepUser sCap (.deposit user 100) = .error (.Revert "MAX_BALANCE_EXCEEDED") ∧
      stepL2Admin sCap (.deactivate mgr) = .ok sDeact ∧ stepUser sDeact (.deposit user 100) = .error (.Revert "TOKEN_NOT_SERVICED") ∧
      stepUser sDeact (.withdraw 1 user) = .ok sW ∧ stepUser sW (.withdraw 1 user) = .error (.Revert "NO_MESSAGE_TO_CONSUME") ∧
      ¬ isSafeErc20 sF0.token ∧ stepUser sF0 (.deposit user 1000) = .ok sF1 ∧ sF1.escrowBal < sF1.l2BridgedSupply ∧
      stepUser sF1 (.depositCancelRequest user 0) = .ok sF2 ∧ stepL2Admin sF2 (.advanceTime 432000) = .ok sF3 ∧
      stepUser sF3 (.depositReclaim user 0) = .error .InsufficientBalance := by
  let user := addr 0x1111; let mgr := addr 0x2222; let gov := addr 0x3333; let agent := addr 0x4444; let admin := addr 0x5555
  let s0 := mkStarkGateInit specWeth user mgr gov agent admin; let sF0 := mkStarkGateInit specFot100Bps user mgr gov agent admin
  let s1 : StarkGateWorld := { s0 with escrowBal := 1000, l2BridgedSupply := 1000, totalDeposited := 1000, userBal := updAddr s0.userBal user 1000, pendingL1ToL2 := updNat s0.pendingL1ToL2 0 (some { sender := user, amount := 1000, cancelReqAt := none }), nextNonce := 1 }
  let s2 : StarkGateWorld := { s1 with pendingL1ToL2 := updNat s1.pendingL1ToL2 0 none, l2MintedSupply := 1000 }
  let s3 : StarkGateWorld := { s2 with l2MintedSupply := 900, l2ToL1Msgs := updNat s2.l2ToL1Msgs 1 (some { recipient := user, amount := 100 }) }
  let sLim : StarkGateWorld := { s3 with withdrawalLimitApplied := true }
  let sCap : StarkGateWorld := { s3 with maxTotalBalance := 500 }
  let sDeact : StarkGateWorld := { sCap with tokenStatus := .Deactivated }
  let sW : StarkGateWorld := { sDeact with escrowBal := 900, l2BridgedSupply := 900, totalWithdrawn := 100, userBal := updAddr sDeact.userBal user 1100, l2ToL1Msgs := updNat sDeact.l2ToL1Msgs 1 none }
  let sF1 : StarkGateWorld := { sF0 with escrowBal := 990, l2BridgedSupply := 1000, totalDeposited := 1000, userBal := updAddr sF0.userBal user 1000, pendingL1ToL2 := updNat sF0.pendingL1ToL2 0 (some { sender := user, amount := 1000, cancelReqAt := none }), nextNonce := 1 }
  let sF2 : StarkGateWorld := { sF1 with pendingL1ToL2 := updNat sF1.pendingL1ToL2 0 (some { sender := user, amount := 1000, cancelReqAt := some 1000 }) }
  let sF3 : StarkGateWorld := { sF2 with timestamp := 433000 }
  refine ⟨user, mgr, gov, agent, admin, s1, s2, s3, sLim, sCap, sDeact, sW, sF1, sF2, sF3,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by decide, replay_guards_hold _⟩,
    by simp [s0, s1, mkStarkGateInit, stepUser, isServicing, specWeth, deliveredAmount, user],
    by simp [s1, s2, s0, mkStarkGateInit, stepL2Admin, updNat], by simp [s2, s3, s1, s0, mkStarkGateInit, stepL2Admin],
    by simp [s3, sLim, s2, s1, s0, mkStarkGateInit, stepL2Admin, agent],
    by simp [sLim, s3, s2, s1, s0, mkStarkGateInit, stepUser, effectiveQuota, updNat, user, addr],
    by simp [sLim, s3, s2, s1, s0, mkStarkGateInit, stepL2Admin, agent, admin, addr],
    by simp [s3, sCap, s2, s1, s0, mkStarkGateInit, stepL2Admin, gov],
    by simp [sCap, s3, s2, s1, s0, mkStarkGateInit, stepUser, isServicing],
    by simp [sCap, sDeact, s3, s2, s1, s0, mkStarkGateInit, stepL2Admin, mgr], by simp [sDeact, stepUser, isServicing],
    by simp [sDeact, sW, sCap, s3, s2, s1, s0, mkStarkGateInit, stepUser, specWeth, deliveredAmount, updNat, updAddr, user, addr],
    by simp [sW, stepUser, updNat, user, addr],
    fun hSafe => by rcases hSafe with ⟨hFee, _⟩; simp [mkStarkGateInit, specFot100Bps] at hFee,
    by simp [sF0, sF1, mkStarkGateInit, stepUser, isServicing, specFot100Bps, deliveredAmount, user], by decide,
    by simp [sF1, sF2, sF0, mkStarkGateInit, stepUser, updNat, user],
    by simp [sF2, sF3, sF1, sF0, mkStarkGateInit, stepL2Admin],
    by simp [sF3, sF2, sF1, sF0, mkStarkGateInit, stepUser, updNat, user]⟩
end Evm.Protocols.StarkGate
