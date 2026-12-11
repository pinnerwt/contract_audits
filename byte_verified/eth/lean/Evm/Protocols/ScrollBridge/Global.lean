/-
  Evm/Protocols/ScrollBridge/Global.lean — Formal Verification of Scroll zkEVM Bridge
  Audited Solidity (`/home/pgi/trading/audits/evm-next125/scroll/src/`):
    `L1/L1ScrollMessenger.sol` (76, 155-173, 176-218, 221-280, 286-325),
    `L1/gateways/L1StandardERC20Gateway.sol` (18-20, 99-105, 112-131, 143-182),
    `L1/gateways/L1ERC20Gateway.sol` (32-79, 115-145),
    `L1/gateways/L1GatewayRouter.sol` (108-122),
    `libraries/ScrollMessengerBase.sol` (14-18, 41, 59-65, 112-118, 151-155).
  Composes raw subsystems (`stepDeposit` + `stepRelayWithdraw`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ScrollBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Global Scroll zkEVM L1↔L2 Messenger + Standard ERC-20 Gateway state. -/
structure ScrollWorld where
  gatewayEscrowBal : Nat         -- L1StandardERC20Gateway ERC-20 escrow (`L1StandardERC20Gateway.sol:18, 154`)
  bridgedL2Supply  : Nat         -- Outstanding L2 bridged ERC-20 supply (`L1StandardERC20Gateway.sol:173-179`)
  executedMsg      : Nat → Bool  -- `isL2MessageExecuted[xDomainCalldataHash]` (`L1ScrollMessenger.sol:76, 185, 213`)
  paused           : Bool        -- `PausableUpgradeable.paused()` via `setPause` (`ScrollMessengerBase.sol:112-118`)
  token            : TokenSpec   -- Bridged L1 ERC-20 asset specification

inductive DepositAction where
  | depositERC20 (amount : Nat)
  | directTransferToGateway (amount : Nat)
  deriving DecidableEq, Repr

inductive RelayWithdrawAction where
  | relayWithdraw (msgHash amount : Nat)
  | guardianSetPause (flag : Bool)
  deriving DecidableEq, Repr

/-- Raw L1→L2 deposit subsystem (`L1ERC20Gateway.sol:32-59, 115-145`,
    `L1StandardERC20Gateway.sol:143-182`, `L1ScrollMessenger.sol:155-173, 286-325`).
    Note: `L1ERC20Gateway._transferERC20In` (`:135-139`) computes `_after - _before` on L1 deposit
    to mitigate deposit-side FoT, whereas `L1StandardERC20Gateway.sol:19-20` explicitly warns that
    non-standard ERC-20s require a separate gateway and `finalizeWithdrawERC20` (`L1ERC20Gateway.sol:74`)
    uses raw `safeTransfer(_to, _amount)`. Modeling nominal `bridgedL2Supply + amount` against actual
    escrowed `deliveredAmount s.token amount` exposes the FoT solvency seam when `¬ isSafeErc20 s.token`,
    while collapsing to exact 1:1 accounting under `isSafeErc20 s.token` (`safeErc20_exact_delivery`). -/
def stepDeposit (s : ScrollWorld) (act : DepositAction) : RuntimeResult ScrollWorld :=
  match act with
  | .depositERC20 amount =>
      -- Verbatim checks: `whenNotPaused` (`L1ScrollMessenger.sol:160, 171`),
      -- `amount > 0` (`L1StandardERC20Gateway.sol:150`, `L1ERC20Gateway.sol:142`).
      if s.paused then .error (.Revert "Pausable: paused")
      else if amount == 0 then .error (.Revert "deposit zero amount")
      else
        let received := deliveredAmount s.token amount
        if received == 0 then .error (.Revert "deposit zero amount")
        else
          .ok { s with
            gatewayEscrowBal := s.gatewayEscrowBal + received
            bridgedL2Supply  := s.bridgedL2Supply + amount }
  | .directTransferToGateway amount =>
      -- Unsolicited ERC-20 transfer directly into `L1StandardERC20Gateway` (increases escrow only).
      let received := deliveredAmount s.token amount
      .ok { s with gatewayEscrowBal := s.gatewayEscrowBal + received }

/-- Raw L2→L1 proof-relay withdrawal and guardian pause subsystem
    (`L1ScrollMessenger.sol:176-218`, `L1ERC20Gateway.sol:62-79`,
     `L1StandardERC20Gateway.sol:112-131`, `ScrollMessengerBase.sol:59-65, 112-118`). -/
def stepRelayWithdraw (s : ScrollWorld) (act : RelayWithdrawAction) : RuntimeResult ScrollWorld :=
  match act with
  | .relayWithdraw msgHash amount =>
      -- Verbatim checks: `whenNotPaused` (`L1ScrollMessenger.sol:183`),
      -- `!isL2MessageExecuted[_xDomainCalldataHash]` (`L1ScrollMessenger.sol:185`),
      -- `finalizeWithdrawERC20` `safeTransfer(_to, _amount)` (`L1ERC20Gateway.sol:74`),
      -- and `isL2MessageExecuted[_xDomainCalldataHash] = true` on success (`L1ScrollMessenger.sol:213`).
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.executedMsg msgHash then .error (.Revert "Message was already successfully executed")
      else if amount == 0 then .error (.Revert "withdraw zero amount")
      else if s.bridgedL2Supply < amount then .error (.Revert "InsufficientL2Supply")
      else if s.gatewayEscrowBal < amount then .error .InsufficientBalance
      else
        .ok { s with
          executedMsg      := fun h => if h == msgHash then true else s.executedMsg h
          bridgedL2Supply  := s.bridgedL2Supply - amount
          gatewayEscrowBal := s.gatewayEscrowBal - amount }
  | .guardianSetPause flag =>
      -- Owner / guardian `setPause(bool)` (`ScrollMessengerBase.sol:112-118`).
      .ok { s with paused := flag }

/-- Global Scroll zkEVM Bridge gateway escrow solvency invariant under `isSafeErc20`. -/
def ScrollGlobalInv (s : ScrollWorld) : Prop :=
  isSafeErc20 s.token ∧
  s.gatewayEscrowBal ≥ s.bridgedL2Supply

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α}
    {v : α} (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepDeposit_preserves_inv (s : ScrollWorld) (act : DepositAction) (s' : ScrollWorld)
    (hInv : ScrollGlobalInv s) (hStep : stepDeposit s act = .ok s') : ScrollGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv⟩
  cases act with
  | depositERC20 amount =>
    simp only [stepDeposit] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    have hDeliv : deliveredAmount s.token amount = amount :=
      safeErc20_exact_delivery s.token amount hSafe
    refine ⟨hSafe, ?_⟩
    dsimp; omega
  | directTransferToGateway amount =>
    simp only [stepDeposit] at hStep; injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_⟩
    dsimp; omega

theorem stepRelayWithdraw_preserves_inv (s : ScrollWorld) (act : RelayWithdrawAction) (s' : ScrollWorld)
    (hInv : ScrollGlobalInv s) (hStep : stepRelayWithdraw s act = .ok s') : ScrollGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv⟩
  cases act with
  | relayWithdraw msgHash amount =>
    simp only [stepRelayWithdraw] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hSup, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
    injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_⟩
    dsimp; omega
  | guardianSetPause flag =>
    simp only [stepRelayWithdraw] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hSolv⟩

/-- Helper: once `executedMsg msgHash = true`, replaying `relayMessageWithProof` unconditionally reverts. -/
theorem message_cannot_replay (s : ScrollWorld) (msgHash amount : Nat)
    (hExec : s.executedMsg msgHash = true) :
    ∀ s', stepRelayWithdraw s (.relayWithdraw msgHash amount) ≠ .ok s' := by
  intro s' hOk
  simp only [stepRelayWithdraw] at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨hNotExec, _⟩
  exact hNotExec hExec

/-- **Theorem 1 (L2 Message Replay Protection & Gateway Escrow Solvency — Wrapper-Free 2-Way Composition)**:
    Under arbitrary interleavings of `stepDeposit` and `stepRelayWithdraw`, for any `isSafeErc20` asset:
    (1) `gatewayEscrowBal ≥ bridgedL2Supply` (L1 gateway escrow always backs bridged L2 supply), and
    (2) any executed L2 message (`executedMsg h = true`) unconditionally reverts on replay. -/
theorem scroll_solvency_and_replay_inductive (init : ScrollWorld → Prop)
    (hInit : ∀ s, init s → ScrollGlobalInv s) :
    ∀ s, Reachable (compose2 init stepDeposit stepRelayWithdraw) s →
      isSafeErc20 s.token ∧
      s.gatewayEscrowBal ≥ s.bridgedL2Supply ∧
      (∀ msgHash amt s', s.executedMsg msgHash = true →
        stepRelayWithdraw s (.relayWithdraw msgHash amt) ≠ .ok s') := by
  intro s hReach
  have hInv := compose2_inductive_invariant init ScrollGlobalInv
    stepDeposit stepRelayWithdraw hInit
    stepDeposit_preserves_inv stepRelayWithdraw_preserves_inv s hReach
  exact ⟨hInv.1, hInv.2, fun h amt s' hExec => message_cannot_replay s h amt hExec s'⟩

def witnessScrollInit : ScrollWorld :=
  { gatewayEscrowBal := 0
    bridgedL2Supply  := 0
    executedMsg      := fun _ => false
    paused           := false
    token            := specWeth }

/-- 2% fee-on-transfer ERC-20 witness (`tier1FeeOnTransfer`). -/
def specFotToken : TokenSpec :=
  { tokenAddr := Evm.Vm.addr 0xF070, flags := { feeBps := 200 } }

def witnessScrollFotInit : ScrollWorld :=
  { gatewayEscrowBal := 0
    bridgedL2Supply  := 0
    executedMsg      := fun _ => false
    paused           := false
    token            := specFotToken }

/-- **Theorem 2 (Counterexample — Guardian Pause & Fee-on-Transfer Escrow Shortfall Seams)**:
    1. After depositing `1000` `specWeth`, owner/guardian `setPause(true)` (`ScrollMessengerBase.sol:112-118`)
       halts a valid L2→L1 withdrawal relay (`500 ≤ 1000`) with `"Pausable: paused"` (`L1ScrollMessenger.sol:183`).
    2. Unpaused withdrawal of `1000` marks `executedMsg 42 = true` (`L1ScrollMessenger.sol:213`), after which
       replaying `msgHash = 42` reverts with `"Message was already successfully executed"` (`:185`).
    3. For a 2% FoT token (`specFotToken`, `tier1FeeOnTransfer`), depositing `1000` leaves
       `gatewayEscrowBal = 980 < 1000 = bridgedL2Supply`, breaking escrow solvency and causing full
       withdrawal of `1000` to revert with `.InsufficientBalance` (`L1ERC20Gateway.sol:74`). -/
theorem counterexample_scroll_pause_and_fot_seam :
    ∃ s1 sPaused s2 sFot,
      ScrollGlobalInv witnessScrollInit ∧
      stepDeposit witnessScrollInit (.depositERC20 1000) = .ok s1 ∧
      stepRelayWithdraw s1 (.guardianSetPause true) = .ok sPaused ∧
      stepRelayWithdraw sPaused (.relayWithdraw 42 500) = .error (.Revert "Pausable: paused") ∧
      stepRelayWithdraw s1 (.relayWithdraw 42 1000) = .ok s2 ∧
      s2.executedMsg 42 = true ∧ s2.gatewayEscrowBal = 0 ∧ s2.bridgedL2Supply = 0 ∧
      stepRelayWithdraw s2 (.relayWithdraw 42 1000) =
        .error (.Revert "Message was already successfully executed") ∧
      classifyToken specFotToken = .tier1FeeOnTransfer ∧
      stepDeposit witnessScrollFotInit (.depositERC20 1000) = .ok sFot ∧
      sFot.gatewayEscrowBal = 980 ∧ sFot.bridgedL2Supply = 1000 ∧
      sFot.gatewayEscrowBal < sFot.bridgedL2Supply ∧
      stepRelayWithdraw sFot (.relayWithdraw 99 1000) = .error .InsufficientBalance := by
  let s1 : ScrollWorld := { witnessScrollInit with gatewayEscrowBal := 1000, bridgedL2Supply := 1000 }
  let sPaused : ScrollWorld := { s1 with paused := true }
  let s2 : ScrollWorld :=
    { s1 with
      executedMsg := fun h => if h == 42 then true else s1.executedMsg h
      gatewayEscrowBal := 0, bridgedL2Supply := 0 }
  let sFot : ScrollWorld := { witnessScrollFotInit with gatewayEscrowBal := 980, bridgedL2Supply := 1000 }
  refine ⟨s1, sPaused, s2, sFot, ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl 0⟩,
    ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl, by decide, ?_⟩ <;>
    simp [s1, sPaused, s2, sFot, witnessScrollInit, witnessScrollFotInit,
          specWeth, specFotToken, stepDeposit, stepRelayWithdraw, deliveredAmount]

end Evm.Protocols.ScrollBridge
