/-
  Evm/Protocols/ZkSyncBridge/Global.lean — Formal Verification of zkSync Era Shared Bridge
  Audited Solidity (`/home/pgi/trading/audits/evm-next125/zksync/l1-contracts/contracts/`):
    `bridge/asset-router/L1AssetRouter.sol` (223-267, 289-321),
    `bridge/asset-router/AssetRouterBase.sol` (213-283, 303-331),
    `bridge/L1Nullifier.sol` (67-76, 155-262),
    `bridge/ntv/L1NativeTokenVault.sol` (65-77, 107-109, 261-290, 309-350),
    `bridge/ntv/NativeTokenVaultBase.sol` (220-286, 294-318, 361-475),
    `interop/interop-handler/L1InteropHandler.sol` (65-98),
    `interop/interop-handler/InteropHandlerBase.sol` (55-58, 113-160).
  Composes raw subsystems (`stepDeposit` + `stepWithdraw`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ZkSyncBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Global zkSync Era L1↔L2 Shared Bridge / AssetRouter / NativeTokenVault state. -/
structure ZkSyncWorld where
  bridgeEscrowBal     : Nat         -- L1 NativeTokenVault token escrow (`L1NativeTokenVault.sol:309-321`)
  chainBalanceL2      : Nat         -- L1-native outbound cap: `bridgedOut[assetId]` / `DEPRECATED_chainBalance` (`:65, 74, 333-350`)
  withdrawalFinalized : Nat → Bool  -- Replay nullifier: `bundleStatus[hash]` / `__DEPRECATED_isWithdrawalFinalized` (`L1Nullifier.sol:75`)
  paused              : Bool        -- Owner `pause()`/`unpause()` (`L1InteropHandler.sol:65-72`, `L1Nullifier.sol:255-262`)
  token               : TokenSpec   -- Bridged L1-native ERC-20 / ETH asset specification

inductive DepositAction where
  | deposit (amount : Nat)
  | directTransferToVault (amount : Nat)
  deriving DecidableEq, Repr

inductive WithdrawAction where
  | finalizeWithdrawal (msgId amount : Nat)
  | claimFailedDeposit (depositId amount : Nat)
  | adminSetPaused (flag : Bool)
  deriving DecidableEq, Repr

/-- Raw L1→L2 deposit subsystem (`L1AssetRouter.sol:223-258`, `NativeTokenVaultBase.sol:294-318, 425-475`,
    `L1NativeTokenVault.sol:333-337`). -/
def stepDeposit (s : ZkSyncWorld) (act : DepositAction) : RuntimeResult ZkSyncWorld :=
  match act with
  | .deposit amount =>
      -- Verbatim checks: `whenNotPaused` (`L1AssetRouter.sol:234`), `amount != 0` (`NativeTokenVaultBase.sol:370`),
      -- and `_depositAmount == expectedDepositAmount` (`NativeTokenVaultBase.sol:452-454, 468-475`).
      if s.paused then .error (.Revert "Pausable: paused")
      else if amount == 0 then .error (.Revert "AmountMustBeGreaterThanZero")
      else
        let received := deliveredAmount s.token amount
        if received != amount then .error (.Revert "TokensWithFeesNotSupported")
        else
          .ok { s with
            bridgeEscrowBal := s.bridgeEscrowBal + received
            chainBalanceL2  := s.chainBalanceL2 + amount }
  | .directTransferToVault amount =>
      -- Unsolicited ERC-20 transfer directly into L1NativeTokenVault (increases escrow without changing `bridgedOut`).
      let received := deliveredAmount s.token amount
      .ok { s with bridgeEscrowBal := s.bridgeEscrowBal + received }

/-- Raw L2→L1 withdrawal, failed-deposit recovery, and pause subsystem
    (`L1InteropHandler.sol:65-98`, `L1AssetRouter.sol:289-321`, `L1Nullifier.sol:180-262`,
     `L1NativeTokenVault.sol:261-290, 309-350`, `NativeTokenVaultBase.sol:220-286`). -/
def stepWithdraw (s : ZkSyncWorld) (act : WithdrawAction) : RuntimeResult ZkSyncWorld :=
  match act with
  | .finalizeWithdrawal msgId amount =>
      -- Verbatim checks: `_ensureNotPaused` (`L1InteropHandler.sol:88`), replay guard (`InteropHandlerBase.sol:55, 147`),
      -- `bridgedOut[_assetId] < _amount` (`L1NativeTokenVault.sol:345-346`), and vault solvency (`:309-321`).
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.withdrawalFinalized msgId then .error (.Revert "BundleAlreadyProcessed")
      else if amount == 0 then .error (.Revert "NoFundsTransferred")
      else if s.chainBalanceL2 < amount then .error (.Revert "InsufficientChainBalance")
      else if s.bridgeEscrowBal < amount then .error .InsufficientBalance
      else
        .ok { s with
          withdrawalFinalized := fun id => if id == msgId then true else s.withdrawalFinalized id
          chainBalanceL2      := s.chainBalanceL2 - amount
          bridgeEscrowBal     := s.bridgeEscrowBal - amount }
  | .claimFailedDeposit depositId amount =>
      -- Verbatim `L1Nullifier.bridgeRecoverFailedTransfer` (`:180-248`) → `L1NativeTokenVault.bridgeConfirmTransferResult` (`:261-290`).
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.withdrawalFinalized depositId then .error (.Revert "DepositDoesNotExist")
      else if amount == 0 then .error (.Revert "NoFundsTransferred")
      else if s.chainBalanceL2 < amount then .error (.Revert "InsufficientChainBalance")
      else if s.bridgeEscrowBal < amount then .error .InsufficientBalance
      else
        .ok { s with
          withdrawalFinalized := fun id => if id == depositId then true else s.withdrawalFinalized id
          chainBalanceL2      := s.chainBalanceL2 - amount
          bridgeEscrowBal     := s.bridgeEscrowBal - amount }
  | .adminSetPaused flag =>
      -- Owner `pause()` / `unpause()` (`L1InteropHandler.sol:65-72`, `L1Nullifier.sol:255-262`).
      .ok { s with paused := flag }

/-- Global zkSync Era Shared Bridge solvency invariant under `isSafeErc20`. -/
def ZkSyncGlobalInv (s : ZkSyncWorld) : Prop :=
  isSafeErc20 s.token ∧
  s.bridgeEscrowBal ≥ s.chainBalanceL2

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α}
    {v : α} (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepDeposit_preserves_inv (s : ZkSyncWorld) (act : DepositAction) (s' : ZkSyncWorld)
    (hInv : ZkSyncGlobalInv s) (hStep : stepDeposit s act = .ok s') : ZkSyncGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv⟩
  cases act with
  | deposit amount =>
    simp only [stepDeposit] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hEqAmt, hStep⟩
    injection hStep with hEq; subst hEq
    have hDeliv : deliveredAmount s.token amount = amount := safeErc20_exact_delivery s.token amount hSafe
    refine ⟨hSafe, ?_⟩
    dsimp; omega
  | directTransferToVault amount =>
    simp only [stepDeposit] at hStep; injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_⟩
    dsimp; omega

theorem stepWithdraw_preserves_inv (s : ZkSyncWorld) (act : WithdrawAction) (s' : ZkSyncWorld)
    (hInv : ZkSyncGlobalInv s) (hStep : stepWithdraw s act = .ok s') : ZkSyncGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv⟩
  cases act with
  | finalizeWithdrawal msgId amount =>
    simp only [stepWithdraw] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hCap, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
    injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_⟩
    dsimp; omega
  | claimFailedDeposit depositId amount =>
    simp only [stepWithdraw] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hCap, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
    injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_⟩
    dsimp; omega
  | adminSetPaused flag =>
    simp only [stepWithdraw] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hSolv⟩

/-- Helper: once `withdrawalFinalized msgId = true`, re-finalization unconditionally reverts. -/
theorem withdrawal_cannot_replay (s : ZkSyncWorld) (msgId amount : Nat)
    (hFin : s.withdrawalFinalized msgId = true) :
    ∀ s', stepWithdraw s (.finalizeWithdrawal msgId amount) ≠ .ok s' := by
  intro s' hOk
  simp only [stepWithdraw] at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨hNotFin, _⟩
  exact hNotFin hFin

/-- **Theorem 1 (No Double-Withdrawal & Per-Chain Balance Solvency — Wrapper-Free 2-Way Composition)**:
    Under arbitrary interleavings of `stepDeposit` and `stepWithdraw`, for any `isSafeErc20` asset:
    (1) `bridgeEscrowBal ≥ chainBalanceL2` (L1 NativeTokenVault escrow always backs outbound L2 supply), and
    (2) any spent withdrawal (`withdrawalFinalized id = true`) unconditionally reverts on replay. -/
theorem zksync_solvency_and_replay_inductive (init : ZkSyncWorld → Prop)
    (hInit : ∀ s, init s → ZkSyncGlobalInv s) :
    ∀ s, Reachable (compose2 init stepDeposit stepWithdraw) s →
      isSafeErc20 s.token ∧
      s.bridgeEscrowBal ≥ s.chainBalanceL2 ∧
      (∀ id amt s', s.withdrawalFinalized id = true →
        stepWithdraw s (.finalizeWithdrawal id amt) ≠ .ok s') := by
  intro s hReach
  have hInv := compose2_inductive_invariant init ZkSyncGlobalInv
    stepDeposit stepWithdraw hInit
    stepDeposit_preserves_inv stepWithdraw_preserves_inv s hReach
  exact ⟨hInv.1, hInv.2, fun id amt s' hFin => withdrawal_cannot_replay s id amt hFin s'⟩

def witnessZkSyncInit : ZkSyncWorld :=
  { bridgeEscrowBal     := 0
    chainBalanceL2      := 0
    withdrawalFinalized := fun _ => false
    paused              := false
    token               := specWeth }

/-- **Theorem 2 (Counterexample — Shared-Bridge Pause & L2 Chain-Balance Cap Seams)**:
    1. After depositing `1000` (`chainBalanceL2 = 1000`) and even receiving an extra `1000` direct
       escrow transfer (`bridgeEscrowBal = 2000`), withdrawing `1001 > chainBalanceL2` reverts with
       `InsufficientChainBalance` (`L1NativeTokenVault.sol:345-346`).
    2. Owner `pause()` (`L1InteropHandler.sol:65-67, 88`, `L1Nullifier.sol:255-257`) halts valid
       withdrawals (`500 ≤ chainBalanceL2`) with `Pausable: paused`.
    3. Valid unpaused withdrawal of `1000` succeeds and marks `withdrawalFinalized 7 = true`,
       after which replaying `msgId = 7` reverts with `BundleAlreadyProcessed`. -/
theorem counterexample_zksync_chain_balance_and_pause_seam :
    ∃ s1 sDonated sPaused s2,
      ZkSyncGlobalInv witnessZkSyncInit ∧
      stepDeposit witnessZkSyncInit (.deposit 1000) = .ok s1 ∧
      stepDeposit s1 (.directTransferToVault 1000) = .ok sDonated ∧
      sDonated.bridgeEscrowBal = 2000 ∧ sDonated.chainBalanceL2 = 1000 ∧
      stepWithdraw sDonated (.finalizeWithdrawal 7 1001) = .error (.Revert "InsufficientChainBalance") ∧
      stepWithdraw s1 (.adminSetPaused true) = .ok sPaused ∧
      stepWithdraw sPaused (.finalizeWithdrawal 7 500) = .error (.Revert "Pausable: paused") ∧
      stepWithdraw s1 (.finalizeWithdrawal 7 1000) = .ok s2 ∧
      s2.withdrawalFinalized 7 = true ∧ s2.bridgeEscrowBal = 0 ∧ s2.chainBalanceL2 = 0 ∧
      stepWithdraw s2 (.finalizeWithdrawal 7 1000) = .error (.Revert "BundleAlreadyProcessed") := by
  let s1 : ZkSyncWorld := { witnessZkSyncInit with bridgeEscrowBal := 1000, chainBalanceL2 := 1000 }
  let sDonated : ZkSyncWorld := { s1 with bridgeEscrowBal := 2000 }
  let sPaused : ZkSyncWorld := { s1 with paused := true }
  let s2 : ZkSyncWorld :=
    { s1 with
      withdrawalFinalized := fun id => if id == 7 then true else s1.withdrawalFinalized id
      bridgeEscrowBal := 0, chainBalanceL2 := 0 }
  refine ⟨s1, sDonated, sPaused, s2, ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl 0⟩,
    ?_, ?_, rfl, rfl, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩ <;>
    simp [s1, sDonated, sPaused, s2, witnessZkSyncInit, specWeth,
          stepDeposit, stepWithdraw, deliveredAmount]

end Evm.Protocols.ZkSyncBridge
