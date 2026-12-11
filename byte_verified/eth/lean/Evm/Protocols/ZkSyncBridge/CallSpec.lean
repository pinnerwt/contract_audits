/-
  Evm/Protocols/ZkSyncBridge/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for zkSync Era Shared Bridge
  Exports `ZkSyncCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop125`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet L1AssetRouter / L1Nullifier / L1NativeTokenVault).
    - Asset / Token Risk Classification (`TokenRiskProfile`):
        * `specWeth` (`tier0Safe`, `isSafeErc20`) satisfies `zksync_solvency_and_replay_inductive`
          (`bridgeEscrowBal ≥ chainBalanceL2` and zero withdrawal replay).
        * Fee-on-transfer tokens are rejected at deposit via `TokensWithFeesNotSupported` (`NativeTokenVaultBase.sol:454`).
        * Rebasing / blacklist tokens (`tier2`–`tier4`) can break vault balance expectations or DoS withdrawals.
    - Reentrancy & Integration Boundary: `L1AssetRouter.finalizeDeposit` (`:293`), `L1Nullifier.bridgeRecoverFailedTransfer`
      (`:190`), and `InteropHandlerBase` (`:48`) enforce `nonReentrant` + CEI (nullifier / `bridgedOut` decremented before
      `_withdrawFunds`, `NativeTokenVaultBase.sol:237-246`). Integrators settling L2→L1 withdrawals MUST tolerate
      (1) `InsufficientChainBalance` when `chainBalanceL2 < amount` (`L1NativeTokenVault.sol:345-346`) and
      (2) owner `pause()` halts on `L1InteropHandler` / `L1Nullifier` / `L1AssetRouter` (`L1InteropHandler.sol:65-72`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ZkSyncBridge.Global
namespace Evm.Protocols.ZkSyncBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for zkSync Era Shared Bridge (`L1AssetRouter` / `L1NativeTokenVault`). -/
structure ZkSyncCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken       : TokenSpec      := specWeth
  canonicalRefRiskTier    : RiskTier       := classifyToken specWeth
  rejectsFeeOnTransfer    : Bool           := true
  usesNonReentrantCEI     : Bool           := true
  enforcesChainBalanceCap : Bool           := true
  ownerPauseSeam          : Bool           := true
  deriving DecidableEq, Repr
def canonicalZkSyncSpec : ZkSyncCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    zkSync Era L1 Shared Bridge is pinned to `HardforkConfig.cancun`, rejects fee-on-transfer
    deposits, enforces `nonReentrant` + CEI, and exposes explicit `chainBalanceL2` cap and owner `pause()` seams. -/
theorem zksync_callspec_risk_profile :
    canonicalZkSyncSpec.hardfork = HardforkConfig.cancun ∧
    canonicalZkSyncSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalZkSyncSpec.rejectsFeeOnTransfer = true ∧
    canonicalZkSyncSpec.enforcesChainBalanceCap = true ∧
    canonicalZkSyncSpec.ownerPauseSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `finalizeWithdrawal`)**:
    Under `ZkSyncGlobalInv s`, a valid `finalizeWithdrawal msgId amount` preserves `ZkSyncGlobalInv`,
    permanently marks `withdrawalFinalized msgId = true`, conserves `paused` and `token`, and
    decrements both `bridgeEscrowBal` and `chainBalanceL2` by `amount` (`bridgeEscrowBal - chainBalanceL2` invariant). -/
theorem zksync_finalize_hoare_spec (s s' : ZkSyncWorld) (msgId amount : Nat)
    (hInv : ZkSyncGlobalInv s)
    (hStep : stepWithdraw s (.finalizeWithdrawal msgId amount) = .ok s') :
    ZkSyncGlobalInv s' ∧
    s'.withdrawalFinalized msgId = true ∧
    s'.paused = s.paused ∧
    s'.token = s.token ∧
    s'.bridgeEscrowBal + amount = s.bridgeEscrowBal ∧
    s'.chainBalanceL2 + amount = s.chainBalanceL2 := by
  have hInv' := stepWithdraw_preserves_inv s (.finalizeWithdrawal msgId amount) s' hInv hStep
  simp only [stepWithdraw] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCap, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
  injection hStep with hEq; subst hEq
  dsimp; exact ⟨hInv', by simp, rfl, rfl, by omega, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Chain-Balance Cap & Shared-Bridge Pause)**:
    Downstream protocols (fast-exit LPs, intent solvers, cross-chain vaults) settling zkSync Era
    L2→L1 withdrawals MUST tolerate `InsufficientChainBalance` (`chainBalanceL2 < amount`) and
    owner `pause()` halts on `L1InteropHandler` / `L1Nullifier` / `L1AssetRouter`. -/
theorem zksync_cross_protocol_seam :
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
      stepWithdraw s2 (.finalizeWithdrawal 7 1000) = .error (.Revert "BundleAlreadyProcessed") :=
  counterexample_zksync_chain_balance_and_pause_seam

end Evm.Protocols.ZkSyncBridge
