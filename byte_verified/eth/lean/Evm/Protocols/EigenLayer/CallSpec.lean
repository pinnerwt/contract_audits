/-
  Evm/Protocols/EigenLayer/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for EigenLayer

  Exports `EigenCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocol`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Strategy Token Risk Classification (`TokenRiskProfile`):
        * Strategy solvency (`actualTokenBal ≥ totalShares`) requires `isSafeErc20 strategyToken`
          (`StrategyBase.sol:19-20, 93-95` explicitly warns fee-on-transfer tokens break accounting).
        * Canonical `wstETH` strategy uses `specWstEth` (`tier0Safe` ERC-20 delivery).
    - Reentrancy & Access-Control Boundary:
        * `StrategyManager.depositIntoStrategy`, `DelegationManager.delegateTo`,
          `queueWithdrawals`, and `completeQueuedWithdrawal` are all `nonReentrant`
          (`ReentrancyGuardUpgradeable`) and `onlyWhenNotPaused` (`Pausable`).
        * Upgradeable proxies (`Initializable`, `OwnableUpgradeable`) + AVS slashing via
          `AllocationManager.slashOperator` (`slashingExposed = true`).
        * Mandatory `MIN_WITHDRAWAL_DELAY_BLOCKS` (50,400 blocks ≈ 7 days) before exit.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.EigenLayer.Global

namespace Evm.Protocols.EigenLayer

open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for EigenLayer / EigenCloud Restaking. -/
structure EigenCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  strategyToken           : TokenSpec      := specWstEth
  strategyTokenRiskTier   : RiskTier       := classifyToken specWstEth
  nonReentrantGuards      : Bool           := true
  isUpgradeableProxy      : Bool           := true
  slashingExposed         : Bool           := true
  withdrawalDelayEnforced : Bool           := true
  deriving DecidableEq, Repr

def canonicalEigenSpec : EigenCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    EigenLayer is pinned to `HardforkConfig.cancun`, canonical `wstETH` strategy token is
    `tier0Safe` (`isSafeErc20`), while protocol-level AVS slashing and withdrawal delay are active. -/
theorem eigen_callspec_risk_profile :
    canonicalEigenSpec.hardfork = HardforkConfig.cancun ∧
    canonicalEigenSpec.strategyTokenRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalEigenSpec.strategyToken ∧
    canonicalEigenSpec.nonReentrantGuards = true ∧
    canonicalEigenSpec.slashingExposed = true ∧
    canonicalEigenSpec.withdrawalDelayEnforced = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  exact (tier0_implies_safe_and_immutable specWstEth rfl).1

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `StrategyManager.depositIntoStrategy`)**:
    Under `EigenGlobalInv s`, a successful deposit preserves `EigenGlobalInv` (including
    `actualTokenBal ≥ totalShares`), and leaves `slashingFactor`, `operatorMagnitude`, and
    `blockNumber` unchanged (frame condition). -/
theorem eigen_deposit_hoare_spec (s s' : EigenWorld) (staker : EigenAccount) (amount : Nat)
    (hInv : EigenGlobalInv s)
    (hStep : stepStake s (.depositIntoStrategy staker amount) = .ok s') :
    EigenGlobalInv s' ∧
    s'.actualTokenBal ≥ s'.totalShares ∧
    s'.slashingFactor = s.slashingFactor ∧
    s'.operatorMagnitude = s.operatorMagnitude ∧
    s'.blockNumber = s.blockNumber := by
  have hInv' := stepStake_preserves_inv s (.depositIntoStrategy staker amount) s' hInv hStep
  simp only [stepStake] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', hInv'.2.1, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol AVS Slashing Seam)**:
    Downstream LRTs (`ether.fi` `weETH`) and lending markets (`Aave V3` / `Morpho Blue`)
    MUST NOT assume restaked EigenLayer shares have non-decreasing withdrawable value:
    `AllocationManager.slashOperator` preserves `EigenGlobalInv` while strictly reducing
    `slashingFactor` and `withdrawableShares`. -/
theorem eigen_cross_protocol_slashing_seam :
    ∃ s s', EigenGlobalInv s ∧
      stepSlash s (.slashOperator (2 * 10 ^ 17)) = .ok s' ∧
      EigenGlobalInv s' ∧
      withdrawableShares s' .lrtVault < withdrawableShares s .lrtVault := by
  rcases counterexample_avs_slashing_reduces_withdrawable with ⟨s', hStep, hInv', _, hDrop, _⟩
  exact ⟨witnessEigenState, s', witnessEigenState_valid, hStep, hInv', hDrop⟩

/-- **Spec Theorem 4 (Withdrawal Delay Liveness Seam)**:
    Queued withdrawals cannot be completed until `blockNumber > startBlock + withdrawalDelayBlocks`. -/
theorem eigen_withdrawal_delay_seam :
    ∃ s1 s2,
      stepStake witnessEigenState (.queueWithdrawal .alice (10 * WAD)) = .ok s1 ∧
      stepSlash s1 (.advanceBlocks 50400) = .ok s2 ∧
      stepStake s2 (.completeQueuedWithdrawal .alice) = .error (.Revert "WithdrawalDelayNotElapsed") :=
  counterexample_withdrawal_delay_liveness

end Evm.Protocols.EigenLayer
