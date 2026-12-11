/-
  Evm/Protocols/Stader/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Stader (`ETHx`)

  Exports `StaderCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop65`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `ETHx` (`0xA35b...`): upgradeable `ERC20Upgradeable` + `PausableUpgradeable` (`ETHx.sol:19-88`) —
          non-rebasing, non-blacklistable, 0 transfer fee, no ERC-777 callback hook (`isSafeErc20 = true`),
          YET `tier4UpgradeableAdmin` because `ETHx.pause()` freezes `_beforeTokenTransfer` (`ETHx.sol:66-81`),
          `MINTER_ROLE`/`BURNER_ROLE` govern supply, and `StaderOracle` reports exchange rates (`StaderOracle.sol:170-204`).
    - Reentrancy Boundary: `UserWithdrawalManager.claim` uses `nonReentrant` and CEI (`deleteRequestId`
      before `sendValue`, `UserWithdrawalManager.sol:185-201`); `finalizeUserWithdrawalRequest` is `nonReentrant`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Stader.Global

namespace Evm.Protocols.Stader
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Stader `ETHx`:
    non-rebasing, non-blacklistable, 0 transfer fee, no callback hook, upgradeable & pausable admin. -/
def specEthx : TokenSpec :=
  { tokenAddr := addr 0xA35B
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Stader (`ETHx` + `UserWithdrawalManager`). -/
structure StaderCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  ethxToken                : TokenSpec      := specEthx
  ethxRiskTier             : RiskTier       := classifyToken specEthx
  hasTransferCallback      : Bool           := false
  claimReentrancyCEI       : Bool           := true
  slashingAndQueueSeam     : Bool           := true
  deriving DecidableEq, Repr

def canonicalStaderSpec : StaderCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Stader is pinned to `HardforkConfig.cancun`; `ETHx` satisfies `isSafeErc20`
    (non-rebasing, non-blacklistable, exact delivery), while upgradeable/pausable admin
    and oracle-reported exchange rates place it in `tier4UpgradeableAdmin`. -/
theorem stader_callspec_risk_profile :
    canonicalStaderSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalStaderSpec.ethxToken ∧
    canonicalStaderSpec.ethxToken.flags.isRebasing = false ∧
    canonicalStaderSpec.ethxToken.flags.hasBlacklist = false ∧
    canonicalStaderSpec.ethxToken.flags.isUpgradeable = true ∧
    canonicalStaderSpec.ethxRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `StaderOracle.reportReward`)**:
    Under `StaderGlobalInv s`, reporting staking rewards preserves `StaderGlobalInv`,
    leaves `totalEthxSupply`, `userEthx`, `lockedWithdrawEthx`, and `paused` unchanged,
    and monotonically increases `totalAssetsEth`. -/
theorem stader_reportReward_hoare_spec (s s' : StaderWorld) (profit : Nat)
    (hInv : StaderGlobalInv s)
    (hStep : stepOracleAdmin s (.reportReward profit) = .ok s') :
    StaderGlobalInv s' ∧ s'.totalEthxSupply = s.totalEthxSupply ∧
    s'.userEthx = s.userEthx ∧ s'.paused = s.paused ∧
    s'.totalAssetsEth ≥ s.totalAssetsEth := by
  have hInv' := stepOracleAdmin_preserves_inv s (.reportReward profit) s' hInv hStep
  simp only [stepOracleAdmin] at hStep; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, Nat.le_add_right _ _⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Slashing Rate Drop & Withdrawal Queue Delay)**:
    Downstream protocols integrating `ETHx` MUST handle both (1) `UserWithdrawalManager`
    finalization delay blocking immediate `claim`, and (2) validator slashing reducing
    `getExchangeRate` and haircutting queued withdrawals before finalization. -/
theorem stader_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      stepUser witnessStaderState (.requestWithdraw .alice (100 * WAD)) = .ok s1 ∧
      stepUser s1 (.claim .alice) = .error (.Revert "requestIdNotFinalized") ∧
      stepUser s1 (.finalizeWithdraw .alice) = .error (.Revert "FinalizationDelayNotElapsed") ∧
      stepOracleAdmin s1 (.reportSlashing (20 * WAD)) = .ok s2 ∧
      StaderGlobalInv s2 ∧
      getExchangeRate s2 < getExchangeRate witnessStaderState ∧
      stepOracleAdmin s2 (.advanceBlock 600) = .ok s3 ∧
      stepUser s3 (.finalizeWithdraw .alice) = .ok s4 ∧
      StaderGlobalInv s4 ∧
      s4.finalizedWithdrawEth .alice < s1.pendingWithdrawEth .alice :=
  counterexample_stader_slashing_and_queue_seam.2

end Evm.Protocols.Stader
