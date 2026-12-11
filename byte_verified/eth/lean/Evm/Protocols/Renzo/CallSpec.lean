/-
  Evm/Protocols/Renzo/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Renzo (`ezETH`)

  Exports `RenzoCallSpec` and `renzo_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `ezETH` (`0xbf54...`, `ezETH.sol:13-64`): `ERC20Upgradeable`, 18 decimals, non-rebasing,
          0 transfer fee, no ERC-777 callback hook, no blacklist (`isSafeErc20 = true`), YET
          `tier4UpgradeableAdmin` due to upgradeable proxy (`isUpgradeable = true`) and
          `onlyMinterBurner` (`RoleManager`) governance.
    - Reentrancy Boundary: `RestakeManager.deposit` and `depositETH` are `nonReentrant notPaused`
      (`RestakeManager.sol:520, 629`), while `calculateTVLs` reads live EigenLayer / queue balances.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Renzo.Global

namespace Evm.Protocols.Renzo
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Renzo `ezETH` (`0xbf5495Efe5DB9ce00f80364C8B423567e58d2110`):
    non-rebasing, non-blacklistable, 0 transfer fee, no callback hook, upgradeable proxy. -/
def specEzEth : TokenSpec :=
  { tokenAddr := addr 0xBF54
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Renzo (`RestakeManager` + `EzEthToken`). -/
structure RenzoCallSpec where
  hardfork                       : HardforkConfig := HardforkConfig.cancun
  ezEthToken                     : TokenSpec      := specEzEth
  ezEthRiskTier                  : RiskTier       := classifyToken specEzEth
  hasTransferCallback            : Bool           := false
  depositReentrancyGuard         : Bool           := true
  eigenLayerSlashingAndPauseSeam : Bool           := true
  deriving DecidableEq, Repr

def canonicalRenzoSpec : RenzoCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Renzo is pinned to `HardforkConfig.cancun`; `ezETH` satisfies `isSafeErc20`
    (non-rebasing, non-blacklistable, exact delivery), while its upgradeable proxy and
    `RoleManager` minter/burner admin classify it as `tier4UpgradeableAdmin`. -/
theorem renzo_callspec_risk_profile :
    canonicalRenzoSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalRenzoSpec.ezEthToken ∧
    canonicalRenzoSpec.ezEthToken.flags.isRebasing = false ∧
    canonicalRenzoSpec.ezEthToken.flags.hasBlacklist = false ∧
    canonicalRenzoSpec.ezEthToken.flags.isUpgradeable = true ∧
    canonicalRenzoSpec.ezEthRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `RestakeManager.depositETH`)**:
    Under `RenzoGlobalInv s`, a successful `depositETH` preserves `RenzoGlobalInv`,
    leaves `paused`, `riskOraclePaused`, `withdrawQueueLocked`, and `collateralToken` unchanged,
    and increases `totalTvlEth` by `ethAmount`. -/
theorem renzo_depositETH_hoare_spec (s s' : RenzoWorld) (caller : RenzoAccount) (ethAmount : Nat)
    (hInv : RenzoGlobalInv s)
    (hStep : stepDeposit s (.depositETH caller ethAmount) = .ok s') :
    RenzoGlobalInv s' ∧ s'.totalTvlEth = s.totalTvlEth + ethAmount ∧
    s'.paused = s.paused ∧ s'.riskOraclePaused = s.riskOraclePaused ∧
    s'.withdrawQueueLocked = s.withdrawQueueLocked ∧ s'.collateralToken = s.collateralToken := by
  have hInv' := stepDeposit_preserves_inv s (.depositETH caller ethAmount) s' hInv hStep
  simp only [stepDeposit] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    Downstream lending/DEX protocols integrating `ezETH` MUST handle:
    (1) EigenLayer slashing / TVL drops reducing `ezETH` ETH backing per token;
    (2) Renzo's asynchronous `WithdrawQueue` blocking immediate atomic exit (`WithdrawQueueDelay`);
    (3) `RestakeManager` pause (`paused` / `riskOracleMiddleware`) blocking deposits & exits (`ContractPaused`). -/
theorem renzo_cross_protocol_seam :
    ∃ sSlashed sPaused,
      stepEigenAdmin witnessRenzoState (.eigenLayerSlash (40 * WAD)) = .ok sSlashed ∧
      RenzoGlobalInv sSlashed ∧
      backingPerEzEthWad sSlashed < backingPerEzEthWad witnessRenzoState ∧
      stepDeposit sSlashed (.attemptImmediateExit .alice (100 * WAD)) =
        .error (.Revert "WithdrawQueueDelay") ∧
      stepEigenAdmin sSlashed (.setPaused true) = .ok sPaused ∧
      RenzoGlobalInv sPaused ∧
      stepDeposit sPaused (.depositETH .bob (10 * WAD)) = .error (.Revert "ContractPaused") ∧
      stepDeposit sPaused (.attemptImmediateExit .alice (100 * WAD)) =
        .error (.Revert "ContractPaused") :=
  counterexample_renzo_slashing_and_pause_seam.2

end Evm.Protocols.Renzo
