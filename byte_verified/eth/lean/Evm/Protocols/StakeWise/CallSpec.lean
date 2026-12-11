/-
  Evm/Protocols/StakeWise/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for StakeWise V3

  Exports `StakeWiseCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop45`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `osETH` (`0xf1C9...`): standard `ERC20Permit` (`OsToken.sol:15-58`) — non-rebasing,
          non-blacklistable, 0 transfer fee, no ERC-777 callback hook (`isSafeErc20 = true`),
          YET `tier4UpgradeableAdmin` because `OsToken.setController` (`OsToken.sol:61-65`),
          `OsTokenVaultController.setAvgRewardPerSecond` (`OsTokenVaultController.sol:183-189`),
          and `OsTokenConfig.updateConfig` (`OsTokenConfig.sol:55-91`) are owner/keeper-controlled.
    - Reentrancy Boundary: `VaultOsToken._redeemOsToken` burns osETH and updates `_positions`,
      `_totalAssets`, and `_burnShares` BEFORE `_transferVaultAssets` (`VaultOsToken.sol:249-264`, CEI).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.StakeWise.Global

namespace Evm.Protocols.StakeWise

open Evm.Vm
open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for StakeWise V3 `osETH`:
    non-rebasing, non-blacklistable, 0 transfer fee, no callback hook, owner-governed controllers/rate. -/
def specOsEth : TokenSpec :=
  { tokenAddr := addr 0xf1C9
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for StakeWise V3 (`EthVault` + `osETH`). -/
structure StakeWiseCallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  osEthToken             : TokenSpec      := specOsEth
  osEthRiskTier          : RiskTier       := classifyToken specOsEth
  hasTransferCallback    : Bool           := false
  liquidationReentrancyCEI : Bool         := true
  slashingLiquidationSeam  : Bool         := true
  deriving DecidableEq, Repr

def canonicalStakeWiseSpec : StakeWiseCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    StakeWise V3 is pinned to `HardforkConfig.cancun`; `osETH` satisfies `isSafeErc20`
    (non-rebasing, non-blacklistable, exact delivery), while owner/keeper-controlled
    controllers and reward rate place it in `tier4UpgradeableAdmin`. -/
theorem stakewise_callspec_risk_profile :
    canonicalStakeWiseSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalStakeWiseSpec.osEthToken ∧
    canonicalStakeWiseSpec.osEthToken.flags.isRebasing = false ∧
    canonicalStakeWiseSpec.osEthToken.flags.hasBlacklist = false ∧
    canonicalStakeWiseSpec.osEthToken.flags.isUpgradeable = true ∧
    canonicalStakeWiseSpec.osEthRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `OsTokenVaultController.updateState`)**:
    Under `StakeWiseGlobalInv s`, `updateState` preserves `StakeWiseGlobalInv`, vault shares,
    osETH total shares, and monotonically increases `osTokenRate`. -/
theorem stakewise_updateState_hoare_spec (s s' : StakeWiseWorld) (dt : Nat)
    (hInv : StakeWiseGlobalInv s)
    (hStep : stepOsToken s (.updateState dt) = .ok s') :
    StakeWiseGlobalInv s' ∧ s'.vaultTotalAssets = s.vaultTotalAssets ∧
    s'.vaultTotalShares = s.vaultTotalShares ∧ s'.osTokenTotalShares = s.osTokenTotalShares ∧
    s'.osTokenRate ≥ s.osTokenRate := by
  have hInv' := stepOsToken_preserves_inv s (.updateState dt) s' hInv hStep
  simp only [stepOsToken] at hStep; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, Nat.le_add_right _ _⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Slashing Triggers Liquidation & Drops Share Backing)**:
    Downstream protocols integrating StakeWise V3 vaults or `osETH` MUST handle validator slashing
    reducing `vaultShareRate` and triggering `liquidateOsToken` on previously healthy positions. -/
theorem stakewise_cross_protocol_seam :
    stepOsToken witnessStakeWiseState (.liquidateOsToken .alice (10 * WAD)) =
      .error (.Revert "InvalidHealthFactor") ∧
    ∃ s1 s2,
      stepVault witnessStakeWiseState (.harvestSlash (20 * WAD)) = .ok s1 ∧
      StakeWiseGlobalInv s1 ∧
      vaultShareRate s1 < vaultShareRate witnessStakeWiseState ∧
      stepOsToken s1 (.liquidateOsToken .alice (10 * WAD)) = .ok s2 ∧
      StakeWiseGlobalInv s2 ∧
      s2.userVaultShares .alice < s1.userVaultShares .alice ∧
      s2.userOsTokenMinted .alice < s1.userOsTokenMinted .alice :=
  counterexample_stakewise_slashing_liquidation_seam.2

end Evm.Protocols.StakeWise
