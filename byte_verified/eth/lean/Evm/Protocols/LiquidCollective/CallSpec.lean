/-
  Evm/Protocols/LiquidCollective/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Liquid Collective (LsETH)

  Exports `LsEthCallSpec` and `lseth_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop45`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `LsETH` (`0x8c1B...`, `RiverV1` behind `TUPProxy.sol`):
          non-rebasing, 0 fee, no ERC-777 hook, HAS `_onTransfer` denylist (`River.1.sol:305-313`,
          `hasBlacklist = true`), upgradeable proxy -> `tier4UpgradeableAdmin`.
    - Cross-Protocol Seams:
        * KYC allowlist (`Allowlist.1.sol:70-78`) blocks non-allowlisted `deposit`/`requestRedeem`.
        * Negative Beacon sync (`OracleManager.1.sol:366-388`) drops `exchangeRate` & enables `paused`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.LiquidCollective.Global

namespace Evm.Protocols.LiquidCollective

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Liquid Collective `LsETH`:
    non-rebasing, 0 fee, no callback hook, transfer denylist (`River.1.sol:305-313`), upgradeable proxy. -/
def specLsEth : TokenSpec :=
  { tokenAddr := addr 0x8c1B
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Liquid Collective (`LsETH` / `RiverV1`). -/
structure LsEthCallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun
  lsEthToken           : TokenSpec      := specLsEth
  lsEthRiskTier        : RiskTier       := classifyToken specLsEth
  hasTransferCallback  : Bool           := false
  allowlistGated       : Bool           := true
  slashingRateExposed  : Bool           := true
  slashingPauseEnabled : Bool           := true
  deriving DecidableEq, Repr

def canonicalLsEthSpec : LsEthCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `LsETH` is non-rebasing yet has `_onTransfer` denylist
    (`hasBlacklist = true`) and `TUPProxy.sol` upgradeability (`tier4UpgradeableAdmin`). -/
theorem lseth_callspec_risk_profile :
    canonicalLsEthSpec.hardfork = HardforkConfig.cancun ∧
    canonicalLsEthSpec.lsEthToken.flags.isRebasing = false ∧
    canonicalLsEthSpec.lsEthToken.flags.hasBlacklist = true ∧
    canonicalLsEthSpec.lsEthToken.flags.isUpgradeable = true ∧
    canonicalLsEthSpec.lsEthRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `SharesManagerV1.transfer`)**:
    Under `LsEthGlobalInv s`, a successful `transfer` preserves `LsEthGlobalInv`,
    `totalUnderlyingSupply`, `totalShares`, `exchangeRate`, and `paused`. -/
theorem lseth_transfer_hoare_spec (s s' : LsEthWorld)
    (sender recipient : LsEthAccount) (amt : Nat)
    (hInv : LsEthGlobalInv s)
    (hStep : stepUser s (.transfer sender recipient amt) = .ok s') :
    LsEthGlobalInv s' ∧ s'.totalUnderlyingSupply = s.totalUnderlyingSupply ∧
    s'.totalShares = s.totalShares ∧ exchangeRate s' = exchangeRate s ∧ s'.paused = s.paused := by
  have hInv' := stepUser_preserves_inv s (.transfer sender recipient amt) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    Downstream lending/liquidation protocols integrating `LsETH` as collateral MUST handle:
    (1) KYC allowlist gating blocking non-allowlisted `deposit` and `requestRedeem`;
    (2) Beacon Chain slashing dropping `exchangeRate()` while activating `slashingContainmentMode`. -/
theorem lseth_cross_protocol_seam :
    stepUser witnessLsEthState (.deposit .attacker (10 * ONE_ETH)) = .error (.Revert "Unauthorized") ∧
    stepUser witnessLsEthState (.requestRedeem .attacker (10 * ONE_ETH)) = .error (.Revert "Unauthorized") ∧
    (∃ s', stepOracleAdmin witnessLsEthState (.syncBalanceSlash (10 * ONE_ETH) true) = .ok s' ∧
      LsEthGlobalInv s' ∧
      s'.userShares .alice = witnessLsEthState.userShares .alice ∧
      exchangeRate s' < exchangeRate witnessLsEthState ∧
      stepUser s' (.requestRedeem .alice (10 * ONE_ETH)) =
        .error (.Revert "SlashingContainmentModeEnabled")) :=
  counterexample_lseth_allowlist_and_slashing_seam.2

end Evm.Protocols.LiquidCollective
