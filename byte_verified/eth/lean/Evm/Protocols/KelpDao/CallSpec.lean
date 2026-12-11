/-
  Evm/Protocols/KelpDao/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Kelp DAO

  Exports `KelpCallSpec` for `Evm.Ecosystem.CrossProtocolTop45`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet, Solidity 0.8.27).
    - Token Risk (`TokenRiskProfile`): `rsETH` (`0xA129...`) is non-rebasing (`RSETH.sol:13, 100`),
      YET `tier4UpgradeableAdmin` (upgradeable, pausable, 24h transfer-blocking + admin
      `recoverFrozenFunds` at `RSETH.sol:31, 161-177, 206-220, 287-306`).
    - Reentrancy Boundary: `LRTDepositPool.depositAsset`/`depositETH` use `nonReentrant` (`LRTDepositPool.sol:82, 106`).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.KelpDao.Global

namespace Evm.Protocols.KelpDao

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Kelp DAO `rsETH`: non-rebasing, 0 fee, transfer-blockable, upgradeable. -/
def specRsEth : TokenSpec :=
  { tokenAddr := addr 0xA129
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Kelp DAO (`LRTDepositPool` + `RSETH` + `LRTOracle`). -/
structure KelpCallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun
  rsEthToken           : TokenSpec      := specRsEth
  rsEthRiskTier        : RiskTier       := classifyToken specRsEth
  hasTransferCallback  : Bool           := false
  depositNonReentrant  : Bool           := true
  lazyOraclePrice      : Bool           := true
  slashingStaleOnPause : Bool           := true
  deriving DecidableEq, Repr

def canonicalKelpSpec : KelpCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `rsETH` is `tier4UpgradeableAdmin` (upgradeable + blockable). -/
theorem kelp_callspec_risk_profile :
    canonicalKelpSpec.hardfork = HardforkConfig.cancun ∧
    canonicalKelpSpec.rsEthToken.flags.isRebasing = false ∧
    canonicalKelpSpec.rsEthToken.flags.hasBlacklist = true ∧
    canonicalKelpSpec.rsEthToken.flags.isUpgradeable = true ∧
    canonicalKelpSpec.rsEthRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `LRTDepositPool.depositAsset`)**:
    Preserves `KelpGlobalInv`, `rsEthPrice`, `assetOraclePrice`, `paused`, and mints `getRsEthAmountToMint`. -/
theorem kelp_deposit_hoare_spec (s s' : KelpWorld) (caller : KelpAccount) (amt minOut : Nat)
    (hInv : KelpGlobalInv s)
    (hStep : stepDeposit s (.depositAsset caller amt minOut) = .ok s') :
    KelpGlobalInv s' ∧ s'.rsEthPrice = s.rsEthPrice ∧ s'.assetOraclePrice = s.assetOraclePrice ∧
    s'.paused = s.paused ∧ s'.totalRsEthSupply = s.totalRsEthSupply + getRsEthAmountToMint s amt := by
  have hInv' := stepDeposit_preserves_inv s (.depositAsset caller amt minOut) s' hInv hStep
  simp only [stepDeposit] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    Dual slashing/oracle seam: (1) moderate slashing drops `rsEthPrice` (`0.96e18 < 1.0e18`);
    (2) severe slashing (> `pricePercentageLimit`) pauses `LRTOracle` WITHOUT updating `rsETHPrice`. -/
theorem kelp_cross_protocol_seam :
    (∃ sSlash sUpd,
      stepOracleAdmin witnessKelpState (.slashUnderlying (4 * WAD)) = .ok sSlash ∧
      impliedRsEthPrice sSlash < sSlash.rsEthPrice ∧
      stepOracleAdmin sSlash .updateRsEthPrice = .ok sUpd ∧
      KelpGlobalInv sUpd ∧ sUpd.userRsEth .alice = witnessKelpState.userRsEth .alice ∧
      sUpd.rsEthPrice < witnessKelpState.rsEthPrice) ∧
    (∃ sSlash sPaused,
      stepOracleAdmin witnessKelpState (.slashUnderlying (10 * WAD)) = .ok sSlash ∧
      stepOracleAdmin sSlash .updateRsEthPrice = .ok sPaused ∧
      KelpGlobalInv sPaused ∧ sPaused.paused = true ∧
      sPaused.rsEthPrice = witnessKelpState.rsEthPrice ∧
      impliedRsEthPrice sPaused < sPaused.rsEthPrice) :=
  counterexample_kelp_oracle_slashing_seam

end Evm.Protocols.KelpDao
