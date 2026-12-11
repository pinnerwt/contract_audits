/-
  Evm/Protocols/EulerV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Euler V2 (EVK)
  Exports `EulerV2CallSpec` pinned to `HardforkConfig.cancun` for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`audits/evm-next45/euler-v2/src/EVault/`):
    - `shared/Base.sol:53-75`: `nonReentrant` & `nonReentrantView` (RO-reentrancy guard; hookTarget bypass).
    - `shared/lib/ConversionHelpers.sol:13-25`: `VIRTUAL_DEPOSIT_AMOUNT = 1e6` share inflation mitigation.
    - `modules/Liquidation.sol:95,222-234`: EVC deferred-check block & bad-debt socialization.
    - `shared/AssetTransfers.sol:18-43`: direct `safeTransferFrom` + `cash += amount` (requires `isSafeErc20`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.EulerV2.Global
namespace Evm.Protocols.EulerV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def EULERV2_EVAULT_ADDR : Address := addr 0xE012

/-- Euler V2 `eToken` ERC-4626 vault share token (BeaconProxy upgradeable per `GenericFactory`). -/
def eulerV2ShareSpec : TokenSpec :=
  { tokenAddr := EULERV2_EVAULT_ADDR, decimals := 18, flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee Call Specification for Euler V2 (EVK). -/
structure EulerV2CallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  shareTokenSpec           : TokenSpec      := eulerV2ShareSpec
  shareTokenRiskTier       : RiskTier       := classifyToken eulerV2ShareSpec
  requiredUnderlyingTier   : RiskTier       := .tier0Safe
  isUpgradeable            : Bool           := true  -- BeaconProxy EVaults
  hasReentrancyGuard       : Bool           := true  -- `nonReentrant` / `nonReentrantView` (`Base.sol:53-75`)
  hasVirtualDepositOffset  : Bool           := true  -- `VIRTUAL_DEPOSIT_AMOUNT = 1e6` (`ConversionHelpers.sol:13`)
  hasBadDebtSocialization  : Bool           := true  -- `Liquidation.sol:222-234`
  preservesGlobalInv       : ∀ s a s', EulerV2Inv s → eulerV2System.step s a = .ok s' → EulerV2Inv s'
  frameAssetSpec           : ∀ s a s', eulerV2System.step s a = .ok s' → s'.asset = s.asset

private theorem eulerv2_frame_asset (s : EulerV2World) (a : Action2 VaultAction BorrowLiqAction)
    (s' : EulerV2World) (hStep : eulerV2System.step s a = .ok s') : s'.asset = s.asset := by
  cases a with
  | a x =>
    simp only [eulerV2System, compose2, stepVault] at hStep; split at hStep; · contradiction
    cases x <;> dsimp only at hStep <;> (repeat (split at hStep; first | contradiction | (injection hStep with hEq; subst hEq; rfl))) <;> (injection hStep with hEq; subst hEq; rfl)
  | b x =>
    simp only [eulerV2System, compose2, stepBorrowLiq] at hStep; split at hStep; · contradiction
    cases x <;> dsimp only at hStep <;> (repeat (split at hStep; first | contradiction | (injection hStep with hEq; subst hEq; rfl))) <;> (injection hStep with hEq; subst hEq; rfl)

/-- Canonical verified `EulerV2CallSpec` instance for `Evm.Ecosystem.CrossProtocolTop45`. -/
def canonicalEulerV2CallSpec : EulerV2CallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepVault_preserves s x s' hInv hStep
    | b x => exact stepBorrowLiq_preserves s x s' hInv hStep
  frameAssetSpec := eulerv2_frame_asset

/-- Hardfork pinning (`Cancun`) & `tier4UpgradeableAdmin` classification for upgradeable EVault shares. -/
theorem eulerv2_risk_classification :
    canonicalEulerV2CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalEulerV2CallSpec.hardfork ∧
    canonicalEulerV2CallSpec.shareTokenRiskTier = .tier4UpgradeableAdmin ∧
    isSafeErc20 canonicalEulerV2CallSpec.shareTokenSpec :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol seam boundary: bad-debt socialization slashes supplier share value + EVC deferred-check block. -/
theorem eulerv2_cross_protocol_seam :
    ∃ sBefore sDef sAfter alice bob charlie,
      Reachable eulerV2System sBefore ∧ Reachable eulerV2System sDef ∧ Reachable eulerV2System sAfter ∧
      toAssetsDown sBefore (sBefore.userShares alice) = 10000000 ∧
      toAssetsDown sAfter (sAfter.userShares alice) < toAssetsDown sBefore (sBefore.userShares alice) ∧
      stepBorrowLiq sDef (.liquidateAndSocialize charlie bob 1000000 10000000) = .error (.Revert "E_ViolatorLiquidityDeferred") :=
  counterexample_eulerv2_bad_debt_socialization_seam
end Evm.Protocols.EulerV2
