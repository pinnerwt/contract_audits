/-
  Evm/Protocols/CompoundV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Compound V3 (`Comet`)
  Exports `CometCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`CometWithExtendedAssetList.sol:170-201, 355-368, 1056-1141, 1242-1252`):
    - Upgradeable proxy + `extensionDelegate` fallback (`tier4UpgradeableAdmin`)
    - Custom storage-slot `nonReentrant` guard on `supply`/`transfer`/`withdraw`/`buyCollateral`
    - Real seam: `absorb` can drive `getReserves() < 0` (`totalSupplyBase > actualBaseBal + totalBorrowBase`)
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CompoundV3.Global

namespace Evm.Protocols.CompoundV3
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def cometShareTokenSpec : TokenSpec :=
  { tokenAddr := COMET_ADDR, decimals := 6, flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Compound V3 (`Comet`). -/
structure CometCallSpec where
  hardfork             : HardforkConfig   := HardforkConfig.cancun
  shareTokenSpec       : TokenSpec        := cometShareTokenSpec
  shareRiskTier        : RiskTier         := classifyToken cometShareTokenSpec
  baseTokenSafeReq     : TokenSpec → Prop := fun t => isSafeErc20 t
  collTokenSafeReq     : TokenSpec → Prop := fun t => isSafeErc20 t
  isUpgradeable        : Bool             := true  -- CometProxy + `extensionDelegate` (`L1242`)
  reentrancySafe       : Bool             := true  -- `nonReentrant` guard (`L170-201`)
  hasAbsorptionDeficit : Bool             := true  -- `absorb` can drive `getReserves() < 0` (`L1100-1103`)
  preservesGlobalInv   : ∀ s a s', GlobalInv s →
    (compose2 initComet stepUser stepMarket).step s a = .ok s' → GlobalInv s'
  preservesCoreInv     : ∀ s a s', CometCoreInv s →
    cometFullSystem.step s a = .ok s' → CometCoreInv s'
  frameTokenSpecs      : ∀ s a s', cometFullSystem.step s a = .ok s' →
    s'.baseToken = s.baseToken ∧ s'.collToken = s.collToken

private theorem comet_frame_tokens (s : CometWorld) (a : Action2 UserAction AbsorbAction)
    (s' : CometWorld) (hStep : cometFullSystem.step s a = .ok s') :
    s'.baseToken = s.baseToken ∧ s'.collToken = s.collToken := by
  cases a with
  | a x => cases x with
    | supply _ _ =>
      unfold cometFullSystem compose2 stepUser at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | withdraw _ _ | withdrawCollateral _ _ =>
      unfold cometFullSystem compose2 stepUser at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | supplyCollateral _ _ =>
      unfold cometFullSystem compose2 stepUser at hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
  | b x => cases x with
    | absorb _ =>
      unfold cometFullSystem compose2 stepAbsorb at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | buyCollateral _ _ _ =>
      unfold cometFullSystem compose2 stepAbsorb stepMarket at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | updatePrice _ =>
      unfold cometFullSystem compose2 stepAbsorb stepMarket at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩

/-- Canonical verified `CometCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def canonicalCometCallSpec : CometCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepUser_preserves_global s x s' hInv hStep
    | b x => exact stepMarket_preserves_global s x s' hInv hStep
  preservesCoreInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepUser_preserves_core s x s' hInv hStep
    | b x => exact stepAbsorb_preserves_core s x s' hInv hStep
  frameTokenSpecs := comet_frame_tokens

/-- Risk & hardfork classification (`Cancun`, upgradeable `tier4UpgradeableAdmin`, `isSafeErc20` share). -/
theorem comet_risk_classification :
    canonicalCometCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCometCallSpec.shareRiskTier = .tier4UpgradeableAdmin ∧
    canonicalCometCallSpec.shareTokenSpec.flags.isUpgradeable = true ∧
    isSafeErc20 canonicalCometCallSpec.shareTokenSpec :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol seam boundary exported for downstream integrators. -/
theorem comet_cross_protocol_seam :
    ∃ s, Reachable cometFullSystem s ∧
      s.totalSupplyBase > s.actualBaseBal + s.totalBorrowBase ∧ getReserves s < 0 :=
  counterexample_comet_absorb_negative_reserves

end Evm.Protocols.CompoundV3
