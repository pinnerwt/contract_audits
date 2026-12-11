/-
  Evm/Protocols/GearboxV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Gearbox V3
  Exports `GearboxCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocolTop85`.
  Source-verified (`PoolV3.sol:55-64, 206-292, 444-525`, `CreditManagerV3.sol:52, 306-374`,
                   `CreditFacadeV3.sol:347-406`, `CreditLogic.sol:67-101`):
    - Immutable `PoolV3` ERC-4626 Diesel share token (`tier0Safe`; `Pausable` deposits/withdrawals)
    - `ReentrancyGuardTrait` (`nonReentrant`) on `PoolV3`, `CreditManagerV3`, and `CreditFacadeV3`
    - Real seam: Credit Account liquidation shortfall (`loss > treasuryBuffer`) socializes bad debt to passive LPs
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.GearboxV3.Global

namespace Evm.Protocols.GearboxV3
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def dieselShareSpec : TokenSpec := { tokenAddr := POOL_V3_ADDR, decimals := 18, flags := {} }

structure GearboxCallSpec where
  hardfork             : HardforkConfig   := HardforkConfig.cancun
  dieselTokenSpec      : TokenSpec        := dieselShareSpec
  dieselRiskTier       : RiskTier         := classifyToken dieselShareSpec
  underlyingSafeReq    : TokenSpec → Prop := fun t => isSafeErc20 t
  isUpgradeable        : Bool             := false -- Immutable `PoolV3` + `CreditManagerV3` (`PoolV3.sol:55`)
  reentrancySafe       : Bool             := true  -- `ReentrancyGuardTrait` (`PoolV3.sol:59`, `CreditManagerV3.sol:52`)
  hasLossSocializeSeam : Bool             := true  -- `PoolV3.sol:499-525` caps treasury burn & cuts `expectedLiquidity`
  preservesGlobalInv   : ∀ s a s', GlobalInv s → gearboxSystem.step s a = .ok s' → GlobalInv s'
  preservesSolvency    : ∀ s, Reachable gearboxSystem s →
    isSafeErc20 s.asset ∧ s.creditAccountDebt ≤ s.totalBorrowed ∧
    s.treasuryShares ≤ s.totalDieselShares ∧ (s.totalDieselShares = 0 → expectedLiquidity s = 0)
  frameAssetSpec       : ∀ s a s', gearboxSystem.step s a = .ok s' → s'.asset = s.asset

private theorem gearbox_frame_asset (s : GearboxWorld)
    (a : Action2 PoolAction CreditAccountAction) (s' : GearboxWorld)
    (hStep : gearboxSystem.step s a = .ok s') : s'.asset = s.asset := by
  cases a with
  | a x => cases x with
    | deposit _ _ | mintTreasurySeed _ =>
      dsimp only [gearboxSystem, compose2, stepPool] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | withdraw _ _ =>
      dsimp only [gearboxSystem, compose2, stepPool] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
  | b x => cases x with
    | lendCreditAccount _ | liquidateCreditAccount _ =>
      dsimp only [gearboxSystem, compose2, stepCreditAccount] at hStep; split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | repayCreditAccount _ _ =>
      dsimp only [gearboxSystem, compose2, stepCreditAccount] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | addCollateral _ | updateCollPrice _ =>
      dsimp only [gearboxSystem, compose2, stepCreditAccount] at hStep; injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `GearboxCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop85`. -/
def canonicalGearboxCallSpec : GearboxCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepPool_preserves s x s' hInv hStep
    | b x => exact stepCreditAccount_preserves s x s' hInv hStep
  preservesSolvency  := gearbox_solvency_inductive
  frameAssetSpec     := gearbox_frame_asset

/-- Risk & hardfork classification (`Cancun`, immutable `tier0Safe` ERC-4626 Diesel share token). -/
theorem gearbox_risk_classification :
    canonicalGearboxCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalGearboxCallSpec.dieselRiskTier = .tier0Safe ∧
    canonicalGearboxCallSpec.dieselTokenSpec.flags.isUpgradeable = false ∧
    isSafeErc20 canonicalGearboxCallSpec.dieselTokenSpec := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop85`. -/
theorem gearbox_cross_protocol_seam :
    ∃ s5 s6, Reachable gearboxSystem s5 ∧
      gearboxSystem.step s5 (.b (.liquidateCreditAccount 9500)) = .ok s6 ∧
      s5.treasuryShares = 50 ∧ treasuryBuffer s5 = 50 ∧
      convertToAssets s5 (s5.userDieselShares (addr 0xB0B)) = 1000 ∧ s6.treasuryShares = 0 ∧
      convertToAssets s6 (s6.userDieselShares (addr 0xB0B)) = 630 ∧
      convertToAssets s6 (s6.userDieselShares (addr 0xB0B)) <
        convertToAssets s5 (s5.userDieselShares (addr 0xB0B)) :=
  counterexample_gearbox_credit_loss_socialization_seam

end Evm.Protocols.GearboxV3
