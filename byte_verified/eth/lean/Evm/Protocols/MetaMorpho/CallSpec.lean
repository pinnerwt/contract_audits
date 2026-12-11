/-
  Evm/Protocols/MetaMorpho/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for MetaMorpho
  Exports `MetaMorphoCallSpec` pinned to `HardforkConfig.cancun` for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`src/v1.0/MetaMorpho.sol:43-44, 535-586, 807-828, 862-874`):
    - Immutable non-upgradeable ERC-4626 vault (`tier0Safe` vault share token).
    - Requires `isSafeErc20` underlying asset (same requirement as Morpho Blue, `MetaMorpho.sol:43`).
    - No global reentrancy guard; `deposit`/`mint` update `lastTotalAssets` before external calls (`L540, 553`).
    - Inherits underlying Morpho Blue utilization freeze (`NotEnoughLiquidity`, `L827`) & bad-debt socialization.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.MetaMorpho.Global

namespace Evm.Protocols.MetaMorpho
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def METAMORPHO_VAULT_ADDR : Address := addr 0xBEeF

/-- Immutable MetaMorpho ERC-4626 share token (`MetaMorpho.sol:44`, no proxy/fee/rebase/blacklist). -/
def metamorphoShareTokenSpec : TokenSpec :=
  { tokenAddr := METAMORPHO_VAULT_ADDR, decimals := 18, flags := {} }

/-- Caller-facing Assume-Guarantee Call Specification for MetaMorpho Curator Vaults. -/
structure MetaMorphoCallSpec where
  hardfork                : HardforkConfig   := HardforkConfig.cancun
  shareTokenSpec          : TokenSpec        := metamorphoShareTokenSpec
  shareRiskTier           : RiskTier         := classifyToken metamorphoShareTokenSpec
  requiredUnderlyingTier  : RiskTier         := .tier0Safe
  isUpgradeable           : Bool             := false -- Immutable ERC-4626 (`MetaMorpho.sol:44`)
  hasReentrancyGuard      : Bool             := false -- Updates `lastTotalAssets` pre-call (`L540, 553`)
  inheritsMorphoLiquidity : Bool             := true  -- `_withdrawMorpho` reverts `NotEnoughLiquidity` (`L827`)
  inheritsMorphoBadDebt   : Bool             := true  -- `totalAssets()` reads `MORPHO.expectedSupplyAssets` (`L591`)
  preservesGlobalInv      : ∀ s a s', MetaMorphoInv s → metamorphoSystem.step s a = .ok s' → MetaMorphoInv s'
  frameAssetSpec          : ∀ s a s', metamorphoSystem.step s a = .ok s' → s'.asset = s.asset

private theorem metamorpho_frame_asset (s : MetaMorphoWorld) (a : Action2 VaultAction CuratorAction)
    (s' : MetaMorphoWorld) (hStep : metamorphoSystem.step s a = .ok s') : s'.asset = s.asset := by
  have hFee : (applyAccrueFee s).asset = s.asset := by
    unfold applyAccrueFee; dsimp only; split <;> rfl
  cases a with
  | a x =>
    cases x <;> simp only [metamorphoSystem, compose2, stepVault] at hStep
    all_goals repeat (split at hStep; · contradiction)
    all_goals (injection hStep with hEq; subst hEq; exact hFee)
  | b x =>
    cases x <;> simp only [metamorphoSystem, compose2, stepCurator] at hStep
    all_goals repeat (split at hStep; · contradiction)
    all_goals first
      | (split at hStep <;> (injection hStep with hEq; subst hEq; rfl))
      | (injection hStep with hEq; subst hEq; exact hFee)
      | (injection hStep with hEq; subst hEq; rfl)

/-- Canonical verified `MetaMorphoCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def canonicalMetaMorphoCallSpec : MetaMorphoCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepVault_preserves s x s' hInv hStep
    | b x => exact stepCurator_preserves s x s' hInv hStep
  frameAssetSpec := metamorpho_frame_asset

/-- Caller-side `tier0Safe` underlying asset assumption implies `isSafeErc20`. -/
theorem metamorpho_tier0_implies_safe_asset (s : MetaMorphoWorld)
    (h : classifyToken s.asset = .tier0Safe) : isSafeErc20 s.asset :=
  (tier0_implies_safe_and_immutable s.asset h).1

/-- Hardfork pinning (`Cancun`) & `tier0Safe` immutable vault share classification. -/
theorem metamorpho_risk_classification :
    canonicalMetaMorphoCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalMetaMorphoCallSpec.hardfork ∧
    canonicalMetaMorphoCallSpec.shareRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalMetaMorphoCallSpec.shareTokenSpec :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol liveness & bad-debt inheritance seam boundary for downstream integrators. -/
theorem metamorpho_cross_protocol_seams :
    (∃ s alice, Reachable metamorphoSystem s ∧ s.shares alice > 0 ∧ s.marketSupply = 1000 ∧
      s.marketLiquidity = 0 ∧
      stepVault s (.redeem alice (s.shares alice)) = .error (.Revert "NotEnoughLiquidity")) ∧
    (∃ s1 s2 s3 alice, Reachable metamorphoSystem s1 ∧
      stepCurator s1 (.morphoBadDebt 320) = .ok s2 ∧
      stepVault s2 (.redeem alice (s2.shares alice)) = .ok s3 ∧
      toAssetsDown (s2.shares alice) s2.totalShares s2.marketSupply s2.decimalsOffsetPow = 680 ∧
      toAssetsDown (s1.shares alice) s1.totalShares s1.marketSupply s1.decimalsOffsetPow = 1000) :=
  ⟨counterexample_metamorpho_utilization_liveness_freeze,
   counterexample_metamorpho_bad_debt_inheritance⟩

end Evm.Protocols.MetaMorpho
