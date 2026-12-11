/-
  Evm/Protocols/Panoptic/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Panoptic
  Exports `PanopticCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop125`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (EIP-1153 `TransientReentrancyGuard` in
      `SemiFungiblePositionManager.sol:11, 74`).
    - Token Risk Classification (`TokenRiskProfile`):
        * Panoptic `CollateralTracker` share token (`poToken`, `CollateralTracker.sol:37-640`):
          immutable ERC-4626 share token, 0 transfer fee, non-rebasing, no callback hook, no blacklist
          (`tier0Safe`), though `transfer`/`transferFrom` revert when `numberOfLegs(from) != 0` (`CollateralTracker.sol:308, 327`).
        * Underlying AMM tokens (`specUsdc` / `specWeth`): `tier4UpgradeableAdmin` / `tier0Safe`.
    - Reentrancy & Integration Boundary: `SemiFungiblePositionManager` carries EIP-1153 `nonReentrant`
      (`SemiFungiblePositionManager.sol:555, 582, 617, 637`), while `CollateralTracker` and `PanopticPool`
      have no read-only reentrancy lock. Downstream ERC-4626 integrators MUST handle both:
        (1) `inAMM` bank-run withdrawal DoS (`maxWithdraw` capped at `s_poolAssets - 1`, `CollateralTracker.sol:478-485`),
        (2) protocol-loss share dilution in `settleLiquidation` (`CollateralTracker.sol:948-958`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Panoptic.Global

namespace Evm.Protocols.Panoptic
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Panoptic `CollateralTracker` ERC-4626 share (`poToken`, `CollateralTracker.sol:37-330`). -/
def specPanopticPoToken : TokenSpec :=
  { tokenAddr := addr 0x9A07
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Panoptic perpetual options vaults. -/
structure PanopticCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  poToken                   : TokenSpec      := specPanopticPoToken
  token0                    : TokenSpec      := specWeth
  token1                    : TokenSpec      := specUsdc
  poTokenRiskTier           : RiskTier       := classifyToken specPanopticPoToken
  token0RiskTier            : RiskTier       := classifyToken specWeth
  token1RiskTier            : RiskTier       := classifyToken specUsdc
  hasSfpmTransientReent     : Bool           := true
  hasReadOnlyReentrancyLock : Bool           := false
  inAmmIlliquiditySeam      : Bool           := true
  liquidationDilutionSeam   : Bool           := true
  deriving DecidableEq, Repr

def canonicalPanopticSpec : PanopticCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Panoptic is pinned to `HardforkConfig.cancun` (EIP-1153 `TransientReentrancyGuard`); its `poToken`
    and WETH classify as `tier0Safe`, while USDC classifies as `tier4UpgradeableAdmin`. -/
theorem panoptic_callspec_risk_profile :
    canonicalPanopticSpec.hardfork = HardforkConfig.cancun ∧
    canonicalPanopticSpec.poTokenRiskTier = .tier0Safe ∧
    canonicalPanopticSpec.token0RiskTier = .tier0Safe ∧
    canonicalPanopticSpec.token1RiskTier = .tier4UpgradeableAdmin ∧
    canonicalPanopticSpec.hasSfpmTransientReent = true ∧
    canonicalPanopticSpec.hasReadOnlyReentrancyLock = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Under `PanopticGlobalInv s`, `deposit` preserves `PanopticGlobalInv`, `inAMM`, `virtualShares`,
    and `userOpenLegs`, while increasing `poolAssets` by `assets`. -/
theorem panoptic_deposit_hoare_spec (s s' : PanopticWorld) (u : PanopticAccount) (assets : Nat)
    (hInv : PanopticGlobalInv s) (hStep : stepVault s (.deposit u assets) = .ok s') :
    PanopticGlobalInv s' ∧ s'.inAMM = s.inAMM ∧ s'.virtualShares = s.virtualShares ∧
    s'.userOpenLegs = s.userOpenLegs ∧ s'.poolAssets = s.poolAssets + assets := by
  have hInv' := stepVault_preserves_inv s (.deposit u assets) s' hInv hStep
  simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — `inAMM` Illiquidity DoS + Liquidation Dilution)**:
    Downstream vaults holding Panoptic `poToken` shares face both `ExceedsMaximumRedemption` DoS
    when `s_poolAssets - 1 < withdrawAmount` (`CollateralTracker.sol:481-483, 508`) and share-value
    dilution when `settleLiquidation` mints protocol-loss shares to liquidators (`CollateralTracker.sol:948-958`). -/
theorem panoptic_cross_protocol_seam :
    ∃ s1 s2,
      stepPool witnessPanopticState (.mintShortOption .bob 1_150_000 1) = .ok s1 ∧ PanopticGlobalInv s1 ∧
      s1.userOpenLegs .alice = 0 ∧ s1.poolAssets = 50_000 ∧ s1.inAMM = 1_150_000 ∧
      convertToAssets s1 (s1.userShares .alice) ≥ 500_000 ∧
      stepVault s1 (.withdraw .alice 100_000) = .error (.Revert "ExceedsMaximumRedemption") ∧
      stepPool s1 (.settleLiquidationLoss .liquidator .bob 300_000) = .ok s2 ∧ PanopticGlobalInv s2 ∧
      convertToAssets s2 (s2.userShares .alice) < convertToAssets s1 (s1.userShares .alice) :=
  counterexample_panoptic_inamm_illiquidity_and_dilution.2

end Evm.Protocols.Panoptic
