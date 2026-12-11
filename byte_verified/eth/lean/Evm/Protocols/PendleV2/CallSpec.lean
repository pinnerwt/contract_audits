/-
  Evm/Protocols/PendleV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Pendle V2

  Exports `PendleCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`PendleYieldToken.sol:92, 131, 243, 252, 406`, `PendleMarketV7.sol:172-246, 358`):
    - PT / YT are immutable ERC-20s (`tier0Safe`); SY wraps yield tokens (`wstETH` `tier0Safe` or
      `wBETH`/`stETH` `tier4UpgradeableAdmin`) whose exchange rate can drop on LST slashing.
    - `nonReentrant` guards writes; `reentrancyGuardEntered()` view guards read-only reentrancy.
    - Real seam: monotonic `pyIndexCurrent = max(SY.exchangeRate(), _pyIndexStored)` ratchets up only.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.PendleV2.Global

namespace Evm.Protocols.PendleV2

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def pendlePtTokenSpec : TokenSpec := { tokenAddr := addr 0x9700, flags := {} }
def pendleYtTokenSpec : TokenSpec := { tokenAddr := addr 0x9701, flags := {} }

/-- Caller-facing Assume-Guarantee spec for Pendle V2 (`PendleYieldToken` + `PendleMarketV7`). -/
structure PendleCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  syTokenSpec             : TokenSpec      := specWstEth
  ptTokenSpec             : TokenSpec      := pendlePtTokenSpec
  ytTokenSpec             : TokenSpec      := pendleYtTokenSpec
  syRiskTier              : RiskTier       := classifyToken specWstEth
  ptRiskTier              : RiskTier       := classifyToken pendlePtTokenSpec
  ytRiskTier              : RiskTier       := classifyToken pendleYtTokenSpec
  hasReentrancyGuard      : Bool           := true  -- `PendleYieldToken.sol:92, 131`, `PendleMarketV7.sol:174, 216`
  exposesReadOnlyGuard    : Bool           := true  -- `reentrancyGuardEntered()` (`L252`, `L358`)
  marketFlashSwapCallback : Bool           := true  -- `swapCallback` (`PendleMarketV7.sol:190, 233`)
  monotonicPyIndexRatchet : Bool           := true  -- `PMath.max(...)` (`PendleYieldToken.sol:406`)
  deriving DecidableEq, Repr

def canonicalPendleSpec : PendleCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; PT, YT, and `wstETH`-backed SY are `tier0Safe` ERC-20s,
    with `nonReentrant` + `reentrancyGuardEntered()` enabled and monotonic `pyIndex` ratchet flagged. -/
theorem pendle_callspec_risk_profile :
    canonicalPendleSpec.hardfork = HardforkConfig.cancun ∧
    canonicalPendleSpec.syRiskTier = .tier0Safe ∧
    canonicalPendleSpec.ptRiskTier = .tier0Safe ∧
    canonicalPendleSpec.ytRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalPendleSpec.ptTokenSpec ∧
    canonicalPendleSpec.hasReentrancyGuard = true ∧
    canonicalPendleSpec.exposesReadOnlyGuard = true ∧
    canonicalPendleSpec.monotonicPyIndexRatchet = true :=
  ⟨rfl, rfl, rfl, rfl, (tier0_implies_safe_and_immutable _ rfl).1, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `mintPY`)**:
    Preserves `PendleGlobalInv`, keeps `pyIndexStored` monotonic, enforces `ptSupply = ytSupply`,
    and leaves `syExchangeRate`, `expiry`, `blockTimestamp`, `syToken` unchanged. -/
theorem pendle_mintPY_hoare_spec (s s' : PendleWorld) (caller : PendleAccount) (syAmt : Nat)
    (hInv : PendleGlobalInv s) (hStep : stepPY s (.mintPY caller syAmt) = .ok s') :
    PendleGlobalInv s' ∧
    s'.pyIndexStored ≥ s.pyIndexStored ∧
    s'.ptSupply = s'.ytSupply ∧
    s'.syExchangeRate = s.syExchangeRate ∧
    s'.expiry = s.expiry ∧ s'.blockTimestamp = s.blockTimestamp ∧ s'.syToken = s.syToken := by
  have hInv' := stepPY_preserves_inv s (.mintPY caller syAmt) s' hInv hStep
  simp only [stepPY] at hStep
  rcases ite_err_eq_ok hStep with ⟨hNotExp, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hLt : s.blockTimestamp < s.expiry := by simp [isExpired] at hNotExp; omega
  exact ⟨hInv', Nat.le_max_right _ _, hInv'.2.2.1 hLt, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Slashing Seam — Monotonic `pyIndex` Ratchet)**:
    Exported for downstream PT collateral integrators (Aave V3 / Morpho Blue): underlying LST
    slashing strictly drops PT's redeemed ETH value below 1:1 face value with 0 YT yield. -/
theorem pendle_cross_protocol_slashing_seam :
    ∃ s1 s2,
      stepRate witnessPendleInit (.updateSyRate (9 * 10 ^ 17)) = .ok s1 ∧
      stepPY s1 (.redeemPY .alice (120 * ONE)) = .ok s2 ∧
      PendleGlobalInv s1 ∧ PendleGlobalInv s2 ∧
      pyIndexCurrentVal s1 = witnessPendleInit.pyIndexStored ∧
      ytInterestFor (120 * ONE) witnessPendleInit.pyIndexStored (pyIndexCurrentVal s1) = 0 ∧
      syToAsset s1.syExchangeRate (assetToSy (pyIndexCurrentVal s1) (120 * ONE)) < 120 * ONE := by
  rcases counterexample_pendle_pyindex_ratchet_slashing_shortfall with
    ⟨s1, s2, h1, h2, hI1, hI2, _, hRat, hYt0, _, hDrop⟩
  exact ⟨s1, s2, h1, h2, hI1, hI2, hRat, hYt0, hDrop⟩

end Evm.Protocols.PendleV2
