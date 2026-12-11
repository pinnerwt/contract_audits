/-
  Evm/Protocols/SynthetixV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Synthetix V3
  (`VaultModule.sol` + `LiquidationModule.sol` + `IssueUSDModule.sol`)

  Exports `SnxV3CallSpec` (pinned to `HardforkConfig.cancun`) and `snxv3_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned hardfork: `HardforkConfig.cancun` (Ethereum mainnet / Base / Arbitrum; Solidity `>=0.8.11`).
    - Token Risk: `snxUSD` (`USDToken`) is an upgradeable `AssociatedSystem` proxy (`IssueUSDModule.sol:110-115`),
      classified `tier4UpgradeableAdmin` (`isUpgradeable := true`).
    - Debt Socialization Seam: connected market PnL (`VaultEpoch.sol:83-89`) socializes debt across all LPs,
      pushing even zero-mint LPs into `liquidateVault` (`LiquidationModule.sol:258-318`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SynthetixV3.Global

namespace Evm.Protocols.SynthetixV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Synthetix V3 `snxUSD` (`IssueUSDModule.sol:41, 110-115`). -/
def specSnxUsd : TokenSpec :=
  { tokenAddr := addr 0x5113
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Synthetix V3 Core. -/
structure SnxV3CallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  usdToken                 : TokenSpec      := specSnxUsd
  usdRiskTier              : RiskTier       := classifyToken specSnxUsd
  checksVaultCratioOnMint  : Bool           := true  -- `IssueUSDModule.sol:106-108`
  requiresVaultLiqOnLastLp : Bool           := true  -- `LiquidationModule.sol:95-98`
  socializesMarketPnlDebt  : Bool           := true  -- `VaultEpoch.sol:83-89`
  fullVaultLiqResetsEpoch  : Bool           := true  -- `LiquidationModule.sol:301-318`
  deriving DecidableEq, Repr

def canonicalSnxV3Spec : SnxV3CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**. -/
theorem snxv3_callspec_risk_profile :
    canonicalSnxV3Spec.hardfork = HardforkConfig.cancun ∧
    canonicalSnxV3Spec.usdToken.flags.isRebasing = false ∧
    canonicalSnxV3Spec.usdToken.flags.isUpgradeable = true ∧
    canonicalSnxV3Spec.usdRiskTier = .tier4UpgradeableAdmin ∧
    canonicalSnxV3Spec.checksVaultCratioOnMint = true ∧
    canonicalSnxV3Spec.requiresVaultLiqOnLastLp = true ∧
    canonicalSnxV3Spec.socializesMarketPnlDebt = true ∧
    canonicalSnxV3Spec.fullVaultLiqResetsEpoch = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `mintUsd`)**:
    Preserves `SnxGlobalInv`, `vaultCollateral`, `totalShares`, `cRatioMinBps`, `collPrice`,
    and `collToken`, while increasing `vaultDebt` by `amount`. -/
theorem snxv3_mintUsd_hoare_spec (s s' : SnxV3World) (u : SnxAccount) (amount : Nat)
    (hInv : SnxGlobalInv s)
    (hStep : stepDelegateMint s (.mintUsd u amount) = .ok s') :
    SnxGlobalInv s' ∧ s'.vaultCollateral = s.vaultCollateral ∧ s'.totalShares = s.totalShares ∧
    s'.cRatioMinBps = s.cRatioMinBps ∧ s'.collPrice = s.collPrice ∧
    s'.collToken = s.collToken ∧ s'.vaultDebt = s.vaultDebt + amount := by
  have hInv' := stepDelegateMint_preserves_inv s (.mintUsd u amount) s' hInv hStep
  simp only [stepDelegateMint] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    Market PnL debt socialization across LPs pushes a delegated vault below `cRatioMinBps`
    into `liquidateVault`, seizing even zero-mint LPs' collateral. -/
theorem snxv3_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5,
      SnxGlobalInv initSnxVault ∧
      stepDelegateMint initSnxVault (.delegateCollateral .alice (10 * PRICE_UNIT)) = .ok s1 ∧
      stepDelegateMint s1 (.delegateCollateral .bob (10 * PRICE_UNIT)) = .ok s2 ∧
      stepDelegateMint s2 (.mintUsd .alice (10000 * PRICE_UNIT)) = .ok s3 ∧
      isVaultLiquidatable s3 = false ∧ s3.userDebt .bob = 0 ∧
      stepLiquidate s3 (.socializeMarketDebt (25000 * PRICE_UNIT)) = .ok s4 ∧
      isVaultLiquidatable s4 = true ∧ s4.userDebt .bob = 12500 * PRICE_UNIT ∧
      stepLiquidate s4 (.liquidateVault (35000 * PRICE_UNIT)) = .ok s5 ∧
      SnxGlobalInv s5 ∧ s5.vaultCollateral = 0 ∧ s5.totalShares = 0 :=
  counterexample_snxv3_debt_socialization_liquidation_seam

end Evm.Protocols.SynthetixV3
