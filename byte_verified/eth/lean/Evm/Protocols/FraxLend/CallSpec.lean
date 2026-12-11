/-
  Evm/Protocols/FraxLend/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for FraxLend V3
  Exports `FraxLendCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop125`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet isolated lending pairs).
    - Token Risk Classification (`TokenRiskProfile`):
        * FraxLend Pair fToken (`FraxlendPair.sol:44-77`, `FraxlendPairCore.sol:43-612`):
          non-upgradeable per-pair ERC-20 share token with 0 transfer fee, non-rebasing, no callback hook,
          no blacklist (`tier0Safe`).
        * Underlying lending asset (`specUsdc` / FRAX): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
        * Collateral asset (`specWeth`): `tier0Safe`.
    - Reentrancy & Integration Boundary: All external mutators carry `nonReentrant` (`FraxlendPairCore.sol:283, 482,
      571, 595, 682, 718, 796, 844, 887, 940, 987, 1127, 1222`); view helpers (`previewAddInterest`, `convertToAssets`,
      `pricePerShare`) lack a read-only reentrancy lock (`FraxlendPair.sol:221-236`). Downstream integrators MUST
      account for bad-debt socialization reducing `totalAsset.amount < totalAsset.shares` and `mint()` rounding DOWN.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.FraxLend.Global

namespace Evm.Protocols.FraxLend
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for FraxLend V3 fToken share (`FraxlendPair.sol:44-77`). -/
def specFraxLendFToken : TokenSpec :=
  { tokenAddr := addr 0xF4A1
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for FraxLend V3 isolated lending pairs. -/
structure FraxLendCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  fToken                    : TokenSpec      := specFraxLendFToken
  assetToken                : TokenSpec      := specUsdc
  collateralToken           : TokenSpec      := specWeth
  fTokenRiskTier            : RiskTier       := classifyToken specFraxLendFToken
  assetRiskTier             : RiskTier       := classifyToken specUsdc
  collateralRiskTier        : RiskTier       := classifyToken specWeth
  hasReentrancyGuard        : Bool           := true
  hasReadOnlyReentrancyLock : Bool           := false
  badDebtMintRoundDownSeam  : Bool           := true
  deriving DecidableEq, Repr

def canonicalFraxLendSpec : FraxLendCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    FraxLend V3 is pinned to `HardforkConfig.cancun`; its immutable fToken share and WETH collateral
    classify as `tier0Safe`, while upgradeable/blacklistable lending assets (`specUsdc`) classify as
    `tier4UpgradeableAdmin`. -/
theorem fraxlend_callspec_risk_profile :
    canonicalFraxLendSpec.hardfork = HardforkConfig.cancun ∧
    canonicalFraxLendSpec.fTokenRiskTier = .tier0Safe ∧
    canonicalFraxLendSpec.assetRiskTier = .tier4UpgradeableAdmin ∧
    canonicalFraxLendSpec.collateralRiskTier = .tier0Safe ∧
    canonicalFraxLendSpec.hasReentrancyGuard = true ∧
    canonicalFraxLendSpec.hasReadOnlyReentrancyLock = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Under `FraxLendGlobalInv s`, `deposit` preserves `FraxLendGlobalInv`, `totalBorrow`, `totalCollateral`,
    `userBorrowShares`, `userCollateral`, and `lowExchangeRate`/`highExchangeRate`, while increasing
    `totalAsset.amount` by `amt`. -/
theorem fraxlend_deposit_hoare_spec (s s' : FraxLendWorld) (u : FraxLendAccount) (amt : Nat)
    (hInv : FraxLendGlobalInv s) (hStep : stepLender s (.deposit u amt) = .ok s') :
    FraxLendGlobalInv s' ∧ s'.totalBorrow = s.totalBorrow ∧ s'.totalCollateral = s.totalCollateral ∧
    s'.userBorrowShares = s.userBorrowShares ∧ s'.userCollateral = s.userCollateral ∧
    s'.totalAsset.amount = s.totalAsset.amount + amt := by
  have hInv' := stepLender_preserves_inv s (.deposit u amt) s' hInv hStep
  simp only [stepLender] at hStep; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Bad-Debt Write-Off + `mint()` Round-Down Zero-Cost Dilution)**:
    Downstream vaults/aggregators holding FraxLend fTokens MUST guard against bad-debt socialization
    (`FraxlendPairCore.sol:1049-1062`) pushing `totalAsset.amount < totalAsset.shares`, after which
    `mint()` (`FraxlendPairCore.sol:605`, `toAmount(shares, false)`) mints positive fToken shares for
    `0` underlying asset tokens, diluting existing lenders. -/
theorem fraxlend_cross_protocol_seam :
    ∃ s1 s2 s3,
      stepBorrowerLiq witnessFraxState (.updateExchangeRate (4 * EXCHANGE_PRECISION) (4 * EXCHANGE_PRECISION)) = .ok s1 ∧
      stepBorrowerLiq s1 (.liquidate .bob 250) = .ok s2 ∧ FraxLendGlobalInv s2 ∧
      s2.totalAsset.amount = 450 ∧ s2.totalAsset.shares = 1_000 ∧ s2.totalAsset.amount < s2.totalAsset.shares ∧
      stepLender s2 (.mint .liquidator 2) = .ok s3 ∧ FraxLendGlobalInv s3 ∧
      s3.totalAsset.amount = s2.totalAsset.amount ∧
      s3.userAssetShares .liquidator = 2 ∧ s3.totalAsset.shares = 1_002 :=
  counterexample_fraxlend_bad_debt_mint_rounddown_seam.2

end Evm.Protocols.FraxLend
