/-
  Evm/Protocols/Resupply/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Resupply (`ResupplyPair.sol`)
  Exports `ResupplyCallSpec` (pinned to `HardforkConfig.cancun`) and `resupply_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - `ResupplyPairCore.sol:273-314`: `nonReentrant` + `isSolvent` modifier on `borrow`/`removeCollateral`.
    - `ResupplyPairCore.sol:567-589`, `BasicVaultOracle.sol:22-27`: `convertToAssets(1e18)` oracle & `1e36 / price`.
    - `ResupplyPair.sol:432-442`: owner-pausable (`borrowLimit = 0`), immutable pair with `CoreOwnable` config.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Resupply.Global

namespace Evm.Protocols.Resupply
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Resupply `reUSD` debt stablecoin (`Stablecoin.sol`, mint/burn by registry). -/
def specResupplyReUsd : TokenSpec :=
  { tokenAddr := addr 0x5E05
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Resupply (`ResupplyPair.sol` / `ResupplyPairCore.sol`). -/
structure ResupplyCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  debtTokenSpec              : TokenSpec      := specResupplyReUsd
  debtTokenRiskTier          : RiskTier       := classifyToken specResupplyReUsd
  requiredCollateralTier     : RiskTier       := .tier0Safe -- Solvency requires `isSafeErc20` collateral shares
  isUpgradeable              : Bool           := false      -- Immutable `ResupplyPair`, `CoreOwnable` params
  pausable                   : Bool           := true       -- `pause()` sets `borrowLimit = 0` (`ResupplyPair.sol:432`)
  hasReentrancyGuard         : Bool           := true       -- `nonReentrant` on all external mutators (`ResupplyPairCore.sol`)
  vulnerableEmptyVaultOracle : Bool           := true       -- Empty ERC-4626 vault donation inflates `convertToAssets(1e18)`
  preservesSolvency          : ∀ (init : ResupplyWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepBorrow stepLiquidate) s → GlobalInv s
  frameBorrowPreservesConfig : ∀ s a s', stepBorrow s a = .ok s' →
    s'.ltvBps = s.ltvBps ∧ s'.collToken = s.collToken
  frameLiqPreservesVault     : ∀ s a s', stepLiquidate s a = .ok s' →
    s'.collateralVaultAssets = s.collateralVaultAssets ∧
    s'.collateralVaultShares = s.collateralVaultShares ∧
    s'.ltvBps = s.ltvBps ∧ s'.collToken = s.collToken

private theorem resupply_frame_borrow_config (s : ResupplyWorld) (a : BorrowAction) (s' : ResupplyWorld)
    (hStep : stepBorrow s a = .ok s') : s'.ltvBps = s.ltvBps ∧ s'.collToken = s.collToken := by
  cases a <;> (simp only [stepBorrow] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

private theorem resupply_frame_liq_vault (s : ResupplyWorld) (a : LiquidateAction) (s' : ResupplyWorld)
    (hStep : stepLiquidate s a = .ok s') :
    s'.collateralVaultAssets = s.collateralVaultAssets ∧
    s'.collateralVaultShares = s.collateralVaultShares ∧
    s'.ltvBps = s.ltvBps ∧ s'.collToken = s.collToken := by
  cases a <;> (simp only [stepLiquidate] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩)

/-- Canonical verified `ResupplyCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop85`. -/
def canonicalResupplyCallSpec : ResupplyCallSpec where
  preservesSolvency          := resupply_solvency_inductive
  frameBorrowPreservesConfig := resupply_frame_borrow_config
  frameLiqPreservesVault     := resupply_frame_liq_vault

/-- Hardfork (`Cancun`) & security-boundary classification for Resupply (`ResupplyPair.sol`). -/
theorem resupply_risk_classification :
    canonicalResupplyCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalResupplyCallSpec.hardfork ∧
    canonicalResupplyCallSpec.debtTokenRiskTier = .tier0Safe ∧
    canonicalResupplyCallSpec.requiredCollateralTier = .tier0Safe ∧
    canonicalResupplyCallSpec.isUpgradeable = false ∧
    canonicalResupplyCallSpec.pausable = true ∧
    canonicalResupplyCallSpec.hasReentrancyGuard = true ∧
    canonicalResupplyCallSpec.vulnerableEmptyVaultOracle = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop85`:
    empty ERC-4626 collateral vault donation inflates `convertToAssets(1e18)` -> `rawExchangeRate = 0`,
    enabling unbacked `reUSD` minting against 1 wei of collateral shares. -/
theorem resupply_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 : ResupplyWorld) (attacker : Address),
      GlobalInv s₀ ∧ GlobalInv s3 ∧
      stepBorrow s₀ (.addCollateralVault attacker 1) = .ok s1 ∧
      stepBorrow s1 (.donateToVault (2 * EXCHANGE_PRECISION)) = .ok s2 ∧
      rawExchangeRate s2.collateralVaultAssets s2.collateralVaultShares = 0 ∧
      stepBorrow s2 (.borrow attacker (10000000 * EXCHANGE_PRECISION)) = .ok s3 ∧
      Reachable (compose2 (· = s₀) stepBorrow stepLiquidate) s3 ∧
      s3.userCollateral attacker = 1 ∧
      s3.userReusd attacker = 10000000 * EXCHANGE_PRECISION ∧
      s3.userReusd attacker > s3.collateralVaultAssets :=
  counterexample_resupply_empty_vault_rate_inflation_seam

end Evm.Protocols.Resupply
