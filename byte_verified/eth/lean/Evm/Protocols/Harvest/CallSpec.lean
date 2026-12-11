/-
  Evm/Protocols/Harvest/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Harvest Finance
  (`Vault.sol` — Yield Aggregator `fToken` Vault)

  Exports `HarvestCallSpec` (pinned to `HardforkConfig.cancun`) and `harvest_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - Pinned hardfork: `HardforkConfig.cancun` (Ethereum mainnet; Solidity `0.5.16`).
    - Token Risk: `fToken` vault proxy (`Vault.sol:17, 355-377`, `IUpgradeSource`, `VaultProxy`)
      is an upgradeable ERC-20 with governance-controlled strategy switching (`setStrategy`,
      `Vault.sol:202-220`) -> `tier4UpgradeableAdmin`.
    - Reentrancy / Read-Only Boundary: `deposit`/`depositFor` use `defense()` (`Vault.sol:34-42`,
      greyList check only, no `nonReentrant`) and mint before `safeTransferFrom` (`L344-346`);
      `withdraw` (`L290-332`) has no `nonReentrant` and burns before reading `getPricePerFullShare`
      (`L294-296`).
    - First-Depositor Inflation Seam: `getPricePerFullShare` (`L148-152`) has zero virtual
      shares/assets and `_deposit` (`L342`) has no `toMint > 0` check, allowing a direct ERC-20
      donation to round a victim's deposit to `0` fToken shares.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Harvest.Global

namespace Evm.Protocols.Harvest
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Harvest Finance `fToken` (`Vault.sol:17, 355-377`). -/
def specFToken : TokenSpec :=
  { tokenAddr := addr 0xf035
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Harvest Finance (`Vault.sol`). -/
structure HarvestCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  fToken                       : TokenSpec      := specFToken
  fTokenRiskTier               : RiskTier       := classifyToken specFToken
  zeroVirtualShares            : Bool           := true  -- `Vault.sol:148-152`
  depositOmitsZeroShareGuard   : Bool           := true  -- `Vault.sol:342-344`
  withdrawBurnsBeforePpsRead   : Bool           := true  -- `Vault.sol:294-296`
  depositUsesGreyListDefense   : Bool           := true  -- `Vault.sol:34-42, 273`
  deriving DecidableEq, Repr

def canonicalHarvestSpec : HarvestCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**. -/
theorem harvest_callspec_risk_profile :
    canonicalHarvestSpec.hardfork = HardforkConfig.cancun ∧
    canonicalHarvestSpec.fToken.flags.isUpgradeable = true ∧
    canonicalHarvestSpec.fTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalHarvestSpec.zeroVirtualShares = true ∧
    canonicalHarvestSpec.depositOmitsZeroShareGuard = true ∧
    canonicalHarvestSpec.withdrawBurnsBeforePpsRead = true ∧
    canonicalHarvestSpec.depositUsesGreyListDefense = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Vault.invest`)**:
    Under `HarvestGlobalInv s`, `stepStrategy s .invest` preserves `HarvestGlobalInv`,
    `totalSupply`, `userShares`, `toInvestNum`, `toInvestDen`, `allowSharePriceDecrease`,
    `asset`, and total underlying assets (`vaultBal + strategyInvested`). -/
theorem harvest_invest_hoare_spec (s s' : HarvestWorld)
    (hInv : HarvestGlobalInv s) (hStep : stepStrategy s .invest = .ok s') :
    HarvestGlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧ s'.userShares = s.userShares ∧
    s'.asset = s.asset ∧ underlyingBalanceWithInvestment s' = underlyingBalanceWithInvestment s := by
  have hInv' := stepStrategy_preserves_inv s .invest s' hInv hStep
  simp only [stepStrategy] at hStep; injection hStep with hEq; subst hEq
  refine ⟨hInv', rfl, rfl, rfl, ?_⟩
  simp only [underlyingBalanceWithInvestment, availableToInvestOut]
  split
  · omega
  · by_cases h : s.strategyInvested ≥ (s.vaultBal + s.strategyInvested) * s.toInvestNum / s.toInvestDen <;>
      simp [h] <;> omega

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    Empty-vault first-depositor donation inflation spikes `getPricePerFullShare` `2001x` and
    rounds `alice`'s `1000`-wei deposit to `0` fToken shares while `HarvestGlobalInv` still holds. -/
theorem harvest_cross_protocol_seam :
    ∃ s1 s2 s3,
      HarvestGlobalInv initEmptyHarvestWorld ∧
      stepUser initEmptyHarvestWorld (.deposit .attacker 1) = .ok s1 ∧
      stepUser s1 (.donate 2000) = .ok s2 ∧
      getPricePerFullShare s2 = 2001 * UNDERLYING_UNIT ∧
      stepUser s2 (.deposit .alice 1000) = .ok s3 ∧
      HarvestGlobalInv s3 ∧
      s3.userShares .alice = 0 ∧
      s3.vaultBal = 3001 ∧
      s3.totalSupply = 1 :=
  counterexample_harvest_first_depositor_inflation_seam

end Evm.Protocols.Harvest
