/-
  Evm/Protocols/Alchemix/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Alchemix V2 (`AlchemistV2.sol`, #79)
  Exports `AlchemixCallSpec` (pinned to `HardforkConfig.cancun`) and `alchemix_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - `AlchemistV2.sol:27,559-890`: `Initializable` + `Mutex` (`lock`) reentrancy guard on external mutators.
    - `AlchemistV2.sol:396-409`: admin/sentinel pausable via `setYieldTokenEnabled`/`setUnderlyingTokenEnabled`.
    - `AlchemistV2.sol:509-518,648,821,1100-1106,1134,1262-1271`: `_checkLoss` reverts with `LossExceeded`
      blocking `deposit`/`withdrawUnderlying`/`liquidate` on yield-token loss until admin calls `snap`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Alchemix.Global

namespace Evm.Protocols.Alchemix
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Alchemix V2 `alUSD` / `alETH` synthetic debt token (`AlchemicTokenV2.sol`). -/
def specAlchemixAlAsset : TokenSpec :=
  { tokenAddr := addr 0xA1C2
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Alchemix V2 (`AlchemistV2.sol`). -/
structure AlchemixCallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  debtTokenSpec               : TokenSpec      := specAlchemixAlAsset
  debtTokenRiskTier           : RiskTier       := classifyToken specAlchemixAlAsset
  requiredYieldTokenTier      : RiskTier       := .tier0Safe -- Solvency requires `isSafeErc20` yield token
  isUpgradeable               : Bool           := true       -- `Initializable` upgradeable proxy (`AlchemistV2.sol:27`)
  pausable                    : Bool           := true       -- Admin/sentinel `setYieldTokenEnabled(false)` (`404-409`)
  hasReentrancyGuard          : Bool           := true       -- `Mutex` (`lock` modifier) on all mutators (`27,559-918`)
  blocksOpsOnYieldLoss        : Bool           := true       -- `_checkLoss` reverts `LossExceeded` until `snap` (`648,1134`)
  preservesSolvency           : ∀ (init : AlchemixWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepVault stepHarvestLiq) s → GlobalInv s
  frameVaultPreservesConfig   : ∀ s a s', stepVault s a = .ok s' →
    s'.minCollateralizationBps = s.minCollateralizationBps ∧
    s'.maxLossBps = s.maxLossBps ∧ s'.paused = s.paused ∧ s'.token = s.token
  frameHarvestPreservesConfig : ∀ s a s', stepHarvestLiq s a = .ok s' →
    s'.minCollateralizationBps = s.minCollateralizationBps ∧
    s'.maxLossBps = s.maxLossBps ∧ s'.paused = s.paused ∧ s'.token = s.token

private theorem alchemix_frame_vault_config (s : AlchemixWorld) (a : VaultAction) (s' : AlchemixWorld)
    (hStep : stepVault s a = .ok s') :
    s'.minCollateralizationBps = s.minCollateralizationBps ∧
    s'.maxLossBps = s.maxLossBps ∧ s'.paused = s.paused ∧ s'.token = s.token := by
  cases a <;> (simp only [stepVault] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem alchemix_frame_harvest_config (s : AlchemixWorld) (a : HarvestLiqAction) (s' : AlchemixWorld)
    (hStep : stepHarvestLiq s a = .ok s') :
    s'.minCollateralizationBps = s.minCollateralizationBps ∧
    s'.maxLossBps = s.maxLossBps ∧ s'.paused = s.paused ∧ s'.token = s.token := by
  cases a <;> (simp only [stepHarvestLiq] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩)

/-- Canonical verified `AlchemixCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop85`. -/
def canonicalAlchemixCallSpec : AlchemixCallSpec where
  preservesSolvency           := alchemix_solvency_inductive
  frameVaultPreservesConfig   := alchemix_frame_vault_config
  frameHarvestPreservesConfig := alchemix_frame_harvest_config

/-- Hardfork (`Cancun`) & security-boundary classification for Alchemix V2 (`AlchemistV2.sol`). -/
theorem alchemix_risk_classification :
    canonicalAlchemixCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAlchemixCallSpec.hardfork ∧
    canonicalAlchemixCallSpec.debtTokenRiskTier = .tier0Safe ∧
    canonicalAlchemixCallSpec.requiredYieldTokenTier = .tier0Safe ∧
    canonicalAlchemixCallSpec.isUpgradeable = true ∧
    canonicalAlchemixCallSpec.pausable = true ∧
    canonicalAlchemixCallSpec.hasReentrancyGuard = true ∧
    canonicalAlchemixCallSpec.blocksOpsOnYieldLoss = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop85`:
    underlying yield-token loss (`actualValue < expectedValue`, `lossBps > maxLossBps`) triggers
    Alchemix V2's `LossExceeded` revert blocking `deposit` and `withdrawUnderlying`. -/
theorem alchemix_cross_protocol_seam :
    ∃ (s₀ s1 s2 : AlchemixWorld) (alice bob : Address),
      GlobalInv s₀ ∧ GlobalInv s2 ∧
      stepVault s₀ (.deposit alice 10000) = .ok s1 ∧
      stepHarvestLiq s1 (.yieldLossShock 9500) = .ok s2 ∧
      Reachable (compose2 (· = s₀) stepVault stepHarvestLiq) s2 ∧
      convertYieldToUnderlying s2.activeBalance s2.pricePerYieldBps < s2.expectedValue ∧
      lossBps (convertYieldToUnderlying s2.activeBalance s2.pricePerYieldBps) s2.expectedValue > s2.maxLossBps ∧
      stepVault s2 (.deposit bob 1000) = .error (.Revert "LossExceeded") ∧
      stepVault s2 (.withdrawUnderlying alice 1000) = .error (.Revert "LossExceeded") :=
  counterexample_alchemix_yield_loss_blocks_ops_seam

end Evm.Protocols.Alchemix
