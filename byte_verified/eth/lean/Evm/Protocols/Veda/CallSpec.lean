/-
  Evm/Protocols/Veda/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Veda BoringVault
  Exports `VedaCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`/home/pgi/trading/audits/evm-next20/veda/src/`):
    - `BoringVault.sol`: `manage` arbitrary calls (L43-65), `BeforeTransferHook` (L23, L113-132).
    - `TellerWithMultiAssetSupport.sol`: `ReentrancyGuard` on `deposit`/`bulkDeposit` (L378, L432),
      `shareLockPeriod` (L69, L323, L504), transfer deny lists (L89-99, L320-322).
    - `AccountantWithRateProviders.sol`: admin-pushed `exchangeRate` with auto-pause bounds (L281-302, L452-471).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Veda.Global

namespace Evm.Protocols.Veda
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def VEDA_BORING_VAULT_ADDR : Address := addr 0xB071

/-- Source-verified `TokenSpec` for Veda `BoringVault` shares:
    mutable `BeforeTransferHook` + deny-list blacklist + admin-updated exchange rate (`tier4UpgradeableAdmin`). -/
def vedaShareTokenSpec : TokenSpec :=
  { tokenAddr := VEDA_BORING_VAULT_ADDR, decimals := 18,
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := true,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Veda BoringVault. -/
structure VedaCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  shareTokenSpec        : TokenSpec      := vedaShareTokenSpec
  shareRiskTier         : RiskTier       := classifyToken vedaShareTokenSpec
  underlyingAsset       : TokenSpec      := specUsdc
  hasReentrancyGuard    : Bool           := true  -- `TellerWithMultiAssetSupport` `nonReentrant` (L378, L432)
  hasBeforeTransferHook : Bool           := true  -- `BoringVault.sol:23, 120-132` (share lock + deny lists)
  hasAutoPauseOracle    : Bool           := true  -- `AccountantWithRateProviders.sol:289-292, 468-470`
  hasArbitraryManager   : Bool           := true  -- `BoringVault.manage` (L43-65) off-vault allocation
  preservesGlobalInv    : ∀ s a s', GlobalInv s → vedaSystem.step s a = .ok s' → GlobalInv s'
  frameAssetAndOneShare : ∀ s a s', vedaSystem.step s a = .ok s' → s'.asset = s.asset ∧ s'.oneShare = s.oneShare

private theorem veda_frame_asset_and_oneShare (s : VedaWorld)
    (a : Action2 TellerAction AccountantManagerAction) (s' : VedaWorld)
    (hStep : vedaSystem.step s a = .ok s') : s'.asset = s.asset ∧ s'.oneShare = s.oneShare := by
  cases a with
  | a x =>
    cases x <;> simp only [vedaSystem, compose2, stepTeller] at hStep
    all_goals repeat (split at hStep; · contradiction)
    all_goals first
      | (split at hStep <;> (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩))
      | (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)
  | b x =>
    cases x <;> simp only [vedaSystem, compose2, stepAccountantManager] at hStep
    all_goals repeat (split at hStep; · contradiction)
    all_goals (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

/-- Canonical verified `VedaCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def canonicalVedaCallSpec : VedaCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepTeller_preserves s x s' hInv hStep
    | b x => exact stepAccountantManager_preserves s x s' hInv hStep
  frameAssetAndOneShare := veda_frame_asset_and_oneShare

/-- Risk & hardfork classification (`Cancun`, `tier4UpgradeableAdmin`, `¬ isSafeErc20`). -/
theorem veda_risk_classification :
    canonicalVedaCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalVedaCallSpec.hardfork ∧
    canonicalVedaCallSpec.shareRiskTier = .tier4UpgradeableAdmin ∧
    ¬ isSafeErc20 canonicalVedaCallSpec.shareTokenSpec :=
  ⟨rfl, rfl, rfl, fun ⟨_, _, hcb, _⟩ => Bool.noConfusion hcb⟩

/-- Cross-protocol Law III liveness boundary: share lock, off-vault allocation illiquidity,
    and Accountant exchange-rate auto-pause halting all `deposit` and `bulkWithdraw` calls. -/
theorem veda_cross_protocol_seams :
    ∃ (s1 s2 s3 : VedaWorld) (alice bob : Address),
      Reachable vedaSystem s1 ∧ Reachable vedaSystem s2 ∧ Reachable vedaSystem s3 ∧
      stepTeller s1 (.transfer alice bob 1000 100) = .error (.Revert "TellerWithMultiAssetSupport__SharesAreLocked") ∧
      stepTeller s2 (.bulkWithdraw alice 1000 0) = .error (.Revert "INSUFFICIENT_VAULT_BALANCE") ∧
      s3.paused = true ∧
      stepTeller s3 (.deposit bob 1000 0 200) = .error (.Revert "AccountantWithRateProviders__Paused") ∧
      stepTeller s3 (.bulkWithdraw alice 100 0) = .error (.Revert "AccountantWithRateProviders__Paused") := by
  rcases counterexample_veda_rate_pause_and_lock_liveness with
    ⟨s1, s2, s3, alice, bob, hr1, hr2, hr3, hLk, _, hBal, hP, hDep, hWd⟩
  exact ⟨s1, s2, s3, alice, bob, hr1, hr2, hr3, hLk, hBal, hP, hDep, hWd⟩

end Evm.Protocols.Veda
