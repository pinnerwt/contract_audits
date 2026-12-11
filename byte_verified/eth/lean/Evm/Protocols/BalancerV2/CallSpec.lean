/-
  Evm/Protocols/BalancerV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Balancer V2 (`Vault.sol`)
  Exports `BalancerV2CallSpec` (`HardforkConfig.cancun`), `balancer_v2_callspec_risk_profile`, and
  `balancer_v2_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`:
    - Immutable singleton `Vault` (`Vault.sol:60`, `pragma solidity ^0.7.0`) and `BalancerPoolToken` BPT (`tier0Safe`).
    - `nonReentrant` (`BAL#400`) protects mutators (`Swaps.sol:67, 120`, `PoolBalances.sol:114`, `FlashLoans.sol:43`,
      `UserBalance.sol:60`, `AssetManagers.sol:44`), while `getPoolTokens` (`PoolTokens.sol:86`) and
      `ComposableStablePool.getRate` (`L1058`) are unguarded `view`s exposed to read-only reentrancy unless
      callers invoke `VaultReentrancyLib.ensureNotInVaultContext` (`VaultReentrancyLib.sol:37-83`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.BalancerV2.Global

namespace Evm.Protocols.BalancerV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for immutable Balancer V2 BPT (`BalancerPoolToken.sol`, `BasePool.sol`). -/
def specBalancerV2Bpt : TokenSpec :=
  { tokenAddr := addr 0xBA12
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Balancer V2 (`Vault.sol`, `PoolBalances.sol`). -/
structure BalancerV2CallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  bptToken                     : TokenSpec      := specBalancerV2Bpt
  bptRiskTier                  : RiskTier       := classifyToken specBalancerV2Bpt
  mutatorsNonReentrant         : Bool           := true   -- `ReentrancyGuard` (`BAL#400`) on all Vault mutators
  viewGetRateNonReentrant      : Bool           := false  -- `getPoolTokens`/`getRate` omit `ensureNotInVaultContext`
  exitPoolEthCallbackStaleCash : Bool           := true   -- `_sendAsset` (`L109`) precedes `_set*PoolBalances` (`L164-172`)
  supportsFeeOnTransfer        : Bool           := false  -- `_receiveAsset` (`L77`) omits balance-diff check
  flashLoanBalanceCheck        : Bool           := true   -- `postLoanBalance >= preLoanBalance + fee` (`FlashLoans.sol:74-81`)
  deriving DecidableEq, Repr

def canonicalBalancerV2Spec : BalancerV2CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; Balancer V2 BPT is immutable (`tier0Safe`), mutators are `nonReentrant`,
    while unguarded `getRate()` / `getPoolTokens()` views are exposed to read-only reentrancy during `exitPool`. -/
theorem balancer_v2_callspec_risk_profile :
    canonicalBalancerV2Spec.hardfork = HardforkConfig.cancun ∧
    canonicalBalancerV2Spec.bptToken.flags.isRebasing = false ∧
    canonicalBalancerV2Spec.bptToken.flags.isUpgradeable = false ∧
    canonicalBalancerV2Spec.bptRiskTier = .tier0Safe ∧
    canonicalBalancerV2Spec.mutatorsNonReentrant = true ∧
    canonicalBalancerV2Spec.viewGetRateNonReentrant = false ∧
    canonicalBalancerV2Spec.exitPoolEthCallbackStaleCash = true ∧
    canonicalBalancerV2Spec.supportsFeeOnTransfer = false ∧
    canonicalBalancerV2Spec.flashLoanBalanceCheck = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `exitPool1Finalize`)**:
    Finalizing `exitPool` preserves `BalancerV2GlobalInv`, clears `reentrancyLocked` and `pendingExitCash`,
    and restores strict singleton-Vault solvency (`vaultBal ≥ sumPoolCash + sumUserInternal`). -/
theorem balancer_v2_exit_finalize_hoare_spec (s s' : BalancerV2World)
    (hInv : BalancerV2GlobalInv s) (hStep : stepPoolLifecycle s .exitPool1Finalize = .ok s') :
    BalancerV2GlobalInv s' ∧ s'.reentrancyLocked = false ∧ s'.pendingExitCash = 0 ∧
    s'.vaultBal ≥ sumPoolCash s' + sumUserInternal s' ∧
    s'.vaultBal = s.vaultBal ∧ s'.pool1Managed = s.pool1Managed ∧ s'.pool2Cash = s.pool2Cash ∧
    s'.pool1BptSupply = s.pool1BptSupply ∧ s'.aliceInternal = s.aliceInternal ∧
    s'.bobInternal = s.bobInternal ∧ s'.token = s.token := by
  have hInv' := stepPoolLifecycle_preserves_inv s .exitPool1Finalize s' hInv hStep
  simp only [stepPoolLifecycle] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  rcases hInv' with ⟨hFee, hReb, hPendLe, hLockZero, hBal⟩
  exact ⟨⟨hFee, hReb, hPendLe, hLockZero, hBal⟩, rfl, rfl, by dsimp [sumPoolCash, sumUserInternal] at *; omega,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop145`)**:
    Read-only reentrancy during `exitPool` ETH callback inflates `getRate()` 2x while `nonReentrant` (`BAL#400`)
    is held, and FoT token deposit breaks singleton-Vault balance conservation (`vaultBal < sumPoolCash + sumUserInternal`). -/
theorem balancer_v2_cross_protocol_seam :
    ∃ sMid sFinal sFoT,
      BalancerV2GlobalInv witnessBalancerV2State ∧ getRate witnessBalancerV2State = WAD ∧
      stepPoolLifecycle witnessBalancerV2State (.exitPool1StartEthCallback 500 500) = .ok sMid ∧
      sMid.reentrancyLocked = true ∧
      stepVaultSwapFlash sMid (.swapPool1ToPool2 10) = .error (.Revert "BAL#400") ∧
      getRate sMid = 2 * WAD ∧ getRate sMid > getRate witnessBalancerV2State ∧
      sMid.vaultBal < sumPoolCash sMid + sumUserInternal sMid ∧
      stepPoolLifecycle sMid .exitPool1Finalize = .ok sFinal ∧ sFinal.reentrancyLocked = false ∧
      getRate sFinal = WAD ∧ sFinal.vaultBal ≥ sumPoolCash sFinal + sumUserInternal sFinal ∧
      stepVaultSwapFlash witnessFoTBalancerV2State (.manageUserDeposit true 100) = .ok sFoT ∧
      sFoT.vaultBal < sumPoolCash sFoT + sumUserInternal sFoT :=
  counterexample_balancer_v2_readonly_reentrancy_and_fot_seam

end Evm.Protocols.BalancerV2
