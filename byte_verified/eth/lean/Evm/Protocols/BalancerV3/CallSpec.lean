/-
  Evm/Protocols/BalancerV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Balancer V3 (`Vault.sol`)

  Exports `BalancerV3CallSpec` (pinned to `HardforkConfig.cancun` — EIP-1153 `TLOAD`/`TSTORE` required!)
  and `balancerv3_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (`enableTransientStore = true`, `Vault.sol:3, 96-130`).
    - Token Risk (`TokenRiskProfile`): immutable `_vaultExtension` (`Vault.sol:58`) & BPT (`tier0Safe`),
      while rebasing pool tokens (`specStEth`, `tier4UpgradeableAdmin`) suffer 1-wei short-delivery in `settle`.
    - Reentrancy Boundary: `settle`/`sendTo`/`_swap` are `nonReentrant` (`ReentrancyGuardTransient`),
      whereas mid-unlock (`unlocked = true`) `poolBal` may exceed `vaultBal` until `settle` zeros deltas.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.BalancerV3.Global

namespace Evm.Protocols.BalancerV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for immutable Balancer V3 BPT (`ERC20MultiToken`, `VaultCommon.sol:36`, `Vault.sol:58`). -/
def specBalancerV3Bpt : TokenSpec :=
  { tokenAddr := addr 0xBA13
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Balancer V3 (`Vault.sol`). -/
structure BalancerV3CallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun  -- EIP-1153 `TLOAD`/`TSTORE` required
  requiresEip1153         : Bool           := HardforkConfig.cancun.enableTransientStore
  bptToken                : TokenSpec      := specBalancerV3Bpt
  bptRiskTier             : RiskTier       := classifyToken specBalancerV3Bpt
  settleNonReentrant      : Bool           := true   -- `ReentrancyGuardTransient` (`Vault.sol:138, 158`)
  enforcesZeroDeltaOnExit : Bool           := true   -- `_nonZeroDeltaCount().tload() != 0` reverts (`Vault.sol:107-109`)
  supportsRebasingSettle  : Bool           := false  -- 1-wei short-delivery leaves `delta != 0` (`BalanceNotSettled`)
  midUnlockViewUnbalanced : Bool           := true   -- Mid-unlock `poolBal` may exceed `vaultBal` until `settle`
  deriving DecidableEq, Repr

def canonicalBalancerV3Spec : BalancerV3CallSpec := {}

/-- **Spec Theorem 1 (Hardfork, EIP-1153 & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun` with `enableTransientStore = true`; BPT is `tier0Safe`. -/
theorem balancerv3_callspec_risk_profile :
    canonicalBalancerV3Spec.hardfork = HardforkConfig.cancun ∧
    canonicalBalancerV3Spec.hardfork.enableTransientStore = true ∧
    canonicalBalancerV3Spec.requiresEip1153 = true ∧
    canonicalBalancerV3Spec.bptRiskTier = .tier0Safe ∧
    canonicalBalancerV3Spec.settleNonReentrant = true ∧
    canonicalBalancerV3Spec.enforcesZeroDeltaOnExit = true ∧
    canonicalBalancerV3Spec.supportsRebasingSettle = false ∧
    canonicalBalancerV3Spec.midUnlockViewUnbalanced = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `exitUnlock`)**:
    Exiting `unlock` preserves `BalancerV3GlobalInv`, locks the Vault (`unlocked = false`),
    zeros both transient deltas, and establishes strict Vault solvency (`vaultBal ≥ poolBal`). -/
theorem balancerv3_exit_unlock_hoare_spec (s s' : BalancerV3World)
    (hInv : BalancerV3GlobalInv s)
    (hStep : stepUnlockSession s .exitUnlock = .ok s') :
    BalancerV3GlobalInv s' ∧ s'.unlocked = false ∧
    s'.delta0 = 0 ∧ s'.delta1 = 0 ∧
    s'.vaultBal0 ≥ s'.poolBal0 ∧ s'.vaultBal1 ≥ s'.poolBal1 ∧
    s'.token0 = s.token0 ∧ s'.token1 = s.token1 := by
  have hInv' := stepUnlockSession_preserves_inv s .exitUnlock s' hInv hStep
  simp only [stepUnlockSession] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  rcases hInv' with ⟨h0, h1, hLock⟩
  have ⟨hd0, hd1⟩ := hLock rfl
  exact ⟨⟨h0, h1, hLock⟩, rfl, hd0, hd1, by omega, by omega, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    Unsettled transient delta reverts `BalanceNotSettled`, mid-unlock `vaultBal0 < poolBal0`
    exposes unguarded external views, and rebasing `stETH` short-delivery blocks `exitUnlock`. -/
theorem balancerv3_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      BalancerV3GlobalInv rebasingBalancerVault ∧
      stepUnlockSession rebasingBalancerVault .enterUnlock = .ok s1 ∧
      stepUnlockSession s1 (.swap0To1 100 90) = .ok s2 ∧
      s2.unlocked = true ∧ s2.vaultBal0 < s2.poolBal0 ∧
      stepUnlockSession s2 .exitUnlock = .error (.Revert "BalanceNotSettled") ∧
      stepUnlockSession s2 (.sendTo1 90) = .ok s3 ∧
      stepUnlockSession s3 (.settle0 100 100) = .ok s4 ∧
      s4.delta0 = 1 ∧ s4.vaultBal0 < s4.poolBal0 ∧
      stepUnlockSession s4 .exitUnlock = .error (.Revert "BalanceNotSettled") :=
  counterexample_balancerv3_transient_delta_and_rebasing_seam

end Evm.Protocols.BalancerV3
