/-
  Evm/Protocols/EulerEvc/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Euler EVC
  Exports `EulerEvcCallSpec`, `euler_evc_callspec_risk_profile`, and `euler_evc_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop165`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet immutable EVC singleton).
    - Token Risk (`TokenRiskProfile`): EVC is non-upgradeable (`EthereumVaultConnector.sol:18`),
      connecting immutable vault shares (`tier0Safe`) and arbitrary ERC-20s (e.g., `specUsdc`
      `tier4UpgradeableAdmin`).
    - Reentrancy Boundary: `nonReentrantChecks` (`L151-192`) blocks check-phase reentrancy,
      but integrators MUST guard `areChecksDeferred()` (`L223-225`) against mid-batch insolvency
      and audit controller calls to `forgiveAccountStatusCheck` (`L705-713`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.EulerEvc.Global

namespace Evm.Protocols.EulerEvc
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for an immutable EVC-connected vault share (e.g., EVK WETH vault). -/
def specEvcVaultShare : TokenSpec :=
  { tokenAddr := addr 0xE7C0
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Euler Ethereum Vault Connector (EVC). -/
structure EulerEvcCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  vaultShareToken              : TokenSpec      := specEvcVaultShare
  collateralToken              : TokenSpec      := specUsdc
  vaultShareRiskTier           : RiskTier       := classifyToken specEvcVaultShare
  collateralRiskTier           : RiskTier       := classifyToken specUsdc
  hasChecksReentrancyGuard     : Bool           := true -- `nonReentrantChecks` (`L151-192`)
  enforcesSingleController     : Bool           := true -- `checkAccountStatusInternal` (`L942`)
  deferredChecksInsolvencySeam : Bool           := true -- mid-`batch` + `forgiveAccountStatusCheck` (`L600-713`)
  deriving DecidableEq, Repr

def canonicalEulerEvcSpec : EulerEvcCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; immutable EVC vault shares classify as `tier0Safe`
    while connected `specUsdc` collateral classifies as `tier4UpgradeableAdmin`. -/
theorem euler_evc_callspec_risk_profile :
    canonicalEulerEvcSpec.hardfork = HardforkConfig.cancun ∧
    canonicalEulerEvcSpec.vaultShareRiskTier = .tier0Safe ∧
    canonicalEulerEvcSpec.collateralRiskTier = .tier4UpgradeableAdmin ∧
    canonicalEulerEvcSpec.hasChecksReentrancyGuard = true ∧
    canonicalEulerEvcSpec.enforcesSingleController = true ∧
    canonicalEulerEvcSpec.deferredChecksInsolvencySeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `disableController`)**:
    Under `EvcGlobalInv s`, `disableController v acc` preserves `EvcGlobalInv`, leaves
    `collaterals`, `lockdownMode`, and `operatorBitField` untouched, and removes `v` from
    `controllers acc`. -/
theorem euler_evc_disable_controller_hoare_spec (s s' : EvcWorld) (v : EvcVault) (acc : EvcAccount)
    (hInv : EvcGlobalInv s) (hStep : stepAccount s (.disableController v acc) = .ok s') :
    EvcGlobalInv s' ∧
    s'.collaterals = s.collaterals ∧ s'.lockdownMode = s.lockdownMode ∧
    s'.operatorBitField = s.operatorBitField ∧
    s'.controllers acc = setRemove v (s.controllers acc) := by
  have hInv' := stepAccount_preserves_inv s (.disableController v acc) s' hInv hStep
  simp only [stepAccount] at hStep
  cases hc : (s.checksInProgress || s.controlCollateralInProgress)
  · simp [hc, applyAccountCheck] at hStep
    cases hd : s.checksDeferred
    · simp [hd] at hStep
      split at hStep; · cases hStep
      · split at hStep; · cases hStep
        · injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl, by simp [updAcc]⟩
    · simp [hd] at hStep; subst hStep; exact ⟨hInv', rfl, rfl, rfl, by simp [updAcc]⟩
  · simp [hc] at hStep

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    Mid-`batch` temporary insolvency + `forgiveAccountStatusCheck` bypassing `endBatch` solvency check. -/
theorem euler_evc_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      EvcGlobalInv witnessEvcState ∧
      stepExec witnessEvcState .beginBatch = .ok s1 ∧ EvcGlobalInv s1 ∧
      stepExec s1 (.borrowInBatch (.owner .alice) aliceSub0 .vaultA) = .ok s2 ∧ EvcGlobalInv s2 ∧
      s2.checksDeferred = true ∧ s2.accountSolvent aliceSub0 = false ∧
      stepExec s2 .endBatch = .error (.Revert "EVC_AccountStatusCheckFailed") ∧
      stepExec s2 (.forgiveAccountCheck .vaultA aliceSub0) = .ok s3 ∧ EvcGlobalInv s3 ∧
      stepExec s3 .endBatch = .ok s4 ∧ EvcGlobalInv s4 ∧
      s4.checksDeferred = false ∧ s4.accountSolvent aliceSub0 = false :=
  counterexample_evc_forgive_insolvency_and_midbatch_seam

end Evm.Protocols.EulerEvc
