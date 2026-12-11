/-
  Evm/Protocols/Superform/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Superform
  (`SuperformRouter.sol` + `BaseForm.sol` + `forms/ERC4626Form.sol` + `SuperPositions.sol`)
  Exports `SuperformCallSpec` (`HardforkConfig.cancun`) & `superform_cross_protocol_seam`:
    - Token Risk: USDC (`0xA0b8...`) has `hasBlacklist = true, isUpgradeable = true` -> `tier4UpgradeableAdmin`.
    - Dust Guard: `BaseForm.forwardDustToPaymaster` (`BaseForm.sol:252`) blocks sweeping `vault` shares.
    - Contagion Seam: `ERC4626FormImplementation._withdrawAndValidate` (`L429-453`) propagates vault loss/pause.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Superform.Global

namespace Evm.Protocols.Superform
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Superform's underlying ERC-4626 vault asset (USDC). -/
def specSuperformAsset : TokenSpec :=
  { tokenAddr := addr 0xA0b8
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Superform (`SuperformRouter` + `ERC4626Form`). -/
structure SuperformCallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  underlyingAsset             : TokenSpec      := specSuperformAsset
  assetRiskTier               : RiskTier       := classifyToken specSuperformAsset
  oneToOneShareBacking        : Bool           := true  -- `BaseRouterImplementation.sol:687-692, 399-401`
  dustSweepBlocksVaultToken   : Bool           := true  -- `BaseForm.sol:252` (`CANNOT_FORWARD_4646_TOKEN`)
  pauseRoutesToEmergencyQueue : Bool           := true  -- `BaseForm.sol:195-199`
  retain4626EscapeHatch       : Bool           := true  -- `ERC4626FormImplementation.sol:327-331`
  deriving DecidableEq, Repr

def canonicalSuperformSpec : SuperformCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**. -/
theorem superform_callspec_risk_profile :
    canonicalSuperformSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSuperformSpec.underlyingAsset.flags.hasBlacklist = true ∧
    canonicalSuperformSpec.underlyingAsset.flags.isUpgradeable = true ∧
    canonicalSuperformSpec.assetRiskTier = .tier4UpgradeableAdmin ∧
    canonicalSuperformSpec.oneToOneShareBacking = true ∧
    canonicalSuperformSpec.dustSweepBlocksVaultToken = true ∧
    canonicalSuperformSpec.pauseRoutesToEmergencyQueue = true ∧
    canonicalSuperformSpec.retain4626EscapeHatch = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `singleDirectSingleVaultDeposit`)**:
    Under `SuperformGlobalInv s`, a successful direct deposit preserves `SuperformGlobalInv`,
    `paused`, `vaultPaused`, `vaultSharePriceBps`, `maxSlippageBps`, and `asset`, while
    minting SuperPositions 1:1 with the underlying ERC-4626 vault shares received. -/
theorem superform_deposit_hoare_spec (s s' : SuperformWorld)
    (a : SuperformAccount) (amount expectedShares : Nat)
    (hInv : SuperformGlobalInv s)
    (hStep : stepDepositWithdraw s (.directDeposit a amount expectedShares) = .ok s') :
    SuperformGlobalInv s' ∧
    s'.paused = s.paused ∧ s'.vaultPaused = s.vaultPaused ∧
    s'.vaultSharePriceBps = s.vaultSharePriceBps ∧ s'.maxSlippageBps = s.maxSlippageBps ∧
    s'.asset = s.asset ∧
    s'.vaultSharesHeld - s.vaultSharesHeld = s'.superPositionSupply - s.superPositionSupply := by
  have hInv' := stepDepositWithdraw_preserves_inv s (.directDeposit a amount expectedShares) s' hInv hStep
  simp only [stepDepositWithdraw] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, by dsimp only; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    Underlying ERC-4626 vault share-price loss or pause propagates directly to SuperPosition
    redemptions (`VAULT_IMPLEMENTATION_FAILED` / `UnderlyingVaultPaused`). -/
theorem superform_cross_protocol_seam :
    ∃ s1 s2 s3,
      SuperformGlobalInv initSuperformWorld ∧
      stepDepositWithdraw initSuperformWorld (.directDeposit .alice 1000 1000) = .ok s1 ∧
      s1.vaultSharesHeld = 1000 ∧ s1.superPositionSupply = 1000 ∧
      stepUnderlyingVault s1 (.updateVaultSharePrice 8000) = .ok s2 ∧
      stepDepositWithdraw s2 (.directWithdraw .alice 1000 1000) =
        .error (.Revert "VAULT_IMPLEMENTATION_FAILED") ∧
      stepUnderlyingVault s2 (.setVaultPaused true) = .ok s3 ∧
      SuperformGlobalInv s3 ∧
      stepDepositWithdraw s3 (.directWithdraw .alice 1000 800) =
        .error (.Revert "UnderlyingVaultPaused") :=
  counterexample_superform_underlying_vault_contagion_seam

end Evm.Protocols.Superform
