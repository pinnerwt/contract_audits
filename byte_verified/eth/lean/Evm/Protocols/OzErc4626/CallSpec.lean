/-
  Evm/Protocols/OzErc4626/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for OpenZeppelin ERC-4626 (`ERC4626.sol`)

  Exports `OzErc4626CallSpec` (pinned to `HardforkConfig.cancun`) and `oz_erc4626_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop125`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (OpenZeppelin Contracts v5.7.0, Solidity `^0.8.31`).
    - Token Risk (`TokenRiskProfile`): base `ERC4626` vault share inherits immutable standard `ERC20`
      (`feeBps := 0`, `isRebasing := false`, `hasCallbackHook := false`, `hasBlacklist := false`,
      `isUpgradeable := false`), classified `tier0Safe`.
    - Reentrancy Boundary: no `nonReentrant` lock; relies on transfer/mint/burn ordering (`L262-263, L288-289`)
      and assumes underlying asset has no malicious ERC-777 hooks (`L255-260, L282-287`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OzErc4626.Global

namespace Evm.Protocols.OzErc4626
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for base OpenZeppelin `ERC4626` share token (`ERC4626.sol:76`). -/
def specOzErc4626Vault : TokenSpec :=
  { tokenAddr := addr 0x4626
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for OpenZeppelin `ERC4626.sol`. -/
structure OzErc4626CallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  vaultToken            : TokenSpec      := specOzErc4626Vault
  vaultRiskTier         : RiskTier       := classifyToken specOzErc4626Vault
  hasReentrancyGuard    : Bool           := false -- Relies on CEI ordering (`L262-263, L288-289`)
  defaultDecimalsOffset : Nat            := 0     -- `_decimalsOffset() returns (0)` (`L324-326`)
  usesVirtualOffset     : Bool           := true  -- `+ 10 ** _decimalsOffset()` & `+ 1` (`L241, 248`)
  payableDepositDefault : Bool           := false -- `_enablePayableDeposit() returns (false)` (`L313-315`)
  deriving DecidableEq, Repr

def canonicalOzErc4626Spec : OzErc4626CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; base `ERC4626` share is `tier0Safe` (`isSafeErc20` + immutable),
    with default `_decimalsOffset() = 0` and CEI-only reentrancy boundary. -/
theorem oz_erc4626_callspec_risk_profile :
    canonicalOzErc4626Spec.hardfork = HardforkConfig.cancun ∧
    canonicalOzErc4626Spec.vaultRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalOzErc4626Spec.vaultToken ∧
    canonicalOzErc4626Spec.vaultToken.flags.isUpgradeable = false ∧
    canonicalOzErc4626Spec.hasReentrancyGuard = false ∧
    canonicalOzErc4626Spec.defaultDecimalsOffset = 0 ∧
    canonicalOzErc4626Spec.usesVirtualOffset = true :=
  ⟨rfl, rfl, tier0_implies_safe_and_immutable specOzErc4626Vault rfl |>.1, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Under `OzErc4626GlobalInv`, `deposit` preserves `OzErc4626GlobalInv`, `decimalsOffsetPow`,
    and `asset`, increases `totalAssets` by exact `assets`, and mints `previewDeposit s assets`. -/
theorem oz_erc4626_deposit_hoare_spec (s s' : Erc4626World) (caller : VaultAccount) (assets : Nat)
    (hInv : OzErc4626GlobalInv s)
    (hStep : stepDepositWithdraw s (.deposit caller assets) = .ok s') :
    OzErc4626GlobalInv s' ∧
    s'.decimalsOffsetPow = s.decimalsOffsetPow ∧
    s'.asset = s.asset ∧
    s'.totalAssets = s.totalAssets + assets ∧
    s'.totalSupply = s.totalSupply + previewDeposit s assets := by
  have hInv' := stepDepositWithdraw_preserves_inv s (.deposit caller assets) s' hInv hStep
  have hDel := safeErc20_exact_delivery s.asset assets hInv.1
  simp only [stepDepositWithdraw] at hStep
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, by simp [hDel], rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop125`)**:
    Default `_decimalsOffset() = 0` (`10^0 = 1`) allows a `2 * victimDeposit` direct donation to
    round victim to `0` shares, whereas `offset = 6` (`10^6`) yields `999_000 > 0` shares and
    bounds attacker redemption strictly below donation cost. -/
theorem oz_erc4626_cross_protocol_seam :
    ∃ s1 s2 s3 t1 t2 t3,
      stepDepositWithdraw witnessVaultOffset0 (.deposit .attacker 1) = .ok s1 ∧
      stepDonate s1 (.directTransfer (2 * 1000)) = .ok s2 ∧
      stepDepositWithdraw s2 (.deposit .alice 1000) = .ok s3 ∧
      s3.userShares .alice = 0 ∧ s3.totalAssets = 3001 ∧
      stepDepositWithdraw witnessVaultOffset6 (.deposit .attacker 1) = .ok t1 ∧
      stepDonate t1 (.directTransfer (2 * 1000)) = .ok t2 ∧
      stepDepositWithdraw t2 (.deposit .alice 1000) = .ok t3 ∧
      t3.userShares .alice = 999_000 ∧ t3.userShares .alice > 0 ∧
      previewRedeem t3 (t3.userShares .attacker) < 2 * 1000 + 1 :=
  counterexample_oz_erc4626_offset0_donation_seam

end Evm.Protocols.OzErc4626
