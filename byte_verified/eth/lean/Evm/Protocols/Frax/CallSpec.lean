/-
  Evm/Protocols/Frax/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Frax (`frxETH`/`sfrxETH`)

  Exports `FraxCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop45`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`): `sfrxETH` (`0xac3E...`) is an immutable,
      non-rebasing ERC-4626 vault (`sfrxETH.sol:40`) with 0 transfer fee, no ERC-777 hook, and no
      blacklist (`tier0Safe`). `frxETH` (`0x5E84...`) has permissioned minters (`ERC20PermitPermissionedMint.sol:45-62`).
    - Reentrancy Boundary: `sfrxETH.depositWithSignature` (`sfrxETH.sol:95`) and `frxETHMinter._submit` /
      `depositEther` (`frxETHMinter.sol:85, 121`) carry `ReentrancyGuard`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Frax.Global

namespace Evm.Protocols.Frax

open Evm.Vm
open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Frax `sfrxETH` (`sfrxETH.sol:40-101`). -/
def specSfrxEth : TokenSpec :=
  { tokenAddr := addr 0xac3E
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Canonical `TokenSpec` for Frax `frxETH` (`frxETH.sol:33-43`). -/
def specFrxEth : TokenSpec :=
  { tokenAddr := addr 0x5E84
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Frax Finance (`frxETH` / `sfrxETH`). -/
structure FraxCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  sfrxEthToken               : TokenSpec      := specSfrxEth
  frxEthToken                : TokenSpec      := specFrxEth
  sfrxEthRiskTier            : RiskTier       := classifyToken specSfrxEth
  hasTransferCallback        : Bool           := false
  reentrancyGuardOnPermit    : Bool           := true
  linearRewardVesting        : Bool           := true
  cycleEndCompressionExposed : Bool           := true
  deriving DecidableEq, Repr

def canonicalFraxSpec : FraxCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `sfrxETH` is immutable, non-rebasing, 0-fee, no hook,
    no blacklist (`tier0Safe`). -/
theorem frax_callspec_risk_profile :
    canonicalFraxSpec.hardfork = HardforkConfig.cancun ∧
    canonicalFraxSpec.sfrxEthToken.flags.isRebasing = false ∧
    canonicalFraxSpec.sfrxEthToken.flags.hasCallbackHook = false ∧
    canonicalFraxSpec.sfrxEthToken.flags.hasBlacklist = false ∧
    canonicalFraxSpec.sfrxEthToken.flags.isUpgradeable = false ∧
    canonicalFraxSpec.sfrxEthRiskTier = .tier0Safe :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `sfrxETH.transfer`)**:
    Preserves `FraxGlobalInv`, `actualFrxEthBal`, `totalShares`, and `totalAssets`. -/
theorem frax_transfer_hoare_spec (s s' : FraxWorld) (sender recipient : FraxAccount) (shares : Nat)
    (hInv : FraxGlobalInv s)
    (hStep : stepUser s (.transfer sender recipient shares) = .ok s') :
    FraxGlobalInv s' ∧ s'.actualFrxEthBal = s.actualFrxEthBal ∧
    s'.totalShares = s.totalShares ∧ totalAssets s' = totalAssets s := by
  have hInv' := stepUser_preserves_inv s (.transfer sender recipient shares) s' hInv hStep
  simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Cycle-End Compression & ERC-4626 Inflation)**:
    Downstream protocols integrating `sfrxETH` or `xERC4626` vaults MUST seed dead shares
    and account for delayed `syncRewards()` compressing the vesting window down to `1` second. -/
theorem frax_cross_protocol_seam :
    ∃ s1 s2 s3,
      stepRewards witnessFraxState (.donateRewards ONE_ETH) = .ok s1 ∧
      stepRewards s1 .syncRewards = .ok s2 ∧
      s2.rewardsCycleEnd - s2.lastSync = 1 ∧
      stepRewards s2 (.advanceTime 1) = .ok s3 ∧
      FraxGlobalInv s3 ∧
      totalAssets s3 = 1 + ONE_ETH ∧
      stepUser s3 (.deposit .bob ONE_ETH) = .error (.Revert "ZERO_SHARES") :=
  counterexample_frax_sfrxeth_donation_or_cycle_seam

end Evm.Protocols.Frax
