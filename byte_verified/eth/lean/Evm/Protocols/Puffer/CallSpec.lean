/-
  Evm/Protocols/Puffer/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Puffer Finance (`pufETH`)

  Exports `PufferCallSpec` and `puffer_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop85`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (EIP-1153 `tstore`/`tload`, `PufferVaultV5.sol:83-101`).
    - Token Risk Classification (`TokenRiskProfile`):
        * `pufETH` (`0xD9A4...`, `PufferVaultV5.sol:29-37`): `ERC4626Upgradeable` + `UUPSUpgradeable`,
          18 decimals, non-rebasing, 0 transfer fee, no callback hook, no blacklist (`isSafeErc20 = true`),
          YET `tier4UpgradeableAdmin` due to UUPS upgradeability and `AccessManagedUpgradeable` governance.
    - Same-Tx Reentrancy Boundary: EIP-1153 `markDeposit`/`revertIfDeposited` (`DepositAndWithdrawalForbidden`).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Puffer.Global

namespace Evm.Protocols.Puffer
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Puffer `pufETH` (`0xD9A442856C234a39a81a089C06451EBAa4306a72`). -/
def specPufEth : TokenSpec :=
  { tokenAddr := addr 0xD9A4
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Puffer Finance (`PufferVaultV2` / `V5`). -/
structure PufferCallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  pufEthToken                 : TokenSpec      := specPufEth
  pufEthRiskTier              : RiskTier       := classifyToken specPufEth
  hasTransferCallback         : Bool           := false
  transientSameTxDepositGuard : Bool           := true
  dailyLimitAndSlashingSeam   : Bool           := true
  deriving DecidableEq, Repr

def canonicalPufferSpec : PufferCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    PufferVault is pinned to `HardforkConfig.cancun`; `pufETH` satisfies `isSafeErc20`,
    while its UUPS proxy and `AccessManagedUpgradeable` governance classify it as `tier4UpgradeableAdmin`. -/
theorem puffer_callspec_risk_profile :
    canonicalPufferSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalPufferSpec.pufEthToken ∧
    canonicalPufferSpec.pufEthToken.flags.isRebasing = false ∧
    canonicalPufferSpec.pufEthToken.flags.hasBlacklist = false ∧
    canonicalPufferSpec.pufEthToken.flags.isUpgradeable = true ∧
    canonicalPufferSpec.pufEthRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `PufferVault.depositETH`)**:
    Under `PufferGlobalInv s`, a successful `depositETH` preserves `PufferGlobalInv`,
    leaves `dailyWithdrawLimit`, `dailyWithdrawn`, and `exitFeeBps` unchanged,
    and increases `totalAssetsEth` and `liquidEthBal` by `ethAmount`. -/
theorem puffer_depositETH_hoare_spec (s s' : PufferWorld) (caller : PufferAccount) (ethAmount : Nat)
    (hInv : PufferGlobalInv s)
    (hStep : stepUser s (.depositETH caller ethAmount) = .ok s') :
    PufferGlobalInv s' ∧
    s'.totalAssetsEth = s.totalAssetsEth + ethAmount ∧
    s'.liquidEthBal = s.liquidEthBal + ethAmount ∧
    s'.dailyWithdrawLimit = s.dailyWithdrawLimit ∧
    s'.dailyWithdrawn = s.dailyWithdrawn ∧
    s'.exitFeeBps = s.exitFeeBps := by
  have hInv' := stepUser_preserves_inv s (.depositETH caller ethAmount) s' hInv hStep
  simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    Downstream protocols integrating `pufETH` MUST handle:
    (1) validator slashing reducing `totalAssetsEth` and `previewRedeemNet`;
    (2) DAO-adjustable `exitFeeBasisPoints` (up to `2.5%` = `250 bps`) reducing net redeemable ETH;
    (3) `dailyWithdrawalLimit` (and vault `liquidEthBal`) blocking bank-run redemptions. -/
theorem puffer_cross_protocol_seam :
    ∃ sSlashed sFeeMax,
      stepValidatorAdmin witnessPufferState (.validatorSlashing (40 * WAD)) = .ok sSlashed ∧
      PufferGlobalInv sSlashed ∧
      previewRedeemNet sSlashed (100 * WAD) < previewRedeemNet witnessPufferState (100 * WAD) ∧
      stepValidatorAdmin sSlashed (.setExitFeeBps 250) = .ok sFeeMax ∧
      PufferGlobalInv sFeeMax ∧
      previewRedeemNet sFeeMax (100 * WAD) < previewRedeemNet sSlashed (100 * WAD) ∧
      stepUser sFeeMax (.redeem .alice (100 * WAD)) =
        .error (.Revert "DailyWithdrawalLimitExceeded") :=
  counterexample_puffer_daily_limit_and_slashing_seam.2

end Evm.Protocols.Puffer
