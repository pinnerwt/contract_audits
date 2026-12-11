/-
  Evm/Protocols/Mellow/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Mellow Protocol

  Exports `MellowCallSpec` for `Evm.Ecosystem.CrossProtocolTop45`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet, Solidity 0.8.25).
    - Token Risk (`TokenRiskProfile`): Mellow Vault LP share token (`Vault.sol:12`) is non-rebasing
      and 0-fee, YET `tier4UpgradeableAdmin` because `configurator.areTransfersLocked()` can pause
      transfers (`Vault.sol:596-609`) and `Vault.delegateCall` executes admin-approved modules in
      vault storage without `nonReentrant` (`Vault.sol:267-282`).
    - Reentrancy Boundary: `deposit`/`registerWithdrawal`/`processWithdrawals` use `nonReentrant`
      (`Vault.sol:293, 449, 548`), while `delegateCall` omits `nonReentrant` (`Vault.sol:267-270`)
      so `depositCallback` (`Vault.sol:348`) can delegate immediately into Symbiotic bonds.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Mellow.Global

namespace Evm.Protocols.Mellow

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Mellow Vault LRT share token:
    non-rebasing, 0 fee, transfer-lockable (`areTransfersLocked`), module-delegateable (`delegateCall`). -/
def specMellowVault : TokenSpec :=
  { tokenAddr := addr 0x5E36
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Mellow Protocol (`Vault.sol`). -/
structure MellowCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  vaultToken              : TokenSpec      := specMellowVault
  vaultRiskTier           : RiskTier       := classifyToken specMellowVault
  depositNonReentrant     : Bool           := true
  delegateCallNonReentrant : Bool          := false
  asyncWithdrawalQueue    : Bool           := true
  symbioticSlashingExposed : Bool          := true
  deriving DecidableEq, Repr

def canonicalMellowSpec : MellowCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; Mellow Vault LP token is `tier4UpgradeableAdmin`. -/
theorem mellow_callspec_risk_profile :
    canonicalMellowSpec.hardfork = HardforkConfig.cancun ∧
    canonicalMellowSpec.vaultToken.flags.isRebasing = false ∧
    canonicalMellowSpec.vaultToken.flags.hasBlacklist = true ∧
    canonicalMellowSpec.vaultToken.flags.isUpgradeable = true ∧
    canonicalMellowSpec.vaultRiskTier = .tier4UpgradeableAdmin ∧
    canonicalMellowSpec.delegateCallNonReentrant = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Vault.registerWithdrawal`)**:
    Preserves `MellowGlobalInv`, `totalSupply`, `underlyingBal`, and `delegatedOut`, while escrowing
    `lpAmount` into `pendingWithdrawShares` (shares remain slashing-exposed while queued). -/
theorem mellow_register_withdrawal_hoare_spec (s s' : MellowWorld) (caller : MellowAccount) (lp : Nat)
    (hInv : MellowGlobalInv s)
    (hStep : stepUser s (.registerWithdrawal caller lp) = .ok s') :
    MellowGlobalInv s' ∧
    s'.totalSupply = s.totalSupply ∧
    s'.underlyingBal = s.underlyingBal ∧
    s'.delegatedOut = s.delegatedOut ∧
    s'.pendingWithdrawShares = s.pendingWithdrawShares + lp := by
  have hInv' := stepUser_preserves_inv s (.registerWithdrawal caller lp) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    Async withdrawal queue + delegated-to-Symbiotic slashing seam (`Vault.sol:440-592`). -/
theorem mellow_cross_protocol_seam :
    ∃ sReg sSlash sRec sDone sCancel,
      stepUser witnessMellowState (.registerWithdrawal .alice (60 * WAD)) = .ok sReg ∧
      calcWithdrawOut sReg (60 * WAD) = 60 * WAD ∧
      stepCurator sReg (.processWithdrawal .alice 0) = .error (.Revert "InsufficientLiquidUnderlying") ∧
      stepCurator sReg (.symbioticSlash (20 * WAD)) = .ok sSlash ∧
      stepCurator sSlash (.recallFromSymbiotic (60 * WAD)) = .ok sRec ∧
      stepCurator sRec (.processWithdrawal .alice 0) = .ok sDone ∧
      MellowGlobalInv sDone ∧
      sRec.underlyingBal - sDone.underlyingBal < 60 * WAD ∧
      stepCurator sRec (.processWithdrawal .alice (60 * WAD)) = .ok sCancel ∧
      sCancel.pendingWithdrawShares = 0 ∧
      sCancel.userShares .alice = 60 * WAD :=
  counterexample_mellow_async_withdraw_and_slash_seam

end Evm.Protocols.Mellow
