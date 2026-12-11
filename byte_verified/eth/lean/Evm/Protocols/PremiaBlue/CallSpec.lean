/-
  Evm/Protocols/PremiaBlue/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Premia Blue V3 (#137)
  Exports `PremiaBlueCallSpec`, `premia_blue_callspec_risk_profile`, and
  `premia_blue_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (`PoolBase`/`PoolCore`/`Vault`/`UnderwriterVault`).
    - Asset / Token Risk Classification (`TokenRiskProfile`): `specWeth` (`tier0Safe`) satisfies
      exact short-option collateralization & vault solvency; FoT collateral tokens break pool escrow
      solvency (`PoolInternal.sol:646` & `UnderwriterVault.sol:464` lack balance-delta checks);
      `VAULT_REGISTRY.owner()` (`UnderwriterVault.sol:79-86, 970`) is `tier4UpgradeableAdmin`.
    - Reentrancy & Integration Boundary: `PoolCore` (`:168-317`) and `UnderwriterVault` (`:320-904`)
      use `nonReentrant`; `Vault._beforeTokenTransfer` (`Vault.sol:21-42`) invokes external
      `IVaultMining(VAULT_MINING).updateUser` during share transfers/mints/burns.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.PremiaBlue.Global

namespace Evm.Protocols.PremiaBlue
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Premia Blue V3 (`PoolCore` + `UnderwriterVault`). -/
structure PremiaBlueCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken        : TokenSpec      := specWeth
  canonicalRefRiskTier     : RiskTier       := classifyToken specWeth
  protocolAdminRiskTier    : RiskTier       := .tier4UpgradeableAdmin -- Diamond proxy + `VAULT_REGISTRY.owner()` settings
  rejectsFeeOnTransfer     : Bool           := false                  -- `writeFrom` (`:646`) & `_afterDeposit` (`:464`) lack delta check
  usesNonReentrantCEI      : Bool           := true                   -- `ReentrancyGuard` on `PoolCore` & `UnderwriterVault`
  vaultLockupWithdrawSeam  : Bool           := true                   -- Locked collateral caps `_maxWithdraw` (`UnderwriterVault.sol:392-403`)
  itmSettlementLossSeam    : Bool           := true                   -- Expired ITM options reduce `totalAssets` (`UnderwriterVault.sol:860`)
  ignoreDustTransferSeam   : Bool           := true                   -- `safeTransferIgnoreDust` (`PoolStorage.sol:241-259`) tolerates 0.01% dust
  deriving DecidableEq, Repr

def canonicalPremiaBlueSpec : PremiaBlueCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**: Cancun, `specWeth` `tier0Safe`, admin `tier4UpgradeableAdmin`. -/
theorem premia_blue_callspec_risk_profile :
    canonicalPremiaBlueSpec.hardfork = HardforkConfig.cancun ∧
    canonicalPremiaBlueSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalPremiaBlueSpec.protocolAdminRiskTier = .tier4UpgradeableAdmin ∧
    canonicalPremiaBlueSpec.rejectsFeeOnTransfer = false ∧
    canonicalPremiaBlueSpec.vaultLockupWithdrawSeam = true ∧
    canonicalPremiaBlueSpec.itmSettlementLossSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `writeFrom`)**:
    Under `GlobalInv s`, a valid `writeFrom caller longReceiver size` preserves `GlobalInv`,
    increases both `externalShort` and `totalLong` by `size`, and preserves all `UnderwriterVault`
    storage (`vaultCash`, `vaultTotalAssets`, `vaultLockedAssets`, `vaultShort`, `expired`, `token`). -/
theorem premia_blue_write_hoare_spec (s s' : PremiaBlueWorld) (caller longReceiver : Address)
    (size : Nat) (hInv : GlobalInv s)
    (hStep : stepPool s (.writeFrom caller longReceiver size) = .ok s') :
    GlobalInv s' ∧ s'.externalShort = s.externalShort + size ∧ s'.totalLong = s.totalLong + size ∧
    s'.vaultCash = s.vaultCash ∧ s'.vaultTotalAssets = s.vaultTotalAssets ∧
    s'.vaultLockedAssets = s.vaultLockedAssets ∧ s'.vaultShort = s.vaultShort ∧
    s'.expired = s.expired ∧ s'.token = s.token := by
  have hInv' := stepPool_preserves_inv s (.writeFrom caller longReceiver size) s' hInv hStep
  simp only [stepPool] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Vault Lockup DoS, ITM Loss & FoT Collateral Shortfall)**:
    Downstream protocols integrating Premia Blue V3 MUST tolerate locked-collateral withdrawal reverts
    while options are active, ITM settlement drawdown on vault share PPS, and FoT collateral shortfalls. -/
theorem premia_blue_cross_protocol_seam :
    ∃ (lp buyer owner : Address) (s1 s2 s3 s4 s5 s6 sFot1 : PremiaBlueWorld),
      let s0 := mkPremiaInit specWeth lp buyer owner
      let sFot0 := mkPremiaInit specFot100Bps lp buyer owner
      GlobalInv s0 ∧
      stepVault s0 (.deposit lp 1000) = .ok s1 ∧
      stepVault s1 (.underwrite buyer 8 50) = .ok s2 ∧
      stepVault s2 (.withdraw lp 500) = .error (.Revert "Vault__MaximumAmountExceeded") ∧
      stepPool s2 (.expire 60) = .ok s3 ∧
      stepPool s3 (.exercise buyer) = .ok s4 ∧
      stepVault s4 .settleVault = .ok s5 ∧
      s5.poolEscrow = 0 ∧ s5.vaultTotalAssets = 570 ∧ s5.vaultLockedAssets = 0 ∧
      stepVault s5 (.withdraw lp 500) = .ok s6 ∧
      ¬ isSafeErc20 sFot0.token ∧
      stepPool sFot0 (.writeFrom lp lp 10) = .ok sFot1 ∧
      sFot1.poolEscrow = 990 ∧ sFot1.totalLong * sFot1.unitCollat = 1000 ∧
      stepPool sFot1 (.annihilate lp 10) = .error (.Revert "Pool__InsufficientFunds") :=
  counterexample_premia_lockup_itm_loss_and_fot_seam

end Evm.Protocols.PremiaBlue
