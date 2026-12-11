/-
  Evm/Protocols/Lagoon/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Lagoon Vault (`lagoon-v0` v0.6.0)

  Exports `LagoonCallSpec` (pinned to `HardforkConfig.cancun`) and `lagoon_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet, Solidity 0.8.26).
    - Token Risk (`TokenRiskProfile`): Lagoon Vault share token (`Vault-v0.6.0.sol:92`, `ERC7540.sol:44`)
      is non-rebasing and 0-transfer-fee, YET `tier4UpgradeableAdmin` (ERC-7201 upgradeable proxy,
      `ERC20PausableUpgradeable`, and `Accessable` whitelist/blacklist & external `SanctionsList`).
    - Reentrancy Boundary: `LagoonVault` has no `nonReentrant` modifier (`Vault-v0.6.0.sol:92`);
      relies on callback-free underlying ERC-20s (`tier0Safe`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Lagoon.Global

namespace Evm.Protocols.Lagoon
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Lagoon Vault ERC-7540 share token. -/
def specLagoonVault : TokenSpec :=
  { tokenAddr := addr 0x1A60
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Lagoon Vault (`Vault-v0.6.0.sol`, `ERC7540.sol`). -/
structure LagoonCallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun
  vaultToken           : TokenSpec      := specLagoonVault
  vaultRiskTier        : RiskTier       := classifyToken specLagoonVault
  hasReentrancyGuard   : Bool           := false -- No `nonReentrant` on `LagoonVault` (`Vault-v0.6.0.sol:92`)
  asyncErc7540Epochs   : Bool           := true  -- `requestDeposit`/`requestRedeem` (`ERC7540.sol:419-457`)
  silentNonSettlement  : Bool           := true  -- `settleRedeem` silent return (`ERC7540Lib.sol:699`)
  oracleValuationTrust : Bool           := true  -- `updateNewTotalAssets` / `securityCouncilUpdateTotalAssets`
  deriving DecidableEq, Repr

def canonicalLagoonSpec : LagoonCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; Lagoon Vault share token is `tier4UpgradeableAdmin`. -/
theorem lagoon_callspec_risk_profile :
    canonicalLagoonSpec.hardfork = HardforkConfig.cancun ∧
    canonicalLagoonSpec.vaultToken.flags.isRebasing = false ∧
    canonicalLagoonSpec.vaultToken.flags.hasBlacklist = true ∧
    canonicalLagoonSpec.vaultToken.flags.isUpgradeable = true ∧
    canonicalLagoonSpec.vaultRiskTier = .tier4UpgradeableAdmin ∧
    canonicalLagoonSpec.hasReentrancyGuard = false ∧
    canonicalLagoonSpec.silentNonSettlement = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `requestRedeem`)**:
    Preserves `LagoonGlobalInv`, `totalShares`, `totalAssets`, `safeCustodyBal`, and `epochId`,
    while escrowing `shares` into `pendingRedeemShares` (`ERC7540.sol:419-457`). -/
theorem lagoon_request_redeem_hoare_spec (s s' : LagoonWorld) (caller : LagoonAccount) (shares : Nat)
    (hInv : LagoonGlobalInv s)
    (hStep : stepUserAsync s (.requestRedeem caller shares) = .ok s') :
    LagoonGlobalInv s' ∧
    s'.totalShares = s.totalShares ∧
    s'.totalAssets = s.totalAssets ∧
    s'.safeCustodyBal = s.safeCustodyBal ∧
    s'.epochId = s.epochId ∧
    s'.pendingRedeemShares = s.pendingRedeemShares + shares := by
  have hInv' := stepUserAsync_preserves_inv s (.requestRedeem caller shares) s' hInv hStep
  simp only [stepUserAsync] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    ERC-7540 async settlement liveness & downward valuation-oracle trust seam. -/
theorem lagoon_cross_protocol_seam :
    ∃ sReq sVal sUnsettled sRec sVal2 sSettled,
      LagoonGlobalInv witnessLagoonState ∧
      stepUserAsync witnessLagoonState (.requestRedeem .alice (60 * WAD)) = .ok sReq ∧
      convertToAssets (60 * WAD) sReq.totalAssets sReq.totalShares = 60 * WAD ∧
      stepCuratorOracle sReq (.updateNewTotalAssets (70 * WAD)) = .ok sVal ∧
      stepUserAsync sVal (.cancelRequestRedeem .alice) = .error (.Revert "RequestNotCancelable") ∧
      stepUserAsync sVal (.claimRedeem .alice) = .error (.Revert "RequestIdNotClaimable") ∧
      stepCuratorOracle sVal (.settleRedeem (70 * WAD)) = .ok sUnsettled ∧
      sUnsettled.pendingRedeemShares = 60 * WAD ∧ sUnsettled.lastSettledEpoch = 0 ∧
      stepCuratorOracle sUnsettled (.safeRecallStrategy (30 * WAD)) = .ok sRec ∧
      stepCuratorOracle sRec (.updateNewTotalAssets (70 * WAD)) = .ok sVal2 ∧
      stepCuratorOracle sVal2 (.settleRedeem (70 * WAD)) = .ok sSettled ∧
      LagoonGlobalInv sSettled ∧
      convertToAssets (60 * WAD) sSettled.settledAssetsSnap sSettled.settledSharesSnap < 60 * WAD :=
  counterexample_lagoon_async_settlement_and_oracle_seam

end Evm.Protocols.Lagoon
