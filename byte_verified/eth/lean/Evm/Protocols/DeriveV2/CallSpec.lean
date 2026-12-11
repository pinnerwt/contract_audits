/-
  Evm/Protocols/DeriveV2/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Derive / Lyra V2
  Exports `DeriveV2CallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (OP-Stack Derive Chain / Ethereum L2 derivatives exchange).
    - Token Risk Classification (`TokenRiskProfile`):
        * `CashAsset` (`CashAsset.sol:28-572`): internal subaccount cash ledger with rebasing supply/borrow
          indexes (`supplyIndex`, `borrowIndex`, `CashAsset.sol:68-71, 468-530`) and dynamic insolvency
          withdrawal haircut (`temporaryWithdrawFeeEnabled`, `CashAsset.sol:238-241`) → `tier3RebasingOrCallback`.
        * Underlying `wrappedAsset` (`specUsdc`, `CashAsset.sol:37`): `tier4UpgradeableAdmin`.
    - Reentrancy & Integration Boundary: `SubAccounts.submitTransfer` (`SubAccounts.sol:231`),
      `StandardManager.handleAdjustment` (`StandardManager.sol:272`), and `DutchAuction.startAuction`
      (`DutchAuction.sol:148`) carry `nonReentrant`, while `CashAsset.withdraw` (`CashAsset.sol:203-259`)
      and `DutchAuction.bid` (`DutchAuction.sol:298`) omit `nonReentrant` and views have no read-only lock.
      Downstream integrators MUST handle `CA_WithdrawBlockedByOngoingAuction`, `BM_AdjustmentsPaused`,
      and `CashAsset.socializeLoss` haircuts (`temporaryWithdrawFeeEnabled`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.DeriveV2.Global

namespace Evm.Protocols.DeriveV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Derive V2 `CashAsset` (`CashAsset.sol:28-572`). -/
def specDeriveCashAsset : TokenSpec :=
  { tokenAddr := addr 0xD381
    flags := { feeBps := 0, isRebasing := true, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Derive / Lyra V2. -/
structure DeriveV2CallSpec where
  hardfork                      : HardforkConfig := HardforkConfig.cancun
  cashAssetToken                : TokenSpec      := specDeriveCashAsset
  underlyingStable              : TokenSpec      := specUsdc
  cashAssetRiskTier             : RiskTier       := classifyToken specDeriveCashAsset
  underlyingRiskTier            : RiskTier       := classifyToken specUsdc
  hasReentrancyGuard            : Bool           := true
  hasReadOnlyReentrancyLock     : Bool           := false
  insolvencySocializationSeam   : Bool           := true
  guardianPauseSeam             : Bool           := true
  deriving DecidableEq, Repr
def canonicalDeriveV2Spec : DeriveV2CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Derive V2 is pinned to `HardforkConfig.cancun`; rebasing `CashAsset` classifies as
    `tier3RebasingOrCallback`, and underlying `specUsdc` classifies as `tier4UpgradeableAdmin`. -/
theorem derive_v2_callspec_risk_profile :
    canonicalDeriveV2Spec.hardfork = HardforkConfig.cancun ∧
    canonicalDeriveV2Spec.cashAssetToken.flags.isRebasing = true ∧
    canonicalDeriveV2Spec.cashAssetRiskTier = .tier3RebasingOrCallback ∧
    canonicalDeriveV2Spec.underlyingRiskTier = .tier4UpgradeableAdmin ∧
    canonicalDeriveV2Spec.insolvencySocializationSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `SubAccounts.submitTransfer`)**:
    Under `DeriveV2GlobalInv s`, a subaccount CashAsset transfer preserves `DeriveV2GlobalInv`
    and leaves `stableBalance`, `totalSupply`, `socializedDebt`, `haircutBurned`, `totalInsolventMM`,
    `temporaryWithdrawFeeEnabled`, and `adjustmentsPaused` unchanged. -/
theorem derive_v2_transfer_hoare_spec (s s' : DeriveV2World) (fromAcc toAcc : DeriveAccount) (amt : Nat)
    (hInv : DeriveV2GlobalInv s) (hStep : stepAccount s (.transfer fromAcc toAcc amt) = .ok s') :
    DeriveV2GlobalInv s' ∧ s'.stableBalance = s.stableBalance ∧ s'.totalSupply = s.totalSupply ∧
    s'.socializedDebt = s.socializedDebt ∧ s'.haircutBurned = s.haircutBurned ∧
    s'.totalInsolventMM = s.totalInsolventMM ∧
    s'.temporaryWithdrawFeeEnabled = s.temporaryWithdrawFeeEnabled ∧
    s'.adjustmentsPaused = s.adjustmentsPaused := by
  have hInv' := stepAccount_preserves_inv s (.transfer fromAcc toAcc amt) s' hInv hStep
  simp only [stepAccount] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Insolvent Auction Lock & Socialized Haircut)**:
    Downstream vaults/protocols holding Derive V2 subaccount `CashAsset` MUST account for:
    (1) `CA_WithdrawBlockedByOngoingAuction` freezing withdrawals while `totalInsolventMM > smCashBal`, and
    (2) `CashAsset.socializeLoss` printing unbacked cash when `SecurityModule` is depleted, forcing healthy
    depositors to suffer a permanent `temporaryWithdrawFeeEnabled` haircut (`0.8e18` exchange rate). -/
theorem derive_v2_cross_protocol_seam :
    ∃ s1 s2 s3,
      stepLiquidation witnessDeriveState (.startInsolventAuction 500) = .ok s1 ∧ DeriveV2GlobalInv s1 ∧
      isWithdrawBlocked s1 = true ∧
      stepAccount s1 (.withdraw .alice 500) = .error (.Revert "CA_WithdrawBlockedByOngoingAuction") ∧
      stepLiquidation s1 (.bidInsolventAuction 500) = .ok s2 ∧ DeriveV2GlobalInv s2 ∧
      s2.cashBal .sm = 0 ∧ s2.stableBalance < s2.totalSupply ∧
      s2.temporaryWithdrawFeeEnabled = true ∧ getExchangeRate s2 = 800_000_000_000_000_000 ∧
      stepAccount s2 (.withdraw .alice 800) = .ok s3 ∧ DeriveV2GlobalInv s3 ∧
      s3.cashBal .alice = 0 ∧ s3.haircutBurned = 200 :=
  counterexample_derive_v2_insolvency_socialization_seam.2

end Evm.Protocols.DeriveV2
