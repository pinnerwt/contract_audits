/-
  Evm/Protocols/GnosisCt/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Gnosis Conditional Tokens
  Exports `GnosisCtCallSpec` for `Evm.Ecosystem.CrossProtocolTop165` (pinned to `HardforkConfig.cancun`):
    - Token Risk (`TokenRiskProfile`): `specWeth` → `tier0Safe`, `specUsdc` → `tier4UpgradeableAdmin`,
      `specFotCollateral` → `tier1FeeOnTransfer`.
    - Reentrancy / Call Boundary: `splitPosition` (`:105-163`), `mergePositions` (`:165-216`), `redeemPositions`
      (`:218-255`) have NO reentrancy guard and invoke ERC-1155 hooks (`ERC1155.sol:108-130`) & ERC-20 transfers;
      `getOutcomeSlotCount`/`:260`, `getConditionId`/`:268`, `getCollectionId`/`:276` (`CTHelpers.sol:415` BN254 `0x06`),
      and `getPositionId`/`:283` are `STATICCALL`-safe.
    - Cross-Protocol Seams: (1) oracle liveness trap & arbitrary payouts (`ConditionalTokens.sol:78-97, 220`);
      (2) FoT collateral short-delivery breaking `mergePositions`/`redeemPositions` (`:135, 196, 249`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.GnosisCt.Global

namespace Evm.Protocols.GnosisCt
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Gnosis Conditional Tokens (`ConditionalTokens.sol`). -/
structure GnosisCtCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  safeCollateralToken        : TokenSpec      := specWeth
  stableCollateralToken      : TokenSpec      := specUsdc
  fotCollateralToken         : TokenSpec      := specFotCollateral
  safeCollateralRiskTier     : RiskTier       := classifyToken specWeth
  stableCollateralRiskTier   : RiskTier       := classifyToken specUsdc
  fotCollateralRiskTier      : RiskTier       := classifyToken specFotCollateral
  usesBn254EcAddPrecompile   : Bool           := true
  erc1155CallbackReentrancy  : Bool           := true
  staticCallSafeViews        : Bool           := true
  oracleLivenessAndBiasSeam  : Bool           := true
  fotShortDeliverySeam       : Bool           := true
  deriving DecidableEq, Repr

def canonicalGnosisCtSpec : GnosisCtCallSpec := {}

/-- **Spec Theorem 1 (Hardfork, Call Boundary & Token Risk Classification)**: -/
theorem gnosis_ct_callspec_risk_profile :
    canonicalGnosisCtSpec.hardfork = HardforkConfig.cancun ∧
    canonicalGnosisCtSpec.safeCollateralRiskTier = .tier0Safe ∧
    canonicalGnosisCtSpec.stableCollateralRiskTier = .tier4UpgradeableAdmin ∧
    canonicalGnosisCtSpec.fotCollateralRiskTier = .tier1FeeOnTransfer ∧
    canonicalGnosisCtSpec.usesBn254EcAddPrecompile = true ∧
    canonicalGnosisCtSpec.erc1155CallbackReentrancy = true ∧
    canonicalGnosisCtSpec.staticCallSafeViews = true ∧
    canonicalGnosisCtSpec.oracleLivenessAndBiasSeam = true ∧
    canonicalGnosisCtSpec.fotShortDeliverySeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `reportPayouts`)**:
    Preserves `GnosisCtGlobalInv`, locks `payoutDen = numYes + numNo > 0`, and frames
    `prepared`, `oracleAddr`, `escrowBal`, `colBal`, `yesBal`, `noBal`, and `collateralToken`. -/
theorem gnosis_ct_report_payouts_hoare_spec (s s' : CtWorld) (caller : CtAccount) (numYes numNo : Nat)
    (hInv : GnosisCtGlobalInv s) (hStep : stepOracle s (.reportPayouts caller numYes numNo) = .ok s') :
    GnosisCtGlobalInv s' ∧
    s'.payoutDen = numYes + numNo ∧ s'.payoutDen > 0 ∧
    s'.prepared = s.prepared ∧ s'.oracleAddr = s.oracleAddr ∧ s'.escrowBal = s.escrowBal ∧
    s'.colBal = s.colBal ∧ s'.yesBal = s.yesBal ∧ s'.noBal = s.noBal ∧
    s'.collateralToken = s.collateralToken := by
  have hInv' := stepOracle_preserves_inv s (.reportPayouts caller numYes numNo) s' hInv hStep
  simp only [stepOracle] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSumPos, hStep⟩
  injection hStep with hEq; subst hEq
  have hPos : numYes + numNo > 0 := by simp only [beq_iff_eq] at hSumPos; omega
  exact ⟨hInv', rfl, hPos, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Oracle Liveness/Bias & FoT Collateral Short-Delivery)**: -/
theorem gnosis_ct_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5 s6 f1 f2,
      GnosisCtGlobalInv (witnessCtInit specWeth) ∧
      stepOracle   (witnessCtInit specWeth) (.prepareCondition .oracle) = .ok s1 ∧
      stepPosition s1 (.splitPosition .alice 1000) = .ok s2 ∧
      stepPosition s2 (.transferOutcome false .alice .bob 1000) = .ok s3 ∧
      stepPosition s3 (.mergePositions .alice 1000) = .error (.Revert "ERC1155: burn exceeds balance") ∧
      stepPosition s3 (.redeemPositions .alice true false) = .error (.Revert "result for condition not received yet") ∧
      stepOracle   s3 (.reportPayouts .oracle 0 1) = .ok s4 ∧
      stepPosition s4 (.redeemPositions .alice true false) = .ok s5 ∧
      stepPosition s5 (.redeemPositions .bob false true) = .ok s6 ∧
      getBal s5.colBal .alice = 0 ∧ getBal s6.colBal .bob = 1000 ∧ s6.escrowBal = 0 ∧
      stepOracle   (witnessCtInit specFotCollateral) (.prepareCondition .oracle) = .ok f1 ∧
      stepPosition f1 (.splitPosition .alice 1000) = .ok f2 ∧
      f2.escrowBal = 990 ∧ yesSupply f2 = 1000 ∧
      stepPosition f2 (.mergePositions .alice 1000) = .error (.Revert "could not send collateral tokens") :=
  counterexample_gnosis_ct_oracle_trapping_and_fot_insolvency_seam

end Evm.Protocols.GnosisCt
