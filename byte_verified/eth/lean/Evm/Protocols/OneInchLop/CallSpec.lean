/-
  Evm/Protocols/OneInchLop/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for 1inch Limit Order Protocol V4
  Exports `OneInchLopCallSpec`, `oneinch_lop_callspec_risk_profile`, and `oneinch_lop_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop165`.
  Source-verified (`OrderMixin.sol:80-523`, `OrderLib.sol:95-184`, `BitInvalidatorLib.sol:29-61`,
  `RemainingInvalidatorLib.sol:24-79`, `MakerTraitsLib.sol:54-180`, `AmountCalculatorLib.sol:9-27`,
  `SeriesEpochManager.sol:24-48`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OneInchLop.Global

namespace Evm.Protocols.OneInchLop
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for 1inch Limit Order Protocol V4 (`OrderMixin.sol`). -/
structure OneInchLopCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  makerToken               : TokenSpec      := specWeth
  takerToken               : TokenSpec      := specWeth
  makerRiskTier            : RiskTier       := classifyToken specWeth
  takerRiskTier            : RiskTier       := classifyToken specWeth
  ceiInvalidationBeforeXfr : Bool           := true  -- `_bitInvalidator`/`_remainingInvalidator` updated before transfers (`OrderMixin.sol:338-342`)
  bitSingleFillGuard       : Bool           := true  -- `BitInvalidatorLib.checkAndInvalidate` blocks replay (`BitInvalidatorLib.sol:44`)
  epochBitIncompatGuard    : Bool           := true  -- `EpochManagerAndBitInvalidatorsAreIncompatible` (`OrderMixin.sol:287`)
  fotShortDeliveryRisk     : Bool           := true  -- `_callTransferFromWithSuffix` has no balance-delta check (`OrderMixin.sol:413-419, 509-523`)
  preservesFill            : ∀ s a s', OneInchLopGlobalInv s → stepFill s a = .ok s' → OneInchLopGlobalInv s'
  preservesCancelEpoch     : ∀ s a s', OneInchLopGlobalInv s → stepCancelEpoch s a = .ok s' → OneInchLopGlobalInv s'
  preservesGlobal          : ∀ s, Reachable oneInchLopSystem s → OneInchLopGlobalInv s

def canonicalOneInchLopSpec : OneInchLopCallSpec where
  preservesFill        := stepFill_preserves_inv
  preservesCancelEpoch := stepCancelEpoch_preserves_inv
  preservesGlobal      := oneinch_lop_no_overfill_inductive.1

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; safe WETH legs are `tier0Safe`, with CEI invalidation-before-transfer,
    bit-invalidator replay guard, epoch/bit incompatibility guard, and FoT short-delivery flag documented. -/
theorem oneinch_lop_callspec_risk_profile :
    canonicalOneInchLopSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalOneInchLopSpec.hardfork ∧
    canonicalOneInchLopSpec.makerRiskTier = .tier0Safe ∧
    canonicalOneInchLopSpec.takerRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalOneInchLopSpec.makerToken ∧
    isSafeErc20 canonicalOneInchLopSpec.takerToken ∧
    canonicalOneInchLopSpec.ceiInvalidationBeforeXfr = true ∧
    canonicalOneInchLopSpec.bitSingleFillGuard = true ∧
    canonicalOneInchLopSpec.epochBitIncompatGuard = true ∧
    canonicalOneInchLopSpec.fotShortDeliveryRisk = true :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `fillBitOrder`)**:
    Preserves `OneInchLopGlobalInv`, sets `bitInvalidated = true`, delivers exact `orderTakerAmt`
    for safe ERC-20s, blocks replay on `nonce`, and preserves `orderMaker`, `orderMakerAmt`, `orderTakerAmt`,
    `remainingInvalidator`, `filledMaking`, `seriesEpoch`, and `paused`. -/
theorem oneinch_lop_bit_fill_hoare_spec (s s' : OneInchLopWorld) (taker target receiver : Address)
    (nonce : Nat) (chkEp isExp : Bool)
    (hInv : OneInchLopGlobalInv s) (hSafeT : isSafeErc20 s.takerToken) (hNeq : receiver ≠ taker)
    (hStep : stepFill s (.fillBitOrder taker target receiver nonce chkEp isExp) = .ok s') :
    OneInchLopGlobalInv s' ∧
    s'.bitInvalidated s.orderMaker nonce = true ∧
    s'.takerAssetBal receiver = s.takerAssetBal receiver + s.orderTakerAmt ∧
    s'.orderMaker = s.orderMaker ∧ s'.orderMakerAmt = s.orderMakerAmt ∧
    s'.orderTakerAmt = s.orderTakerAmt ∧ s'.remainingInvalidator = s.remainingInvalidator ∧
    s'.filledMaking = s.filledMaking ∧ s'.paused = s.paused := by
  have hInv' := stepFill_preserves_inv s (.fillBitOrder taker target receiver nonce chkEp isExp) s' hInv hStep
  have ⟨hBit, hBal, _⟩ := oneinch_lop_bit_fill_and_no_replay s s' taker target receiver nonce chkEp isExp hSafeT hNeq hStep
  unfold stepFill at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  exact ⟨hInv', hBit, hBal, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    Exports the machine-checked FoT `takerAsset` short-delivery counterexample alongside deterministic
    `BitInvalidatedOrder` replay revert and `EpochManagerAndBitInvalidatorsAreIncompatible` revert. -/
theorem oneinch_lop_cross_protocol_seam :
    ∃ s0 s1 : OneInchLopWorld,
      OneInchLopGlobalInv s0 ∧ classifyToken s0.takerToken = .tier1FeeOnTransfer ∧
      stepFill s0 (.fillBitOrder (addr 2) (addr 2) (addr 1) 7 false false) = .ok s1 ∧
      s1.makerAssetBal (addr 2) = 1000 ∧
      s1.takerAssetBal (addr 1) = 990 ∧ s1.takerAssetBal (addr 1) < s0.orderTakerAmt ∧
      stepFill s1 (.fillBitOrder (addr 2) (addr 2) (addr 1) 7 false false) = .error (.Revert "BitInvalidatedOrder") ∧
      stepFill s0 (.fillBitOrder (addr 2) (addr 2) (addr 1) 7 true false) =
        .error (.Revert "EpochManagerAndBitInvalidatorsAreIncompatible") :=
  counterexample_oneinch_lop_fot_and_bit_replay_seam

end Evm.Protocols.OneInchLop
