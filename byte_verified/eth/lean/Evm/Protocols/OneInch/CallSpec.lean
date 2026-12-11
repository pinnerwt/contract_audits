/-
  Evm/Protocols/OneInch/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for 1inch Limit Order Protocol (#90)
  Exports `OneInchCallSpec` (pinned to `HardforkConfig.cancun`) and `oneinch_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Solidity `0.8.30`, `OrderMixin.sol:3`).
    - Token Risk: exact delivery requires `tier0Safe`; FoT/rebasing maker assets short-deliver (`L357-376`).
    - Reentrancy / CEI: invalidates `_bitInvalidator`/`_remainingInvalidator` (`L338-342`) before
      `preInteraction` (`L352`), transfers (`L357-425`), `takerInteraction` (`L380`), `postInteraction` (`L435`);
      permit reentrancy checked via `isNewOrder()` (`L180-183`). `_fill` is `whenNotPaused()` (`L272`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OneInch.Global

namespace Evm.Protocols.OneInch
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for 1inch Limit Order Protocol (`OrderMixin.sol`). -/
structure OneInchCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  requiredMakerTokenTier    : RiskTier       := .tier0Safe -- Exact delivery requires `isSafeErc20`
  fotMakerAssetRiskTier     : RiskTier       := classifyToken specFotMakerAsset
  ceiInvalidatesBeforeCalls : Bool           := true       -- `OrderMixin.sol:338-342` before `L352-438`
  checksPermitReentrancy    : Bool           := true       -- `L180-183` (`ReentrancyDetected`)
  fillWhenNotPaused         : Bool           := true       -- `L272` (`whenNotPaused()`)
  noMakerAssetBalanceCheck  : Bool           := true       -- `L357-376` (FoT/rebasing short-delivery seam)
  preservesGlobalInv        : ∀ (init : OneInchWorld → Prop), (∀ s, init s → OneInchGlobalInv s) →
    ∀ s, Reachable (oneInchSystem init) s → OneInchGlobalInv s
  frameCancelPreservesOrder : ∀ s a s', stepCancel s a = .ok s' →
    s'.makingAmount = s.makingAmount ∧ s'.takingAmount = s.takingAmount ∧
    s'.makerBal = s.makerBal ∧ s'.takerBal = s.takerBal ∧ s'.token = s.token

private theorem oneinch_frame_cancel (s : OneInchWorld) (a : CancelAction) (s' : OneInchWorld)
    (hStep : stepCancel s a = .ok s') :
    s'.makingAmount = s.makingAmount ∧ s'.takingAmount = s.takingAmount ∧
    s'.makerBal = s.makerBal ∧ s'.takerBal = s.takerBal ∧ s'.token = s.token := by
  cases a with
  | cancelOrder => simp only [stepCancel] at hStep; split at hStep <;> (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Canonical verified `OneInchCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop105`. -/
def canonicalOneInchCallSpec : OneInchCallSpec where
  preservesGlobalInv        := oneinch_no_overfill_inductive
  frameCancelPreservesOrder := oneinch_frame_cancel

/-- **Spec Theorem 1 (Hardfork, Reentrancy & Token Risk Classification)**: -/
theorem oneinch_callspec_risk_profile :
    canonicalOneInchCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalOneInchCallSpec.requiredMakerTokenTier = .tier0Safe ∧
    canonicalOneInchCallSpec.fotMakerAssetRiskTier = .tier1FeeOnTransfer ∧
    canonicalOneInchCallSpec.ceiInvalidatesBeforeCalls = true ∧
    canonicalOneInchCallSpec.checksPermitReentrancy = true ∧
    canonicalOneInchCallSpec.fillWhenNotPaused = true ∧
    canonicalOneInchCallSpec.noMakerAssetBalanceCheck = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `stepFill`)**: -/
theorem oneinch_fill_hoare_spec (s s' : OneInchWorld) (act : FillAction)
    (hInv : OneInchGlobalInv s) (hStep : stepFill s act = .ok s') :
    OneInchGlobalInv s' ∧
    s'.makingAmount = s.makingAmount ∧ s'.takingAmount = s.takingAmount ∧
    s'.useBitInvalidator = s.useBitInvalidator ∧ s'.token = s.token ∧
    s'.remainingMaking ≤ s'.makingAmount := by
  have hInv' := stepFill_preserves_inv s act s' hInv hStep
  cases act with
  | fill isMakingAmount amount allowPartialFills =>
      simp only [stepFill] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hInv', rfl, rfl, rfl, rfl, hInv'.1⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop105`)**: -/
theorem oneinch_cross_protocol_seam :
    ∃ s1 s2,
      OneInchGlobalInv initOneInchFotWorld ∧
      stepFill initOneInchFotWorld (.fill true 50 true) = .ok s1 ∧
      s1.remainingMaking = 50 ∧ s1.totalMakingFilled = 50 ∧ s1.totalTakingFilled = 100 ∧
      s1.takerBal = 49 ∧ s1.takerBal < s1.totalMakingFilled ∧
      stepCancel s1 .cancelOrder = .ok s2 ∧
      s2.remainingMaking = 0 ∧
      stepFill s2 (.fill true 50 true) = .error (.Revert "InvalidatedOrder") ∧
      OneInchGlobalInv s2 ∧
      Reachable (oneInchSystem (· = initOneInchFotWorld)) s2 :=
  counterexample_oneinch_fot_and_cancel_seam

end Evm.Protocols.OneInch
