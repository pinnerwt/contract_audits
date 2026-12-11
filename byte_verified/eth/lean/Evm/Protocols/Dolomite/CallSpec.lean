/-
  Evm/Protocols/Dolomite/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Dolomite (`DolomiteMargin.sol`)
  Exports `DolomiteCallSpec` (pinned to `HardforkConfig.cancun`) and `dolomite_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`:
    - `Operation.sol:57-69`: OpenZeppelin storage-based `nonReentrant` guard on `operate()`.
    - `Exchange.sol:64-84`: `transferIn` assumes nominal `deltaWei` delivery (no fee-on-transfer balance check)
      → solvency requires `tier0Safe` (`feeBps = 0`) underlying market tokens.
    - `LiquidateOrVaporizeImpl.sol:164-181, 296-313`: `SafeExternalCallback` bounded by `callbackGasLimit`;
      `OperationImpl.sol:305`: `CallImpl.call` invokes external `ICallee` inside `operate()` before `_verifyFinalState`.
    - `LiquidateOrVaporizeImpl.sol:191-372`: `vaporize` consumes excess reserves first, then socializes bad debt.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Dolomite.Global

namespace Evm.Protocols.Dolomite
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Dolomite virtual-balance isolated margin market receipts. -/
def specDolomiteReceipt : TokenSpec :=
  { tokenAddr := addr 0xD010
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Dolomite (`DolomiteMargin.sol`). -/
structure DolomiteCallSpec where
  hardfork                      : HardforkConfig := HardforkConfig.cancun
  receiptTokenSpec              : TokenSpec      := specDolomiteReceipt
  receiptTokenRiskTier          : RiskTier       := classifyToken specDolomiteReceipt
  requiredUnderlyingTier        : RiskTier       := .tier0Safe -- `Exchange.sol:64-84`: no fee-on-transfer check
  usesStorageReentrancyGuard    : Bool           := true       -- `Operation.sol:62`: `nonReentrant`
  hasReadOnlyReentrancySurface  : Bool           := true       -- `OperationImpl.sol:305`: `ICallee` before `_verifyFinalState`
  vaporizeSocializesBadDebt     : Bool           := true       -- `LiquidateOrVaporizeImpl.sol:191-372`
  preservesSolvency             : ∀ (init : DolomiteWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepOperate stepLiquidateVaporize) s → GlobalInv s
  frameOperatePreservesConfig   : ∀ s a s', stepOperate s a = .ok s' →
    s'.marginRatioBps = s.marginRatioBps ∧ s'.collPrice = s.collPrice ∧ s'.token = s.token
  frameLiqVapPreservesConfig    : ∀ s a s', stepLiquidateVaporize s a = .ok s' →
    s'.marginRatioBps = s.marginRatioBps ∧ s'.token = s.token

private theorem dolomite_frame_operate_config (s : DolomiteWorld) (a : OperateAction) (s' : DolomiteWorld)
    (hStep : stepOperate s a = .ok s') :
    s'.marginRatioBps = s.marginRatioBps ∧ s'.collPrice = s.collPrice ∧ s'.token = s.token := by
  cases a <;> (simp only [stepOperate] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

private theorem dolomite_frame_liqvap_config (s : DolomiteWorld) (a : LiqVapAction) (s' : DolomiteWorld)
    (hStep : stepLiquidateVaporize s a = .ok s') :
    s'.marginRatioBps = s.marginRatioBps ∧ s'.token = s.token := by
  cases a <;> (simp only [stepLiquidateVaporize] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

/-- Canonical verified `DolomiteCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop105`. -/
def canonicalDolomiteCallSpec : DolomiteCallSpec where
  preservesSolvency           := dolomite_solvency_inductive
  frameOperatePreservesConfig := dolomite_frame_operate_config
  frameLiqVapPreservesConfig  := dolomite_frame_liqvap_config

/-- Hardfork (`Cancun`) & security-boundary classification for Dolomite (`DolomiteMargin.sol`). -/
theorem dolomite_risk_classification :
    canonicalDolomiteCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalDolomiteCallSpec.hardfork ∧
    canonicalDolomiteCallSpec.receiptTokenRiskTier = .tier0Safe ∧
    canonicalDolomiteCallSpec.requiredUnderlyingTier = .tier0Safe ∧
    canonicalDolomiteCallSpec.usesStorageReentrancyGuard = true ∧
    canonicalDolomiteCallSpec.hasReadOnlyReentrancySurface = true ∧
    canonicalDolomiteCallSpec.vaporizeSocializesBadDebt = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop105`:
    undercollateralized `vaporize` with zero protocol excess socializes `500` wei of unbacked debt
    across suppliers (`totalSupplyWei: 1_000 → 500`), causing full supplier withdrawal to revert. -/
theorem dolomite_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      GlobalInv witnessDolomiteState ∧
      stepOperate witnessDolomiteState (.borrow bobAddr 800) = .ok s1 ∧
      stepLiquidateVaporize s1 (.oracleUpdate 3_000) = .ok s2 ∧
      isCollateralized s2 bobAddr = false ∧
      stepLiquidateVaporize s2 (.liquidate bobAddr 300 1_000) = .ok s3 ∧
      isVaporizable s3 bobAddr = true ∧ excessTokens s3 = 0 ∧
      stepLiquidateVaporize s3 (.vaporize bobAddr 500) = .ok s4 ∧
      Reachable (dolomiteSystem (· = witnessDolomiteState)) s4 ∧ GlobalInv s4 ∧
      s4.totalSupplyWei = 500 ∧ s4.actualBal = 500 ∧ s4.userSupplyWei aliceAddr = 1_000 ∧
      stepOperate s4 (.withdraw aliceAddr 1_000) = .error (.Revert "InsufficientSupply") :=
  counterexample_dolomite_vaporize_socializes_debt_seam

end Evm.Protocols.Dolomite
