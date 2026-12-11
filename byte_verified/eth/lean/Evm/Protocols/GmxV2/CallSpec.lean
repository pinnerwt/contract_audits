/-
  Evm/Protocols/GmxV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for GMX V2
  Exports `GmxV2CallSpec` (pinned to `HardforkConfig.cancun`) and `gmxv2_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65` (`MarketUtils.sol:298-1876`, `DecreasePositionUtils.sol:63-372`,
  `AdlUtils.sol:86-140`, `Bank.sol:34-97`): immutable core `Bank`/`DataStore` with role-gated
  `RoleModule` controllers, feature-flag pausable, reentrancy-guarded handlers, solvency requires `isSafeErc20`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.GmxV2.Global

namespace Evm.Protocols.GmxV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for GMX V2 (`MarketUtils.sol` + `DecreasePositionUtils.sol` + `Bank.sol`). -/
structure GmxV2CallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  isUpgradeable          : Bool           := false      -- Immutable `Bank`/`DataStore`, role-gated controllers (`Bank.sol:13-20`)
  pausable               : Bool           := true       -- Feature-disabled flags in `DataStore` (`MarketUtils.sol:256`)
  hasReentrancyGuard     : Bool           := true       -- `onlyController` (`Bank.sol:38`) + handler `nonReentrant`
  requiredTokenTier      : RiskTier       := .tier0Safe -- Pool solvency requires `isSafeErc20`
  preservesSolvency      : ∀ (init : GmxV2World → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepLp stepTradeAdl) s → GlobalInv s
  frameLpPreservesConfig : ∀ s a s', stepLp s a = .ok s' →
    s'.openInterestLong = s.openInterestLong ∧ s'.openInterestShort = s.openInterestShort ∧
    s'.reserveFactorBps = s.reserveFactorBps ∧ s'.adlThresholdBps = s.adlThresholdBps ∧
    s'.traderPnl = s.traderPnl
  frameTradePreservesLp  : ∀ s a s', stepTradeAdl s a = .ok s' →
    s'.lpBal = s.lpBal ∧ s'.reserveFactorBps = s.reserveFactorBps ∧ s'.adlThresholdBps = s.adlThresholdBps

private theorem gmxv2_frame_lp_config (s : GmxV2World) (a : LpAction) (s' : GmxV2World)
    (hStep : stepLp s a = .ok s') :
    s'.openInterestLong = s.openInterestLong ∧ s'.openInterestShort = s.openInterestShort ∧
    s'.reserveFactorBps = s.reserveFactorBps ∧ s'.adlThresholdBps = s.adlThresholdBps ∧
    s'.traderPnl = s.traderPnl := by
  cases a <;> (simp only [stepLp] at hStep; repeat (split at hStep; · contradiction)) <;>
    (split at hStep <;> (repeat (split at hStep; · contradiction)) <;>
      (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

private theorem gmxv2_frame_trade_lp (s : GmxV2World) (a : TradeAdlAction) (s' : GmxV2World)
    (hStep : stepTradeAdl s a = .ok s') :
    s'.lpBal = s.lpBal ∧ s'.reserveFactorBps = s.reserveFactorBps ∧ s'.adlThresholdBps = s.adlThresholdBps := by
  cases a with
  | accruePnl _ =>
    simp only [stepTradeAdl] at hStep; injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
  | _ =>
    simp only [stepTradeAdl] at hStep; repeat (split at hStep; · contradiction)
    split at hStep <;> (repeat (split at hStep; · contradiction)) <;>
      (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩)

/-- Canonical verified `GmxV2CallSpec` instance for `Evm.Ecosystem.CrossProtocolTop65`. -/
def canonicalGmxV2CallSpec : GmxV2CallSpec where
  preservesSolvency      := gmxv2_pool_solvency_inductive
  frameLpPreservesConfig := gmxv2_frame_lp_config
  frameTradePreservesLp  := gmxv2_frame_trade_lp

/-- Hardfork & security-boundary classification (`Cancun`, immutable `Bank`, feature-pausable, reentrancy-guarded). -/
theorem gmxv2_risk_classification :
    canonicalGmxV2CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalGmxV2CallSpec.hardfork ∧
    canonicalGmxV2CallSpec.isUpgradeable = false ∧
    canonicalGmxV2CallSpec.pausable = true ∧
    canonicalGmxV2CallSpec.hasReentrancyGuard = true ∧
    canonicalGmxV2CallSpec.requiredTokenTier = .tier0Safe :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop65`. -/
theorem gmxv2_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 s4 s5 : GmxV2World) (alice bob : Address),
      GlobalInv s₀ ∧ GlobalInv s4 ∧ GlobalInv s5 ∧
      stepLp s₀ (.depositLp alice true 1000) = .ok s1 ∧
      stepTradeAdl s1 (.increasePosition true 800) = .ok s2 ∧
      stepTradeAdl s2 (.accruePnl 900) = .ok s3 ∧
      isAdlTriggered s3.traderPnl s3.poolLongTokens s3.adlThresholdBps = true ∧
      stepTradeAdl s3 (.updateAdlState true) = .ok s4 ∧
      s4.adlEnabledLong = true ∧
      stepTradeAdl s4 (.executeAdl bob true 800) = .ok s5 ∧
      Reachable (compose2 (· = s₀) stepLp stepTradeAdl) s5 ∧
      s5.userBal bob = 500 ∧ s5.userBal bob < 900 ∧ s5.poolLongTokens = 500 :=
  counterexample_gmxv2_adl_and_capped_pnl_seam

end Evm.Protocols.GmxV2
