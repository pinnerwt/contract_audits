/-
  Evm/Protocols/Liquity/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Liquity (`LUSD` CDP)
  Exports `LiquityCallSpec` (pinned to `HardforkConfig.cancun`) and `liquity_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`TroveManager.sol:17, 303-489, 816-995`, `StabilityPool.sol:316-395, 514-645`, `LiquityBase.sol:22-87`):
    - Immutable, governance-free contracts (`TroveManager.sol:17`, `Ownable` renounced after wiring; non-pausable)
    - No `nonReentrant` modifier; relies on native ETH & immutable `LUSDToken` with CEI ordering
    - Recovery Mode (`TCR < 150%`, `LiquityBase.sol:25, 83-87`) allows liquidating troves with `110% <= ICR < TCR`
    - `redeemCollateral` (`TroveManager.sol:816-995`) strips ETH from the lowest-ICR trove >= `MCR = 110%`
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Liquity.Global

namespace Evm.Protocols.Liquity
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Liquity (`TroveManager.sol` + `StabilityPool.sol`). -/
structure LiquityCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  isUpgradeable         : Bool           := false -- Immutable contracts (`TroveManager.sol:17`)
  pausable              : Bool           := false -- Governance-free, no pause circuit breaker
  hasRecoveryMode       : Bool           := true  -- `TCR < CCR (150%)` widens liquidation (`TroveManager.sol:405`)
  hasPermissionlessRedeem : Bool         := true  -- `redeemCollateral` strips lowest-ICR trove (`TroveManager.sol:925`)
  requiredTokenTier     : RiskTier       := .tier0Safe
  preservesTrove        : ∀ s a s', GlobalInv s → stepTrove s a = .ok s' → GlobalInv s'
  preservesLiqRedeem    : ∀ s a s', GlobalInv s → stepLiquidateRedeem s a = .ok s' → GlobalInv s'
  preservesSolvency     : ∀ (init : LiquityWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepTrove stepLiquidateRedeem) s → GlobalInv s
  frameTokenTrove       : ∀ s a s', stepTrove s a = .ok s' → s'.lusdToken = s.lusdToken
  frameTokenLiqRedeem   : ∀ s a s', stepLiquidateRedeem s a = .ok s' → s'.lusdToken = s.lusdToken

private theorem liquity_frame_token_trove (s : LiquityWorld) (a : TroveAction) (s' : LiquityWorld)
    (hStep : stepTrove s a = .ok s') : s'.lusdToken = s.lusdToken := by
  cases a <;> simp only [stepTrove] at hStep
  all_goals repeat (split at hStep <;> first | contradiction | skip)
  all_goals (injection hStep with hEq; subst hEq; rfl)

private theorem liquity_frame_token_liq_redeem (s : LiquityWorld) (a : LiqRedeemAction) (s' : LiquityWorld)
    (hStep : stepLiquidateRedeem s a = .ok s') : s'.lusdToken = s.lusdToken := by
  cases a <;> simp only [stepLiquidateRedeem] at hStep
  all_goals repeat (split at hStep <;> first | contradiction | skip)
  all_goals try (split at hStep <;> first | contradiction | skip)
  all_goals (injection hStep with hEq; subst hEq; rfl)

/-- Canonical verified `LiquityCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop45`. -/
def canonicalLiquityCallSpec : LiquityCallSpec where
  preservesTrove      := stepTrove_preserves
  preservesLiqRedeem  := stepLiquidateRedeem_preserves
  preservesSolvency   := liquity_solvency_inductive
  frameTokenTrove     := liquity_frame_token_trove
  frameTokenLiqRedeem := liquity_frame_token_liq_redeem

/-- Assumption-guarantee bridge: `tier0Safe` LUSD token satisfies `isSafeErc20`. -/
theorem liquity_tier0_implies_safe_token (s : LiquityWorld)
    (hTok : classifyToken s.lusdToken = .tier0Safe) :
    isSafeErc20 s.lusdToken :=
  (tier0_implies_safe_and_immutable s.lusdToken hTok).1

/-- Hardfork & security-boundary classification (`Cancun`, immutable, non-pausable, Recovery Mode + redemptions). -/
theorem liquity_risk_classification :
    canonicalLiquityCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalLiquityCallSpec.hardfork ∧
    canonicalLiquityCallSpec.isUpgradeable = false ∧
    canonicalLiquityCallSpec.pausable = false ∧
    canonicalLiquityCallSpec.hasRecoveryMode = true ∧
    canonicalLiquityCallSpec.hasPermissionlessRedeem = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop45`. -/
theorem liquity_cross_protocol_seam :
    ∃ (s₀ s₁ s₂ : LiquityWorld) (alice bob : Address),
      GlobalInv s₀ ∧
      s₀.tcrBps < CCR_BPS ∧
      computeCRBps (s₀.troveEth alice) (s₀.troveDebt alice) s₀.ethPrice ≥ MCR_BPS ∧
      stepLiquidateRedeem s₀ (.liquidate alice) = .ok s₁ ∧
      s₁.troveEth alice = 0 ∧ s₁.troveDebt alice = 0 ∧ s₁.surplusEth = 20000 ∧
      stepLiquidateRedeem s₁ (.redeemCollateral bob 4000) = .ok s₂ ∧
      s₂.troveEth bob < s₁.troveEth bob :=
  counterexample_liquity_recovery_mode_liquidation_seam

end Evm.Protocols.Liquity
