/-
  Evm/Protocols/CoolerLoans/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Cooler Loans (`MonoCooler`)
  Exports `CoolerCallSpec` (pinned to `HardforkConfig.cancun`) and `cooler_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`policies/cooler/MonoCooler.sol:41, 93-96, 154, 599-674, 681-724`):
    - Non-proxy Olympus V3 `Policy` (`MonoCooler.sol:41`) with governance-swappable `ltvOracle` & `treasuryBorrower`
    - Independent `borrowsPaused` & `liquidationsPaused` emergency circuit breakers (`MonoCooler.sol:93-96, 704-713`)
    - No `nonReentrant` guard; relies on callback-free 18dp gOHM (`_COLLATERAL_TOKEN`) and trusted Olympus modules
    - Full-position liquidation (`MonoCooler.sol:633-642`) wipes 100% of collateral once compound interest crosses `liquidationLtv`
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CoolerLoans.Global

namespace Evm.Protocols.CoolerLoans
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Cooler Loans (Olympus V3 `MonoCooler.sol`). -/
structure CoolerCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  isUpgradeable           : Bool           := false -- Non-proxy `Policy` (`MonoCooler.sol:41`)
  pausable                : Bool           := true  -- `borrowsPaused` / `liquidationsPaused` (`MonoCooler.sol:93-96`)
  hasReentrancyGuard      : Bool           := false -- Relies on callback-free gOHM & modules (`MonoCooler.sol:41, 632`)
  fullPositionLiquidation : Bool           := true  -- `delete allAccountState[account]` (`MonoCooler.sol:642`)
  requiredTokenTier       : RiskTier       := .tier0Safe
  preservesBorrower       : ∀ s a s', GlobalInv s → stepBorrower s a = .ok s' → GlobalInv s'
  preservesRateLiq        : ∀ s a s', GlobalInv s → stepRateLiq s a = .ok s' → GlobalInv s'
  preservesSolvency       : ∀ (init : CoolerWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepBorrower stepRateLiq) s → GlobalInv s
  frameTokenBorrower      : ∀ s a s', stepBorrower s a = .ok s' → s'.collToken = s.collToken
  frameTokenRateLiq       : ∀ s a s', stepRateLiq s a = .ok s' → s'.collToken = s.collToken

private theorem cooler_frame_token_borrower (s : CoolerWorld) (a : BorrowerAction) (s' : CoolerWorld)
    (hStep : stepBorrower s a = .ok s') : s'.collToken = s.collToken := by
  cases a <;> simp only [stepBorrower] at hStep
  all_goals repeat (split at hStep <;> first | contradiction | skip)
  all_goals (injection hStep with hEq; subst hEq; rfl)

private theorem cooler_frame_token_rate_liq (s : CoolerWorld) (a : RateLiqAction) (s' : CoolerWorld)
    (hStep : stepRateLiq s a = .ok s') : s'.collToken = s.collToken := by
  cases a <;> simp only [stepRateLiq] at hStep
  all_goals repeat (split at hStep <;> first | contradiction | skip)
  all_goals (injection hStep with hEq; subst hEq; rfl)

/-- Canonical verified `CoolerCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop45`. -/
def canonicalCoolerCallSpec : CoolerCallSpec where
  preservesBorrower  := stepBorrower_preserves
  preservesRateLiq   := stepRateLiq_preserves
  preservesSolvency  := cooler_collateral_solvency_inductive
  frameTokenBorrower := cooler_frame_token_borrower
  frameTokenRateLiq  := cooler_frame_token_rate_liq

/-- Assumption-guarantee bridge: `tier0Safe` collateral token satisfies `isSafeErc20`. -/
theorem cooler_tier0_implies_safe_token (s : CoolerWorld)
    (hColl : classifyToken s.collToken = .tier0Safe) :
    isSafeErc20 s.collToken :=
  (tier0_implies_safe_and_immutable s.collToken hColl).1

/-- Hardfork & security-boundary classification (`Cancun`, pausable, full-position liquidation). -/
theorem cooler_risk_classification :
    canonicalCoolerCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalCoolerCallSpec.hardfork ∧
    canonicalCoolerCallSpec.pausable = true ∧
    canonicalCoolerCallSpec.hasReentrancyGuard = false ∧
    canonicalCoolerCallSpec.fullPositionLiquidation = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop45`. -/
theorem cooler_cross_protocol_seam :
    ∃ (s₀ s₁ s₂ : CoolerWorld) (alice : Address),
      GlobalInv s₀ ∧
      exceedsLiquidationLtv (currentAccountDebt (s₀.userDebt alice) (s₀.userAcc alice) s₀.interestAccumulator)
        (s₀.userColl alice) s₀.liquidationLtv = false ∧
      stepRateLiq s₀ (.batchLiquidate alice) = .error (.Revert "CannotLiquidate") ∧
      stepRateLiq s₀ (.accrueInterest (105 * (RAY / 100))) = .ok s₁ ∧
      s₁.originationLtv = s₀.originationLtv ∧ s₁.liquidationLtv = s₀.liquidationLtv ∧
      exceedsLiquidationLtv (currentAccountDebt (s₁.userDebt alice) (s₁.userAcc alice) s₁.interestAccumulator)
        (s₁.userColl alice) s₁.liquidationLtv = true ∧
      stepRateLiq s₁ (.batchLiquidate alice) = .ok s₂ ∧
      s₀.userColl alice = WAD ∧ s₂.userColl alice = 0 ∧ s₂.userDebt alice = 0 :=
  counterexample_cooler_interest_liquidation_seam

end Evm.Protocols.CoolerLoans
