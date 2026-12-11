/-
  Evm/Protocols/MorphoBlue/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Morpho Blue

  Exports `MorphoCallSpec` pinned to `HardforkConfig.cancun`, permissionless market risk
  assumptions, reentrancy / callback boundaries, and `TokenRiskProfile` requirements
  for cross-protocol composition in `Evm.Ecosystem.CrossProtocol`.
-/

import Evm.Hardforks
import Evm.Runtime.Calls
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.MorphoBlue.Global

namespace Evm.Protocols.MorphoBlue

open Evm.Vm
open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee Call Specification for Morpho Blue (`src/Morpho.sol`). -/
structure MorphoCallSpec where
  /-- Deployed Ethereum hardfork configuration (`cancun` on Ethereum Mainnet). -/
  hardfork               : HardforkConfig := HardforkConfig.cancun
  /-- Morpho Blue has NO global reentrancy guard: `supply`, `repay`, `supplyCollateral`,
      `liquidate`, and `flashLoan` invoke caller callbacks (`Morpho.sol:192,293,317,412,429`)
      AFTER state updates and BEFORE `safeTransferFrom` (CEI-inverted pull pattern). -/
  hasReentrancyGuard     : Bool := false
  /-- Callbacks execute with updated `market[id]` storage before `safeTransferFrom` settles,
      creating a read-only/cross-protocol balance-vs-accounting observation window. -/
  callbackBeforePull     : Bool := true
  /-- `createMarket` (`Morpho.sol:150-164`) is permissionless for token pairs; callers must
      externally verify both `loanToken` and `collToken` satisfy `isSafeErc20`. -/
  permissionlessMarkets  : Bool := true
  /-- Required minimum token risk tier for guaranteed accounting solvency (`SafeMarketInv`). -/
  requiredTokenTier      : RiskTier := .tier0Safe

def morphoMainnetSpec : MorphoCallSpec := {}

/-- **Assumption-Guarantee Precondition** for callers integrating a Morpho Blue market:
    both `loanToken` and `collToken` must be `tier0Safe` (non-rebasing, 0-fee, no hook,
    no blacklist, immutable), or external wrappers (`wstETH` instead of `stETH`) must be used. -/
def morphoMarketCallerAssumes (s : MorphoWorld) : Prop :=
  classifyToken s.loanToken = .tier0Safe ∧
  classifyToken s.collToken = .tier0Safe ∧
  s.lltv < WAD ∧
  s.oraclePrice > 0

/-- **Theorem (Caller Tier-0 Assumption Implies Safe ERC-20 Preconditions)**:
    Any Morpho Blue market using `tier0Safe` tokens (e.g., `WETH` / `wstETH`) automatically
    satisfies the `isSafeErc20` assumptions required by `morpho_safe_solvency_inductive`. -/
theorem morpho_tier0_implies_safe_tokens (s : MorphoWorld)
    (h : morphoMarketCallerAssumes s) :
    isSafeErc20 s.loanToken ∧ isSafeErc20 s.collToken :=
  ⟨(tier0_implies_safe_and_immutable s.loanToken h.1).1,
   (tier0_implies_safe_and_immutable s.collToken h.2.1).1⟩

/-- **Theorem (Morpho Blue Call-Level Postcondition — Market Core)**:
    Any successful `stepMarketCore` call from a `SafeMarketInv` state preserves solvency,
    token safety, and market parameters (`lltv`, `oraclePrice`, `loanToken`, `collToken`). -/
theorem morpho_core_call_spec (s s' : MorphoWorld) (a : MarketCoreAction)
    (hInv : SafeMarketInv s) (hStep : stepMarketCore s a = .ok s') :
    SafeMarketInv s' ∧
    s'.lltv = s.lltv ∧
    s'.oraclePrice = s.oraclePrice ∧
    s'.loanToken = s.loanToken ∧
    s'.collToken = s.collToken := by
  have hInv' := stepMarketCore_preserves s a s' hInv hStep
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals
    cases a <;> simp only [stepMarketCore] at hStep
    all_goals
      repeat (first | split at hStep; contradiction | split at hStep)
      all_goals (injection hStep with hEq; subst hEq; rfl)

/-- **Theorem (Morpho Blue Call-Level Postcondition — Collateral / Liquidate / FlashLoan)**:
    Any successful `stepCollLiqFlash` call from a `SafeMarketInv` state preserves solvency
    and market parameters (`lltv`, `oraclePrice`, `loanToken`, `collToken`). -/
theorem morpho_coll_liq_flash_call_spec (s s' : MorphoWorld) (a : CollLiqFlashAction)
    (hInv : SafeMarketInv s) (hStep : stepCollLiqFlash s a = .ok s') :
    SafeMarketInv s' ∧
    s'.lltv = s.lltv ∧
    s'.oraclePrice = s.oraclePrice ∧
    s'.loanToken = s.loanToken ∧
    s'.collToken = s.collToken := by
  have hInv' := stepCollLiqFlash_preserves s a s' hInv hStep
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals
    cases a <;> simp only [stepCollLiqFlash] at hStep
    all_goals
      repeat (first | split at hStep; contradiction | split at hStep)
      all_goals (injection hStep with hEq; subst hEq; rfl)

/-- **Theorem (Hardfork Pinning)**: `morphoMainnetSpec` is canonically pinned to Cancun. -/
theorem morpho_spec_cancun_canonical :
    morphoMainnetSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical morphoMainnetSpec.hardfork :=
  ⟨rfl, rfl⟩

end Evm.Protocols.MorphoBlue
