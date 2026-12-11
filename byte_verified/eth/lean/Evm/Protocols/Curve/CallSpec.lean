/-
  Evm/Protocols/Curve/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Curve (`StableSwap-NG`)

  Exports `CurveCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`CurveStableSwapNG.vy`): `@nonreentrant('lock')` guards writes & `get_virtual_price`
  (`L503, 569, 688, 806, 1739`), while `balances`, `get_balances`, `get_p`, `calc_withdraw_one_coin`
  (`L1427, 1716, 1787, 1799`) & legacy Curve `get_virtual_price()` LACK the lock, exposing Read-Only Reentrancy.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Curve.Global

namespace Evm.Protocols.Curve
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Curve StableSwap-NG. -/
structure CurveCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  token0Spec               : TokenSpec      := specWeth
  token1Spec               : TokenSpec      := specWstEth
  token0RiskTier           : RiskTier       := classifyToken specWeth
  token1RiskTier           : RiskTier       := classifyToken specWstEth
  hasReentrancyLock        : Bool           := true -- `@nonreentrant('lock')` (`L503, 569, 688, 806`)
  readOnlyReentrancyOnView : Bool           := true -- unguarded views / legacy `get_virtual_price()` mid-callback
  rebasingDonationRisk     : Bool           := true -- `CurveStableSwapNG.vy:1744-1745` donation warning
  requiresSafeErc20Pair    : Bool           := true -- `isSafeErc20` required for strict reserve solvency

def canonicalCurveCallSpec : CurveCallSpec := {}

/-- Pinned to `HardforkConfig.cancun`, canonical WETH/wstETH pair is `tier0Safe` (`isSafeErc20`),
    enforces write-lock, and explicitly flags `readOnlyReentrancyOnView = true`. -/
theorem curve_risk_classification :
    canonicalCurveCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCurveCallSpec.token0RiskTier = .tier0Safe ∧
    canonicalCurveCallSpec.token1RiskTier = .tier0Safe ∧
    isSafeErc20 canonicalCurveCallSpec.token0Spec ∧
    isSafeErc20 canonicalCurveCallSpec.token1Spec ∧
    canonicalCurveCallSpec.hasReentrancyLock = true ∧
    canonicalCurveCallSpec.readOnlyReentrancyOnView = true := by
  exact ⟨rfl, rfl, rfl, (tier0_implies_safe_and_immutable _ rfl).1,
    (tier0_implies_safe_and_immutable _ rfl).1, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`remove_liquidity` round-trip)**:
    Completed `enterRemoveLiquidity` -> `resumeRemoveLiquidity` preserves `GlobalInv`, restores
    `locked = false`, `callStack = []`, `balances0 + balances1 ≥ totalLpSupply`, and leaves
    `amplificationA`, `feeBps` unchanged. -/
theorem curve_remove_liquidity_call_spec (s s1 s2 : CurveWorld)
    (caller : Address) (burnAmt minOut0 minOut1 : Nat) (hInv : GlobalInv s)
    (h1 : stepRemoveReentrancy s (.enterRemoveLiquidity caller burnAmt minOut0 minOut1) = .ok s1)
    (h2 : stepRemoveReentrancy s1 .resumeRemoveLiquidity = .ok s2) :
    GlobalInv s2 ∧ s2.locked = false ∧ s2.callStack = [] ∧
    s2.balances0 + s2.balances1 ≥ s2.totalLpSupply ∧
    s2.totalLpSupply = s.totalLpSupply - burnAmt ∧
    s2.amplificationA = s.amplificationA ∧ s2.feeBps = s.feeBps := by
  have hInv1 := stepRemoveReentrancy_preserves_inv s _ s1 hInv h1
  have hInv2 := stepRemoveReentrancy_preserves_inv s1 _ s2 hInv1 h2
  unfold stepRemoveReentrancy at h1
  have ⟨_, h1⟩ := ite_err_eq_ok h1; have ⟨_, h1⟩ := ite_err_eq_ok h1
  have ⟨_, h1⟩ := ite_err_eq_ok h1; have ⟨_, h1⟩ := ite_err_eq_ok h1
  dsimp only at h1
  split at h1
  · simp at h1
  · injection h1 with hs1; subst hs1
    unfold stepRemoveReentrancy at h2; have ⟨_, h2⟩ := ite_err_eq_ok h2
    split at h2
    · have ⟨_, h2⟩ := ite_err_eq_ok h2
      injection h2 with hs2; subst hs2
      have ⟨_, _, _, hSolv⟩ := hInv2.2.2.2.2.1 rfl
      exact ⟨hInv2, rfl, rfl, hSolv, rfl, rfl, rfl⟩
    · simp at h2

/-- **Reentrancy & Read-Only Reentrancy Boundary**:
    Mid-`remove_liquidity` (`s1.locked = true`), writes & guarded `get_virtual_price()` revert
    (`"REENTRANT"`), while unguarded `getVirtualPriceView` reads a `2x` inflated virtual price. -/
theorem curve_read_only_reentrancy_boundary :
    ∃ (s0 s1 : CurveWorld),
      Reachable curveSystem s0 ∧ Reachable curveSystem s1 ∧ s1.locked = true ∧
      getVirtualPriceView s1 = 2 * PRECISION ∧
      getVirtualPriceView s1 > getVirtualPriceView s0 ∧
      (∀ act, stepSwapAdd s1 act = .error (.Revert "REENTRANT")) ∧
      getVirtualPriceGuarded s1 = .error (.Revert "REENTRANT") := by
  rcases counterexample_curve_read_only_reentrancy_virtual_price with
    ⟨s0, s1, hr0, hr1, hl, _, h2, hgt, hblk, hgrd⟩
  exact ⟨s0, s1, hr0, hr1, hl, h2, hgt, hblk, hgrd⟩

end Evm.Protocols.Curve
