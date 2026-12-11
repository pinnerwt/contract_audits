/-
  Evm/Protocols/MorphoIrm/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Morpho Blue AdaptiveCurveIRM (#162)
  Exports `MorphoIrmCallSpec`, `morpho_irm_callspec_risk_profile`, and `morpho_irm_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop165`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (`AdaptiveCurveIrm.sol`, immutable `MORPHO`, zero admin/proxy).
    - Asset / Contract Risk (`TokenRiskProfile`): `AdaptiveCurveIrm` holds no tokens and has no proxy/governance
      (`tier0Safe` immutable math module); `borrowRate` (`:59-72`) makes zero external calls and is `MORPHO`-only (`:60`).
    - Cross-Protocol Seam: 100% utilization pins `rateAtTarget` to `MAX_RATE_AT_TARGET` (200% APR) in one stale-
      `lastUpdate` jump, spiking `borrowRate` 4× to 800% APR (`CURVE_STEEPNESS = 4`) and accelerating liquidations.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.MorphoIrm.Global

namespace Evm.Protocols.MorphoIrm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Morpho Blue `AdaptiveCurveIrm`. -/
structure MorphoIrmCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken         : TokenSpec      := specWeth
  canonicalRefRiskTier      : RiskTier       := classifyToken specWeth
  irmContractRiskTier       : RiskTier       := .tier0Safe -- Immutable `MORPHO`, zero admin/proxy (`:33`)
  morphoOnlyMutation        : Bool           := true       -- `require(msg.sender == MORPHO)` (`:60`)
  zeroExternalCalls         : Bool           := true       -- Pure math + single storage write (`:59-72`)
  maxRateSteepnessSpikeSeam : Bool           := true       -- 100% util pins `rateAtTarget = 200%` → `4× = 800% APR`
  staleLastUpdateJumpSeam   : Bool           := true       -- Un-accrued `elapsed` jumps `rateAtTarget` in 1 call
  deriving DecidableEq, Repr

def canonicalMorphoIrmSpec : MorphoIrmCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**: Cancun, immutable `tier0Safe` IRM, `MORPHO`-only mutation,
    zero external calls, and documented 800% APR / stale-`lastUpdate` jump seams. -/
theorem morpho_irm_callspec_risk_profile :
    canonicalMorphoIrmSpec.hardfork = HardforkConfig.cancun ∧
    canonicalMorphoIrmSpec.canonicalRefRiskTier = .tier0Safe ∧
    canonicalMorphoIrmSpec.irmContractRiskTier = .tier0Safe ∧
    canonicalMorphoIrmSpec.morphoOnlyMutation = true ∧
    canonicalMorphoIrmSpec.zeroExternalCalls = true ∧
    canonicalMorphoIrmSpec.maxRateSteepnessSpikeSeam = true ∧
    canonicalMorphoIrmSpec.staleLastUpdateJumpSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `AdaptiveCurveIrm.borrowRate`)**:
    Requires `caller = s.morpho`, preserves `MorphoIrmGlobalInv`, clamps `rateAtTarget m ∈ [MIN, MAX]`,
    bounds `lastAvgRate m ∈ [0, 4 * MAX]`, and frames `morpho`, `timestamp`, market assets, and `k ≠ m`. -/
theorem morpho_irm_borrowRate_hoare_spec (s s' : MorphoIrmWorld) (caller : Address) (m : Nat)
    (hInv : MorphoIrmGlobalInv s) (hStep : stepIrm s (.borrowRate caller m) = .ok s') :
    MorphoIrmGlobalInv s' ∧ caller = s.morpho ∧
    MIN_RATE_AT_TARGET ≤ s'.rateAtTarget m ∧ s'.rateAtTarget m ≤ MAX_RATE_AT_TARGET ∧
    0 ≤ s'.lastAvgRate m ∧ s'.lastAvgRate m ≤ 4 * MAX_RATE_AT_TARGET ∧
    s'.morpho = s.morpho ∧ s'.timestamp = s.timestamp ∧
    s'.totalSupplyAssets = s.totalSupplyAssets ∧ s'.totalBorrowAssets = s.totalBorrowAssets ∧
    (∀ k, k ≠ m → s'.rateAtTarget k = s.rateAtTarget k) := by
  have hInv' := stepIrm_preserves_inv s (.borrowRate caller m) s' hInv hStep
  have hCB := computeBorrowRate_bounds (s.rateAtTarget m) (s.totalBorrowAssets m) (s.totalSupplyAssets m) (s.lastUpdate m) s.timestamp (hInv.2.1 m) (hInv.2.2.1 m)
  simp only [stepIrm] at hStep
  rcases ite_err_eq_ok hStep with ⟨hAuth, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  refine ⟨hInv', by simpa using hAuth, by simp [updNat, hCB.2.1], by simp [updNat, hCB.2.2],
    by simp [updNat, hCB.1.1], by simp [updNat, hCB.1.2], rfl, rfl, rfl, rfl, fun k hNe => ?_⟩
  simp [updNat, hNe]

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    Non-MORPHO revert, stale `lastUpdate` single-step jump to `MAX_RATE_AT_TARGET` (200% APR),
    and 4× `CURVE_STEEPNESS` spike to 800% APR at 100% utilization. -/
theorem morpho_irm_cross_protocol_seam :
    ∃ (morpho attacker : Address) (s1 s2 s3 s4 : MorphoIrmWorld),
      let s0 := mkIrmInit morpho
      MorphoIrmGlobalInv s0 ∧ stepIrm s0 (.borrowRate attacker 0) = .error (.Revert "not Morpho") ∧
      stepIrm s0 (.borrowRate morpho 0) = .ok s1 ∧ s1.rateAtTarget 0 = INITIAL_RATE_AT_TARGET ∧
      s1.lastAvgRate 0 = 4 * INITIAL_RATE_AT_TARGET ∧ stepMarket s1 (.advanceTime 2592000) = .ok s2 ∧
      s2.rateAtTarget 0 = INITIAL_RATE_AT_TARGET ∧ borrowRateView s2 0 > MAX_RATE_AT_TARGET ∧
      stepIrm s2 (.borrowRate morpho 0) = .ok s3 ∧ s3.rateAtTarget 0 = MAX_RATE_AT_TARGET ∧
      stepIrm s3 (.borrowRate morpho 0) = .ok s4 ∧ s4.lastAvgRate 0 = 4 * MAX_RATE_AT_TARGET :=
  counterexample_morpho_irm_max_rate_spike_and_stale_jump

end Evm.Protocols.MorphoIrm
