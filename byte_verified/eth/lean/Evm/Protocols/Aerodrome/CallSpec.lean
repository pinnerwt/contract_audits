/-
  Evm/Protocols/Aerodrome/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Aerodrome Slipstream
  Exports `AeroCallSpec` (pinned to `HardforkConfig.cancun`) and `aerodrome_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`CLPool.sol:53-86, 121-132, 455-591, 675-907, 969-1033`):
    - Concentrated-liquidity AMM with `slot0.unlocked` reentrancy guard (`LOK`, `CLPool.sol:121-126, 686`)
    - Gauge fee split (`calculateFees`, :969-1015) & 1-wei retention in `collectFees` (:1018-1033)
    - Callback balance checks (`M0`/`M1`, `IIA`, `F0`/`F1`) reject FoT/rebasing tokens; `slot0` spot price manipulable
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Aerodrome.Global

namespace Evm.Protocols.Aerodrome
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Aerodrome Slipstream (`CLPool.sol`). -/
structure AeroCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  token0Spec            : TokenSpec      := specWeth
  token1Spec            : TokenSpec      := specWstEth
  riskTier0             : RiskTier       := classifyToken specWeth
  riskTier1             : RiskTier       := classifyToken specWstEth
  reentrancyGuard       : Bool           := true  -- `slot0.unlocked` (`LOK`, `CLPool.sol:121-126, 686`)
  callbackBalanceChecks : Bool           := true  -- `M0`/`M1`, `IIA`, `F0`/`F1`
  fotCompatible         : Bool           := false -- FoT/rebasing tokens break callback balance checks
  spotOracleSafe        : Bool           := false -- `slot0.sqrtPriceX96` manipulable in 1 tx (use `observe()`)
  preservesPool         : ∀ s a s', GlobalInv s → stepPool s a = .ok s' → GlobalInv s'
  preservesGaugeFees    : ∀ s a s', GlobalInv s → stepGaugeFees s a = .ok s' → GlobalInv s'
  preservesSolvency     : ∀ s, Reachable aeroSystem s → GlobalInv s

def canonicalAeroCallSpec : AeroCallSpec where
  preservesPool      := stepPool_preserves_inv
  preservesGaugeFees := stepGaugeFees_preserves_inv
  preservesSolvency  := aerodrome_solvency_inductive

/-- Hardfork & token-risk classification (`Cancun`, `tier0Safe`, `LOK`, FoT & spot-oracle flags). -/
theorem aerodrome_risk_classification :
    canonicalAeroCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAeroCallSpec.hardfork ∧
    canonicalAeroCallSpec.riskTier0 = .tier0Safe ∧
    canonicalAeroCallSpec.riskTier1 = .tier0Safe ∧
    isSafeErc20 canonicalAeroCallSpec.token0Spec ∧
    isSafeErc20 canonicalAeroCallSpec.token1Spec ∧
    canonicalAeroCallSpec.reentrancyGuard = true ∧
    canonicalAeroCallSpec.fotCompatible = false ∧
    canonicalAeroCallSpec.spotOracleSafe = false :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`collectFees`)**: preserves `GlobalInv`, enforces `onlyGauge`,
    preserves `reserve ≥ gaugeFees`, and leaves `sqrtPriceX96`, `liquidity`, `token0`, `token1` unchanged. -/
theorem aerodrome_collectFees_call_spec (s s' : AeroWorld) (caller : Address)
    (hInv : GlobalInv s) (hStep : stepGaugeFees s (.collectFees caller) = .ok s') :
    GlobalInv s' ∧ caller = s.gauge ∧ s'.unlocked = true ∧
    s'.reserve0 ≥ s'.gaugeFees0 ∧ s'.reserve1 ≥ s'.gaugeFees1 ∧
    s'.sqrtPriceX96 = s.sqrtPriceX96 ∧ s'.liquidity = s.liquidity ∧
    s'.token0 = s.token0 ∧ s'.token1 = s.token1 := by
  have hInv' := stepGaugeFees_preserves_inv s (.collectFees caller) s' hInv hStep
  unfold stepGaugeFees at hStep; have ⟨hNotLocked, hStep⟩ := ite_err_eq_ok hStep
  have ⟨hGauge, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  have hUnlTrue : s.unlocked = true := by cases hu : s.unlocked <;> simp_all
  have ⟨_, hr0, hr1⟩ := hInv'.2.2.2.2.2.2.2.1 hUnlTrue
  exact ⟨hInv', by simp_all, hUnlTrue, by omega, by omega, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy Boundary**: Inside `flash` (`s1.unlocked = false`), all pool/flash/fee calls revert `'LOK'`. -/
theorem aerodrome_reentrancy_boundary (s s1 : AeroWorld) (a0 a1 : Nat)
    (h1 : stepGaugeFees s (.enterFlash a0 a1) = .ok s1) :
    s1.unlocked = false ∧ (∀ act, stepPool s1 act = .error (.Revert "LOK")) ∧
    (∀ b0 b1, stepGaugeFees s1 (.enterFlash b0 b1) = .error (.Revert "LOK")) ∧
    (∀ c, stepGaugeFees s1 (.collectFees c) = .error (.Revert "LOK")) := by
  unfold stepGaugeFees at h1; have ⟨_, h1⟩ := ite_err_eq_ok h1
  have ⟨_, h1⟩ := ite_err_eq_ok h1; have ⟨_, h1⟩ := ite_err_eq_ok h1
  injection h1 with hs1; subst hs1; exact ⟨rfl, aerodrome_lock_blocks_reentrancy _ rfl⟩

/-- **Cross-Protocol Seam Boundary** exported for `Evm.Ecosystem.CrossProtocolTop45`:
    FoT/rebasing callback shortfall (`M0`/`IIA`) + 1-tx spot `slot0.sqrtPriceX96` manipulation. -/
theorem aerodrome_cross_protocol_seam :
    (∃ s : AeroWorld, s.unlocked = true ∧ s.token0.flags.feeBps = 100 ∧
      stepPool s (.mint (addr 1) 100 1000 0 1000 0) = .error (.Revert "M0") ∧
      stepPool s (.swap true 1000 3 10 1000 (MIN_SQRT_RATIO + 1)) = .error (.Revert "IIA")) ∧
    (∃ s s' : AeroWorld, Reachable aeroSystem s ∧ GlobalInv s ∧
      stepPool s (.swap true 1000 3 1 1000 (MIN_SQRT_RATIO + 1)) = .ok s' ∧
      s'.sqrtPriceX96 * 10 ≤ s.sqrtPriceX96) :=
  counterexample_aerodrome_spot_price_and_fot_seam

end Evm.Protocols.Aerodrome
