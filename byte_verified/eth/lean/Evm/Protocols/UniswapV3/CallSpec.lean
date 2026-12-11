/-
  Evm/Protocols/UniswapV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Uniswap V3

  Exports `UniV3CallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`UniswapV3Pool.sol`, `FullMath.sol`, `TickMath.sol`):
  immutable concentrated-liquidity AMM with `lock` reentrancy guard (`LOK`), callback-enforced
  balance checks (`M0`/`M1`/`IIA`/`F0`/`F1`), incompatible with fee-on-transfer/rebasing tokens,
  and single-block manipulable `slot0.sqrtPriceX96` (downstream consumers MUST use `observe()` TWAP).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.UniswapV3.Global

namespace Evm.Protocols.UniswapV3

open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Uniswap V3 Pool. -/
structure UniV3CallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  token0Spec            : TokenSpec      := specWeth
  token1Spec            : TokenSpec      := specWstEth
  riskTier0             : RiskTier       := classifyToken specWeth
  riskTier1             : RiskTier       := classifyToken specWstEth
  reentrancyGuard       : Bool           := true  -- `slot0.unlocked` (`LOK`, `UniswapV3Pool.sol:104-109, 607`)
  callbackBalanceChecks : Bool           := true  -- `M0`/`M1` (:483-484), `IIA` (:777,783), `F0`/`F1` (:813-814)
  fotCompatible         : Bool           := false -- fee-on-transfer / rebasing tokens break callback checks
  spotOracleSafe        : Bool           := false -- `slot0.sqrtPriceX96` manipulable in 1 tx (use `observe()` TWAP)

def canonicalUniV3CallSpec : UniV3CallSpec := {}

/-- Canonical WETH/wstETH Uniswap V3 pool is pinned to `HardforkConfig.cancun`, uses `tier0Safe`
    assets (`isSafeErc20`), enforces `LOK`, and explicitly flags `fotCompatible = false` and
    `spotOracleSafe = false`. -/
theorem univ3_risk_classification :
    canonicalUniV3CallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalUniV3CallSpec.riskTier0 = .tier0Safe ∧
    canonicalUniV3CallSpec.riskTier1 = .tier0Safe ∧
    isSafeErc20 canonicalUniV3CallSpec.token0Spec ∧
    isSafeErc20 canonicalUniV3CallSpec.token1Spec ∧
    canonicalUniV3CallSpec.reentrancyGuard = true ∧
    canonicalUniV3CallSpec.spotOracleSafe = false := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`flash` round-trip)**: preserves `GlobalInv`, restores
    `unlocked = true` & `flashFrame = none`, increases reserves by at least `fee0`/`fee1`,
    and leaves `liquidity`, `sqrtPriceX96`, `totalOwed0`, `totalOwed1` unchanged. -/
theorem univ3_flash_call_spec (s s1 s2 : UniV3World) (a0 a1 p0 p1 : Nat)
    (hInv : GlobalInv s)
    (h1 : stepFlash s (.enterFlash a0 a1) = .ok s1)
    (h2 : stepFlash s1 (.resumeFlash p0 p1) = .ok s2) :
    GlobalInv s2 ∧ s2.unlocked = true ∧ s2.flashFrame = none ∧
    s2.reserve0 ≥ s.reserve0 + mulDivRoundingUp a0 s.feePips FEE_DENOM ∧
    s2.reserve1 ≥ s.reserve1 + mulDivRoundingUp a1 s.feePips FEE_DENOM ∧
    s2.liquidity = s.liquidity ∧ s2.sqrtPriceX96 = s.sqrtPriceX96 ∧
    s2.totalOwed0 = s.totalOwed0 ∧ s2.totalOwed1 = s.totalOwed1 := by
  have hInv1 := stepFlash_preserves_inv s (.enterFlash a0 a1) s1 hInv h1
  have hInv2 := stepFlash_preserves_inv s1 (.resumeFlash p0 p1) s2 hInv1 h2
  have ⟨hr0, hr1⟩ := univ3_flash_preserves_or_increases_reserves s s1 s2 a0 a1 p0 p1 h1 h2
  unfold stepFlash at h1
  have ⟨_, h1⟩ := ite_err_eq_ok h1; have ⟨_, h1⟩ := ite_err_eq_ok h1
  have ⟨_, h1⟩ := ite_err_eq_ok h1; injection h1 with hs1; subst hs1
  unfold stepFlash at h2; simp only [] at h2
  have ⟨_, h2⟩ := ite_err_eq_ok h2; have ⟨_, h2⟩ := ite_err_eq_ok h2
  injection h2 with hs2; subst hs2
  exact ⟨hInv2, rfl, rfl, hr0, hr1, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy Boundary**: While inside a `flash` callback (`s1.unlocked = false`), all pool
    entry points (`mint`/`burn`/`collect`/`swap`) and nested `enterFlash` revert with `'LOK'`. -/
theorem univ3_reentrancy_boundary (s s1 : UniV3World) (a0 a1 : Nat)
    (h1 : stepFlash s (.enterFlash a0 a1) = .ok s1) :
    s1.unlocked = false ∧
    (∀ act, stepPool s1 act = .error (.Revert "LOK")) ∧
    (∀ b0 b1, stepFlash s1 (.enterFlash b0 b1) = .error (.Revert "LOK")) := by
  unfold stepFlash at h1
  have ⟨_, h1⟩ := ite_err_eq_ok h1; have ⟨_, h1⟩ := ite_err_eq_ok h1
  have ⟨_, h1⟩ := ite_err_eq_ok h1; injection h1 with hs1; subst hs1
  exact ⟨rfl, univ3_lock_blocks_reentrancy _ rfl⟩

/-- **Cross-Protocol Seams Boundary**:
    (1) Fee-on-transfer tokens revert standard `mint` (`M0`) and `swap` (`IIA`) callbacks;
    (2) Single-tx permissionless `swap` manipulates `slot0.sqrtPriceX96` by >10x, breaking
        downstream lending protocols that read spot price instead of `observe()` TWAP. -/
theorem univ3_cross_protocol_seams :
    (∃ s, s.unlocked = true ∧ s.token0.flags.feeBps = 100 ∧
      stepPool s (.mint (addr 1) 100 1000 0 1000 0) = .error (.Revert "M0") ∧
      stepPool s (.swap true 1000 10 1000 (MIN_SQRT_RATIO + 1)) = .error (.Revert "IIA")) ∧
    (∃ s s', Reachable univ3System s ∧ GlobalInv s ∧
      stepPool s (.swap true 1000 1 1000 (MIN_SQRT_RATIO + 1)) = .ok s' ∧
      s'.sqrtPriceX96 * 10 ≤ s.sqrtPriceX96) :=
  ⟨counterexample_univ3_fot_shortfall, counterexample_univ3_spot_price_manipulable⟩

end Evm.Protocols.UniswapV3
