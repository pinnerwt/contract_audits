/-
  Evm/Protocols/PancakeSwapV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for PancakeSwap V3

  Exports `PancakeV3CallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`PancakeV3Pool.sol`, Solidity 0.7.6): immutable concentrated-liquidity AMM with
  `slot0.unlocked` lock (`L113-118`), callback settlement (`mint`/`swap`/`flash`), packed `uint32`
  protocol fees (10%-40% of LP fee), and spot `slot0.sqrtPriceX96` mutated before callbacks (`L769-814`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.PancakeSwapV3.Global

namespace Evm.Protocols.PancakeSwapV3

open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def pancakeSafeToken0 : TokenSpec := specWeth
def pancakeSafeToken1 : TokenSpec := specWstEth

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for PancakeSwap V3 Pool. -/
structure PancakeV3CallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  token0Spec            : TokenSpec      := pancakeSafeToken0
  token1Spec            : TokenSpec      := pancakeSafeToken1
  token0RiskTier        : RiskTier       := classifyToken pancakeSafeToken0
  token1RiskTier        : RiskTier       := classifyToken pancakeSafeToken1
  hasReentrancyLock     : Bool           := true  -- `slot0.unlocked` (`PancakeV3Pool.sol:113-118`)
  hasReadOnlyReentrancy : Bool           := true  -- `slot0` / `observe` readable during callbacks (`L769-814`)
  spotPriceManipulable  : Bool           := true  -- `slot0.sqrtPriceX96` shifts in 1 tx; use TWAP `observe()`
  requiresSafeErc20Pair : Bool           := true  -- rebasing / FoT tokens violate reserve accounting
  maxProtocolFeeBps     : Nat            := MAX_PROTOCOL_FEE -- 4000 / 10000 (`L870-871`)

def canonicalPancakeV3CallSpec : PancakeV3CallSpec := {}

/-- Pinned to `HardforkConfig.cancun`, safe canonical pair (`tier0Safe`), and `isSafeErc20` holds. -/
theorem pancakev3_risk_classification :
    canonicalPancakeV3CallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalPancakeV3CallSpec.token0RiskTier = .tier0Safe ∧
    canonicalPancakeV3CallSpec.token1RiskTier = .tier0Safe ∧
    isSafeErc20 canonicalPancakeV3CallSpec.token0Spec ∧
    isSafeErc20 canonicalPancakeV3CallSpec.token1Spec := by
  exact ⟨rfl, rfl, rfl, (tier0_implies_safe_and_immutable _ rfl).1,
    (tier0_implies_safe_and_immutable _ rfl).1⟩

/-- **Postcondition + Frame Condition (`swap`, `zeroForOne = true`)**: preserves `GlobalInv`,
    updates reserves/protocolFees0/sqrtPriceX96, and preserves `feeProtocol0`, `tokensOwed0`, `unlocked`. -/
theorem pancakev3_swap01_call_spec (s s' : PancakeV3World) (caller recipient : Address)
    (amountIn feeAmt amountOut sentIn newSqrtPrice : Nat) (hInv : GlobalInv s)
    (hCall : stepPool s (.swap caller recipient true amountIn feeAmt amountOut sentIn newSqrtPrice) = .ok s') :
    GlobalInv s' ∧
    s'.reserve0 = s.reserve0 + deliveredAmount s.token0 sentIn ∧
    s'.reserve1 = s.reserve1 - amountOut ∧
    s'.protocolFees0 = s.protocolFees0 + (feeAmt * s.feeProtocol0) / PROTOCOL_FEE_DENOMINATOR ∧
    s'.sqrtPriceX96 = newSqrtPrice ∧
    s'.feeProtocol0 = s.feeProtocol0 ∧ s'.tokensOwed0 = s.tokensOwed0 ∧ s'.unlocked = true := by
  have hInv' := stepPool_preserves_inv s _ s' hInv hCall
  unfold stepPool at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; simp only [↓reduceIte] at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, hInv.2.2.1⟩

/-- **Postcondition + Frame Condition (`collectProtocol`)**: preserves `GlobalInv`, solvency
    (`reserve0 ≥ protocolFees0 ∧ reserve1 ≥ protocolFees1`), and leaves `sqrtPriceX96`/`liquidity` intact. -/
theorem pancakev3_collectProtocol_call_spec (s s' : PancakeV3World) (caller recipient : Address)
    (req0 req1 : Nat) (hInv : GlobalInv s)
    (hCall : stepProtocolFee s (.collectProtocol caller recipient req0 req1) = .ok s') :
    GlobalInv s' ∧ s'.reserve0 ≥ s'.protocolFees0 ∧ s'.reserve1 ≥ s'.protocolFees1 ∧
    s'.sqrtPriceX96 = s.sqrtPriceX96 ∧ s'.liquidity = s.liquidity := by
  have hInv' := stepProtocolFee_preserves_inv s _ s' hInv hCall
  unfold stepProtocolFee at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', by rcases hInv' with ⟨_, _, _, _, _, hr0, _⟩; omega,
    by rcases hInv' with ⟨_, _, _, _, _, _, hr1⟩; omega, rfl, rfl⟩

/-- **Cross-Protocol Seams Boundary**: rebasing/FoT token pairs break reserve solvency, and
    `slot0.sqrtPriceX96` is single-tx manipulable (downstream protocols must use TWAP `observe()`). -/
theorem pancakev3_cross_protocol_seams :
    (∃ sBad, Reachable pancakeV3System sBad ∧ sBad.reserve0 < sBad.protocolFees0) ∧
    (∃ s0 s1, Reachable pancakeV3System s0 ∧ s0.sqrtPriceX96 = 1000 ∧
      stepPool s0 (.swap (addr 3) (addr 3) true 900 100 500 1001 10000) = .ok s1 ∧
      s1.sqrtPriceX96 = 10000) := by
  rcases counterexample_pancakev3_rebasing_shortfall with ⟨⟨sBad, hr, hlt, _⟩, _, hmanip⟩
  exact ⟨⟨sBad, hr, hlt⟩, hmanip⟩

end Evm.Protocols.PancakeSwapV3
