/-
  Evm/Protocols/UniswapV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Uniswap V2
  Exports `UniV2CallSpec` (pinned to `HardforkConfig.cancun`) and `univ2_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`.
  Source-verified (`UniswapV2Pair.sol:15-36, 73-86, 110-200`, `UniswapV2ERC20.sol:12-50`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.UniswapV2.Global

namespace Evm.Protocols.UniswapV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Uniswap V2 (`UniswapV2Pair.sol`). -/
structure UniV2CallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  token0Spec             : TokenSpec      := specWeth
  token1Spec             : TokenSpec      := specWstEth
  riskTier0              : RiskTier       := classifyToken specWeth
  riskTier1              : RiskTier       := classifyToken specWstEth
  reentrancyGuard        : Bool           := true  -- `lock` (`UniswapV2Pair.sol:30-36`)
  kMonotonicityFee       : Bool           := true  -- 0.3% fee K-check (`UniswapV2Pair.sol:180-182`)
  skimDonationTheftRisk  : Bool           := true  -- permissionless `skim(to)` (`UniswapV2Pair.sol:190-195`)
  rebasingDriftDoSRisk   : Bool           := true  -- negative rebase breaks `swap`/`burn` until `sync()`
  preservesSwap          : ∀ s a s', GlobalInv s → stepSwap s a = .ok s' → GlobalInv s'
  preservesMintBurnSkim  : ∀ s a s', GlobalInv s → stepMintBurnSkim s a = .ok s' → GlobalInv s'
  preservesSolvency      : ∀ s, Reachable univ2System s → GlobalInv s

def canonicalUniV2CallSpec : UniV2CallSpec where
  preservesSwap         := stepSwap_preserves_inv
  preservesMintBurnSkim := stepMintBurnSkim_preserves_inv
  preservesSolvency     := univ2_k_monotonic_and_solvency_inductive.1

/-- Canonical WETH/wstETH pair: `HardforkConfig.cancun`, `tier0Safe` assets, `lock`, & seam flags. -/
theorem univ2_risk_classification :
    canonicalUniV2CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalUniV2CallSpec.hardfork ∧
    canonicalUniV2CallSpec.riskTier0 = .tier0Safe ∧ canonicalUniV2CallSpec.riskTier1 = .tier0Safe ∧
    isSafeErc20 canonicalUniV2CallSpec.token0Spec ∧ isSafeErc20 canonicalUniV2CallSpec.token1Spec ∧
    canonicalUniV2CallSpec.reentrancyGuard = true ∧ canonicalUniV2CallSpec.skimDonationTheftRisk = true ∧
    canonicalUniV2CallSpec.rebasingDriftDoSRisk = true :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`swap`)**: preserves `GlobalInv`, strictly increases `k`,
    preserves reserve solvency, and leaves `totalSupply`, `locked`, `token0`, `token1`, `lpBal` unchanged. -/
theorem univ2_swap_call_spec (s s' : UniV2World) (to : Address) (a0 a1 p0 p1 : Nat)
    (hInv : GlobalInv s) (hStep : stepSwap s (.swap to a0 a1 p0 p1) = .ok s') :
    GlobalInv s' ∧ s'.reserve0 * s'.reserve1 > s.reserve0 * s.reserve1 ∧
    s'.actualBal0 ≥ s'.reserve0 ∧ s'.actualBal1 ≥ s'.reserve1 ∧
    s'.totalSupply = s.totalSupply ∧ s'.locked = s.locked ∧
    s'.token0 = s.token0 ∧ s'.token1 = s.token1 ∧ s'.lpBal = s.lpBal := by
  have hInv' := stepSwap_preserves_inv s (.swap to a0 a1 p0 p1) s' hInv hStep
  have ⟨hk, hb0, hb1⟩ := univ2_swap_strict_k_monotonic s to a0 a1 p0 p1 s' hStep
  unfold stepSwap at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  exact ⟨hInv', hk, hb0, hb1, rfl, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy Boundary (`lock`, `UniswapV2Pair.sol:30-36`)**: While `locked = true` (during
    `uniswapV2Call` flash-swap callback), all pair mutators revert `"UniswapV2: LOCKED"`. -/
theorem univ2_reentrancy_boundary (s : UniV2World) (hLocked : s.locked = true) :
    (∀ act, stepSwap s act = .error (.Revert "UniswapV2: LOCKED")) ∧
    (∀ to, stepMintBurnSkim s (.mint to) = .error (.Revert "UniswapV2: LOCKED")) ∧
    (∀ c to l, stepMintBurnSkim s (.burn c to l) = .error (.Revert "UniswapV2: LOCKED")) ∧
    (∀ to, stepMintBurnSkim s (.skim to) = .error (.Revert "UniswapV2: LOCKED")) ∧
    stepMintBurnSkim s .sync = .error (.Revert "UniswapV2: LOCKED") :=
  ⟨fun act => by cases act; simp [stepSwap, hLocked], fun _ => by simp [stepMintBurnSkim, hLocked],
   fun _ _ _ => by simp [stepMintBurnSkim, hLocked], fun _ => by simp [stepMintBurnSkim, hLocked],
   by simp [stepMintBurnSkim, hLocked]⟩

/-- **Cross-Protocol Seam (`univ2_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop105`. -/
theorem univ2_cross_protocol_seam :
    (∃ s0 s1 s2 : UniV2World, initUniV2 s0 ∧
      stepMintBurnSkim s0 (.donate 50 0) = .ok s1 ∧ stepMintBurnSkim s1 (.skim (addr 0xBAD)) = .ok s2 ∧
      s0.userBal0 (addr 0xBAD) = 0 ∧ s2.userBal0 (addr 0xBAD) = 50 ∧ s2.actualBal0 = s2.reserve0) ∧
    (∃ r0 r1 r2 r3 : UniV2World, r0.token0 = specStEth ∧ r0.actualBal0 = r0.reserve0 ∧
      stepMintBurnSkim r0 (.rebaseNegative 95 0) = .ok r1 ∧ r1.actualBal0 < r1.reserve0 ∧
      stepSwap r1 (.swap (addr 2) 50 0 0 150) = .error (.Revert "UniswapV2: TRANSFER_FAILED") ∧
      stepMintBurnSkim r1 (.burn (addr 1) (addr 1) 10) = .error (.Revert "UniswapV2: INSUFFICIENT_LIQUIDITY_BURNED") ∧
      stepMintBurnSkim r1 (.skim (addr 2)) = .error (.Revert "SafeMath: subtraction underflow") ∧
      stepMintBurnSkim r1 .sync = .ok r2 ∧ r2.actualBal0 = r2.reserve0 ∧
      stepSwap r2 (.swap (addr 2) 1 0 0 30) = .ok r3) :=
  counterexample_univ2_skim_and_rebasing_seam

end Evm.Protocols.UniswapV2
