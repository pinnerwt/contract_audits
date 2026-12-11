/-
  Evm/Protocols/VelodromeV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Velodrome V2
  Exports `VeloCallSpec` (pinned to `HardforkConfig.cancun`, required by EIP-1153 `ReentrancyGuardTransient`)
  and `velodrome_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop125`.
  Source-verified (`Pool.sol:14-73, 136-201, 296-391, 473-483`, `PoolFees.sol:10-30`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.VelodromeV2.Global

namespace Evm.Protocols.VelodromeV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Velodrome V2 (`Pool.sol`). -/
structure VeloCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  token0Spec            : TokenSpec      := specWeth
  token1Spec            : TokenSpec      := specWstEth
  riskTier0             : RiskTier       := classifyToken specWeth
  riskTier1             : RiskTier       := classifyToken specWstEth
  transientGuard        : Bool           := true  -- `ReentrancyGuardTransient` (`Pool.sol:14,19`)
  solidlyKMonotonic     : Bool           := true  -- `_k(bal0, bal1) >= _k(r0, r1)` (`Pool.sol:373,473-483`)
  skimDonationTheftRisk : Bool           := true  -- permissionless `skim(to)` (`Pool.sol:381-385`)
  rebasingDriftDoSRisk  : Bool           := true  -- negative rebase breaks `swap`/`burn`/`skim` until `sync()`
  preservesSwap         : ∀ s a s', GlobalInv s → stepSwap s a = .ok s' → GlobalInv s'
  preservesMintBurn     : ∀ s a s', GlobalInv s → stepMintBurn s a = .ok s' → GlobalInv s'
  preservesSolvency     : ∀ s, Reachable veloSystem s → GlobalInv s

def canonicalVeloCallSpec : VeloCallSpec where
  preservesSwap     := stepSwap_preserves_inv
  preservesMintBurn := stepMintBurn_preserves_inv
  preservesSolvency := velodrome_k_and_solvency_inductive.1

/-- Canonical WETH/wstETH pool: `HardforkConfig.cancun`, `tier0Safe` assets, EIP-1153 guard, & seam flags. -/
theorem velodrome_risk_classification :
    canonicalVeloCallSpec.hardfork = HardforkConfig.cancun ∧ HardforkConfig.isCanonical canonicalVeloCallSpec.hardfork ∧
    canonicalVeloCallSpec.riskTier0 = .tier0Safe ∧ canonicalVeloCallSpec.riskTier1 = .tier0Safe ∧
    isSafeErc20 canonicalVeloCallSpec.token0Spec ∧ isSafeErc20 canonicalVeloCallSpec.token1Spec ∧
    canonicalVeloCallSpec.transientGuard = true ∧ canonicalVeloCallSpec.skimDonationTheftRisk = true ∧
    canonicalVeloCallSpec.rebasingDriftDoSRisk = true :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`swap`)**: preserves `GlobalInv`, monotonically preserves
    Solidly `_k`, preserves reserve solvency, and leaves pool config, LP supply/balances, and guards unchanged. -/
theorem velodrome_swap_call_spec (s s' : VeloWorld) (to : Address) (a0 a1 p0 p1 : Nat)
    (hInv : GlobalInv s) (hStep : stepSwap s (.swap to a0 a1 p0 p1) = .ok s') :
    GlobalInv s' ∧
    calcK s'.isStable s'.decimals0 s'.decimals1 s'.reserve0 s'.reserve1 ≥
    calcK s.isStable s.decimals0 s.decimals1 s.reserve0 s.reserve1 ∧
    s'.actualBal0 ≥ s'.reserve0 ∧ s'.actualBal1 ≥ s'.reserve1 ∧
    s'.isStable = s.isStable ∧ s'.decimals0 = s.decimals0 ∧ s'.decimals1 = s.decimals1 ∧
    s'.totalSupply = s.totalSupply ∧ s'.locked = s.locked ∧ s'.paused = s.paused ∧
    s'.token0 = s.token0 ∧ s'.token1 = s.token1 ∧ s'.lpBal = s.lpBal := by
  have hInv' := stepSwap_preserves_inv s (.swap to a0 a1 p0 p1) s' hInv hStep
  have ⟨hk, hb0, hb1⟩ := velo_swap_k_monotonic s to a0 a1 p0 p1 s' hStep
  unfold stepSwap at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  exact ⟨hInv', hk, hb0, hb1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy Boundary (`ReentrancyGuardTransient`, `Pool.sol:14,19,296,322,344,381,388`)**:
    While `locked = true` (during `IPoolCallee.hook` flash-swap callback), all guarded mutators revert. -/
theorem velodrome_reentrancy_boundary (s : VeloWorld) (hLocked : s.locked = true) :
    (∀ act, stepSwap s act = .error (.Revert "ReentrancyGuardReentrantCall")) ∧
    (∀ to, stepMintBurn s (.mint to) = .error (.Revert "ReentrancyGuardReentrantCall")) ∧
    (∀ c to l, stepMintBurn s (.burn c to l) = .error (.Revert "ReentrancyGuardReentrantCall")) ∧
    (∀ to, stepMintBurn s (.skim to) = .error (.Revert "ReentrancyGuardReentrantCall")) ∧
    stepMintBurn s .sync = .error (.Revert "ReentrancyGuardReentrantCall") :=
  ⟨fun act => by cases act; simp [stepSwap, hLocked], fun _ => by simp [stepMintBurn, hLocked],
   fun _ _ _ => by simp [stepMintBurn, hLocked], fun _ => by simp [stepMintBurn, hLocked],
   by simp [stepMintBurn, hLocked]⟩

/-- **Cross-Protocol Seam (`velodrome_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop125`. -/
theorem velodrome_cross_protocol_seam :
    (∃ s0 s1 s2 : VeloWorld, initVelo s0 ∧
      stepMintBurn s0 (.donate 50 0) = .ok s1 ∧ stepMintBurn s1 (.skim (addr 0xBAD)) = .ok s2 ∧
      s0.userBal0 (addr 0xBAD) = 0 ∧ s2.userBal0 (addr 0xBAD) = 50 ∧ s2.actualBal0 = s2.reserve0) ∧
    (∃ r0 r1 r2 r3 : VeloWorld, r0.token0 = specStEth ∧ r0.actualBal0 = r0.reserve0 ∧
      stepMintBurn r0 (.rebaseNegative 95 0) = .ok r1 ∧ r1.actualBal0 < r1.reserve0 ∧
      stepSwap r1 (.swap (addr 2) 50 0 0 150) = .error (.Revert "SafeERC20FailedOperation") ∧
      stepMintBurn r1 (.burn (addr 1) (addr 1) 10) = .error (.Revert "InsufficientLiquidityBurned") ∧
      stepMintBurn r1 (.skim (addr 2)) = .error (.Revert "ArithmeticUnderflow") ∧
      stepMintBurn r1 .sync = .ok r2 ∧ r2.actualBal0 = r2.reserve0 ∧
      stepSwap r2 (.swap (addr 2) 1 0 0 30) = .ok r3) :=
  counterexample_velodrome_skim_and_rebasing_seam

end Evm.Protocols.VelodromeV2
