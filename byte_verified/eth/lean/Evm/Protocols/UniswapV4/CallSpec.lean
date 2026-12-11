/-
  Evm/Protocols/UniswapV4/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Uniswap V4

  Exports `UniV4CallSpec` (pinned to `HardforkConfig.cancun` for EIP-1153 `TLOAD`/`TSTORE`)
  and `univ4_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop85`.
  Source-verified (`PoolManager.sol`, `Lock.sol`, `CurrencyDelta.sol`, `NonzeroDeltaCount.sol`,
  `CurrencyReserves.sol`, `Hooks.sol`, `ERC6909Claims.sol`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.UniswapV4.Global

namespace Evm.Protocols.UniswapV4

open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Uniswap V4 `PoolManager`. -/
structure UniV4CallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun -- EIP-1153 `TLOAD`/`TSTORE`
  token0Spec           : TokenSpec      := specWeth
  token1Spec           : TokenSpec      := specWstEth
  riskTier0            : RiskTier       := classifyToken specWeth
  riskTier1            : RiskTier       := classifyToken specWstEth
  eip1153TransientLock : Bool           := true -- `Lock.isUnlocked()` (`PoolManager.sol:96-99,105-113`)
  flashDeltaZeroCheck  : Bool           := true -- `NonzeroDeltaCount.read() != 0` (`PoolManager.sol:112`)
  hookReturnDeltaRisk  : Bool           := true -- `BEFORE_SWAP_RETURNS_DELTA_FLAG` (`Hooks.sol:266-314`)

def canonicalUniV4CallSpec : UniV4CallSpec := {}

/-- Canonical WETH/wstETH Uniswap V4 `PoolManager` is pinned to `HardforkConfig.cancun`
    (EIP-1153), uses `tier0Safe` assets (`isSafeErc20`), enforces transient lock & zero-delta
    settlement, and explicitly flags `hookReturnDeltaRisk = true`. -/
theorem univ4_risk_classification :
    canonicalUniV4CallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalUniV4CallSpec.riskTier0 = .tier0Safe ∧
    canonicalUniV4CallSpec.riskTier1 = .tier0Safe ∧
    isSafeErc20 canonicalUniV4CallSpec.token0Spec ∧
    isSafeErc20 canonicalUniV4CallSpec.token1Spec ∧
    canonicalUniV4CallSpec.eip1153TransientLock = true ∧
    canonicalUniV4CallSpec.hookReturnDeltaRisk = true := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`exitUnlock` settlement boundary)**:
    Exiting `unlock` preserves `GlobalInv`, restores `unlocked = false`, zeroes all transient
    deltas, proves `managerBal ≥ erc6909Claims`, and preserves balances & claims. -/
theorem univ4_unlock_exit_call_spec (s s' : UniV4World)
    (hInv : GlobalInv s) (hExit : stepUnlock s .exitUnlock = .ok s') :
    GlobalInv s' ∧ s'.unlocked = false ∧
    s'.delta0 = 0 ∧ s'.delta1 = 0 ∧ s'.hookDelta0 = 0 ∧ s'.hookDelta1 = 0 ∧
    s'.managerBal0 ≥ s'.erc6909Claims0 ∧ s'.managerBal1 ≥ s'.erc6909Claims1 ∧
    s'.managerBal0 = s.managerBal0 ∧ s'.managerBal1 = s.managerBal1 ∧
    s'.erc6909Claims0 = s.erc6909Claims0 ∧ s'.erc6909Claims1 = s.erc6909Claims1 := by
  have hInv' := stepUnlock_preserves_inv s .exitUnlock s' hInv hExit
  rcases hInv' with ⟨hs0, hs1, hb0, hb1, hlock⟩
  unfold stepUnlock at hExit
  have ⟨_, hExit⟩ := ite_err_eq_ok hExit; have ⟨_, hExit⟩ := ite_err_eq_ok hExit
  injection hExit with hs'; subst hs'
  have ⟨hd0, hd1, hhd0, hhd1⟩ := hlock rfl
  exact ⟨⟨hs0, hs1, hb0, hb1, hlock⟩, rfl, hd0, hd1, hhd0, hhd1,
         by dsimp at hb0 hd0 hhd0 ⊢; omega, by dsimp at hb1 hd1 hhd1 ⊢; omega, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy Boundary**: While locked (`unlocked = false`), `stepHookLiquidity` reverts
    `"ManagerLocked"` (`PoolManager.sol:97`); while unlocked, nested `enterUnlock` reverts
    `"AlreadyUnlocked"` (`PoolManager.sol:105`). -/
theorem univ4_reentrancy_boundary (s : UniV4World) :
    (s.unlocked = false → ∀ act, stepHookLiquidity s act = .error (.Revert "ManagerLocked")) ∧
    (s.unlocked = true → stepUnlock s .enterUnlock = .error (.Revert "AlreadyUnlocked")) :=
  ⟨fun hF act => by unfold stepHookLiquidity; simp [hF],
   fun hT => by unfold stepUnlock; simp [hT]⟩

/-- **Cross-Protocol Seam (`univ4_cross_protocol_seam`)**:
    Exports the `CurrencyNotSettled` transient-delta revert AND the `beforeSwapReturnDelta`
    hook diversion seam for `Evm.Ecosystem.CrossProtocolTop85`. -/
theorem univ4_cross_protocol_seam :
    ∃ (s0 s1 s2 s3 s4 s5 : UniV4World),
      initUniV4 s0 ∧ s0.hookReturnsDelta = true ∧
      stepUnlock s0 .enterUnlock = .ok s1 ∧
      stepHookLiquidity s1 (.swap true 1000 0 1000) = .ok s2 ∧
      stepUnlock s2 .exitUnlock = .error (.Revert "CurrencyNotSettled") ∧
      stepUnlock s2 (.syncSettle true false 1000) = .ok s3 ∧
      stepUnlock s3 (.mint true true (addr 0xBAD) 1000) = .ok s4 ∧
      stepUnlock s4 .exitUnlock = .ok s5 ∧
      s5.unlocked = false ∧ s5.claims0 (addr 0xBAD) = 1000 ∧ s5.erc6909Claims0 = 1000 :=
  counterexample_univ4_hook_delta_and_unsettled_seam

end Evm.Protocols.UniswapV4
