/-
  Evm/Protocols/UniswapUniversalRouter/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Uniswap Universal Router
  Exports `UniswapUniversalRouterCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop165`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (mandatory EIP-1153 `TSTORE`/`TLOAD` in `Locker.sol:11-26`).
    - Token Risk Classification (`TokenRiskProfile`):
        * `WETH9` / standard ERC-20 (`specWeth`): `tier0Safe` (0 fee, non-rebasing, no hook/blacklist).
        * Fee-on-transfer / rebasing tokens break exact `CONTRACT_BALANCE` / `amountMinimum` assumptions unless swept.
    - Reentrancy & Integration Boundary:
        * `Lock.isNotLocked` (`Lock.sol:14-25`) uses EIP-1153 transient storage to block external reentrancy while
          allowing self-reentrancy for `EXECUTE_SUB_PLAN` (`Dispatcher.sol:312-314`).
        * Downstream integrators MUST account for:
            1. `FLAG_ALLOW_REVERT` (`0x80`, `Commands.sol:8`, `UniversalRouter.sol:84-86, 95-97`) swallowing failed
               swaps/sub-plans and stranding pulled input tokens on the stateless router.
            2. Permissionless `SWEEP` (`Dispatcher.sol:130-148`, `Payments.sol:75-86`) allowing any MEV searcher to
               drain any residual ETH or ERC-20 balance left on `UniversalRouter` between transactions.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.UniswapUniversalRouter.Global

namespace Evm.Protocols.UniswapUniversalRouter
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Uniswap Universal Router. -/
structure UniswapUniversalRouterCallSpec where
  hardfork                      : HardforkConfig := HardforkConfig.cancun
  settlementToken               : TokenSpec      := specWeth
  settlementTokenRiskTier       : RiskTier       := classifyToken specWeth
  usesTransientStorageLock      : Bool           := true
  allowsSelfReentrancySubPlan   : Bool           := true
  allowRevertStrandedTokensSeam : Bool           := true
  permissionlessSweepSeam       : Bool           := true
  deriving DecidableEq, Repr

def canonicalUniswapUniversalRouterSpec : UniswapUniversalRouterCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun` (EIP-1153 `Locker.sol`), `specWeth` classifies as `tier0Safe`,
    enforces transient-storage external reentrancy lock, and exposes both `allowRevertStrandedTokensSeam`
    and `permissionlessSweepSeam`. -/
theorem uniswap_universal_router_callspec_risk_profile :
    canonicalUniswapUniversalRouterSpec.hardfork = HardforkConfig.cancun ∧
    canonicalUniswapUniversalRouterSpec.settlementToken.flags.feeBps = 0 ∧
    canonicalUniswapUniversalRouterSpec.settlementTokenRiskTier = .tier0Safe ∧
    canonicalUniswapUniversalRouterSpec.usesTransientStorageLock = true ∧
    canonicalUniswapUniversalRouterSpec.allowRevertStrandedTokensSeam = true ∧
    canonicalUniswapUniversalRouterSpec.permissionlessSweepSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `SWEEP`)**:
    Under `UniversalRouterGlobalInv s`, any successful `stepDispatch s (.sweep false recipient amountMin)`
    preserves `UniversalRouterGlobalInv`, drains `s'.tokenBal .router` to `0` (when `recipient ≠ .router`),
    and leaves `ethBal`, `locker`, `blockTimestamp`, and `permit2Allowance` unchanged. -/
theorem uniswap_universal_router_sweep_hoare_spec (s s' : RouterWorld) (recipient : RouterAccount) (amountMin : Nat)
    (hInv : UniversalRouterGlobalInv s) (hNe : recipient ≠ .router)
    (hStep : stepDispatch s (.sweep false recipient amountMin) = .ok s') :
    UniversalRouterGlobalInv s' ∧
    s'.tokenBal .router = 0 ∧
    s'.ethBal = s.ethBal ∧ s'.locker = s.locker ∧
    s'.blockTimestamp = s.blockTimestamp ∧ s'.permit2Allowance = s.permit2Allowance := by
  have hInv' := stepDispatch_preserves_inv s (.sweep false recipient amountMin) s' hInv hStep
  cases hL : s.locker with
  | none => simp [stepDispatch, hL] at hStep
  | some orig =>
    simp only [stepDispatch, hL, Bool.false_eq_true, ↓reduceIte] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    have hZero : transferAcc s.tokenBal .router recipient (s.tokenBal .router) .router = 0 := by
      cases recipient <;> simp_all [transferAcc, updAcc]
    exact ⟨hInv', hZero, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — `ALLOW_REVERT` Stranded Tokens + Permissionless MEV `SWEEP`)**:
    Downstream protocols routing through `UniversalRouter` MUST either disable `FLAG_ALLOW_REVERT` or append a
    trailing `SWEEP` to `MSG_SENDER`, otherwise failed sub-plans strand input tokens for permissionless MEV theft. -/
theorem uniswap_universal_router_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5 s6 s7,
      stepSession  wInitial (.beginExecute .user 2000 0) = .ok s1 ∧
      stepDispatch s1 (.permit2TransferFrom .router 1000) = .ok s2 ∧
      stepDispatch s2 (.swapOrSubPlan 1000 900 500 true) = .ok s3 ∧
      stepSession  s3 .endExecute = .ok s4 ∧
      stepSession  s4 (.beginExecute .mevSearcher 2000 0) = .ok s5 ∧
      stepDispatch s5 (.sweep false .mevSearcher 1) = .ok s6 ∧
      stepSession  s6 .endExecute = .ok s7 ∧
      UniversalRouterGlobalInv s7 ∧
      s7.tokenBal .user = 0 ∧ s7.tokenBal .router = 0 ∧ s7.tokenBal .mevSearcher = 1000 :=
  counterexample_allow_revert_strands_tokens_for_mev_sweep_seam

end Evm.Protocols.UniswapUniversalRouter
