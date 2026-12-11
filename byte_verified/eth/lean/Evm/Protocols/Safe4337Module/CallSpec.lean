/-
  Evm/Protocols/Safe4337Module/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Safe 4337 Module
  Exports `Safe4337ModuleCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet ERC-4337 Safe account module).
    - Token Risk Classification (`TokenRiskProfile`):
        * Native ETH / WETH prefund settlement (`specWeth`): `tier0Safe` (0 fee, non-rebasing, no hook, immutable).
        * `Safe4337Module` (`Safe4337Module.sol:24, 109-117`): immutable `SUPPORTED_ENTRYPOINT`, non-upgradeable
          singleton module; Safe proxy itself is upgradeable (`Safe.sol`), so integrators rely on Safe owner threshold.
    - Reentrancy & Integration Boundary: `Safe4337Module.sol` has NO `ReentrancyGuard` and NO read-only reentrancy
      lock (`executeUserOp` / `executeUserOpWithErrorString` forward directly to `ISafe.execTransactionFromModule`).
      Downstream integrators and Safe security policies MUST account for:
        1. `validateUserOp` paying `missingAccountFunds` even on invalid signatures (`Safe4337Module.sol:156-162`).
        2. `executeUserOp` allowing `operation = 1` (`DELEGATECALL`) via `execTransactionFromModule`, bypassing
           Safe's `TransactionGuard` and Safe's internal `nonce` (`Safe4337Module.sol:172-193`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Safe4337Module.Global

namespace Evm.Protocols.Safe4337Module
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Safe 4337 Module (`Safe4337Module.sol` + `SafeModuleSetup.sol`). -/
structure Safe4337ModuleCallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  prefundToken                : TokenSpec      := specWeth
  prefundTokenRiskTier        : RiskTier       := classifyToken specWeth
  hasReentrancyGuard          : Bool           := false
  hasReadOnlyReentrancyLock   : Bool           := false
  delegateCallGuardBypassSeam : Bool           := true
  prefundOnInvalidSigSeam     : Bool           := true
  deriving DecidableEq, Repr

def canonicalSafe4337ModuleSpec : Safe4337ModuleCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Safe 4337 Module is pinned to `HardforkConfig.cancun`; native ETH / WETH prefund settlement classifies as
    `tier0Safe`, while exposing both `delegateCallGuardBypassSeam` and `prefundOnInvalidSigSeam`. -/
theorem safe_4337_module_callspec_risk_profile :
    canonicalSafe4337ModuleSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSafe4337ModuleSpec.prefundToken.flags.feeBps = 0 ∧
    canonicalSafe4337ModuleSpec.prefundTokenRiskTier = .tier0Safe ∧
    canonicalSafe4337ModuleSpec.hasReentrancyGuard = false ∧
    canonicalSafe4337ModuleSpec.delegateCallGuardBypassSeam = true ∧
    canonicalSafe4337ModuleSpec.prefundOnInvalidSigSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `validateUserOp`)**:
    Under `Safe4337GlobalInv s`, any successful `validateUserOp` preserves `Safe4337GlobalInv`, `moduleEnabled`,
    `ownerThreshold`, `safeGuardActive`, and `safeGuardBypassed`; when `missingAccountFunds = 0`, it also
    leaves `ethBalance` and `entryPointDeposit` completely unchanged. -/
theorem safe_4337_module_validate_hoare_spec (s s' : Safe4337World)
    (ep ms uo : SafeAccount) (sel : Bool) (va vu n sl : Nat) (sv : Bool)
    (hInv : Safe4337GlobalInv s)
    (hStep : stepEntryPointUserOp s (.validateUserOp ep ms uo sel va vu n sl sv 0) = .ok s') :
    Safe4337GlobalInv s' ∧ ep = .entryPoint ∧ ms = .safe ∧ uo = .safe ∧
    s'.moduleEnabled = s.moduleEnabled ∧ s'.ownerThreshold = s.ownerThreshold ∧
    s'.safeGuardActive = s.safeGuardActive ∧ s'.safeGuardBypassed = s.safeGuardBypassed ∧
    s'.ethBalance = s.ethBalance ∧ s'.entryPointDeposit = s.entryPointDeposit := by
  have hInv' := stepEntryPointUserOp_preserves_inv _ _ _ hInv hStep
  simp only [stepEntryPointUserOp] at hStep
  rcases ite_err_eq_ok hStep with ⟨hEp, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hCaller, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hEpEq : ep = .entryPoint := by cases ep <;> simp_all
  have hMsEq : ms = .safe := by cases ms <;> simp_all
  have hUoEq : uo = .safe := by subst hMsEq; cases uo <;> simp_all
  exact ⟨hInv', hEpEq, hMsEq, hUoEq, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Invalid-Sig Prefund & `DELEGATECALL` Safe Guard Bypass)**:
    Downstream protocols and Safe security guards MUST account for `validateUserOp` transferring
    `missingAccountFunds` even on invalid signatures and `executeUserOp` executing `DELEGATECALL`
    via `execTransactionFromModule` without invoking Safe's `TransactionGuard`. -/
theorem safe_4337_module_cross_protocol_seam :
    ∃ s1 s2,
      stepEntryPointUserOp witnessSafeInit
        (.validateUserOp .entryPoint .safe .safe true 100 200 1 195 false 50_000) = .ok s1 ∧
      Safe4337GlobalInv s1 ∧ s1.lastSigValid = false ∧ s1.entryPointDeposit = 50_000 ∧
      stepEntryPointUserOp s1
        (.executeUserOp .entryPoint .safe .attacker 400_000 OP_DELEGATECALL 1 false) = .ok s2 ∧
      Safe4337GlobalInv s2 ∧ s2.safeGuardActive = true ∧ s2.safeGuardBypassed = true ∧
      s2.ownerThreshold = 1 ∧ s2.ethBalance .attacker = 400_000 :=
  counterexample_safe_4337_delegatecall_guard_bypass_and_prefund_seam.2.2

end Evm.Protocols.Safe4337Module
