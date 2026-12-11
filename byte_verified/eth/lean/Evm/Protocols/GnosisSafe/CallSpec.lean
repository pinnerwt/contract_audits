/-
  Evm/Protocols/GnosisSafe/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Gnosis Safe
  Exports `SafeCallSpec` for `Evm.Ecosystem.CrossProtocolTop85`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Safe v1.5.0 with EIP-150 63/64 gas check at `Safe.sol:197`,
      `DELEGATECALL` executor at `Executor.sol:29-34`, and `Singleton.sol:16` slot-0 proxy pattern).
    - Token/Account Risk (`TokenRiskProfile`): `tier4UpgradeableAdmin` (Safe proxy singleton is mutable via
      `Operation.DelegateCall` in Safe's own storage context; enabled modules have unlimited execution access).
    - Trust Boundary: `execTransaction` enforces `threshold` signatures + strict `nonce++` + Transaction Guard,
      whereas `execTransactionFromModule` bypasses all three and allows arbitrary `DELEGATECALL` storage mutation.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.GnosisSafe.Global

namespace Evm.Protocols.GnosisSafe

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Gnosis Safe smart-account execution surface. -/
def specGnosisSafeAccount : TokenSpec :=
  { tokenAddr := safeAddr
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := true,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Gnosis Safe (`Safe.sol` v1.5.0). -/
structure SafeCallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  accountSurface              : TokenSpec      := specGnosisSafeAccount
  accountRiskTier             : RiskTier       := classifyToken specGnosisSafeAccount
  enforcesThresholdOnExecTx   : Bool           := true
  enforcesNonceOnExecTx       : Bool           := true
  moduleBypassesThreshold     : Bool           := true
  moduleBypassesNonce         : Bool           := true
  supportsDelegateCall        : Bool           := true
  deriving DecidableEq, Repr

def canonicalSafeSpec : SafeCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    Pinned to `HardforkConfig.cancun`; `tier4UpgradeableAdmin` due to `DELEGATECALL` + Module trust surface. -/
theorem safe_callspec_risk_profile :
    canonicalSafeSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSafeSpec.accountRiskTier = .tier4UpgradeableAdmin ∧
    canonicalSafeSpec.enforcesThresholdOnExecTx = true ∧
    canonicalSafeSpec.enforcesNonceOnExecTx = true ∧
    canonicalSafeSpec.moduleBypassesThreshold = true ∧
    canonicalSafeSpec.moduleBypassesNonce = true ∧
    canonicalSafeSpec.supportsDelegateCall = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Safe.execTransaction` with `Operation.Call`)**:
    Preserves `SafeGlobalInv`, `ownersCount`, `threshold`, `moduleEnabled`, `guardEnabled`, and `singletonSlot`,
    while strictly incrementing `nonce` and marking the consumed nonce. -/
theorem safe_exec_call_hoare_spec (s s' : SafeWorld) (validSigs sigBytesLen value : Nat)
    (to newSingleton : Address)
    (hInv : SafeGlobalInv s)
    (hStep : stepExecTx s (.execTransaction validSigs sigBytesLen to value .call newSingleton) = .ok s') :
    SafeGlobalInv s' ∧ s'.ownersCount = s.ownersCount ∧ s'.threshold = s.threshold ∧
    s'.moduleEnabled = s.moduleEnabled ∧ s'.guardEnabled = s.guardEnabled ∧
    s'.singletonSlot = s.singletonSlot ∧ s'.nonce = s.nonce + 1 ∧
    s'.txExecutedNonce s.nonce = true := by
  have hInv' := stepExecTx_preserves_inv s _ s' hInv hStep
  simp only [stepExecTx] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, by simp [updNatBool]⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    Enabled Safe module bypasses `threshold` signatures, `nonce`, and Transaction Guard,
    and `Operation.DelegateCall` overwrites Safe's own `singleton` storage slot (slot 0). -/
theorem safe_cross_protocol_seam :
    let evilSingleton := addr 0xBAD5107
    stepExecTx witnessSafeState (.execTransaction 2 130 (addr 0xBAD) (100 * WAD) .call evilSingleton) =
      .error (.Revert "GS020") ∧
    ∃ sAfter,
      stepModuleOwner witnessSafeState
        (.execTransactionFromModule trustedModuleAddr (addr 0xBAD) (100 * WAD) .delegateCall evilSingleton) =
        .ok sAfter ∧
      sAfter.nonce = witnessSafeState.nonce ∧
      sAfter.safeEthBal = 0 ∧
      sAfter.singletonSlot = evilSingleton ∧
      sAfter.singletonSlot ≠ canonicalSingleton ∧
      SafeGlobalInv sAfter :=
  counterexample_safe_module_and_delegatecall_seam

end Evm.Protocols.GnosisSafe
