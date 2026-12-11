/-
  Evm/Protocols/Erc4337/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for ERC-4337 EntryPoint v0.9
  Exports `Erc4337CallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop85`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (EIP-1153 `transient` `currentUserOpHash`, `EntryPoint.sol:61`).
    - Token Risk Profile: native ETH deposit/stake accounting (`StakeManager.sol:80-147`) is `tier0Safe`;
      ERC-20 paymaster reimbursement assets (e.g., `specUsdc` in `postOp`) classify as `tier4UpgradeableAdmin`.
    - Reentrancy & Integration Boundary: `handleOps` carries `nonReentrant` (`tx.origin == msg.sender &&
      msg.sender.code.length == 0`, `EntryPoint.sol:68-75`); `StakeManager` follows CEI (`StakeManager.sol:127-146`).
      Downstream paymasters MUST defend against `postOpReverted` gas-griefing (`EntryPoint.sol:275-299, 903-938`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Erc4337.Global

namespace Evm.Protocols.Erc4337
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for ERC-4337 EntryPoint native ETH accounting (`StakeManager.sol:14-148`). -/
def specEntryPointEth : TokenSpec :=
  { tokenAddr := addr 0x4337
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for ERC-4337 EntryPoint v0.9. -/
structure Erc4337CallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  settlementToken          : TokenSpec      := specEntryPointEth
  paymasterReimburseToken  : TokenSpec      := specUsdc
  settlementRiskTier       : RiskTier       := classifyToken specEntryPointEth
  paymasterReimburseTier   : RiskTier       := classifyToken specUsdc
  hasReentrancyGuard       : Bool           := true
  usesTransientStorage     : Bool           := true
  paymasterPostOpDrainSeam : Bool           := true
  deriving DecidableEq, Repr

def canonicalErc4337Spec : Erc4337CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; native ETH accounting is `tier0Safe` while ERC-20 paymaster
    reimbursement tokens (`specUsdc`) classify as `tier4UpgradeableAdmin`. -/
theorem erc4337_callspec_risk_profile :
    canonicalErc4337Spec.hardfork = HardforkConfig.cancun ∧
    canonicalErc4337Spec.settlementRiskTier = .tier0Safe ∧
    canonicalErc4337Spec.paymasterReimburseTier = .tier4UpgradeableAdmin ∧
    canonicalErc4337Spec.hasReentrancyGuard = true ∧
    canonicalErc4337Spec.paymasterPostOpDrainSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `handleOps`)**:
    Preserves `Erc4337GlobalInv` and paymaster stake metadata, increments `accountNonce` by 1,
    and conserves total ETH (`entryPointEth + beneficiaryBal`). -/
theorem erc4337_handleOp_hoare_spec (s s' : EntryPointWorld) (act : HandleOpAction)
    (hInv : Erc4337GlobalInv s) (hStep : stepHandleOp s act = .ok s') :
    Erc4337GlobalInv s' ∧
    s'.paymasterStake = s.paymasterStake ∧ s'.paymasterStaked = s.paymasterStaked ∧
    s'.unstakeDelaySec = s.unstakeDelaySec ∧ s'.withdrawTime = s.withdrawTime ∧
    s'.accountNonce = s.accountNonce + 1 ∧
    s'.entryPointEth + s'.beneficiaryBal = s.entryPointEth + s.beneficiaryBal := by
  have hInv' := stepHandleOp_preserves_inv s act s' hInv hStep
  rcases hInv with ⟨hSolv, _⟩
  cases act with
  | handleSelfFundedOp n p g =>
      simp only [stepHandleOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨hDep, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, by dsimp; omega⟩
  | handlePaymasterOp n p b eg cg pg pl gp pr =>
      simp only [stepHandleOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDep, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, by dsimp; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Paymaster `postOp` Revert / Gas-Griefing Deposit Drain)**:
    Malicious sender forces `postOpReverted`, triggering the 10% unused-gas penalty on
    `paymasterPostOpGasLimit` and draining `paymasterDeposit` to `0` while `Erc4337GlobalInv` holds. -/
theorem erc4337_cross_protocol_seam :
    ∃ s1,
      stepHandleOp witnessEntryPointState
        (.handlePaymasterOp 0 1_000_000 100_000 50_000 5_000_000 0 2_000_000 2 true) = .ok s1 ∧
      Erc4337GlobalInv s1 ∧ s1.paymasterDeposit = 0 ∧
      s1.paymasterDeposit < witnessEntryPointState.paymasterDeposit ∧
      s1.accountDeposit = witnessEntryPointState.accountDeposit ∧
      s1.beneficiaryBal = 1_000_000 ∧ s1.accountNonce = 1 :=
  counterexample_erc4337_paymaster_deposit_drain_seam.2

end Evm.Protocols.Erc4337
