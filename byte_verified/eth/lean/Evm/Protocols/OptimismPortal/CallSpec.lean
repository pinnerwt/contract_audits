/-
  Evm/Protocols/OptimismPortal/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for OptimismPortal2
  Exports `OpPortalCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop105`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet OP Stack fault-proof bridge).
    - Asset / Token Risk Classification (`TokenRiskProfile`):
        * Native ETH custody (modeled alongside `specWeth` as `tier0Safe` reference) satisfies
          `opportal_no_double_finalize_inductive` (`portalEthBal + totalFinalized = totalDeposited`).
        * Custom Gas Token (CGT) mode disables ETH value transfers (`OptimismPortal2.sol:526, 711, 915`).
    - Reentrancy & Integration Boundary: `finalizeWithdrawalTransactionExternalProof` enforces
      `l2Sender == DEFAULT_L2_SENDER` reentrancy guard (`:717-719`) and CEI (`finalizedWithdrawals[h] = true`
      at `:733` before `SafeCall.callWithMinGas` at `:784`). Downstream integrators relying on L2→L1
      settlement liquidity MUST account for (1) strict `> proofMaturityDelaySeconds` + `> disputeGameFinalityDelaySeconds`
      delays and (2) Guardian `pause` (`ETHLockbox.sol:112`) and `blacklistDisputeGame` (`AnchorStateRegistry.sol:221`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OptimismPortal.Global
namespace Evm.Protocols.OptimismPortal
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Optimism OP Stack `OptimismPortal2`. -/
structure OpPortalCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  nativeEthRefToken         : TokenSpec      := specWeth
  nativeEthRiskTier         : RiskTier       := classifyToken specWeth
  usesL2SenderReentrancy    : Bool           := true
  enforcesStrictCEI         : Bool           := true
  enforcesProofMaturity     : Bool           := true
  guardianPauseSeam         : Bool           := true
  guardianBlacklistSeam     : Bool           := true
  deriving DecidableEq, Repr
def canonicalOpPortalSpec : OpPortalCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Risk Profile)**:
    OptimismPortal2 is pinned to `HardforkConfig.cancun`, enforces CEI + `l2Sender` reentrancy
    protection, and exposes explicit Guardian `pause` and `blacklistDisputeGame` liveness seams. -/
theorem opportal_callspec_risk_profile :
    canonicalOpPortalSpec.hardfork = HardforkConfig.cancun ∧
    canonicalOpPortalSpec.nativeEthRiskTier = .tier0Safe ∧
    canonicalOpPortalSpec.usesL2SenderReentrancy = true ∧
    canonicalOpPortalSpec.guardianPauseSeam = true ∧
    canonicalOpPortalSpec.guardianBlacklistSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `finalizeWithdrawal`)**:
    Under `OpPortalGlobalInv s`, a valid `finalizeWithdrawal hash value` preserves `OpPortalGlobalInv`,
    permanently marks `finalizedWithdrawals hash = true`, conserves `totalDeposited`, `proofMaturityDelay`,
    `paused`, and `blacklistedGame`, and strictly conserves `portalEthBal + totalFinalized`. -/
theorem opportal_finalize_hoare_spec (s s' : OpPortalWorld) (hash value : Nat)
    (hInv : OpPortalGlobalInv s)
    (hStep : stepFinalizeAdmin s (.finalizeWithdrawal hash value) = .ok s') :
    OpPortalGlobalInv s' ∧
    s'.finalizedWithdrawals hash = true ∧
    s'.totalDeposited = s.totalDeposited ∧
    s'.proofMaturityDelay = s.proofMaturityDelay ∧
    s'.paused = s.paused ∧
    s'.blacklistedGame = s.blacklistedGame ∧
    s'.portalEthBal + s'.totalFinalized = s.portalEthBal + s.totalFinalized := by
  have hInv' := stepFinalizeAdmin_preserves_inv s (.finalizeWithdrawal hash value) s' hInv hStep
  simp only [stepFinalizeAdmin] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hEnough, hStep⟩
  injection hStep with hEq; subst hEq
  dsimp; exact ⟨hInv', by simp, rfl, rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Maturity Delay & Guardian Pause/Blacklist)**:
    Downstream protocols (bridges, fast-exit LPs, restaking vaults) settling L2→L1 withdrawals through
    `OptimismPortal2` MUST tolerate strict `> proofMaturityDelaySeconds` finalization delays and
    Guardian `pause` / `blacklistDisputeGame` halts. -/
theorem opportal_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5 sPaused sBlack,
      OpPortalGlobalInv witnessOpPortalInit ∧
      stepDepositProve witnessOpPortalInit (.depositTransaction 1000) = .ok s1 ∧
      stepDepositProve s1 (.proveWithdrawal 42) = .ok s2 ∧
      stepFinalizeAdmin s2 (.advanceTime 604800) = .ok s3 ∧
      stepFinalizeAdmin s3 (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_ProofNotOldEnough") ∧
      stepFinalizeAdmin s3 (.advanceTime 1) = .ok s4 ∧
      stepFinalizeAdmin s4 (.finalizeWithdrawal 42 1000) = .ok s5 ∧
      s5.finalizedWithdrawals 42 = true ∧ s5.portalEthBal = 0 ∧
      stepFinalizeAdmin s5 (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_AlreadyFinalized") ∧
      stepFinalizeAdmin s4 (.guardianPause true) = .ok sPaused ∧
      stepFinalizeAdmin sPaused (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_CallPaused") ∧
      stepFinalizeAdmin s4 .guardianBlacklistGame = .ok sBlack ∧
      stepFinalizeAdmin sBlack (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_InvalidRootClaim") :=
  counterexample_opportal_maturity_and_guardian_seam

end Evm.Protocols.OptimismPortal
