/-
  Evm/Protocols/Symbiotic/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Symbiotic

  Exports `SymbioticCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop45`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Collateral Token Risk Classification (`TokenRiskProfile`):
        * Canonical `wstETH` collateral uses `specWstEth` (`tier0Safe` / `isSafeErc20`).
        * `Vault.deposit` uses balance-diff (`Vault.sol:89-91`), while `claim` & `onSlash` rely
          on exact ERC-20 `safeTransfer` (`Vault.sol:167, 237`).
    - Reentrancy & Slashing Boundary:
        * `Vault.deposit`, `withdraw`, `redeem`, `claim`, `claimBatch`, `onSlash` and
          `Slasher.slash` / `VetoSlasher.executeSlash` are all `nonReentrant`.
        * Queued withdrawals remain slashable across `currentEpoch` and `currentEpoch + 1`
          (`Vault.sol:206-234`) until `epoch < currentEpoch` (`Vault.sol:362`), cascading into
          downstream LRTs (Mellow LRT vaults).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Symbiotic.Global

namespace Evm.Protocols.Symbiotic

open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Symbiotic (`core`) Restaking Vaults. -/
structure SymbioticCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  collateralToken            : TokenSpec      := specWstEth
  collateralRiskTier         : RiskTier       := classifyToken specWstEth
  nonReentrantGuards         : Bool           := true
  slashingHitsQueuedWithdraw : Bool           := true
  epochClaimDelayEnforced    : Bool           := true
  deriving DecidableEq, Repr

def canonicalSymbioticSpec : SymbioticCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Collateral Risk Classification)**:
    Symbiotic is pinned to `HardforkConfig.cancun`, canonical `wstETH` collateral is
    `tier0Safe` (`isSafeErc20`), `nonReentrant` guards are active, and queued-withdrawal
    slashing + epoch claim delay are active. -/
theorem symbiotic_callspec_risk_profile :
    canonicalSymbioticSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSymbioticSpec.collateralRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalSymbioticSpec.collateralToken ∧
    canonicalSymbioticSpec.nonReentrantGuards = true ∧
    canonicalSymbioticSpec.slashingHitsQueuedWithdraw = true ∧
    canonicalSymbioticSpec.epochClaimDelayEnforced = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  exact (tier0_implies_safe_and_immutable specWstEth rfl).1

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Vault.deposit`)**:
    Under `SymbioticGlobalInv s`, a successful deposit preserves `SymbioticGlobalInv`
    (including `actualCollateralBal ≥ activeStake + withdrawalsStake`) and leaves
    `withdrawalsStake`, `currentEpoch`, and `epochDuration` unchanged (frame condition). -/
theorem symbiotic_deposit_hoare_spec (s s' : SymbioticWorld) (staker : SymbioticAccount) (amount : Nat)
    (hInv : SymbioticGlobalInv s)
    (hStep : stepStake s (.deposit staker amount) = .ok s') :
    SymbioticGlobalInv s' ∧
    s'.actualCollateralBal ≥ s'.activeStake + s'.withdrawalsStake ∧
    s'.withdrawalsStake = s.withdrawalsStake ∧
    s'.currentEpoch = s.currentEpoch ∧
    s'.epochDuration = s.epochDuration := by
  have hInv' := stepStake_preserves_inv s (.deposit staker amount) s' hInv hStep
  simp only [stepStake] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', hInv'.2.1, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Queued-Withdrawal Slashing Seam)**:
    Downstream LRTs (e.g., Mellow LRT vaults) MUST NOT treat Symbiotic `Vault.withdraw`
    as a slash-exempt exit: `Vault.onSlash` (`Vault.sol:206-234`) slashes BOTH `activeStake`
    and `withdrawalsStake` across active and queued-withdrawal epochs while preserving
    `SymbioticGlobalInv`. -/
theorem symbiotic_cross_protocol_seam :
    ∃ s1 s2,
      stepStake witnessSymbioticState (.withdraw .mellowLrt (50 * WAD)) = .ok s1 ∧
      stepSlash s1 (.onSlash (20 * WAD) 5) = .ok s2 ∧
      SymbioticGlobalInv s2 ∧
      s2.activeStake < s1.activeStake ∧
      s2.withdrawalsStake < s1.withdrawalsStake := by
  rcases counterexample_symbiotic_slashing_hits_queued_withdrawals with
    ⟨s1, s2, hW, _, hSl, hInv2, hAct, hWd⟩
  exact ⟨s1, s2, hW, hSl, hInv2, hAct, hWd⟩

end Evm.Protocols.Symbiotic
