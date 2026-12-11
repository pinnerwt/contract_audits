/-
  Evm/Protocols/Benqi/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Benqi (`sAVAX` + Lending)

  Exports `BenqiCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop125`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Avalanche C-Chain EVM)
    - Token Risk Classification (`TokenRiskProfile`):
        * `sAVAX` (`StakedAvax.sol:14-20`) is an upgradeable, pausable ERC-20 (`tier4UpgradeableAdmin`).
    - Cross-Protocol & Lending Oracle Seams:
        * Uncapped `accrueRewards` (`StakedAvax.sol:710-720`) + zero-virtual-shares `getSharesByPooledAvax`
          (`:191-200`) causing `"Invalid share count"` deposit DoS and rounding loss.
        * Retroactive `setRedeemPeriod` / `setCooldownPeriod` (`:749-769`) & `pause()` (`:787-791`)
          expiring/blocking pending unlock redemptions.
        * `BenqiChainlinkOracle.getChainlinkPrice` (`lending/Chainlink/BenqiChainlinkOracle.sol:50-59`)
          calls deprecated `feed.latestAnswer()` without staleness (`updatedAt`) or `answer > 0` checks.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Benqi.Global

namespace Evm.Protocols.Benqi

open Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Benqi (`sAVAX` Liquid Staking + Lending). -/
structure BenqiCallSpec where
  hardfork                         : HardforkConfig := HardforkConfig.cancun
  lstToken                         : TokenSpec      := specSAvax
  lstRiskTier                      : RiskTier       := classifyToken specSAvax
  uncappedRewardAccrual            : Bool           := true
  zeroVirtualSharesDepositDos      : Bool           := true
  retroactiveUnlockWindowAdmin     : Bool           := true
  chainlinkLatestAnswerNoStaleness : Bool           := true
  deriving DecidableEq, Repr

def canonicalBenqiSpec : BenqiCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**. -/
theorem benqi_callspec_risk_profile :
    canonicalBenqiSpec.hardfork = HardforkConfig.cancun ∧
    canonicalBenqiSpec.lstRiskTier = .tier4UpgradeableAdmin ∧
    canonicalBenqiSpec.uncappedRewardAccrual = true ∧
    canonicalBenqiSpec.zeroVirtualSharesDepositDos = true ∧
    canonicalBenqiSpec.retroactiveUnlockWindowAdmin = true ∧
    canonicalBenqiSpec.chainlinkLatestAnswerNoStaleness = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `StakedAvax.submit`)**. -/
theorem benqi_submit_hoare_spec (s s' : BenqiWorld) (user : BenqiAccount) (deposit : Nat)
    (hInv : BenqiGlobalInv s)
    (hStep : stepUser s (.submit user deposit) = .ok s') :
    BenqiGlobalInv s' ∧
    s'.cooldownPeriod = s.cooldownPeriod ∧
    s'.redeemPeriod = s.redeemPeriod ∧
    s'.paused = s.paused ∧
    s'.mintingPaused = s.mintingPaused ∧
    s'.lastExchangeRate = s.lastExchangeRate := by
  have hInv' := stepUser_preserves_inv s (.submit user deposit) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Uncapped Rewards & Retroactive Unlock-Window Seams)**. -/
theorem benqi_cross_protocol_seam :
    (∃ s1, stepAdmin witnessBenqiState (.accrueRewards 999900) = .ok s1 ∧
      BenqiGlobalInv s1 ∧
      stepUser s1 (.submit .bob 5000) = .error (.Revert "Invalid share count")) ∧
    (∃ s1, isWithinRedemption ⟨100, 50⟩ witnessBenqiState.cooldownPeriod witnessBenqiState.redeemPeriod 220 = true ∧
      stepAdmin witnessBenqiState (.setRedeemPeriod 10) = .ok s1 ∧
      BenqiGlobalInv s1 ∧
      stepUser s1 (.redeem .alice WAD 220) = .error (.Revert "Unlock request is not redeemable") ∧
      stepUser s1 (.cancelUnlock .alice 220) = .error (.Revert "Unlock request is expired")) :=
  ⟨counterexample_benqi_uncapped_rewards_zero_virtual_shares_dos,
   counterexample_benqi_retroactive_redeem_window_expiry_dos⟩

end Evm.Protocols.Benqi
