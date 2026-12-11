/-
  Evm/Protocols/Swell/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Swell (`swETH` / `rswETH`)

  Exports `SwellCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop105`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `swETH` (`swETH.sol:27-33`) is an upgradeable ERC-20 (`ERC20Upgradeable`) with
          oracle-controlled exchange rate (`swETHToETHRate`), classifying as
          `tier4UpgradeableAdmin` (while still non-rebasing, 0-fee, no callback hook).
    - Repricing Oracle & Slashing Boundary:
        * `swETH.deposit` (`swETH.sol:161-195`) forwards native ETH via `sendValue` to
          `DepositManager` after `_mint` and checks `coreMethodsPaused()`.
        * `swETH.reprice` (`swETH.sol:204-346`) enforces `minimumRepriceTime` and
          `maximumRepriceDifferencePercentage`. If severe slashing exceeds `maxRepriceDiffBps`,
          `reprice` reverts (`RepriceDifferenceTooLarge`), freezing `swETHToETHRate` at the
          stale pre-slashing rate before `RepricingOracle.lockdown()` (`RepricingOracle.sol:127`).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Swell.Global

namespace Evm.Protocols.Swell

open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Swell (`swETH` / `rswETH`) LST/LRT Oracle. -/
structure SwellCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  lstToken                   : TokenSpec      := specSwEth
  lstRiskTier                : RiskTier       := classifyToken specSwEth
  repriceBoundCanFreezeRate  : Bool           := true
  slashingCanReduceRate      : Bool           := true
  minRepriceTimeEnforced     : Bool           := true
  deriving DecidableEq, Repr

def canonicalSwellSpec : SwellCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Swell is pinned to `HardforkConfig.cancun`, `swETH` is classified as
    `tier4UpgradeableAdmin` (upgradeable proxy + oracle-driven rate) while satisfying
    `isSafeErc20` (non-rebasing, 0-fee, no callback hook, no blacklist), and repricing
    bound freeze + slashing rate-drop boundaries are active. -/
theorem swell_callspec_risk_profile :
    canonicalSwellSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSwellSpec.lstRiskTier = .tier4UpgradeableAdmin ∧
    isSafeErc20 canonicalSwellSpec.lstToken ∧
    canonicalSwellSpec.repriceBoundCanFreezeRate = true ∧
    canonicalSwellSpec.slashingCanReduceRate = true ∧
    canonicalSwellSpec.minRepriceTimeEnforced = true := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `swETH.deposit`)**:
    Under `SwellGlobalInv s`, a successful deposit preserves `SwellGlobalInv`
    (exact `swETH` supply conservation) and leaves `swEthToEthRate`, `maxRepriceDiffBps`,
    `minRepriceTime`, `lastRepriceTimestamp`, and `paused` unchanged (frame condition). -/
theorem swell_deposit_hoare_spec (s s' : SwellWorld) (user : SwellAccount) (ethAmount : Nat)
    (hInv : SwellGlobalInv s)
    (hStep : stepUser s (.deposit user ethAmount) = .ok s') :
    SwellGlobalInv s' ∧
    s'.swEthToEthRate = s.swEthToEthRate ∧
    s'.maxRepriceDiffBps = s.maxRepriceDiffBps ∧
    s'.minRepriceTime = s.minRepriceTime ∧
    s'.lastRepriceTimestamp = s.lastRepriceTimestamp ∧
    s'.paused = s.paused := by
  have hInv' := stepUser_preserves_inv s (.deposit user ethAmount) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Reprice Bound & Stale Oracle Seam)**:
    Downstream lending/DEX protocols consuming `swETH.swETHToETHRate()` / `getRate()` MUST
    account for BOTH (a) rate-decreasing reprices on slashing and (b) `RepriceDifferenceTooLarge`
    reverts (`swETH.sol:263-265`) freezing the on-chain rate at the stale pre-slashing value. -/
theorem swell_cross_protocol_seam :
    ∃ s1,
      stepReprice witnessSwellState (.reprice (98 * WAD) 0 (100 * WAD) 1000 5000) = .ok s1 ∧
      SwellGlobalInv s1 ∧
      s1.swEthToEthRate < witnessSwellState.swEthToEthRate ∧
      stepReprice s1 (.reprice (88 * WAD) 0 (100 * WAD) 1000 9000) =
        .error (.Revert "RepriceDifferenceTooLarge") :=
  counterexample_swell_reprice_bound_stale_oracle_seam

end Evm.Protocols.Swell
