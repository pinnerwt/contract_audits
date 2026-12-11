/-
  Evm/Protocols/RocketPool/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Rocket Pool

  Exports `RocketPoolCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocol`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `rETH` (`0xae78...`): non-rebasing, non-blacklistable, 0 fee, no ERC-777 hook
          (`isSafeErc20 = true`), YET `tier4UpgradeableAdmin` because `RocketTokenRETH`
          resolves `rocketNetworkBalances` / `rocketDepositPool` via upgradeable `RocketStorage`
          (`RocketTokenRETH.sol:41, 53, 73, 94, 131`).
    - Reentrancy Boundary: `RocketTokenRETH.burn` burns rETH BEFORE `withdrawDepositCollateral`
      and `msg.sender.transfer(ethAmount)` (`RocketTokenRETH.sol:116-120`, strict CEI).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.RocketPool.Global

namespace Evm.Protocols.RocketPool

open Evm.Vm
open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Rocket Pool `rETH`:
    non-rebasing, non-blacklistable, 0 transfer fee, no callback hook, upgradeable-via-RocketStorage. -/
def specReth : TokenSpec :=
  { tokenAddr := addr 0xae78
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Rocket Pool (`rETH` + `RocketDepositPool`). -/
structure RocketPoolCallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun
  rethToken            : TokenSpec      := specReth
  rethRiskTier         : RiskTier       := classifyToken specReth
  hasTransferCallback  : Bool           := false
  burnReentrancyCEI    : Bool           := true
  burnLiquidityBounded : Bool           := true
  slashingRateExposed  : Bool           := true
  deriving DecidableEq, Repr

def canonicalRocketPoolSpec : RocketPoolCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Rocket Pool is pinned to `HardforkConfig.cancun`; `rETH` satisfies `isSafeErc20`
    (non-rebasing, non-blacklistable, exact delivery), while RocketStorage upgradeability
    places it in `tier4UpgradeableAdmin`. -/
theorem rocketpool_callspec_risk_profile :
    canonicalRocketPoolSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalRocketPoolSpec.rethToken ∧
    canonicalRocketPoolSpec.rethToken.flags.isRebasing = false ∧
    canonicalRocketPoolSpec.rethToken.flags.hasBlacklist = false ∧
    canonicalRocketPoolSpec.rethToken.flags.isUpgradeable = true ∧
    canonicalRocketPoolSpec.rethRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `RocketTokenRETH.transfer`)**:
    Under `RocketPoolGlobalInv s`, a successful `transfer` preserves `RocketPoolGlobalInv`,
    `totalEth`, `rethSupply`, `getExchangeRate`, and `getTotalCollateral`. -/
theorem rocketpool_transfer_hoare_spec (s s' : RocketPoolWorld)
    (sender recipient : RocketAccount) (amt : Nat)
    (hInv : RocketPoolGlobalInv s)
    (hStep : stepUser s (.transfer sender recipient amt) = .ok s') :
    RocketPoolGlobalInv s' ∧ s'.totalEth = s.totalEth ∧ s'.rethSupply = s.rethSupply ∧
    getExchangeRate s' = getExchangeRate s ∧ getTotalCollateral s' = getTotalCollateral s := by
  have hInv' := stepUser_preserves_inv s (.transfer sender recipient amt) s' hInv hStep
  simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seams — Burn Liveness + Slashing Rate Drop)**:
    Downstream lending/liquidation protocols integrating `rETH` as collateral MUST handle:
    (1) `RocketTokenRETH.burn` reverts when liquid collateral `< ethAmount` (Law III);
    (2) Beacon Chain slashing strictly drops `getExchangeRate()` without mutating `userReth`. -/
theorem rocketpool_cross_protocol_seams :
    (stepUser witnessRocketState (.burn .alice (10 * ONE_ETH)) =
      .error (.Revert "Insufficient ETH balance for exchange")) ∧
    (∃ s', stepBeacon witnessRocketState (.updateNetworkBalancesSlash (10 * ONE_ETH)) = .ok s' ∧
      RocketPoolGlobalInv s' ∧ s'.userReth .alice = witnessRocketState.userReth .alice ∧
      getExchangeRate s' < getExchangeRate witnessRocketState) :=
  ⟨counterexample_rocketpool_burn_liquidity_block.2.2.2.2,
   counterexample_rocketpool_slashing_rate_drop⟩

end Evm.Protocols.RocketPool
