/-
  Evm/Protocols/BinanceWBeth/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for wBETH

  Exports `WBethCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`WrapTokenV3ETH.sol` -> `StakedTokenV3.sol` -> `FiatTokenV2_1` -> `Blacklistable`
  + `Pausable`): `Tier4_UpgradeableAdmin` with `hasBlacklist = true` and `isUpgradeable = true`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.BinanceWBeth.Global

namespace Evm.Protocols.BinanceWBeth

open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for mainnet wBETH (`0xa2E3356610840701BDf5611a53974510Ae27E2e1`). -/
def wbethVerifiedTokenSpec : TokenSpec := {
  tokenAddr := addr 0xa2E3
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := true, isUpgradeable := true }
}

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for wBETH. -/
structure WBethCallSpec where
  hardfork          : HardforkConfig := HardforkConfig.cancun
  tokenSpec         : TokenSpec      := wbethVerifiedTokenSpec
  riskTier          : RiskTier       := classifyToken wbethVerifiedTokenSpec
  hasPausable       : Bool           := true
  hasBlacklist      : Bool           := true
  isUpgradeable     : Bool           := true
  hasRateCapOnChain : Bool           := false -- `StakedTokenV3.sol:183-190` only checks `>= 1e18`
  reentrancySafe    : Bool           := true  -- `transfer`/`deposit` make no user-controlled callbacks

def canonicalWBethCallSpec : WBethCallSpec := {}

/-- wBETH is `tier4UpgradeableAdmin`, has `hasBlacklist = true` & `isUpgradeable = true`,
    and is NOT `isSafeErc20` (`Blacklistable.sol:56-79`). -/
theorem wbeth_risk_classification :
    canonicalWBethCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalWBethCallSpec.riskTier = .tier4UpgradeableAdmin ∧
    canonicalWBethCallSpec.tokenSpec.flags.hasBlacklist = true ∧
    canonicalWBethCallSpec.tokenSpec.flags.isUpgradeable = true ∧
    ¬ isSafeErc20 canonicalWBethCallSpec.tokenSpec := by
  refine ⟨rfl, rfl, rfl, rfl, fun ⟨_, _, _, hbl⟩ => Bool.noConfusion hbl⟩

/-- **Postcondition + Frame Condition (`transfer`)**: preserves `GlobalInv`, conserves
    `totalSupply`, and does not mutate `exchangeRate`, `paused`, or `blacklisted`. -/
theorem wbeth_transfer_call_spec (s s' : WBethWorld) (sender to : Address) (amt : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.transfer sender to amt) = .ok s') :
    GlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧ s'.exchangeRate = s.exchangeRate ∧
    s'.paused = s.paused ∧ s'.blacklisted = s.blacklisted := by
  have hInv' := stepUser_preserves_inv s (.transfer sender to amt) s' hInv hCall
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  by_cases hsame : (sender == to) = true <;> (simp [hsame] at hCall; subst hCall; exact ⟨hInv', rfl, rfl, rfl, rfl⟩)

/-- **Postcondition + Frame Condition (`deposit`)**: preserves `GlobalInv`, increments
    `ethBacking` by `ethAmt`, mints `floor(ethAmt * 1e18 / exchangeRate)` wBETH, and leaves
    `exchangeRate` and `paused` unchanged. -/
theorem wbeth_deposit_call_spec (s s' : WBethWorld) (sender : Address) (ethAmt : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.deposit sender ethAmt) = .ok s') :
    GlobalInv s' ∧ s'.ethBacking = s.ethBacking + ethAmt ∧
    s'.totalSupply = s.totalSupply + (ethAmt * EXCHANGE_RATE_UNIT) / s.exchangeRate ∧
    s'.exchangeRate = s.exchangeRate ∧ s'.paused = s.paused := by
  have hInv' := stepUser_preserves_inv s (.deposit sender ethAmt) s' hInv hCall
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Cross-Protocol Liveness & Oracle Seam Boundary**:
    Downstream lending markets (Aave V3 / Morpho Blue) holding wBETH as collateral CANNOT assume
    unconditional `VaultLiveness` (Law III) or monotonic `exchangeRate`. -/
theorem wbeth_cross_protocol_liveness_seam :
    (∃ s u, Reachable wbethSystem s ∧ s.paused = false ∧ s.balances u > 0 ∧
      ∀ to amt, stepUser s (.transfer u to amt) = .error .Blacklisted) ∧
    (∃ s s' u, Reachable wbethSystem s ∧
      stepAdmin s (.updateExchangeRate s.oracle EXCHANGE_RATE_UNIT 1) = .ok s' ∧
      backingValue s' u < backingValue s u) := by
  constructor
  · rcases counterexample_wbeth_blacklist_freezes_transfers with ⟨s, u, hr, hp, hb, htr, _⟩
    exact ⟨s, u, hr, hp, hb, htr⟩
  · exact counterexample_wbeth_rate_drop_reduces_backing_value

end Evm.Protocols.BinanceWBeth
