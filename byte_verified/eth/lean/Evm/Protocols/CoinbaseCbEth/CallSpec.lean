/-
  Evm/Protocols/CoinbaseCbEth/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Coinbase cbETH

  Exports `CbEthCallSpec` (pinned to `HardforkConfig.cancun`) and `cbeth_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`FiatTokenProxy` -> `StakedTokenV1` (`cbETH.sol:33`) -> `FiatTokenV2_1` ->
  `Blacklistable` + `Pausable`): `tier4UpgradeableAdmin` with `hasBlacklist = true`,
  `isUpgradeable = true`, and uncapped `updateExchangeRate` (`cbETH.sol:97-107`, only `> 0`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CoinbaseCbEth.Global

namespace Evm.Protocols.CoinbaseCbEth

open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for mainnet cbETH (`0xBe9895146f7AF43049ca1c1AE358B0541Ea49704`). -/
def cbethVerifiedTokenSpec : TokenSpec := {
  tokenAddr := addr 0xBe98
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := true, isUpgradeable := true }
}

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Coinbase `cbETH`. -/
structure CbEthCallSpec where
  hardfork           : HardforkConfig := HardforkConfig.cancun
  tokenSpec          : TokenSpec      := cbethVerifiedTokenSpec
  riskTier           : RiskTier       := classifyToken cbethVerifiedTokenSpec
  hasPausable        : Bool           := true
  hasBlacklist       : Bool           := true
  isUpgradeable      : Bool           := true
  hasRateCapOnChain  : Bool           := false -- `cbETH.sol:97-107` only checks `newExchangeRate > 0`
  hasRateFloor1e18   : Bool           := false -- no `>= 1e18` floor or cooldown on-chain
  reentrancySafe     : Bool           := true  -- `transfer`/`mint`/`burn` make no user callbacks
  deriving DecidableEq, Repr

def canonicalCbEthCallSpec : CbEthCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `cbETH` is `tier4UpgradeableAdmin`, has
    `hasBlacklist = true` & `isUpgradeable = true`, and is NOT `isSafeErc20`. -/
theorem cbeth_risk_classification :
    canonicalCbEthCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCbEthCallSpec.riskTier = .tier4UpgradeableAdmin ∧
    canonicalCbEthCallSpec.tokenSpec.flags.hasBlacklist = true ∧
    canonicalCbEthCallSpec.tokenSpec.flags.isUpgradeable = true ∧
    ¬ isSafeErc20 canonicalCbEthCallSpec.tokenSpec := by
  refine ⟨rfl, rfl, rfl, rfl, fun ⟨_, _, _, hbl⟩ => Bool.noConfusion hbl⟩

/-- **Spec Theorem 2 (Postcondition + Frame Condition for `transfer`)**:
    Preserves `GlobalInv`, conserves `totalSupply`, and does not mutate `exchangeRate`,
    `paused`, or `blacklisted`. -/
theorem cbeth_transfer_call_spec (s s' : CbEthWorld) (sender to : Address) (amt : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.transfer sender to amt) = .ok s') :
    GlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧ s'.exchangeRate = s.exchangeRate ∧
    s'.paused = s.paused ∧ s'.blacklisted = s.blacklisted := by
  have hInv' := stepUser_preserves_inv s (.transfer sender to amt) s' hInv hCall
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  by_cases hsame : (sender == to) = true <;>
    (simp [hsame] at hCall; subst hCall; exact ⟨hInv', rfl, rfl, rfl, rfl⟩)

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    Downstream lending/liquidation protocols holding `cbETH` as collateral MUST handle:
    (1) `Blacklistable` freezing transfers/liquidations while `paused = false`;
    (2) Centralized oracle `updateExchangeRate` dropping `exchangeRate` arbitrarily (down to `1` wei)
        with zero on-chain cap, floor, or cooldown, collapsing `backingValue`. -/
theorem cbeth_cross_protocol_seam :
    ∃ (s2 s3 : CbEthWorld) (user : Address),
      Reachable cbethSystem s2 ∧ s2.paused = false ∧ s2.balances user > 0 ∧
      (∀ to amt, stepUser s2 (.transfer user to amt) = .error .Blacklisted) ∧
      stepAdmin s2 (.updateExchangeRate s2.oracle 1) = .ok s3 ∧
      GlobalInv s3 ∧ s3.balances user = s2.balances user ∧
      backingValue s3 user < backingValue s2 user :=
  counterexample_cbeth_blacklist_and_rate_seam

end Evm.Protocols.CoinbaseCbEth
