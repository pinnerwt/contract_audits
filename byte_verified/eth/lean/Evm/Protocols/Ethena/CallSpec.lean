/-
  Evm/Protocols/Ethena/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Ethena (sUSDe)

  Exports `EthenaCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`sUSDe.sol` / `StakedUSDeV2` -> `StakedUSDe` -> `ERC4626` + `ReentrancyGuard`):
  non-upgradeable ERC-4626 with `FULL_RESTRICTED_STAKER_ROLE` blacklist & confiscation
  (`redistributeLockedAmount`) and non-standard ERC-4626 cooldown (`cooldownDuration > 0`
  disables `withdraw`/`redeem`). Classified as `tier2BlacklistOrPausable` (`¬ isSafeErc20`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Ethena.Global

namespace Evm.Protocols.Ethena

open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for mainnet `sUSDe` (`0x9D39A5DE30e57443BfF2A8307A4256c8797A3497`). -/
def susdeVerifiedTokenSpec : TokenSpec := {
  tokenAddr := addr 0x9D39
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := true, isUpgradeable := false }
}

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Ethena `sUSDe`. -/
structure EthenaCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  tokenSpec             : TokenSpec      := susdeVerifiedTokenSpec
  riskTier              : RiskTier       := classifyToken susdeVerifiedTokenSpec
  hasBlacklist          : Bool           := true  -- `SOFT/FULL_RESTRICTED_STAKER_ROLE` (`StakedUSDe.sol:28-30`)
  hasConfiscation       : Bool           := true  -- `redistributeLockedAmount` (`StakedUSDe.sol:138-154`)
  hasCooldown           : Bool           := true  -- `sUSDe.sol:24-38, 54-75` disables atomic `withdraw`/`redeem`
  hasLinearVesting      : Bool           := true  -- 8-hour linear vesting (`StakedUSDe.sol:32, 168-180`)
  reentrancyGuard       : Bool           := true  -- OZ `ReentrancyGuard` on `_deposit`, `_withdraw`, `transferInRewards`

def canonicalEthenaCallSpec : EthenaCallSpec := {}

/-- `sUSDe` is `tier2BlacklistOrPausable`, pinned to `HardforkConfig.cancun`, has
    `hasBlacklist = true`, and is NOT `isSafeErc20` (`StakedUSDe.sol:251-258`). -/
theorem ethena_risk_classification :
    canonicalEthenaCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalEthenaCallSpec.riskTier = .tier2BlacklistOrPausable ∧
    canonicalEthenaCallSpec.tokenSpec.flags.hasBlacklist = true ∧
    ¬ isSafeErc20 canonicalEthenaCallSpec.tokenSpec := by
  refine ⟨rfl, rfl, rfl, fun ⟨_, _, _, hbl⟩ => Bool.noConfusion hbl⟩

/-- **Postcondition + Frame Condition (`deposit`)**: preserves `GlobalInv` (solvency & vesting
    conservation), increases `actualUsdeBal` by `assets`, mints `previewDeposit s assets` shares,
    and leaves `cooldownDuration`, `vestingAmount`, and `fullRestricted` unchanged. -/
theorem ethena_deposit_call_spec (s s' : EthenaWorld) (caller receiver : Address) (assets : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.deposit caller receiver assets) = .ok s') :
    GlobalInv s' ∧ s'.actualUsdeBal = s.actualUsdeBal + assets ∧
    s'.totalShares = s.totalShares + previewDeposit s assets ∧
    s'.cooldownDuration = s.cooldownDuration ∧ s'.vestingAmount = s.vestingAmount ∧
    s'.fullRestricted = s.fullRestricted := by
  have hInv' := stepUser_preserves_inv s (.deposit caller receiver assets) s' hInv hCall
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`transfer`)**: preserves `GlobalInv`, conserves
    `totalShares` and `actualUsdeBal`, and does not mutate `cooldownDuration` or `fullRestricted`. -/
theorem ethena_transfer_call_spec (s s' : EthenaWorld) (sender to : Address) (amt : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.transfer sender to amt) = .ok s') :
    GlobalInv s' ∧ s'.totalShares = s.totalShares ∧ s'.actualUsdeBal = s.actualUsdeBal ∧
    s'.cooldownDuration = s.cooldownDuration ∧ s'.fullRestricted = s.fullRestricted := by
  have hInv' := stepUser_preserves_inv s (.transfer sender to amt) s' hInv hCall
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  by_cases hsame : (sender == to) = true <;> (simp [hsame] at hCall; subst hCall; exact ⟨hInv', rfl, rfl, rfl, rfl⟩)

/-- **Cross-Protocol Seams Boundary**:
    Downstream lending/vault protocols integrating `sUSDe` CANNOT assume unconditional
    `VaultLiveness` (Law III) or atomic ERC-4626 `redeem`:
    (1) `FULL_RESTRICTED_STAKER_ROLE` freezes transfers/withdrawals and permits confiscation;
    (2) `cooldownDuration > 0` reverts direct `redeem` and enforces a silo wait before `unstake`. -/
theorem ethena_cross_protocol_seams :
    (∃ s s' u t, Reachable ethenaSystem s ∧ s.shares u > 0 ∧
      stepAdmin s (.redistributeLockedAmount s.owner u t) = .ok s' ∧ s'.shares u = 0) ∧
    (∃ s s' u, Reachable ethenaSystem s ∧ s.cooldownDuration > 0 ∧
      (∀ r a, stepUser s (.redeem u r a) = .error (.Revert "OperationNotAllowed")) ∧
      stepUser s (.cooldownShares u (s.shares u)) = .ok s' ∧
      stepUser s' (.unstake u) = .error (.Revert "InvalidCooldown")) := by
  constructor
  · rcases counterexample_ethena_full_restriction_confiscation with ⟨s, s', u, t, hr, hpos, _, _, hred, h0, _⟩
    exact ⟨s, s', u, t, hr, hpos, hred, h0⟩
  · rcases counterexample_ethena_cooldown_blocks_atomic_redeem with ⟨s, s', u, hr, hcd, _, hred, hcs, huns⟩
    exact ⟨s, s', u, hr, hcd, hred, hcs, huns⟩

end Evm.Protocols.Ethena
