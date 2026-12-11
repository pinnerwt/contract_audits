/-
  Evm/Protocols/FalconFinance/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Falcon Finance (USDf / sUSDf)

  Exports `FalconCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`USDf.sol:10-56`, `sUSDf.sol:15-296`): Upgradeable ERC-4626 (`ERC4626Upgradeable`,
  `AccessControlUpgradeable`) with `isRestricted` blacklist & confiscation (`redistributeLockedAmount`),
  cooldown silo (`cooldownDuration > 0` disables `withdraw`/`redeem`), and no `ReentrancyGuard`.
  Classified as `tier4UpgradeableAdmin` (`¬ isSafeErc20`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.FalconFinance.Global

namespace Evm.Protocols.FalconFinance
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for mainnet `sUSDf` (`StakedUSDf` upgradeable proxy). -/
def susdfVerifiedTokenSpec : TokenSpec := {
  tokenAddr := addr 0xC8CF
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := true, isUpgradeable := true }
}

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Falcon Finance `sUSDf`. -/
structure FalconCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  tokenSpec             : TokenSpec      := susdfVerifiedTokenSpec
  riskTier              : RiskTier       := classifyToken susdfVerifiedTokenSpec
  hasBlacklist          : Bool           := true  -- `isRestricted` on `USDf.sol:16` & `sUSDf.sol:34`
  hasConfiscation       : Bool           := true  -- `redistributeLockedAmount` (`sUSDf.sol:92-108`)
  hasCooldown           : Bool           := true  -- `sUSDf.sol:23, 121-177` disables atomic `withdraw`/`redeem`
  hasLinearVesting      : Bool           := true  -- up to 7-day linear vesting (`sUSDf.sol:21, 195-205`)
  reentrancyGuard       : Bool           := false -- no `ReentrancyGuard` in `sUSDf.sol`

def canonicalFalconCallSpec : FalconCallSpec := {}

/-- `sUSDf` is `tier4UpgradeableAdmin` (upgradeable proxy + blacklist), pinned to
    `HardforkConfig.cancun`, and is NOT `isSafeErc20` (`USDf.sol:10,51-56`, `sUSDf.sol:15,83-108`). -/
theorem falcon_risk_classification :
    canonicalFalconCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalFalconCallSpec.riskTier = .tier4UpgradeableAdmin ∧
    canonicalFalconCallSpec.tokenSpec.flags.hasBlacklist = true ∧
    canonicalFalconCallSpec.tokenSpec.flags.isUpgradeable = true ∧
    ¬ isSafeErc20 canonicalFalconCallSpec.tokenSpec := by
  refine ⟨rfl, rfl, rfl, rfl, fun ⟨_, _, _, hbl⟩ => Bool.noConfusion hbl⟩

/-- **Postcondition + Frame Condition (`deposit`)**: preserves `GlobalInv`, increases `actualUsdfBal`
    by `assets`, mints `previewDeposit s assets` shares, and preserves `cooldownDuration`, `vestingAmount`, `restricted`. -/
theorem falcon_deposit_call_spec (s s' : FalconWorld) (caller receiver : Address) (assets : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.deposit caller receiver assets) = .ok s') :
    GlobalInv s' ∧ s'.actualUsdfBal = s.actualUsdfBal + assets ∧
    s'.totalShares = s.totalShares + previewDeposit s assets ∧
    s'.cooldownDuration = s.cooldownDuration ∧ s'.vestingAmount = s.vestingAmount ∧
    s'.restricted = s.restricted := by
  have hInv' := stepUser_preserves_inv s (.deposit caller receiver assets) s' hInv hCall
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`transfer`)**: preserves `GlobalInv`, conserves `totalShares`
    and `actualUsdfBal`, and leaves `cooldownDuration` and `restricted` unchanged. -/
theorem falcon_transfer_call_spec (s s' : FalconWorld) (sender to : Address) (amt : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.transfer sender to amt) = .ok s') :
    GlobalInv s' ∧ s'.totalShares = s.totalShares ∧ s'.actualUsdfBal = s.actualUsdfBal ∧
    s'.cooldownDuration = s.cooldownDuration ∧ s'.restricted = s.restricted := by
  have hInv' := stepUser_preserves_inv s (.transfer sender to amt) s' hInv hCall
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  by_cases hsame : (sender == to) = true <;> (simp [hsame] at hCall; subst hCall; exact ⟨hInv', rfl, rfl, rfl, rfl⟩)

/-- **Cross-Protocol Seams Boundary**: downstream integrators CANNOT assume unconditional
    `VaultLiveness`, atomic ERC-4626 `redeem`, or underflow-free `totalAssets()`:
    (1) `isRestricted` permits confiscation while missing `_update` lets restricted users transfer out;
    (2) `cooldownDuration > 0` reverts direct `redeem` and enforces a silo wait before `unstake`;
    (3) `setVestingPeriod` can retroactively raise `getUnvestedAmount()` above `actualUsdfBal`. -/
theorem falcon_cross_protocol_seams :
    (∃ s s' u, Reachable falconSystem s ∧ s.shares u > 0 ∧
      stepAdmin s (.redistributeLockedAmount s.admin u false) = .ok s' ∧ s'.shares u = 0) ∧
    (∃ s s' u, Reachable falconSystem s ∧ s.cooldownDuration > 0 ∧
      (∀ r a, stepUser s (.redeem u r a) = .error (.Revert "ExpectedCooldownOff")) ∧
      stepUser s (.cooldownShares u (s.shares u)) = .ok s' ∧
      stepUser s' (.unstake u u) = .error (.Revert "CooldownNotEnded")) ∧
    (∃ s s', Reachable falconSystem s ∧
      rawSetVestingPeriod s s.admin (7 * 86400) = .ok s' ∧ s'.actualUsdfBal < unvestedAmount s') := by
  refine ⟨?_, ?_, counterexample_falcon_vesting_period_underflow⟩
  · rcases counterexample_falcon_restriction_or_cooldown_seam.1 with ⟨s, s', _, u, hr, hpos, hred, h0, _, _, _⟩
    exact ⟨s, s', u, hr, hpos, hred, h0⟩
  · exact counterexample_falcon_restriction_or_cooldown_seam.2

end Evm.Protocols.FalconFinance
