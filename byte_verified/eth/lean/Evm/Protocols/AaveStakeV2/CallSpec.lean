/-
  Evm/Protocols/AaveStakeV2/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Aave Safety Module
  Exports `AaveStakeV2CallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet `stkAAVE` Safety Module proxy).
    - Token Risk Classification (`TokenRiskProfile`):
        * `stkAAVE` (`StakedTokenV2.sol:24-28, 383-427`, `StakedTokenV2Rev3.sol:1450-1454`):
          Upgradeable proxy (`VersionedInitializable`), 0 transfer fee, non-rebasing, external
          `_aaveGovernance.onTransfer` callback hook (`StakedTokenV2.sol:423-426`) → `tier4UpgradeableAdmin`.
        * Underlying `AAVE` (`specAaveToken`): upgradeable proxy ERC-20 (`feeBps = 0`) → `tier4UpgradeableAdmin`.
    - Reentrancy & Integration Boundary: `StakedTokenV2.sol`, `StakedTokenV3.sol`, and `StakedTokenV2Rev3.sol`
      omit `ReentrancyGuard` and read-only reentrancy locks; `_beforeTokenTransfer` invokes
      `_aaveGovernance.onTransfer(from, to, amount)` before balance mutation. Downstream integrators holding
      `stkAAVE` MUST account for permissionless `stake(onBehalfOf, dust)` cooldown-delay griefing and
      `UNSTAKE_WINDOW` expiry liveness locks.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.AaveStakeV2.Global

namespace Evm.Protocols.AaveStakeV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for `stkAAVE` (`StakedTokenV2.sol:24-28, 423-426`). -/
def specStkAave : TokenSpec :=
  { tokenAddr := addr 0x4da2
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := true,
               hasBlacklist := false, isUpgradeable := true } }

/-- Canonical `TokenSpec` for underlying `AAVE` (`STAKED_TOKEN`, `StakedTokenV2.sol:36`). -/
def specAaveToken : TokenSpec :=
  { tokenAddr := addr 0x7Fc6
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Aave Safety Module (`stkAAVE`). -/
structure AaveStakeV2CallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  stkAaveToken              : TokenSpec      := specStkAave
  stakedToken               : TokenSpec      := specAaveToken
  stkAaveRiskTier           : RiskTier       := classifyToken specStkAave
  stakedTokenRiskTier       : RiskTier       := classifyToken specAaveToken
  hasReentrancyGuard        : Bool           := false
  hasReadOnlyReentrancyLock : Bool           := false
  cooldownGriefingSeam      : Bool           := true
  deriving DecidableEq, Repr

def canonicalAaveStakeV2Spec : AaveStakeV2CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Aave Safety Module is pinned to `HardforkConfig.cancun`; proxy-upgradeable `stkAAVE` (with governance
    transfer hook) and underlying `AAVE` both classify as `tier4UpgradeableAdmin`. -/
theorem aave_stake_v2_callspec_risk_profile :
    canonicalAaveStakeV2Spec.hardfork = HardforkConfig.cancun ∧
    canonicalAaveStakeV2Spec.stkAaveToken.flags.isUpgradeable = true ∧
    canonicalAaveStakeV2Spec.stkAaveToken.flags.hasCallbackHook = true ∧
    canonicalAaveStakeV2Spec.stkAaveRiskTier = .tier4UpgradeableAdmin ∧
    canonicalAaveStakeV2Spec.stakedTokenRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `cooldown`)**:
    Under `StakeGlobalInv s`, activating `cooldown()` preserves `StakeGlobalInv`, `totalSupply`,
    `balances`, `stakedPoolBalance`, and `assetIndex`, while setting `stakersCooldowns caller = s.timestamp`. -/
theorem aave_stake_v2_cooldown_hoare_spec (s s' : StakeWorld) (caller : StakeAccount)
    (hInv : StakeGlobalInv s) (hStep : stepStakeLifecycle s (.cooldown caller) = .ok s') :
    StakeGlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧ s'.balances = s.balances ∧
    s'.stakedPoolBalance = s.stakedPoolBalance ∧ s'.assetIndex = s.assetIndex ∧
    s'.stakersCooldowns caller = s.timestamp := by
  have hInv' := stepStakeLifecycle_preserves_inv s (.cooldown caller) s' hInv hStep
  simp only [stepStakeLifecycle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl, rfl, by simp [updAcc]⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Permissionless Cooldown-Delay Griefing & Unstake-Window Expiry)**:
    Downstream protocols integrating `stkAAVE` MUST account for permissionless `stake(onBehalfOf, dust)`
    pushing an active unstake window back into `"INSUFFICIENT_COOLDOWN"` and `UNSTAKE_WINDOW` expiry
    triggering `"UNSTAKE_WINDOW_FINISHED"`. -/
theorem aave_stake_v2_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5,
      stepStakeLifecycle witnessStakeInit (.stake .alice .alice 1000) = .ok s1 ∧ StakeGlobalInv s1 ∧
      stepStakeLifecycle s1 (.cooldown .alice) = .ok s2 ∧ StakeGlobalInv s2 ∧
      stepRewardsAndTime s2 (.advanceTime 864_001) = .ok s3 ∧ StakeGlobalInv s3 ∧
      stepStakeLifecycle s3 (.stake .attacker .alice 1) = .ok s4 ∧ StakeGlobalInv s4 ∧
      s4.stakersCooldowns .alice = 2_000_863 ∧
      stepStakeLifecycle s4 (.redeem .alice 1000) = .error (.Revert "INSUFFICIENT_COOLDOWN") ∧
      stepRewardsAndTime s3 (.advanceTime 172_800) = .ok s5 ∧ StakeGlobalInv s5 ∧
      stepStakeLifecycle s5 (.redeem .alice 1000) = .error (.Revert "UNSTAKE_WINDOW_FINISHED") :=
  counterexample_aave_stake_v2_cooldown_griefing_and_window_expiry_seam.2

end Evm.Protocols.AaveStakeV2
