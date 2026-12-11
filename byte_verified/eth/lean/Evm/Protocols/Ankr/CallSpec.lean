/-
  Evm/Protocols/Ankr/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Ankr (`ankrETH` / `AETH_R23`)

  Exports `AnkrCallSpec` (pinned to `HardforkConfig.cancun`) and `ankr_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `ankrETH` (`0xE95A...`): upgradeable `ERC20UpgradeSafe` (`ankrETH.sol:13, 47-53`),
          non-rebasing (`isRebasing = false`, `ankrETH.sol:55-57`), 0 transfer fee, no callback hook,
          YET **blacklistable/freezable** (`_frozen` + `_beforeTokenTransfer`, `ankrETH.sol:176-207`)
          and **pausable** (`whenNotPaused("transfer")`, `ankrETH.sol:168, 240-266`), so
          `¬ isSafeErc20 specAnkrEth` and `classifyToken specAnkrEth = .tier4UpgradeableAdmin`.
    - Admin/Oracle Seam: `_checkRatioRules` reverts when yield > `_RATIO_THRESHOLD` (`ankrETH.sol:98-101`),
      while `repairRatio` (`ankrETH.sol:106-109`) bypasses all checks and can increase `ratio` (reducing ETH/ankrETH).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Ankr.Global

namespace Evm.Protocols.Ankr
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Ankr `ankrETH`:
    non-rebasing, 0 fee, no callback hook, freezable/blacklistable (`_frozen`), upgradeable admin. -/
def specAnkrEth : TokenSpec :=
  { tokenAddr := addr 0xE95A
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Ankr (`ankrETH` / `AETH_R23`). -/
structure AnkrCallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  ankrEthToken           : TokenSpec      := specAnkrEth
  ankrEthRiskTier        : RiskTier       := classifyToken specAnkrEth
  hasTransferCallback    : Bool           := false
  isPausableAndFreezable : Bool           := true
  ratioAndPauseSeam      : Bool           := true
  deriving DecidableEq, Repr

def canonicalAnkrSpec : AnkrCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Ankr `ankrETH` is pinned to `HardforkConfig.cancun`; it is non-rebasing yet freezable (`hasBlacklist = true`)
    and upgradeable (`isUpgradeable = true`), so `¬ isSafeErc20` and `tier4UpgradeableAdmin`. -/
theorem ankr_callspec_risk_profile :
    canonicalAnkrSpec.hardfork = HardforkConfig.cancun ∧
    ¬ isSafeErc20 canonicalAnkrSpec.ankrEthToken ∧
    canonicalAnkrSpec.ankrEthToken.flags.isRebasing = false ∧
    canonicalAnkrSpec.ankrEthToken.flags.hasBlacklist = true ∧
    canonicalAnkrSpec.ankrEthToken.flags.isUpgradeable = true ∧
    canonicalAnkrSpec.ankrEthRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, (fun h => by cases h.2.2.2), rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `repairRatio`)**:
    Under `AnkrGlobalInv s`, `repairRatio` preserves `AnkrGlobalInv` and leaves `totalSupply`,
    `userBal`, `paused`, and `ratioThreshold` unchanged while overwriting `ratio`. -/
theorem ankr_repairRatio_hoare_spec (s s' : AnkrWorld) (caller : AnkrAccount) (newRatio : Nat)
    (hInv : AnkrGlobalInv s)
    (hStep : stepOperator s (.repairRatio caller newRatio) = .ok s') :
    AnkrGlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧
    s'.userBal = s.userBal ∧ s'.paused = s.paused ∧
    s'.ratioThreshold = s.ratioThreshold ∧ s'.ratio = newRatio := by
  have hInv' := stepOperator_preserves_inv s (.repairRatio caller newRatio) s' hInv hStep
  simp only [stepOperator] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Ratio-Threshold Freeze, `repairRatio` Haircut & Transfer Pause)**:
    Downstream protocols integrating `ankrETH` MUST account for:
    (1) `updateRatio` reverting when yield exceeds `_RATIO_THRESHOLD`,
    (2) owner's `repairRatio` increasing `ratio` and reducing `sharesToBonds` (ETH per `ankrETH`),
    (3) `pause("transfer")` blocking ERC-20 transfers. -/
theorem ankr_cross_protocol_seam :
    ∃ s1 s2,
      stepOperator witnessAnkrState (.updateRatio .operator (85 * 10 ^ 16)) =
        .error (.Revert "AETH: new ratio not in threshold range") ∧
      stepOperator witnessAnkrState (.updateRatio .operator WAD) =
        .error (.Revert "AETH: new ratio cannot be greater than old") ∧
      stepOperator witnessAnkrState (.repairRatio .owner WAD) = .ok s1 ∧ AnkrGlobalInv s1 ∧
      sharesToBonds s1 (100 * WAD) < sharesToBonds witnessAnkrState (100 * WAD) ∧
      stepOperator s1 (.setPaused .owner true) = .ok s2 ∧ AnkrGlobalInv s2 ∧
      stepUser s2 (.transfer .alice .bob (10 * WAD)) = .error (.Revert "This action currently paused") :=
  counterexample_ankr_ratio_and_pause_seam.2

end Evm.Protocols.Ankr
