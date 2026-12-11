/-
  Evm/Protocols/LiquityV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Liquity V2 (`BOLD`)

  Exports `LiquityV2CallSpec` (pinned to `HardforkConfig.cancun`) and `liquityv2_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`.
  Source-verified (`TroveManager.sol`, `StabilityPool.sol`, `BorrowerOperations.sol`, `BoldToken.sol`):
  immutable governance-free collateral branch with user-set `annualInterestRate` troves, Stability Pool
  liquidation offsets (`MIN_BOLD_IN_SP`), lowest-rate redemption queue (`TroveManager.sol:747-845`),
  and irreversible branch `shutdown` (`TroveManager.sol:934-938`, `BorrowerOperations.sol:1219-1252`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.LiquityV2.Global

namespace Evm.Protocols.LiquityV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for Liquity V2 `BOLD` (`BoldToken.sol`: non-upgradeable, 0% fee, no blacklist). -/
def boldVerifiedTokenSpec : TokenSpec := {
  tokenAddr := addr 0xB01D
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := false, isUpgradeable := false }
}

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Liquity V2 (`BOLD`). -/
structure LiquityV2CallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  tokenSpec                : TokenSpec      := boldVerifiedTokenSpec
  riskTier                 : RiskTier       := classifyToken boldVerifiedTokenSpec
  redemptionTargetsLowRate : Bool           := true  -- `TroveManager.sol:770,777-824` (ignores high ICR)
  shutdownDisablesBorrow   : Bool           := true  -- `TroveManager.sol:934-938`, `BorrowerOperations.sol:1311-1312`
  spMinDepositFloor        : Bool           := true  -- `TroveManager.sol:434-435`, `StabilityPool.sol:318`
  reentrancyGuard          : Bool           := false -- CEI + immutable pool contracts

def canonicalLiquityV2CallSpec : LiquityV2CallSpec := {}

/-- `BOLD` is `tier0Safe` at the ERC-20 transfer layer, pinned to `HardforkConfig.cancun`, while
    explicitly flagging lowest-rate redemption targeting and irreversible branch shutdown. -/
theorem liquityv2_risk_classification :
    canonicalLiquityV2CallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalLiquityV2CallSpec.riskTier = .tier0Safe ∧
    isSafeErc20 canonicalLiquityV2CallSpec.tokenSpec ∧
    canonicalLiquityV2CallSpec.redemptionTargetsLowRate = true ∧
    canonicalLiquityV2CallSpec.shutdownDisablesBorrow = true := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`openOrBorrow`)**: preserves `GlobalInv`, increases
    `activeEth` by `collAdd` and `totalBoldDebt` by `debtAdd`, and leaves `spBoldDeposits` and
    `shutdownTime` unchanged (`BorrowerOperations.sol:201-240`). -/
theorem liquityv2_borrow_call_spec (s s' : LiquityV2World) (owner : Address) (collAdd debtAdd rateBps : Nat)
    (hInv : GlobalInv s) (hCall : stepTrove s (.openOrBorrow owner collAdd debtAdd rateBps) = .ok s') :
    GlobalInv s' ∧ s'.activeEth = s.activeEth + collAdd ∧ s'.totalBoldDebt = s.totalBoldDebt + debtAdd ∧
    s'.spBoldDeposits = s.spBoldDeposits ∧ s'.shutdownTime = s.shutdownTime := by
  have hInv' := stepTrove_preserves_inv s (.openOrBorrow owner collAdd debtAdd rateBps) s' hInv hCall
  unfold stepTrove at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`provideToSP`)**: preserves `GlobalInv`, increases
    `spBoldDeposits` by `topUp`, and leaves `activeEth`, `totalBoldDebt`, and `shutdownTime`
    unchanged (`StabilityPool.sol:227-262`). -/
theorem liquityv2_sp_provide_call_spec (s s' : LiquityV2World) (topUp : Nat)
    (hInv : GlobalInv s) (hCall : stepTrove s (.provideToSP topUp) = .ok s') :
    GlobalInv s' ∧ s'.spBoldDeposits = s.spBoldDeposits + topUp ∧
    s'.activeEth = s.activeEth ∧ s'.totalBoldDebt = s.totalBoldDebt ∧ s'.shutdownTime = s.shutdownTime := by
  have hInv' := stepTrove_preserves_inv s (.provideToSP topUp) s' hInv hCall
  unfold stepTrove at hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Cross-Protocol Seams Boundary (`Evm.Ecosystem.CrossProtocolTop105`)**:
    downstream vaults/loopers holding Liquity V2 troves CANNOT assume high ICR protects against
    redemption (lowest `annualInterestRate` is redeemed first regardless of ICR) nor that borrowing
    remains live after branch `shutdown` (`TroveManager.sol:747-845,934-938`). -/
theorem liquityv2_cross_protocol_seam :
    ∃ sRed sShut troveLowRate troveHighRate,
      Reachable liquityV2System sRed ∧ Reachable liquityV2System sShut ∧
      sRed.troveEth troveLowRate = 4 ∧ sRed.troveDebt troveLowRate = 0 ∧
      sRed.troveEth troveHighRate = 6 ∧ sRed.troveDebt troveHighRate = 1000 ∧
      sShut.shutdownTime = 1000 ∧
      stepTrove sShut (.openOrBorrow (addr 30) 10 100 500) = .error (.Revert "LiquityV2/branch-shutdown") :=
  counterexample_liquityv2_rate_redemption_and_shutdown_seam

end Evm.Protocols.LiquityV2
