/-
  Evm/Protocols/CompoundV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Compound V2
  Exports `CompoundV2CallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocolTop105`.
  Source-verified (`CToken.sol:293-312, 398-449, 1150-1155`, `CErc20.sol:147-187`, `CErc20Delegator.sol:11-45`):
    - Upgradeable `CErc20Delegator` / `Unitroller` proxy (`tier4UpgradeableAdmin`)
    - Storage-slot `nonReentrant` guard on all external state-mutating cToken entrypoints (`CToken.sol:1150-1155`)
    - Real seam: empty-market (`totalSupply = 1`) donation inflation rounds victim `mintFresh` to `0` cTokens
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CompoundV2.Global

namespace Evm.Protocols.CompoundV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def cTokenShareSpec : TokenSpec :=
  { tokenAddr := CETH_ADDR, decimals := 8, flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Compound V2 (`CToken` + `Comptroller`). -/
structure CompoundV2CallSpec where
  hardfork           : HardforkConfig   := HardforkConfig.cancun
  cTokenSpec         : TokenSpec        := cTokenShareSpec
  cTokenRiskTier     : RiskTier         := classifyToken cTokenShareSpec
  underlyingSafeReq  : TokenSpec → Prop := fun t => isSafeErc20 t
  isUpgradeable      : Bool             := true  -- `CErc20Delegator` + `Unitroller` proxy
  reentrancySafe     : Bool             := true  -- `nonReentrant` modifier (`CToken.sol:1150-1155`)
  hasEmptyMarketSeam : Bool             := true  -- `CToken.sol:431-448` allows `mintTokens = 0`
  preservesGlobalInv : ∀ s a s', GlobalInv s → compoundV2System.step s a = .ok s' → GlobalInv s'
  preservesSolvency  : ∀ s, Reachable compoundV2System s →
    isSafeErc20 s.token ∧ s.totalCash + s.totalBorrows ≥ s.totalReserves
  frameTokenSpec     : ∀ s a s', compoundV2System.step s a = .ok s' → s'.token = s.token

private theorem compoundv2_frame_token (s : CompoundV2World)
    (a : Action2 MintRedeemAction BorrowLiqAction) (s' : CompoundV2World)
    (hStep : compoundV2System.step s a = .ok s') : s'.token = s.token := by
  cases a with
  | a x => cases x with
    | mintFresh _ _ =>
      dsimp only [compoundV2System, compose2, stepMintRedeem] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | redeemFresh _ _ =>
      dsimp only [compoundV2System, compose2, stepMintRedeem] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | donateDirect _ =>
      dsimp only [compoundV2System, compose2, stepMintRedeem] at hStep; injection hStep with hEq; subst hEq; rfl
  | b x => cases x with
    | accrueInterest _ =>
      dsimp only [compoundV2System, compose2, stepBorrowLiq] at hStep; injection hStep with hEq; subst hEq; rfl
    | borrowFresh _ _ | repayBorrowFresh _ _ _ =>
      dsimp only [compoundV2System, compose2, stepBorrowLiq] at hStep
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | liquidateBorrowFresh _ _ _ _ =>
      dsimp only [compoundV2System, compose2, stepBorrowLiq] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `CompoundV2CallSpec` instance for `Evm.Ecosystem.CrossProtocolTop105`. -/
def canonicalCompoundV2CallSpec : CompoundV2CallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepMintRedeem_preserves s x s' hInv hStep
    | b x => exact stepBorrowLiq_preserves s x s' hInv hStep
  preservesSolvency := compoundv2_solvency_inductive
  frameTokenSpec    := compoundv2_frame_token

/-- Risk & hardfork classification (`Cancun`, upgradeable `tier4UpgradeableAdmin`, `isSafeErc20` cToken). -/
theorem compoundv2_risk_classification :
    canonicalCompoundV2CallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCompoundV2CallSpec.cTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalCompoundV2CallSpec.cTokenSpec.flags.isUpgradeable = true ∧
    isSafeErc20 canonicalCompoundV2CallSpec.cTokenSpec := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop105`. -/
theorem compoundv2_cross_protocol_seam :
    ∃ s2 s3, Reachable compoundV2System s2 ∧
      compoundV2System.step s2 (.a (.mintFresh (addr 0xB0B) 1000000)) = .ok s3 ∧
      s2.totalSupply = 1 ∧ calcMintTokens s2 1000000 = 0 ∧ s3.userCTokens (addr 0xB0B) = 0 ∧
      s3.totalCash = s2.totalCash + 1000000 ∧ calcRedeemAmount s3 1 = 2000001 :=
  counterexample_compoundv2_empty_market_inflation_seam

end Evm.Protocols.CompoundV2
