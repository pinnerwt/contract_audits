/-
  Evm/Protocols/Moonwell/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Moonwell V2
  Exports `MoonwellCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocolTop105`.
  Source-verified (`MToken.sol:438-480, 675-785, 2216-2221`, `MErc20.sol:205-256`, `MErc20Delegator.sol:13-50`):
    - Upgradeable `MErc20Delegator` / `Unitroller` proxy (`tier4UpgradeableAdmin`)
    - Storage-slot `nonReentrant` guard on all external state-mutating mToken entrypoints (`MToken.sol:2216-2221`)
    - Real seam: empty-market (`totalSupply = 1`) donation inflation rounds victim `mintFresh` to `0` mTokens
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Moonwell.Global

namespace Evm.Protocols.Moonwell
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def mTokenShareSpec : TokenSpec :=
  { tokenAddr := MWETH_ADDR, decimals := 8, flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Moonwell V2 (`MToken` + `Comptroller`). -/
structure MoonwellCallSpec where
  hardfork           : HardforkConfig   := HardforkConfig.cancun
  mTokenSpec         : TokenSpec        := mTokenShareSpec
  mTokenRiskTier     : RiskTier         := classifyToken mTokenShareSpec
  underlyingSafeReq  : TokenSpec → Prop := fun t => isSafeErc20 t
  isUpgradeable      : Bool             := true  -- `MErc20Delegator` + `Unitroller` proxy
  reentrancySafe     : Bool             := true  -- `nonReentrant` modifier (`MToken.sol:2216-2221`)
  hasEmptyMarketSeam : Bool             := true  -- `MToken.sol:740-782` allows `mintTokens = 0`
  preservesGlobalInv : ∀ s a s', GlobalInv s → moonwellSystem.step s a = .ok s' → GlobalInv s'
  preservesSolvency  : ∀ s, Reachable moonwellSystem s →
    isSafeErc20 s.token ∧ s.totalCash + s.totalBorrows ≥ s.totalReserves
  frameTokenSpec     : ∀ s a s', moonwellSystem.step s a = .ok s' → s'.token = s.token

private theorem moonwell_frame_token (s : MoonwellWorld)
    (a : Action2 MintRedeemAction BorrowLiqAction) (s' : MoonwellWorld)
    (hStep : moonwellSystem.step s a = .ok s') : s'.token = s.token := by
  cases a with
  | a x => cases x with
    | mintFresh _ _ =>
      dsimp only [moonwellSystem, compose2, stepMintRedeem] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | redeemFresh _ _ =>
      dsimp only [moonwellSystem, compose2, stepMintRedeem] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | donateDirect _ =>
      dsimp only [moonwellSystem, compose2, stepMintRedeem] at hStep; injection hStep with hEq; subst hEq; rfl
  | b x => cases x with
    | accrueInterest _ =>
      dsimp only [moonwellSystem, compose2, stepBorrowLiq] at hStep; injection hStep with hEq; subst hEq; rfl
    | borrowFresh _ _ | repayBorrowFresh _ _ _ =>
      dsimp only [moonwellSystem, compose2, stepBorrowLiq] at hStep
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | liquidateBorrowFresh _ _ _ _ =>
      dsimp only [moonwellSystem, compose2, stepBorrowLiq] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `MoonwellCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop105`. -/
def canonicalMoonwellCallSpec : MoonwellCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepMintRedeem_preserves s x s' hInv hStep
    | b x => exact stepBorrowLiq_preserves s x s' hInv hStep
  preservesSolvency := moonwell_solvency_inductive
  frameTokenSpec    := moonwell_frame_token

/-- Risk & hardfork classification (`Cancun`, upgradeable `tier4UpgradeableAdmin`, `isSafeErc20` mToken). -/
theorem moonwell_risk_classification :
    canonicalMoonwellCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalMoonwellCallSpec.mTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalMoonwellCallSpec.mTokenSpec.flags.isUpgradeable = true ∧
    isSafeErc20 canonicalMoonwellCallSpec.mTokenSpec := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop105`. -/
theorem moonwell_cross_protocol_seam :
    ∃ s2 s3, Reachable moonwellSystem s2 ∧
      moonwellSystem.step s2 (.a (.mintFresh (addr 0xB0B) 1000000)) = .ok s3 ∧
      s2.totalSupply = 1 ∧ calcMintTokens s2 1000000 = 0 ∧ s3.userMTokens (addr 0xB0B) = 0 ∧
      s3.totalCash = s2.totalCash + 1000000 ∧ calcRedeemAmount s3 1 = 2000001 :=
  counterexample_moonwell_empty_market_inflation_seam

end Evm.Protocols.Moonwell
