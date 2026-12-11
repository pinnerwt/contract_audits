/-
  Evm/Protocols/Venus/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Venus Core Pool
  Exports `VenusCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`VToken.sol:61-66, 890-956, 1846-1885`, `VBep20.sol:221-271`, `VBNB.sol:159-163`):
    - Upgradeable `VBep20Delegator` / Diamond `Comptroller` proxy (`tier4UpgradeableAdmin`)
    - Storage-slot `nonReentrant` guard on all external state-mutating vToken entrypoints (`VToken.sol:61-66`)
    - Real seam: empty-market (`totalSupply = 1`) donation inflation rounds victim `mintFresh` to `0` vTokens
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Venus.Global

namespace Evm.Protocols.Venus
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def vTokenShareSpec : TokenSpec :=
  { tokenAddr := VBNB_ADDR, decimals := 8, flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Venus Core Pool (`VToken` + `Comptroller`). -/
structure VenusCallSpec where
  hardfork           : HardforkConfig   := HardforkConfig.cancun
  vTokenSpec         : TokenSpec        := vTokenShareSpec
  vTokenRiskTier     : RiskTier         := classifyToken vTokenShareSpec
  underlyingSafeReq  : TokenSpec → Prop := fun t => isSafeErc20 t
  isUpgradeable      : Bool             := true  -- `VBep20Delegator` + Diamond `Comptroller`
  reentrancySafe     : Bool             := true  -- `nonReentrant` modifier (`VToken.sol:61-66`)
  hasEmptyMarketSeam : Bool             := true  -- `VToken.sol:928-955` allows `mintTokens = 0`
  preservesGlobalInv : ∀ s a s', GlobalInv s → venusSystem.step s a = .ok s' → GlobalInv s'
  preservesSolvency  : ∀ s, Reachable venusSystem s →
    isSafeErc20 s.token ∧ s.totalCash + s.totalBorrows ≥ s.totalReserves
  frameTokenSpec     : ∀ s a s', venusSystem.step s a = .ok s' → s'.token = s.token

private theorem venus_frame_token (s : VenusWorld)
    (a : Action2 MintRedeemAction BorrowLiquidateAction) (s' : VenusWorld)
    (hStep : venusSystem.step s a = .ok s') : s'.token = s.token := by
  cases a with
  | a x => cases x with
    | mintFresh _ _ =>
      dsimp only [venusSystem, compose2, stepMintRedeem] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | redeemFresh _ _ =>
      dsimp only [venusSystem, compose2, stepMintRedeem] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | donateDirect _ =>
      dsimp only [venusSystem, compose2, stepMintRedeem] at hStep; injection hStep with hEq; subst hEq; rfl
  | b x => cases x with
    | accrueInterest _ =>
      dsimp only [venusSystem, compose2, stepBorrowLiquidate] at hStep; injection hStep with hEq; subst hEq; rfl
    | borrowFresh _ _ | repayBorrowFresh _ _ _ =>
      dsimp only [venusSystem, compose2, stepBorrowLiquidate] at hStep
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl
    | liquidateBorrowFresh _ _ _ _ =>
      dsimp only [venusSystem, compose2, stepBorrowLiquidate] at hStep
      split at hStep; · contradiction
      split at hStep; · contradiction
      split at hStep; · contradiction
      injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `VenusCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def canonicalVenusCallSpec : VenusCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepMintRedeem_preserves s x s' hInv hStep
    | b x => exact stepBorrowLiquidate_preserves s x s' hInv hStep
  preservesSolvency := venus_solvency_inductive
  frameTokenSpec    := venus_frame_token

/-- Risk & hardfork classification (`Cancun`, upgradeable `tier4UpgradeableAdmin`, `isSafeErc20` vToken). -/
theorem venus_risk_classification :
    canonicalVenusCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalVenusCallSpec.vTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalVenusCallSpec.vTokenSpec.flags.isUpgradeable = true ∧
    isSafeErc20 canonicalVenusCallSpec.vTokenSpec := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol seam boundary exported for downstream integrators. -/
theorem venus_cross_protocol_seam :
    ∃ s2 s3, Reachable venusSystem s2 ∧
      venusSystem.step s2 (.a (.mintFresh (addr 0xB0B) 1000000)) = .ok s3 ∧
      s2.totalSupply = 1 ∧ calcMintTokens s2 1000000 = 0 ∧ s3.userVTokens (addr 0xB0B) = 0 ∧
      s3.totalCash = s2.totalCash + 1000000 ∧ calcRedeemAmount s3 1 = 2000001 :=
  counterexample_venus_empty_market_donation_inflation

end Evm.Protocols.Venus
