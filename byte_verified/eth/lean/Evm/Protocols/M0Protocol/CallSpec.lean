/-
  Evm/Protocols/M0Protocol/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for M^0 (`M` Stablecoin)

  Exports `M0CallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop45`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `MToken` (`M`, `0x866A...`): rebasing for approved earners (`MToken.sol:152-159, 287, 317`),
          0 transfer fee, no ERC-777 callback hook, no blacklist, YET `isRebasing = true` (continuous index
          rebasing with rounding truncation like `stETH`) and `isUpgradeable = true` (TTG governance controls
          rate models, earner/minter lists, `mintRatio`, `penaltyRate`, and `stopEarning(account)`) → `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `MinterGateway.mintM`/`burnM` update `_rawOwedM` and `principalOfTotalActiveOwedM`
      BEFORE calling `IMToken(mToken).mint/burn` (`MinterGateway.sol:320-324, 359-372`, CEI).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.M0Protocol.Global

namespace Evm.Protocols.M0Protocol

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for M^0 `MToken` (earner-rebasing, TTG-governed, 0 fee, no hook/blacklist). -/
def specMToken : TokenSpec :=
  { tokenAddr := addr 0x866A
    flags := { feeBps := 0, isRebasing := true, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for M^0 (`MToken` + `MinterGateway`). -/
structure M0CallSpec where
  hardfork            : HardforkConfig := HardforkConfig.cancun
  mToken              : TokenSpec      := specMToken
  mTokenRiskTier      : RiskTier       := classifyToken specMToken
  hasTransferCallback : Bool           := false
  minterGatewayCEI    : Bool           := true
  earnerRoundingSeam  : Bool           := true
  undercollMinterSeam : Bool           := true
  deriving DecidableEq, Repr

def canonicalM0Spec : M0CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    M^0 is pinned to `HardforkConfig.cancun`; `MToken` is NOT `isSafeErc20` due to
    earner-index rebasing (`isRebasing = true`) and TTG governance places it in `tier4UpgradeableAdmin`. -/
theorem m0_callspec_risk_profile :
    canonicalM0Spec.hardfork = HardforkConfig.cancun ∧
    ¬ isSafeErc20 canonicalM0Spec.mToken ∧
    canonicalM0Spec.mToken.flags.isRebasing = true ∧
    canonicalM0Spec.mToken.flags.hasBlacklist = false ∧
    canonicalM0Spec.mToken.flags.isUpgradeable = true ∧
    canonicalM0Spec.mTokenRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, (fun h => by cases h.2.1), rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `MToken.accrueEarnerIndex`)**:
    Under `M0GlobalInv s`, `accrueEarnerIndex` preserves `M0GlobalInv`, non-earning supply,
    earning principal supply, and minter debt/collateral, while monotonically increasing `earnerIndex`. -/
theorem m0_accrueIndex_hoare_spec (s s' : M0World) (newIdx : Nat)
    (hInv : M0GlobalInv s) (hStep : stepToken s (.accrueEarnerIndex newIdx) = .ok s') :
    M0GlobalInv s' ∧ s'.totalNonEarningSupply = s.totalNonEarningSupply ∧
    s'.principalOfTotalEarningSupply = s.principalOfTotalEarningSupply ∧
    s'.minterCollateral = s.minterCollateral ∧ s'.minterOwedM = s.minterOwedM ∧
    s'.earnerIndex ≥ s.earnerIndex := by
  have hInv' := stepToken_preserves_inv s (.accrueEarnerIndex newIdx) s' hInv hStep
  simp only [stepToken] at hStep; rcases ite_err_eq_ok hStep with ⟨hGe, hStep⟩
  injection hStep with hEq; subst hEq; dsimp
  exact ⟨hInv', rfl, rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Earner Rounding Loss & Undercollateralized Minter Penalty)**:
    Downstream protocols integrating `MToken` or `MinterGateway` MUST handle earner-index rounding
    truncation (`startEarning`/`stopEarning`/earner transfers) and undercollateralized minter penalties. -/
theorem m0_cross_protocol_seam :
    (∃ s1 s2, stepToken witnessM0State (.startEarning .alice) = .ok s1 ∧ stepToken s1 (.stopEarning .alice) = .ok s2 ∧
      M0GlobalInv s2 ∧ balanceOf s2 .alice < balanceOf witnessM0State .alice) ∧
    (∃ m1 m2, stepMinter witnessM0State (.updateCollateral 800_000) = .ok m1 ∧ M0GlobalInv m1 ∧
      m1.minterOwedM > maxAllowedOwedM m1 ∧ stepMinter m1 (.proposeMint 1 .alice) = .error (.Revert "Undercollateralized") ∧
      stepMinter m1 (.penalize 500) = .ok m2 ∧ M0GlobalInv m2 ∧ m2.minterOwedM > m1.minterOwedM) :=
  counterexample_m0_earner_rounding_and_minter_seam.2

end Evm.Protocols.M0Protocol
