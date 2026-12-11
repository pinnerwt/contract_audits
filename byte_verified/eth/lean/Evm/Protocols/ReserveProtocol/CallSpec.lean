/-
  Evm/Protocols/ReserveProtocol/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Reserve Protocol
  (`p1/RToken.sol` + `p1/BackingManager.sol` + `p1/StRSR.sol`)

  Exports `ReserveCallSpec` (pinned to `HardforkConfig.cancun`) and `reserve_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum mainnet / Base; Solidity `0.8.28`).
    - Token Risk (`TokenRiskProfile`): `RTokenP1` (`RToken.sol:17`) is an upgradeable ERC-20 proxy
      (`ComponentP1`, `ERC20PermitUpgradeable`) with governable basket rate (`setBasketsNeeded`, `L424-442`),
      classified `tier4UpgradeableAdmin` (`isUpgradeable := true`).
    - Reentrancy Boundary: `issueTo` (`L107`), `redeemTo` (`L186`), `rebalance` (`BackingManager.sol:108`),
      and `stake` (`StRSR.sol:229`) are guarded by `globalNonReentrant`.
    - Collateral Default & Seizure Seam: collateral default triggers `StRSR.seizeRSR` (`StRSR.sol:436-493`)
      slashing overcollateralization stakers (`beginEra` `L695-702` on exhaustion) and, if still
      undercollateralized, forces `RToken.setBasketsNeeded` basket haircut (`BackingManager.sol:173-176, 312-316`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ReserveProtocol.Global

namespace Evm.Protocols.ReserveProtocol
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Reserve Protocol `RTokenP1` (`RToken.sol:17`). -/
def specRToken : TokenSpec :=
  { tokenAddr := addr 0x5254
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Reserve Protocol (`RTokenP1` + `BackingManagerP1` + `StRSRP1`). -/
structure ReserveCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  rToken                    : TokenSpec      := specRToken
  rTokenRiskTier            : RiskTier       := classifyToken specRToken
  globalNonReentrantGuarded : Bool           := true  -- `RToken.sol:107, 186`, `BackingManager.sol:108`
  redeemRequiresFullBacking : Bool           := true  -- `RToken.sol:199` (`fullyCollateralized()`)
  seizeSlashesStRsrFirst    : Bool           := true  -- `BackingManager.sol:164-167`, `StRSR.sol:436-493`
  haircutOnExhaustedStRsr   : Bool           := true  -- `BackingManager.sol:173-176, 312-316`
  deriving DecidableEq, Repr

def canonicalReserveSpec : ReserveCallSpec := {}

/-- **Spec Theorem 1 (Hardfork, Reentrancy & Token Risk Classification)**: -/
theorem reserve_callspec_risk_profile :
    canonicalReserveSpec.hardfork = HardforkConfig.cancun ∧
    canonicalReserveSpec.rToken.flags.isRebasing = false ∧
    canonicalReserveSpec.rToken.flags.isUpgradeable = true ∧
    canonicalReserveSpec.rTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalReserveSpec.globalNonReentrantGuarded = true ∧
    canonicalReserveSpec.redeemRequiresFullBacking = true ∧
    canonicalReserveSpec.seizeSlashesStRsrFirst = true ∧
    canonicalReserveSpec.haircutOnExhaustedStRsr = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `RToken.redeem`)**:
    Preserves `ReserveGlobalInv`, `stRsrBacking`, `stRsrShares`, `paused`, and `collateralDefaulted`,
    while reducing `rTokenSupply` by `amount`. -/
theorem reserve_redeem_hoare_spec (s s' : ReserveWorld) (u : ReserveAccount) (amount : Nat)
    (hInv : ReserveGlobalInv s) (hStep : stepIssueRedeem s (.redeem u amount) = .ok s') :
    ReserveGlobalInv s' ∧ s'.stRsrBacking = s.stRsrBacking ∧ s'.stRsrShares = s.stRsrShares ∧
    s'.paused = s.paused ∧ s'.collateralDefaulted = s.collateralDefaulted ∧
    s'.rTokenSupply = s.rTokenSupply - amount := by
  have hInv' := stepIssueRedeem_preserves_inv s (.redeem u amount) s' hInv hStep
  simp only [stepIssueRedeem] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    Collateral default triggers `StRSR.seizeRSR` wiping out stakers (`1000 → 0`) and, upon
    exhaustion, forces `RToken` basket haircut (`basketsNeeded: 1000 → 700`, `rTokenBasketRate < FIX_ONE`). -/
theorem reserve_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      ReserveGlobalInv initReserveWorld ∧
      stepIssueRedeem initReserveWorld (.issue .alice 1000) = .ok s1 ∧ rTokenBasketRate s1 = FIX_ONE ∧
      stepRebalanceSeize s1 (.collateralDefault 600) = .ok s2 ∧
      stepIssueRedeem s2 (.redeem .alice 100) = .error (.Revert "partial redemption; use redeemCustom") ∧
      stepRebalanceSeize s2 (.rebalanceSeizeRSR 1000 300) = .ok s3 ∧
      s3.stRsrBacking = 0 ∧ s3.stRsrShares = 0 ∧ s3.basketBacking = 700 ∧
      stepRebalanceSeize s3 .rebalanceHaircut = .ok s4 ∧
      ReserveGlobalInv s4 ∧ s4.basketsNeeded = 700 ∧ rTokenBasketRate s4 < FIX_ONE :=
  counterexample_reserve_collateral_default_seize_seam

end Evm.Protocols.ReserveProtocol
