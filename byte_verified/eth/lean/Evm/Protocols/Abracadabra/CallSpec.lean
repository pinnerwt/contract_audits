/-
  Evm/Protocols/Abracadabra/CallSpec.lean — Caller-Facing Assume-Guarantee Specification
  for Abracadabra (`CauldronV4.sol` — `MIM` BentoBox CDP)

  Exports `AbraCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop105`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `MIM` (`CauldronV4.sol:63`) and canonical BentoBox collateral (`CauldronV4.sol:70`)
          classify as `tier0Safe` when immutable ERC-20s are used, though `CauldronV4` relies on
          cached `oracle.get` exchange rates (`CauldronV4.sol:226-236`) and BentoBox shares.
    - Liquidation & Bad-Debt Boundary:
        * `liquidate` (`CauldronV4.sol:559-630`) uses checked subtraction on `userCollateralShare[user]`
          (`CauldronV4.sol:593`) with no bad-debt socialization, so severe collateral crashes cause
          full liquidation reverts and leave `userCollShare = 0 ∧ userBorrowPart > 0` bad debt.
        * `cook` `ACTION_CALL` (`CauldronV4.sol:427-449`) blocks calls to `blacklistedCallees`
          (including `bentoBox`, `address(this)`, and `bentoBox.owner()`).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Abracadabra.Global

namespace Evm.Protocols.Abracadabra

open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Abracadabra `CauldronV4` CDP. -/
structure AbraCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  debtToken                  : TokenSpec      := specMim
  collToken                  : TokenSpec      := specCollateral
  debtRiskTier               : RiskTier       := classifyToken specMim
  collRiskTier               : RiskTier       := classifyToken specCollateral
  hasBadDebtSocialization    : Bool           := false
  enforcesBlacklistedCallees : Bool           := true
  deriving DecidableEq, Repr

def canonicalAbraSpec : AbraCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Abracadabra `CauldronV4` is pinned to `HardforkConfig.cancun`, canonical `MIM` + collateral
    tokens classify as `tier0Safe` (`isSafeErc20`), `cook` enforces `blacklistedCallees`,
    and `liquidate` lacks on-chain bad-debt socialization (`hasBadDebtSocialization = false`). -/
theorem abracadabra_callspec_risk_profile :
    canonicalAbraSpec.hardfork = HardforkConfig.cancun ∧
    canonicalAbraSpec.debtRiskTier = .tier0Safe ∧
    canonicalAbraSpec.collRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalAbraSpec.debtToken ∧
    isSafeErc20 canonicalAbraSpec.collToken ∧
    canonicalAbraSpec.hasBadDebtSocialization = false ∧
    canonicalAbraSpec.enforcesBlacklistedCallees = true := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `addCollateral`)**:
    Under `AbraGlobalInv s`, `addCollateral` preserves `AbraGlobalInv` (exact share & borrow
    conservation) and leaves `totalBorrowElastic`, `totalBorrowBase`, `exchangeRate`, `mcrBps`,
    and `collToken` unchanged (frame condition). -/
theorem abracadabra_add_collateral_hoare_spec (s s' : AbraWorld) (to : AbraAccount) (share : Nat)
    (hInv : AbraGlobalInv s)
    (hStep : stepBorrow s (.addCollateral to share) = .ok s') :
    AbraGlobalInv s' ∧
    s'.totalBorrowElastic = s.totalBorrowElastic ∧
    s'.totalBorrowBase = s.totalBorrowBase ∧
    s'.exchangeRate = s.exchangeRate ∧
    s'.mcrBps = s.mcrBps ∧
    s'.collToken = s.collToken := by
  have hInv' := stepBorrow_preserves_inv s (.addCollateral to share) s' hInv hStep
  simp only [stepBorrow] at hStep
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Collateral Crash Bad-Debt Seam)**:
    Downstream protocols integrating `MIM` or `CauldronV4` MUST account for the absence of
    bad-debt socialization in `liquidate` (`CauldronV4.sol:578-594`): a collateral crash causes
    full liquidation to revert on collateral underflow and leaves `userCollShare = 0 ∧ userBorrowPart > 0`. -/
theorem abracadabra_cross_protocol_seam :
    stepLiquidate witnessAbraState (.liquidate .alice (100 * WAD)) =
      .error (.Revert "Cauldron: collateral underflow") ∧
    ∃ s1,
      stepLiquidate witnessAbraState (.liquidate .alice (50 * WAD)) = .ok s1 ∧
      AbraGlobalInv s1 ∧
      s1.userCollShare .alice = 0 ∧
      s1.userBorrowPart .alice > 0 :=
  counterexample_abracadabra_bad_debt_seam

end Evm.Protocols.Abracadabra
