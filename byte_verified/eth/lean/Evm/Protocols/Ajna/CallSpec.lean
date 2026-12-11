/-
  Evm/Protocols/Ajna/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Ajna Protocol
  Exports `AjnaCallSpec`, `ajna_callspec_risk_profile`, and `ajna_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop145`.
  Source-verified (`Pool.sol:82-350`, `ERC20Pool.sol:130-419`, `Buckets.sol:39-235`,
  `Loans.sol:73-244`, `KickerActions.sol:259-415`, `TakerActions.sol:198-577`, `SettlerActions.sol:100-516`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Ajna.Global
namespace Evm.Protocols.Ajna
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Ajna (`Pool.sol`, `ERC20Pool.sol`). -/
structure AjnaCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  quoteTokenSpec           : TokenSpec      := specWeth   -- canonical standard ERC-20 (`tier0Safe`)
  colTokenSpec             : TokenSpec      := specWstEth
  quoteRiskTier            : RiskTier       := classifyToken specWeth
  colRiskTier              : RiskTier       := classifyToken specWstEth
  hasReentrancyLock        : Bool           := true       -- `ReentrancyGuard` (`Pool.sol:82`)
  takeCallbackReadOnlyRisk : Bool           := true       -- `atomicSwapCallback` before pull (`ERC20Pool.sol:411-418`)
  badDebtBankruptcyRisk    : Bool           := true       -- `_forgiveBadDebt` wipes bucket LP (`SettlerActions.sol:457-516`)
  fotSolvencyShortfallRisk : Bool           := true       -- FoT quote/collateral breaks solvency (`Pool.sol:187`)
  preservesLendBorrow      : ∀ s a s', GlobalInv s → stepLendBorrow s a = .ok s' → GlobalInv s'
  preservesAuction         : ∀ s a s', GlobalInv s → stepAuction s a = .ok s' → GlobalInv s'
  preservesSolvency        : ∀ s, Reachable ajnaSystem s → GlobalInv s

def canonicalAjnaCallSpec : AjnaCallSpec where
  preservesLendBorrow := stepLendBorrow_preserves_inv
  preservesAuction    := stepAuction_preserves_inv
  preservesSolvency   := ajna_pool_solvency_inductive

/-- Canonical Ajna ERC20Pool risk profile: pinned to `HardforkConfig.cancun`, requires `tier0Safe`
    tokens for solvency, and flags `atomicSwapCallback`, bad-debt bucket bankruptcy, and FoT seams. -/
theorem ajna_callspec_risk_profile :
    canonicalAjnaCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalAjnaCallSpec.hardfork ∧
    canonicalAjnaCallSpec.quoteRiskTier = .tier0Safe ∧
    canonicalAjnaCallSpec.colRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalAjnaCallSpec.quoteTokenSpec ∧
    isSafeErc20 canonicalAjnaCallSpec.colTokenSpec ∧
    canonicalAjnaCallSpec.hasReentrancyLock = true ∧
    canonicalAjnaCallSpec.takeCallbackReadOnlyRisk = true ∧
    canonicalAjnaCallSpec.badDebtBankruptcyRisk = true ∧
    canonicalAjnaCallSpec.fotSolvencyShortfallRisk = true :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`addQuoteToken`, `Pool.sol:156-188`)**:
    Preserves `GlobalInv`, increases `bucketDeposit` by `amount`, and leaves `totalDebt`,
    `totalPledgedCol`, `totalBondEscrowed`, `bucketCollateral`, `quoteToken`, and `colToken` unchanged. -/
theorem ajna_addQuoteToken_call_spec (s s' : AjnaWorld) (lender : Address) (amount : Nat)
    (hInv : GlobalInv s) (hStep : stepLendBorrow s (.addQuoteToken lender amount) = .ok s') :
    GlobalInv s' ∧ s'.bucketDeposit = s.bucketDeposit + amount ∧
    s'.totalDebt = s.totalDebt ∧ s'.totalPledgedCol = s.totalPledgedCol ∧
    s'.totalBondEscrowed = s.totalBondEscrowed ∧ s'.bucketCollateral = s.bucketCollateral ∧
    s'.quoteToken = s.quoteToken ∧ s'.colToken = s.colToken := by
  have hInv' := stepLendBorrow_preserves_inv s (.addQuoteToken lender amount) s' hInv hStep
  unfold stepLendBorrow at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
  injection hStep with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`kick`, `Pool.sol:298-331`, `KickerActions.sol:307-415`)**:
    Preserves `GlobalInv`, activates `inAuction borrower`, sets `auctionBond borrower = bondSize`,
    and leaves `bucketDeposit`, `bucketLP`, `totalDebt`, and `totalPledgedCol` unchanged. -/
theorem ajna_kick_call_spec (s s' : AjnaWorld) (kicker borrower : Address) (bondSize : Nat)
    (hInv : GlobalInv s) (hStep : stepAuction s (.kick kicker borrower bondSize) = .ok s') :
    GlobalInv s' ∧ s'.inAuction borrower = true ∧ s'.auctionBond borrower = bondSize ∧
    s'.bucketDeposit = s.bucketDeposit ∧ s'.bucketLP = s.bucketLP ∧
    s'.totalDebt = s.totalDebt ∧ s'.totalPledgedCol = s.totalPledgedCol := by
  have hInv' := stepAuction_preserves_inv s (.kick kicker borrower bondSize) s' hInv hStep
  unfold stepAuction at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  exact ⟨hInv', by simp [updBool], by simp [updNat], rfl, rfl, rfl, rfl⟩

/-- **Cross-Protocol Seam (`ajna_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop145`. -/
abbrev ajna_cross_protocol_seam := counterexample_ajna_bankruptcy_and_fot_seam

end Evm.Protocols.Ajna
