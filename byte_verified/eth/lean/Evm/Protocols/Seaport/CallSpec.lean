/-
  Evm/Protocols/Seaport/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Seaport 1.6

  Exports `SeaportCallSpec` (pinned to `HardforkConfig.cancun`) and `seaport_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`:
    - Hardfork: `HardforkConfig.cancun`; Reentrancy: `ReferenceReentrancyGuard.sol:58-72` (`nonReentrant`)
      guards ERC-721/1155 `safeTransferFrom`, `ZoneInterface`, and `ContractOffererInterface` callbacks.
    - Token Risk (`TokenRiskProfile`): canonical `WETH` payment is `tier0Safe` (`isSafeErc20 = true`),
      while Seaport's `_transfer` has no fee-on-transfer balance-diff adjustment.
    - Seam: partial-fill dust reverts `InexactFraction`; un-cancelled off-chain orders stay fillable after spikes.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Seaport.Global

namespace Evm.Protocols.Seaport
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Seaport's default ERC-20 payment asset (`WETH`). -/
def specSeaportPayment : TokenSpec :=
  { tokenAddr := addr 0xC02A
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Seaport 1.6 (`OrderValidator` + `OrderFulfiller`). -/
structure SeaportCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  paymentToken            : TokenSpec      := specSeaportPayment
  paymentRiskTier         : RiskTier       := classifyToken specSeaportPayment
  hasReentrancyGuard      : Bool           := true
  supportsPartialFills    : Bool           := true
  inexactFractionReverts  : Bool           := true
  staleOffchainOrderSeam  : Bool           := true
  deriving DecidableEq, Repr

def canonicalSeaportSpec : SeaportCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Seaport 1.6 is pinned to `HardforkConfig.cancun`, enforces `nonReentrant` across zone/token
    callbacks, and its canonical payment token (`WETH`) is `tier0Safe` (`isSafeErc20`). -/
theorem seaport_callspec_risk_profile :
    canonicalSeaportSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalSeaportSpec.paymentToken ∧
    canonicalSeaportSpec.paymentRiskTier = .tier0Safe ∧
    canonicalSeaportSpec.hasReentrancyGuard = true ∧
    canonicalSeaportSpec.inexactFractionReverts = true ∧
    canonicalSeaportSpec.staleOffchainOrderSeam = true :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `cancelOrder`)**:
    Under `SeaportGlobalInv s`, `cancelOrder` preserves `SeaportGlobalInv`, sets `isCancelled := true`,
    leaves balances/counters/filled fractions unchanged, and causes all subsequent `fulfillOrder` calls to fail. -/
theorem seaport_cancel_hoare_spec (s s' : SeaportWorld) (caller : SeaportAccount)
    (hInv : SeaportGlobalInv s)
    (hStep : stepCancelCounter s (.cancelOrder caller) = .ok s') :
    SeaportGlobalInv s' ∧ s'.isCancelled = true ∧
    s'.filledNumerator = s.filledNumerator ∧ s'.offererNftOwned = s.offererNftOwned ∧
    s'.buyerPaymentBal = s.buyerPaymentBal ∧
    ∀ fillNum s'', stepFulfill s' (.fulfillOrder fillNum) ≠ .ok s'' := by
  have hInv' := stepCancelCounter_preserves_inv s (.cancelOrder caller) s' hInv hStep
  simp only [stepCancelCounter] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  refine ⟨hInv', rfl, rfl, rfl, rfl, fun fillNum s'' => ?_⟩
  exact seaport_cancelled_or_counter_mismatch_reverts _ s'' fillNum (Or.inl rfl)

/-- **Spec Theorem 3 (Cross-Protocol Seam — `InexactFraction` Dust & Stale Off-Chain Listing)**:
    Downstream aggregators and lending/NFT-vault protocols routing through Seaport 1.6 MUST account for:
    (1) partial fills reverting `InexactFraction` whenever `numerator * amount % denominator ≠ 0`, and
    (2) un-cancelled off-chain listings being sniped below floor after a sudden floor-price spike. -/
theorem seaport_cross_protocol_seam :
    stepFulfill witnessSeaportState (.fulfillOrder 1) = .error (.Revert "InexactFraction") ∧
    ∃ s1 s2,
      stepCancelCounter witnessSeaportState (.updateMarketFloor 50) = .ok s1 ∧
      SeaportGlobalInv s1 ∧
      stepFulfill s1 (.fulfillOrder 3) = .ok s2 ∧
      SeaportGlobalInv s2 ∧
      s2.orderPrice < s2.marketFloorPrice ∧
      s2.buyerNftOwned = 10 ∧
      s2.offererPaymentBal = 10 :=
  counterexample_seaport_stale_order_and_inexact_fraction_seam.2.2

end Evm.Protocols.Seaport
