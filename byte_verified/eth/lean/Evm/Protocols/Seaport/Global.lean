/-
  Evm/Protocols/Seaport/Global.lean — Formal Verification of Seaport 1.6 (`OrderValidator` + `OrderFulfiller`)
  Audited verbatim sources (`/home/pgi/trading/audits/evm-next105/seaport/reference/lib/`):
    - `ReferenceOrderValidator.sol`: `_validateOrder` (117-263), `_updateStatus` (275-353),
      `_cancel` (586-645), `_getOrderStatus` (740-760).
    - `ReferenceOrderFulfiller.sol`: `_validateAndFulfillAdvancedOrder` (83-176),
      `_applyFractions` (190-276), `_transferEach` (291-360).
    - `ReferenceAmountDeriver.sol`: `_getFraction` / `InexactFraction` (87-108), `_applyFraction` (123-150).
    - `ReferenceVerifiers.sol`: `_verifyTime` (44-62), `_verifyOrderStatus` (228-268).
    - `ReferenceCounterManager.sol`: `_incrementCounter` (34-49), `_getCounter` (59-66).
  Composes raw subsystems (`stepFulfill` + `stepCancelCounter`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Seaport
open Evm.Vm Evm.Runtime

inductive SeaportAccount where | offerer | buyer | zone | attacker deriving DecidableEq, Repr, Inhabited
def SeaportAccount.toAddr : SeaportAccount → Address
  | .offerer => addr 0x0FFE | .buyer => addr 0xB07E | .zone => addr 0x20AE | .attacker => addr 0xBAD1

/-- Global Seaport 1.6 order-validation & fulfillment state
    (`ReferenceOrderValidator.sol:49, 204-205`, `ReferenceCounterManager.sol:21`). -/
structure SeaportWorld where
  orderNumerator     : Nat            -- Total offer item amount (`OfferItem.startAmount`)
  orderDenominator   : Nat            -- Order fraction denominator (`OrderStatus.denominator`, > 0)
  filledNumerator    : Nat            -- Cumulative filled numerator (`OrderStatus.numerator`)
  isCancelled        : Bool           -- `OrderStatus.isCancelled` (`ReferenceOrderValidator.sol:638`)
  offererCounter     : Nat            -- `_counters[offerer]` (`ReferenceCounterManager.sol:21`)
  orderCounter       : Nat            -- `OrderComponents.counter` signed into `orderHash`
  startTime          : Nat            -- `OrderParameters.startTime` (`ReferenceVerifiers.sol:50`)
  endTime            : Nat            -- `OrderParameters.endTime` (`ReferenceVerifiers.sol:50`)
  blockTimestamp     : Nat            -- `block.timestamp`
  offererNftOwned    : Nat            -- Offerer's NFT / ERC-1155 balance
  buyerNftOwned      : Nat            -- Buyer's NFT / ERC-1155 balance
  buyerPaymentBal    : Nat            -- Buyer's ERC-20 / ETH payment balance
  offererPaymentBal  : Nat            -- Offerer's ERC-20 / ETH payment balance
  orderPrice         : Nat            -- Total consideration payment amount for full order
  marketFloorPrice   : Nat            -- Exogenous market floor valuation of the full offer
  totalNftSupply     : Nat            -- Conservation anchor for NFTs
  totalPaymentSupply : Nat            -- Conservation anchor for payment token
  offerer            : SeaportAccount -- `OrderParameters.offerer`
  zone               : SeaportAccount -- `OrderParameters.zone`

/-! ### Verbatim Seaport Fraction Exactness (`ReferenceAmountDeriver.sol:87-108`) -/
/-- `_getFraction` exactness check (`ReferenceAmountDeriver.sol:93-107`):
    `((value * numerator) / denominator * denominator) / numerator == value`. -/
def isExactFraction (num den val : Nat) : Bool :=
  if num == den then true
  else if num == 0 || den == 0 then false
  else (((val * num) / den) * den) / num == val

def applyFraction (num den val : Nat) : Nat :=
  if num == den then val else (val * num) / den

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive FulfillAction where
  | fulfillOrder (fillNum : Nat)
  deriving DecidableEq, Repr

inductive CancelCounterAction where
  | cancelOrder (caller : SeaportAccount)
  | incrementCounter (caller : SeaportAccount) (quasiRandom : Nat)
  | advanceTime (delta : Nat)
  | updateMarketFloor (newFloor : Nat)
  deriving DecidableEq, Repr

/-- Raw fulfillment transition (`ReferenceOrderValidator.sol:117-353`, `ReferenceOrderFulfiller.sol:83-360`,
    `ReferenceVerifiers.sol:44-62, 228-268`, `ReferenceAmountDeriver.sol:87-108`). -/
def stepFulfill (s : SeaportWorld) (act : FulfillAction) : RuntimeResult SeaportWorld :=
  match act with
  | .fulfillOrder fillNum =>
      -- 1. `_verifyTime` (`ReferenceVerifiers.sol:50-54`)
      if s.startTime > s.blockTimestamp || s.endTime <= s.blockTimestamp then
        .error (.Revert "InvalidTime")
      -- 2. Fraction bounds (`ReferenceOrderValidator.sol:157-159`)
      else if fillNum == 0 || fillNum > s.orderDenominator then
        .error (.Revert "BadFraction")
      -- 3. Counter match in EIP-712 `orderHash` (`ReferenceOrderValidator.sol:170-173, 195-201`)
      else if s.orderCounter != s.offererCounter then
        .error (.Revert "InvalidSigner")
      -- 4. `_verifyOrderStatus`: cancelled check (`ReferenceVerifiers.sol:235-239`)
      else if s.isCancelled then
        .error (.Revert "OrderIsCancelled")
      -- 5. `_verifyOrderStatus`: already-filled check (`ReferenceVerifiers.sol:255-259`)
      else if s.filledNumerator >= s.orderDenominator then
        .error (.Revert "OrderAlreadyFilled")
      else
        -- 6. Clamp remaining fill fraction (`ReferenceOrderValidator.sol:226-229`)
        let effNum :=
          if s.filledNumerator + fillNum > s.orderDenominator then
            s.orderDenominator - s.filledNumerator
          else fillNum
        -- 7. `_getFraction` exactness on offer & consideration (`ReferenceAmountDeriver.sol:104-107`)
        if !isExactFraction effNum s.orderDenominator s.orderNumerator ||
           !isExactFraction effNum s.orderDenominator s.orderPrice then
          .error (.Revert "InexactFraction")
        else
          let nftDelta := applyFraction effNum s.orderDenominator s.orderNumerator
          let payDelta := applyFraction effNum s.orderDenominator s.orderPrice
          -- 8. `_transferEach` balance checks (`ReferenceOrderFulfiller.sol:291-350`)
          if nftDelta > s.offererNftOwned then .error .InsufficientBalance
          else if payDelta > s.buyerPaymentBal then .error .InsufficientBalance
          else
            .ok { s with
              filledNumerator   := s.filledNumerator + effNum
              offererNftOwned   := s.offererNftOwned - nftDelta
              buyerNftOwned     := s.buyerNftOwned + nftDelta
              buyerPaymentBal   := s.buyerPaymentBal - payDelta
              offererPaymentBal := s.offererPaymentBal + payDelta }

/-- Raw cancellation, counter-increment, time, and market-floor subsystem
    (`ReferenceOrderValidator.sol:586-645`, `ReferenceCounterManager.sol:34-49`). -/
def stepCancelCounter (s : SeaportWorld) (act : CancelCounterAction) : RuntimeResult SeaportWorld :=
  match act with
  | .cancelOrder caller => -- `_cancel` (`ReferenceOrderValidator.sol:608-638`)
      if caller != s.offerer && caller != s.zone then .error (.Revert "CannotCancelOrder")
      else .ok { s with isCancelled := true }
  | .incrementCounter caller quasiRandom => -- `_incrementCounter` (`ReferenceCounterManager.sol:34-49`)
      if caller != s.offerer then .error (.Revert "Unauthorized")
      else .ok { s with offererCounter := s.offererCounter + quasiRandom }
  | .advanceTime delta =>
      .ok { s with blockTimestamp := s.blockTimestamp + delta }
  | .updateMarketFloor newFloor =>
      .ok { s with marketFloorPrice := newFloor }

/-! ### Global Invariant & Wrapper-Free Composition -/
def SeaportGlobalInv (s : SeaportWorld) : Prop :=
  s.orderDenominator > 0 ∧
  s.filledNumerator ≤ s.orderDenominator ∧
  s.offererNftOwned + s.buyerNftOwned = s.totalNftSupply ∧
  s.buyerPaymentBal + s.offererPaymentBal = s.totalPaymentSupply

def seaportSystem (init : SeaportWorld → Prop) :
    EvmSystem SeaportWorld (Action2 FulfillAction CancelCounterAction) :=
  compose2 init stepFulfill stepCancelCounter

theorem stepFulfill_preserves_inv (s : SeaportWorld) (act : FulfillAction) (s' : SeaportWorld)
    (hInv : SeaportGlobalInv s) (hStep : stepFulfill s act = .ok s') : SeaportGlobalInv s' := by
  rcases hInv with ⟨hDen, hFill, hNft, hPay⟩
  cases act with
  | fulfillOrder fillNum =>
      simp only [stepFulfill] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNftBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hPayBal, hStep⟩
      injection hStep with hEq; subst hEq
      refine ⟨hDen, ?_, ?_, ?_⟩
      · dsimp only; split <;> omega
      · dsimp only; omega
      · dsimp only; omega

theorem stepCancelCounter_preserves_inv (s : SeaportWorld) (act : CancelCounterAction) (s' : SeaportWorld)
    (hInv : SeaportGlobalInv s) (hStep : stepCancelCounter s act = .ok s') : SeaportGlobalInv s' := by
  rcases hInv with ⟨hDen, hFill, hNft, hPay⟩
  cases act with
  | cancelOrder caller =>
      simp only [stepCancelCounter] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hDen, hFill, hNft, hPay⟩
  | incrementCounter caller quasiRandom =>
      simp only [stepCancelCounter] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hDen, hFill, hNft, hPay⟩
  | advanceTime delta =>
      simp only [stepCancelCounter] at hStep
      injection hStep with hEq; subst hEq; exact ⟨hDen, hFill, hNft, hPay⟩
  | updateMarketFloor newFloor =>
      simp only [stepCancelCounter] at hStep
      injection hStep with hEq; subst hEq; exact ⟨hDen, hFill, hNft, hPay⟩

/-- **Inductive Non-Overfill & Conservation Theorem** (`compose2_inductive_invariant`, zero wrapper guards). -/
theorem seaport_no_overfill_inductive (init : SeaportWorld → Prop)
    (hInit : ∀ s, init s → SeaportGlobalInv s) :
    ∀ s, Reachable (seaportSystem init) s → SeaportGlobalInv s :=
  compose2_inductive_invariant init SeaportGlobalInv stepFulfill stepCancelCounter hInit
    stepFulfill_preserves_inv stepCancelCounter_preserves_inv

/-- **Unconditional Revert on Cancelled or Counter-Mismatched Orders**
    (`ReferenceVerifiers.sol:235-239`, `ReferenceOrderValidator.sol:170-173`). -/
theorem seaport_cancelled_or_counter_mismatch_reverts (s s' : SeaportWorld) (fillNum : Nat)
    (hBad : s.isCancelled = true ∨ s.orderCounter ≠ s.offererCounter) :
    stepFulfill s (.fulfillOrder fillNum) ≠ .ok s' := by
  intro hStep
  simp only [stepFulfill] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hCnt, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hCanc, _⟩
  rcases hBad with hC | hNe
  · rw [hC] at hCanc; exact hCanc rfl
  · simp [bne_iff_ne] at hCnt; exact hNe hCnt

/-! ### Machine-Checked Counterexample Theorem (InexactFraction Dust + Stale Off-Chain Order Seam) -/
def witnessSeaportState : SeaportWorld := {
  orderNumerator := 10, orderDenominator := 3, filledNumerator := 0, isCancelled := false
  offererCounter := 7, orderCounter := 7, startTime := 1000, endTime := 2000, blockTimestamp := 1500
  offererNftOwned := 10, buyerNftOwned := 0, buyerPaymentBal := 100, offererPaymentBal := 0
  orderPrice := 10, marketFloorPrice := 10, totalNftSupply := 10, totalPaymentSupply := 100
  offerer := .offerer, zone := .zone }

def witnessSpike : SeaportWorld := { witnessSeaportState with marketFloorPrice := 50 }
def witnessFilled : SeaportWorld := {
  witnessSpike with
  filledNumerator := 3, offererNftOwned := 0, buyerNftOwned := 10
  buyerPaymentBal := 90, offererPaymentBal := 10 }

theorem witnessSeaportState_valid : SeaportGlobalInv witnessSeaportState :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **Real Seam / Counterexample Theorem** (`ReferenceAmountDeriver.sol:104-107`,
    `ReferenceOrderValidator.sol:117-263, 586-645`):
    1. Partial-fill rounding dust (`1 * 10 % 3 = 1 ≠ 0`) reverts with `InexactFraction`.
    2. An un-cancelled off-chain listing remains fillable after a 5× floor-price spike
       (`marketFloorPrice = 50 > orderPrice = 10`), letting a taker snipe all 10 units at `10`. -/
theorem counterexample_seaport_stale_order_and_inexact_fraction_seam :
    SeaportGlobalInv witnessSeaportState ∧
    (1 * witnessSeaportState.orderNumerator) % witnessSeaportState.orderDenominator ≠ 0 ∧
    stepFulfill witnessSeaportState (.fulfillOrder 1) = .error (.Revert "InexactFraction") ∧
    ∃ s1 s2,
      stepCancelCounter witnessSeaportState (.updateMarketFloor 50) = .ok s1 ∧
      SeaportGlobalInv s1 ∧
      stepFulfill s1 (.fulfillOrder 3) = .ok s2 ∧
      SeaportGlobalInv s2 ∧
      s2.orderPrice < s2.marketFloorPrice ∧
      s2.buyerNftOwned = 10 ∧
      s2.offererPaymentBal = 10 := by
  have hMod : (1 * witnessSeaportState.orderNumerator) % witnessSeaportState.orderDenominator ≠ 0 := by decide
  have hInexact : stepFulfill witnessSeaportState (.fulfillOrder 1) = .error (.Revert "InexactFraction") := by
    simp [stepFulfill, witnessSeaportState, isExactFraction]
  have hSpike : stepCancelCounter witnessSeaportState (.updateMarketFloor 50) = .ok witnessSpike := by
    simp [stepCancelCounter, witnessSeaportState, witnessSpike]
  have hInv1 := stepCancelCounter_preserves_inv _ _ _ witnessSeaportState_valid hSpike
  have hFill : stepFulfill witnessSpike (.fulfillOrder 3) = .ok witnessFilled := by
    simp [stepFulfill, witnessSpike, witnessFilled, witnessSeaportState, isExactFraction, applyFraction]
  have hInv2 := stepFulfill_preserves_inv _ _ _ hInv1 hFill
  exact ⟨witnessSeaportState_valid, hMod, hInexact, witnessSpike, witnessFilled,
    hSpike, hInv1, hFill, hInv2, by decide, rfl, rfl⟩

end Evm.Protocols.Seaport
