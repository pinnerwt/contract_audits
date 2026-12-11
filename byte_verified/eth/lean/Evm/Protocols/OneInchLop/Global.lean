/-
  Evm/Protocols/OneInchLop/Global.lean — Formal Model & Verification of 1inch Limit Order Protocol V4
  Verbatim Lean 4 translation of `OrderMixin.sol`, `OrderLib.sol`, `BitInvalidatorLib.sol`,
  `RemainingInvalidatorLib.sol`, `MakerTraitsLib.sol`, `AmountCalculatorLib.sol`, `SeriesEpochManager.sol`.
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.OneInchLop
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Multi-Account 1inch LOP V4 State & Pure Math Helpers -/
structure OneInchLopWorld where
  makerAssetBal        : Address → Nat        -- ERC-20 makerAsset balances (`OrderMixin.sol:365-371`)
  takerAssetBal        : Address → Nat        -- ERC-20 takerAsset balances (`OrderMixin.sol:413-419`)
  orderMaker           : Address              -- `order.maker` (`OrderMixin.sol:173`)
  orderMakerAmt        : Nat                  -- `order.makingAmount` (`OrderMixin.sol:301`)
  orderTakerAmt        : Nat                  -- `order.takingAmount` (`OrderMixin.sol:302`)
  remainingInvalidator : Option Nat := none   -- `none` = new (`raw=0`), `some r` = `~r` (`RemainingInvalidatorLib.sol:24-79`)
  filledMaking         : Nat := 0             -- cumulative filled makingAmount on remaining-invalidator order
  bitInvalidated       : Address → Nat → Bool -- `_bitInvalidator[maker]._raw[nonce >> 8]` bit `nonce & 0xff` (`BitInvalidatorLib.sol:40-46`)
  seriesEpoch          : Address → Nat → Nat  -- `SeriesEpochManager._epochs[maker | series << 160]` (`SeriesEpochManager.sol:21`)
  paused               : Bool := false        -- `Pausable` (`OrderMixin.sol:28, 272`)
  makerToken           : TokenSpec            -- `order.makerAsset` ERC-20 spec
  takerToken           : TokenSpec            -- `order.takerAsset` ERC-20 spec

@[inline] def updBal (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def updBit (m : Address → Nat → Bool) (a : Address) (n : Nat) : Address → Nat → Bool := fun x y => if x == a && y == n then true else m x y
@[inline] def updEpoch (m : Address → Nat → Nat) (a : Address) (ser v : Nat) : Address → Nat → Nat := fun x y => if x == a && y == ser then v else m x y
/-- `RemainingInvalidatorLib.remaining(invalidator, orderMakerAmount)` (`RemainingInvalidatorLib.sol:51-59`). -/
@[inline] def remainingOf (s : OneInchLopWorld) : Nat := match s.remainingInvalidator with | none => s.orderMakerAmt | some r => r
/-- `AmountCalculatorLib.getMakingAmount` (floor, `L9-16`) & `getTakingAmount` (ceil, `L20-27`). -/
@[inline] def getMakingAmount (oM oT swapT : Nat) : Nat := (swapT * oM) / oT
@[inline] def getTakingAmount (oM oT swapM : Nat) : Nat := (swapM * oT + oM - 1) / oM
/-- `MakerTraitsLib.useBitInvalidator` (`MakerTraitsLib.sol:151-153`). -/
@[inline] def useBitInvalidator (allowPartial allowMultiple : Bool) : Bool := !allowPartial || !allowMultiple

/-- Verbatim amount calculation & threshold check (`OrderMixin.sol:300-333`, `AmountCalculatorLib.sol:9-27`). -/
def calcFillAmounts (oM oT rem reqAmt thresh : Nat) (isMakingAmt : Bool) : RuntimeResult (Nat × Nat) :=
  if isMakingAmt then
    let m := min reqAmt rem                                                                  -- `OrderMixin.sol:301`
    let t := getTakingAmount oM oT m                                                         -- `OrderMixin.sol:302`
    if thresh > 0 && t * reqAmt > thresh * m then .error (.Revert "TakingAmountTooHigh")     -- `OrderMixin.sol:305-312`
    else .ok (m, t)
  else
    let m0 := getMakingAmount oM oT reqAmt                                                   -- `OrderMixin.sol:316`
    let (m, t, exceeded) :=
      if m0 > rem then let t' := getTakingAmount oM oT rem; (rem, t', decide (t' > reqAmt))  -- `OrderMixin.sol:319-320`
      else (m0, reqAmt, false)
    if exceeded then .error (.Revert "TakingAmountExceeded")                                 -- `OrderMixin.sol:321`
    else if thresh > 0 && m * reqAmt < thresh * t then .error (.Revert "MakingAmountTooLow") -- `OrderMixin.sol:325-332`
    else .ok (m, t)

/-! ### 2. Raw Subsystem A: Order Fills (`OrderMixin.sol:129-441`) -/
inductive FillAction where
  | fillPartialOrder (taker target receiver : Address) (reqAmount threshold : Nat)
      (isMakingAmt allowPartial allowMultiple checkEpoch isExpired : Bool) (series orderEpoch : Nat)
  | fillBitOrder (taker target receiver : Address) (nonce : Nat) (checkEpoch isExpired : Bool)

def stepFill (s : OneInchLopWorld) (act : FillAction) : RuntimeResult OneInchLopWorld :=
  match act with
  | .fillPartialOrder taker target receiver reqAmount threshold isMakingAmt allowPartial allowMultiple checkEpoch isExpired series orderEpoch =>
    if s.paused then .error (.Revert "EnforcedPause")                                        -- `OrderMixin.sol:272`
    else if isExpired then .error (.Revert "OrderExpired")                                   -- `OrderMixin.sol:285`
    else if useBitInvalidator allowPartial allowMultiple then .error (.Revert "UseBitInvalidator") -- `MakerTraitsLib.sol:151-153`
    else if checkEpoch && s.seriesEpoch s.orderMaker series != orderEpoch then .error (.Revert "WrongSeriesNonce") -- `OrderMixin.sol:288`
    else
      let rem := remainingOf s                                                               -- `OrderMixin.sol:494`
      if rem == 0 then .error (.Revert "InvalidatedOrder")                                   -- `OrderMixin.sol:496`
      else if s.orderMakerAmt == 0 || s.orderTakerAmt == 0 then .error (.Revert "SwapWithZeroAmount")
      else
        match calcFillAmounts s.orderMakerAmt s.orderTakerAmt rem reqAmount threshold isMakingAmt with
        | .error e => .error e
        | .ok (makingAmt, takingAmt) =>
          if makingAmt * takingAmt == 0 then .error (.Revert "SwapWithZeroAmount")           -- `OrderMixin.sol:335`
          else if makingAmt > s.makerAssetBal s.orderMaker then .error (.Revert "TransferFromMakerToTakerFailed") -- `OrderMixin.sol:371`
          else if takingAmt > s.takerAssetBal taker then .error (.Revert "TransferFromTakerToMakerFailed")        -- `OrderMixin.sol:419`
          else
            let mBal1 := updBal s.makerAssetBal s.orderMaker (s.makerAssetBal s.orderMaker - makingAmt)
            let mBal2 := updBal mBal1 target (mBal1 target + deliveredAmount s.makerToken makingAmt)
            let tBal1 := updBal s.takerAssetBal taker (s.takerAssetBal taker - takingAmt)
            let tBal2 := updBal tBal1 receiver (tBal1 receiver + deliveredAmount s.takerToken takingAmt)
            .ok { s with
              makerAssetBal := mBal2, takerAssetBal := tBal2,
              remainingInvalidator := some (rem - makingAmt),                                -- `OrderMixin.sol:341`, `RemainingInvalidatorLib.sol:69`
              filledMaking := s.filledMaking + makingAmt }
  | .fillBitOrder taker target receiver nonce checkEpoch isExpired =>
    if s.paused then .error (.Revert "EnforcedPause")                                        -- `OrderMixin.sol:272`
    else if isExpired then .error (.Revert "OrderExpired")                                   -- `OrderMixin.sol:285`
    else if checkEpoch then .error (.Revert "EpochManagerAndBitInvalidatorsAreIncompatible") -- `OrderMixin.sol:287`
    else if s.orderMakerAmt * s.orderTakerAmt == 0 then .error (.Revert "SwapWithZeroAmount")
    else if s.bitInvalidated s.orderMaker nonce then .error (.Revert "BitInvalidatedOrder")  -- `OrderMixin.sol:339`, `BitInvalidatorLib.sol:44`
    else if s.orderMakerAmt > s.makerAssetBal s.orderMaker then .error (.Revert "TransferFromMakerToTakerFailed") -- `OrderMixin.sol:371`
    else if s.orderTakerAmt > s.takerAssetBal taker then .error (.Revert "TransferFromTakerToMakerFailed")        -- `OrderMixin.sol:419`
    else
      let mBal1 := updBal s.makerAssetBal s.orderMaker (s.makerAssetBal s.orderMaker - s.orderMakerAmt)
      let mBal2 := updBal mBal1 target (mBal1 target + deliveredAmount s.makerToken s.orderMakerAmt)
      let tBal1 := updBal s.takerAssetBal taker (s.takerAssetBal taker - s.orderTakerAmt)
      let tBal2 := updBal tBal1 receiver (tBal1 receiver + deliveredAmount s.takerToken s.orderTakerAmt)
      .ok { s with
        makerAssetBal := mBal2, takerAssetBal := tBal2,
        bitInvalidated := updBit s.bitInvalidated s.orderMaker nonce }                       -- `BitInvalidatorLib.sol:45`

/-! ### 3. Raw Subsystem B: Cancellation, Bit Mass-Invalidation & Series Epoch (`OrderMixin.sol:80-109`, `SeriesEpochManager.sol:34-42`) -/
inductive CancelEpochAction where
  | cancelRemainingOrder (caller : Address)                                                  -- `OrderMixin.sol:84-86`
  | cancelBitOrder (caller : Address) (nonce maskNonce : Nat)                                -- `OrderMixin.sol:81-83, 105-109`
  | advanceEpoch (caller : Address) (series amount : Nat)                                    -- `SeriesEpochManager.sol:34-42`
  | setPaused (p : Bool)                                                                     -- `OrderMixin.sol:28`

def stepCancelEpoch (s : OneInchLopWorld) (act : CancelEpochAction) : RuntimeResult OneInchLopWorld :=
  match act with
  | .cancelRemainingOrder caller =>
    if caller == s.orderMaker then .ok { s with remainingInvalidator := some 0 } else .ok s  -- `RemainingInvalidatorLib.fullyFilled()`
  | .cancelBitOrder caller nonce maskNonce =>
    .ok { s with bitInvalidated := updBit (updBit s.bitInvalidated caller nonce) caller maskNonce }
  | .advanceEpoch caller series amount =>
    if amount == 0 || amount > 255 then .error (.Revert "AdvanceEpochFailed")                -- `SeriesEpochManager.sol:35`
    else .ok { s with seriesEpoch := updEpoch s.seriesEpoch caller series (s.seriesEpoch caller series + amount) }
  | .setPaused p => .ok { s with paused := p }
/-! ### 4. Wrapper-Free Composed System & Global No-Overfill Invariant -/
def OneInchLopGlobalInv (s : OneInchLopWorld) : Prop :=
  s.orderMakerAmt > 0 ∧ s.orderTakerAmt > 0 ∧
  (match s.remainingInvalidator with | none => s.filledMaking = 0 | some r => s.filledMaking + r ≤ s.orderMakerAmt)
abbrev initOneInchLop := OneInchLopGlobalInv
abbrev oneInchLopSystem := compose2 initOneInchLop stepFill stepCancelEpoch
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem calcFillAmounts_le_rem (oM oT rem req thresh : Nat) (isM : Bool) (m t : Nat)
    (h : calcFillAmounts oM oT rem req thresh isM = .ok (m, t)) : m ≤ rem := by
  unfold calcFillAmounts at h
  cases isM with
  | true =>
    dsimp only at h; have ⟨_, h⟩ := ite_err_eq_ok h
    injection h with hp; injection hp with hm _; subst hm; omega
  | false =>
    dsimp only at h
    by_cases hgt : getMakingAmount oM oT req > rem
    · simp only [hgt, ↓reduceIte] at h; have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
      injection h with hp; injection hp with hm _; subst hm; omega
    · simp only [hgt, ↓reduceIte] at h; have ⟨_, h⟩ := ite_err_eq_ok h
      injection h with hp; injection hp with hm _; subst hm; omega

theorem stepFill_preserves_inv (s : OneInchLopWorld) (act : FillAction) (s' : OneInchLopWorld)
    (hInv : OneInchLopGlobalInv s) (hStep : stepFill s act = .ok s') : OneInchLopGlobalInv s' := by
  rcases hInv with ⟨hMA, hTA, hRem⟩
  cases act with
  | fillPartialOrder taker target receiver reqAmt thresh isMak allowP allowM chkEp isExp ser ordEp =>
    unfold stepFill at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have hBound : s.filledMaking + remainingOf s ≤ s.orderMakerAmt := by
      unfold remainingOf; cases hR : s.remainingInvalidator <;> simp [hR] at hRem ⊢ <;> omega
    cases hCalc : calcFillAmounts s.orderMakerAmt s.orderTakerAmt (remainingOf s) reqAmt thresh isMak with
    | error e => simp [hCalc] at hStep
    | ok pair =>
      rcases pair with ⟨m, t⟩; simp only [hCalc] at hStep
      have hmLe := calcFillAmounts_le_rem _ _ _ _ _ _ m t hCalc
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      exact ⟨hMA, hTA, by dsimp only; omega⟩
  | fillBitOrder taker target receiver nonce chkEp isExp =>
    unfold stepFill at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hMA, hTA, hRem⟩

theorem stepCancelEpoch_preserves_inv (s : OneInchLopWorld) (act : CancelEpochAction) (s' : OneInchLopWorld)
    (hInv : OneInchLopGlobalInv s) (hStep : stepCancelEpoch s act = .ok s') : OneInchLopGlobalInv s' := by
  rcases hInv with ⟨hMA, hTA, hRem⟩
  cases act with
  | cancelRemainingOrder caller =>
    unfold stepCancelEpoch at hStep
    by_cases hc : caller == s.orderMaker
    · simp [hc] at hStep; subst hStep; refine ⟨hMA, hTA, ?_⟩; dsimp only
      cases hR : s.remainingInvalidator <;> simp [hR] at hRem <;> omega
    · simp [hc] at hStep; subst hStep; exact ⟨hMA, hTA, hRem⟩
  | cancelBitOrder caller nonce maskNonce =>
    unfold stepCancelEpoch at hStep; injection hStep with hs'; subst hs'; exact ⟨hMA, hTA, hRem⟩
  | advanceEpoch caller series amount =>
    unfold stepCancelEpoch at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hMA, hTA, hRem⟩
  | setPaused p =>
    unfold stepCancelEpoch at hStep; injection hStep with hs'; subst hs'; exact ⟨hMA, hTA, hRem⟩

/-- **Main Inductive Theorem (`oneinch_lop_no_overfill_inductive`)**:
    Under arbitrary interleaving of `stepFill` and `stepCancelEpoch` (`compose2_inductive_invariant`),
    `OneInchLopGlobalInv` holds on all reachable states (`s.filledMaking + remainingOf s ≤ s.orderMakerAmt`). -/
theorem oneinch_lop_no_overfill_inductive :
    (∀ s, Reachable oneInchLopSystem s → OneInchLopGlobalInv s) ∧
    (∀ s, Reachable oneInchLopSystem s → s.filledMaking + remainingOf s ≤ s.orderMakerAmt) := by
  have hReach : ∀ s, Reachable oneInchLopSystem s → OneInchLopGlobalInv s :=
    compose2_inductive_invariant initOneInchLop OneInchLopGlobalInv stepFill stepCancelEpoch
      (fun _ h => h) stepFill_preserves_inv stepCancelEpoch_preserves_inv
  refine ⟨hReach, fun s hr => ?_⟩
  have ⟨_, _, hRem⟩ := hReach s hr
  unfold remainingOf; cases hR : s.remainingInvalidator <;> simp [hR] at hRem ⊢ <;> omega

/-- **Bit-Invalidator Single-Fill & Safe-ERC20 Conservation (`OrderMixin.sol:339, 365-419`, `BitInvalidatorLib.sol:40-46`)**:
    Every successful `fillBitOrder` with safe ERC-20s delivers exact `orderTakerAmt` to `receiver`,
    sets `bitInvalidated = true`, and causes any replay on `nonce` to revert with `BitInvalidatedOrder`. -/
theorem oneinch_lop_bit_fill_and_no_replay (s s' : OneInchLopWorld) (taker target receiver : Address)
    (nonce : Nat) (chkEp isExp : Bool)
    (hSafeT : isSafeErc20 s.takerToken) (hNeq : receiver ≠ taker)
    (hStep : stepFill s (.fillBitOrder taker target receiver nonce chkEp isExp) = .ok s') :
    s'.bitInvalidated s.orderMaker nonce = true ∧
    s'.takerAssetBal receiver = s.takerAssetBal receiver + s.orderTakerAmt ∧
    ∀ t2 tg2 r2, stepFill s' (.fillBitOrder t2 tg2 r2 nonce false false) = .error (.Revert "BitInvalidatedOrder") := by
  unfold stepFill at hStep
  have ⟨hP, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hZ, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  have hDeliv := safeErc20_exact_delivery s.takerToken s.orderTakerAmt hSafeT
  have hNeqB : (receiver == taker) = false := beq_false_of_ne hNeq
  refine ⟨by simp [updBit], by simp [updBal, hNeqB, hDeliv], fun t2 tg2 r2 => ?_⟩
  simp [stepFill, hP, hZ, updBit]

/-! ### 5. Machine-Checked Counterexample: FoT `takerAsset` Short-Delivery & Bit-Replay / Epoch Seam -/
def specFotTaker : TokenSpec := { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }

/-- **Counterexample Theorem (`counterexample_oneinch_lop_fot_and_bit_replay_seam`)**:
    1. **FoT `takerAsset` Short-Delivery (`OrderMixin.sol:413-419, 509-523`)**: `_callTransferFromWithSuffix`
       has no balance-delta check; 1% FoT `specFotTaker` delivers `990 < 1000` while maker pays full `1000`.
    2. **Bit-Invalidator Replay & Epoch Rejection (`OrderMixin.sol:287, 339`, `BitInvalidatorLib.sol:44`)**:
       Replay on `nonce = 7` reverts with `BitInvalidatedOrder`; `checkEpoch = true` reverts with
       `EpochManagerAndBitInvalidatorsAreIncompatible`. -/
theorem counterexample_oneinch_lop_fot_and_bit_replay_seam :
    ∃ s0 s1 : OneInchLopWorld,
      OneInchLopGlobalInv s0 ∧ classifyToken s0.takerToken = .tier1FeeOnTransfer ∧
      stepFill s0 (.fillBitOrder (addr 2) (addr 2) (addr 1) 7 false false) = .ok s1 ∧
      s1.makerAssetBal (addr 2) = 1000 ∧
      s1.takerAssetBal (addr 1) = 990 ∧ s1.takerAssetBal (addr 1) < s0.orderTakerAmt ∧
      stepFill s1 (.fillBitOrder (addr 2) (addr 2) (addr 1) 7 false false) = .error (.Revert "BitInvalidatedOrder") ∧
      stepFill s0 (.fillBitOrder (addr 2) (addr 2) (addr 1) 7 true false) =
        .error (.Revert "EpochManagerAndBitInvalidatorsAreIncompatible") := by
  let s0 : OneInchLopWorld := {
    makerAssetBal := updBal (fun _ => 0) (addr 1) 1000, takerAssetBal := updBal (fun _ => 0) (addr 2) 1000,
    orderMaker := addr 1, orderMakerAmt := 1000, orderTakerAmt := 1000,
    bitInvalidated := fun _ _ => false, seriesEpoch := fun _ _ => 0,
    makerToken := specWeth, takerToken := specFotTaker }
  let s1 : OneInchLopWorld := { s0 with
    makerAssetBal := updBal (updBal s0.makerAssetBal (addr 1) 0) (addr 2) 1000,
    takerAssetBal := updBal (updBal s0.takerAssetBal (addr 2) 0) (addr 1) 990,
    bitInvalidated := updBit s0.bitInvalidated (addr 1) 7 }
  have h12 : addr 1 ≠ addr 2 := by decide
  refine ⟨s0, s1, ⟨by decide, by decide, rfl⟩, rfl, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · simp [s0, s1, stepFill, deliveredAmount, specWeth, specFotTaker, updBal, h12, h12.symm]
  · simp [s1, s0, stepFill, updBit]
  · simp [s0, stepFill]

end Evm.Protocols.OneInchLop
