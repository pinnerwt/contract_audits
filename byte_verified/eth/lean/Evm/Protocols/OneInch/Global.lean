/-
  Evm/Protocols/OneInch/Global.lean — Formal Verification of 1inch Limit Order Protocol (#90)
  Audited Solidity (`/home/pgi/trading/audits/evm-next105/oneinch/contracts/`):
    - `OrderMixin.sol`: `_bitInvalidator` (`L40`), `_remainingInvalidator` (`L41`),
      `bitInvalidatorForOrder` (`L50-52`), `remainingInvalidatorForOrder` (`L57-59`),
      `cancelOrder` (`L80-88`), `fillOrder` (`L129-137`), `fillOrderArgs` (`L142-157`),
      `_fill` (`L263-441`: amounts `L300-333`, invalidation `L338-342`, transfer `L357-376`),
      `_checkRemainingMakingAmount` (`L490-497`).
    - `libraries/RemainingInvalidatorLib.sol`: `remaining` (`L34-59`), `remains` (`L67-71`),
      `fullyFilled` (`L77-79`).
    - `libraries/BitInvalidatorLib.sol`: `checkSlot` (`L29-32`), `checkAndInvalidate` (`L40-46`),
      `massInvalidate` (`L56-61`).
    - `libraries/AmountCalculatorLib.sol`: `getMakingAmount` (`L9-16`, floor),
      `getTakingAmount` (`L20-27`, ceil).
  Composes raw `stepFill` + `stepCancel` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.OneInch
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

/-- `AmountCalculatorLib.getMakingAmount` (`AmountCalculatorLib.sol:9-16`, floor division). -/
def getMakingAmount (orderMakerAmount orderTakerAmount swapTakerAmount : Nat) : Nat :=
  (swapTakerAmount * orderMakerAmount) / orderTakerAmount

/-- `AmountCalculatorLib.getTakingAmount` (`AmountCalculatorLib.sol:20-27`, ceiling division). -/
def getTakingAmount (orderMakerAmount orderTakerAmount swapMakerAmount : Nat) : Nat :=
  (swapMakerAmount * orderTakerAmount + orderMakerAmount - 1) / orderMakerAmount

/-- Fill amount calculation (`OrderMixin.sol:300-323`). Returns `(fillMaking, fillTaking, exceeded)`. -/
def computeFill (M T rem amount : Nat) (isMakingAmount : Bool) : Nat × Nat × Bool :=
  if isMakingAmount then
    let fm := min amount rem
    (fm, getTakingAmount M T fm, false)
  else
    let rawM := getMakingAmount M T amount
    if rawM > rem then
      let ft := getTakingAmount M T rem
      (rem, ft, ft > amount)
    else
      (rawM, amount, false)

/-- Global 1inch Limit Order Protocol state (`OrderMixin.sol:40-41, 263-441`). -/
structure OneInchWorld where
  makingAmount      : Nat       -- `order.makingAmount` (`OrderMixin.sol:172, 334, 492`)
  takingAmount      : Nat       -- `order.takingAmount` (`AmountCalculatorLib.sol:9, 20`)
  remainingMaking   : Nat       -- decoded `_remainingInvalidator[maker][hash]` (`L41, 58, 494`)
  bitInvalidated    : Bool      -- bit in `_bitInvalidator[maker]` (`L40, 51, 339`)
  makerBal          : Nat       -- maker's `makerAsset` ERC-20 balance (`L363-371`)
  takerBal          : Nat       -- taker's `makerAsset` ERC-20 balance (`L363-371`)
  token             : TokenSpec -- `order.makerAsset` ERC-20 behavior (safe, FoT, rebasing)
  useBitInvalidator : Bool      -- `order.makerTraits.useBitInvalidator()` (`L81, 338, 491`)
  totalMakingFilled : Nat       -- cumulative `makingAmount` credited as filled
  totalTakingFilled : Nat       -- cumulative `takingAmount` paid by taker(s)
  deriving DecidableEq, Repr

inductive FillAction where | fill (isMakingAmount : Bool) (amount : Nat) (allowPartialFills : Bool) deriving DecidableEq, Repr
inductive CancelAction where | cancelOrder deriving DecidableEq, Repr -- `OrderMixin.sol:80-88`

/-- Subsystem A: raw `fillOrder` / `fillOrderArgs` -> `_fill` (`OrderMixin.sol:129-189, 263-441, 490-497`). -/
def stepFill (s : OneInchWorld) (act : FillAction) : RuntimeResult OneInchWorld :=
  match act with
  | .fill isMakingAmount amount allowPartialFills =>
      if s.makingAmount == 0 || s.takingAmount == 0 then .error (.Revert "SwapWithZeroAmount")
      else
        let rem := if s.useBitInvalidator then s.makingAmount else s.remainingMaking -- `L491-495`
        if rem == 0 then .error (.Revert "InvalidatedOrder") -- `L496`
        else
          let res := computeFill s.makingAmount s.takingAmount rem amount isMakingAmount
          let fillMaking := res.1
          let fillTaking := res.2.1
          if res.2.2 then .error (.Revert "TakingAmountExceeded") -- `L321`
          else if !allowPartialFills && fillMaking != s.makingAmount then
            .error (.Revert "PartialFillNotAllowed") -- `L334`
          else if fillMaking == 0 || fillTaking == 0 then
            .error (.Revert "SwapWithZeroAmount") -- `L335`
          else if s.useBitInvalidator && s.bitInvalidated then
            .error (.Revert "BitInvalidatedOrder") -- `L339`, `BitInvalidatorLib.sol:44`
          else if fillMaking > s.makerBal then
            .error .InsufficientBalance -- `L363-371`
          else
            -- `L338-342` (invalidation) + `L357-376` (maker->taker transfer, no balance-delta check)
            let received := deliveredAmount s.token fillMaking
            .ok { s with
              remainingMaking   := rem - fillMaking
              bitInvalidated    := if s.useBitInvalidator then true else s.bitInvalidated
              makerBal          := s.makerBal - fillMaking
              takerBal          := s.takerBal + received
              totalMakingFilled := s.totalMakingFilled + fillMaking
              totalTakingFilled := s.totalTakingFilled + fillTaking }

/-- Subsystem B: raw `cancelOrder` (`OrderMixin.sol:80-88`, `RemainingInvalidatorLib.sol:77-79`). -/
def stepCancel (s : OneInchWorld) (act : CancelAction) : RuntimeResult OneInchWorld :=
  match act with
  | .cancelOrder =>
      if s.useBitInvalidator then
        .ok { s with bitInvalidated := true } -- `L81-83`: `_bitInvalidator.massInvalidate`
      else
        .ok { s with remainingMaking := 0 }   -- `L85`: `RemainingInvalidatorLib.fullyFilled()`

/-- Global 1inch non-overfill & limit-price conservation invariant (`OrderMixin.sol:300-342, 490-497`). -/
def OneInchGlobalInv (s : OneInchWorld) : Prop :=
  s.remainingMaking ≤ s.makingAmount ∧
  s.totalMakingFilled + s.remainingMaking ≤ s.makingAmount ∧
  s.totalTakingFilled * s.makingAmount ≥ s.totalMakingFilled * s.takingAmount ∧
  (s.useBitInvalidator = true → s.bitInvalidated = false →
    s.remainingMaking = s.makingAmount ∧ s.totalMakingFilled = 0)

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

private theorem getTakingAmount_respects_limit (M T fm : Nat) (hM : M > 0) :
    getTakingAmount M T fm * M ≥ fm * T := by
  unfold getTakingAmount
  have hdiv := Nat.div_add_mod (fm * T + M - 1) M
  have hmod := Nat.mod_lt (fm * T + M - 1) hM
  have hcomm : M * ((fm * T + M - 1) / M) = ((fm * T + M - 1) / M) * M := Nat.mul_comm _ _
  omega

private theorem getMakingAmount_respects_limit (M T ft : Nat) :
    ft * M ≥ getMakingAmount M T ft * T := by
  unfold getMakingAmount
  have hdiv := Nat.div_add_mod (ft * M) T
  have hcomm : T * (ft * M / T) = (ft * M / T) * T := Nat.mul_comm _ _
  omega

private theorem computeFill_bounds (M T rem amount : Nat) (isMakingAmount : Bool) (hM : M > 0) :
    (computeFill M T rem amount isMakingAmount).1 ≤ rem ∧
    (computeFill M T rem amount isMakingAmount).2.1 * M ≥
      (computeFill M T rem amount isMakingAmount).1 * T := by
  unfold computeFill
  by_cases hIsM : isMakingAmount
  · simp [hIsM]
    exact ⟨Nat.min_le_right _ _, getTakingAmount_respects_limit M T _ hM⟩
  · simp [hIsM]
    by_cases hGt : getMakingAmount M T amount > rem
    · simp [hGt]
      exact getTakingAmount_respects_limit M T rem hM
    · simp [hGt]
      exact ⟨by omega, getMakingAmount_respects_limit M T amount⟩

theorem stepCancel_preserves_inv (s : OneInchWorld) (act : CancelAction) (s' : OneInchWorld)
    (hInv : OneInchGlobalInv s) (hStep : stepCancel s act = .ok s') : OneInchGlobalInv s' := by
  cases act with
  | cancelOrder =>
      rcases hInv with ⟨hRem, hTot, hLim, _⟩
      simp only [stepCancel] at hStep
      split at hStep <;> (injection hStep with hEq; subst hEq)
      · exact ⟨hRem, hTot, hLim, fun _ hF => by contradiction⟩
      · exact ⟨Nat.zero_le _, by simp only; omega, hLim, fun hU => by contradiction⟩

theorem stepFill_preserves_inv (s : OneInchWorld) (act : FillAction) (s' : OneInchWorld)
    (hInv : OneInchGlobalInv s) (hStep : stepFill s act = .ok s') : OneInchGlobalInv s' := by
  cases act with
  | fill isMakingAmount amount allowPartialFills =>
      simp only [stepFill] at hStep
      rcases ite_err_eq_ok hStep with ⟨hNonZero, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNotBitInv, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hM : s.makingAmount > 0 := by
        cases h : s.makingAmount with
        | zero => simp [h] at hNonZero
        | succ _ => exact Nat.succ_pos _
      rcases hInv with ⟨hRemLe, hTotLe, hLimOld, hBitInv⟩
      have hRemBound : (if s.useBitInvalidator then s.makingAmount else s.remainingMaking) ≤ s.makingAmount := by
        by_cases hU : s.useBitInvalidator <;> simp [hU, hRemLe]
      have ⟨hFmLe, hStepLim⟩ := computeFill_bounds s.makingAmount s.takingAmount
        (if s.useBitInvalidator then s.makingAmount else s.remainingMaking) amount isMakingAmount hM
      refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
      · dsimp only
        cases hU : s.useBitInvalidator with
        | true =>
            have hB : s.bitInvalidated = false := by
              cases hb : s.bitInvalidated with
              | false => rfl
              | true => simp [hU, hb] at hNotBitInv
            have ⟨_, hF0⟩ := hBitInv hU hB
            simp [hU] at hFmLe ⊢; omega
        | false =>
            simp [hU] at hFmLe ⊢; omega
      · dsimp only; rw [Nat.add_mul, Nat.add_mul]; omega
      · intro hU hB; dsimp only at hU hB; simp [hU] at hB

def oneInchSystem (init : OneInchWorld → Prop) : EvmSystem OneInchWorld (Action2 FillAction CancelAction) :=
  compose2 init stepFill stepCancel

/-- **Theorem 1 (Non-Overfill & Limit-Price Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepFill` and `stepCancel`, every reachable state satisfies
    `remainingMaking ≤ makingAmount`, `totalMakingFilled + remainingMaking ≤ makingAmount`, and
    `totalTakingFilled * makingAmount ≥ totalMakingFilled * takingAmount`. -/
theorem oneinch_no_overfill_inductive (init : OneInchWorld → Prop)
    (hInit : ∀ s, init s → OneInchGlobalInv s) :
    ∀ s, Reachable (oneInchSystem init) s → OneInchGlobalInv s :=
  compose2_inductive_invariant init OneInchGlobalInv stepFill stepCancel
    hInit stepFill_preserves_inv stepCancel_preserves_inv

/-- Concrete witness: 2% fee-on-transfer maker asset (`feeBps = 200`), `makingAmount = 100`,
    `takingAmount = 200`, remaining-invalidator order (`useBitInvalidator = false`). -/
def specFotMakerAsset : TokenSpec :=
  { tokenAddr := Evm.Vm.addr 0x1111, flags := { feeBps := 200 } }

def initOneInchFotWorld : OneInchWorld :=
  { makingAmount := 100, takingAmount := 200, remainingMaking := 100, bitInvalidated := false,
    makerBal := 100, takerBal := 0, token := specFotMakerAsset, useBitInvalidator := false,
    totalMakingFilled := 0, totalTakingFilled := 0 }

/-- **Theorem 2 (Real Seam / Counterexample — FoT Maker-Asset Short-Delivery + Cancel Invalidation)**:
    `OrderMixin._fill` (`L357-376`) transfers `makerAsset` without checking balance delta, so a 2% FoT
    maker asset debits `50` and marks `50` filled (taker pays full `100`) while delivering only `49 < 50`;
    then `cancelOrder` (`L85`, `RemainingInvalidatorLib.fullyFilled()`) blocks subsequent fills (`L496`). -/
theorem counterexample_oneinch_fot_and_cancel_seam :
    ∃ s1 s2,
      OneInchGlobalInv initOneInchFotWorld ∧
      stepFill initOneInchFotWorld (.fill true 50 true) = .ok s1 ∧
      s1.remainingMaking = 50 ∧ s1.totalMakingFilled = 50 ∧ s1.totalTakingFilled = 100 ∧
      s1.takerBal = 49 ∧ s1.takerBal < s1.totalMakingFilled ∧
      stepCancel s1 .cancelOrder = .ok s2 ∧
      s2.remainingMaking = 0 ∧
      stepFill s2 (.fill true 50 true) = .error (.Revert "InvalidatedOrder") ∧
      OneInchGlobalInv s2 ∧
      Reachable (oneInchSystem (· = initOneInchFotWorld)) s2 := by
  let s1 : OneInchWorld :=
    { initOneInchFotWorld with
      remainingMaking := 50, makerBal := 50, takerBal := 49,
      totalMakingFilled := 50, totalTakingFilled := 100 }
  let s2 : OneInchWorld := { s1 with remainingMaking := 0 }
  have hDel : deliveredAmount specFotMakerAsset 50 = 49 := by
    simp [deliveredAmount, specFotMakerAsset]
  have hTake : getTakingAmount 100 200 50 = 100 := by unfold getTakingAmount; omega
  have hF : stepFill initOneInchFotWorld (.fill true 50 true) = .ok s1 := by
    simp [s1, stepFill, computeFill, initOneInchFotWorld, hDel, hTake]
  have hC : stepCancel s1 .cancelOrder = .ok s2 := by
    simp [s1, s2, stepCancel, initOneInchFotWorld]
  have hRev : stepFill s2 (.fill true 50 true) = .error (.Revert "InvalidatedOrder") := by
    simp [s2, s1, stepFill, initOneInchFotWorld]
  have hR1 : Reachable (oneInchSystem (· = initOneInchFotWorld)) s1 :=
    Reachable.step (Reachable.init rfl) (a := .a (.fill true 50 true)) hF
  have hR2 : Reachable (oneInchSystem (· = initOneInchFotWorld)) s2 :=
    Reachable.step hR1 (a := .b .cancelOrder) hC
  have hInv0 : OneInchGlobalInv initOneInchFotWorld := ⟨by decide, by decide, by decide, fun h => by cases h⟩
  have hInv2 : OneInchGlobalInv s2 := ⟨by decide, by decide, by decide, fun h => by cases h⟩
  exact ⟨s1, s2, hInv0, hF, rfl, rfl, rfl, rfl, by decide, hC, rfl, hRev, hInv2, hR2⟩

end Evm.Protocols.OneInch
