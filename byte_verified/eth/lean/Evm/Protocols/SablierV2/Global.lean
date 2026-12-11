/-
  Evm/Protocols/SablierV2/Global.lean — Formal Verification of Sablier V2 Lockup Linear (Token Streaming)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/sablier/lockup/src/`):
    `SablierLockup.sol` (98-153, 194-216, 250-286, 313-381, 455-550, 588-718),
    `abstracts/SablierLockupLinear.sol` (25-175), `abstracts/SablierLockupState.sol` (22-57, 233-282),
    `libraries/LockupMath.sol` (161-236), `libraries/LockupHelpers.sol` (117-136, 193-289).
  Composes raw subsystems (`stepStream` + `stepCancelTime`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.SablierV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
/-- Global Sablier V2 Lockup Linear stream state (`SablierLockup.sol:524-535`, `SablierLockupState.sol:23-56`). -/
structure SablierWorld where
  depositedAmount : Nat       -- `_streams[id].amounts.deposited` (`SablierLockup.sol:534`)
  withdrawnAmount : Nat       -- `_streams[id].amounts.withdrawn` (`SablierLockup.sol:534, 690`)
  refundedAmount  : Nat       -- `_streams[id].amounts.refunded` (`SablierLockup.sol:534, 634`)
  actualPoolBal   : Nat       -- `token.balanceOf(address(this))` (`SablierLockup.sol:253, 549, 649, 714`)
  startTime       : Nat       -- `_streams[id].startTime` (`SablierLockup.sol:526`)
  cliffTime       : Nat       -- `_cliffs[id]` (`SablierLockupLinear.sol:44, 136`)
  endTime         : Nat       -- `_streams[id].endTime` (`SablierLockup.sol:527`)
  blockTimestamp  : Nat       -- `block.timestamp` (`LockupMath.sol:174`)
  cancelable      : Bool      -- `_streams[id].isCancelable` (`SablierLockup.sol:528, 626, 702`)
  canceled        : Bool      -- `_streams[id].wasCanceled` (`SablierLockup.sol:529, 623`)
  token           : TokenSpec -- `_streams[id].token` (`SablierLockup.sol:530`)
  deriving DecidableEq, Repr

/-- Unclaimed liability (`aggregateAmount[token]`, `SablierLockup.sol:545, 645, 710`) & linear math (`LockupMath.sol:161-236`). -/
def remainingStream (s : SablierWorld) : Nat := s.depositedAmount - s.withdrawnAmount - s.refundedAmount
def linearStreamed (dep start cliff stop ts : Nat) : Nat :=
  if start > ts then 0 else if cliff > ts then 0 else if stop ≤ ts then dep
  else
    let base := if cliff == 0 then start else cliff
    let dur := stop - base
    if dur == 0 then dep else ((ts - base) * dep) / dur
/-- Verbatim `_streamedAmountOf` (`SablierLockup.sol:455-486`), `_withdrawableAmountOf` (`:588-590`),
    and `refundableAmountOf` (`:98-111`). -/
def streamedAmountOf (s : SablierWorld) : Nat :=
  if s.canceled then s.depositedAmount - s.refundedAmount
  else linearStreamed s.depositedAmount s.startTime s.cliffTime s.endTime s.blockTimestamp
def withdrawableAmountOf (s : SablierWorld) : Nat := streamedAmountOf s - s.withdrawnAmount
def refundableAmountOf (s : SablierWorld) : Nat :=
  if s.cancelable && !s.canceled then s.depositedAmount - streamedAmountOf s else 0

inductive StreamAction where
  | createWithDurations (depositAmount cliffDuration totalDuration : Nat) (cancelable : Bool)
  | withdraw (amount : Nat) deriving DecidableEq, Repr
inductive CancelTimeAction where
  | cancel | renounce | advanceTime (dt : Nat) deriving DecidableEq, Repr

/-- Raw stream creation & withdrawal subsystem (`SablierLockupLinear.sol:25-62, 98-175`,
    `SablierLockup.sol:313-381, 509-550, 675-718`, `LockupHelpers.sol:193-289`). -/
def stepStream (s : SablierWorld) (act : StreamAction) : RuntimeResult SablierWorld :=
  match act with
  | .createWithDurations depositAmount cliffDuration totalDuration cancelable =>
      if s.depositedAmount > 0 then .error (.Revert "StreamAlreadyExists")
      else if depositAmount == 0 then .error (.Revert "DepositAmountZero")
      else if s.blockTimestamp == 0 then .error (.Revert "StartTimeZero")
      else if totalDuration == 0 then .error (.Revert "StartTimeNotLessThanEndTime")
      else if cliffDuration ≥ totalDuration then .error (.Revert "CliffTimeNotLessThanEndTime")
      else
        let start := s.blockTimestamp
        let cliff := if cliffDuration > 0 then start + cliffDuration else 0
        -- Verbatim `token.safeTransferFrom` (`SablierLockup.sol:549`): no balance-before/after check!
        .ok { s with depositedAmount := depositAmount, withdrawnAmount := 0, refundedAmount := 0,
                     actualPoolBal := s.actualPoolBal + deliveredAmount s.token depositAmount,
                     startTime := start, cliffTime := cliff, endTime := start + totalDuration,
                     cancelable := cancelable, canceled := false }
  | .withdraw amount =>
      if s.depositedAmount == 0 then .error (.Revert "NullStream")
      else if s.withdrawnAmount + s.refundedAmount ≥ s.depositedAmount then .error (.Revert "StreamDepleted")
      else if amount == 0 then .error (.Revert "WithdrawAmountZero")
      else if amount > withdrawableAmountOf s then .error (.Revert "Overdraw")
      else if s.actualPoolBal < amount then .error .InsufficientBalance
      else
        let newW := s.withdrawnAmount + amount
        .ok { s with withdrawnAmount := newW, actualPoolBal := s.actualPoolBal - amount,
                     cancelable := if decide (newW + s.refundedAmount ≥ s.depositedAmount) then false else s.cancelable }

/-- Raw cancel / renounce / time-progression subsystem (`SablierLockup.sol:194-216, 260-286, 597-672`). -/
def stepCancelTime (s : SablierWorld) (act : CancelTimeAction) : RuntimeResult SablierWorld :=
  match act with
  | .cancel =>
      if s.depositedAmount == 0 then .error (.Revert "NullStream")
      else if s.withdrawnAmount + s.refundedAmount ≥ s.depositedAmount then .error (.Revert "StreamDepleted")
      else if s.canceled then .error (.Revert "StreamCanceled")
      else if !s.cancelable then .error (.Revert "StreamNotCancelable")
      else
        let streamed := streamedAmountOf s
        if streamed ≥ s.depositedAmount then .error (.Revert "StreamSettled")
        else
          let senderAmount := s.depositedAmount - streamed
          if s.actualPoolBal < senderAmount then .error .InsufficientBalance
          else .ok { s with canceled := true, cancelable := false, refundedAmount := senderAmount,
                            actualPoolBal := s.actualPoolBal - senderAmount }
  | .renounce =>
      if s.depositedAmount == 0 then .error (.Revert "NullStream")
      else if s.withdrawnAmount + s.refundedAmount ≥ s.depositedAmount then .error (.Revert "StreamDepleted")
      else if s.canceled then .error (.Revert "StreamCanceled")
      else if streamedAmountOf s ≥ s.depositedAmount then .error (.Revert "StreamSettled")
      else if !s.cancelable then .error (.Revert "StreamNotCancelable")
      else .ok { s with cancelable := false }
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Global Sablier V2 stream conservation & solvency invariant under `isSafeErc20`. -/
def SablierGlobalInv (s : SablierWorld) : Prop :=
  isSafeErc20 s.token ∧ s.withdrawnAmount + s.refundedAmount ≤ s.depositedAmount ∧
  s.withdrawnAmount ≤ streamedAmountOf s ∧ s.actualPoolBal ≥ remainingStream s ∧
  (s.canceled = false → s.refundedAmount = 0) ∧ (s.canceled = true → s.cancelable = false)

private theorem linearStreamed_le_dep (dep start cliff stop ts : Nat) :
    linearStreamed dep start cliff stop ts ≤ dep := by
  unfold linearStreamed
  by_cases h1 : start > ts; · simp [h1]
  by_cases h2 : cliff > ts; · simp [h1, h2]
  by_cases h3 : stop ≤ ts; · simp [h1, h2, h3]
  simp only [h1, h2, h3, ↓reduceIte]
  by_cases hc : (cliff == 0) = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · by_cases h4 : (stop - start == 0) = true; · simp [h4]
    simp only [h4]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right dep (by omega))
  · by_cases h4 : (stop - cliff == 0) = true; · simp [h4]
    simp only [h4]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right dep (by omega))

theorem streamedAmountOf_le_deposited (s : SablierWorld) : streamedAmountOf s ≤ s.depositedAmount := by
  unfold streamedAmountOf; cases hc : s.canceled <;> simp [linearStreamed_le_dep]

private theorem linearStreamed_mono (dep start cliff stop t1 t2 : Nat) (hle : t1 ≤ t2) :
    linearStreamed dep start cliff stop t1 ≤ linearStreamed dep start cliff stop t2 := by
  by_cases h1 : start > t1; · simp [linearStreamed, h1]
  by_cases h2 : cliff > t1; · simp [linearStreamed, h1, h2]
  have h1' : ¬ start > t2 := by omega
  have h2' : ¬ cliff > t2 := by omega
  by_cases h3' : stop ≤ t2
  · simp only [linearStreamed, h1', h2', h3', ↓reduceIte]; exact linearStreamed_le_dep dep start cliff stop t1
  · have h3 : ¬ stop ≤ t1 := by omega
    simp only [linearStreamed, h1, h2, h3, h1', h2', h3', ↓reduceIte]
    by_cases hc : (cliff == 0) = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true]
    · by_cases h4 : (stop - start == 0) = true; · simp [h4]
      simp only [h4]; exact Nat.div_le_div_right (Nat.mul_le_mul_right dep (by omega))
    · by_cases h4 : (stop - cliff == 0) = true; · simp [h4]
      simp only [h4]; exact Nat.div_le_div_right (Nat.mul_le_mul_right dep (by omega))

theorem streamedAmountOf_mono_time (s : SablierWorld) (dt : Nat) :
    streamedAmountOf s ≤ streamedAmountOf { s with blockTimestamp := s.blockTimestamp + dt } := by
  unfold streamedAmountOf
  cases hc : s.canceled
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact linearStreamed_mono _ _ _ _ _ _ (by omega)
  · simp
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α}
    {v : α} (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepStream_preserves_inv (s : SablierWorld) (act : StreamAction) (s' : SablierWorld)
    (hInv : SablierGlobalInv s) (hStep : stepStream s act = .ok s') : SablierGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSum, hWLe, hBal, hNotC, hCImpl⟩
  cases act with
  | createWithDurations dep cliffDur totalDur canc =>
    simp only [stepStream] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    have hDel := safeErc20_exact_delivery s.token dep hSafe
    exact ⟨hSafe, by dsimp; omega, Nat.zero_le _, by dsimp [remainingStream]; rw [hDel]; omega,
           fun _ => rfl, (fun h => by cases h)⟩
  | withdraw amt =>
    simp only [stepStream] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNoOver, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩; injection hStep with hEq; subst hEq
    have hStrLe := streamedAmountOf_le_deposited s
    have hWNew : s.withdrawnAmount + amt ≤ streamedAmountOf s := by simp [withdrawableAmountOf] at hNoOver; omega
    have hSumNew : s.withdrawnAmount + amt + s.refundedAmount ≤ s.depositedAmount := by
      cases hc : s.canceled
      · have := hNotC hc; omega
      · have hStrC : streamedAmountOf s = s.depositedAmount - s.refundedAmount := by simp [streamedAmountOf, hc]
        omega
    refine ⟨hSafe, hSumNew, hWNew, by dsimp [remainingStream] at hBal ⊢; omega, hNotC, ?_⟩
    intro hC; dsimp; by_cases hd : decide (s.withdrawnAmount + amt + s.refundedAmount ≥ s.depositedAmount) = true
    · simp [hd]
    · simp [hd, hCImpl hC]

theorem stepCancelTime_preserves_inv (s : SablierWorld) (act : CancelTimeAction) (s' : SablierWorld)
    (hInv : SablierGlobalInv s) (hStep : stepCancelTime s act = .ok s') : SablierGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSum, hWLe, hBal, hNotC, hCImpl⟩
  cases act with
  | cancel =>
    simp only [stepCancelTime] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hNotCanc, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩
    injection hStep with hEq; subst hEq
    have hRef0 : s.refundedAmount = 0 := hNotC (by cases hc : s.canceled <;> simp_all)
    have hStrLe := streamedAmountOf_le_deposited s
    have hWPost : s.withdrawnAmount ≤ streamedAmountOf { s with canceled := true, cancelable := false, refundedAmount := s.depositedAmount - streamedAmountOf s, actualPoolBal := s.actualPoolBal - (s.depositedAmount - streamedAmountOf s) } := by
      change s.withdrawnAmount ≤ s.depositedAmount - (s.depositedAmount - streamedAmountOf s); omega
    exact ⟨hSafe, by dsimp; omega, hWPost, by dsimp [remainingStream] at hBal ⊢; omega,
           (fun h => by cases h), fun _ => rfl⟩
  | renounce =>
    simp only [stepCancelTime] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hSum, hWLe, hBal, hNotC, fun _ => rfl⟩
  | advanceTime dt =>
    simp only [stepCancelTime] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hSum, Nat.le_trans hWLe (streamedAmountOf_mono_time s dt), hBal, hNotC, hCImpl⟩

/-- **Theorem 1 (Stream Conservation & Solvency — Wrapper-Free 2-Way Composition)**:
    Under `isSafeErc20`, arbitrary interleavings of `stepStream` and `stepCancelTime` inductively
    preserve `withdrawnAmount + refundedAmount ≤ depositedAmount` and `actualPoolBal ≥ remainingStream`. -/
theorem sablier_solvency_inductive (init : SablierWorld → Prop)
    (hInit : ∀ s, init s → SablierGlobalInv s) :
    ∀ s, Reachable (compose2 init stepStream stepCancelTime) s →
      s.withdrawnAmount + s.refundedAmount ≤ s.depositedAmount ∧ s.actualPoolBal ≥ remainingStream s := by
  intro s hReach
  have hInv := compose2_inductive_invariant init SablierGlobalInv
    stepStream stepCancelTime hInit stepStream_preserves_inv stepCancelTime_preserves_inv s hReach
  exact ⟨hInv.2.1, hInv.2.2.2.1⟩

def specFotToken : TokenSpec := { tokenAddr := addr 0xF070, flags := { feeBps := 100 } }
def witnessFotInit : SablierWorld :=
  { depositedAmount := 0, withdrawnAmount := 0, refundedAmount := 0, actualPoolBal := 0
    startTime := 0, cliffTime := 0, endTime := 0, blockTimestamp := 1000
    cancelable := false, canceled := false, token := specFotToken }
def witnessCliffInit : SablierWorld := { witnessFotInit with token := specWeth }

/-- **Theorem 2 (Counterexample — Fee-on-Transfer Insolvency & Pre-Cliff Cancel Strip)**:
    1. 1% FoT token (`SablierLockup.sol:549`, no balance-before/after check): `actualPoolBal = 990 < remainingStream = 1000`,
       causing maturity `withdraw 1000` to revert with `.InsufficientBalance`.
    2. Pre-cliff `cancel` at `t = 1099 < cliffTime = 1100` (`SablierLockup.sol:597-649`, `LockupMath.sol:182-184`):
       refunds 100% (`1000`) to `sender`, leaving `withdrawableAmountOf = 0` for the recipient. -/
theorem counterexample_sablier_fot_and_cliff_cancel_seam :
    (∃ s1 s2,
      stepStream witnessFotInit (.createWithDurations 1000 0 100 false) = .ok s1 ∧
      s1.actualPoolBal < remainingStream s1 ∧
      stepCancelTime s1 (.advanceTime 100) = .ok s2 ∧
      withdrawableAmountOf s2 = 1000 ∧
      stepStream s2 (.withdraw 1000) = .error .InsufficientBalance) ∧
    (∃ c1 c2 c3,
      SablierGlobalInv witnessCliffInit ∧
      stepStream witnessCliffInit (.createWithDurations 1000 100 200 true) = .ok c1 ∧
      stepCancelTime c1 (.advanceTime 99) = .ok c2 ∧
      c2.blockTimestamp < c2.cliffTime ∧ streamedAmountOf c2 = 0 ∧
      stepCancelTime c2 .cancel = .ok c3 ∧
      c3.canceled = true ∧ c3.refundedAmount = 1000 ∧ withdrawableAmountOf c3 = 0) := by
  constructor
  · refine ⟨_, _, rfl, by decide, rfl, by decide, rfl⟩
  · refine ⟨_, _, _, ?_, rfl, rfl, by decide, by decide, rfl, rfl, rfl, by decide⟩
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, fun _ => rfl, (fun h => by cases h)⟩

end Evm.Protocols.SablierV2
