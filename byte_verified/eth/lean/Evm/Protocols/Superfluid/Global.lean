/-
  Evm/Protocols/Superfluid/Global.lean — Formal Verification of Superfluid (`ConstantFlowAgreementV1.sol`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next105/superfluid/packages/ethereum-contracts/contracts/`):
    - `agreements/ConstantFlowAgreementV1.sol` (lines 106-122, 225-392, 433-599, 982-1007, 1235-1435)
    - `superfluid/SuperfluidToken.sol`         (lines 35-38, 73-169, 316-377)
    - `superfluid/SuperToken.sol`              (lines 39-43, 651-670)

  Composes raw streaming actions (`stepFlow`) and permissionless liquidation (`stepLiquidate`)
  via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Superfluid

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

/-- Canonical SuperToken profile (`SuperToken.sol:39-43, 657-669`):
    UUPS upgradeable proxy, ERC-777/SuperApp callbacks, and real-time streaming `balanceOf`. -/
def specSuperToken : TokenSpec :=
  { tokenAddr := addr 0x50FE, flags := { isRebasing := true, hasCallbackHook := true, isUpgradeable := true } }

/-- Global Superfluid CFAv1 + SuperToken state (`ConstantFlowAgreementV1.sol:75-80`,
    `SuperfluidToken.sol:35-38`). Settled balances are signed `Int` (`int256`). -/
structure SuperfluidWorld where
  senderBal         : Int
  receiverBal       : Int
  depositBuffer     : Nat
  flowRate          : Nat
  lastUpdated       : Nat
  blockTimestamp    : Nat
  activeFlow        : Bool
  liquidatorBal     : Int
  rewardAccountBal  : Int
  totalSupply       : Int
  liquidationPeriod : Nat
  minimumDeposit    : Nat
  token             : TokenSpec

/-! ### Verbatim Superfluid Real-Time Accounting (`ConstantFlowAgreementV1.sol:106-122`, `SuperfluidToken.sol:73-106`) -/

def elapsed (s : SuperfluidWorld) : Nat := s.blockTimestamp - s.lastUpdated

/-- Dynamic streamed balance accumulated since `lastUpdated` (`ConstantFlowAgreementV1.sol:118, 994`). -/
def streamedAmount (s : SuperfluidWorld) : Nat :=
  if s.activeFlow then elapsed s * s.flowRate else 0

/-- `SuperfluidToken.realtimeBalanceOf(sender, blockTimestamp)` (`SuperfluidToken.sol:83-105`). -/
def senderRealtimeBalance (s : SuperfluidWorld) : Int :=
  s.senderBal - Int.ofNat (streamedAmount s) - Int.ofNat s.depositBuffer

/-- `SuperfluidToken.realtimeBalanceOf(receiver, blockTimestamp)` (`SuperfluidToken.sol:83-105`). -/
def receiverRealtimeBalance (s : SuperfluidWorld) : Int :=
  s.receiverBal + Int.ofNat (streamedAmount s)

/-- `ConstantFlowAgreementV1.getNetFlow` (`ConstantFlowAgreementV1.sol:383-392`). -/
def getNetFlowSender (s : SuperfluidWorld) : Int := if s.activeFlow then -(Int.ofNat s.flowRate) else 0
def getNetFlowReceiver (s : SuperfluidWorld) : Int := if s.activeFlow then Int.ofNat s.flowRate else 0

/-- `ConstantFlowAgreementV1._getDepositRequiredForFlowRatePure` (`:145-158, 1273-1291`). -/
def calcDeposit (flowRate liquidationPeriod minimumDeposit : Nat) : Nat :=
  if flowRate == 0 then 0 else max minimumDeposit (flowRate * liquidationPeriod)

def totalSettledSupply (s : SuperfluidWorld) : Int :=
  s.senderBal + s.receiverBal + s.liquidatorBal + s.rewardAccountBal

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive FlowAction where
  | advanceTime (dt : Nat)
  | createFlow (rate : Nat)
  | updateFlow (newRate : Nat)
  | deleteFlowByParty
  deriving DecidableEq, Repr

inductive LiquidateAction where
  | deleteFlowLiquidate
  deriving DecidableEq, Repr

/-- Raw streaming transitions (`ConstantFlowAgreementV1.sol:225-303, 433-599, 1235-1363`). -/
def stepFlow (s : SuperfluidWorld) (act : FlowAction) : RuntimeResult SuperfluidWorld :=
  match act with
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }
  | .createFlow rate => -- `ConstantFlowAgreementV1.sol:225-248, 433-458`
      if s.activeFlow then .error (.Revert "CFA_FLOW_ALREADY_EXISTS")
      else if rate == 0 then .error (.Revert "CFA_INVALID_FLOW_RATE")
      else
        let reqDep := calcDeposit rate s.liquidationPeriod s.minimumDeposit
        if s.senderBal - Int.ofNat reqDep < 0 then .error (.Revert "CFA_INSUFFICIENT_BALANCE")
        else .ok { s with flowRate := rate, depositBuffer := reqDep, lastUpdated := s.blockTimestamp, activeFlow := true }
  | .updateFlow newRate => -- `ConstantFlowAgreementV1.sol:251-279, 460-486`
      if !s.activeFlow then .error (.Revert "CFA_FLOW_DOES_NOT_EXIST")
      else if newRate == 0 then .error (.Revert "CFA_INVALID_FLOW_RATE")
      else
        let streamed := streamedAmount s
        let newSenderBal := s.senderBal - Int.ofNat streamed
        let newReceiverBal := s.receiverBal + Int.ofNat streamed
        let reqDep := calcDeposit newRate s.liquidationPeriod s.minimumDeposit
        if newSenderBal - Int.ofNat reqDep < 0 then .error (.Revert "CFA_INSUFFICIENT_BALANCE")
        else .ok { s with
          senderBal := newSenderBal, receiverBal := newReceiverBal
          flowRate := newRate, depositBuffer := reqDep, lastUpdated := s.blockTimestamp }
  | .deleteFlowByParty => -- `ConstantFlowAgreementV1.sol:282-303, 488-599` (solvent close)
      if !s.activeFlow then .error (.Revert "CFA_FLOW_DOES_NOT_EXIST")
      else if senderRealtimeBalance s < 0 then .error (.Revert "CFA_CRITICAL_USE_LIQUIDATE")
      else
        let streamed := streamedAmount s
        .ok { s with
          senderBal := s.senderBal - Int.ofNat streamed, receiverBal := s.receiverBal + Int.ofNat streamed
          flowRate := 0, depositBuffer := 0, lastUpdated := s.blockTimestamp, activeFlow := false }

/-- Raw permissionless liquidation (`ConstantFlowAgreementV1.sol:513-536, 1365-1435`,
    `SuperfluidToken.sol:327-377`): Critical/Pleb (`totalRewardLeft ≥ 0`) and Insolvent/Pirate bailout. -/
def stepLiquidate (s : SuperfluidWorld) (act : LiquidateAction) : RuntimeResult SuperfluidWorld :=
  match act with
  | .deleteFlowLiquidate =>
      if !s.activeFlow then .error (.Revert "CFA_FLOW_DOES_NOT_EXIST")
      else
        let avail := senderRealtimeBalance s
        if avail ≥ 0 then .error (.Revert "CFA_NON_CRITICAL_SENDER")
        else
          let streamed := streamedAmount s
          let totalRewardLeft := avail + Int.ofNat s.depositBuffer
          if totalRewardLeft ≥ 0 then
            .ok { s with -- Critical / Pleb (`ConstantFlowAgreementV1.sol:1402-1419`)
              senderBal := s.senderBal - Int.ofNat streamed - totalRewardLeft
              receiverBal := s.receiverBal + Int.ofNat streamed
              liquidatorBal := s.liquidatorBal + totalRewardLeft
              flowRate := 0, depositBuffer := 0, lastUpdated := s.blockTimestamp, activeFlow := false }
          else
            let reward := Int.ofNat s.depositBuffer
            let targetDelta := -totalRewardLeft
            .ok { s with -- Insolvent / Pirate bailout (`ConstantFlowAgreementV1.sol:1420-1434`)
              senderBal := s.senderBal - Int.ofNat streamed + targetDelta
              receiverBal := s.receiverBal + Int.ofNat streamed
              liquidatorBal := s.liquidatorBal + reward
              rewardAccountBal := s.rewardAccountBal - (reward + targetDelta)
              flowRate := 0, depositBuffer := 0, lastUpdated := s.blockTimestamp, activeFlow := false }

/-! ### Global Invariant & Wrapper-Free Composition -/

def SuperfluidGlobalInv (s : SuperfluidWorld) : Prop :=
  totalSettledSupply s = s.totalSupply ∧
  s.lastUpdated ≤ s.blockTimestamp ∧
  (s.activeFlow = false → s.flowRate = 0 ∧ s.depositBuffer = 0) ∧
  (s.activeFlow = true → s.flowRate > 0) ∧
  s.liquidationPeriod > 0

def superfluidSystem (init : SuperfluidWorld → Prop) :
    EvmSystem SuperfluidWorld (Action2 FlowAction LiquidateAction) :=
  compose2 init stepFlow stepLiquidate

theorem stepFlow_preserves_inv (s : SuperfluidWorld) (act : FlowAction) (s' : SuperfluidWorld)
    (hInv : SuperfluidGlobalInv s) (hStep : stepFlow s act = .ok s') : SuperfluidGlobalInv s' := by
  rcases hInv with ⟨hSup, hTime, hInact, hAct, hPer⟩
  cases act with
  | advanceTime dt =>
      simp only [stepFlow] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSup, by dsimp; omega, hInact, hAct, hPer⟩
  | createFlow rate =>
      simp only [stepFlow] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hRate, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hPos : rate > 0 := by cases rate with | zero => simp at hRate | succ n => omega
      exact ⟨hSup, Nat.le_refl _, fun h => by simp at h, fun _ => hPos, hPer⟩
  | updateFlow newRate =>
      simp only [stepFlow] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hRate, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hPos : newRate > 0 := by cases newRate with | zero => simp at hRate | succ n => omega
      refine ⟨?_, Nat.le_refl _, fun h => by simp_all, fun _ => hPos, hPer⟩
      unfold totalSettledSupply at hSup ⊢; dsimp; omega
  | deleteFlowByParty =>
      simp only [stepFlow] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      refine ⟨?_, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, hPer⟩
      unfold totalSettledSupply at hSup ⊢; dsimp; omega

theorem stepLiquidate_preserves_inv (s : SuperfluidWorld) (act : LiquidateAction) (s' : SuperfluidWorld)
    (hInv : SuperfluidGlobalInv s) (hStep : stepLiquidate s act = .ok s') : SuperfluidGlobalInv s' := by
  rcases hInv with ⟨hSup, _, _, _, hPer⟩
  cases act with
  | deleteFlowLiquidate =>
      simp only [stepLiquidate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hRem : senderRealtimeBalance s + Int.ofNat s.depositBuffer ≥ 0
      · simp only [hRem, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        refine ⟨?_, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, hPer⟩
        unfold totalSettledSupply at hSup ⊢; dsimp; omega
      · simp only [hRem, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        refine ⟨?_, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, hPer⟩
        unfold totalSettledSupply at hSup ⊢; dsimp; omega

/-- **Stream Conservation & Solvency Theorem**:
    `totalSettledSupply s = s.totalSupply` (plus monotonic timestamps & flow-rate invariants)
    holds inductively across all interleavings of `stepFlow` and `stepLiquidate`. -/
theorem superfluid_solvency_inductive (init : SuperfluidWorld → Prop)
    (hInit : ∀ s, init s → SuperfluidGlobalInv s) :
    ∀ s, Reachable (superfluidSystem init) s → SuperfluidGlobalInv s :=
  compose2_inductive_invariant init SuperfluidGlobalInv stepFlow stepLiquidate
    hInit stepFlow_preserves_inv stepLiquidate_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Critical Solvency & Permissionless Liquidation Seam) -/

def witnessSuperfluidState : SuperfluidWorld := {
  senderBal := 20000, receiverBal := 0, depositBuffer := 14400, flowRate := 1
  lastUpdated := 1000, blockTimestamp := 1000, activeFlow := true
  liquidatorBal := 0, rewardAccountBal := 100000, totalSupply := 120000
  liquidationPeriod := 14400, minimumDeposit := 0, token := specSuperToken }

theorem witnessSuperfluidState_valid : SuperfluidGlobalInv witnessSuperfluidState :=
  ⟨by decide, by decide, fun h => by simp [witnessSuperfluidState] at h, fun _ => by decide, by decide⟩

/-- **Counterexample — Critical Solvency & Permissionless Deposit-Buffer Seizure Seam**
    (`ConstantFlowAgreementV1.sol:513-536, 1386-1419`, `SuperfluidToken.sol:73-106, 346-353`):
    1. At `t = 1000`, `senderRealtimeBalance = 20000 - 0 - 14400 = 5600 ≥ 0` (solvent).
    2. Purely from `advanceTime 6000` (no sender tx), `senderRealtimeBalance` drops to `-400 < 0`.
    3. Permissionless `deleteFlowLiquidate` terminates the stream, settles `6000` to receiver,
       seizes `14000` of `depositBuffer` into `liquidatorBal`, and zeroes `senderBal`. -/
theorem counterexample_superfluid_critical_solvency_liquidation_seam :
    ∃ s1 s2,
      senderRealtimeBalance witnessSuperfluidState ≥ 0 ∧
      stepFlow witnessSuperfluidState (.advanceTime 6000) = .ok s1 ∧
      senderRealtimeBalance s1 < 0 ∧
      stepLiquidate s1 .deleteFlowLiquidate = .ok s2 ∧
      SuperfluidGlobalInv s2 ∧
      s2.activeFlow = false ∧
      s2.depositBuffer = 0 ∧
      s2.senderBal = 0 ∧
      s2.liquidatorBal > witnessSuperfluidState.liquidatorBal := by
  let s1 : SuperfluidWorld := { witnessSuperfluidState with blockTimestamp := 7000 }
  let s2 : SuperfluidWorld := { s1 with
    senderBal := 0, receiverBal := 6000, liquidatorBal := 14000
    flowRate := 0, depositBuffer := 0, lastUpdated := 7000, activeFlow := false }
  refine ⟨s1, s2, by decide, rfl, by decide, ?_, ?_, rfl, rfl, rfl, by decide⟩
  · have hA : senderRealtimeBalance s1 = -400 := by decide
    have hS : streamedAmount s1 = 6000 := by decide
    have h1 : ¬((-400 : Int) ≥ 0) := by decide
    have h2 : (-400 : Int) + Int.ofNat 14400 ≥ 0 := by decide
    simp only [stepLiquidate, hA, hS]
    dsimp only [s1, witnessSuperfluidState]
    simp only [Bool.not_true, Bool.false_eq_true, h1, h2, ↓reduceIte]
    have hB1 : (20000 : Int) - Int.ofNat 6000 - ((-400 : Int) + Int.ofNat 14400) = 0 := by decide
    have hB2 : (0 : Int) + Int.ofNat 6000 = 6000 := by decide
    have hB3 : (0 : Int) + ((-400 : Int) + Int.ofNat 14400) = 14000 := by decide
    rw [hB1, hB2, hB3]; rfl
  · exact ⟨by decide, by decide, fun _ => ⟨rfl, rfl⟩, fun h => by simp [s2] at h, by decide⟩

end Evm.Protocols.Superfluid
