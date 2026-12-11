/-
  Solana/Protocols/SaberStableSwap/Shared.lean — Saber StableSwap State, Math & Transitions
  Target: `SSwpkEEcbUqx4vtoEByFjSkhKdCT862DNVb52nZg1UZ`
    - `stable-swap-client/src/{state.rs, fees.rs, error.rs, instruction.rs}`
    - `stable-swap-math/src/{math.rs, pool_converter.rs, curve.rs, bn.rs}`
    - `stable-swap-program/program/src/processor/{swap.rs, admin.rs, checks.rs, token.rs}`
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.SaberStableSwap

open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

inductive SaberError where
  | isPaused | invalidInput | incorrectSwapAccount | invalidTokenProgram
  | emptyPool | exceededSlippage | calculationFailure | unauthorized
  | noActiveTransfer | activeTransfer | adminDeadlineExceeded | insufficientBalance
  deriving DecidableEq, Repr

/-- Exact `Fees` struct (`stable-swap-client/src/fees.rs:13-30`). -/
structure Fees where
  adminTradeFeeNum : Nat
  adminTradeFeeDen : Nat
  adminWithdrawFeeNum : Nat
  adminWithdrawFeeDen : Nat
  tradeFeeNum : Nat
  tradeFeeDen : Nat
  withdrawFeeNum : Nat
  withdrawFeeDen : Nat
  deriving DecidableEq, Repr

/-- Exact `mul_div` (`stable-swap-math/src/math.rs:13-22`): returns `none` iff `c == 0`. -/
def mulDiv (a b c : Nat) : Option Nat := if c = 0 then none else some ((a * b) / c)
def Fees.tradeFee (f : Fees) (amt : Nat) : Option Nat := mulDiv amt f.tradeFeeNum f.tradeFeeDen
def Fees.adminTradeFee (f : Fees) (amt : Nat) : Option Nat := mulDiv amt f.adminTradeFeeNum f.adminTradeFeeDen
def Fees.withdrawFee (f : Fees) (amt : Nat) : Option Nat := mulDiv amt f.withdrawFeeNum f.withdrawFeeDen
def Fees.adminWithdrawFee (f : Fees) (amt : Nat) : Option Nat := mulDiv amt f.adminWithdrawFeeNum f.adminWithdrawFeeDen

/-- Exact `normalized_trade_fee` (`stable-swap-math/src/math.rs:90-105`). -/
def Fees.normalizedTradeFee (f : Fees) (nCoins amt : Nat) : Option Nat :=
  if nCoins ≤ 1 then none
  else match mulDiv f.tradeFeeNum nCoins ((nCoins - 1) * 4) with
    | none => none | some adj => mulDiv amt adj f.tradeFeeDen

def ValidFees (f : Fees) : Prop :=
  0 < f.adminTradeFeeDen ∧ f.adminTradeFeeNum ≤ f.adminTradeFeeDen ∧
  0 < f.adminWithdrawFeeDen ∧ f.adminWithdrawFeeNum ≤ f.adminWithdrawFeeDen ∧
  0 < f.tradeFeeDen ∧ f.tradeFeeNum ≤ f.tradeFeeDen ∧
  0 < f.withdrawFeeDen ∧ f.withdrawFeeNum ≤ f.withdrawFeeDen

/-- Exact `PoolTokenConverter::token_a_rate` (`pool_converter.rs:21-30`): `adminFee` NOT bounded by `fee`! -/
def tokenRate (supply reserve poolTokens : Nat) (f : Fees) : Option (Nat × Nat × Nat) :=
  if supply = 0 then none
  else
    let gross := (poolTokens * reserve) / supply
    match f.withdrawFee gross with
    | none => none
    | some fee => match f.adminWithdrawFee fee with
      | none => none
      | some adminFee => if gross < fee then none else some (gross - fee, fee, adminFee)

/-- Protocol state modeling `SwapInfo` (`state.rs:14-54`) + SPL Token vault/user balances. -/
structure SaberState where
  isPaused : Bool
  adminKey : Pubkey
  futureAdminKey : Pubkey
  futureAdminDeadline : Nat
  vaultA : Pubkey
  vaultB : Pubkey
  reserveA : Nat
  reserveB : Nat
  lpSupply : Nat
  otherLp : Nat
  adminFeeBalA : Nat
  adminFeeBalB : Nat
  userBalA : Pubkey → Nat
  userBalB : Pubkey → Nat
  userLp : Pubkey → Nat
  fees : Fees
  tokenProgramId : Pubkey
  currentTs : Nat

def updateFn (f : Pubkey → Nat) (k : Pubkey) (v : Nat) : Pubkey → Nat :=
  fun x => if x = k then v else f x

structure SwapArgs where
  user : Pubkey
  aToB : Bool
  amountIn : Nat
  minAmountOut : Nat
  curveDy : Nat
  hCurveLeIn : curveDy ≤ amountIn

structure DepositArgs where
  user : Pubkey
  amountA : Nat
  amountB : Nat
  minMintAmount : Nat
  mintLp : Nat

structure WithdrawArgs where
  user : Pubkey
  poolTokenAmount : Nat
  minA : Nat
  minB : Nat

structure WithdrawOneArgs where
  user : Pubkey
  withdrawA : Bool
  poolTokenAmount : Nat
  minAmount : Nat
  curveDy : Nat
  curveDyFee : Nat

inductive SaberAction where
  | swap (a : SwapArgs) | deposit (a : DepositArgs)
  | withdraw (a : WithdrawArgs) | withdrawOne (a : WithdrawOneArgs)
  | pause (caller : Pubkey) | unpause (caller : Pubkey)
  | setNewFees (caller : Pubkey) (newFees : Fees)
  | commitNewAdmin (caller : Pubkey) (newAdmin : Pubkey)
  | applyNewAdmin (caller : Pubkey)

/-! ### Verbatim Instruction Transitions (`processor/swap.rs` & `processor/admin.rs`) -/

def applySwap (s : SaberState) (u : Pubkey) (aToB : Bool) (amtIn out adm : Nat) : SaberState :=
  if aToB then
    { s with
      reserveA := s.reserveA + amtIn, reserveB := s.reserveB - out - adm,
      adminFeeBalB := s.adminFeeBalB + adm,
      userBalA := updateFn s.userBalA u (s.userBalA u - amtIn),
      userBalB := updateFn s.userBalB u (s.userBalB u + out) }
  else
    { s with
      reserveB := s.reserveB + amtIn, reserveA := s.reserveA - out - adm,
      adminFeeBalA := s.adminFeeBalA + adm,
      userBalB := updateFn s.userBalB u (s.userBalB u - amtIn),
      userBalA := updateFn s.userBalA u (s.userBalA u + out) }

/-- `process_swap` (`swap.rs:284-416`, `curve.rs:369-398`). -/
def stepSwap (s : SaberState) (a : SwapArgs) : Except SaberError SaberState :=
  if a.amountIn = 0 then .ok s
  else if s.isPaused then .error .isPaused
  else if s.tokenProgramId ≠ SPL_TOKEN_PROGRAM_ID then .error .invalidTokenProgram
  else
    let userSrc := if a.aToB then s.userBalA a.user else s.userBalB a.user
    let resDst := if a.aToB then s.reserveB else s.reserveA
    if userSrc < a.amountIn then .error .insufficientBalance
    else if resDst < a.curveDy then .error .calculationFailure
    else match s.fees.tradeFee a.curveDy with
      | none => .error .calculationFailure
      | some dyFee => match s.fees.adminTradeFee dyFee with
        | none => .error .calculationFailure
        | some adminFee =>
          if a.curveDy < dyFee then .error .calculationFailure
          else if a.curveDy - dyFee < a.minAmountOut then .error .exceededSlippage
          else if resDst < (a.curveDy - dyFee) + adminFee then .error .calculationFailure
          else .ok (applySwap s a.user a.aToB a.amountIn (a.curveDy - dyFee) adminFee)

/-- `process_deposit` (`swap.rs:419-525`, `curve.rs:226-268`). -/
def stepDeposit (attacker : Pubkey) (s : SaberState) (a : DepositArgs) : Except SaberError SaberState :=
  if a.amountA = 0 ∧ a.amountB = 0 then .ok s
  else if s.isPaused then .error .isPaused
  else if s.tokenProgramId ≠ SPL_TOKEN_PROGRAM_ID then .error .invalidTokenProgram
  else if s.lpSupply = 0 then .error .calculationFailure
  else if s.userBalA a.user < a.amountA ∨ s.userBalB a.user < a.amountB then .error .insufficientBalance
  else if a.mintLp < a.minMintAmount then .error .exceededSlippage
  else if a.mintLp * (s.reserveA + s.reserveB) > (a.amountA + a.amountB) * s.lpSupply then .error .calculationFailure
  else if a.mintLp > a.amountA + a.amountB then .error .calculationFailure
  else .ok
    { s with
      reserveA := s.reserveA + a.amountA, reserveB := s.reserveB + a.amountB,
      lpSupply := s.lpSupply + a.mintLp,
      otherLp := if a.user = attacker then s.otherLp else s.otherLp + a.mintLp,
      userBalA := updateFn s.userBalA a.user (s.userBalA a.user - a.amountA),
      userBalB := updateFn s.userBalB a.user (s.userBalB a.user - a.amountB),
      userLp := updateFn s.userLp a.user (s.userLp a.user + a.mintLp) }

/-- `process_withdraw` (`swap.rs:566-678`): intentionally omits `isPaused` check! -/
def stepWithdraw (attacker : Pubkey) (s : SaberState) (a : WithdrawArgs) : Except SaberError SaberState :=
  if a.poolTokenAmount = 0 then .ok s
  else if s.tokenProgramId ≠ SPL_TOKEN_PROGRAM_ID then .error .invalidTokenProgram
  else if s.lpSupply = 0 then .error .emptyPool
  else if s.userLp a.user < a.poolTokenAmount then .error .insufficientBalance
  else if a.user ≠ attacker ∧ s.otherLp < a.poolTokenAmount then .error .insufficientBalance
  else match tokenRate s.lpSupply s.reserveA a.poolTokenAmount s.fees,
             tokenRate s.lpSupply s.reserveB a.poolTokenAmount s.fees with
    | some (aAmt, _, aAdmin), some (bAmt, _, bAdmin) =>
      if aAmt < a.minA ∨ bAmt < a.minB then .error .exceededSlippage
      else if s.reserveA < aAmt + aAdmin ∨ s.reserveB < bAmt + bAdmin then .error .insufficientBalance
      else .ok
        { s with
          reserveA := s.reserveA - aAmt - aAdmin, reserveB := s.reserveB - bAmt - bAdmin,
          lpSupply := s.lpSupply - a.poolTokenAmount,
          otherLp := if a.user = attacker then s.otherLp else s.otherLp - a.poolTokenAmount,
          adminFeeBalA := s.adminFeeBalA + aAdmin, adminFeeBalB := s.adminFeeBalB + bAdmin,
          userBalA := updateFn s.userBalA a.user (s.userBalA a.user + aAmt),
          userBalB := updateFn s.userBalB a.user (s.userBalB a.user + bAmt),
          userLp := updateFn s.userLp a.user (s.userLp a.user - a.poolTokenAmount) }
    | _, _ => .error .calculationFailure

def applyWithdrawOne (attacker : Pubkey) (s : SaberState) (a : WithdrawOneArgs)
    (tokenAmt adminFee : Nat) : SaberState :=
  if a.withdrawA then
    { s with
      reserveA := s.reserveA - tokenAmt - adminFee, lpSupply := s.lpSupply - a.poolTokenAmount,
      otherLp := if a.user = attacker then s.otherLp else s.otherLp - a.poolTokenAmount,
      adminFeeBalA := s.adminFeeBalA + adminFee,
      userBalA := updateFn s.userBalA a.user (s.userBalA a.user + tokenAmt),
      userLp := updateFn s.userLp a.user (s.userLp a.user - a.poolTokenAmount) }
  else
    { s with
      reserveB := s.reserveB - tokenAmt - adminFee, lpSupply := s.lpSupply - a.poolTokenAmount,
      otherLp := if a.user = attacker then s.otherLp else s.otherLp - a.poolTokenAmount,
      adminFeeBalB := s.adminFeeBalB + adminFee,
      userBalB := updateFn s.userBalB a.user (s.userBalB a.user + tokenAmt),
      userLp := updateFn s.userLp a.user (s.userLp a.user - a.poolTokenAmount) }

/-- `process_withdraw_one` (`swap.rs:681-838`, `curve.rs:325-366`). -/
def stepWithdrawOne (attacker : Pubkey) (s : SaberState) (a : WithdrawOneArgs) : Except SaberError SaberState :=
  if a.poolTokenAmount = 0 then .ok s
  else if s.isPaused then .error .isPaused
  else if s.tokenProgramId ≠ SPL_TOKEN_PROGRAM_ID then .error .invalidTokenProgram
  else if s.lpSupply = 0 then .error .emptyPool
  else if s.userLp a.user < a.poolTokenAmount then .error .insufficientBalance
  else if a.user ≠ attacker ∧ s.otherLp < a.poolTokenAmount then .error .insufficientBalance
  else if (a.curveDy + a.curveDyFee) * s.lpSupply > a.poolTokenAmount * (s.reserveA + s.reserveB) then
    .error .calculationFailure
  else match s.fees.withdrawFee a.curveDy, s.fees.adminTradeFee a.curveDyFee with
    | some wFee, some aTradeFee =>
      if a.curveDy < wFee then .error .calculationFailure
      else if a.curveDy - wFee < a.minAmount then .error .exceededSlippage
      else match s.fees.adminWithdrawFee wFee with
        | none => .error .calculationFailure
        | some aWithdrawFee =>
          let resBase := if a.withdrawA then s.reserveA else s.reserveB
          if resBase < (a.curveDy - wFee) + (aTradeFee + aWithdrawFee) then .error .insufficientBalance
          else .ok (applyWithdrawOne attacker s a (a.curveDy - wFee) (aTradeFee + aWithdrawFee))
    | _, _ => .error .calculationFailure

/-- `set_new_fees` (`admin.rs:256-261`): ZERO validation on `newFees`! -/
def stepSetNewFeesRaw (s : SaberState) (caller : Pubkey) (newFees : Fees) : Except SaberError SaberState :=
  if caller ≠ s.adminKey then .error .unauthorized else .ok { s with fees := newFees }

def stepCommitNewAdmin (s : SaberState) (caller newAdmin : Pubkey) : Except SaberError SaberState :=
  if caller ≠ s.adminKey then .error .unauthorized
  else if s.currentTs < s.futureAdminDeadline then .error .activeTransfer
  else .ok { s with futureAdminKey := newAdmin, futureAdminDeadline := s.currentTs + 259200 }

/-- `apply_new_admin` (`admin.rs:34, 213-228`): checks `caller == s.adminKey` (OLD admin!). -/
def stepApplyNewAdmin (s : SaberState) (caller : Pubkey) : Except SaberError SaberState :=
  if caller ≠ s.adminKey then .error .unauthorized
  else if s.futureAdminDeadline = 0 then .error .noActiveTransfer
  else if s.currentTs > s.futureAdminDeadline then .error .adminDeadlineExceeded
  else .ok { s with adminKey := s.futureAdminKey, futureAdminKey := 0, futureAdminDeadline := 0 }

def toRuntimeResult (r : Except SaberError SaberState) : RuntimeResult SaberState :=
  match r with | .ok s => .ok s | .error _ => .error (.ProgramError 0)

def stepSaberRaw (attacker : Pubkey) (s : SaberState) (act : SaberAction) : RuntimeResult SaberState :=
  toRuntimeResult <| match act with
    | .swap a => stepSwap s a | .deposit a => stepDeposit attacker s a
    | .withdraw a => stepWithdraw attacker s a | .withdrawOne a => stepWithdrawOne attacker s a
    | .pause c => if c ≠ s.adminKey then .error .unauthorized else .ok { s with isPaused := true }
    | .unpause c => if c ≠ s.adminKey then .error .unauthorized else .ok { s with isPaused := false }
    | .setNewFees c nf => stepSetNewFeesRaw s c nf
    | .commitNewAdmin c na => stepCommitNewAdmin s c na | .applyNewAdmin c => stepApplyNewAdmin s c

def stepSaberValid (attacker : Pubkey) (s : SaberState) (act : SaberAction) : RuntimeResult SaberState :=
  match act with | .setNewFees _ _ => .error (.ProgramError 0) | _ => stepSaberRaw attacker s act

/-! ### Exact Integer-Arithmetic Lemmas -/

theorem ite_err_ok {α ε : Type} {c : Prop} [Decidable c] {e : ε} {k : Except ε α} {v : α}
    (h : (if c then Except.error e else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem mulDiv_le {a b c : Nat} (hc : 0 < c) (hbc : b ≤ c) : (a * b) / c ≤ a := by
  have h1 := Nat.div_le_div_right (c := c) (Nat.mul_le_mul_left a hbc)
  rwa [Nat.mul_div_cancel a hc] at h1

theorem div_le_div_of_mul_le {x y b s : Nat} (hb : 0 < b) (hs : 0 < s) (h : x * s ≤ y * b) : x / b ≤ y / s := by
  have h2 := Nat.le_trans (Nat.mul_le_mul_right s (Nat.div_mul_le_self x b)) h
  have h3 : (x / b) * s * b ≤ y * b := by rwa [Nat.mul_right_comm] at h2
  exact (Nat.le_div_iff_mul_le hs).mpr (Nat.le_of_mul_le_mul_right h3 hb)

theorem lp_claim_add_le {L R dR S : Nat} (hS : 0 < S) (hL : L ≤ S) : (L * (R + dR)) / S ≤ (L * R) / S + dR := by
  rw [show (L * R) / S + dR = (L * R + dR * S) / S from by rw [Nat.add_mul_div_right _ _ hS]]
  apply Nat.div_le_div_right; rw [Nat.mul_add, Nat.mul_comm dR S]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right dR hL) _

theorem lp_claim_deposit_le {L m R D S : Nat} (hS : 0 < S) (hL : L ≤ S) (hm : m * R ≤ D * S) :
    ((L + m) * (R + D)) / (S + m) ≤ (L * R) / S + D := by
  rw [show (L * R) / S + D = (L * R + D * S) / S from by rw [Nat.add_mul_div_right _ _ hS]]
  apply div_le_div_of_mul_le (by omega) hS
  have hSL := Nat.mul_le_mul_left (S - L) hm
  have hM1 : L * (m * R) + (S - L) * (m * R) = S * (m * R) := by rw [← Nat.add_mul, Nat.add_sub_of_le hL]
  have hM2 : L * (D * S) + (S - L) * (D * S) = S * (D * S) := by rw [← Nat.add_mul, Nat.add_sub_of_le hL]
  have h1 : (L + m) * (R + D) * S = L * R * S + L * D * S + m * R * S + m * D * S := by simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  have h2 : (L * R + D * S) * (S + m) = L * R * S + L * R * m + D * S * S + D * S * m := by simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  have hA : S * (m * R) = m * R * S := Nat.mul_comm _ _
  have hB : L * (m * R) = L * R * m := by rw [Nat.mul_comm m R, ← Nat.mul_assoc]
  have hC : S * (D * S) = D * S * S := Nat.mul_comm _ _
  have hD : L * (D * S) = L * D * S := (Nat.mul_assoc _ _ _).symm
  have hE : m * D * S = D * S * m := by rw [Nat.mul_comm m D, Nat.mul_assoc, Nat.mul_comm m S, ← Nat.mul_assoc]
  omega

theorem lp_claim_withdraw_le {L pt R R' W S : Nat}
    (hS : 0 < S) (hL : L ≤ S) (hptL : pt ≤ L) (hR' : R' ≤ R - W) (hW : W * S ≤ pt * R) :
    W + (if S - pt = 0 then 0 else ((L - pt) * R') / (S - pt)) ≤ (L * R) / S := by
  by_cases h0 : S - pt = 0
  · simp [h0]; exact (Nat.le_div_iff_mul_le hS).mpr (Nat.le_trans hW (Nat.mul_le_mul_right R hptL))
  · simp [h0]; have hSp : 0 < S - pt := Nat.pos_of_ne_zero h0
    apply Nat.le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hR')) _)
    rw [show W + ((L - pt) * (R - W)) / (S - pt) = ((L - pt) * (R - W) + W * (S - pt)) / (S - pt) from by
      rw [Nat.add_mul_div_right _ _ hSp, Nat.add_comm]]
    apply div_le_div_of_mul_le hSp hS
    have hptS : pt ≤ S := Nat.le_trans hptL hL
    have hWleR : W ≤ R := by
      have h1 := Nat.le_trans hW (Nat.mul_le_mul_right R hptS)
      rw [Nat.mul_comm S R] at h1; exact Nat.le_of_mul_le_mul_right h1 hS
    have hSL := Nat.mul_le_mul_left (S - L) hW
    have hM1 : (L - pt) * (R - W) + (L - pt) * W = (L - pt) * R := by rw [← Nat.mul_add, Nat.sub_add_cancel hWleR]
    have hM2 : (L - pt) * W + W * (S - L) = W * (S - pt) := by rw [Nat.mul_comm (L - pt) W, ← Nat.mul_add]; congr 1; omega
    rw [show (L - pt) * (R - W) + W * (S - pt) = (L - pt) * R + W * (S - L) by omega, Nat.add_mul]
    have hP1 : (L - pt) * R * S + pt * R * S = L * R * S := by rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hptL]
    have hP2 : L * R * (S - pt) + L * R * pt = L * R * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hptS]
    have hP3 : L * R * pt + (S - L) * (pt * R) = pt * R * S := by
      rw [show L * R * pt = L * (pt * R) from by rw [Nat.mul_assoc, Nat.mul_comm R pt],
        ← Nat.add_mul, Nat.add_sub_of_le hL, Nat.mul_comm]
    have hW2 : W * (S - L) * S = (S - L) * (W * S) := by rw [Nat.mul_comm W (S - L), Nat.mul_assoc]
    omega

theorem backing_after_withdraw {S pt R D : Nat}
    (hS : 0 < S) (hpt : pt ≤ S) (hBack : S ≤ R) (hD : D * S ≤ pt * R) : S - pt ≤ R - D := by
  have h1 := Nat.mul_le_mul_left (S - pt) hBack
  have h2 : pt * R + (S - pt) * R = S * R := by rw [← Nat.add_mul, Nat.add_sub_of_le hpt]
  have h4 := Nat.le_of_mul_le_mul_right (show (D + (S - pt)) * S ≤ R * S by rw [Nat.add_mul, Nat.mul_comm R S]; omega) hS
  omega

theorem tokenRate_valid {supply reserve pt : Nat} {f : Fees}
    (hs : 0 < supply) (hpt : pt ≤ supply) (hf : ValidFees f) :
    ∃ aOut fee aAdmin, tokenRate supply reserve pt f = some (aOut, fee, aAdmin) ∧
      aOut + aAdmin ≤ (pt * reserve) / supply ∧ (pt * reserve) / supply ≤ reserve := by
  rcases hf with ⟨_, _, had, han, _, _, hwd, hwn⟩
  let gross := (pt * reserve) / supply
  let fee := (gross * f.withdrawFeeNum) / f.withdrawFeeDen
  let aAdmin := (fee * f.adminWithdrawFeeNum) / f.adminWithdrawFeeDen
  have hfee : fee ≤ gross := mulDiv_le hwd hwn
  have hadm : aAdmin ≤ fee := mulDiv_le had han
  have hgross : gross ≤ reserve := by
    have hd := Nat.div_le_div_right (c := supply) (Nat.mul_le_mul_right reserve hpt)
    rwa [Nat.mul_div_cancel_left reserve hs] at hd
  refine ⟨gross - fee, fee, aAdmin, ?_, by omega, hgross⟩
  unfold tokenRate Fees.withdrawFee Fees.adminWithdrawFee mulDiv
  simp [Nat.ne_of_gt hs, Nat.ne_of_gt hwd, Nat.ne_of_gt had, Nat.not_lt.mpr hfee, gross, fee, aAdmin]

end Solana.Protocols.SaberStableSwap
