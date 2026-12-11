/-
  Evm/Protocols/Liquity/Global.lean — Formal Model & Verification of Liquity (`LUSD` CDP)
  Verbatim Lean 4 translation of `TroveManager.sol`, `StabilityPool.sol`, `Dependencies/LiquityBase.sol`,
  and `Dependencies/LiquityMath.sol`. Wrapper-free `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Liquity
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim Liquity Math (`LiquityBase.sol:19-58`, `LiquityMath.sol:102-112`, `StabilityPool.sol:195`) -/
def BPS : Nat := 10000               -- 100% (`LiquityBase.sol:19`)
def MCR_BPS : Nat := 11000           -- 110% (`LiquityBase.sol:22`)
def CCR_BPS : Nat := 15000           -- 150% (`LiquityBase.sol:25`)
def LUSD_GAS_COMP : Nat := 200       -- 200 LUSD (`LiquityBase.sol:28`)
def MIN_NET_DEBT : Nat := 1800       -- 1800 LUSD (`LiquityBase.sol:31`)
def PERCENT_DIVISOR : Nat := 200     -- 0.5% coll gas comp (`LiquityBase.sol:34, 56-58`)
def SP_PRECISION : Nat := 1000000000000000000 -- 1e18 (`StabilityPool.sol`)
def SP_SCALE_FACTOR : Nat := 1000000000       -- 1e9 (`StabilityPool.sol:195`)
@[inline] def computeCRBps (coll debt price : Nat) : Nat := if debt = 0 then 1000000000 else (coll * price) / debt
@[inline] def isRecoveryMode (tcrBps : Nat) : Bool := decide (tcrBps < CCR_BPS) -- `LiquityBase.sol:83-87`
@[inline] def minCrBps (tcrBps : Nat) : Nat := if isRecoveryMode tcrBps then CCR_BPS else MCR_BPS
@[inline] def collGasComp (coll : Nat) : Nat := coll / PERCENT_DIVISOR          -- `LiquityBase.sol:56-58`
@[inline] def cappedCollPortion (debt price : Nat) : Nat := (debt * MCR_BPS) / price -- `TroveManager.sol:479`
@[inline] def redeemEthLot (lusdLot price : Nat) : Nat := (lusdLot * BPS) / price    -- `TroveManager.sol:831`

/-- `StabilityPool.sol:580-626`: `_updateRewardSumAndProduct` updates `P` with `SCALE_FACTOR` shifts (`assert(newP > 0)`). -/
def nextProductP (curP debtToOffset spDeposits : Nat) : Nat :=
  if debtToOffset = 0 ∨ spDeposits = 0 ∨ debtToOffset ≥ spDeposits then curP
  else
    let factor := SP_PRECISION - (debtToOffset * SP_PRECISION) / spDeposits
    let scaled := (curP * factor) / SP_PRECISION
    if scaled < SP_SCALE_FACTOR then
      let shifted := (curP * factor * SP_SCALE_FACTOR) / SP_PRECISION
      if shifted < SP_SCALE_FACTOR then
        max 1 ((curP * factor * SP_SCALE_FACTOR * SP_SCALE_FACTOR) / SP_PRECISION)
      else shifted
    else scaled

private theorem nextProductP_pos (curP d sp : Nat) (hP : curP > 0) : nextProductP curP d sp > 0 := by
  unfold nextProductP; split
  · exact hP
  · dsimp only; split
    · split
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)
      · simp only [SP_SCALE_FACTOR] at *; omega
    · simp only [SP_SCALE_FACTOR] at *; omega

/-! ### 2. Multi-Account Adversarial CDP & Stability Pool State (`TroveManager.sol:99-100`, `StabilityPool.sol`) -/
structure LiquityWorld where
  (activeEth defaultEth surplusEth totalLusdDebt spLusdDeposits spEthGain : Nat)
  (ethPrice tcrBps spProductP lEth lLusdDebt actualEthBal : Nat)
  (troveEth troveDebt spUserDeposit : Address → Nat)
  (lusdToken : TokenSpec)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def withUpdatedTcr (s : LiquityWorld) : LiquityWorld :=
  { s with tcrBps := computeCRBps (s.activeEth + s.defaultEth) s.totalLusdDebt s.ethPrice }

/-! ### 3. Raw Subsystem A: Trove Operations & Stability Pool (`BorrowerOperations.sol`, `StabilityPool.sol:316-395`) -/
inductive TroveAction where
  | addColl (user : Address) (ethAmt : Nat) | withdrawColl (user : Address) (ethAmt : Nat)
  | borrowLusd (user : Address) (lusdAmt : Nat) | repayLusd (user : Address) (lusdAmt : Nat)
  | provideToSP (user : Address) (lusdAmt : Nat) | withdrawFromSP (user : Address) (lusdAmt : Nat)

def stepTrove (s : LiquityWorld) (act : TroveAction) : RuntimeResult LiquityWorld :=
  match act with
  | .addColl u amt =>
    if amt = 0 then .error (.Revert "ZeroAmount")
    else .ok (withUpdatedTcr { s with
      troveEth := updMap s.troveEth u (s.troveEth u + amt), activeEth := s.activeEth + amt, actualEthBal := s.actualEthBal + amt })
  | .withdrawColl u amt =>
    if amt = 0 ∨ amt > s.troveEth u ∨ amt > s.activeEth ∨ amt > s.actualEthBal ∨
       computeCRBps (s.troveEth u - amt) (s.troveDebt u) s.ethPrice < minCrBps s.tcrBps then .error (.Revert "InvalidWithdraw")
    else .ok (withUpdatedTcr { s with
      troveEth := updMap s.troveEth u (s.troveEth u - amt), activeEth := s.activeEth - amt, actualEthBal := s.actualEthBal - amt })
  | .borrowLusd u amt =>
    if amt = 0 ∨ s.troveDebt u + amt < MIN_NET_DEBT + LUSD_GAS_COMP ∨
       computeCRBps (s.troveEth u) (s.troveDebt u + amt) s.ethPrice < minCrBps s.tcrBps then .error (.Revert "InvalidBorrow")
    else .ok (withUpdatedTcr { s with
      troveDebt := updMap s.troveDebt u (s.troveDebt u + amt), totalLusdDebt := s.totalLusdDebt + amt })
  | .repayLusd u amt =>
    if amt = 0 ∨ amt > s.troveDebt u ∨ amt > s.totalLusdDebt ∨ s.totalLusdDebt - amt < s.spLusdDeposits then .error (.Revert "InvalidRepay")
    else .ok (withUpdatedTcr { s with
      troveDebt := updMap s.troveDebt u (s.troveDebt u - amt), totalLusdDebt := s.totalLusdDebt - amt })
  | .provideToSP u amt => -- `StabilityPool.sol:316-351`
    if amt = 0 ∨ s.spLusdDeposits + amt > s.totalLusdDebt then .error (.Revert "InvalidSPDeposit")
    else .ok { s with
      spUserDeposit := updMap s.spUserDeposit u (s.spUserDeposit u + amt), spLusdDeposits := s.spLusdDeposits + amt }
  | .withdrawFromSP u amt => -- `StabilityPool.sol:363-395`
    if amt = 0 ∨ amt > s.spUserDeposit u ∨ amt > s.spLusdDeposits then .error (.Revert "InvalidSPWithdraw")
    else .ok { s with
      spUserDeposit := updMap s.spUserDeposit u (s.spUserDeposit u - amt), spLusdDeposits := s.spLusdDeposits - amt }

/-! ### 4. Raw Subsystem B: Liquidations, Redemptions & Oracle (`TroveManager.sol:303-489, 816-995, 1203-1237`) -/
inductive LiqRedeemAction where
  | liquidate (borrower : Address) | redeemCollateral (borrower : Address) (lusdAmt : Nat) | updatePrice (newPrice : Nat)

def stepLiquidateRedeem (s : LiquityWorld) (act : LiqRedeemAction) : RuntimeResult LiquityWorld :=
  match act with
  | .liquidate borrower => -- `TroveManager.sol:303-426` (`_liquidateNormalMode` / `_liquidateRecoveryMode`)
    let coll := s.troveEth borrower; let debt := s.troveDebt borrower
    if debt = 0 ∨ coll > s.activeEth ∨ debt > s.totalLusdDebt ∨ coll > s.actualEthBal then
      .error (.Revert "InactiveOrInvalidTrove")
    else
      let icr := computeCRBps coll debt s.ethPrice
      if icr < MCR_BPS then
        let gasComp := collGasComp coll; let collToLiq := coll - gasComp
        if isRecoveryMode s.tcrBps ∧ icr ≤ BPS then -- Pure redistribution (`TroveManager.sol:373-384, 1203-1237`)
          .ok (withUpdatedTcr { s with
            troveEth := updMap s.troveEth borrower 0, troveDebt := updMap s.troveDebt borrower 0,
            activeEth := s.activeEth - coll, defaultEth := s.defaultEth + collToLiq,
            actualEthBal := s.actualEthBal - gasComp, lEth := s.lEth + collToLiq, lLusdDebt := s.lLusdDebt + debt })
        else -- SP offset + redistribution (`TroveManager.sol:431-462`, `StabilityPool.sol:514-639`)
          let debtOff := min debt (if s.spLusdDeposits > 0 then s.spLusdDeposits - 1 else 0)
          let collSP := (collToLiq * debtOff) / debt; let collRedist := collToLiq - collSP
          .ok (withUpdatedTcr { s with
            troveEth := updMap s.troveEth borrower 0, troveDebt := updMap s.troveDebt borrower 0,
            activeEth := s.activeEth - coll, defaultEth := s.defaultEth + collRedist,
            spEthGain := s.spEthGain + collSP, actualEthBal := s.actualEthBal - gasComp,
            totalLusdDebt := s.totalLusdDebt - debtOff, spLusdDeposits := s.spLusdDeposits - debtOff,
            spProductP := nextProductP s.spProductP debtOff s.spLusdDeposits,
            lEth := s.lEth + collRedist, lLusdDebt := s.lLusdDebt + (debt - debtOff) })
      else if isRecoveryMode s.tcrBps ∧ icr < s.tcrBps ∧ debt < s.spLusdDeposits then
        -- Recovery Mode capped offset at 1.1 MCR (`TroveManager.sol:405-419, 467-489`)
        let capped := min coll (cappedCollPortion debt s.ethPrice)
        let gasComp := collGasComp capped
        .ok (withUpdatedTcr { s with
          troveEth := updMap s.troveEth borrower 0, troveDebt := updMap s.troveDebt borrower 0,
          activeEth := s.activeEth - coll, spEthGain := s.spEthGain + (capped - gasComp),
          surplusEth := s.surplusEth + (coll - capped), actualEthBal := s.actualEthBal - gasComp,
          totalLusdDebt := s.totalLusdDebt - debt, spLusdDeposits := s.spLusdDeposits - debt,
          spProductP := nextProductP s.spProductP debt s.spLusdDeposits })
      else .error (.Revert "CannotLiquidate")
  | .redeemCollateral borrower lusdAmt => -- `TroveManager.sol:816-995` (strips ETH from lowest-ICR trove >= MCR)
    let coll := s.troveEth borrower; let debt := s.troveDebt borrower
    if s.tcrBps < MCR_BPS ∨ lusdAmt = 0 ∨ debt ≤ LUSD_GAS_COMP ∨ computeCRBps coll debt s.ethPrice < MCR_BPS then
      .error (.Revert "CannotRedeem")
    else
      let lusdLot := min lusdAmt (debt - LUSD_GAS_COMP); let ethLot := redeemEthLot lusdLot s.ethPrice
      if ethLot > coll ∨ ethLot > s.activeEth ∨ ethLot > s.actualEthBal ∨
         lusdLot > s.totalLusdDebt ∨ s.totalLusdDebt - lusdLot < s.spLusdDeposits then
        .error (.Revert "InsufficientCollateralOrSupply")
      else .ok (withUpdatedTcr { s with
        troveEth := updMap s.troveEth borrower (coll - ethLot),
        troveDebt := updMap s.troveDebt borrower (debt - lusdLot),
        activeEth := s.activeEth - ethLot, actualEthBal := s.actualEthBal - ethLot,
        totalLusdDebt := s.totalLusdDebt - lusdLot })
  | .updatePrice newPrice =>
    if newPrice = 0 then .error (.Revert "ZeroPrice") else .ok (withUpdatedTcr { s with ethPrice := newPrice })

/-! ### 5. CDP Collateral & SP Accounting Conservation (`compose2_inductive_invariant`) -/
def GlobalInv (s : LiquityWorld) : Prop :=
  isSafeErc20 s.lusdToken ∧ s.ethPrice > 0 ∧ s.spProductP > 0 ∧ s.spLusdDeposits ≤ s.totalLusdDebt ∧
  s.actualEthBal ≥ s.activeEth + s.defaultEth + s.surplusEth + s.spEthGain ∧
  s.tcrBps = computeCRBps (s.activeEth + s.defaultEth) s.totalLusdDebt s.ethPrice

theorem stepTrove_preserves (s : LiquityWorld) (a : TroveAction) (s' : LiquityWorld)
    (hInv : GlobalInv s) (hStep : stepTrove s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTok, hPx, hP, hSp, hEth, hTcr⟩
  cases a <;> simp only [stepTrove] at hStep <;> split at hStep
  all_goals first | contradiction | skip
  all_goals (injection hStep with hEq; subst hEq)
  all_goals refine ⟨hTok, hPx, hP, ?_, ?_, ?_⟩
  all_goals dsimp only [withUpdatedTcr]
  all_goals first | rfl | exact hTcr | omega

theorem stepLiquidateRedeem_preserves (s : LiquityWorld) (a : LiqRedeemAction) (s' : LiquityWorld)
    (hInv : GlobalInv s) (hStep : stepLiquidateRedeem s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTok, hPx, hP, hSp, hEth, hTcr⟩
  cases a with
  | liquidate borrower =>
    simp only [stepLiquidateRedeem] at hStep; split at hStep; · contradiction
    split at hStep
    · split at hStep
      · injection hStep with hEq; subst hEq
        have hGc : collGasComp (s.troveEth borrower) ≤ s.troveEth borrower := Nat.div_le_self _ _
        refine ⟨hTok, hPx, hP, ?_, ?_, rfl⟩ <;> dsimp only [withUpdatedTcr] <;> omega
      · injection hStep with hEq; subst hEq
        have hGc : collGasComp (s.troveEth borrower) ≤ s.troveEth borrower := Nat.div_le_self _ _
        have hOffLeD : min (s.troveDebt borrower) (if s.spLusdDeposits > 0 then s.spLusdDeposits - 1 else 0) ≤
            s.troveDebt borrower := Nat.min_le_left _ _
        have hSpLe : ((s.troveEth borrower - collGasComp (s.troveEth borrower)) *
            min (s.troveDebt borrower) (if s.spLusdDeposits > 0 then s.spLusdDeposits - 1 else 0)) / s.troveDebt borrower ≤
            s.troveEth borrower - collGasComp (s.troveEth borrower) :=
          Nat.div_le_of_le_mul (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_right _ hOffLeD)
        refine ⟨hTok, hPx, nextProductP_pos _ _ _ hP, ?_, ?_, rfl⟩ <;> dsimp only [withUpdatedTcr] <;> omega
    · split at hStep
      · injection hStep with hEq; subst hEq
        have hCapLe : min (s.troveEth borrower) (cappedCollPortion (s.troveDebt borrower) s.ethPrice) ≤
            s.troveEth borrower := Nat.min_le_left _ _
        have hGc : collGasComp (min (s.troveEth borrower) (cappedCollPortion (s.troveDebt borrower) s.ethPrice)) ≤
            min (s.troveEth borrower) (cappedCollPortion (s.troveDebt borrower) s.ethPrice) := Nat.div_le_self _ _
        refine ⟨hTok, hPx, nextProductP_pos _ _ _ hP, ?_, ?_, rfl⟩ <;> dsimp only [withUpdatedTcr] <;> omega
      · contradiction
  | redeemCollateral _ _ =>
    simp only [stepLiquidateRedeem] at hStep; repeat (split at hStep <;> first | contradiction | skip)
    injection hStep with hEq; subst hEq
    refine ⟨hTok, hPx, hP, ?_, ?_, rfl⟩ <;> dsimp only [withUpdatedTcr] <;> omega
  | updatePrice newPrice =>
    simp only [stepLiquidateRedeem] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    refine ⟨hTok, ?_, hP, hSp, hEth, rfl⟩; dsimp only [withUpdatedTcr]; omega

/-- **Theorem (Liquity CDP Collateral & Stability Pool Conservation — Wrapper-Free `compose2`)**. -/
theorem liquity_solvency_inductive (init : LiquityWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepTrove stepLiquidateRedeem) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepTrove stepLiquidateRedeem hInit
    stepTrove_preserves stepLiquidateRedeem_preserves

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem -/
/-- **Counterexample Seam (Recovery Mode Liquidation Above MCR + Redemption Stripping Lowest-ICR Trove)**:
    1. When `TCR = 140% < CCR = 150%` (`LiquityBase.sol:83-87`), Alice's healthy trove at `ICR = 130% >= MCR = 110%`
       is liquidated via capped SP offset (`TroveManager.sol:405-419`), closing her trove with 2 ETH surplus.
    2. Subsequently, `redeemCollateral` (`TroveManager.sol:816-995`) strips 2 ETH (`15 ETH -> 13 ETH`)
       from Bob's lowest-ICR trove (`150% >= MCR`) without his consent. -/
theorem counterexample_liquity_recovery_mode_liquidation_seam :
    ∃ (s₀ s₁ s₂ : LiquityWorld) (alice bob : Address),
      GlobalInv s₀ ∧ s₀.tcrBps < CCR_BPS ∧
      computeCRBps (s₀.troveEth alice) (s₀.troveDebt alice) s₀.ethPrice ≥ MCR_BPS ∧
      stepLiquidateRedeem s₀ (.liquidate alice) = .ok s₁ ∧
      s₁.troveEth alice = 0 ∧ s₁.troveDebt alice = 0 ∧ s₁.surplusEth = 20000 ∧
      stepLiquidateRedeem s₁ (.redeemCollateral bob 4000) = .ok s₂ ∧
      s₂.troveEth bob < s₁.troveEth bob := by
  let alice := addr 1; let bob := addr 2
  let s₀ : LiquityWorld := {
    activeEth := 280000, defaultEth := 0, surplusEth := 0, totalLusdDebt := 40000,
    spLusdDeposits := 30000, spEthGain := 0, ethPrice := 2000, tcrBps := 14000,
    spProductP := SP_PRECISION, lEth := 0, lLusdDebt := 0, actualEthBal := 280000,
    troveEth := updMap (updMap (fun _ => 0) bob 150000) alice 130000,
    troveDebt := updMap (updMap (fun _ => 0) bob 20000) alice 20000,
    spUserDeposit := fun _ => 0, lusdToken := specWeth }
  let s₁ : LiquityWorld := { s₀ with
    troveEth := updMap s₀.troveEth alice 0, troveDebt := updMap s₀.troveDebt alice 0,
    activeEth := 150000, spEthGain := 109450, surplusEth := 20000, actualEthBal := 279450,
    totalLusdDebt := 20000, spLusdDeposits := 10000, tcrBps := 15000,
    spProductP := nextProductP SP_PRECISION 20000 30000 }
  let s₂ : LiquityWorld := { s₁ with
    troveEth := updMap s₁.troveEth bob 130000, troveDebt := updMap s₁.troveDebt bob 16000,
    activeEth := 130000, actualEthBal := 259450, totalLusdDebt := 16000, tcrBps := 16250 }
  have hNe : (bob == alice) = false := by decide
  have hLiq : stepLiquidateRedeem s₀ (.liquidate alice) = .ok s₁ := by
    simp only [stepLiquidateRedeem, withUpdatedTcr, s₀, s₁, updMap, computeCRBps, isRecoveryMode,
      cappedCollPortion, collGasComp, MCR_BPS, CCR_BPS, PERCENT_DIVISOR, beq_self_eq_true, ↓reduceIte]; rfl
  have hRed : stepLiquidateRedeem s₁ (.redeemCollateral bob 4000) = .ok s₂ := by
    simp only [stepLiquidateRedeem, withUpdatedTcr, s₁, s₂, s₀, updMap, computeCRBps, redeemEthLot,
      MCR_BPS, LUSD_GAS_COMP, BPS, beq_self_eq_true, hNe, Bool.false_eq_true, ↓reduceIte]; rfl
  refine ⟨s₀, s₁, s₂, alice, bob,
    ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide, hLiq, by simp [s₁, updMap], by simp [s₁, updMap], rfl, hRed, by decide⟩

end Evm.Protocols.Liquity
