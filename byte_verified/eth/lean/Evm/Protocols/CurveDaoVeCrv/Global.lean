/-
  Evm/Protocols/CurveDaoVeCrv/Global.lean — Formal Verification of Curve DAO (`VotingEscrow` + `GaugeController` + `Minter`)
  Audited Vyper (`/home/pgi/trading/audits/evm-next165/curve-dao/contracts/`):
    `VotingEscrow.vy` (84-86, 185-195, 234-347, 351-380, 412-493, 525-541),
    `GaugeController.vy` (11-14, 153-162, 485-553), `Minter.vy` (43-90), `ERC20CRV.vy` (42-67).
  Composes raw subsystems (`stepEscrow` + `stepGaugeMinter`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.CurveDaoVeCrv
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def WEEK              : Nat := 604_800     -- `VotingEscrow.vy:84`, `GaugeController.vy:11` (7 * 86400)
def MAXTIME           : Nat := 126_144_000 -- `VotingEscrow.vy:85` (4 * 365 * 86400 = 4 years)
def WEIGHT_VOTE_DELAY : Nat := 864_000     -- `GaugeController.vy:14` (10 * 86400 = 10 days)
def MAX_BPS           : Nat := 10_000      -- `GaugeController.vy:497, 520` (100% voting power)
def LOCK_AMT          : Nat := 10 * MAXTIME
def specCrv : TokenSpec := { tokenAddr := Evm.Vm.addr 0xd533, flags := {} }
inductive VeAccount where | alice | bob | smartWallet | attacker | admin deriving DecidableEq, Repr, Inhabited
inductive GaugeId where | gaugeA | gaugeB deriving DecidableEq, Repr, Inhabited
/-- Global Curve DAO (`VotingEscrow` + `GaugeController` + `Minter`) state. -/
structure CurveDaoWorld where
  blockTimestamp      : Nat
  crvBal              : VeAccount → Nat
  escrowBal           : Nat
  totalCrvSupply      : Nat
  lockedAmt           : VeAccount → Nat
  lockedEnd           : VeAccount → Nat
  veSupply            : Nat
  pointBias           : VeAccount → Nat
  pointSlope          : VeAccount → Nat
  pointTs             : VeAccount → Nat
  isContract          : VeAccount → Bool
  smartWalletApproved : VeAccount → Bool
  gaugeAdded          : GaugeId → Bool
  votePower           : VeAccount → GaugeId → Nat
  voteUserPower       : VeAccount → Nat
  lastUserVote        : VeAccount → GaugeId → Nat
  gaugeWeightBias     : GaugeId → Nat
  integrateFraction   : VeAccount → GaugeId → Nat
  minted              : VeAccount → GaugeId → Nat
  crvToken            : TokenSpec
def updAcc (f : VeAccount → Nat) (a : VeAccount) (v : Nat) : VeAccount → Nat := fun x => if x == a then v else f x
def updGauge (f : GaugeId → Nat) (g : GaugeId) (v : Nat) : GaugeId → Nat := fun x => if x == g then v else f x
def updAccGauge (f : VeAccount → GaugeId → Nat) (a : VeAccount) (g : GaugeId) (v : Nat) : VeAccount → GaugeId → Nat :=
  fun x y => if x == a && y == g then v else f x y
def sumAcc (f : VeAccount → Nat) : Nat := f .alice + f .bob + f .smartWallet + f .attacker + f .admin
def roundWeek (t : Nat) : Nat := (t / WEEK) * WEEK
def canLock (s : CurveDaoWorld) (a : VeAccount) : Bool := !s.isContract a || s.smartWalletApproved a
/-- Verbatim `VotingEscrow.balanceOf(addr, _t)` linear decay clamped at 0 (`VotingEscrow.vy:525-541`). -/
def veBalanceAt (s : CurveDaoWorld) (a : VeAccount) (t : Nat) : Nat :=
  if t < s.pointTs a then 0 else s.pointBias a - s.pointSlope a * (t - s.pointTs a)
inductive EscrowAction where
  | createLock (caller : VeAccount) (value unlockTime : Nat) | increaseAmount (caller : VeAccount) (value : Nat)
  | increaseUnlockTime (caller : VeAccount) (unlockTime : Nat) | withdraw (caller : VeAccount)
  | donateCrv (caller : VeAccount) (value : Nat) | advanceTime (dt : Nat) deriving DecidableEq, Repr
inductive GaugeMinterAction where
  | voteForGaugeWeights (caller : VeAccount) (g : GaugeId) (userWeight : Nat)
  | accrueGaugeReward (user : VeAccount) (g : GaugeId) (delta : Nat) | mint (caller : VeAccount) (g : GaugeId) deriving DecidableEq, Repr

/-- Raw `VotingEscrow` subsystem (`VotingEscrow.vy:185-195, 250-255, 351-380, 412-493`). -/
def stepEscrow (s : CurveDaoWorld) (act : EscrowAction) : RuntimeResult CurveDaoWorld :=
  match act with
  | .createLock caller value unlockTime =>
      let ut := roundWeek unlockTime
      if !canLock s caller then .error (.Revert "Smart contract depositors not allowed")
      else if value == 0 || s.lockedAmt caller != 0 || ut ≤ s.blockTimestamp || ut > s.blockTimestamp + MAXTIME then .error (.Revert "Invalid lock")
      else if value > s.crvBal caller then .error .InsufficientBalance
      else let sl := value / MAXTIME; .ok { s with
        crvBal := updAcc s.crvBal caller (s.crvBal caller - value), escrowBal := s.escrowBal + value,
        lockedAmt := updAcc s.lockedAmt caller value, lockedEnd := updAcc s.lockedEnd caller ut, veSupply := s.veSupply + value,
        pointSlope := updAcc s.pointSlope caller sl, pointBias := updAcc s.pointBias caller (sl * (ut - s.blockTimestamp)), pointTs := updAcc s.pointTs caller s.blockTimestamp }
  | .increaseAmount caller value =>
      if !canLock s caller then .error (.Revert "Smart contract depositors not allowed")
      else if value == 0 || s.lockedAmt caller == 0 || s.lockedEnd caller ≤ s.blockTimestamp then .error (.Revert "Invalid increase")
      else if value > s.crvBal caller then .error .InsufficientBalance
      else let na := s.lockedAmt caller + value; let sl := na / MAXTIME; .ok { s with
        crvBal := updAcc s.crvBal caller (s.crvBal caller - value), escrowBal := s.escrowBal + value,
        lockedAmt := updAcc s.lockedAmt caller na, veSupply := s.veSupply + value, pointSlope := updAcc s.pointSlope caller sl,
        pointBias := updAcc s.pointBias caller (sl * (s.lockedEnd caller - s.blockTimestamp)), pointTs := updAcc s.pointTs caller s.blockTimestamp }
  | .increaseUnlockTime caller unlockTime =>
      let ut := roundWeek unlockTime
      if !canLock s caller then .error (.Revert "Smart contract depositors not allowed")
      else if s.lockedEnd caller ≤ s.blockTimestamp || s.lockedAmt caller == 0 || ut ≤ s.lockedEnd caller || ut > s.blockTimestamp + MAXTIME then .error (.Revert "Invalid extend")
      else let sl := s.lockedAmt caller / MAXTIME; .ok { s with
        lockedEnd := updAcc s.lockedEnd caller ut, pointSlope := updAcc s.pointSlope caller sl,
        pointBias := updAcc s.pointBias caller (sl * (ut - s.blockTimestamp)), pointTs := updAcc s.pointTs caller s.blockTimestamp }
  | .withdraw caller =>
      let val := s.lockedAmt caller
      if s.blockTimestamp < s.lockedEnd caller then .error (.Revert "The lock didn't expire")
      else if val > s.escrowBal then .error .InsufficientBalance
      else .ok { s with
        crvBal := updAcc s.crvBal caller (s.crvBal caller + val), escrowBal := s.escrowBal - val,
        lockedAmt := updAcc s.lockedAmt caller 0, lockedEnd := updAcc s.lockedEnd caller 0, veSupply := s.veSupply - val,
        pointSlope := updAcc s.pointSlope caller 0, pointBias := updAcc s.pointBias caller 0, pointTs := updAcc s.pointTs caller s.blockTimestamp }
  | .donateCrv caller value =>
      if value > s.crvBal caller then .error .InsufficientBalance
      else .ok { s with crvBal := updAcc s.crvBal caller (s.crvBal caller - value), escrowBal := s.escrowBal + value }
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }
/-- Raw `GaugeController` + `Minter` subsystem (`GaugeController.vy:485-553`, `Minter.vy:43-64`). -/
def stepGaugeMinter (s : CurveDaoWorld) (act : GaugeMinterAction) : RuntimeResult CurveDaoWorld :=
  match act with
  | .voteForGaugeWeights caller g userWeight =>
      let nt := roundWeek (s.blockTimestamp + WEEK)
      if s.lockedEnd caller ≤ nt || userWeight > MAX_BPS || !s.gaugeAdded g then .error (.Revert "Invalid gauge vote")
      else if s.blockTimestamp < s.lastUserVote caller g + WEIGHT_VOTE_DELAY then .error (.Revert "Cannot vote so often")
      else let newTotalPow := s.voteUserPower caller + userWeight - s.votePower caller g
        if newTotalPow > MAX_BPS then .error (.Revert "Used too much power")
        else let nb := (s.pointSlope caller * userWeight / MAX_BPS) * (s.lockedEnd caller - nt); .ok { s with
          votePower := updAccGauge s.votePower caller g userWeight, voteUserPower := updAcc s.voteUserPower caller newTotalPow,
          lastUserVote := updAccGauge s.lastUserVote caller g s.blockTimestamp, gaugeWeightBias := updGauge s.gaugeWeightBias g (s.gaugeWeightBias g + nb) }
  | .accrueGaugeReward user g delta => .ok { s with integrateFraction := updAccGauge s.integrateFraction user g (s.integrateFraction user g + delta) }
  | .mint caller g =>
      if !s.gaugeAdded g then .error (.Revert "dev: gauge is not added")
      else let tm := s.integrateFraction caller g; let toMint := tm - s.minted caller g
        if toMint == 0 then .ok s
        else .ok { s with crvBal := updAcc s.crvBal caller (s.crvBal caller + toMint), totalCrvSupply := s.totalCrvSupply + toMint, minted := updAccGauge s.minted caller g tm }
/-- **Curve DAO Global CRV Escrow Conservation, Supply, Power-Cap & Minter Invariant**. -/
def CurveDaoGlobalInv (s : CurveDaoWorld) : Prop :=
  s.veSupply = sumAcc s.lockedAmt ∧ s.escrowBal ≥ sumAcc s.lockedAmt ∧ sumAcc s.crvBal + s.escrowBal = s.totalCrvSupply ∧
  (∀ a, s.pointTs a ≤ s.blockTimestamp) ∧ (∀ a, s.lockedAmt a = 0 → s.lockedEnd a = 0 ∧ s.pointBias a = 0 ∧ s.pointSlope a = 0) ∧
  (∀ a, s.voteUserPower a = s.votePower a .gaugeA + s.votePower a .gaugeB ∧ s.voteUserPower a ≤ MAX_BPS) ∧
  (∀ a g, s.minted a g ≤ s.integrateFraction a g) ∧ s.crvToken.flags.feeBps = 0
def curveDaoSystem (init : CurveDaoWorld → Prop) :
    EvmSystem CurveDaoWorld (Action2 EscrowAction GaugeMinterAction) := compose2 init stepEscrow stepGaugeMinter
private theorem sumAcc_upd (f : VeAccount → Nat) (a : VeAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem elem_le_sumAcc (f : VeAccount → Nat) (a : VeAccount) : f a ≤ sumAcc f := by cases a <;> simp [sumAcc] <;> omega

theorem stepEscrow_preserves_inv (s : CurveDaoWorld) (act : EscrowAction) (s' : CurveDaoWorld)
    (hInv : CurveDaoGlobalInv s) (hStep : stepEscrow s act = .ok s') : CurveDaoGlobalInv s' := by
  rcases hInv with ⟨hVe, hEsc, hSup, hTs, hZero, hPow, hMint, hFee⟩
  cases act with
  | createLock caller value _ =>
      simp only [stepEscrow] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hC, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]
      have hValPos : value ≠ 0 := by simp at hC; exact hC.1.1.1
      have hCur0 : s.lockedAmt caller = 0 := by simp at hC; exact hC.1.1.2
      have hBalLe : value ≤ s.crvBal caller := by simp at hBal; omega
      have hSumL := sumAcc_upd s.lockedAmt caller value; have hSumC := sumAcc_upd s.crvBal caller (s.crvBal caller - value)
      refine ⟨by omega, by omega, by omega, fun a => by by_cases h : a = caller <;> simp [updAcc, h, hTs], fun a ha => ?_, hPow, hMint, hFee⟩
      by_cases h : a = caller; · subst h; simp [updAcc] at ha; omega
      · simp [updAcc, h] at ha ⊢; exact hZero a ha
  | increaseAmount caller value =>
      simp only [stepEscrow] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hC, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]
      have hValPos : value ≠ 0 := by simp at hC; exact hC.1.1
      have hBalLe : value ≤ s.crvBal caller := by simp at hBal; omega
      have hSumL := sumAcc_upd s.lockedAmt caller (s.lockedAmt caller + value); have hSumC := sumAcc_upd s.crvBal caller (s.crvBal caller - value)
      refine ⟨by omega, by omega, by omega, fun a => by by_cases h : a = caller <;> simp [updAcc, h, hTs], fun a ha => ?_, hPow, hMint, hFee⟩
      by_cases h : a = caller; · subst h; simp [updAcc] at ha; omega
      · simp [updAcc, h] at ha ⊢; exact hZero a ha
  | increaseUnlockTime caller _ =>
      simp only [stepEscrow] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hC, hStep⟩
      injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]; have hAmtNz : s.lockedAmt caller ≠ 0 := by simp at hC; exact hC.1.1.2
      refine ⟨hVe, hEsc, hSup, fun a => by by_cases h : a = caller <;> simp [updAcc, h, hTs], fun a ha => ?_, hPow, hMint, hFee⟩
      by_cases h : a = caller; · subst h; exact absurd ha hAmtNz
      · simp [updAcc, h]; exact hZero a ha
  | withdraw caller =>
      simp only [stepEscrow] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hValEsc, hStep⟩
      injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]
      have hLeSum := elem_le_sumAcc s.lockedAmt caller; have hSumL := sumAcc_upd s.lockedAmt caller 0
      have hSumC := sumAcc_upd s.crvBal caller (s.crvBal caller + s.lockedAmt caller); have hLeEsc : s.lockedAmt caller ≤ s.escrowBal := by simp at hValEsc; omega
      refine ⟨by omega, by omega, by omega, fun a => by by_cases h : a = caller <;> simp [updAcc, h, hTs], fun a ha => ?_, hPow, hMint, hFee⟩
      by_cases h : a = caller; · subst h; simp [updAcc]
      · simp [updAcc, h] at ha ⊢; exact hZero a ha
  | donateCrv caller value =>
      simp only [stepEscrow] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]
      have hBalLe : value ≤ s.crvBal caller := by simp at hBal; omega
      have hSumC := sumAcc_upd s.crvBal caller (s.crvBal caller - value); exact ⟨hVe, by omega, by omega, hTs, hZero, hPow, hMint, hFee⟩
  | advanceTime _ =>
      simp only [stepEscrow] at hStep; injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]
      exact ⟨hVe, hEsc, hSup, fun a => Nat.le_trans (hTs a) (Nat.le_add_right _ _), hZero, hPow, hMint, hFee⟩

theorem stepGaugeMinter_preserves_inv (s : CurveDaoWorld) (act : GaugeMinterAction) (s' : CurveDaoWorld)
    (hInv : CurveDaoGlobalInv s) (hStep : stepGaugeMinter s act = .ok s') : CurveDaoGlobalInv s' := by
  rcases hInv with ⟨hVe, hEsc, hSup, hTs, hZero, hPow, hMint, hFee⟩
  cases act with
  | voteForGaugeWeights caller g userWeight =>
      simp only [stepGaugeMinter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hCap, hStep⟩; injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]
      have hCapLe : s.voteUserPower caller + userWeight - s.votePower caller g ≤ MAX_BPS := by simp at hCap; omega
      refine ⟨hVe, hEsc, hSup, hTs, hZero, fun a => ?_, hMint, hFee⟩
      by_cases ha : a = caller; · subst ha; rcases hPow a with ⟨hEqP, _⟩; cases g <;> simp [updAcc, updAccGauge] <;> omega
      · simp [updAcc, updAccGauge, ha]; exact hPow a
  | accrueGaugeReward user g _ =>
      simp only [stepGaugeMinter] at hStep; injection hStep with hEq; subst hEq; simp only [CurveDaoGlobalInv]
      refine ⟨hVe, hEsc, hSup, hTs, hZero, hPow, fun a ga => ?_, hFee⟩
      by_cases h : a = user ∧ ga = g; · rcases h with ⟨rfl, rfl⟩; simp [updAccGauge]; have := hMint a ga; omega
      · have hne : (a == user && ga == g) = false := by cases ha : a == user <;> cases hg : ga == g <;> simp_all
        simp [updAccGauge, hne]; exact hMint a ga
  | mint caller g =>
      simp only [stepGaugeMinter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases h0 : s.integrateFraction caller g - s.minted caller g = 0
      · simp [h0] at hStep; subst hStep; exact ⟨hVe, hEsc, hSup, hTs, hZero, hPow, hMint, hFee⟩
      · simp [h0] at hStep; subst hStep; simp only [CurveDaoGlobalInv]
        have hSumC := sumAcc_upd s.crvBal caller (s.crvBal caller + (s.integrateFraction caller g - s.minted caller g))
        refine ⟨hVe, hEsc, by omega, hTs, hZero, hPow, fun a ga => ?_, hFee⟩
        by_cases h : a = caller ∧ ga = g; · rcases h with ⟨rfl, rfl⟩; simp [updAccGauge]
        · have hne : (a == caller && ga == g) = false := by cases ha : a == caller <;> cases hg : ga == g <;> simp_all
          simp [updAccGauge, hne]; exact hMint a ga

/-- **Inductive CRV Escrow Conservation, Supply, Power-Cap & Minter Theorem** (`compose2_inductive_invariant`). -/
theorem curve_dao_global_inv_inductive (init : CurveDaoWorld → Prop)
    (hInit : ∀ s, init s → CurveDaoGlobalInv s) : ∀ s, Reachable (curveDaoSystem init) s → CurveDaoGlobalInv s :=
  compose2_inductive_invariant init CurveDaoGlobalInv stepEscrow stepGaugeMinter hInit stepEscrow_preserves_inv stepGaugeMinter_preserves_inv
/-- **Non-Increasing Linear veCRV Decay Theorem** (`VotingEscrow.vy:525-541`). -/
theorem ve_balance_nonincreasing_decay (s : CurveDaoWorld) (a : VeAccount) (t1 t2 : Nat)
    (h1 : s.pointTs a ≤ t1) (h12 : t1 ≤ t2) : veBalanceAt s a t2 ≤ veBalanceAt s a t1 := by
  have h2 : s.pointTs a ≤ t2 := Nat.le_trans h1 h12; simp only [veBalanceAt, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, ↓reduceIte]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h12 _)) _
def wCurveInit : CurveDaoWorld := {
  blockTimestamp := 10 * WEEK, crvBal := fun a => match a with | .alice => LOCK_AMT | .smartWallet => LOCK_AMT | _ => 0,
  escrowBal := 0, totalCrvSupply := 2 * LOCK_AMT, lockedAmt := fun _ => 0, lockedEnd := fun _ => 0, veSupply := 0,
  pointBias := fun _ => 0, pointSlope := fun _ => 0, pointTs := fun _ => 0, isContract := fun a => a == .smartWallet,
  smartWalletApproved := fun _ => false, gaugeAdded := fun _ => true, votePower := fun _ _ => 0, voteUserPower := fun _ => 0,
  lastUserVote := fun _ _ => 0, gaugeWeightBias := fun _ => 0, integrateFraction := fun _ _ => 0, minted := fun _ _ => 0, crvToken := specCrv }
theorem wCurveInit_valid : CurveDaoGlobalInv wCurveInit :=
  ⟨rfl, Nat.le_refl _, by simp [wCurveInit, sumAcc, LOCK_AMT, MAXTIME], fun _ => Nat.zero_le _,
   fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, Nat.zero_le _⟩, fun _ _ => Nat.le_refl _, rfl⟩
def wCurveLocked : CurveDaoWorld := { wCurveInit with
  crvBal := updAcc wCurveInit.crvBal .alice 0, escrowBal := LOCK_AMT, lockedAmt := updAcc wCurveInit.lockedAmt .alice LOCK_AMT,
  lockedEnd := updAcc wCurveInit.lockedEnd .alice (roundWeek (10 * WEEK + MAXTIME)), veSupply := LOCK_AMT, pointSlope := updAcc wCurveInit.pointSlope .alice 10,
  pointBias := updAcc wCurveInit.pointBias .alice (10 * (roundWeek (10 * WEEK + MAXTIME) - 10 * WEEK)), pointTs := updAcc wCurveInit.pointTs .alice (10 * WEEK) }
private theorem hLockAlice : stepEscrow wCurveInit (.createLock .alice LOCK_AMT (10 * WEEK + MAXTIME)) = .ok wCurveLocked := by
  simp [stepEscrow, wCurveInit, wCurveLocked, canLock, roundWeek, WEEK, MAXTIME, LOCK_AMT]

/-- **Real Seam 1 (`smart_wallet_checker` Block + 4-Year Locked CRV Illiquidity + Decay)** (`VotingEscrow.vy:185-195, 418, 475, 525-541`). -/
theorem counterexample_locked_crv_illiquidity_and_smart_wallet_block_seam :
    stepEscrow wCurveInit (.createLock .smartWallet LOCK_AMT (10 * WEEK + MAXTIME)) = .error (.Revert "Smart contract depositors not allowed") ∧
    ∃ s1 s2, stepEscrow wCurveInit (.createLock .alice LOCK_AMT (10 * WEEK + MAXTIME)) = .ok s1 ∧
      stepEscrow s1 (.advanceTime WEEK) = .ok s2 ∧ CurveDaoGlobalInv s2 ∧
      stepEscrow s2 (.withdraw .alice) = .error (.Revert "The lock didn't expire") ∧
      veBalanceAt s2 .alice s2.blockTimestamp < veBalanceAt s1 .alice s1.blockTimestamp := by
  let s2 : CurveDaoWorld := { wCurveLocked with blockTimestamp := wCurveLocked.blockTimestamp + WEEK }
  have hs2 : stepEscrow wCurveLocked (.advanceTime WEEK) = .ok s2 := rfl
  have hW : stepEscrow s2 (.withdraw .alice) = .error (.Revert "The lock didn't expire") := by
    simp [stepEscrow, s2, wCurveLocked, wCurveInit, updAcc, roundWeek, WEEK, MAXTIME]
  have hDec : veBalanceAt s2 .alice s2.blockTimestamp < veBalanceAt wCurveLocked .alice wCurveLocked.blockTimestamp := by
    simp only [veBalanceAt, s2, wCurveLocked, wCurveInit, updAcc, roundWeek, WEEK, MAXTIME, beq_self_eq_true, ↓reduceIte]; split <;> split <;> omega
  exact ⟨by simp [stepEscrow, wCurveInit, canLock], wCurveLocked, s2, hLockAlice, hs2,
    stepEscrow_preserves_inv _ _ _ (stepEscrow_preserves_inv _ _ _ wCurveInit_valid hLockAlice) hs2, hW, hDec⟩
/-- **Real Seam 2 (`GaugeController` 10-Day `WEIGHT_VOTE_DELAY` Cooldown Lock)** (`GaugeController.vy:14, 498`). -/
theorem counterexample_gauge_vote_10day_lock_seam :
    ∃ s1 s2, stepEscrow wCurveInit (.createLock .alice LOCK_AMT (10 * WEEK + MAXTIME)) = .ok s1 ∧
      stepGaugeMinter s1 (.voteForGaugeWeights .alice .gaugeA MAX_BPS) = .ok s2 ∧ CurveDaoGlobalInv s2 ∧
      stepGaugeMinter s2 (.voteForGaugeWeights .alice .gaugeA 0) = .error (.Revert "Cannot vote so often") := by
  have hInv1 := stepEscrow_preserves_inv _ _ _ wCurveInit_valid hLockAlice
  cases hV : stepGaugeMinter wCurveLocked (.voteForGaugeWeights .alice .gaugeA MAX_BPS) with
  | error _ => exfalso; simp [stepGaugeMinter, wCurveLocked, wCurveInit, updAcc, roundWeek, WEEK, MAXTIME, WEIGHT_VOTE_DELAY, MAX_BPS] at hV
  | ok s2 =>
      have hRev : stepGaugeMinter s2 (.voteForGaugeWeights .alice .gaugeA 0) = .error (.Revert "Cannot vote so often") := by
        simp only [stepGaugeMinter, wCurveLocked, wCurveInit, updAcc, roundWeek, WEEK, MAXTIME, WEIGHT_VOTE_DELAY, MAX_BPS, beq_self_eq_true, ↓reduceIte] at hV
        simp at hV; subst hV; simp [stepGaugeMinter, updAcc, updAccGauge, roundWeek, WEEK, WEIGHT_VOTE_DELAY, MAX_BPS]
      exact ⟨wCurveLocked, s2, hLockAlice, hV, stepGaugeMinter_preserves_inv _ _ _ hInv1 hV, hRev⟩
end Evm.Protocols.CurveDaoVeCrv
