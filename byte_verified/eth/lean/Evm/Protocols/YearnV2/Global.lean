/-
  Evm/Protocols/YearnV2/Global.lean — Formal Verification of Yearn Finance V2 (`Vault.vy`, API 0.4.6)
  Audited Vyper (`/home/pgi/trading/audits/evm-next145/yearn-v2/contracts/Vault.vy`):
    - Storage & constants (`L65-84, 219-255`), `_totalAssets`/`_calculateLockedProfit`/`_freeFunds` (`L809-847`)
    - `_issueSharesForAmount` (`L850-872`), `deposit` (`L875-939`, `emergencyShutdown` `L909`)
    - `_shareValue`/`_sharesForAmount`/`pricePerShare` (`L942-973, 1170-1178`), `_reportLoss` (`L1005-1025`)
    - `withdraw` (`L1028-1167`, `maxLoss` `L1155`), `transfer` (`L661-688`), `setEmergencyShutdown` (`L537-563`)
    - `setLockedProfitDegradation` (`L460-471`), `report` (`L1691-1808`)
  Composes raw `stepUser` + `stepStrategyGov` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.YearnV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive YearnV2Account where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
inductive StratId where | strat1 | strat2 deriving DecidableEq, Repr, Inhabited
def WAD : Nat := 10 ^ 18       -- `DEGRADATION_COEFFICIENT` (`Vault.vy:221`)
def MAX_BPS : Nat := 10_000    -- `MAX_BPS` (`Vault.vy:248`)

/-- Global Yearn V2 multi-strategy vault state (`Vault.vy:65-84, 219-255`). -/
structure YearnV2World where
  totalIdle               : Nat                  -- `self.totalIdle` (`Vault.vy:237`)
  totalDebt               : Nat                  -- `self.totalDebt` (`Vault.vy:238`)
  totalSupply             : Nat                  -- `self.totalSupply` (`Vault.vy:67`)
  lockedProfit            : Nat                  -- `self.lockedProfit` (`Vault.vy:241`)
  lockedProfitDegradation : Nat                  -- `self.lockedProfitDegradation` (`Vault.vy:242`)
  lastReport              : Nat                  -- `self.lastReport` (`Vault.vy:239`)
  now                     : Nat                  -- `block.timestamp`
  depositLimit            : Nat                  -- `self.depositLimit` (`Vault.vy:235`)
  debtRatio               : Nat                  -- `self.debtRatio` (`Vault.vy:236`)
  strat1Debt              : Nat                  -- `strategies[strat1].totalDebt` (`Vault.vy:82`)
  strat2Debt              : Nat                  -- `strategies[strat2].totalDebt` (`Vault.vy:82`)
  strat1DebtRatio         : Nat                  -- `strategies[strat1].debtRatio` (`Vault.vy:78`)
  strat2DebtRatio         : Nat                  -- `strategies[strat2].debtRatio` (`Vault.vy:78`)
  strat1WithdrawLoss      : Nat                  -- forced-unwind loss `Strategy(strat1).withdraw` (`L1127`)
  strat2WithdrawLoss      : Nat                  -- forced-unwind loss `Strategy(strat2).withdraw` (`L1127`)
  emergencyShutdown       : Bool                 -- `self.emergencyShutdown` (`Vault.vy:233`)
  userShares              : YearnV2Account → Nat -- `self.balanceOf[u]` (`Vault.vy:65`)
  asset                   : TokenSpec            -- `self.token` (`Vault.vy:69`)

def sumAcc (f : YearnV2Account → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : YearnV2Account → Nat) (a : YearnV2Account) (v : Nat) : YearnV2Account → Nat := fun x => if x == a then v else f x
def totalAssets (s : YearnV2World) : Nat := s.totalIdle + s.totalDebt  -- `_totalAssets()` (`Vault.vy:811-813`)
def calculateLockedProfit (s : YearnV2World) : Nat := -- `_calculateLockedProfit()` (`Vault.vy:831-842`)
  let r := (s.now - s.lastReport) * s.lockedProfitDegradation; if r < WAD then s.lockedProfit - (r * s.lockedProfit) / WAD else 0
def freeFunds (s : YearnV2World) : Nat := totalAssets s - calculateLockedProfit s  -- `_freeFunds()` (`L846-847`)
def shareValue (s : YearnV2World) (shares : Nat) : Nat := if s.totalSupply == 0 then shares else (shares * freeFunds s) / s.totalSupply
def sharesForAmount (s : YearnV2World) (amount : Nat) : Nat := let ff := freeFunds s; if ff > 0 then (amount * s.totalSupply) / ff else 0
def pricePerShare (s : YearnV2World) : Nat := shareValue s WAD  -- `pricePerShare()` (`Vault.vy:1172-1178`)
def issueSharesCalc (s : YearnV2World) (amount : Nat) : Nat := if s.totalSupply > 0 then (amount * s.totalSupply) / freeFunds s else amount
def ratioReduction (loss debtRatio totDebt stratRatio : Nat) : Nat := -- `_reportLoss` (`Vault.vy:1012-1021`)
  if loss > 0 && debtRatio != 0 && totDebt != 0 then min ((loss * debtRatio) / totDebt) stratRatio else 0

inductive UserAction where
  | deposit (caller : YearnV2Account) (amount : Nat) | withdraw (caller : YearnV2Account) (maxShares maxLoss : Nat)
  | transfer (sender recipient : YearnV2Account) (amount : Nat) deriving DecidableEq, Repr
inductive StrategyGovAction where
  | report (sid : StratId) (gain loss debtPayment credit : Nat)
  | setEmergencyShutdown (active : Bool) | setLockedProfitDegradation (degradation : Nat) | advanceTime (dt : Nat) deriving DecidableEq, Repr

/-- Forced withdrawal waterfall across `strat1` then `strat2` (`Vault.vy:1098-1162`). -/
def execWithdrawQueue (s : YearnV2World) (caller : YearnV2Account) (maxShares maxLoss val0 : Nat) : RuntimeResult YearnV2World :=
  let need1 := min (val0 - s.totalIdle) s.strat1Debt; let loss1 := min need1 s.strat1WithdrawLoss; let wd1 := need1 - loss1
  let rc1 := ratioReduction loss1 s.debtRatio s.totalDebt s.strat1DebtRatio
  let val1 := val0 - loss1; let bal1 := s.totalIdle + wd1; let dr1 := s.debtRatio - rc1; let td1 := s.totalDebt - loss1 - wd1
  let need2 := if val1 > bal1 then min (val1 - bal1) s.strat2Debt else 0
  let loss2 := min need2 s.strat2WithdrawLoss; let wd2 := need2 - loss2; let rc2 := ratioReduction loss2 dr1 td1 s.strat2DebtRatio
  let totLoss := loss1 + loss2; let val2 := val1 - loss2; let bal2 := bal1 + wd2; let valF := min val2 bal2
  let sharesF := if val2 > bal2 then min maxShares (sharesForAmount s (valF + totLoss)) else maxShares
  if totLoss > maxLoss * (valF + totLoss) / MAX_BPS then .error (.Revert "maxLoss exceeded")  -- `Vault.vy:1155`
  else .ok { s with totalIdle := bal2 - valF, totalDebt := td1 - loss2 - wd2, totalSupply := s.totalSupply - sharesF,
                    debtRatio := dr1 - rc2, strat1Debt := s.strat1Debt - loss1 - wd1, strat2Debt := s.strat2Debt - loss2 - wd2,
                    strat1DebtRatio := s.strat1DebtRatio - rc1, strat2DebtRatio := s.strat2DebtRatio - rc2,
                    userShares := updAcc s.userShares caller (s.userShares caller - sharesF) }

/-- Subsystem A: raw user actions (`deposit` `L875-939`, `withdraw` `L1028-1167`, `transfer` `L661-688`). -/
def stepUser (s : YearnV2World) (act : UserAction) : RuntimeResult YearnV2World :=
  match act with
  | .deposit caller amount =>
      if s.emergencyShutdown then .error (.Revert "emergencyShutdown")                      -- `Vault.vy:909`
      else if totalAssets s + amount > s.depositLimit then .error (.Revert "depositLimit")  -- `Vault.vy:923`
      else if amount == 0 then .error (.Revert "zero amount")                               -- `Vault.vy:926`
      else if s.totalSupply > 0 && freeFunds s == 0 then .error (.Revert "no free funds")   -- `Vault.vy:861`
      else
        let shares := issueSharesCalc s amount
        if shares == 0 then .error (.Revert "zero shares")                                  -- `Vault.vy:865`
        else .ok { s with totalIdle := s.totalIdle + deliveredAmount s.asset amount, totalSupply := s.totalSupply + shares,
                          userShares := updAcc s.userShares caller (s.userShares caller + shares) }
  | .withdraw caller maxShares maxLoss =>
      if maxLoss > MAX_BPS then .error (.Revert "maxLoss > MAX_BPS")                        -- `Vault.vy:1082`
      else if maxShares > s.userShares caller then .error (.Revert "insufficient shares")   -- `Vault.vy:1089`
      else if maxShares == 0 then .error (.Revert "zero shares")                            -- `Vault.vy:1092`
      else
        let val0 := shareValue s maxShares
        if val0 ≤ s.totalIdle then
          .ok { s with totalIdle := s.totalIdle - val0, totalSupply := s.totalSupply - maxShares,
                       userShares := updAcc s.userShares caller (s.userShares caller - maxShares) }
        else execWithdrawQueue s caller maxShares maxLoss val0
  | .transfer sender recipient amount =>
      if amount > s.userShares sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else .ok { s with userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount)) recipient (s.userShares recipient + amount) }

/-- Subsystem B: raw strategy `report` (`L1691-1808`), `setEmergencyShutdown` (`L537-563`), `setLockedProfitDegradation` (`L460-471`), time. -/
def stepStrategyGov (s : YearnV2World) (act : StrategyGovAction) : RuntimeResult YearnV2World :=
  match act with
  | .report sid gain loss debtPayment credit =>
      let curDebt  := match sid with | .strat1 => s.strat1Debt      | .strat2 => s.strat2Debt
      let curRatio := match sid with | .strat1 => s.strat1DebtRatio | .strat2 => s.strat2DebtRatio
      if loss > curDebt then .error (.Revert "loss > strategy debt")                        -- `Vault.vy:1009`
      else if debtPayment > curDebt - loss then .error (.Revert "debtPayment > debt")       -- `Vault.vy:1748`
      else
        let totalAvail := gain + debtPayment
        if totalAvail < credit && credit - totalAvail > s.totalIdle then .error (.Revert "insufficient idle for credit") -- `L1771`
        else
          let rc := ratioReduction loss s.debtRatio s.totalDebt curRatio
          let newIdle := if totalAvail < credit then s.totalIdle - (credit - totalAvail) else s.totalIdle + (totalAvail - credit)
          let lpBefore := calculateLockedProfit s + gain; let newLP := if lpBefore > loss then lpBefore - loss else 0 -- `L1780-1784`
          .ok { s with totalIdle := newIdle, totalDebt := s.totalDebt - loss - debtPayment + credit,
                       debtRatio := s.debtRatio - rc, lockedProfit := newLP, lastReport := s.now,
                       strat1Debt := match sid with | .strat1 => s.strat1Debt - loss - debtPayment + credit | .strat2 => s.strat1Debt,
                       strat2Debt := match sid with | .strat1 => s.strat2Debt | .strat2 => s.strat2Debt - loss - debtPayment + credit,
                       strat1DebtRatio := match sid with | .strat1 => s.strat1DebtRatio - rc | .strat2 => s.strat1DebtRatio,
                       strat2DebtRatio := match sid with | .strat1 => s.strat2DebtRatio | .strat2 => s.strat2DebtRatio - rc }
  | .setEmergencyShutdown active => .ok { s with emergencyShutdown := active }
  | .setLockedProfitDegradation deg => if deg > WAD then .error (.Revert "degradation > DEGRADATION_COEFFICIENT") else .ok { s with lockedProfitDegradation := deg }
  | .advanceTime dt => .ok { s with now := s.now + dt }
def YearnV2GlobalInv (s : YearnV2World) : Prop :=
  s.totalSupply = sumAcc s.userShares ∧ s.totalDebt = s.strat1Debt + s.strat2Debt ∧
  s.debtRatio = s.strat1DebtRatio + s.strat2DebtRatio ∧ s.debtRatio ≤ MAX_BPS

private theorem sumAcc_updAcc (f : YearnV2Account → Nat) (a : YearnV2Account) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem sumAcc_sub_add (f : YearnV2Account → Nat) (a b : YearnV2Account) (amt : Nat) (hle : amt ≤ f a) (hne : a ≠ b) :
    sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
private theorem ratioReduction_le_strat (loss dr td sr : Nat) : ratioReduction loss dr td sr ≤ sr := by
  unfold ratioReduction; split
  · exact Nat.min_le_right _ _
  · omega
private theorem withdraw_update_preserves_inv (s : YearnV2World) (caller : YearnV2Account)
    (idle' loss1 wd1 loss2 wd2 rc1 rc2 sh : Nat) (hInv : YearnV2GlobalInv s)
    (hSh : sh ≤ s.userShares caller) (h1 : loss1 + wd1 ≤ s.strat1Debt) (h2 : loss2 + wd2 ≤ s.strat2Debt)
    (hr1 : rc1 ≤ s.strat1DebtRatio) (hr2 : rc2 ≤ s.strat2DebtRatio) :
    YearnV2GlobalInv
      { s with totalIdle := idle', totalDebt := s.totalDebt - loss1 - wd1 - loss2 - wd2,
               totalSupply := s.totalSupply - sh, debtRatio := s.debtRatio - rc1 - rc2,
               strat1Debt := s.strat1Debt - loss1 - wd1, strat2Debt := s.strat2Debt - loss2 - wd2,
               strat1DebtRatio := s.strat1DebtRatio - rc1, strat2DebtRatio := s.strat2DebtRatio - rc2,
               userShares := updAcc s.userShares caller (s.userShares caller - sh) } := by
  rcases hInv with ⟨hSup, hDebt, hDR, hDRMax⟩
  have hU := sumAcc_updAcc s.userShares caller (s.userShares caller - sh)
  simp only [YearnV2GlobalInv]; exact ⟨by omega, by omega, by omega, by omega⟩

theorem execWithdrawQueue_preserves_inv (s s' : YearnV2World) (caller : YearnV2Account)
    (maxShares maxLoss val0 : Nat) (hInv : YearnV2GlobalInv s) (hBal : maxShares ≤ s.userShares caller)
    (hStep : execWithdrawQueue s caller maxShares maxLoss val0 = .ok s') : YearnV2GlobalInv s' := by
  unfold execWithdrawQueue at hStep; dsimp only at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
  apply withdraw_update_preserves_inv s caller _ _ _ _ _ _ _ _ hInv
  · split <;> (try split) <;> omega
  · omega
  · split <;> omega
  · exact ratioReduction_le_strat _ _ _ _
  · exact ratioReduction_le_strat _ _ _ _

theorem stepUser_preserves_inv (s : YearnV2World) (act : UserAction) (s' : YearnV2World)
    (hInv : YearnV2GlobalInv s) (hStep : stepUser s act = .ok s') : YearnV2GlobalInv s' := by
  rcases hInv with ⟨hSup, hDebt, hDR, hDRMax⟩
  cases act with
  | deposit caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller + issueSharesCalc s amount)
      simp only [YearnV2GlobalInv]; exact ⟨by omega, hDebt, hDR, hDRMax⟩
  | withdraw caller maxShares maxLoss =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hIdle : shareValue s maxShares ≤ s.totalIdle
      · simp only [hIdle, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hU := sumAcc_updAcc s.userShares caller (s.userShares caller - maxShares)
        simp only [YearnV2GlobalInv]; exact ⟨by omega, hDebt, hDR, hDRMax⟩
      · simp only [hIdle, ↓reduceIte] at hStep
        exact execWithdrawQueue_preserves_inv s s' caller maxShares maxLoss _ ⟨hSup, hDebt, hDR, hDRMax⟩ (by omega) hStep
  | transfer sender recipient amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hDebt, hDR, hDRMax⟩
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hS := sumAcc_sub_add s.userShares sender recipient amount (by omega) hEqAcc
        simp only [YearnV2GlobalInv]; exact ⟨by omega, hDebt, hDR, hDRMax⟩

theorem stepStrategyGov_preserves_inv (s : YearnV2World) (act : StrategyGovAction) (s' : YearnV2World)
    (hInv : YearnV2GlobalInv s) (hStep : stepStrategyGov s act = .ok s') : YearnV2GlobalInv s' := by
  rcases hInv with ⟨hSup, hDebt, hDR, hDRMax⟩
  cases act with
  | report sid gain loss debtPayment credit =>
      cases sid with
      | strat1 =>
          simp only [stepStrategyGov] at hStep; rcases ite_err_eq_ok hStep with ⟨hLoss, hStep⟩
          rcases ite_err_eq_ok hStep with ⟨hDP, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          injection hStep with hEq; subst hEq
          have hrc := ratioReduction_le_strat loss s.debtRatio s.totalDebt s.strat1DebtRatio
          simp only [YearnV2GlobalInv]; exact ⟨hSup, by omega, by omega, by omega⟩
      | strat2 =>
          simp only [stepStrategyGov] at hStep; rcases ite_err_eq_ok hStep with ⟨hLoss, hStep⟩
          rcases ite_err_eq_ok hStep with ⟨hDP, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          injection hStep with hEq; subst hEq
          have hrc := ratioReduction_le_strat loss s.debtRatio s.totalDebt s.strat2DebtRatio
          simp only [YearnV2GlobalInv]; exact ⟨hSup, by omega, by omega, by omega⟩
  | setEmergencyShutdown active => simp only [stepStrategyGov] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hDebt, hDR, hDRMax⟩
  | setLockedProfitDegradation deg => simp only [stepStrategyGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSup, hDebt, hDR, hDRMax⟩
  | advanceTime dt => simp only [stepStrategyGov] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hDebt, hDR, hDRMax⟩

def yearnV2System (init : YearnV2World → Prop) : EvmSystem YearnV2World (Action2 UserAction StrategyGovAction) := compose2 init stepUser stepStrategyGov

/-- **Theorem 1 (Multi-Strategy Accounting Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepUser` and `stepStrategyGov`, `YearnV2GlobalInv` holds inductively. -/
theorem yearn_v2_solvency_inductive (init : YearnV2World → Prop) (hInit : ∀ s, init s → YearnV2GlobalInv s) :
    ∀ s, Reachable (yearnV2System init) s → YearnV2GlobalInv s :=
  compose2_inductive_invariant init YearnV2GlobalInv stepUser stepStrategyGov hInit stepUser_preserves_inv stepStrategyGov_preserves_inv

def witnessYearnV2State : YearnV2World :=
  { totalIdle := 20 * WAD, totalDebt := 80 * WAD, totalSupply := 100 * WAD, lockedProfit := 0,
    lockedProfitDegradation := 46 * 10 ^ 12, lastReport := 1000, now := 1000, depositLimit := 1000 * WAD,
    debtRatio := 8000, strat1Debt := 80 * WAD, strat2Debt := 0, strat1DebtRatio := 8000, strat2DebtRatio := 0,
    strat1WithdrawLoss := 5 * WAD, strat2WithdrawLoss := 0, emergencyShutdown := false,
    userShares := fun u => if u == .alice then 100 * WAD else 0, asset := Evm.Protocols.TokenRisk.specUsdc }
def witnessAfterLoss : YearnV2World := { witnessYearnV2State with totalDebt := 60 * WAD, strat1Debt := 60 * WAD, debtRatio := 6000, strat1DebtRatio := 6000 }
def witnessAfterShutdown : YearnV2World := { witnessAfterLoss with emergencyShutdown := true }

/-- **Theorem 2 (Counterexample — Strategy Loss Haircut, Default `maxLoss` Withdrawal Revert & Shutdown Halt)**:
    `report` loss cuts `totalAssets`/`pricePerShare` (`L1024-1025`), default `maxLoss = 1` BPS reverts (`L1155`),
    and `setEmergencyShutdown true` (`L538-563`) halts `deposit` (`L909`). -/
theorem counterexample_yearn_v2_loss_maxloss_and_shutdown_seam :
    ∃ sLoss sShut,
      YearnV2GlobalInv witnessYearnV2State ∧ totalAssets witnessYearnV2State = 100 * WAD ∧
      stepStrategyGov witnessYearnV2State (.report .strat1 0 (20 * WAD) 0 0) = .ok sLoss ∧
      YearnV2GlobalInv sLoss ∧ totalAssets sLoss = 80 * WAD ∧ pricePerShare sLoss < pricePerShare witnessYearnV2State ∧
      stepUser sLoss (.withdraw .alice (50 * WAD) 1) = .error (.Revert "maxLoss exceeded") ∧
      stepStrategyGov sLoss (.setEmergencyShutdown true) = .ok sShut ∧
      YearnV2GlobalInv sShut ∧ stepUser sShut (.deposit .bob (10 * WAD)) = .error (.Revert "emergencyShutdown") := by
  refine ⟨witnessAfterLoss, witnessAfterShutdown, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, rfl, ⟨by decide, by decide, by decide, by decide⟩, rfl⟩
  · simp [stepStrategyGov, witnessYearnV2State, witnessAfterLoss, ratioReduction, calculateLockedProfit, WAD]
  · simp [stepUser, execWithdrawQueue, witnessAfterLoss, witnessYearnV2State, shareValue, freeFunds, totalAssets, calculateLockedProfit, MAX_BPS, WAD]

end Evm.Protocols.YearnV2
