/-
  Evm/Protocols/YearnV3/Global.lean — Formal Verification of Yearn Finance V3 (`VaultV3.vy`, API 3.1.1)
  Audited Vyper (`/home/pgi/trading/audits/evm-next65/yearn/contracts/VaultV3.vy`):
    - Storage & constants (`L188-190, 231, 241-249, 281-289`), `_unlocked_shares`/`_total_supply`/`_total_assets` (`L423-505`)
    - `_deposit` (`L676-694`), `_redeem` (`L751-943`, revert `"insufficient assets in vault"` `L922`)
    - `_update_debt` (`L1001-1146`), `_process_report` (`L1150-1360`, immediate loss cut `L1300-1305`)
    - `setProfitMaxUnlockTime` (`L1537-1568`), external entrypoints (`L1696-2050`)
  Composes raw `stepUser` + `stepStrategyReport` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.YearnV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive YearnAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
inductive StratId where | strat1 | strat2 deriving DecidableEq, Repr, Inhabited
def WAD : Nat := 10 ^ 18
def MAX_BPS_EXTENDED : Nat := 1_000_000_000_000  -- `VaultV3.vy:190`
def MAX_UNLOCK_TIME : Nat := 31_556_952          -- `VaultV3.vy:1552` (1 year)

/-- Global Yearn V3 multi-strategy vault state (`VaultV3.vy:231-289`). -/
structure YearnV3World where
  totalIdle           : Nat                -- `self.total_idle` (`VaultV3.vy:249`)
  totalDebt           : Nat                -- `self.total_debt` (`VaultV3.vy:247`)
  totalSupply         : Nat                -- `self.total_supply` (`VaultV3.vy:245`, includes `balance_of[self]`)
  lockedProfitShares  : Nat                -- `self.balance_of[self]` (`VaultV3.vy:439, 1258`)
  profitUnlockTime    : Nat                -- `self.full_profit_unlock_date` (`VaultV3.vy:285`)
  profitUnlockingRate : Nat                -- `self.profit_unlocking_rate` (`VaultV3.vy:287`)
  profitMaxUnlockTime : Nat                -- `self.profit_max_unlock_time` (`VaultV3.vy:283`)
  lastProfitUpdate    : Nat                -- `self.last_profit_update` (`VaultV3.vy:289`)
  now                 : Nat                -- `block.timestamp`
  strat1Debt          : Nat                -- `strategies[strat1].current_debt` (`VaultV3.vy:231`)
  strat2Debt          : Nat                -- `strategies[strat2].current_debt` (`VaultV3.vy:231`)
  strat1Liquid        : Nat                -- `IStrategy(strat1).maxRedeem(self)` in assets (`VaultV3.vy:826`)
  strat2Liquid        : Nat                -- `IStrategy(strat2).maxRedeem(self)` in assets (`VaultV3.vy:826`)
  paused              : Bool               -- `self.paused` (`VaultV3.vy:281`)
  userShares          : YearnAccount → Nat -- `self.balance_of[u]` (`VaultV3.vy:241`)
  asset               : TokenSpec          -- Underlying ERC-20 (`VaultV3.vy:224`)

def sumAcc (f : YearnAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : YearnAccount → Nat) (a : YearnAccount) (v : Nat) : YearnAccount → Nat := fun x => if x == a then v else f x
def totalAssets (s : YearnV3World) : Nat := s.totalIdle + s.totalDebt  -- `_total_assets()` (`VaultV3.vy:456`)
def unlockedShares (s : YearnV3World) : Nat := -- `_unlocked_shares()` (`VaultV3.vy:423-441`)
  if s.profitUnlockTime > s.now then min s.lockedProfitShares (s.profitUnlockingRate * (s.now - s.lastProfitUpdate) / MAX_BPS_EXTENDED)
  else if s.profitUnlockTime != 0 then s.lockedProfitShares else 0
def effectiveTotalSupply (s : YearnV3World) : Nat := s.totalSupply - unlockedShares s  -- `_total_supply()` (`L446-448`)
def convertToAssetsDown (shares totAssets effSupply : Nat) : Nat := -- `_convert_to_assets` (`L460-477`)
  if shares == 0 then 0 else if effSupply == 0 then shares else (shares * totAssets) / effSupply
def convertToSharesDown (assets totAssets effSupply : Nat) : Nat := -- `_convert_to_shares` (`L481-505`, DOWN)
  if assets == 0 then 0 else if effSupply == 0 then assets else if totAssets == 0 then 0 else (assets * effSupply) / totAssets
def convertToSharesUp (assets totAssets effSupply : Nat) : Nat := -- `_convert_to_shares` (`L481-505`, UP)
  if assets == 0 then 0 else if effSupply == 0 then assets else if totAssets == 0 then 0 else (assets * effSupply + totAssets - 1) / totAssets

inductive UserAction where
  | deposit (caller : YearnAccount) (assets : Nat) | withdraw (caller : YearnAccount) (assets : Nat)
  | redeem (caller : YearnAccount) (shares : Nat) | transfer (sender recipient : YearnAccount) (amount : Nat)
  deriving DecidableEq, Repr
inductive StrategyReportAction where
  | updateDebt (sid : StratId) (targetDebt : Nat) | processReport (sid : StratId) (reportedAssets : Nat)
  | setProfitMaxUnlockTime (newTime : Nat) | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

/-- `_redeem` liquidity waterfall across `total_idle`, `strat1`, `strat2` (`VaultV3.vy:751-936`). -/
def execRedeem (s : YearnV3World) (caller : YearnAccount) (assets shares : Nat) : RuntimeResult YearnV3World :=
  if s.paused then .error (.Revert "paused")
  else if shares == 0 then .error (.Revert "no shares to redeem")
  else if assets == 0 then .error (.Revert "no assets to withdraw")
  else if shares > s.userShares caller then .error (.Revert "insufficient shares to redeem")
  else if assets ≤ s.totalIdle then
    .ok { s with totalIdle := s.totalIdle - assets, totalSupply := s.totalSupply - shares
                 userShares := updAcc s.userShares caller (s.userShares caller - shares) }
  else
    let pull1 := min (assets - s.totalIdle) (min s.strat1Debt s.strat1Liquid)
    let idle1 := s.totalIdle + pull1
    let pull2 := min (if assets > idle1 then assets - idle1 else 0) (min s.strat2Debt s.strat2Liquid)
    let idle2 := idle1 + pull2
    if idle2 < assets then .error (.Revert "insufficient assets in vault")  -- `VaultV3.vy:922`
    else .ok { s with totalIdle := idle2 - assets, totalDebt := s.totalDebt - pull1 - pull2, totalSupply := s.totalSupply - shares
                      strat1Debt := s.strat1Debt - pull1, strat2Debt := s.strat2Debt - pull2
                      strat1Liquid := s.strat1Liquid - pull1, strat2Liquid := s.strat2Liquid - pull2
                      userShares := updAcc s.userShares caller (s.userShares caller - shares) }

/-- Subsystem A: raw ERC-4626/ERC-20 user actions (`VaultV3.vy:676-694, 751-943, 1864-1962`). -/
def stepUser (s : YearnV3World) (act : UserAction) : RuntimeResult YearnV3World :=
  match act with
  | .deposit caller assets =>
      if s.paused then .error (.Revert "paused")
      else if assets == 0 then .error (.Revert "cannot deposit zero")
      else
        let shares := convertToSharesDown assets (totalAssets s) (effectiveTotalSupply s)
        if shares == 0 then .error (.Revert "cannot mint zero")
        else .ok { s with totalIdle := s.totalIdle + deliveredAmount s.asset assets, totalSupply := s.totalSupply + shares
                          userShares := updAcc s.userShares caller (s.userShares caller + shares) }
  | .withdraw caller assets => execRedeem s caller assets (convertToSharesUp assets (totalAssets s) (effectiveTotalSupply s))
  | .redeem caller shares => execRedeem s caller (convertToAssetsDown shares (totalAssets s) (effectiveTotalSupply s)) shares
  | .transfer sender recipient amount =>
      if amount > s.userShares sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else .ok { s with userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount)) recipient (s.userShares recipient + amount) }

/-- Subsystem B: raw strategy debt allocation, report processing & profit unlock (`VaultV3.vy:1001-1360, 1537-1568`). -/
def stepStrategyReport (s : YearnV3World) (act : StrategyReportAction) : RuntimeResult YearnV3World :=
  match act with
  | .updateDebt sid targetDebt =>
      let curDebt := match sid with | .strat1 => s.strat1Debt | .strat2 => s.strat2Debt
      let curLiq  := match sid with | .strat1 => s.strat1Liquid | .strat2 => s.strat2Liquid
      if targetDebt == curDebt then .error (.Revert "new debt equals current debt")
      else if targetDebt > curDebt then
        let delta := min (targetDebt - curDebt) s.totalIdle
        .ok { s with totalIdle := s.totalIdle - delta, totalDebt := s.totalDebt + delta
                     strat1Debt := if sid == .strat1 then s.strat1Debt + delta else s.strat1Debt
                     strat2Debt := if sid == .strat2 then s.strat2Debt + delta else s.strat2Debt }
      else
        let delta := min (curDebt - targetDebt) curLiq
        .ok { s with totalIdle := s.totalIdle + delta, totalDebt := s.totalDebt - delta
                     strat1Debt := if sid == .strat1 then s.strat1Debt - delta else s.strat1Debt
                     strat2Debt := if sid == .strat2 then s.strat2Debt - delta else s.strat2Debt
                     strat1Liquid := if sid == .strat1 then s.strat1Liquid - delta else s.strat1Liquid
                     strat2Liquid := if sid == .strat2 then s.strat2Liquid - delta else s.strat2Liquid }
  | .processReport sid reportedAssets =>
      let curDebt := match sid with | .strat1 => s.strat1Debt | .strat2 => s.strat2Debt
      let unl := unlockedShares s; let eff := effectiveTotalSupply s
      if reportedAssets > curDebt then
        let gain := reportedAssets - curDebt
        let toLock := if s.profitMaxUnlockTime != 0 then convertToSharesDown gain (totalAssets s) eff else 0
        let newLocked := s.lockedProfitShares + toLock - min (s.lockedProfitShares + toLock) unl
        let newSupply := s.totalSupply + toLock - min (s.lockedProfitShares + toLock) unl
        let newRate := if newLocked > 0 && s.profitMaxUnlockTime > 0 then newLocked * MAX_BPS_EXTENDED / s.profitMaxUnlockTime else 0
        .ok { s with totalDebt := s.totalDebt + gain, totalSupply := newSupply, lockedProfitShares := newLocked
                     profitUnlockingRate := newRate, lastProfitUpdate := s.now
                     profitUnlockTime := if newLocked > 0 then s.now + s.profitMaxUnlockTime else 0
                     strat1Debt := if sid == .strat1 then s.strat1Debt + gain else s.strat1Debt
                     strat2Debt := if sid == .strat2 then s.strat2Debt + gain else s.strat2Debt }
      else
        let loss := curDebt - reportedAssets
        let toBurnReq := if loss > 0 then convertToSharesUp loss (totalAssets s) eff else 0
        let toBurn := min (toBurnReq + unl) s.lockedProfitShares
        let newLocked := s.lockedProfitShares - toBurn
        .ok { s with totalDebt := s.totalDebt - loss, totalSupply := s.totalSupply - toBurn, lockedProfitShares := newLocked
                     profitUnlockTime := if newLocked == 0 then 0 else s.profitUnlockTime
                     strat1Debt := if sid == .strat1 then s.strat1Debt - loss else s.strat1Debt
                     strat2Debt := if sid == .strat2 then s.strat2Debt - loss else s.strat2Debt }
  | .setProfitMaxUnlockTime newTime =>
      if newTime > MAX_UNLOCK_TIME then .error (.Revert "profit unlock time too long")
      else if newTime == 0 then
        .ok { s with totalSupply := s.totalSupply - s.lockedProfitShares, lockedProfitShares := 0
                     profitUnlockingRate := 0, profitUnlockTime := 0, profitMaxUnlockTime := 0 }
      else .ok { s with profitMaxUnlockTime := newTime }
  | .advanceTime dt => .ok { s with now := s.now + dt }

/-- Global multi-strategy solvency & share-conservation invariant. -/
def YearnV3GlobalInv (s : YearnV3World) : Prop :=
  s.totalSupply = sumAcc s.userShares + s.lockedProfitShares ∧ s.totalDebt = s.strat1Debt + s.strat2Debt

theorem unlockedShares_le_locked (s : YearnV3World) : unlockedShares s ≤ s.lockedProfitShares := by
  unfold unlockedShares; split
  · exact Nat.min_le_left _ _
  · split <;> omega

private theorem sumAcc_updAcc (f : YearnAccount → Nat) (a : YearnAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem sumAcc_sub_add (f : YearnAccount → Nat) (a b : YearnAccount) (amt : Nat) (hle : amt ≤ f a) (hne : a ≠ b) :
    sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem execRedeem_preserves_inv (s s' : YearnV3World) (caller : YearnAccount) (assets shares : Nat)
    (hInv : YearnV3GlobalInv s) (hStep : execRedeem s caller assets shares = .ok s') : YearnV3GlobalInv s' := by
  rcases hInv with ⟨hSup, hDebt⟩; simp only [execRedeem] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
  have hU := sumAcc_updAcc s.userShares caller (s.userShares caller - shares)
  by_cases hIdle : assets ≤ s.totalIdle
  · simp only [hIdle, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; simp only [YearnV3GlobalInv]; exact ⟨by omega, hDebt⟩
  · simp only [hIdle, ↓reduceIte] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq; simp only [YearnV3GlobalInv]; constructor <;> omega

theorem stepUser_preserves_inv (s : YearnV3World) (act : UserAction) (s' : YearnV3World)
    (hInv : YearnV3GlobalInv s) (hStep : stepUser s act = .ok s') : YearnV3GlobalInv s' := by
  cases act with
  | deposit caller assets =>
      rcases hInv with ⟨hSup, hDebt⟩; simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller + convertToSharesDown assets (totalAssets s) (effectiveTotalSupply s))
      simp only [YearnV3GlobalInv]; exact ⟨by omega, hDebt⟩
  | withdraw caller assets => exact execRedeem_preserves_inv s s' caller assets _ hInv hStep
  | redeem caller shares => exact execRedeem_preserves_inv s s' caller _ shares hInv hStep
  | transfer sender recipient amount =>
      rcases hInv with ⟨hSup, hDebt⟩; simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hDebt⟩
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hS := sumAcc_sub_add s.userShares sender recipient amount (by omega) hEqAcc
        simp only [YearnV3GlobalInv]; exact ⟨by omega, hDebt⟩

theorem stepStrategyReport_preserves_inv (s : YearnV3World) (act : StrategyReportAction) (s' : YearnV3World)
    (hInv : YearnV3GlobalInv s) (hStep : stepStrategyReport s act = .ok s') : YearnV3GlobalInv s' := by
  rcases hInv with ⟨hSup, hDebt⟩
  cases act with
  | updateDebt sid targetDebt =>
      simp only [stepStrategyReport] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases sid <;> (dsimp only at hStep; split at hStep <;> (injection hStep with hEq; subst hEq; simp [YearnV3GlobalInv]; exact ⟨hSup, by omega⟩))
  | processReport sid reportedAssets =>
      simp only [stepStrategyReport] at hStep
      cases sid <;> (dsimp only at hStep; split at hStep <;> (injection hStep with hEq; subst hEq; simp [YearnV3GlobalInv]; constructor <;> omega))
  | setProfitMaxUnlockTime newTime =>
      simp only [stepStrategyReport] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      split at hStep <;> (injection hStep with hEq; subst hEq; simp only [YearnV3GlobalInv]; exact ⟨by omega, hDebt⟩)
  | advanceTime dt => simp only [stepStrategyReport] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hDebt⟩

def yearnV3System (init : YearnV3World → Prop) : EvmSystem YearnV3World (Action2 UserAction StrategyReportAction) :=
  compose2 init stepUser stepStrategyReport

/-- **Theorem 1 (Multi-Strategy Accounting Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepUser` and `stepStrategyReport`, `totalSupply` equals
    `sumAcc userShares + lockedProfitShares` and `totalDebt = strat1Debt + strat2Debt`. -/
theorem yearnv3_solvency_inductive (init : YearnV3World → Prop) (hInit : ∀ s, init s → YearnV3GlobalInv s) :
    ∀ s, Reachable (yearnV3System init) s → YearnV3GlobalInv s :=
  compose2_inductive_invariant init YearnV3GlobalInv stepUser stepStrategyReport
    hInit stepUser_preserves_inv stepStrategyReport_preserves_inv

/-- Concrete witness: Alice holds 100 WAD shares; 20 WAD idle + 80 WAD in illiquid Strategy 1 (`strat1Liquid = 0`). -/
def witnessYearnV3State : YearnV3World :=
  { totalIdle := 20 * WAD, totalDebt := 80 * WAD, totalSupply := 100 * WAD, lockedProfitShares := 0
    profitUnlockTime := 0, profitUnlockingRate := 0, profitMaxUnlockTime := 86400, lastProfitUpdate := 0
    now := 1000, strat1Debt := 80 * WAD, strat2Debt := 0, strat1Liquid := 0, strat2Liquid := 0
    paused := false, userShares := fun u => if u == .alice then 100 * WAD else 0
    asset := Evm.Protocols.TokenRisk.specUsdc }

/-- **Theorem 2 (Counterexample — Immediate Strategy Loss Cut & Illiquid Debt Withdrawal Revert Seam)**:
    `process_report` with `loss = 30 WAD` immediately cuts `totalAssets` from `100 WAD` to `70 WAD`
    (`VaultV3.vy:1300-1304`), and `withdraw` of `50 WAD > totalIdle = 20 WAD` reverts (`L922`) when debt is illiquid. -/
theorem counterexample_yearnv3_strategy_loss_and_illiquidity_seam :
    ∃ sLoss,
      YearnV3GlobalInv witnessYearnV3State ∧ totalAssets witnessYearnV3State = 100 * WAD ∧
      stepStrategyReport witnessYearnV3State (.processReport .strat1 (50 * WAD)) = .ok sLoss ∧
      YearnV3GlobalInv sLoss ∧ totalAssets sLoss = 70 * WAD ∧
      totalAssets sLoss < totalAssets witnessYearnV3State ∧ sLoss.totalIdle < 50 * WAD ∧
      stepUser sLoss (.withdraw .alice (50 * WAD)) = .error (.Revert "insufficient assets in vault") := by
  refine ⟨{ witnessYearnV3State with totalDebt := 50 * WAD, strat1Debt := 50 * WAD },
    ⟨by decide, by decide⟩, by decide, rfl, ⟨by decide, by decide⟩, by decide, by decide, by decide, rfl⟩

end Evm.Protocols.YearnV3
