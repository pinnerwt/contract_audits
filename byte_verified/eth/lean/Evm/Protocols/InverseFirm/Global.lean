/-
  Evm/Protocols/InverseFirm/Global.lean — Formal Verification of Inverse Finance FiRM
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/inverse-firm/src/`):
    `Market.sol` (32-688), `DBR.sol` (9-393), `escrows/SimpleERC20Escrow.sol` (16-56), `Oracle.sol` (16-167).
  Composes raw subsystems (`stepUser` + `stepKeeper`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.InverseFirm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def BPS : Nat := 10_000                          -- `Market.sol:70, 344, 627, 657`
def ONE_ETHER : Nat := 1_000_000_000_000_000_000 -- `Market.sol:323, 334, 368, 659`
def SECONDS_PER_YEAR : Nat := 31_536_000         -- `365 days` (`DBR.sol:123, 136, 288`)
inductive FirmAccount where | alice | bob | liquidator | gov deriving DecidableEq, Repr, Inhabited
def updAcc (f : FirmAccount → Nat) (a : FirmAccount) (v : Nat) : FirmAccount → Nat := fun x => if x == a then v else f x
def sumAcc (f : FirmAccount → Nat) : Nat := f .alice + f .bob + f .liquidator + f .gov
/-- Global Inverse Finance FiRM state (`Market.sol:34-55`, `DBR.sol:14-28`, `Oracle.sol:25-26`, `SimpleERC20Escrow.sol:17-47`). -/
structure InverseFirmWorld where
  escrowBalance : FirmAccount → Nat             -- `escrows[user].balance()` (`Market.sol:53, 333`)
  totalEscrow : Nat                             -- aggregate collateral across isolated per-user escrows
  debts : FirmAccount → Nat                     -- `Market.debts[user]` (`Market.sol:54`) & `DBR.debts[user]` (`DBR.sol:26`)
  totalDebt : Nat                               -- `Market.totalDebt` (`Market.sol:50`)
  dbrBalances : FirmAccount → Nat               -- `DBR.balances[user]` (`DBR.sol:19`)
  dbrDueAccrued : FirmAccount → Nat             -- `DBR.dueTokensAccrued[user]` (`DBR.sol:27`)
  dbrLastUpdated : FirmAccount → Nat            -- `DBR.lastUpdated[user]` (`DBR.sol:28`)
  dbrTotalSupply : Nat                          -- `DBR._totalSupply` (`DBR.sol:14`)
  dbrTotalDueAccrued : Nat                      -- `DBR.totalDueTokensAccrued` (`DBR.sol:17`)
  timestamp : Nat                               -- `block.timestamp`
  feedPrice : Nat                               -- `Oracle.getNormalizedPrice` (`Oracle.sol:136-150`)
  todaysLow : Nat                               -- `Oracle.dailyLows[token][day]` (`Oracle.sol:26, 108`)
  yesterdaysLow : Nat                           -- `Oracle.dailyLows[token][day - 1]` (`Oracle.sol:26, 117`)
  collateralFactorBps : Nat                     -- `Market.collateralFactorBps` (`Market.sol:43`)
  replenishmentPriceBps : Nat                   -- `DBR.replenishmentPriceBps` (`DBR.sol:18`)
  replenishmentIncentiveBps : Nat               -- `Market.replenishmentIncentiveBps` (`Market.sol:44`)
  liquidationIncentiveBps : Nat                 -- `Market.liquidationIncentiveBps` (`Market.sol:45`)
  liquidationFeeBps : Nat                       -- `Market.liquidationFeeBps` (`Market.sol:46`)
  liquidationFactorBps : Nat                    -- `Market.liquidationFactorBps` (`Market.sol:47`)
  borrowPaused : Bool                           -- `Market.borrowPaused` (`Market.sol:49`)
  collateral : TokenSpec                        -- `Market.collateral` (`Market.sol:41`)
  dola : TokenSpec                              -- `Market.dola` (`Market.sol:40`)

/-- Verbatim pessimistic 2-day daily-low oracle (`Oracle.sol:102-129`) & DBR accrual (`DBR.sol:121-139, 285-295`). -/
def effectiveTodaysLow (s : InverseFirmWorld) : Nat :=
  if s.todaysLow == 0 || s.feedPrice < s.todaysLow then s.feedPrice else s.todaysLow
def pessimisticPrice (s : InverseFirmWorld) : Nat :=
  let tLow := effectiveTodaysLow s
  if s.collateralFactorBps == 0 then s.feedPrice
  else let newBorrowPower := (s.feedPrice * s.collateralFactorBps) / BPS
    let twoDayLow := if tLow > s.yesterdaysLow && s.yesterdaysLow > 0 then s.yesterdaysLow else tLow
    if twoDayLow > 0 && newBorrowPower > twoDayLow then
      let dampened := (twoDayLow * BPS) / s.collateralFactorBps
      if dampened < s.feedPrice then dampened else s.feedPrice
    else s.feedPrice
def dbrAccruedDelta (s : InverseFirmWorld) (u : FirmAccount) : Nat :=
  if s.timestamp ≤ s.dbrLastUpdated u then 0 else ((s.timestamp - s.dbrLastUpdated u) * s.debts u) / SECONDS_PER_YEAR
def dbrDeficitOf (s : InverseFirmWorld) (u : FirmAccount) : Nat :=
  let due := s.dbrDueAccrued u + dbrAccruedDelta s u
  if due < s.dbrBalances u then 0 else due - s.dbrBalances u
def accrueDbr (s : InverseFirmWorld) (u : FirmAccount) : InverseFirmWorld :=
  if s.dbrLastUpdated u == s.timestamp then s
  else if dbrAccruedDelta s u > 0 || s.dbrLastUpdated u == 0 then
    { s with dbrDueAccrued := updAcc s.dbrDueAccrued u (s.dbrDueAccrued u + dbrAccruedDelta s u)
             dbrTotalDueAccrued := s.dbrTotalDueAccrued + dbrAccruedDelta s u
             dbrLastUpdated := updAcc s.dbrLastUpdated u s.timestamp }
  else s

/-- Verbatim collateral value, credit limit, withdrawal limit, and liquidation helpers (`Market.sol:331-371, 658-678`). -/
def collateralValue (s : InverseFirmWorld) (u : FirmAccount) : Nat := (s.escrowBalance u * pessimisticPrice s) / ONE_ETHER
def creditLimit (s : InverseFirmWorld) (u : FirmAccount) : Nat := (collateralValue s u * s.collateralFactorBps) / BPS
def withdrawalLimit (s : InverseFirmWorld) (u : FirmAccount) : Nat :=
  let bal := s.escrowBalance u
  if bal == 0 then 0 else let debt := s.debts u
    if debt == 0 then bal else if s.collateralFactorBps == 0 then 0 else let p := pessimisticPrice s
      if p == 0 then 0 else let minCol := (((debt * ONE_ETHER) / p) * BPS) / s.collateralFactorBps
        if bal ≤ minCol then 0 else bal - minCol
def liqRewardOf (s : InverseFirmWorld) (repaidDebt : Nat) : Nat :=
  let base := (repaidDebt * ONE_ETHER) / pessimisticPrice s
  base + (base * s.liquidationIncentiveBps) / BPS
def liqActualFeeOf (s : InverseFirmWorld) (u : FirmAccount) (repaidDebt : Nat) : Nat :=
  if s.liquidationFeeBps > 0 then
    if s.escrowBalance u - liqRewardOf s repaidDebt ≥ ((repaidDebt * ONE_ETHER) / pessimisticPrice s * s.liquidationFeeBps) / BPS
    then ((repaidDebt * ONE_ETHER) / pessimisticPrice s * s.liquidationFeeBps) / BPS
    else s.escrowBalance u - liqRewardOf s repaidDebt
  else 0

inductive UserAction where
  | deposit (u : FirmAccount) (amt : Nat) | withdraw (u : FirmAccount) (amt : Nat)
  | borrow (u : FirmAccount) (amt : Nat)  | repay (u : FirmAccount) (amt : Nat) deriving DecidableEq, Repr
inductive KeeperAction where
  | advanceTime (dt newPrice : Nat) (rollDay : Bool) | mintDbr (u : FirmAccount) (amt : Nat)
  | forceReplenish (u : FirmAccount) (amt : Nat)     | liquidate (u : FirmAccount) (repaidDebt : Nat) deriving DecidableEq, Repr

/-- Raw borrower/escrow subsystem (`Market.sol:286-293, 397-409, 468-475, 589-603`, `DBR.sol:303-320`). -/
def stepUser (s : InverseFirmWorld) (act : UserAction) : RuntimeResult InverseFirmWorld := match act with
  | .deposit u amt => .ok { s with escrowBalance := updAcc s.escrowBalance u (s.escrowBalance u + amt), totalEscrow := s.totalEscrow + amt }
  | .withdraw u amt =>
      if withdrawalLimit s u < amt then .error (.Revert "Insufficient withdrawal limit")
      else if dbrDeficitOf s u > 0 then .error (.Revert "Can't withdraw with DBR deficit")
      else if s.escrowBalance u < amt then .error .InsufficientBalance
      else .ok { s with escrowBalance := updAcc s.escrowBalance u (s.escrowBalance u - amt), totalEscrow := s.totalEscrow - amt, todaysLow := effectiveTodaysLow s }
  | .borrow u amt =>
      if s.borrowPaused then .error (.Revert "Borrowing is paused")
      else if creditLimit s u < s.debts u + amt then .error (.Revert "Exceeded credit limit")
      else if dbrDeficitOf (accrueDbr s u) u > 0 then .error (.Revert "DBR Deficit")
      else let s1 := accrueDbr s u; .ok { s1 with debts := updAcc s1.debts u (s1.debts u + amt), totalDebt := s1.totalDebt + amt, todaysLow := effectiveTodaysLow s }
  | .repay u amt =>
      if s.debts u < amt then .error (.Revert "Repayment greater than debt")
      else let s1 := accrueDbr s u; .ok { s1 with debts := updAcc s1.debts u (s1.debts u - amt), totalDebt := s1.totalDebt - amt }

/-- Raw keeper, oracle, DBR replenishment, and liquidation subsystem (`Market.sol:623-680`, `DBR.sol:328-369`, `Oracle.sol:102-129`). -/
def stepKeeper (s : InverseFirmWorld) (act : KeeperAction) : RuntimeResult InverseFirmWorld := match act with
  | .advanceTime dt newPrice rollDay =>
      .ok { s with timestamp := s.timestamp + dt, feedPrice := newPrice, yesterdaysLow := if rollDay then s.todaysLow else s.yesterdaysLow, todaysLow := if rollDay then 0 else s.todaysLow }
  | .mintDbr u amt => .ok { s with dbrBalances := updAcc s.dbrBalances u (s.dbrBalances u + amt), dbrTotalSupply := s.dbrTotalSupply + amt }
  | .forceReplenish u amt =>
      if dbrDeficitOf s u == 0 then .error (.Revert "No DBR deficit")
      else if amt > dbrDeficitOf s u then .error (.Revert "Amount > deficit")
      else if (collateralValue s u * (BPS - s.liquidationIncentiveBps - s.liquidationFeeBps)) / BPS < s.debts u + (amt * s.replenishmentPriceBps) / BPS then .error (.Revert "Exceeded collateral value")
      else let s1 := accrueDbr s u
        .ok { s1 with debts := updAcc s1.debts u (s1.debts u + (amt * s.replenishmentPriceBps) / BPS), totalDebt := s1.totalDebt + (amt * s.replenishmentPriceBps) / BPS
                      dbrBalances := updAcc s1.dbrBalances u (s1.dbrBalances u + amt), dbrTotalSupply := s1.dbrTotalSupply + amt, todaysLow := effectiveTodaysLow s }
  | .liquidate u repaidDebt =>
      if repaidDebt == 0 then .error (.Revert "Must repay positive debt")
      else if creditLimit s u ≥ s.debts u then .error (.Revert "User debt is healthy")
      else if repaidDebt > (s.debts u * s.liquidationFactorBps) / BPS then .error (.Revert "Exceeded liquidation factor")
      else if pessimisticPrice s == 0 then .error (.Revert "Zero price")
      else if s.escrowBalance u < liqRewardOf s repaidDebt then .error .InsufficientBalance
      else let s1 := accrueDbr s u
        .ok { s1 with debts := updAcc s1.debts u (s1.debts u - repaidDebt), totalDebt := s1.totalDebt - repaidDebt
                      escrowBalance := updAcc s1.escrowBalance u (s.escrowBalance u - liqRewardOf s repaidDebt - liqActualFeeOf s u repaidDebt)
                      totalEscrow := s1.totalEscrow - (liqRewardOf s repaidDebt + liqActualFeeOf s u repaidDebt), todaysLow := effectiveTodaysLow s }

/-- **Inverse Finance FiRM Global Invariant**: exact conservation of isolated escrows, DOLA debt, DBR supply, & DBR due-tokens. -/
def InverseFirmGlobalInv (s : InverseFirmWorld) : Prop :=
  sumAcc s.escrowBalance = s.totalEscrow ∧ sumAcc s.debts = s.totalDebt ∧
  sumAcc s.dbrBalances = s.dbrTotalSupply ∧ sumAcc s.dbrDueAccrued = s.dbrTotalDueAccrued ∧
  s.collateralFactorBps < BPS ∧ s.liquidationIncentiveBps + s.liquidationFeeBps < BPS ∧
  s.liquidationFactorBps ≤ BPS ∧ s.collateral.flags.feeBps = 0 ∧ s.dola.flags.feeBps = 0
def inverseFirmSystem (init : InverseFirmWorld → Prop) : EvmSystem InverseFirmWorld (Action2 UserAction KeeperAction) :=
  compose2 init stepUser stepKeeper
private theorem sum_upd (f : FirmAccount → Nat) (a : FirmAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v ∧ f a ≤ sumAcc f := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem accrueDbr_preserves_inv (s : InverseFirmWorld) (u : FirmAccount)
    (hInv : InverseFirmGlobalInv s) : InverseFirmGlobalInv (accrueDbr s u) := by
  rcases hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩; unfold accrueDbr; split
  · exact ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
  · split
    · simp only [InverseFirmGlobalInv]; have ⟨h1, _⟩ := sum_upd s.dbrDueAccrued u (s.dbrDueAccrued u + dbrAccruedDelta s u)
      exact ⟨hE, hD, hB, by omega, hCF, hLiq, hLF, hColF, hDolaF⟩
    · exact ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
private theorem accrueDbr_fields (s : InverseFirmWorld) (u : FirmAccount) :
    (accrueDbr s u).escrowBalance = s.escrowBalance ∧ (accrueDbr s u).totalEscrow = s.totalEscrow ∧
    (accrueDbr s u).debts = s.debts ∧ (accrueDbr s u).totalDebt = s.totalDebt := by
  unfold accrueDbr; split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem stepUser_preserves_inv (s : InverseFirmWorld) (act : UserAction) (s' : InverseFirmWorld)
    (hInv : InverseFirmGlobalInv s) (hStep : stepUser s act = .ok s') : InverseFirmGlobalInv s' := by
  cases act with
  | deposit u amt =>
      rcases hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩; simp only [stepUser] at hStep; injection hStep with hEq; subst hEq; simp only [InverseFirmGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.escrowBalance u (s.escrowBalance u + amt); exact ⟨by omega, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
  | withdraw u amt =>
      rcases hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩; simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [InverseFirmGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.escrowBalance u (s.escrowBalance u - amt); exact ⟨by omega, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
  | borrow u amt =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [InverseFirmGlobalInv]; rcases accrueDbr_preserves_inv s u hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
      have ⟨h1, _⟩ := sum_upd (accrueDbr s u).debts u ((accrueDbr s u).debts u + amt); exact ⟨hE, by omega, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
  | repay u amt =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩; injection hStep with hEq; subst hEq; simp only [InverseFirmGlobalInv]
      rcases accrueDbr_preserves_inv s u hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩; have hF := accrueDbr_fields s u
      have ⟨h1, hLe⟩ := sum_upd (accrueDbr s u).debts u ((accrueDbr s u).debts u - amt); exact ⟨hE, by simp only [hF.2.2.1, hF.2.2.2] at *; omega, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩

theorem stepKeeper_preserves_inv (s : InverseFirmWorld) (act : KeeperAction) (s' : InverseFirmWorld)
    (hInv : InverseFirmGlobalInv s) (hStep : stepKeeper s act = .ok s') : InverseFirmGlobalInv s' := by
  cases act with
  | advanceTime _ _ _ =>
      rcases hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩; simp only [stepKeeper] at hStep; injection hStep with hEq; subst hEq; exact ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
  | mintDbr u amt =>
      rcases hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩; simp only [stepKeeper] at hStep; injection hStep with hEq; subst hEq; simp only [InverseFirmGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.dbrBalances u (s.dbrBalances u + amt); exact ⟨hE, hD, by omega, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
  | forceReplenish u amt =>
      simp only [stepKeeper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [InverseFirmGlobalInv]; rcases accrueDbr_preserves_inv s u hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
      have ⟨h1, _⟩ := sum_upd (accrueDbr s u).debts u ((accrueDbr s u).debts u + (amt * s.replenishmentPriceBps) / BPS)
      have ⟨h2, _⟩ := sum_upd (accrueDbr s u).dbrBalances u ((accrueDbr s u).dbrBalances u + amt); exact ⟨hE, by omega, by omega, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩
  | liquidate u repaidDebt =>
      have hLFs : s.liquidationFactorBps ≤ BPS := hInv.2.2.2.2.2.2.1; simp only [stepKeeper] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hRepayLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hEscLe, hStep⟩; injection hStep with hEq; subst hEq; simp only [InverseFirmGlobalInv]
      rcases accrueDbr_preserves_inv s u hInv with ⟨hE, hD, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩; have hF := accrueDbr_fields s u
      have hRepLeDebt : repaidDebt ≤ s.debts u := by
        have hm := Nat.div_le_div_right (c := BPS) (Nat.mul_le_mul_left (s.debts u) hLFs)
        have hd : (s.debts u * BPS) / BPS = s.debts u := Nat.mul_div_left _ (by decide); omega
      have hFeeLe : liqActualFeeOf s u repaidDebt ≤ s.escrowBalance u - liqRewardOf s repaidDebt := by
        unfold liqActualFeeOf; split
        · split <;> omega
        · omega
      have ⟨hD1, hDLe⟩ := sum_upd (accrueDbr s u).debts u ((accrueDbr s u).debts u - repaidDebt)
      have ⟨hE1, hELe⟩ := sum_upd (accrueDbr s u).escrowBalance u (s.escrowBalance u - liqRewardOf s repaidDebt - liqActualFeeOf s u repaidDebt)
      exact ⟨by simp only [hF.1, hF.2.1] at *; omega, by simp only [hF.2.2.1, hF.2.2.2] at *; omega, hB, hDue, hCF, hLiq, hLF, hColF, hDolaF⟩

/-- **Inductive Inverse Finance FiRM Conservation & Isolation Theorem** (`compose2_inductive_invariant`). -/
theorem inverse_firm_accounting_inductive (init : InverseFirmWorld → Prop) (hInit : ∀ s, init s → InverseFirmGlobalInv s) :
    ∀ s, Reachable (inverseFirmSystem init) s → InverseFirmGlobalInv s :=
  compose2_inductive_invariant init InverseFirmGlobalInv stepUser stepKeeper hInit stepUser_preserves_inv stepKeeper_preserves_inv
/-- **Per-User Escrow Isolation Theorem**: liquidating `u` never touches any other user `v ≠ u`'s escrow. -/
theorem escrow_isolation_on_liquidate (s s' : InverseFirmWorld) (u v : FirmAccount) (repaidDebt : Nat)
    (hNe : v ≠ u) (hStep : stepKeeper s (.liquidate u repaidDebt) = .ok s') : s'.escrowBalance v = s.escrowBalance v := by
  simp only [stepKeeper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; have hF := accrueDbr_fields s u; have hBeq : (v == u) = false := by cases v <;> cases u <;> simp_all
  simp [updAcc, hBeq, hF.1]
def specDolaToken : TokenSpec := { tokenAddr := addr 0x8653, flags := {} }
def witnessFirmState : InverseFirmWorld := {
  escrowBalance := fun a => match a with | .alice => 1_000 | _ => 0, totalEscrow := 1_000
  debts := fun a => match a with | .alice => 800 | _ => 0, totalDebt := 800
  dbrBalances := fun _ => 0, dbrDueAccrued := fun _ => 0, dbrLastUpdated := fun _ => 1, dbrTotalSupply := 0, dbrTotalDueAccrued := 0
  timestamp := 1, feedPrice := ONE_ETHER, todaysLow := ONE_ETHER, yesterdaysLow := ONE_ETHER, collateralFactorBps := 8_000
  replenishmentPriceBps := 20_000, replenishmentIncentiveBps := 1_000, liquidationIncentiveBps := 1_000, liquidationFeeBps := 0
  liquidationFactorBps := 5_000, borrowPaused := false, collateral := specWeth, dola := specDolaToken }
def witnessS1 : InverseFirmWorld := { witnessFirmState with timestamp := 1 + SECONDS_PER_YEAR / 20 }
def witnessS2 : InverseFirmWorld := { witnessS1 with
  debts := updAcc witnessS1.debts .alice 880, totalDebt := 880, dbrBalances := updAcc witnessS1.dbrBalances .alice 40, dbrTotalSupply := 40
  dbrDueAccrued := updAcc witnessS1.dbrDueAccrued .alice 40, dbrTotalDueAccrued := 40, dbrLastUpdated := updAcc witnessS1.dbrLastUpdated .alice (1 + SECONDS_PER_YEAR / 20) }
def witnessS3 : InverseFirmWorld := { witnessS2 with
  debts := updAcc witnessS2.debts .alice 440, totalDebt := 440, escrowBalance := updAcc witnessS2.escrowBalance .alice 516, totalEscrow := 516 }
theorem witnessFirmState_valid : InverseFirmGlobalInv witnessFirmState := by refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

/-- **Real Seam / Counterexample (`forceReplenish` Pushing Healthy Borrower Over LTV into Liquidation)**
    (`Market.sol:623-635, 653-680`, `DBR.sol:134-139, 328-338`): With zero oracle price drop, Alice's `0` DBR accrues `40`
    deficit; `forceReplenish` checks `90%` (`Market.sol:630-631`) instead of `80%` `creditLimit`, raising debt to `880 > 800`,
    immediately exposing Alice to liquidation (`440` debt repaid, `484` collateral seized, leaving `516` collateral & `440` debt). -/
theorem counterexample_firm_force_replenish_to_liquidation_seam :
    InverseFirmGlobalInv witnessFirmState ∧ creditLimit witnessFirmState .alice = witnessFirmState.debts .alice ∧
    (∃ s1 s2 s3,
      stepKeeper witnessFirmState (.advanceTime (SECONDS_PER_YEAR / 20) ONE_ETHER false) = .ok s1 ∧ dbrDeficitOf s1 .alice = 40 ∧
      stepKeeper s1 (.forceReplenish .alice 40) = .ok s2 ∧ InverseFirmGlobalInv s2 ∧ s2.debts .alice = 880 ∧ creditLimit s2 .alice < s2.debts .alice ∧
      stepKeeper s2 (.liquidate .alice 440) = .ok s3 ∧ InverseFirmGlobalInv s3 ∧ s3.debts .alice = 440 ∧ s3.escrowBalance .alice = 516 ∧ creditLimit s3 .alice < s3.debts .alice) := by
  have h1 : stepKeeper witnessFirmState (.advanceTime (SECONDS_PER_YEAR / 20) ONE_ETHER false) = .ok witnessS1 := rfl
  have hInv1 := stepKeeper_preserves_inv _ _ _ witnessFirmState_valid h1
  have h2 : stepKeeper witnessS1 (.forceReplenish .alice 40) = .ok witnessS2 := by
    simp [stepKeeper, dbrDeficitOf, dbrAccruedDelta, collateralValue, pessimisticPrice, effectiveTodaysLow,
          accrueDbr, witnessS1, witnessS2, witnessFirmState, BPS, ONE_ETHER, SECONDS_PER_YEAR]
  have hInv2 := stepKeeper_preserves_inv _ _ _ hInv1 h2
  have h3 : stepKeeper witnessS2 (.liquidate .alice 440) = .ok witnessS3 := by
    simp [stepKeeper, creditLimit, collateralValue, pessimisticPrice, effectiveTodaysLow, liqRewardOf, liqActualFeeOf,
          accrueDbr, updAcc, witnessS2, witnessS3, witnessS1, witnessFirmState, BPS, ONE_ETHER, SECONDS_PER_YEAR]
  have hInv3 := stepKeeper_preserves_inv _ _ _ hInv2 h3
  refine ⟨witnessFirmState_valid, by decide, witnessS1, witnessS2, witnessS3, h1, by decide, h2, hInv2, by decide, by decide, h3, hInv3, by decide, by decide, by decide⟩
end Evm.Protocols.InverseFirm
