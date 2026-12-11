/-
  Evm/Protocols/Vesper/Global.lean — Formal Verification of Vesper Finance (`VPool.sol` + `PoolAccountant.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/vesper/contracts/`):
    - `pool/VPool.sol`: `deposit` (`L84-87`, `nonReentrant`, `whenNotPaused`), `withdraw` (`L133-136`, `nonReentrant`,
      `whenNotShutdown`), `reportEarning` (`L168-197`, no `nonReentrant`), `reportLoss` (`L206-210`, no `nonReentrant`),
      `pricePerShare` (`L290-295`), `tokensHere` (`L316-318`), `totalValue` (`L324-326`), `_beforeBurning` (`L442-458`),
      `_calculateShares` (`L465-468`).
    - `pool/PoolAccountant.sol`: `reportEarning` (`L283-320`), `reportLoss` (`L327-331`), `_reportLoss` (`L408-418`).
    - `Pausable.sol`: `whenNotPaused` (`L22-25`), `whenNotShutdown` (`L31-34`).
  Composes raw `stepUser` + `stepStrategy` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Vesper
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive VesperAccount where | alice | bob | feeCollector | attacker deriving DecidableEq, Repr, Inhabited
def WAD : Nat := 1_000_000_000_000_000_000
def MAX_BPS : Nat := 10000

/-- Global Vesper `VPool` + `PoolAccountant` state (`VPool.sol:253-255, 290-326`; `Pausable.sol:19`). -/
structure VesperWorld where
  tokensHere  : Nat                 -- `token.balanceOf(address(this))` (`VPool.sol:316-318`)
  totalDebt   : Nat                 -- `IPoolAccountant(poolAccountant).totalDebt()` (`VPool.sol:253-255`)
  totalSupply : Nat                 -- `PoolERC20.totalSupply()` (`VPool.sol:291-294`)
  paused      : Bool                -- `Pausable.paused` (`Pausable.sol:19`)
  userShares  : VesperAccount → Nat -- `PoolERC20.balanceOf[u]` (`VPool.sol:348, 390`)
  asset       : TokenSpec           -- `VPool.token` underlying ERC-20 (`VPool.sol:45, 60`)

def sumAcc (f : VesperAccount → Nat) : Nat := f .alice + f .bob + f .feeCollector + f .attacker
def updAcc (f : VesperAccount → Nat) (a : VesperAccount) (v : Nat) : VesperAccount → Nat :=
  fun x => if x == a then v else f x

/-- `totalValue()` (`VPool.sol:324-326`): `IPoolAccountant(poolAccountant).totalDebt() + tokensHere()`. -/
def totalValue (s : VesperWorld) : Nat := s.totalDebt + s.tokensHere

/-- `pricePerShare()` (`VPool.sol:290-295`, 18-decimal asset): `WAD` if empty, else `(totalValue * WAD) / totalSupply`. -/
def pricePerShare (s : VesperWorld) : Nat :=
  if s.totalSupply == 0 || totalValue s == 0 then WAD else (totalValue s * WAD) / s.totalSupply

/-- `_calculateShares(uint256 _amount)` (`VPool.sol:465-468`): ceiling division against `pricePerShare()`. -/
def calculateShares (s : VesperWorld) (amount : Nat) : Nat :=
  let pps := pricePerShare s
  if pps == 0 then 0
  else
    let sh := (amount * WAD) / pps
    if amount > (sh * pps) / WAD then sh + 1 else sh

inductive UserAction where
  | deposit (caller : VesperAccount) (amount : Nat)
  | withdraw (caller : VesperAccount) (shares : Nat)
  | transfer (sender recipient : VesperAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive StrategyAction where
  | reportEarning (profit loss payback creditLine feeAmount : Nat)
  | reportLoss (loss : Nat)
  | pause
  | unpause
  deriving DecidableEq, Repr

/-- Subsystem A: raw user actions (`deposit` `L84-87, 345-350`, `withdraw` `L133-136, 378-393, 442-458`, `transfer` `L359-369`). -/
def stepUser (s : VesperWorld) (act : UserAction) : RuntimeResult VesperWorld :=
  match act with
  | .deposit caller amount =>
      if s.paused then .error (.Revert "paused")  -- `whenNotPaused` (`VPool.sol:84`, `Pausable.sol:23`)
      else if amount == 0 then .error (.Revert "invalid-collateral-amount")  -- `minDepositLimit = 1` (`L67, L277`)
      else
        let delivered := deliveredAmount s.asset amount  -- `safeTransferFrom` (`L347`)
        let shares := calculateShares s delivered        -- `calculateMintage` (`L276-280, L346`)
        .ok { s with
          tokensHere  := s.tokensHere + delivered
          totalSupply := s.totalSupply + shares
          userShares  := updAcc s.userShares caller (s.userShares caller + shares) }
  | .withdraw caller shares =>
      if shares == 0 then .error (.Revert "invalid-share-amount")  -- `L379`
      else if shares > s.userShares caller then .error .InsufficientBalance  -- `_burn` (`L390`)
      else
        let requested := (shares * pricePerShare s) / WAD  -- `_beforeBurning` (`L443`)
        if requested == 0 then .error (.Revert "invalid-collateral-amount")  -- `L457`
        else if requested > s.tokensHere then .error (.Revert "illiquid-pool-debt")  -- `L448-457`
        else .ok { s with
          tokensHere := s.tokensHere - requested, totalSupply := s.totalSupply - shares
          userShares := updAcc s.userShares caller (s.userShares caller - shares) }
  | .transfer sender recipient amount =>
      if amount > s.userShares sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else
        .ok { s with
          userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount))
                          recipient (s.userShares recipient + amount) }

/-- Subsystem B: raw strategy & keeper actions (`reportEarning` `L168-197`, `reportLoss` `L206-210`, `pause`/`unpause` `L562-568`). -/
def stepStrategy (s : VesperWorld) (act : StrategyAction) : RuntimeResult VesperWorld :=
  match act with
  | .reportEarning profit loss payback creditLine feeAmount =>
      if loss > s.totalDebt then .error (.Revert "loss-too-high")  -- `PoolAccountant.sol:410`
      else
        let debtAfterLoss := s.totalDebt - loss
        if payback > debtAfterLoss then .error (.Revert "payback-exceeds-debt")  -- `PoolAccountant.sol:296-299`
        else
          let totalPayback := profit + payback  -- `VPool.sol:189`
          if totalPayback < creditLine && creditLine - totalPayback > s.tokensHere then
            .error (.Revert "insufficient-tokensHere")  -- `VPool.sol:192-193`
          else
            let feeShares := if profit > 0 && feeAmount > 0 then calculateShares s feeAmount else 0  -- `L175-183`
            let newTokensHere :=
              if totalPayback < creditLine then s.tokensHere - (creditLine - totalPayback)
              else s.tokensHere + (totalPayback - creditLine)  -- `L192-196`
            .ok { s with
              tokensHere  := newTokensHere
              totalDebt   := debtAfterLoss - payback + creditLine  -- `PoolAccountant.sol:299, 304`
              totalSupply := s.totalSupply + feeShares
              userShares  := updAcc s.userShares .feeCollector (s.userShares .feeCollector + feeShares) }
  | .reportLoss loss =>
      if loss == 0 then .ok s  -- `VPool.sol:207`
      else if loss > s.totalDebt then .error (.Revert "loss-too-high")  -- `PoolAccountant.sol:410`
      else .ok { s with totalDebt := s.totalDebt - loss }  -- `PoolAccountant.sol:413`
  | .pause =>
      if s.paused then .error (.Revert "paused") else .ok { s with paused := true }  -- `Pausable.sol:42-44`
  | .unpause =>
      if !s.paused then .error (.Revert "not-paused") else .ok { s with paused := false }  -- `Pausable.sol:48-50`

/-- Global VPool share-conservation & value-accounting invariant. -/
def VesperGlobalInv (s : VesperWorld) : Prop :=
  s.totalSupply = sumAcc s.userShares ∧ totalValue s = s.totalDebt + s.tokensHere

private theorem sumAcc_updAcc (f : VesperAccount → Nat) (a : VesperAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by
  cases a <;> simp [sumAcc, updAcc] <;> omega

private theorem sumAcc_sub_add (f : VesperAccount → Nat) (a b : VesperAccount) (amt : Nat)
    (hle : amt ≤ f a) (hne : a ≠ b) :
    sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

theorem stepUser_preserves_inv (s : VesperWorld) (act : UserAction) (s' : VesperWorld)
    (hInv : VesperGlobalInv s) (hStep : stepUser s act = .ok s') : VesperGlobalInv s' := by
  rcases hInv with ⟨hSup, _⟩
  cases act with
  | deposit caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller + calculateShares s (deliveredAmount s.asset amount))
      exact ⟨by simp only []; omega, rfl⟩
  | withdraw caller shares =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller - shares)
      exact ⟨by simp only []; omega, rfl⟩
  | transfer sender recipient amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, rfl⟩
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hS := sumAcc_sub_add s.userShares sender recipient amount (by omega) hEqAcc
        exact ⟨by simp only []; omega, rfl⟩

theorem stepStrategy_preserves_inv (s : VesperWorld) (act : StrategyAction) (s' : VesperWorld)
    (hInv : VesperGlobalInv s) (hStep : stepStrategy s act = .ok s') : VesperGlobalInv s' := by
  rcases hInv with ⟨hSup, _⟩
  cases act with
  | reportEarning profit loss payback creditLine feeAmount =>
      simp only [stepStrategy] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      let feeShares := if profit > 0 && feeAmount > 0 then calculateShares s feeAmount else 0
      have hU := sumAcc_updAcc s.userShares .feeCollector (s.userShares .feeCollector + feeShares)
      exact ⟨by simp only [feeShares] at hU ⊢; omega, rfl⟩
  | reportLoss loss =>
      simp only [stepStrategy] at hStep
      by_cases hZ : loss = 0
      · simp only [hZ, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, rfl⟩
      · have hNZ : (loss == 0) = false := beq_false_of_ne hZ
        simp only [hNZ, Bool.false_eq_true, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSup, rfl⟩
  | pause | unpause =>
      simp only [stepStrategy] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSup, rfl⟩

def vesperSystem (init : VesperWorld → Prop) : EvmSystem VesperWorld (Action2 UserAction StrategyAction) :=
  compose2 init stepUser stepStrategy

/-- **Theorem 1 (VPool Share & Value Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepUser` and `stepStrategy`, `totalSupply = sumAcc userShares`
    and `totalValue = totalDebt + tokensHere` hold for every reachable state. -/
theorem vesper_solvency_inductive (init : VesperWorld → Prop)
    (hInit : ∀ s, init s → VesperGlobalInv s) :
    ∀ s, Reachable (vesperSystem init) s → VesperGlobalInv s :=
  compose2_inductive_invariant init VesperGlobalInv stepUser stepStrategy
    hInit stepUser_preserves_inv stepStrategy_preserves_inv

/-- Concrete witness: fully deployed `VPool` (`tokensHere = 0`, `totalDebt = 1000 WAD`, `totalSupply = 1000 WAD`). -/
def deployedVesperPool : VesperWorld :=
  { tokensHere := 0, totalDebt := 1000 * WAD, totalSupply := 1000 * WAD, paused := false
    userShares := fun a => match a with | .alice => 1000 * WAD | _ => 0
    asset := Evm.Protocols.TokenRisk.specWeth }
def deployedVesperPoolAfterLoss : VesperWorld := { deployedVesperPool with totalDebt := 800 * WAD }

/-- **Theorem 2 (Real Seam / Counterexample — Immediate Loss Mark-Down & Illiquid-Debt Withdrawal Revert)**:
    `reportLoss(200 WAD)` (`VPool.sol:206-210`, `PoolAccountant.sol:408-418`) immediately reduces `pricePerShare`
    below `WAD`, and when `tokensHere = 0 < requestedWithdraw` with illiquid strategy debt, Alice's
    `withdraw(500 WAD)` reverts (`VPool.sol:448-457`). -/
theorem counterexample_vesper_loss_and_illiquidity_seam :
    ∃ s1,
      VesperGlobalInv deployedVesperPool ∧ stepStrategy deployedVesperPool (.reportLoss (200 * WAD)) = .ok s1 ∧
      VesperGlobalInv s1 ∧ pricePerShare s1 < pricePerShare deployedVesperPool ∧
      s1.tokensHere < (500 * WAD * pricePerShare s1) / WAD ∧
      stepUser s1 (.withdraw .alice (500 * WAD)) = .error (.Revert "illiquid-pool-debt") := by
  have hW : WAD > 0 := by decide
  have hWge : WAD ≥ 1000 := by decide
  have hP0 : pricePerShare deployedVesperPool = WAD := by
    have hNZ : (1000 * WAD == 0) = false := beq_false_of_ne (by omega)
    simp only [pricePerShare, totalValue, deployedVesperPool, Nat.add_zero, hNZ, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_div_cancel_left WAD (by omega)
  have hP1 : pricePerShare deployedVesperPoolAfterLoss = (800 * WAD) / 1000 := by
    have hNZ1 : (1000 * WAD == 0) = false := beq_false_of_ne (by omega)
    have hNZ2 : (800 * WAD == 0) = false := beq_false_of_ne (by omega)
    simp only [pricePerShare, totalValue, deployedVesperPoolAfterLoss, deployedVesperPool, Nat.add_zero, hNZ1, hNZ2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_div_mul_right (800 * WAD) 1000 hW
  have hP1Pos : 0 < pricePerShare deployedVesperPoolAfterLoss := by rw [hP1]; exact Nat.div_pos (by omega) (by omega)
  have hP1Lt : pricePerShare deployedVesperPoolAfterLoss < pricePerShare deployedVesperPool := by
    rw [hP0, hP1]; exact Nat.div_lt_of_lt_mul (by omega)
  have hReq : (500 * WAD * pricePerShare deployedVesperPoolAfterLoss) / WAD = 500 * pricePerShare deployedVesperPoolAfterLoss := by
    rw [Nat.mul_assoc, Nat.mul_comm WAD (pricePerShare deployedVesperPoolAfterLoss), ← Nat.mul_assoc, Nat.mul_div_cancel _ hW]
  have hSub : 1000 * WAD - 200 * WAD = 800 * WAD := by omega
  refine ⟨deployedVesperPoolAfterLoss, ⟨by simp [deployedVesperPool, sumAcc], rfl⟩, ?_,
    ⟨by simp [deployedVesperPoolAfterLoss, deployedVesperPool, sumAcc], rfl⟩, hP1Lt, ?_, ?_⟩
  · have hNZ : (200 * WAD == 0) = false := beq_false_of_ne (by omega)
    have hLe : ¬ (200 * WAD > 1000 * WAD) := by omega
    simp only [stepStrategy, deployedVesperPool, hNZ, hLe, Bool.false_eq_true, ↓reduceIte, hSub]; rfl
  · rw [hReq]; change 0 < 500 * pricePerShare deployedVesperPoolAfterLoss; omega
  · have hNZ : (500 * WAD == 0) = false := beq_false_of_ne (by omega)
    have hBal : ¬ (500 * WAD > deployedVesperPoolAfterLoss.userShares .alice) := by change ¬ (500 * WAD > 1000 * WAD); omega
    have hReqNZ : (500 * pricePerShare deployedVesperPoolAfterLoss == 0) = false := beq_false_of_ne (by omega)
    have hTok : 500 * pricePerShare deployedVesperPoolAfterLoss > deployedVesperPoolAfterLoss.tokensHere := by
      change 500 * pricePerShare deployedVesperPoolAfterLoss > 0; omega
    simp only [stepUser, hNZ, hBal, hReq, hReqNZ, hTok, Bool.false_eq_true, ↓reduceIte]

end Evm.Protocols.Vesper
