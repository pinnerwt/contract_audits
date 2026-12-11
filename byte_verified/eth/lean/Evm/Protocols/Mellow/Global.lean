/-
  Evm/Protocols/Mellow/Global.lean — Formal Verification of Mellow Protocol (`mellow-lrt`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next45/mellow/src/`):
    - `Vault.sol` (12-28, 86-119, 267-282, 285-374, 377-437, 440-479, 482-592, 596-609)
    - `modules/erc20/ERC20TvlModule.sol` (9-20), `modules/symbiotic/DefaultBondModule.sol` (11-37)
    - `modules/symbiotic/DefaultBondTvlModule.sol` (25-38), `strategies/DefaultBondStrategy.sol` (51-121)
  Composes raw `stepUser` + `stepCurator` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Mellow
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive MellowAccount where | alice | bob | attacker | curator deriving DecidableEq, Repr, Inhabited
def MellowAccount.toAddr : MellowAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .curator => addr 0xC0BA
def WAD : Nat := 10 ^ 18
def D9  : Nat := 10 ^ 9  -- `Vault.sol:19` (`uint256 public constant D9 = 1e9`)

/-- Global Mellow Vault state (`Vault.sol` + `ERC20TvlModule` + `DefaultBondTvlModule`). -/
structure MellowWorld where
  totalSupply           : Nat                  -- `Vault.totalSupply()` (`Vault.sol:12, 358, 524`)
  underlyingBal         : Nat                  -- Liquid ERC-20 balance (`ERC20TvlModule.sol:17`, `Vault.sol:541`)
  delegatedOut          : Nat                  -- Symbiotic bond balance (`DefaultBondTvlModule.sol:35-36`)
  pendingWithdrawShares : Nat                  -- Escrowed LP shares in `address(this)` (`Vault.sol:477`)
  feeD9                 : Nat                  -- `configurator.withdrawalFeeD9()` (`Vault.sol:528`)
  transfersLocked       : Bool                 -- `configurator.areTransfersLocked()` (`Vault.sol:601`)
  depositLocked         : Bool                 -- `configurator.isDepositLocked()` (`Vault.sol:297`)
  userShares            : MellowAccount → Nat  -- Per-account LP share balances
  userPending           : MellowAccount → Nat  -- Per-account `_withdrawalRequest[u].lpAmount` (`Vault.sol:24`)
  asset                 : TokenSpec            -- Underlying ERC-20 token profile (e.g., `wstETH`)

def sumShares (f : MellowAccount → Nat) : Nat := f .alice + f .bob + f .attacker + f .curator
def updAcc (f : MellowAccount → Nat) (a : MellowAccount) (v : Nat) : MellowAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim TVL, Deposit & Withdrawal Math (`Vault.sol:86-119, 366, 491-492`) -/
def calculateTvl (s : MellowWorld) : Nat := s.underlyingBal + s.delegatedOut
def calcDepositLp (s : MellowWorld) (amt : Nat) : Nat := (amt * s.totalSupply) / calculateTvl s
def calcWithdrawOut (s : MellowWorld) (lp : Nat) : Nat :=
  (((lp * calculateTvl s) / s.totalSupply) * (D9 - s.feeD9)) / D9

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive UserAction where
  | deposit            (caller : MellowAccount) (amount minLp : Nat)
  | registerWithdrawal (caller : MellowAccount) (lpAmount : Nat)
  | cancelWithdrawal   (caller : MellowAccount)
  | transferShares     (sender recipient : MellowAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive CuratorAction where
  | delegateToSymbiotic (amount : Nat)
  | recallFromSymbiotic (amount : Nat)
  | processWithdrawal   (user : MellowAccount) (minOut : Nat)
  | symbioticSlash      (slashAmt : Nat)
  deriving DecidableEq, Repr

def stepUser (s : MellowWorld) (act : UserAction) : RuntimeResult MellowWorld :=
  match act with
  | .deposit caller amount minLp => -- `Vault.sol:285-374`: `nonReentrant`, `safeTransferFrom`, `_processLpAmount`
      if s.depositLocked then .error (.Revert "Forbidden")
      else if amount == 0 then .error (.Revert "ValueZero")
      else if s.totalSupply == 0 || calculateTvl s == 0 then .error (.Revert "InvalidState")
      else
        let lpOut := calcDepositLp s amount
        if lpOut < minLp then .error (.Revert "InsufficientLpAmount")
        else .ok { s with
          totalSupply := s.totalSupply + lpOut
          underlyingBal := s.underlyingBal + deliveredAmount s.asset amount
          userShares := updAcc s.userShares caller (s.userShares caller + lpOut) }
  | .registerWithdrawal caller lpAmount => -- `Vault.sol:440-479`: escrows LP in `address(this)`, NO burn
      if s.userPending caller != 0 then .error (.Revert "InvalidState")
      else if lpAmount == 0 then .error (.Revert "ValueZero")
      else if lpAmount > s.userShares caller then .error .InsufficientBalance
      else .ok { s with
        pendingWithdrawShares := s.pendingWithdrawShares + lpAmount
        userShares := updAcc s.userShares caller (s.userShares caller - lpAmount)
        userPending := updAcc s.userPending caller lpAmount }
  | .cancelWithdrawal caller => -- `Vault.sol:425-437`: returns escrowed LP shares to `caller`
      let lp := s.userPending caller
      if lp == 0 then .error (.Revert "NoPendingRequest")
      else .ok { s with
        pendingWithdrawShares := s.pendingWithdrawShares - lp
        userShares := updAcc s.userShares caller (s.userShares caller + lp)
        userPending := updAcc s.userPending caller 0 }
  | .transferShares sender recipient amount => -- `Vault.sol:596-609`: `_update` checks `areTransfersLocked()`
      if s.transfersLocked then .error (.Revert "Forbidden")
      else if amount > s.userShares sender then .error .InsufficientBalance
      else
        let afterSub := updAcc s.userShares sender (s.userShares sender - amount)
        .ok { s with userShares := updAcc afterSub recipient (afterSub recipient + amount) }

def stepCurator (s : MellowWorld) (act : CuratorAction) : RuntimeResult MellowWorld :=
  match act with
  | .delegateToSymbiotic amount => -- `Vault.sol:267-282` (`delegateCall`, NO `nonReentrant`), `DefaultBondModule.sol:11-24`
      if amount > s.underlyingBal then .error .InsufficientBalance
      else .ok { s with underlyingBal := s.underlyingBal - amount, delegatedOut := s.delegatedOut + amount }
  | .recallFromSymbiotic amount => -- `Vault.sol:267-282`, `DefaultBondModule.sol:27-37`
      if amount > s.delegatedOut then .error .InsufficientBalance
      else .ok { s with underlyingBal := s.underlyingBal + amount, delegatedOut := s.delegatedOut - amount }
  | .processWithdrawal user minOut => -- `Vault.sol:482-592`: `analyzeRequest` + `processWithdrawals`
      let lp := s.userPending user
      if lp == 0 then .error (.Revert "NoPendingRequest")
      else if s.totalSupply == 0 || s.feeD9 > D9 then .error (.Revert "InvalidState")
      else
        let out := calcWithdrawOut s lp
        if out < minOut then -- `Vault.sol:502-503, 563-566`: `!isProcessingPossible` auto-cancels
          .ok { s with
            pendingWithdrawShares := s.pendingWithdrawShares - lp
            userShares := updAcc s.userShares user (s.userShares user + lp)
            userPending := updAcc s.userPending user 0 }
        else if s.underlyingBal < out then -- `Vault.sol:505-508, 568`: `!isWithdrawalPossible` (illiquid)
          .error (.Revert "InsufficientLiquidUnderlying")
        else -- `Vault.sol:570-585`: transfers underlying and burns escrowed LP shares
          .ok { s with
            totalSupply := s.totalSupply - lp, underlyingBal := s.underlyingBal - out
            pendingWithdrawShares := s.pendingWithdrawShares - lp
            userPending := updAcc s.userPending user 0 }
  | .symbioticSlash slashAmt => -- Symbiotic slashing cuts `delegatedOut` while `totalSupply` stays fixed
      if slashAmt > s.delegatedOut then .error (.Revert "SlashingExceedsDelegated")
      else .ok { s with delegatedOut := s.delegatedOut - slashAmt }

/-! ### Global Invariant & Wrapper-Free Composition -/
/-- Vault Share Conservation & Async Queue Accounting:
    `∑ userShares + pendingWithdrawShares = totalSupply` ∧ `∑ userPending = pendingWithdrawShares`. -/
def MellowGlobalInv (s : MellowWorld) : Prop :=
  sumShares s.userShares + s.pendingWithdrawShares = s.totalSupply ∧
  sumShares s.userPending = s.pendingWithdrawShares
def mellowSystem (init : MellowWorld → Prop) : EvmSystem MellowWorld (Action2 UserAction CuratorAction) :=
  compose2 init stepUser stepCurator
private theorem sum_upd_add (f : MellowAccount → Nat) (a : MellowAccount) (d : Nat) :
    sumShares (updAcc f a (f a + d)) = sumShares f + d := by cases a <;> simp [sumShares, updAcc] <;> omega
private theorem sum_upd_sub (f : MellowAccount → Nat) (a : MellowAccount) (d : Nat) (h : d ≤ f a) :
    sumShares (updAcc f a (f a - d)) + d = sumShares f := by cases a <;> simp [sumShares, updAcc] <;> omega
private theorem sum_upd_zero (f : MellowAccount → Nat) (a : MellowAccount) :
    sumShares (updAcc f a 0) + f a = sumShares f := by cases a <;> simp [sumShares, updAcc] <;> omega
private theorem acc_le_sum (f : MellowAccount → Nat) (a : MellowAccount) :
    f a ≤ sumShares f := by cases a <;> simp [sumShares] <;> omega

theorem stepUser_preserves_inv (s : MellowWorld) (act : UserAction) (s' : MellowWorld)
    (hInv : MellowGlobalInv s) (hStep : stepUser s act = .ok s') : MellowGlobalInv s' := by
  rcases hInv with ⟨hSup, hPend⟩
  cases act with
  | deposit caller amount minLp =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userShares caller (calcDepositLp s amount)
      exact ⟨by simp only []; omega, hPend⟩
  | registerWithdrawal caller lpAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hZ, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hZero : s.userPending caller = 0 := by
        cases hP : s.userPending caller with | zero => rfl | succ n => simp [hP] at hZ
      have hSub := sum_upd_sub s.userShares caller lpAmount (by omega)
      have hAdd := sum_upd_add s.userPending caller lpAmount
      have hUpd : updAcc s.userPending caller lpAmount =
          updAcc s.userPending caller (s.userPending caller + lpAmount) := by rw [hZero, Nat.zero_add]
      exact ⟨by simp only []; omega, by simp only [hUpd]; omega⟩
  | cancelWithdrawal caller =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userShares caller (s.userPending caller)
      have hZ := sum_upd_zero s.userPending caller; have hLe := acc_le_sum s.userPending caller
      exact ⟨by simp only []; omega, by simp only []; omega⟩
  | transferShares sender recipient amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userShares sender amount (by omega)
      have hAdd := sum_upd_add (updAcc s.userShares sender (s.userShares sender - amount)) recipient amount
      exact ⟨by simp only []; omega, hPend⟩

theorem stepCurator_preserves_inv (s : MellowWorld) (act : CuratorAction) (s' : MellowWorld)
    (hInv : MellowGlobalInv s) (hStep : stepCurator s act = .ok s') : MellowGlobalInv s' := by
  rcases hInv with ⟨hSup, hPend⟩
  cases act with
  | delegateToSymbiotic _ | recallFromSymbiotic _ | symbioticSlash _ =>
      simp only [stepCurator] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, hPend⟩
  | processWithdrawal user minOut =>
      simp only [stepCurator] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hZ := sum_upd_zero s.userPending user; have hLe := acc_le_sum s.userPending user
      by_cases hMin : calcWithdrawOut s (s.userPending user) < minOut
      · simp only [hMin, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hAdd := sum_upd_add s.userShares user (s.userPending user)
        exact ⟨by simp only []; omega, by simp only []; omega⟩
      · simp only [hMin, ↓reduceIte] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq; exact ⟨by simp only []; omega, by simp only []; omega⟩

/-- **Inductive Vault Share Conservation Theorem** (`compose2_inductive_invariant`, zero wrappers). -/
theorem mellow_share_conservation_inductive (init : MellowWorld → Prop)
    (hInit : ∀ s, init s → MellowGlobalInv s) :
    ∀ s, Reachable (mellowSystem init) s → MellowGlobalInv s :=
  compose2_inductive_invariant init MellowGlobalInv stepUser stepCurator
    hInit stepUser_preserves_inv stepCurator_preserves_inv

/-! ### Machine-Checked Counterexample: Async Withdrawal Queue & Symbiotic Slashing Seam -/
def witnessMellowState : MellowWorld := {
  totalSupply := 100 * WAD, underlyingBal := 20 * WAD, delegatedOut := 80 * WAD
  pendingWithdrawShares := 0, feeD9 := 0, transfersLocked := false, depositLocked := false
  userShares := fun a => if a == .alice then 60 * WAD else if a == .bob then 40 * WAD else 0
  userPending := fun _ => 0, asset := Evm.Protocols.TokenRisk.specWstEth }

theorem witnessMellowState_valid : MellowGlobalInv witnessMellowState := ⟨rfl, rfl⟩

/-- **Counterexample — Mellow Async Withdrawal Queue & Delegated-to-Symbiotic Slashing Seam**
    (`Vault.sol:440-479, 482-592`, `DefaultBondModule.sol:11-37`):
    1. Alice queues `60 * WAD` shares (`NAV = 60 * WAD`), yet `processWithdrawal` blocks
       (`InsufficientLiquidUnderlying`) because `80 * WAD` is delegated to Symbiotic.
    2. Symbiotic slashes `20 * WAD` while Alice is queued (`delegatedOut: 80 -> 60 * WAD`).
    3. After recall: (a) with `minOut = 0`, Alice settles for `48 * WAD < 60 * WAD` (20% haircut);
       (b) with `minOut = 60 * WAD`, `analyzeRequest` auto-cancels her request instead of fulfilling. -/
theorem counterexample_mellow_async_withdraw_and_slash_seam :
    ∃ sReg sSlash sRec sDone sCancel,
      stepUser witnessMellowState (.registerWithdrawal .alice (60 * WAD)) = .ok sReg ∧
      calcWithdrawOut sReg (60 * WAD) = 60 * WAD ∧
      stepCurator sReg (.processWithdrawal .alice 0) = .error (.Revert "InsufficientLiquidUnderlying") ∧
      stepCurator sReg (.symbioticSlash (20 * WAD)) = .ok sSlash ∧
      stepCurator sSlash (.recallFromSymbiotic (60 * WAD)) = .ok sRec ∧
      stepCurator sRec (.processWithdrawal .alice 0) = .ok sDone ∧
      MellowGlobalInv sDone ∧ sRec.underlyingBal - sDone.underlyingBal < 60 * WAD ∧
      stepCurator sRec (.processWithdrawal .alice (60 * WAD)) = .ok sCancel ∧
      sCancel.pendingWithdrawShares = 0 ∧ sCancel.userShares .alice = 60 * WAD := by
  let sReg : MellowWorld := { witnessMellowState with
    pendingWithdrawShares := 60 * WAD
    userShares := updAcc witnessMellowState.userShares .alice (witnessMellowState.userShares .alice - 60 * WAD)
    userPending := updAcc witnessMellowState.userPending .alice (60 * WAD) }
  let sSlash : MellowWorld := { sReg with delegatedOut := 60 * WAD }
  let sRec : MellowWorld := { sSlash with underlyingBal := 80 * WAD, delegatedOut := 0 }
  let sDone : MellowWorld := { sRec with
    totalSupply := 40 * WAD, underlyingBal := 32 * WAD, pendingWithdrawShares := 0
    userPending := updAcc sRec.userPending .alice 0 }
  let sCancel : MellowWorld := { sRec with
    pendingWithdrawShares := 0, userPending := updAcc sRec.userPending .alice 0
    userShares := updAcc sRec.userShares .alice (sRec.userShares .alice + sRec.userPending .alice) }
  exact ⟨sReg, sSlash, sRec, sDone, sCancel,
    by simp [stepUser, witnessMellowState, sReg, WAD], by decide,
    by simp [stepCurator, calcWithdrawOut, calculateTvl, sReg, witnessMellowState, updAcc, WAD, D9],
    by simp [stepCurator, sReg, sSlash, witnessMellowState, WAD],
    by simp [stepCurator, sSlash, sRec, sReg, witnessMellowState, WAD],
    by simp [stepCurator, calcWithdrawOut, calculateTvl, sRec, sDone, sSlash, sReg, witnessMellowState, updAcc, WAD, D9],
    ⟨by simp [sumShares, sDone, sRec, sSlash, sReg, witnessMellowState, updAcc, WAD],
     by simp [sumShares, sDone, sRec, sSlash, sReg, witnessMellowState, updAcc]⟩, by decide,
    by simp [stepCurator, calcWithdrawOut, calculateTvl, sRec, sCancel, sSlash, sReg, witnessMellowState, updAcc, WAD, D9],
    rfl, by simp [sCancel, sRec, sSlash, sReg, witnessMellowState, updAcc, WAD]⟩
end Evm.Protocols.Mellow
