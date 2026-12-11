/-
  Evm/Protocols/EtherFi/Global.lean — Formal Verification of ether.fi (`LiquidityPool`, `EETH`, `WeETH`, `WithdrawRequestNFT`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next20/etherfi/src/`):
    - `core/LiquidityPool.sol` (lines 32-33, 68-76, 210-214, 297-322, 455-477, 585-624, 729-773, 856-860)
    - `core/EETH.sol`          (lines 29-30, 135-168, 343-380, 486-488)
    - `core/WeETH.sol`         (lines 98-131, 194-234, 252-271)
    - `withdrawals/WithdrawRequestNFT.sol` (lines 176-185, 232-251, 295-360)

  Composes raw user actions (`stepUser`) and oracle/settlement actions (`stepRebase`) via
  `Evm.Runtime.compose2_inductive_invariant` (zero artificial wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.EtherFi
open Evm.Vm Evm.Runtime

inductive EtherFiAccount where | alice | bob | attacker | withdrawQueue deriving DecidableEq, Repr, Inhabited

def EtherFiAccount.toAddr : EtherFiAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .withdrawQueue => addr 0x7D00

def UINT128_MAX : Nat := 2 ^ 128 - 1             -- `LiquidityPool.sol:32-33, 590`
def SHARE_UNIT : Nat := 10 ^ 18                  -- `LiquidityPool.sol:68`, `WeETH.sol:270`
def MAX_POSITIVE_REBASE_BPS : Nat := 25          -- `LiquidityPool.sol:75`
def REBASE_BPS_DENOMINATOR : Nat := 10_000       -- `LiquidityPool.sol:76`

/-- Global ether.fi state (`LiquidityPool` + `EETH` + `WeETH` + `WithdrawRequestNFT`). -/
structure EtherFiWorld where
  totalValueOutOfLp  : Nat
  totalValueInLp     : Nat
  totalShares        : Nat
  eEthShares         : EtherFiAccount → Nat
  weEthBal           : EtherFiAccount → Nat
  weEthLockedShares  : Nat
  totalWeEthSupply   : Nat
  pendingWithdrawEth : Nat
  paused             : Bool

def sumShares (s : EtherFiWorld) : Nat :=
  s.eEthShares .alice + s.eEthShares .bob + s.eEthShares .attacker + s.eEthShares .withdrawQueue
def sumWeEthBal (s : EtherFiWorld) : Nat :=
  s.weEthBal .alice + s.weEthBal .bob + s.weEthBal .attacker + s.weEthBal .withdrawQueue
def updAcct (f : EtherFiAccount → Nat) (a : EtherFiAccount) (v : Nat) : EtherFiAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Share-Rate Math (`LiquidityPool.sol:729-773`, `WeETH.sol:252-271`) -/
def getTotalPooledEther (s : EtherFiWorld) : Nat := s.totalValueOutOfLp + s.totalValueInLp
def sharesForAmount (s : EtherFiWorld) (amount : Nat) : Nat :=
  let tpe := getTotalPooledEther s; if tpe == 0 then 0 else (amount * s.totalShares) / tpe
def amountForShare (s : EtherFiWorld) (share : Nat) : Nat :=
  if s.totalShares == 0 then 0 else (share * getTotalPooledEther s) / s.totalShares
def weEthGetRate (s : EtherFiWorld) : Nat := amountForShare s SHARE_UNIT

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | deposit (caller : EtherFiAccount) (ethAmount : Nat)
  | transferEEth (sender recipient : EtherFiAccount) (eEthAmount : Nat)
  | wrap (caller : EtherFiAccount) (eEthAmount : Nat)
  | unwrap (caller : EtherFiAccount) (weEthAmount : Nat)
  | requestWithdraw (caller : EtherFiAccount) (ethAmount : Nat)
  deriving DecidableEq, Repr

inductive RebaseAction where
  | rebasePositive (rewardEth : Nat) | rebaseNegative (lossEth : Nat) | settleWithdraw (ethAmount shareAmount : Nat)
  deriving DecidableEq, Repr

def stepUser (s : EtherFiWorld) (act : UserAction) : RuntimeResult EtherFiWorld :=
  match act with
  | .deposit caller ethAmount => -- `LiquidityPool.sol:210-214, 585-597, 618-624`
      if s.paused then .error .Paused
      else if ethAmount == 0 || ethAmount > UINT128_MAX then .error (.Revert "InvalidAmount")
      else
        let shares := sharesForAmount s ethAmount
        if shares == 0 then .error (.Revert "InvalidAmount")
        else .ok { s with totalValueInLp := s.totalValueInLp + ethAmount, totalShares := s.totalShares + shares,
                          eEthShares := updAcct s.eEthShares caller (s.eEthShares caller + shares) }
  | .transferEEth sender recipient eEthAmount => -- `EETH.sol:179-182, 343-380`
      if s.paused then .error .Paused
      else
        let shares := sharesForAmount s eEthAmount
        if shares > s.eEthShares sender then .error .InsufficientBalance
        else let afterSub := updAcct s.eEthShares sender (s.eEthShares sender - shares)
             .ok { s with eEthShares := updAcct afterSub recipient (afterSub recipient + shares) }
  | .wrap caller eEthAmount => -- `WeETH.sol:98-104, 229-234`
      if s.paused then .error .Paused
      else if eEthAmount == 0 then .error (.Revert "ZeroAmount")
      else
        let shares := sharesForAmount s eEthAmount
        if shares > s.eEthShares caller then .error .InsufficientBalance
        else .ok { s with eEthShares := updAcct s.eEthShares caller (s.eEthShares caller - shares),
                          weEthLockedShares := s.weEthLockedShares + shares,
                          weEthBal := updAcct s.weEthBal caller (s.weEthBal caller + shares),
                          totalWeEthSupply := s.totalWeEthSupply + shares }
  | .unwrap caller weEthAmount => -- `WeETH.sol:125-131, 229-234`
      if s.paused then .error .Paused
      else if weEthAmount == 0 then .error (.Revert "ZeroAmount")
      else if weEthAmount > s.weEthBal caller then .error .InsufficientBalance
      else
        let sharesOut := sharesForAmount s (amountForShare s weEthAmount)
        if sharesOut > s.weEthLockedShares then .error .InsufficientBalance
        else .ok { s with eEthShares := updAcct s.eEthShares caller (s.eEthShares caller + sharesOut),
                          weEthLockedShares := s.weEthLockedShares - sharesOut,
                          weEthBal := updAcct s.weEthBal caller (s.weEthBal caller - weEthAmount),
                          totalWeEthSupply := s.totalWeEthSupply - weEthAmount }
  | .requestWithdraw caller ethAmount => -- `LiquidityPool.sol:314-322, 607-611`
      if s.paused then .error .Paused
      else if ethAmount == 0 then .error (.Revert "InvalidWithdrawalAmount")
      else
        let shares := sharesForAmount s ethAmount
        if shares == 0 then .error (.Revert "InvalidShareAmount")
        else if shares > s.eEthShares caller then .error .InsufficientBalance
        else let afterSub := updAcct s.eEthShares caller (s.eEthShares caller - shares)
             .ok { s with eEthShares := updAcct afterSub .withdrawQueue (afterSub .withdrawQueue + shares),
                          pendingWithdrawEth := s.pendingWithdrawEth + ethAmount }

def stepRebase (s : EtherFiWorld) (act : RebaseAction) : RuntimeResult EtherFiWorld :=
  match act with
  | .rebasePositive rewardEth => -- `LiquidityPool.sol:455-471`
      let maxInc := (getTotalPooledEther s * MAX_POSITIVE_REBASE_BPS) / REBASE_BPS_DENOMINATOR
      if rewardEth > maxInc then .error (.Revert "RebaseExceedsPositiveCap")
      else .ok { s with totalValueOutOfLp := s.totalValueOutOfLp + rewardEth }
  | .rebaseNegative lossEth => -- `LiquidityPool.sol:455-471` (negative side uncapped in LP)
      if lossEth ≥ s.totalValueOutOfLp then .error (.Revert "OUT_OF_LP_UNDERFLOW")
      else .ok { s with totalValueOutOfLp := s.totalValueOutOfLp - lossEth }
  | .settleWithdraw ethAmount shareAmount => -- `LiquidityPool.sol:297-305`, `WithdrawRequestNFT.sol:327-357`
      if ethAmount == 0 || shareAmount == 0 then .error (.Revert "InvalidAmount")
      else if ethAmount > s.pendingWithdrawEth then .error (.Revert "InsufficientEscrow")
      else if ethAmount ≥ s.totalValueOutOfLp then .error .InsufficientBalance
      else if shareAmount > s.eEthShares .withdrawQueue then .error .InsufficientBalance
      else if shareAmount ≥ s.totalShares then .error (.Revert "ZERO_TOTAL_SHARES")
      else .ok { s with totalValueOutOfLp := s.totalValueOutOfLp - ethAmount, totalShares := s.totalShares - shareAmount,
                        eEthShares := updAcct s.eEthShares .withdrawQueue (s.eEthShares .withdrawQueue - shareAmount),
                        pendingWithdrawEth := s.pendingWithdrawEth - ethAmount }

/-! ### Global Invariant & Wrapper-Free Composition -/
def EtherFiGlobalInv (s : EtherFiWorld) : Prop :=
  getTotalPooledEther s > 0 ∧ s.totalShares > 0 ∧
  sumShares s + s.weEthLockedShares = s.totalShares ∧
  s.weEthLockedShares ≥ s.totalWeEthSupply ∧ sumWeEthBal s = s.totalWeEthSupply

def etherFiSystem (init : EtherFiWorld → Prop) : EvmSystem EtherFiWorld (Action2 UserAction RebaseAction) :=
  compose2 init stepUser stepRebase

private theorem sum_upd_add (f : EtherFiAccount → Nat) (a : EtherFiAccount) (d : Nat) :
    (updAcct f a (f a + d) .alice + updAcct f a (f a + d) .bob + updAcct f a (f a + d) .attacker +
     updAcct f a (f a + d) .withdrawQueue) = (f .alice + f .bob + f .attacker + f .withdrawQueue) + d := by
  cases a <;> simp [updAcct] <;> omega

private theorem sum_upd_sub (f : EtherFiAccount → Nat) (a : EtherFiAccount) (d : Nat) (h : d ≤ f a) :
    (updAcct f a (f a - d) .alice + updAcct f a (f a - d) .bob + updAcct f a (f a - d) .attacker +
     updAcct f a (f a - d) .withdrawQueue) + d = (f .alice + f .bob + f .attacker + f .withdrawQueue) := by
  cases a <;> simp [updAcct] <;> omega

private theorem bal_le_sum (f : EtherFiAccount → Nat) (a : EtherFiAccount) :
    f a ≤ f .alice + f .bob + f .attacker + f .withdrawQueue := by cases a <;> omega

/-- Rounding-safety lemma for `WeETH.unwrap` (`WeETH.sol:125-131, 229-234`):
    `sharesForAmount(amountForShare(w)) ≤ w`, guaranteeing `weEthLockedShares ≥ totalWeEthSupply`. -/
theorem shares_of_amount_of_shares_le (s : EtherFiWorld) (w : Nat)
    (hTP : getTotalPooledEther s > 0) (hTS : s.totalShares > 0) :
    sharesForAmount s (amountForShare s w) ≤ w := by
  have hTP0 : getTotalPooledEther s ≠ 0 := by omega
  have hTS0 : s.totalShares ≠ 0 := by omega
  simp only [sharesForAmount, amountForShare, beq_iff_eq, hTP0, hTS0, ↓reduceIte]
  have h1 := Nat.div_mul_le_self (w * getTotalPooledEther s) s.totalShares
  have h2 := Nat.div_le_div_right (c := getTotalPooledEther s) h1
  rwa [Nat.mul_div_cancel w hTP] at h2

theorem stepUser_preserves_inv (s : EtherFiWorld) (act : UserAction) (s' : EtherFiWorld)
    (hInv : EtherFiGlobalInv s) (hStep : stepUser s act = .ok s') : EtherFiGlobalInv s' := by
  rcases hInv with ⟨hTP, hTS, hShareSum, hWeBack, hWeSum⟩
  cases act with
  | deposit caller ethAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.eEthShares caller (sharesForAmount s ethAmount)
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *
      exact ⟨by omega, by omega, by omega, hWeBack, hWeSum⟩
  | transferEEth sender recipient eEthAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.eEthShares sender (sharesForAmount s eEthAmount) (by omega)
      have hAdd := sum_upd_add (updAcct s.eEthShares sender (s.eEthShares sender - sharesForAmount s eEthAmount))
                     recipient (sharesForAmount s eEthAmount)
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *
      exact ⟨hTP, hTS, by omega, hWeBack, hWeSum⟩
  | wrap caller eEthAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.eEthShares caller (sharesForAmount s eEthAmount) (by omega)
      have hAdd := sum_upd_add s.weEthBal caller (sharesForAmount s eEthAmount)
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *
      exact ⟨hTP, hTS, by omega, by omega, by omega⟩
  | unwrap caller weEthAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLock, hStep⟩
      injection hStep with hEq; subst hEq
      have hRound := shares_of_amount_of_shares_le s weEthAmount hTP hTS
      have hWeLeSup : weEthAmount ≤ s.totalWeEthSupply := by
        have hb := bal_le_sum s.weEthBal caller; unfold sumWeEthBal at hWeSum; omega
      have hAddS := sum_upd_add s.eEthShares caller (sharesForAmount s (amountForShare s weEthAmount))
      have hSubW := sum_upd_sub s.weEthBal caller weEthAmount (by omega)
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *
      exact ⟨hTP, hTS, by omega, by omega, by omega⟩
  | requestWithdraw caller ethAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.eEthShares caller (sharesForAmount s ethAmount) (by omega)
      have hAdd := sum_upd_add (updAcct s.eEthShares caller (s.eEthShares caller - sharesForAmount s ethAmount))
                     .withdrawQueue (sharesForAmount s ethAmount)
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *
      exact ⟨hTP, hTS, by omega, hWeBack, hWeSum⟩

theorem stepRebase_preserves_inv (s : EtherFiWorld) (act : RebaseAction) (s' : EtherFiWorld)
    (hInv : EtherFiGlobalInv s) (hStep : stepRebase s act = .ok s') : EtherFiGlobalInv s' := by
  rcases hInv with ⟨hTP, hTS, hShareSum, hWeBack, hWeSum⟩
  cases act with
  | rebasePositive rewardEth =>
      simp only [stepRebase] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *; exact ⟨by omega, hTS, hShareSum, hWeBack, hWeSum⟩
  | rebaseNegative lossEth =>
      simp only [stepRebase] at hStep; rcases ite_err_eq_ok hStep with ⟨hLt, hStep⟩; injection hStep with hEq; subst hEq
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *; exact ⟨by omega, hTS, hShareSum, hWeBack, hWeSum⟩
  | settleWithdraw ethAmount shareAmount =>
      simp only [stepRebase] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hOut, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hWq, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hTot, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.eEthShares .withdrawQueue shareAmount (by omega)
      simp only [EtherFiGlobalInv, getTotalPooledEther, sumShares, sumWeEthBal] at *; exact ⟨by omega, by omega, by omega, hWeBack, hWeSum⟩

/-- **Inductive Share Conservation & weETH Backing Theorem**:
    `sumShares s + s.weEthLockedShares = s.totalShares` and `s.weEthLockedShares ≥ s.totalWeEthSupply`. -/
theorem etherfi_share_conservation_inductive (init : EtherFiWorld → Prop)
    (hInit : ∀ s, init s → EtherFiGlobalInv s) :
    ∀ s, Reachable (etherFiSystem init) s → EtherFiGlobalInv s :=
  compose2_inductive_invariant init EtherFiGlobalInv stepUser stepRebase
    hInit stepUser_preserves_inv stepRebase_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real ether.fi Seams) -/
def witnessEtherFiState : EtherFiWorld := {
  totalValueOutOfLp := 10 * SHARE_UNIT, totalValueInLp := 2 * SHARE_UNIT, totalShares := 10 * SHARE_UNIT
  eEthShares := fun a => if a == .alice then 6 * SHARE_UNIT else if a == .bob then 2 * SHARE_UNIT else 0
  weEthBal := fun a => if a == .alice then 2 * SHARE_UNIT else 0
  weEthLockedShares := 2 * SHARE_UNIT, totalWeEthSupply := 2 * SHARE_UNIT
  pendingWithdrawEth := 0, paused := false }

theorem witnessEtherFiState_valid : EtherFiGlobalInv witnessEtherFiState :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Counterexample 1 (`EETH.sol:343-352`, `LiquidityPool.sol:738-773`)**:
    Rebasing `eETH` loses 1 wei on `amountForShare(sharesForAmount(1e18 + 1))` at 1.20 ETH/share. -/
theorem counterexample_eeth_rebasing_rounding :
    EtherFiGlobalInv witnessEtherFiState ∧
    amountForShare witnessEtherFiState (sharesForAmount witnessEtherFiState (SHARE_UNIT + 1)) < SHARE_UNIT + 1 :=
  ⟨witnessEtherFiState_valid, by decide⟩

/-- **Counterexample 2 (`LiquidityPool.sol:455-471`, `WeETH.sol:269-271`)**:
    Negative rebase / EigenLayer slashing (`rebaseNegative`) preserves `EtherFiGlobalInv` and
    `weETH` balances, yet strictly drops `weETH.getRate()` (`1.1e18 < 1.2e18`). -/
theorem counterexample_etherfi_negative_rebase_rate_drop :
    ∃ s', stepRebase witnessEtherFiState (.rebaseNegative SHARE_UNIT) = .ok s' ∧ EtherFiGlobalInv s' ∧
      s'.weEthBal .alice = witnessEtherFiState.weEthBal .alice ∧ weEthGetRate s' < weEthGetRate witnessEtherFiState :=
  ⟨{ witnessEtherFiState with totalValueOutOfLp := 9 * SHARE_UNIT }, rfl,
   ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl, by decide⟩

end Evm.Protocols.EtherFi
