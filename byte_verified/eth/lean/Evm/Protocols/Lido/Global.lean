/-
  Evm/Protocols/Lido/Global.lean — Formal Verification of Lido Liquid Staking (stETH / wstETH / WithdrawalQueue)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-top5/lido-core/`):
    - `contracts/0.4.24/StETH.sol` (lines 177-179, 317-334, 428-432, 494-557)
    - `contracts/0.4.24/Lido.sol`  (lines 508-510, 1012-1120, 1253-1307)
    - `contracts/0.6.12/WstETH.sol` (lines 53-75, 90-117)
    - `contracts/0.8.9/WithdrawalQueueBase.sol` (lines 293-390, 460-514)

  Composes raw user actions and oracle/withdrawal-queue actions via
  `Evm.Runtime.compose2_inductive_invariant` (zero artificial wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Lido

open Evm.Vm
open Evm.Runtime

inductive LidoAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def LidoAccount.toAddr : LidoAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def UINT128_MAX   : Nat := 2 ^ 128 - 1  -- `StETH.sol:58, 318, 330`
def ONE_ETH       : Nat := 10 ^ 18      -- `WstETH.sol:108, 116`
def E27_PRECISION : Nat := 10 ^ 27      -- `WithdrawalQueueBase.sol:317, 510`

/-- Global Lido state (`StETH` + `Lido` + `WstETH` + `WithdrawalQueueBase`). -/
structure LidoWorld where
  totalPooledEther     : Nat
  totalShares          : Nat
  stEthShares          : LidoAccount → Nat
  wstEthBal            : LidoAccount → Nat
  wstEthContractShares : Nat
  totalWstEthSupply    : Nat
  wqLockedShares       : Nat
  wqFinalizedEth       : Nat
  paused               : Bool
  stakingLimit         : Nat

def sumUserShares (s : LidoWorld) : Nat :=
  s.stEthShares .alice + s.stEthShares .bob + s.stEthShares .attacker + s.stEthShares .treasury

def sumWstEthBal (s : LidoWorld) : Nat :=
  s.wstEthBal .alice + s.wstEthBal .bob + s.wstEthBal .attacker + s.wstEthBal .treasury

def updShares (f : LidoAccount → Nat) (a : LidoAccount) (v : Nat) : LidoAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Share-Rate Math (`StETH.sol:317-334`, `WstETH.sol:90-117`) -/

def getPooledEthByShares (s : LidoWorld) (sharesAmount : Nat) : Nat :=
  (sharesAmount * s.totalPooledEther) / s.totalShares

def getSharesByPooledEth (s : LidoWorld) (ethAmount : Nat) : Nat :=
  (ethAmount * s.totalShares) / s.totalPooledEther

def stEthPerToken (s : LidoWorld) : Nat := getPooledEthByShares s ONE_ETH

/-- Verbatim `WithdrawalQueueBase._calculateClaimableEther` (`WithdrawalQueueBase.sol:509-511`). -/
def calcClaimableEth (requestedEth shares batchShareRate maxShareRate : Nat) : Nat :=
  if batchShareRate > maxShareRate then (shares * maxShareRate) / E27_PRECISION else requestedEth

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive CoreAction where
  | submit (caller : LidoAccount) (ethAmount : Nat)
  | transferStEth (sender recipient : LidoAccount) (stEthAmount : Nat)
  | wrap (caller : LidoAccount) (stEthAmount : Nat)
  | unwrap (caller : LidoAccount) (wstEthAmount : Nat)
  | requestWithdrawal (caller : LidoAccount) (stEthAmount : Nat)
  deriving DecidableEq, Repr

inductive OracleAction where
  | oracleReportReward (rewardEth : Nat)
  | oracleReportSlash (slashEth : Nat)
  | finalizeWithdrawal (sharesToBurn : Nat) (ethToLock : Nat)
  | claimWithdrawal (ethAmount : Nat)
  deriving DecidableEq, Repr

def stepCore (s : LidoWorld) (act : CoreAction) : RuntimeResult LidoWorld :=
  match act with
  | .submit caller ethAmount => -- `Lido.sol:1253-1267`, `StETH.sol:318, 518-528`
      if s.paused then .error .Paused
      else if ethAmount == 0 then .error (.Revert "ZERO_DEPOSIT")
      else if ethAmount > s.stakingLimit then .error (.Revert "STAKE_LIMIT")
      else if ethAmount ≥ UINT128_MAX then .error (.Revert "ETH_TOO_LARGE")
      else
        let shares := getSharesByPooledEth s ethAmount
        .ok { s with
          totalPooledEther := s.totalPooledEther + ethAmount
          totalShares      := s.totalShares + shares
          stEthShares      := updShares s.stEthShares caller (s.stEthShares caller + shares)
          stakingLimit     := s.stakingLimit - ethAmount }
  | .transferStEth sender recipient stEthAmount => -- `StETH.sol:196-199, 428-432, 494-505`
      if s.paused then .error .Paused
      else if stEthAmount ≥ UINT128_MAX then .error (.Revert "ETH_TOO_LARGE")
      else
        let shares := getSharesByPooledEth s stEthAmount
        if shares > s.stEthShares sender then .error .InsufficientBalance
        else
          let afterSub := updShares s.stEthShares sender (s.stEthShares sender - shares)
          .ok { s with stEthShares := updShares afterSub recipient (afterSub recipient + shares) }
  | .wrap caller stEthAmount => -- `WstETH.sol:53-59`
      if s.paused then .error .Paused
      else if stEthAmount == 0 then .error (.Revert "wstETH: can't wrap zero stETH")
      else if stEthAmount ≥ UINT128_MAX then .error (.Revert "ETH_TOO_LARGE")
      else
        let shares := getSharesByPooledEth s stEthAmount
        if shares > s.stEthShares caller then .error .InsufficientBalance
        else
          .ok { s with
            stEthShares          := updShares s.stEthShares caller (s.stEthShares caller - shares)
            wstEthContractShares := s.wstEthContractShares + shares
            wstEthBal            := updShares s.wstEthBal caller (s.wstEthBal caller + shares)
            totalWstEthSupply    := s.totalWstEthSupply + shares }
  | .unwrap caller wstEthAmount => -- `WstETH.sol:69-75`
      if s.paused then .error .Paused
      else if wstEthAmount == 0 then .error (.Revert "wstETH: zero amount unwrap not allowed")
      else if wstEthAmount ≥ UINT128_MAX then .error (.Revert "SHARES_TOO_LARGE")
      else if wstEthAmount > s.wstEthBal caller then .error .InsufficientBalance
      else
        let sharesOut := getSharesByPooledEth s (getPooledEthByShares s wstEthAmount)
        if sharesOut > s.wstEthContractShares then .error .InsufficientBalance
        else
          .ok { s with
            stEthShares          := updShares s.stEthShares caller (s.stEthShares caller + sharesOut)
            wstEthContractShares := s.wstEthContractShares - sharesOut
            wstEthBal            := updShares s.wstEthBal caller (s.wstEthBal caller - wstEthAmount)
            totalWstEthSupply    := s.totalWstEthSupply - wstEthAmount }
  | .requestWithdrawal caller stEthAmount => -- `WithdrawalQueueBase.sol:364-390`
      if s.paused then .error .Paused
      else if stEthAmount == 0 then .error (.Revert "ZERO_AMOUNT")
      else if stEthAmount ≥ UINT128_MAX then .error (.Revert "ETH_TOO_LARGE")
      else
        let shares := getSharesByPooledEth s stEthAmount
        if shares > s.stEthShares caller then .error .InsufficientBalance
        else
          .ok { s with
            stEthShares    := updShares s.stEthShares caller (s.stEthShares caller - shares)
            wqLockedShares := s.wqLockedShares + shares }

def stepOracle (s : LidoWorld) (act : OracleAction) : RuntimeResult LidoWorld :=
  match act with
  | .oracleReportReward rewardEth => -- `Lido.sol:1012-1031, 1072-1120`
      if s.paused then .error .Paused else .ok { s with totalPooledEther := s.totalPooledEther + rewardEth }
  | .oracleReportSlash slashEth => -- `Lido.sol:1012-1058`
      if s.paused then .error .Paused
      else if slashEth ≥ s.totalPooledEther then .error (.Revert "CL_BALANCE_UNDERFLOW")
      else .ok { s with totalPooledEther := s.totalPooledEther - slashEth }
  | .finalizeWithdrawal sharesToBurn ethToLock => -- `Lido.sol:1098-1109`, `WithdrawalQueueBase.sol:332-360`
      if s.paused then .error .Paused
      else if sharesToBurn > s.wqLockedShares then .error .InsufficientBalance
      else if sharesToBurn ≥ s.totalShares then .error (.Revert "ZERO_TOTAL_SHARES")
      else if ethToLock ≥ s.totalPooledEther then .error .InsufficientBalance
      else .ok { s with totalPooledEther := s.totalPooledEther - ethToLock, totalShares := s.totalShares - sharesToBurn,
                        wqLockedShares := s.wqLockedShares - sharesToBurn, wqFinalizedEth := s.wqFinalizedEth + ethToLock }
  | .claimWithdrawal ethAmount => -- `WithdrawalQueueBase.sol:460-480`
      if ethAmount > s.wqFinalizedEth then .error .InsufficientBalance else .ok { s with wqFinalizedEth := s.wqFinalizedEth - ethAmount }

/-! ### Global Invariant & Wrapper-Free Composition -/
def LidoGlobalInv (s : LidoWorld) : Prop :=
  s.totalPooledEther > 0 ∧ s.totalShares > 0 ∧
  sumUserShares s + s.wstEthContractShares + s.wqLockedShares = s.totalShares ∧
  s.wstEthContractShares ≥ s.totalWstEthSupply ∧ sumWstEthBal s = s.totalWstEthSupply

def lidoSystem (init : LidoWorld → Prop) : EvmSystem LidoWorld (Action2 CoreAction OracleAction) :=
  compose2 init stepCore stepOracle

private theorem sum_upd_add (f : LidoAccount → Nat) (a : LidoAccount) (d : Nat) :
    (updShares f a (f a + d) .alice + updShares f a (f a + d) .bob +
     updShares f a (f a + d) .attacker + updShares f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by cases a <;> simp [updShares] <;> omega

private theorem sum_upd_sub (f : LidoAccount → Nat) (a : LidoAccount) (d : Nat) (h : d ≤ f a) :
    (updShares f a (f a - d) .alice + updShares f a (f a - d) .bob +
     updShares f a (f a - d) .attacker + updShares f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by cases a <;> simp [updShares] <;> omega

private theorem bal_le_sum (f : LidoAccount → Nat) (a : LidoAccount) :
    f a ≤ f .alice + f .bob + f .attacker + f .treasury := by cases a <;> omega

/-- Rounding-safety lemma for `WstETH.unwrap` (`WstETH.sol:71-73`):
    `getSharesByPooledEth(getPooledEthByShares(w)) ≤ w`, ensuring `unwrap` always
    retains `wstEthContractShares ≥ totalWstEthSupply` (with 0–1 share dust in `WstETH`). -/
theorem shares_of_eth_of_shares_le (s : LidoWorld) (w : Nat) (hTP : s.totalPooledEther > 0) :
    getSharesByPooledEth s (getPooledEthByShares s w) ≤ w := by
  unfold getSharesByPooledEth getPooledEthByShares
  have h1 := Nat.div_mul_le_self (w * s.totalPooledEther) s.totalShares
  have h2 := Nat.div_le_div_right (c := s.totalPooledEther) h1
  rwa [Nat.mul_div_cancel w hTP] at h2

theorem stepCore_preserves_inv (s : LidoWorld) (act : CoreAction) (s' : LidoWorld)
    (hInv : LidoGlobalInv s) (hStep : stepCore s act = .ok s') : LidoGlobalInv s' := by
  rcases hInv with ⟨hTP, hTS, hShareSum, hWstBack, hWstSum⟩
  cases act with
  | submit caller ethAmount =>
      simp only [stepCore] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.stEthShares caller (getSharesByPooledEth s ethAmount)
      simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨by omega, by omega, by omega, hWstBack, hWstSum⟩
  | transferStEth sender recipient stEthAmount =>
      simp only [stepCore] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.stEthShares sender (getSharesByPooledEth s stEthAmount) (by omega)
      have hAdd := sum_upd_add (updShares s.stEthShares sender (s.stEthShares sender - getSharesByPooledEth s stEthAmount))
                     recipient (getSharesByPooledEth s stEthAmount)
      simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨hTP, hTS, by omega, hWstBack, hWstSum⟩
  | wrap caller stEthAmount =>
      simp only [stepCore] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.stEthShares caller (getSharesByPooledEth s stEthAmount) (by omega)
      have hAdd := sum_upd_add s.wstEthBal caller (getSharesByPooledEth s stEthAmount)
      simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨hTP, hTS, by omega, by omega, by omega⟩
  | unwrap caller wstEthAmount =>
      simp only [stepCore] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hWstBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hContractSh, hStep⟩
      injection hStep with hEq; subst hEq
      have hRound := shares_of_eth_of_shares_le s wstEthAmount hTP
      have hWstLeSup : wstEthAmount ≤ s.totalWstEthSupply := by
        have hb := bal_le_sum s.wstEthBal caller; unfold sumWstEthBal at hWstSum; omega
      have hAddS := sum_upd_add s.stEthShares caller (getSharesByPooledEth s (getPooledEthByShares s wstEthAmount))
      have hSubW := sum_upd_sub s.wstEthBal caller wstEthAmount (by omega)
      simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨hTP, hTS, by omega, by omega, by omega⟩
  | requestWithdrawal caller stEthAmount =>
      simp only [stepCore] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.stEthShares caller (getSharesByPooledEth s stEthAmount) (by omega)
      simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨hTP, hTS, by omega, hWstBack, hWstSum⟩

theorem stepOracle_preserves_inv (s : LidoWorld) (act : OracleAction) (s' : LidoWorld)
    (hInv : LidoGlobalInv s) (hStep : stepOracle s act = .ok s') : LidoGlobalInv s' := by
  rcases hInv with ⟨hTP, hTS, hShareSum, hWstBack, hWstSum⟩
  cases act with
  | oracleReportReward rewardEth =>
      simp only [stepOracle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨by omega, hTS, hShareSum, hWstBack, hWstSum⟩
  | oracleReportSlash slashEth =>
      simp only [stepOracle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLt, hStep⟩
      injection hStep with hEq; subst hEq; simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨by omega, hTS, hShareSum, hWstBack, hWstSum⟩
  | finalizeWithdrawal sharesToBurn ethToLock =>
      simp only [stepOracle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hWq, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hTotS, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hTotE, hStep⟩
      injection hStep with hEq; subst hEq; simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨by omega, by omega, by omega, hWstBack, hWstSum⟩
  | claimWithdrawal ethAmount =>
      simp only [stepOracle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [LidoGlobalInv, sumUserShares, sumWstEthBal] at *
      exact ⟨hTP, hTS, hShareSum, hWstBack, hWstSum⟩

/-- **Inductive Share Sum Conservation & wstETH 1:1 Share Backing Theorem**. -/
theorem lido_share_conservation_inductive (init : LidoWorld → Prop)
    (hInit : ∀ s, init s → LidoGlobalInv s) :
    ∀ s, Reachable (lidoSystem init) s → LidoGlobalInv s :=
  compose2_inductive_invariant init LidoGlobalInv stepCore stepOracle
    hInit stepCore_preserves_inv stepOracle_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real Lido Seams) -/

def witnessLidoState : LidoWorld := {
  totalPooledEther     := 12 * ONE_ETH, totalShares := 10 * ONE_ETH
  stEthShares          := fun a => if a == .alice then 6 * ONE_ETH else if a == .bob then 2 * ONE_ETH else 0
  wstEthBal            := fun a => if a == .alice then 2 * ONE_ETH else 0
  wstEthContractShares := 2 * ONE_ETH, totalWstEthSupply := 2 * ONE_ETH
  wqLockedShares       := 0, wqFinalizedEth := 0, paused := false, stakingLimit := 100 * ONE_ETH }

theorem witnessLidoState_valid : LidoGlobalInv witnessLidoState :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Counterexample 1 (`StETH.sol:196-199, 317-334, 428-432`)**:
    Transferring `1e18 + 1` wei of `stETH` at 1.20 ETH/share delivers `1e18 < 1e18 + 1` (1 wei loss). -/
theorem counterexample_steth_transfer_1wei_loss :
    LidoGlobalInv witnessLidoState ∧
    getPooledEthByShares witnessLidoState (getSharesByPooledEth witnessLidoState (ONE_ETH + 1)) < ONE_ETH + 1 :=
  ⟨witnessLidoState_valid, by decide⟩

/-- **Counterexample 2 (`Lido.sol:1012-1058`, `WstETH.sol:107-109`)**:
    Beacon Chain slashing (`oracleReportSlash`) preserves `LidoGlobalInv` and `wstETH` balances,
    yet strictly drops `wstETH.stEthPerToken()` (`1.1e18 < 1.2e18`), reducing collateral value
    in downstream lending protocols (Aave V3 / Morpho Blue). -/
theorem counterexample_lido_slashing_wsteth_rate_drop :
    ∃ s', stepOracle witnessLidoState (.oracleReportSlash ONE_ETH) = .ok s' ∧ LidoGlobalInv s' ∧
      s'.wstEthBal .alice = witnessLidoState.wstEthBal .alice ∧
      stEthPerToken s' < stEthPerToken witnessLidoState :=
  ⟨{ witnessLidoState with totalPooledEther := 11 * ONE_ETH }, rfl,
   ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl, by decide⟩

/-- **Counterexample 3 (`WithdrawalQueueBase.sol:315-318, 509-511`)**:
    Slashing-induced `maxShareRate < batchShareRate` discounts withdrawal queue ETH payout. -/
theorem counterexample_withdrawal_queue_slashing_discount :
    calcClaimableEth (12 * ONE_ETH) (10 * ONE_ETH) (12 * 10 ^ 26) (11 * 10 ^ 26) < 12 * ONE_ETH := by decide

end Evm.Protocols.Lido
