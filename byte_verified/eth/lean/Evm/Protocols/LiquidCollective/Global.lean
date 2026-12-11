/-
  Evm/Protocols/LiquidCollective/Global.lean — Formal Verification of Liquid Collective (LsETH / RiverV1)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next45/liquid-collective/contracts/src/`):
    - `River.1.sol`                         (lines 199-210, 305-328, 377-411, 435-455, 498-533)
    - `components/UserDepositManager.1.sol` (lines 23-55)
    - `components/SharesManager.1.sol`      (lines 70-116, 188-264)
    - `components/OracleManager.1.sol`      (lines 259-440, 458-481)
    - `Allowlist.1.sol`                     (lines 46-78, 93-155)
    - `libraries/LibAllowlistMasks.sol`     (lines 6-15)

  Composes raw user actions (`deposit` / `requestRedeem` / `transfer`) and Oracle/Admin actions
  (`syncBalanceReward` / `syncBalanceSlash` / `fulfillRedeem` / `setAllowlisted`)
  via `Evm.Runtime.compose2_inductive_invariant` (zero artificial wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.LiquidCollective

open Evm.Vm Evm.Runtime

inductive LsEthAccount where | alice | bob | attacker | redeemManager deriving DecidableEq, Repr, Inhabited

def LsEthAccount.toAddr : LsEthAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .redeemManager => addr 0x8EDE

def ONE_ETH : Nat := 10 ^ 18  -- `SharesManager.1.sol:65-67` (18 decimals)

/-- Global Liquid Collective (`RiverV1` + `AllowlistV1` + `OracleManagerV1`) state. -/
structure LsEthWorld where
  totalUnderlyingSupply : Nat                 -- `SharesManager.1.sol:75-77`, `River.1.sol:399-411`
  totalShares           : Nat                 -- `SharesManager.1.sol:70-72, 179-181`
  userShares            : LsEthAccount → Nat  -- `SharesManager.1.sol:80-82, 244-246`
  allowlisted           : Address → Bool      -- `Allowlist.1.sol:46-52, 70-78` (KYC allowlist)
  paused                : Bool                -- `River.1.sol:435-450` (`slashingContainmentMode`)

def sumUserShares (s : LsEthWorld) : Nat :=
  s.userShares .alice + s.userShares .bob + s.userShares .attacker + s.userShares .redeemManager

def updShares (f : LsEthAccount → Nat) (a : LsEthAccount) (v : Nat) : LsEthAccount → Nat :=
  fun x => if x == a then v else f x

def updAllowlist (f : Address → Bool) (a : Address) (v : Bool) : Address → Bool :=
  fun x => if x == a then v else f x

/-! ### Verbatim Exchange-Rate & Share Conversion Math (`SharesManager.1.sol:200-239`) -/

def underlyingBalanceFromShares (s : LsEthWorld) (shares : Nat) : Nat := -- `SharesManager.1.sol:90-92, 200-208`
  if s.totalShares == 0 then 0 else (shares * s.totalUnderlyingSupply) / s.totalShares

def sharesFromUnderlyingBalance (s : LsEthWorld) (underlying : Nat) : Nat := -- `SharesManager.1.sol:95-97, 213-221`
  if s.totalUnderlyingSupply == 0 then 0 else (underlying * s.totalShares) / s.totalUnderlyingSupply

def mintSharesAmount (s : LsEthWorld) (ethAmount : Nat) : Nat := -- `SharesManager.1.sol:228-239`
  if s.totalUnderlyingSupply == 0 || s.totalShares == 0 then ethAmount
  else (ethAmount * s.totalShares) / s.totalUnderlyingSupply

def exchangeRate (s : LsEthWorld) : Nat := underlyingBalanceFromShares s ONE_ETH

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | deposit       (caller : LsEthAccount) (ethAmount : Nat)
  | requestRedeem (caller : LsEthAccount) (lsEthAmount : Nat)
  | transfer      (sender recipient : LsEthAccount) (lsEthAmount : Nat)
  deriving DecidableEq, Repr

inductive OracleAdminAction where
  | syncBalanceReward (rewardEth : Nat)
  | syncBalanceSlash  (slashEth : Nat) (enableContainment : Bool)
  | fulfillRedeem     (sharesToBurn : Nat)
  | setAllowlisted    (account : Address) (allowed : Bool)
  deriving DecidableEq, Repr

def stepUser (s : LsEthWorld) (act : UserAction) : RuntimeResult LsEthWorld :=
  match act with
  | .deposit caller ethAmount => -- `UserDepositManager.1.sol:45-55`, `River.1.sol:318-328, 453-455`
      if s.paused then .error (.Revert "SlashingContainmentModeEnabled")
      else if ethAmount == 0 then .error (.Revert "EmptyDeposit")
      else if !s.allowlisted caller.toAddr then .error (.Revert "Unauthorized")
      else
        let minted := mintSharesAmount s ethAmount
        .ok { s with
          totalUnderlyingSupply := s.totalUnderlyingSupply + ethAmount
          totalShares := s.totalShares + minted
          userShares := updShares s.userShares caller (s.userShares caller + minted) }
  | .requestRedeem caller lsEthAmount => -- `River.1.sol:199-210`, `Allowlist.1.sol:70-78`
      if s.paused then .error (.Revert "SlashingContainmentModeEnabled")
      else if !s.allowlisted caller.toAddr then .error (.Revert "Unauthorized")
      else if lsEthAmount == 0 then .error (.Revert "NullTransfer")
      else if lsEthAmount > s.userShares caller then .error (.Revert "BalanceTooLow")
      else
        let afterSub := updShares s.userShares caller (s.userShares caller - lsEthAmount)
        .ok { s with userShares := updShares afterSub .redeemManager (afterSub .redeemManager + lsEthAmount) }
  | .transfer sender recipient lsEthAmount => -- `SharesManager.1.sol:105-116, 188-195`
      if lsEthAmount == 0 then .error (.Revert "NullTransfer")
      else if lsEthAmount > s.userShares sender then .error (.Revert "BalanceTooLow")
      else
        let afterSub := updShares s.userShares sender (s.userShares sender - lsEthAmount)
        .ok { s with userShares := updShares afterSub recipient (afterSub recipient + lsEthAmount) }

def stepOracleAdmin (s : LsEthWorld) (act : OracleAdminAction) : RuntimeResult LsEthWorld :=
  match act with
  | .syncBalanceReward rewardEth => -- `OracleManager.1.sol:350-366`
      .ok { s with totalUnderlyingSupply := s.totalUnderlyingSupply + rewardEth }
  | .syncBalanceSlash slashEth enableContainment => -- `OracleManager.1.sol:366-388, 475-481`
      if s.totalShares > 0 && slashEth ≥ s.totalUnderlyingSupply then
        .error (.Revert "TotalValidatorBalanceDecreaseOutOfBound")
      else .ok { s with totalUnderlyingSupply := s.totalUnderlyingSupply - slashEth, paused := enableContainment }
  | .fulfillRedeem sharesToBurn => -- `River.1.sol:498-533` (`_reportWithdrawToRedeemManager`)
      if sharesToBurn == 0 then .error (.Revert "ZERO_BURN")
      else if sharesToBurn > s.userShares .redeemManager then .error (.Revert "BalanceTooLow")
      else
        let ethOut := underlyingBalanceFromShares s sharesToBurn
        .ok { s with
          totalUnderlyingSupply := s.totalUnderlyingSupply - ethOut
          totalShares := s.totalShares - sharesToBurn
          userShares := updShares s.userShares .redeemManager (s.userShares .redeemManager - sharesToBurn) }
  | .setAllowlisted account allowed => -- `Allowlist.1.sol:93-155`
      .ok { s with allowlisted := updAllowlist s.allowlisted account allowed }

/-! ### Global Invariant & Wrapper-Free Composition -/

def LsEthGlobalInv (s : LsEthWorld) : Prop :=
  sumUserShares s = s.totalShares ∧ (s.totalShares > 0 → s.totalUnderlyingSupply > 0)

def lsEthSystem (init : LsEthWorld → Prop) :
    EvmSystem LsEthWorld (Action2 UserAction OracleAdminAction) :=
  compose2 init stepUser stepOracleAdmin

private theorem sum_upd_add (f : LsEthAccount → Nat) (a : LsEthAccount) (d : Nat) :
    (updShares f a (f a + d) .alice + updShares f a (f a + d) .bob +
     updShares f a (f a + d) .attacker + updShares f a (f a + d) .redeemManager) =
    (f .alice + f .bob + f .attacker + f .redeemManager) + d := by cases a <;> simp [updShares] <;> omega

private theorem sum_upd_sub (f : LsEthAccount → Nat) (a : LsEthAccount) (d : Nat) (h : d ≤ f a) :
    (updShares f a (f a - d) .alice + updShares f a (f a - d) .bob +
     updShares f a (f a - d) .attacker + updShares f a (f a - d) .redeemManager) + d =
    (f .alice + f .bob + f .attacker + f .redeemManager) := by cases a <;> simp [updShares] <;> omega

private theorem burn_partial_leaves_eth_pos (r supply tot : Nat)
    (hLt : r < supply) (hTot : tot > 0) : (r * tot) / supply < tot := by
  have hSupPos : supply > 0 := by omega
  have hMulLt : r * tot < supply * tot := Nat.mul_lt_mul_of_pos_right hLt hTot
  rw [Nat.div_lt_iff_lt_mul hSupPos]; simpa [Nat.mul_comm] using hMulLt

theorem stepUser_preserves_inv (s : LsEthWorld) (act : UserAction) (s' : LsEthWorld)
    (hInv : LsEthGlobalInv s) (hStep : stepUser s act = .ok s') : LsEthGlobalInv s' := by
  rcases hInv with ⟨hSum, hPos⟩
  cases act with
  | deposit caller ethAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userShares caller (mintSharesAmount s ethAmount)
      have hEthPos : ethAmount > 0 := by cases ethAmount with | zero => simp at hNz | succ _ => omega
      simp only [LsEthGlobalInv, sumUserShares] at *; exact ⟨by omega, fun _ => by omega⟩
  | requestRedeem caller lsEthAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userShares caller lsEthAmount (by omega)
      have hAdd := sum_upd_add (updShares s.userShares caller (s.userShares caller - lsEthAmount))
        .redeemManager lsEthAmount
      simp only [LsEthGlobalInv, sumUserShares] at *; exact ⟨by omega, hPos⟩
  | transfer sender recipient lsEthAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userShares sender lsEthAmount (by omega)
      have hAdd := sum_upd_add (updShares s.userShares sender (s.userShares sender - lsEthAmount))
        recipient lsEthAmount
      simp only [LsEthGlobalInv, sumUserShares] at *; exact ⟨by omega, hPos⟩

theorem stepOracleAdmin_preserves_inv (s : LsEthWorld) (act : OracleAdminAction) (s' : LsEthWorld)
    (hInv : LsEthGlobalInv s) (hStep : stepOracleAdmin s act = .ok s') : LsEthGlobalInv s' := by
  rcases hInv with ⟨hSum, hPos⟩
  cases act with
  | syncBalanceReward rewardEth =>
      simp only [stepOracleAdmin] at hStep; injection hStep with hEq; subst hEq
      simp only [LsEthGlobalInv, sumUserShares] at *
      exact ⟨hSum, fun h => by have := hPos h; omega⟩
  | syncBalanceSlash slashEth enableContainment =>
      simp only [stepOracleAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨hBound, hStep⟩
      injection hStep with hEq; subst hEq
      simp only [LsEthGlobalInv, sumUserShares] at *
      refine ⟨hSum, fun hSup => ?_⟩
      by_cases hGe : slashEth ≥ s.totalUnderlyingSupply
      · simp [hSup, hGe] at hBound
      · omega
  | fulfillRedeem sharesToBurn =>
      simp only [stepOracleAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hLeSup : sharesToBurn ≤ s.totalShares := by unfold sumUserShares at hSum; omega
      have hSub := sum_upd_sub s.userShares .redeemManager sharesToBurn (by omega)
      have hPos' : s.totalShares - sharesToBurn > 0 →
          s.totalUnderlyingSupply - underlyingBalanceFromShares s sharesToBurn > 0 := by
        intro hRem
        have hTotPos : s.totalUnderlyingSupply > 0 := hPos (by omega)
        have hNe : (s.totalShares == 0) = false := by
          cases h : (s.totalShares == 0) with
          | false => rfl | true => have : s.totalShares = 0 := beq_iff_eq.mp h; omega
        have hEthLt : underlyingBalanceFromShares s sharesToBurn < s.totalUnderlyingSupply := by
          unfold underlyingBalanceFromShares; simp [hNe]
          exact burn_partial_leaves_eth_pos sharesToBurn s.totalShares s.totalUnderlyingSupply (by omega) hTotPos
        omega
      simp only [LsEthGlobalInv, sumUserShares] at *; exact ⟨by omega, hPos'⟩
  | setAllowlisted account allowed =>
      simp only [stepOracleAdmin] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSum, hPos⟩

/-- **Inductive LsETH Share Conservation Theorem**: `sumUserShares s = s.totalShares` and positive shares imply positive ETH. -/
theorem lseth_share_conservation_inductive (init : LsEthWorld → Prop)
    (hInit : ∀ s, init s → LsEthGlobalInv s) :
    ∀ s, Reachable (lsEthSystem init) s → LsEthGlobalInv s :=
  compose2_inductive_invariant init LsEthGlobalInv stepUser stepOracleAdmin
    hInit stepUser_preserves_inv stepOracleAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Allowlist KYC Gating + Beacon Slashing Seam) -/

def witnessLsEthState : LsEthWorld := {
  totalUnderlyingSupply := 120 * ONE_ETH, totalShares := 100 * ONE_ETH
  userShares := fun a =>
    if a == .alice then 50 * ONE_ETH else if a == .bob then 40 * ONE_ETH
    else if a == .attacker then 10 * ONE_ETH else 0
  allowlisted := fun a => a == LsEthAccount.alice.toAddr || a == LsEthAccount.bob.toAddr
  paused := false }

theorem witnessLsEthState_valid : LsEthGlobalInv witnessLsEthState :=
  ⟨by decide, fun _ => by decide⟩

/-- **Real Seam / Counterexample Theorem**:
    1. Allowlist/KYC gating (`Allowlist.1.sol:70-78`, `River.1.sol:204, 321`) blocks non-allowlisted
       accounts on BOTH `deposit` and `requestRedeem` (`Unauthorized`), even when holding LsETH.
    2. Negative Beacon `syncBalanceSlash` (`OracleManager.1.sol:366-388`, `River.1.sol:435-455`)
       preserves `LsEthGlobalInv` and `userShares`, yet strictly drops `exchangeRate`
       (`1.10e18 < 1.20e18`) and enables `slashingContainmentMode` (blocking even allowlisted `alice`). -/
theorem counterexample_lseth_allowlist_and_slashing_seam :
    LsEthGlobalInv witnessLsEthState ∧
    stepUser witnessLsEthState (.deposit .attacker (10 * ONE_ETH)) = .error (.Revert "Unauthorized") ∧
    stepUser witnessLsEthState (.requestRedeem .attacker (10 * ONE_ETH)) = .error (.Revert "Unauthorized") ∧
    (∃ s', stepOracleAdmin witnessLsEthState (.syncBalanceSlash (10 * ONE_ETH) true) = .ok s' ∧
      LsEthGlobalInv s' ∧
      s'.userShares .alice = witnessLsEthState.userShares .alice ∧
      exchangeRate s' < exchangeRate witnessLsEthState ∧
      stepUser s' (.requestRedeem .alice (10 * ONE_ETH)) =
        .error (.Revert "SlashingContainmentModeEnabled")) :=
  ⟨witnessLsEthState_valid, rfl, rfl,
   ⟨{ witnessLsEthState with totalUnderlyingSupply := 110 * ONE_ETH, paused := true },
    rfl, ⟨by decide, fun _ => by decide⟩, rfl, by decide, rfl⟩⟩

end Evm.Protocols.LiquidCollective
