/-
  Evm/Protocols/Stader/Global.lean — Formal Verification of Stader (`ETHx`)
  Audited sources (`/home/pgi/trading/audits/evm-next65/stader/contracts/`):
    - `StaderStakePoolsManager.sol` (124-195, 270-342), `ETHx.sol` (19-88)
    - `UserWithdrawalManager.sol` (115-201), `library/UtilLib.sol` (149-159)
    - `StaderOracle.sol` (170-204), `StaderConfig.sol` (98-105)
  Composes raw subsystems (`stepUser` + `stepOracleAdmin`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Stader
open Evm.Vm Evm.Runtime

inductive StaderAccount where | alice | bob | operator | treasury deriving DecidableEq, Repr, Inhabited
def StaderAccount.toAddr : StaderAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .operator => addr 0x09E8 | .treasury => addr 0x7BEA
def WAD : Nat := 10 ^ 18 -- `StaderConfig.sol:98` (`DECIMALS = 1e18`)

/-- Global Stader `ETHx` state (`StaderStakePoolsManager` + `ETHx` + `UserWithdrawalManager` + `StaderOracle`). -/
structure StaderWorld where
  totalAssetsEth       : Nat                 -- `StaderStakePoolsManager.totalAssets()` (`StaderStakePoolsManager.sol:134-136`)
  totalEthxSupply      : Nat                 -- `ETHx.totalSupply()` / `StaderOracle.exchangeRate.totalETHXSupply`
  reportingOracleRate  : Nat                 -- `getExchangeRate()` in WAD (`UtilLib.sol:149-159`)
  paused               : Bool                -- `PausableUpgradeable.paused()` (`StaderStakePoolsManager.sol:31`, `ETHx.sol:19`)
  userEthx             : StaderAccount → Nat -- `ETHx._balances[user]` (`ETHx.sol:19`)
  lockedWithdrawEthx   : StaderAccount → Nat -- `ETHx` locked in `UserWithdrawalManager` (`UserWithdrawalManager.sol:124`)
  pendingWithdrawEth   : StaderAccount → Nat -- `userWithdrawRequests[id].ethExpected` (`UserWithdrawalManager.sol:45, 126`)
  finalizedWithdrawEth : StaderAccount → Nat -- `userWithdrawRequests[id].ethFinalized` (`UserWithdrawalManager.sol:46, 164`)
  requestBlock         : StaderAccount → Nat -- `userWithdrawRequests[id].requestBlock` (`UserWithdrawalManager.sol:47, 126`)
  currentBlock         : Nat                 -- `block.number`
  minBlockDelay        : Nat                 -- `MIN_BLOCK_DELAY_TO_FINALIZE_WITHDRAW_REQUEST` (`StaderConfig.sol:105` = 600)

def sumAccounts (f : StaderAccount → Nat) : Nat := f .alice + f .bob + f .operator + f .treasury
def updAcc (f : StaderAccount → Nat) (a : StaderAccount) (v : Nat) : StaderAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Stader Exchange Rate & Share Conversion Math -/
def computeExchangeRate (totalEth totalSupply : Nat) : Nat := -- `library/UtilLib.sol:149-159`
  if totalEth == 0 || totalSupply == 0 then WAD else (totalEth * WAD) / totalSupply
def getExchangeRate (s : StaderWorld) : Nat := computeExchangeRate s.totalAssetsEth s.totalEthxSupply
def convertToShares (s : StaderWorld) (assets : Nat) : Nat := -- `StaderStakePoolsManager.sol:289-295`
  if assets == 0 || s.totalEthxSupply == 0 then assets else (assets * s.totalEthxSupply) / s.totalAssetsEth
def convertToAssets (s : StaderWorld) (shares : Nat) : Nat := -- `StaderStakePoolsManager.sol:312-316`
  if s.totalEthxSupply == 0 then shares else (shares * s.totalAssetsEth) / s.totalEthxSupply

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive UserAction where
  | deposit (caller : StaderAccount) (assets : Nat) | transferEthx (fromAcc toAcc : StaderAccount) (amount : Nat)
  | requestWithdraw (caller : StaderAccount) (ethxAmount : Nat) | finalizeWithdraw (owner : StaderAccount)
  | claim (caller : StaderAccount) deriving DecidableEq, Repr

inductive OracleAdminAction where
  | reportReward (profit : Nat) | reportSlashing (penalty : Nat)
  | setPaused (p : Bool) | advanceBlock (delta : Nat) deriving DecidableEq, Repr

def stepUser (s : StaderWorld) (act : UserAction) : RuntimeResult StaderWorld :=
  match act with
  | .deposit caller assets => -- `StaderStakePoolsManager.sol:187-195, 330-342`
      if s.paused then .error (.Revert "Pausable: paused")
      else if assets == 0 then .error (.Revert "InvalidDepositAmount")
      else if s.totalEthxSupply > 0 && s.totalAssetsEth == 0 then .error (.Revert "VaultUnhealthy")
      else let shares := convertToShares s assets
        let newAssets := s.totalAssetsEth + assets; let newSupply := s.totalEthxSupply + shares
        .ok { s with totalAssetsEth := newAssets, totalEthxSupply := newSupply
                     reportingOracleRate := computeExchangeRate newAssets newSupply
                     userEthx := updAcc s.userEthx caller (s.userEthx caller + shares) }
  | .transferEthx fromAcc toAcc amount => -- `ETHx.sol:79-81` (`_beforeTokenTransfer` `whenNotPaused`)
      if s.paused then .error (.Revert "Pausable: paused")
      else if amount > s.userEthx fromAcc then .error .InsufficientBalance
      else if fromAcc == toAcc then .ok s
      else let u1 := updAcc s.userEthx fromAcc (s.userEthx fromAcc - amount)
        .ok { s with userEthx := updAcc u1 toAcc (u1 toAcc + amount) }
  | .requestWithdraw caller ethxAmount => -- `UserWithdrawalManager.sol:115-131`
      if s.paused then .error (.Revert "Pausable: paused")
      else if ethxAmount == 0 then .error (.Revert "InvalidWithdrawAmount")
      else if ethxAmount > s.userEthx caller then .error .InsufficientBalance
      else if s.lockedWithdrawEthx caller > 0 then .error (.Revert "PendingRequestExists")
      else let assets := convertToAssets s ethxAmount
        if assets == 0 then .error (.Revert "InvalidWithdrawAmount")
        else .ok { s with userEthx := updAcc s.userEthx caller (s.userEthx caller - ethxAmount)
                          lockedWithdrawEthx := updAcc s.lockedWithdrawEthx caller (s.lockedWithdrawEthx caller + ethxAmount)
                          pendingWithdrawEth := updAcc s.pendingWithdrawEth caller assets
                          requestBlock := updAcc s.requestBlock caller s.currentBlock }
  | .finalizeWithdraw owner => -- `UserWithdrawalManager.sol:137-179`
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.totalEthxSupply > 0 && s.totalAssetsEth == 0 then .error (.Revert "ProtocolNotHealthy")
      else let locked := s.lockedWithdrawEthx owner
        if locked == 0 then .error (.Revert "NoPendingRequest")
        else if s.requestBlock owner + s.minBlockDelay > s.currentBlock then .error (.Revert "FinalizationDelayNotElapsed")
        else let payout := Nat.min (s.pendingWithdrawEth owner) ((locked * getExchangeRate s) / WAD) -- `UserWithdrawalManager.sol:156`
          if payout > s.totalAssetsEth then .error (.Revert "InsufficientPooledETH")
          else if s.totalEthxSupply - locked > 0 && s.totalAssetsEth - payout == 0 then .error (.Revert "InsufficientPooledETH")
          else let newAssets := s.totalAssetsEth - payout; let newSupply := s.totalEthxSupply - locked
            .ok { s with totalAssetsEth := newAssets, totalEthxSupply := newSupply
                         reportingOracleRate := computeExchangeRate newAssets newSupply
                         lockedWithdrawEthx := updAcc s.lockedWithdrawEthx owner 0
                         pendingWithdrawEth := updAcc s.pendingWithdrawEth owner 0
                         finalizedWithdrawEth := updAcc s.finalizedWithdrawEth owner (s.finalizedWithdrawEth owner + payout) }
  | .claim caller => -- `UserWithdrawalManager.sol:185-201`
      if s.finalizedWithdrawEth caller == 0 then .error (.Revert "requestIdNotFinalized")
      else .ok { s with finalizedWithdrawEth := updAcc s.finalizedWithdrawEth caller 0 }

def stepOracleAdmin (s : StaderWorld) (act : OracleAdminAction) : RuntimeResult StaderWorld :=
  match act with
  | .reportReward profit => -- `StaderOracle.sol:170-178`
      let newAssets := s.totalAssetsEth + profit
      .ok { s with totalAssetsEth := newAssets, reportingOracleRate := computeExchangeRate newAssets s.totalEthxSupply }
  | .reportSlashing penalty => -- `StaderOracle.sol:170-204`
      if penalty == 0 then .ok s
      else if s.totalEthxSupply > 0 && penalty ≥ s.totalAssetsEth then .error (.Revert "TotalSlash")
      else if penalty > s.totalAssetsEth then .error (.Revert "Underflow")
      else let newAssets := s.totalAssetsEth - penalty
        .ok { s with totalAssetsEth := newAssets, reportingOracleRate := computeExchangeRate newAssets s.totalEthxSupply }
  | .setPaused p => .ok { s with paused := p } -- `StaderStakePoolsManager.sol:270-281`, `ETHx.sol:66-77`
  | .advanceBlock delta => .ok { s with currentBlock := s.currentBlock + delta }

/-! ### Global Invariant & Wrapper-Free Composition -/
def StaderGlobalInv (s : StaderWorld) : Prop :=
  sumAccounts s.userEthx + sumAccounts s.lockedWithdrawEthx = s.totalEthxSupply ∧
  (s.totalEthxSupply > 0 → s.totalAssetsEth > 0) ∧
  s.reportingOracleRate = getExchangeRate s ∧ s.minBlockDelay > 0

def staderSystem (init : StaderWorld → Prop) :
    EvmSystem StaderWorld (Action2 UserAction OracleAdminAction) := compose2 init stepUser stepOracleAdmin

private theorem sum_upd_add (f : StaderAccount → Nat) (a : StaderAccount) (d : Nat) :
    sumAccounts (updAcc f a (f a + d)) = sumAccounts f + d := by cases a <;> simp [sumAccounts, updAcc] <;> omega
private theorem sum_upd_sub (f : StaderAccount → Nat) (a : StaderAccount) (d : Nat) (h : d ≤ f a) :
    sumAccounts (updAcc f a (f a - d)) + d = sumAccounts f := by cases a <;> simp [sumAccounts, updAcc] <;> omega
private theorem sum_upd_zero (f : StaderAccount → Nat) (a : StaderAccount) :
    sumAccounts (updAcc f a 0) + f a = sumAccounts f := by cases a <;> simp [sumAccounts, updAcc] <;> omega
private theorem sum_transfer (f : StaderAccount → Nat) (a b : StaderAccount) (d : Nat)
    (hNe : a ≠ b) (hLe : d ≤ f a) :
    let u1 := updAcc f a (f a - d)
    sumAccounts (updAcc u1 b (u1 b + d)) = sumAccounts f := by cases a <;> cases b <;> simp_all [sumAccounts, updAcc] <;> omega

theorem stepUser_preserves_inv (s : StaderWorld) (act : UserAction) (s' : StaderWorld)
    (hInv : StaderGlobalInv s) (hStep : stepUser s act = .ok s') : StaderGlobalInv s' := by
  rcases hInv with ⟨hSup, hPos, hRate, hDelay⟩
  cases act with
  | deposit caller assets =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hAdd := sum_upd_add s.userEthx caller (convertToShares s assets)
      have hAPos : assets > 0 := by cases assets with | zero => simp at hNz | succ _ => omega
      simp only [StaderGlobalInv]; exact ⟨by omega, fun _ => by omega, rfl, hDelay⟩
  | transferEthx fromAcc toAcc amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : fromAcc = toAcc
      · simp [hEqAcc] at hStep; subst hStep; exact ⟨hSup, hPos, hRate, hDelay⟩
      · simp only [beq_false_of_ne hEqAcc] at hStep; injection hStep with hEq; subst hEq
        have hTr := sum_transfer s.userEthx fromAcc toAcc amount hEqAcc (by omega)
        simp only [StaderGlobalInv]; exact ⟨by omega, hPos, hRate, hDelay⟩
  | requestWithdraw caller ethxAmount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hSub := sum_upd_sub s.userEthx caller ethxAmount (by omega)
      have hAdd := sum_upd_add s.lockedWithdrawEthx caller ethxAmount
      simp only [StaderGlobalInv]; exact ⟨by omega, hPos, hRate, hDelay⟩
  | finalizeWithdraw owner =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRemPos, hStep⟩; injection hStep with hEq; subst hEq
      have hZ := sum_upd_zero s.lockedWithdrawEthx owner
      simp only [StaderGlobalInv]; refine ⟨by omega, fun hS => ?_, rfl, hDelay⟩
      by_cases hA0 : s.totalAssetsEth - Nat.min (s.pendingWithdrawEth owner) ((s.lockedWithdrawEthx owner * getExchangeRate s) / WAD) = 0
      · simp [hS, hA0] at hRemPos
      · omega
  | claim caller =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [StaderGlobalInv]; exact ⟨hSup, hPos, hRate, hDelay⟩

theorem stepOracleAdmin_preserves_inv (s : StaderWorld) (act : OracleAdminAction) (s' : StaderWorld)
    (hInv : StaderGlobalInv s) (hStep : stepOracleAdmin s act = .ok s') : StaderGlobalInv s' := by
  rcases hInv with ⟨hSup, hPos, hRate, hDelay⟩
  cases act with
  | reportReward profit =>
      simp only [stepOracleAdmin] at hStep; injection hStep with hEq; subst hEq
      simp only [StaderGlobalInv]; exact ⟨hSup, fun h => by have := hPos h; omega, rfl, hDelay⟩
  | reportSlashing penalty =>
      simp only [stepOracleAdmin] at hStep
      by_cases hZ : penalty = 0
      · simp [hZ] at hStep; subst hStep; exact ⟨hSup, hPos, hRate, hDelay⟩
      · simp only [beq_false_of_ne hZ] at hStep; rcases ite_err_eq_ok hStep with ⟨hNotTot, hStep⟩
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
        simp only [StaderGlobalInv]; refine ⟨hSup, fun hS => ?_, rfl, hDelay⟩
        by_cases hGe : penalty ≥ s.totalAssetsEth
        · simp [hS, hGe] at hNotTot
        · omega
  | setPaused p =>
      simp only [stepOracleAdmin] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hPos, hRate, hDelay⟩
  | advanceBlock delta =>
      simp only [stepOracleAdmin] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hPos, hRate, hDelay⟩

/-- **Inductive ETHx Supply Conservation Theorem** (`compose2_inductive_invariant`, zero wrapper guards). -/
theorem stader_supply_conservation_inductive (init : StaderWorld → Prop) (hInit : ∀ s, init s → StaderGlobalInv s) :
    ∀ s, Reachable (staderSystem init) s → StaderGlobalInv s :=
  compose2_inductive_invariant init StaderGlobalInv stepUser stepOracleAdmin hInit stepUser_preserves_inv stepOracleAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Slashing Rate Drop + Withdrawal Queue Delay Seam) -/
def witnessStaderState : StaderWorld := {
  totalAssetsEth := 200 * WAD, totalEthxSupply := 200 * WAD, reportingOracleRate := WAD, paused := false
  userEthx := fun a => if a == .alice || a == .bob then 100 * WAD else 0
  lockedWithdrawEthx := fun _ => 0, pendingWithdrawEth := fun _ => 0
  finalizedWithdrawEth := fun _ => 0, requestBlock := fun _ => 0, currentBlock := 1000, minBlockDelay := 600 }
def witnessS1 : StaderWorld := { witnessStaderState with
  userEthx := updAcc witnessStaderState.userEthx .alice 0
  lockedWithdrawEthx := updAcc witnessStaderState.lockedWithdrawEthx .alice (100 * WAD)
  pendingWithdrawEth := updAcc witnessStaderState.pendingWithdrawEth .alice (100 * WAD)
  requestBlock := updAcc witnessStaderState.requestBlock .alice 1000 }
def witnessS2 : StaderWorld := { witnessS1 with
  totalAssetsEth := 180 * WAD, reportingOracleRate := computeExchangeRate (180 * WAD) (200 * WAD) }
def witnessS3 : StaderWorld := { witnessS2 with currentBlock := 1600 }
theorem witnessStaderState_valid : StaderGlobalInv witnessStaderState := ⟨by decide, fun _ => by decide, by decide, by decide⟩
/-- **Real Seam / Counterexample Theorem** (`StaderStakePoolsManager.sol:124-131`, `UtilLib.sol:149-159`,
    `UserWithdrawalManager.sol:115-188`, `StaderOracle.sol:170-204`):
    1. Alice queues `100 ETHx` (`s1`); immediate `claim` & `finalizeWithdraw` revert due to delay.
    2. Validator slashing (`20 ETH`) drops `getExchangeRate` from `1.0e18` to `0.9e18` (`s2`).
    3. After the 600-block delay (`s3`), `finalizeWithdraw` (`s4`) haircuts Alice's payout to `90 ETH < 100 ETH`. -/
theorem counterexample_stader_slashing_and_queue_seam :
    StaderGlobalInv witnessStaderState ∧ ∃ s1 s2 s3 s4,
      stepUser witnessStaderState (.requestWithdraw .alice (100 * WAD)) = .ok s1 ∧
      stepUser s1 (.claim .alice) = .error (.Revert "requestIdNotFinalized") ∧
      stepUser s1 (.finalizeWithdraw .alice) = .error (.Revert "FinalizationDelayNotElapsed") ∧
      stepOracleAdmin s1 (.reportSlashing (20 * WAD)) = .ok s2 ∧ StaderGlobalInv s2 ∧
      getExchangeRate s2 < getExchangeRate witnessStaderState ∧
      stepOracleAdmin s2 (.advanceBlock 600) = .ok s3 ∧
      stepUser s3 (.finalizeWithdraw .alice) = .ok s4 ∧ StaderGlobalInv s4 ∧
      s4.finalizedWithdrawEth .alice < s1.pendingWithdrawEth .alice := by
  have hReq : stepUser witnessStaderState (.requestWithdraw .alice (100 * WAD)) = .ok witnessS1 := by
    simp [stepUser, witnessStaderState, witnessS1, convertToAssets, WAD]
  have hInv1 := stepUser_preserves_inv _ _ _ witnessStaderState_valid hReq
  have hClaim : stepUser witnessS1 (.claim .alice) = .error (.Revert "requestIdNotFinalized") := by simp [stepUser, witnessS1, witnessStaderState]
  have hDelay : stepUser witnessS1 (.finalizeWithdraw .alice) = .error (.Revert "FinalizationDelayNotElapsed") := by simp [stepUser, witnessS1, witnessStaderState, updAcc, WAD]
  have hSlash : stepOracleAdmin witnessS1 (.reportSlashing (20 * WAD)) = .ok witnessS2 := by simp [stepOracleAdmin, witnessS1, witnessS2, witnessStaderState, WAD]
  have hInv2 := stepOracleAdmin_preserves_inv _ _ _ hInv1 hSlash
  have hAdv : stepOracleAdmin witnessS2 (.advanceBlock 600) = .ok witnessS3 := rfl
  have hInv3 := stepOracleAdmin_preserves_inv _ _ _ hInv2 hAdv
  cases hFin : stepUser witnessS3 (.finalizeWithdraw .alice) with
  | error _ => exfalso; revert hFin; simp [stepUser, witnessS3, witnessS2, witnessS1, witnessStaderState, updAcc, getExchangeRate, computeExchangeRate, WAD]
  | ok s4 =>
      have hInv4 := stepUser_preserves_inv _ _ _ hInv3 hFin
      have hDec := hFin; simp [stepUser, witnessS3, witnessS2, witnessS1, witnessStaderState, updAcc, getExchangeRate, computeExchangeRate, WAD] at hDec
      exact ⟨witnessStaderState_valid, witnessS1, witnessS2, witnessS3, s4, hReq, hClaim, hDelay, hSlash, hInv2,
        by decide, hAdv, hFin, hInv4, by rw [← hDec]; simp [updAcc, witnessS1, witnessStaderState, WAD]⟩
end Evm.Protocols.Stader
