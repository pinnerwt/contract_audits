/-
  Evm/Protocols/Lagoon/Global.lean — Formal Verification of Lagoon Vault (`lagoon-v0` v0.6.0, ERC-7540 Async Vault)
  Audited Solidity (`/home/pgi/trading/audits/evm-next45/lagoon/src/v0.6.0/`):
    - `ERC7540.sol` (60-86, 100-109, 210-242, 419-457, 492-527, 640-650)
    - `libraries/ERC7540Lib.sol` (126-180, 248-281, 396-439, 538-589, 633-735)
    - `vault/Vault-v0.6.0.sol` (92-120, 159-179, 279-285, 456-530, 596-603), `Silo.sol` (12-27)
  Composes raw `stepUserAsync` + `stepCuratorOracle` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Lagoon
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive LagoonAccount where | alice | bob | attacker | safe deriving DecidableEq, Repr, Inhabited
def LagoonAccount.toAddr : LagoonAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .safe => addr 0x5AFE
def WAD : Nat := 10 ^ 18

/-- Global Lagoon ERC-7540 Async Vault state (`ERC7540.sol:60-86`, `ERC7540Lib.sol:126-180, 633-735`). -/
structure LagoonWorld where
  totalAssets          : Nat                  -- `$.totalAssets` (`ERC7540.sol:61`)
  totalShares          : Nat                  -- `totalSupply()` (`ERC7540Lib.sol:646, 703`)
  pendingDepositAssets : Nat                  -- `asset.balanceOf(pendingSilo)` (`ERC7540Lib.sol:165, 430`)
  pendingRedeemShares  : Nat                  -- `vault.balanceOf(pendingSilo)` (`ERC7540.sol:453`, `ERC7540Lib.sol:166`)
  vaultHeldShares      : Nat                  -- `vault.balanceOf(address(this))` (`ERC7540Lib.sol:663`)
  vaultLiquidAssets    : Nat                  -- Settled redeem assets in `address(this)` (`ERC7540Lib.sol:586, 730`)
  safeCustodyBal       : Nat                  -- `asset.balanceOf(safe)` (`ERC7540Lib.sol:670, 698, 730`)
  epochId              : Nat                  -- `$.redeemEpochId` (`ERC7540.sol:101`, `ERC7540Lib.sol:173`)
  lastSettledEpoch     : Nat                  -- `$.lastRedeemEpochIdSettled` (`ERC7540.sol:68`, `ERC7540Lib.sol:728`)
  valuationOracle      : Option Nat           -- `$.newTotalAssets`: `none` == `type(uint256).max` (`ERC7540Lib.sol:132`)
  settledAssetsSnap    : Nat                  -- `settles[id].totalAssets` (`ERC7540Lib.sol:708`)
  settledSharesSnap    : Nat                  -- `settles[id].totalSupply` (`ERC7540Lib.sol:709`)
  userShares           : LagoonAccount → Nat  -- Per-account ERC-20 share balances
  userRedeemReq        : LagoonAccount → Nat  -- Per-account `epochs[ep].redeemRequest[u]` (`ERC7540.sol:451`)
  userRedeemEpoch      : LagoonAccount → Nat  -- Per-account `lastRedeemRequestId[u]` (`ERC7540.sol:72, 449`)
  userClaimableRedeem  : LagoonAccount → Nat  -- Settled redeem shares awaiting `_redeem` (`ERC7540Lib.sol:582`)
  asset                : TokenSpec            -- Underlying ERC-20 token profile

def sumAcc (f : LagoonAccount → Nat) : Nat := f .alice + f .bob + f .attacker + f .safe
def updAcc (f : LagoonAccount → Nat) (a : LagoonAccount) (v : Nat) : LagoonAccount → Nat :=
  fun x => if x == a then v else f x
def convertToAssets (shares totAssets totShares : Nat) : Nat := (shares * (totAssets + 1)) / (totShares + 1)
def convertToShares (assets totAssets totShares : Nat) : Nat := (assets * (totShares + 1)) / (totAssets + 1)
inductive UserAsyncAction where
  | requestDeposit (caller : LagoonAccount) (assets : Nat) | requestRedeem (caller : LagoonAccount) (shares : Nat)
  | cancelRequestRedeem (caller : LagoonAccount) | claimRedeem (caller : LagoonAccount)
  | transferShares (sender recipient : LagoonAccount) (amount : Nat) deriving DecidableEq, Repr
inductive CuratorOracleAction where
  | updateNewTotalAssets (newTotalAssets : Nat) | settleDeposit (expectedNewTotalAssets : Nat)
  | settleRedeem (expectedNewTotalAssets : Nat) | safeDeployStrategy (amount : Nat)
  | safeRecallStrategy (amount : Nat) deriving DecidableEq, Repr

def stepUserAsync (s : LagoonWorld) (act : UserAsyncAction) : RuntimeResult LagoonWorld :=
  match act with
  | .requestDeposit _ assets => -- `ERC7540Lib.sol:396-439`: transfers assets to `pendingSilo`
      if assets == 0 then .error (.Revert "ZeroAssets")
      else .ok { s with pendingDepositAssets := s.pendingDepositAssets + deliveredAmount s.asset assets }
  | .requestRedeem caller shares => -- `ERC7540.sol:419-457`: locks shares in `pendingSilo`, NO burn
      if shares == 0 then .error (.Revert "ZeroShares")
      else if shares > s.userShares caller then .error .InsufficientBalance
      else if s.userRedeemEpoch caller != s.epochId && s.userRedeemReq caller > 0 then .error (.Revert "OnlyOneRequestAllowed")
      else .ok { s with pendingRedeemShares := s.pendingRedeemShares + shares
                        userShares := updAcc s.userShares caller (s.userShares caller - shares)
                        userRedeemReq := updAcc s.userRedeemReq caller (s.userRedeemReq caller + shares)
                        userRedeemEpoch := updAcc s.userRedeemEpoch caller s.epochId }
  | .cancelRequestRedeem caller => -- `ERC7540Lib.sol:538-553`: only cancelable in same `redeemEpochId`
      let req := s.userRedeemReq caller
      if s.userRedeemEpoch caller != s.epochId then .error (.Revert "RequestNotCancelable")
      else if req == 0 then .error (.Revert "ZeroShares")
      else .ok { s with pendingRedeemShares := s.pendingRedeemShares - req
                        userShares := updAcc s.userShares caller (s.userShares caller + req)
                        userRedeemReq := updAcc s.userRedeemReq caller 0 }
  | .claimRedeem caller => -- `ERC7540Lib.sol:564-589`: `_redeem` pays settled assets from vault
      let claimable := s.userClaimableRedeem caller
      if s.userRedeemEpoch caller > s.lastSettledEpoch then .error (.Revert "RequestIdNotClaimable")
      else if claimable == 0 then .error (.Revert "NothingToClaim")
      else
        let assetsOut := convertToAssets claimable s.settledAssetsSnap s.settledSharesSnap
        if assetsOut > s.vaultLiquidAssets then .error .InsufficientBalance
        else .ok { s with vaultLiquidAssets := s.vaultLiquidAssets - assetsOut
                          userClaimableRedeem := updAcc s.userClaimableRedeem caller 0 }
  | .transferShares sender recipient amount => -- `ERC7540.sol:210-219`
      if amount > s.userShares sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else .ok { s with userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount))
                                             recipient (s.userShares recipient + amount) }

def stepCuratorOracle (s : LagoonWorld) (act : CuratorOracleAction) : RuntimeResult LagoonWorld :=
  match act with
  | .updateNewTotalAssets newVal => -- `Vault-v0.6.0.sol:456-502`, `ERC7540Lib.sol:155-180`
      .ok { s with valuationOracle := some newVal, epochId := if s.pendingRedeemShares != 0 then s.epochId + 2 else s.epochId }
  | .settleDeposit expectedVal => -- `Vault-v0.6.0.sol:507-516`, `ERC7540Lib.sol:126-151, 633-675`
      match s.valuationOracle with
      | none => .error (.Revert "NewTotalAssetsMissing")
      | some propVal =>
          if expectedVal != propVal then .error (.Revert "WrongNewTotalAssets")
          else if s.pendingDepositAssets == 0 then .ok { s with totalAssets := expectedVal, valuationOracle := none }
          else
            let minted := convertToShares s.pendingDepositAssets expectedVal s.totalShares
            .ok { s with totalAssets := expectedVal + s.pendingDepositAssets, totalShares := s.totalShares + minted
                         vaultHeldShares := s.vaultHeldShares + minted, pendingDepositAssets := 0
                         safeCustodyBal := s.safeCustodyBal + s.pendingDepositAssets, valuationOracle := none }
  | .settleRedeem expectedVal => -- `Vault-v0.6.0.sol:522-530`, `ERC7540Lib.sol:126-151, 680-735`
      match s.valuationOracle with
      | none => .error (.Revert "NewTotalAssetsMissing")
      | some propVal =>
          if expectedVal != propVal then .error (.Revert "WrongNewTotalAssets")
          else
            let assetsOut := convertToAssets s.pendingRedeemShares expectedVal s.totalShares
            if assetsOut == 0 || assetsOut > s.safeCustodyBal then .ok { s with totalAssets := expectedVal, valuationOracle := none } -- `ERC7540Lib.sol:699`
            else if assetsOut > expectedVal then .error (.Revert "ArithmeticUnderflow")
            else .ok { s with
              totalAssets := expectedVal - assetsOut, totalShares := s.totalShares - s.pendingRedeemShares,
              pendingRedeemShares := 0, safeCustodyBal := s.safeCustodyBal - assetsOut, vaultLiquidAssets := s.vaultLiquidAssets + assetsOut,
              settledAssetsSnap := expectedVal, settledSharesSnap := s.totalShares, lastSettledEpoch := s.epochId - 2, valuationOracle := none,
              userClaimableRedeem := fun u => s.userClaimableRedeem u + s.userRedeemReq u, userRedeemReq := fun _ => 0 }
  | .safeDeployStrategy amount => if amount > s.safeCustodyBal then .error .InsufficientBalance else .ok { s with safeCustodyBal := s.safeCustodyBal - amount }
  | .safeRecallStrategy amount => .ok { s with safeCustodyBal := s.safeCustodyBal + amount }

def LagoonGlobalInv (s : LagoonWorld) : Prop :=
  s.totalShares = sumAcc s.userShares + s.pendingRedeemShares + s.vaultHeldShares ∧
  s.pendingRedeemShares = sumAcc s.userRedeemReq
private theorem sumAcc_updAcc (f : LagoonAccount → Nat) (a : LagoonAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem sumAcc_sub_add (f : LagoonAccount → Nat) (a b : LagoonAccount) (amt : Nat)
    (hle : amt ≤ f a) (hne : a ≠ b) : sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)
private theorem le_sumAcc (f : LagoonAccount → Nat) (a : LagoonAccount) : f a ≤ sumAcc f := by
  cases a <;> simp [sumAcc] <;> omega
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem stepUserAsync_preserves_inv (s : LagoonWorld) (act : UserAsyncAction) (s' : LagoonWorld)
    (hInv : LagoonGlobalInv s) (hStep : stepUserAsync s act = .ok s') : LagoonGlobalInv s' := by
  rcases hInv with ⟨hTot, hPend⟩; cases act with
  | requestDeposit _ _ =>
      simp only [stepUserAsync] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hTot, hPend⟩
  | requestRedeem caller shares =>
      simp only [stepUserAsync] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have h1 := sumAcc_updAcc s.userShares caller (s.userShares caller - shares)
      have h2 := sumAcc_updAcc s.userRedeemReq caller (s.userRedeemReq caller + shares)
      simp only [LagoonGlobalInv]; constructor <;> omega
  | cancelRequestRedeem caller =>
      simp only [stepUserAsync] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have h1 := sumAcc_updAcc s.userShares caller (s.userShares caller + s.userRedeemReq caller)
      have h2 := sumAcc_updAcc s.userRedeemReq caller 0; have h3 := le_sumAcc s.userRedeemReq caller
      simp only [LagoonGlobalInv]; constructor <;> omega
  | claimRedeem _ =>
      simp only [stepUserAsync] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hTot, hPend⟩
  | transferShares sender recipient amount =>
      simp only [stepUserAsync] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender == recipient
      · simp [hEqAcc] at hStep; subst hStep; exact ⟨hTot, hPend⟩
      · simp [hEqAcc] at hStep; subst hStep
        have hNe : sender ≠ recipient := fun h => by subst h; simp at hEqAcc
        simp only [LagoonGlobalInv]; rw [sumAcc_sub_add s.userShares sender recipient amount (by omega) hNe]
        exact ⟨hTot, hPend⟩

theorem stepCuratorOracle_preserves_inv (s : LagoonWorld) (act : CuratorOracleAction) (s' : LagoonWorld)
    (hInv : LagoonGlobalInv s) (hStep : stepCuratorOracle s act = .ok s') : LagoonGlobalInv s' := by
  rcases hInv with ⟨hTot, hPend⟩; cases act with
  | updateNewTotalAssets _ | safeRecallStrategy _ =>
      simp only [stepCuratorOracle] at hStep; injection hStep with hEq; subst hEq; exact ⟨hTot, hPend⟩
  | safeDeployStrategy _ =>
      simp only [stepCuratorOracle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hTot, hPend⟩
  | settleDeposit expectedVal =>
      simp only [stepCuratorOracle] at hStep; cases hVal : s.valuationOracle with
      | none => simp [hVal] at hStep
      | some propVal =>
          simp only [hVal] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          by_cases hZero : (s.pendingDepositAssets == 0) = true
          · simp [hZero] at hStep; subst hStep; exact ⟨hTot, hPend⟩
          · simp [hZero] at hStep; subst hStep; simp only [LagoonGlobalInv]; constructor <;> omega
  | settleRedeem expectedVal =>
      simp only [stepCuratorOracle] at hStep; cases hVal : s.valuationOracle with
      | none => simp [hVal] at hStep
      | some propVal =>
          simp only [hVal] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          by_cases hSkip : (convertToAssets s.pendingRedeemShares expectedVal s.totalShares == 0 ||
              convertToAssets s.pendingRedeemShares expectedVal s.totalShares > s.safeCustodyBal) = true
          · simp [hSkip] at hStep; subst hStep; exact ⟨hTot, hPend⟩
          · simp [hSkip] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
            injection hStep with hEq; subst hEq; simp [LagoonGlobalInv, sumAcc] at *; omega

/-- **Theorem 1 (Wrapper-Free Async Epoch Share Conservation)** via `compose2_inductive_invariant`. -/
theorem lagoon_share_conservation_inductive (init : LagoonWorld → Prop)
    (hInit : ∀ s, init s → LagoonGlobalInv s) :
    ∀ s, Reachable (compose2 init stepUserAsync stepCuratorOracle) s → LagoonGlobalInv s :=
  compose2_inductive_invariant init LagoonGlobalInv stepUserAsync stepCuratorOracle hInit
    stepUserAsync_preserves_inv stepCuratorOracle_preserves_inv
def witnessLagoonState : LagoonWorld :=
  { totalAssets := 100 * WAD, totalShares := 100 * WAD, pendingDepositAssets := 0, pendingRedeemShares := 0
    vaultHeldShares := 0, vaultLiquidAssets := 0, safeCustodyBal := 20 * WAD, epochId := 2, lastSettledEpoch := 0
    valuationOracle := none, settledAssetsSnap := 0, settledSharesSnap := 0
    userShares := fun | .alice => 60 * WAD | .bob => 40 * WAD | _ => 0
    userRedeemReq := fun _ => 0, userRedeemEpoch := fun _ => 0, userClaimableRedeem := fun _ => 0
    asset := { tokenAddr := addr 0xA0B8, flags := {} } }
theorem counterexample_lagoon_async_settlement_and_oracle_seam :
    ∃ sReq sVal sUnsettled sRec sVal2 sSettled,
      LagoonGlobalInv witnessLagoonState ∧
      stepUserAsync witnessLagoonState (.requestRedeem .alice (60 * WAD)) = .ok sReq ∧
      convertToAssets (60 * WAD) sReq.totalAssets sReq.totalShares = 60 * WAD ∧
      stepCuratorOracle sReq (.updateNewTotalAssets (70 * WAD)) = .ok sVal ∧
      stepUserAsync sVal (.cancelRequestRedeem .alice) = .error (.Revert "RequestNotCancelable") ∧
      stepUserAsync sVal (.claimRedeem .alice) = .error (.Revert "RequestIdNotClaimable") ∧
      stepCuratorOracle sVal (.settleRedeem (70 * WAD)) = .ok sUnsettled ∧
      sUnsettled.pendingRedeemShares = 60 * WAD ∧ sUnsettled.lastSettledEpoch = 0 ∧
      stepCuratorOracle sUnsettled (.safeRecallStrategy (30 * WAD)) = .ok sRec ∧
      stepCuratorOracle sRec (.updateNewTotalAssets (70 * WAD)) = .ok sVal2 ∧
      stepCuratorOracle sVal2 (.settleRedeem (70 * WAD)) = .ok sSettled ∧
      LagoonGlobalInv sSettled ∧
      convertToAssets (60 * WAD) sSettled.settledAssetsSnap sSettled.settledSharesSnap < 60 * WAD := by
  let sReq : LagoonWorld := { witnessLagoonState with
    pendingRedeemShares := 60 * WAD, userShares := updAcc witnessLagoonState.userShares .alice 0
    userRedeemReq := updAcc witnessLagoonState.userRedeemReq .alice (60 * WAD)
    userRedeemEpoch := updAcc witnessLagoonState.userRedeemEpoch .alice 2 }
  let sVal : LagoonWorld := { sReq with valuationOracle := some (70 * WAD), epochId := 4 }
  let sUnsettled : LagoonWorld := { sVal with totalAssets := 70 * WAD, valuationOracle := none }
  let sRec : LagoonWorld := { sUnsettled with safeCustodyBal := 50 * WAD }
  let sVal2 : LagoonWorld := { sRec with valuationOracle := some (70 * WAD), epochId := 6 }
  let assetsOut := convertToAssets (60 * WAD) (70 * WAD) (100 * WAD)
  let sSettled : LagoonWorld := { sVal2 with
    totalAssets := 70 * WAD - assetsOut, totalShares := 40 * WAD, pendingRedeemShares := 0
    safeCustodyBal := 50 * WAD - assetsOut, vaultLiquidAssets := assetsOut
    settledAssetsSnap := 70 * WAD, settledSharesSnap := 100 * WAD, lastSettledEpoch := 4, valuationOracle := none
    userClaimableRedeem := fun u => sVal2.userClaimableRedeem u + sVal2.userRedeemReq u, userRedeemReq := fun _ => 0 }
  have hW : 60 * WAD ≠ 0 := by native_decide
  have hGt : assetsOut > 20 * WAD := by native_decide
  have hNotSkip : (assetsOut == 0 || assetsOut > 50 * WAD) = false := by native_decide
  have hNotGt : ¬ (assetsOut > 70 * WAD) := by native_decide
  have hSub : 100 * WAD - 60 * WAD = 40 * WAD := by omega
  have hAdd : 20 * WAD + 30 * WAD = 50 * WAD := by omega
  refine ⟨sReq, sVal, sUnsettled, sRec, sVal2, sSettled,
    by simp [LagoonGlobalInv, witnessLagoonState, sumAcc]; omega,
    by simp [stepUserAsync, witnessLagoonState, sReq, hW], by native_decide,
    by simp [stepCuratorOracle, sReq, sVal, witnessLagoonState, hW],
    by simp [stepUserAsync, sVal, sReq, updAcc], by simp [stepUserAsync, sVal, sReq, witnessLagoonState, updAcc],
    by simp [stepCuratorOracle, sVal, sReq, witnessLagoonState, sUnsettled, assetsOut, hGt], rfl, rfl,
    by simp [stepCuratorOracle, sUnsettled, sVal, sReq, witnessLagoonState, sRec, hAdd],
    by simp [stepCuratorOracle, sRec, sUnsettled, sVal, sReq, sVal2, hW],
    by simp [stepCuratorOracle, sVal2, sRec, sUnsettled, sVal, sReq, witnessLagoonState, sSettled, assetsOut, hNotSkip, hNotGt, hSub],
    by simp [LagoonGlobalInv, sSettled, sVal2, sRec, sUnsettled, sVal, sReq, witnessLagoonState, sumAcc, updAcc], by native_decide⟩
end Evm.Protocols.Lagoon
