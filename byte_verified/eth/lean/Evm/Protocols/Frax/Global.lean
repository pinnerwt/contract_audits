/-
  Evm/Protocols/Frax/Global.lean — Formal Verification of Frax Finance (`frxETH` / `sfrxETH`)
  Sources (`/home/pgi/trading/audits/evm-next45/frax/src/`):
    - `sfrxETH.sol` (40-99), `IsfrxETH.sol` (16-39), `frxETHMinter.sol` (70-116), `frxETH.sol` (33-43),
      `ERC20/ERC20PermitPermissionedMint.sol` (45-62).
  Composes raw `stepUser` and `stepRewards` via `Evm.Runtime.compose2_inductive_invariant` (zero wrappers).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Frax

open Evm.Vm Evm.Runtime

inductive FraxAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited
def FraxAccount.toAddr : FraxAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA
def ONE_ETH : Nat := 10 ^ 18
/-- Global Frax `sfrxETH` + `frxETHMinter` state (`sfrxETH.sol:40-99`, `IsfrxETH.sol:16-36`). -/
structure FraxWorld where
  storedTotalAssets  : Nat -- `xERC4626.storedTotalAssets`
  lastRewardAmount   : Nat -- `xERC4626.lastRewardAmount` (`IsfrxETH.sol:16`)
  rewardsCycleEnd    : Nat -- `xERC4626.rewardsCycleEnd` (`IsfrxETH.sol:31`)
  lastSync           : Nat -- `xERC4626.lastSync` (`IsfrxETH.sol:17`)
  rewardsCycleLength : Nat -- `xERC4626.rewardsCycleLength` (`sfrxETH.sol:48-51`, `IsfrxETH.sol:32`)
  blockTimestamp     : Nat -- `block.timestamp` (`sfrxETH.sol:43`)
  actualFrxEthBal    : Nat -- `frxETH.balanceOf(address(sfrxETH))`
  totalShares        : Nat -- `sfrxETH.totalSupply()` (`IsfrxETH.sol:36`)
  userShares         : FraxAccount → Nat
def sumUserShares (s : FraxWorld) : Nat :=
  s.userShares .alice + s.userShares .bob + s.userShares .attacker + s.userShares .treasury
def updShares (f : FraxAccount → Nat) (a : FraxAccount) (v : Nat) : FraxAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim `xERC4626` / `sfrxETH` Vesting & Share Math (`sfrxETH.sol:42-84`) -/

/-- Verbatim `xERC4626.totalAssets()` linear reward vesting (`IsfrxETH.sol:35`). -/
def totalAssets (s : FraxWorld) : Nat :=
  if s.blockTimestamp ≥ s.rewardsCycleEnd then s.storedTotalAssets + s.lastRewardAmount
  else s.storedTotalAssets + (s.lastRewardAmount * (s.blockTimestamp - s.lastSync)) / (s.rewardsCycleEnd - s.lastSync)
/-- Verbatim Solmate `ERC4626.convertToShares` (`IsfrxETH.sol:12, 26`). -/
def convertToShares (s : FraxWorld) (assets : Nat) : Nat :=
  if s.totalShares == 0 then assets else (assets * s.totalShares) / totalAssets s
/-- Verbatim Solmate `ERC4626.convertToAssets` (`IsfrxETH.sol:11, 28`). -/
def convertToAssets (s : FraxWorld) (shares : Nat) : Nat :=
  if s.totalShares == 0 then shares else (shares * totalAssets s) / s.totalShares
/-- Verbatim `xERC4626.syncRewards()` state update (`sfrxETH.sol:34-35, 42-45`). -/
def syncRewardsCore (s : FraxWorld) : FraxWorld :=
  let newStored   := s.storedTotalAssets + s.lastRewardAmount
  let nextRewards := s.actualFrxEthBal - newStored
  let newEnd      := ((s.blockTimestamp + s.rewardsCycleLength) / s.rewardsCycleLength) * s.rewardsCycleLength
  { s with storedTotalAssets := newStored, lastRewardAmount := nextRewards,
           lastSync := s.blockTimestamp, rewardsCycleEnd := newEnd }
/-- Verbatim `sfrxETH.andSync` modifier (`sfrxETH.sol:42-45`). -/
def applyAndSync (s : FraxWorld) : FraxWorld :=
  if s.blockTimestamp ≥ s.rewardsCycleEnd then syncRewardsCore s else s

inductive UserAction where
  | deposit (caller : FraxAccount) (assets : Nat) | redeem (caller : FraxAccount) (shares : Nat)
  | transfer (sender recipient : FraxAccount) (shares : Nat)
  deriving DecidableEq, Repr
inductive RewardsAction where
  | donateRewards (rewardAmount : Nat) | syncRewards | advanceTime (dt : Nat)
  | submitAndDeposit (caller : FraxAccount) (ethAmount : Nat)
  deriving DecidableEq, Repr

def stepUser (s : FraxWorld) (act : UserAction) : RuntimeResult FraxWorld :=
  match act with
  | .deposit caller assets => -- `sfrxETH.sol:54-56`
      let s1 := applyAndSync s
      if s1.totalShares > 0 && totalAssets s1 == 0 then .error (.Revert "DIV_BY_ZERO")
      else
        let shares := convertToShares s1 assets
        if shares == 0 then .error (.Revert "ZERO_SHARES")
        else .ok { s1 with actualFrxEthBal := s1.actualFrxEthBal + assets,
                           storedTotalAssets := s1.storedTotalAssets + assets,
                           totalShares := s1.totalShares + shares,
                           userShares := updShares s1.userShares caller (s1.userShares caller + shares) }
  | .redeem caller shares => -- `sfrxETH.sol:73-79`
      let s1 := applyAndSync s
      if shares > s1.userShares caller then .error .InsufficientBalance
      else
        let assets := convertToAssets s1 shares
        if assets == 0 then .error (.Revert "ZERO_ASSETS")
        else if assets > s1.storedTotalAssets then .error (.Revert "STORED_UNDERFLOW")
        else .ok { s1 with actualFrxEthBal := s1.actualFrxEthBal - assets,
                           storedTotalAssets := s1.storedTotalAssets - assets,
                           totalShares := s1.totalShares - shares,
                           userShares := updShares s1.userShares caller (s1.userShares caller - shares) }
  | .transfer sender recipient shares => -- `IsfrxETH.sol:37`
      if shares > s.userShares sender then .error .InsufficientBalance
      else
        let afterSub := updShares s.userShares sender (s.userShares sender - shares)
        .ok { s with userShares := updShares afterSub recipient (afterSub recipient + shares) }

def stepRewards (s : FraxWorld) (act : RewardsAction) : RuntimeResult FraxWorld :=
  match act with
  | .donateRewards rewardAmount => -- `ERC20PermitPermissionedMint.sol:59-62`
      .ok { s with actualFrxEthBal := s.actualFrxEthBal + rewardAmount }
  | .syncRewards => -- `sfrxETH.sol:35`
      if s.blockTimestamp < s.rewardsCycleEnd then .error (.Revert "SYNC_NOT_READY")
      else .ok (syncRewardsCore s)
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }
  | .submitAndDeposit caller ethAmount => -- `frxETHMinter.sol:70-92`, `sfrxETH.sol:54-56`
      if ethAmount == 0 then .error (.Revert "Cannot submit 0")
      else
        let s1 := applyAndSync s
        if s1.totalShares > 0 && totalAssets s1 == 0 then .error (.Revert "DIV_BY_ZERO")
        else
          let shares := convertToShares s1 ethAmount
          if shares == 0 then .error (.Revert "No sfrxETH was returned")
          else .ok { s1 with actualFrxEthBal := s1.actualFrxEthBal + ethAmount,
                             storedTotalAssets := s1.storedTotalAssets + ethAmount,
                             totalShares := s1.totalShares + shares,
                             userShares := updShares s1.userShares caller (s1.userShares caller + shares) }

/-! ### Global Invariant & Wrapper-Free Composition -/

def FraxGlobalInv (s : FraxWorld) : Prop :=
  sumUserShares s = s.totalShares ∧ s.storedTotalAssets + s.lastRewardAmount ≤ s.actualFrxEthBal ∧
  s.rewardsCycleLength > 0 ∧ s.lastSync ≤ s.blockTimestamp

def fraxSystem (init : FraxWorld → Prop) : EvmSystem FraxWorld (Action2 UserAction RewardsAction) :=
  compose2 init stepUser stepRewards

/-- **Lemma (Vesting Solvency)**: `FraxGlobalInv s` implies `totalAssets s ≤ s.actualFrxEthBal`. -/
theorem totalAssets_le_actualFrxEthBal (s : FraxWorld) (hInv : FraxGlobalInv s) :
    totalAssets s ≤ s.actualFrxEthBal := by
  rcases hInv with ⟨_, hBal, _, hSync⟩; unfold totalAssets; split
  · exact hBal
  · have hElLe : s.blockTimestamp - s.lastSync ≤ s.rewardsCycleEnd - s.lastSync := by omega
    have hMul : s.lastRewardAmount * (s.blockTimestamp - s.lastSync) ≤
                (s.rewardsCycleEnd - s.lastSync) * s.lastRewardAmount := by
      rw [Nat.mul_comm (s.rewardsCycleEnd - s.lastSync) s.lastRewardAmount]
      exact Nat.mul_le_mul_left s.lastRewardAmount hElLe
    have hDiv := Nat.div_le_of_le_mul hMul; omega

private theorem sum_upd_add (f : FraxAccount → Nat) (a : FraxAccount) (d : Nat) :
    (updShares f a (f a + d) .alice + updShares f a (f a + d) .bob +
     updShares f a (f a + d) .attacker + updShares f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by cases a <;> simp [updShares] <;> omega

private theorem sum_upd_sub (f : FraxAccount → Nat) (a : FraxAccount) (d : Nat) (h : d ≤ f a) :
    (updShares f a (f a - d) .alice + updShares f a (f a - d) .bob +
     updShares f a (f a - d) .attacker + updShares f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by cases a <;> simp [updShares] <;> omega

private theorem syncRewardsCore_preserves_inv (s : FraxWorld) (hInv : FraxGlobalInv s) :
    FraxGlobalInv (syncRewardsCore s) := by
  rcases hInv with ⟨hSup, hBal, hLen, _⟩
  exact ⟨hSup, by simp only [syncRewardsCore]; omega, hLen, Nat.le_refl _⟩

private theorem applyAndSync_preserves_inv (s : FraxWorld) (hInv : FraxGlobalInv s) :
    FraxGlobalInv (applyAndSync s) := by
  unfold applyAndSync; split
  · exact syncRewardsCore_preserves_inv s hInv
  · exact hInv

theorem stepUser_preserves_inv (s : FraxWorld) (act : UserAction) (s' : FraxWorld)
    (hInv : FraxGlobalInv s) (hStep : stepUser s act = .ok s') : FraxGlobalInv s' := by
  cases act with
  | deposit caller assets =>
      rcases applyAndSync_preserves_inv s hInv with ⟨hSup, hBal, hLen, hSync⟩
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨?_, by dsimp only; omega, hLen, hSync⟩
      simp only [sumUserShares] at hSup ⊢
      have := sum_upd_add (applyAndSync s).userShares caller (convertToShares (applyAndSync s) assets); omega
  | redeem caller shares =>
      rcases applyAndSync_preserves_inv s hInv with ⟨hSup, hBal, hLen, hSync⟩
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBalU, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSto, hStep⟩; injection hStep with hEq; subst hEq
      have hLeU : shares ≤ (applyAndSync s).userShares caller := Nat.le_of_not_lt hBalU
      have hLeS : convertToAssets (applyAndSync s) shares ≤ (applyAndSync s).storedTotalAssets := Nat.le_of_not_lt hSto
      refine ⟨?_, by dsimp only; omega, hLen, hSync⟩; simp only [sumUserShares] at hSup ⊢
      have := sum_upd_sub (applyAndSync s).userShares caller shares hLeU; omega
  | transfer sender recipient shares =>
      rcases hInv with ⟨hSup, hBal, hLen, hSync⟩
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBalU, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨?_, hBal, hLen, hSync⟩
      simp only [sumUserShares] at hSup ⊢
      have hSub := sum_upd_sub s.userShares sender shares (Nat.le_of_not_lt hBalU)
      have hAdd := sum_upd_add (updShares s.userShares sender (s.userShares sender - shares)) recipient shares; omega

theorem stepRewards_preserves_inv (s : FraxWorld) (act : RewardsAction) (s' : FraxWorld)
    (hInv : FraxGlobalInv s) (hStep : stepRewards s act = .ok s') : FraxGlobalInv s' := by
  cases act with
  | donateRewards _ =>
      rcases hInv with ⟨hSup, hBal, hLen, hSync⟩
      simp only [stepRewards] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSup, by dsimp only; omega, hLen, hSync⟩
  | syncRewards =>
      simp only [stepRewards] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact syncRewardsCore_preserves_inv s hInv
  | advanceTime _ =>
      rcases hInv with ⟨hSup, hBal, hLen, hSync⟩
      simp only [stepRewards] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSup, hBal, hLen, by dsimp only; omega⟩
  | submitAndDeposit caller ethAmount =>
      simp only [stepRewards] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases applyAndSync_preserves_inv s hInv with ⟨hSup, hBal, hLen, hSync⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨?_, by dsimp only; omega, hLen, hSync⟩
      simp only [sumUserShares] at hSup ⊢
      have := sum_upd_add (applyAndSync s).userShares caller (convertToShares (applyAndSync s) ethAmount); omega

/-- **Theorem 1 (sfrxETH Share & Vesting Solvency via Wrapper-Free `compose2_inductive_invariant`)**:
    Across arbitrary interleavings of `stepUser` and `stepRewards`, `FraxGlobalInv` holds and
    `sfrxETH` is always solvent: `actualFrxEthBal ≥ totalAssets`. -/
theorem frax_sfrxeth_solvency_inductive (init : FraxWorld → Prop)
    (hInit : ∀ s, init s → FraxGlobalInv s) :
    ∀ s, Reachable (fraxSystem init) s → FraxGlobalInv s ∧ s.actualFrxEthBal ≥ totalAssets s := by
  intro s hr
  have hInv := compose2_inductive_invariant init FraxGlobalInv stepUser stepRewards
    hInit stepUser_preserves_inv stepRewards_preserves_inv s hr
  exact ⟨hInv, totalAssets_le_actualFrxEthBal s hInv⟩

/-! ### Machine-Checked Counterexample Seam: Cycle Compression & ERC-4626 First-Depositor Inflation -/

def witnessFraxState : FraxWorld where
  storedTotalAssets := 1; lastRewardAmount := 0; rewardsCycleEnd := 1000; lastSync := 0
  rewardsCycleLength := 1000; blockTimestamp := 1999; actualFrxEthBal := 1; totalShares := 1
  userShares := fun | .attacker => 1 | _ => 0

theorem witnessFraxState_valid : FraxGlobalInv witnessFraxState :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩

/-- **Theorem 2 (Counterexample Seam — Delayed `syncRewards` Cycle Compression + ERC-4626 Inflation)**:
    Calling `syncRewards()` at `t = 1999` (`rewardsCycleLength = 1000`) snaps `rewardsCycleEnd` to `2000`
    (`sfrxETH.sol:34`), compressing the vesting window to `1` second; advancing `1`s unlocks the full
    `10^18` donation into `totalAssets = 1 + 10^18`, causing Bob's `deposit(10^18)` to revert `"ZERO_SHARES"`. -/
theorem counterexample_frax_sfrxeth_donation_or_cycle_seam :
    ∃ s1 s2 s3,
      stepRewards witnessFraxState (.donateRewards ONE_ETH) = .ok s1 ∧
      stepRewards s1 .syncRewards = .ok s2 ∧
      s2.rewardsCycleEnd - s2.lastSync = 1 ∧
      stepRewards s2 (.advanceTime 1) = .ok s3 ∧
      FraxGlobalInv s3 ∧ totalAssets s3 = 1 + ONE_ETH ∧
      stepUser s3 (.deposit .bob ONE_ETH) = .error (.Revert "ZERO_SHARES") := by
  refine ⟨{ witnessFraxState with actualFrxEthBal := 1 + ONE_ETH },
          { witnessFraxState with lastRewardAmount := ONE_ETH, rewardsCycleEnd := 2000,
                                  lastSync := 1999, actualFrxEthBal := 1 + ONE_ETH },
          { witnessFraxState with lastRewardAmount := ONE_ETH, rewardsCycleEnd := 2000,
                                  lastSync := 1999, blockTimestamp := 2000, actualFrxEthBal := 1 + ONE_ETH },
          rfl, ?_, rfl, rfl, ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩,
          by native_decide, ?_⟩
  · simp only [stepRewards, witnessFraxState, syncRewardsCore, ONE_ETH]; rfl
  · simp only [stepUser, witnessFraxState, applyAndSync, syncRewardsCore, convertToShares, totalAssets, ONE_ETH]; rfl

end Evm.Protocols.Frax
