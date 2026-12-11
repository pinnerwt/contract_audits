/-
  Evm/Protocols/AaveStakeV2/Global.lean — Formal Verification of Aave Safety Module (`StakedTokenV2` / `V2Rev3` / `V3`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/aave-stake/contracts/`):
    `stake/StakedTokenV2.sol` (36-47, 120-137, 144-171, 177-183, 190-200, 208-236, 245-310, 383-427),
    `stake/StakedTokenV3.sol` (36-47, 129-146, 153-180, 186-192, 199-209, 217-245, 254-320, 393-437),
    `proposals/extend-stkaave-distribution/StakedTokenV2Rev3.sol` (1459-1472, 1549-1665, 1674-1739),
    `stake/AaveDistributionManager.sol` (17-30, 45-67, 76-131, 196-234), `stake/StakedAaveV2.sol` (13-43).
  Composes raw subsystems (`stepStakeLifecycle` + `stepRewardsAndTime`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.AaveStakeV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def COOLDOWN_SECONDS : Nat := 864_000                      -- 10 days (`StakedTokenV2.sol:38`)
def UNSTAKE_WINDOW   : Nat := 172_800                      -- 2 days (`StakedTokenV2.sol:41`)
def PRECISION_SCALE  : Nat := 1_000_000_000_000_000_000    -- `10**18` (`AaveDistributionManager.sol:28, 201, 231`)
inductive StakeAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited
/-- Global Aave Safety Module state (`StakedTokenV2`, `StakedTokenV2Rev3`, `StakedTokenV3`, `AaveDistributionManager`). -/
structure StakeWorld where
  totalSupply          : Nat                  -- `ERC20._totalSupply` (`StakedTokenV2.sol:125, 133, 162`)
  balances             : StakeAccount → Nat   -- `ERC20._balances` (`StakedTokenV2.sol:122, 156, 213`)
  stakedPoolBalance    : Nat                  -- `STAKED_TOKEN.balanceOf(this)` (`StakedTokenV2.sol:134, 168`)
  stakersCooldowns     : StakeAccount → Nat   -- `stakersCooldowns` (`StakedTokenV2.sol:47, 131, 147, 180`)
  stakerRewardsToClaim : StakeAccount → Nat   -- `stakerRewardsToClaim` (`StakedTokenV2.sol:46, 128, 195`)
  assetIndex           : Nat                  -- `assets[this].index` (`AaveDistributionManager.sol:20, 88-93`)
  userIndex            : StakeAccount → Nat   -- `assets[this].users` (`AaveDistributionManager.sol:21, 116, 126`)
  emissionPerSecond    : Nat                  -- `assets[this].emissionPerSecond` (`AaveDistributionManager.sol:18, 60`)
  lastUpdateTimestamp  : Nat                  -- `assets[this].lastUpdateTimestamp` (`AaveDistributionManager.sol:19, 96`)
  distributionEnd      : Nat                  -- `DISTRIBUTION_END` (`AaveDistributionManager.sol:24, 222, 228`)
  timestamp            : Nat                  -- `block.timestamp`
  stakedToken          : TokenSpec            -- `STAKED_TOKEN` (`StakedTokenV2.sol:36`)
def updAcc (f : StakeAccount → Nat) (a : StakeAccount) (v : Nat) : StakeAccount → Nat := fun x => if x == a then v else f x
def sumAcc (f : StakeAccount → Nat) : Nat := f .alice + f .bob + f .attacker + f .treasury
/-- Verbatim `_getAssetIndex` (`AaveDistributionManager.sol:212-234`) & `_getRewards` (`AaveDistributionManager.sol:196-202`). -/
def getAssetIndex (curIdx emission lastTs totalBal ts distEnd : Nat) : Nat :=
  if emission == 0 || totalBal == 0 || lastTs == ts || lastTs ≥ distEnd then curIdx
  else curIdx + (emission * ((if ts > distEnd then distEnd else ts) - lastTs) * PRECISION_SCALE) / totalBal
def getRewards (principal reserveIdx userIdx : Nat) : Nat := (principal * (reserveIdx - userIdx)) / PRECISION_SCALE
/-- Verbatim `getNextCooldownTimestamp` (`StakedTokenV2.sol:278-310`, `StakedTokenV2Rev3.sol:1707-1739`). -/
def getNextCooldownTimestamp (fromCd amtToRecv toCd toBal ts : Nat) : RuntimeResult Nat :=
  if toCd == 0 then .ok 0
  else if ts < COOLDOWN_SECONDS + UNSTAKE_WINDOW then .error (.Revert "SafeMath: subtraction overflow")
  else
    let minValid := ts - COOLDOWN_SECONDS - UNSTAKE_WINDOW
    if minValid > toCd then .ok 0
    else
      let effFrom := if minValid > fromCd then ts else fromCd
      if effFrom < toCd then .ok toCd
      else if amtToRecv + toBal == 0 then .error (.Revert "SafeMath: division by zero")
      else .ok ((amtToRecv * effFrom + toBal * toCd) / (amtToRecv + toBal))
inductive StakeLifecycleAction where
  | stake (caller onBehalfOf : StakeAccount) (amount : Nat) | cooldown (caller : StakeAccount)
  | redeem (caller : StakeAccount) (amount : Nat) | transfer (fromAcc toAcc : StakeAccount) (amount : Nat) deriving DecidableEq, Repr
inductive RewardsTimeAction where
  | claimRewards (caller : StakeAccount) (amount : Nat) | configureEmission (newEmission : Nat) | advanceTime (dt : Nat) deriving DecidableEq, Repr
/-- Raw staking, cooldown, redemption, and ERC-20 transfer subsystem
    (`StakedTokenV2.sol:120-183, 208-236, 278-310`, `StakedTokenV2Rev3.sol:1549-1665, 1707-1739`). -/
def stepStakeLifecycle (s : StakeWorld) (act : StakeLifecycleAction) : RuntimeResult StakeWorld :=
  match act with
  | .stake _ onBehalfOf amount =>
      if amount == 0 then .error (.Revert "INVALID_ZERO_AMOUNT")
      else
        let bal := s.balances onBehalfOf
        let newIdx := getAssetIndex s.assetIndex s.emissionPerSecond s.lastUpdateTimestamp s.totalSupply s.timestamp s.distributionEnd
        let accrued := if s.userIndex onBehalfOf != newIdx && bal != 0 then getRewards bal newIdx (s.userIndex onBehalfOf) else 0
        match getNextCooldownTimestamp 0 amount (s.stakersCooldowns onBehalfOf) bal s.timestamp with
        | .error e => .error e
        | .ok nextCd => .ok { s with
            totalSupply := s.totalSupply + amount, balances := updAcc s.balances onBehalfOf (bal + amount),
            stakedPoolBalance := s.stakedPoolBalance + amount, stakersCooldowns := updAcc s.stakersCooldowns onBehalfOf nextCd,
            stakerRewardsToClaim := updAcc s.stakerRewardsToClaim onBehalfOf (s.stakerRewardsToClaim onBehalfOf + accrued),
            assetIndex := newIdx, userIndex := updAcc s.userIndex onBehalfOf newIdx, lastUpdateTimestamp := s.timestamp }
  | .cooldown caller =>
      if s.balances caller == 0 then .error (.Revert "INVALID_BALANCE_ON_COOLDOWN")
      else .ok { s with stakersCooldowns := updAcc s.stakersCooldowns caller s.timestamp }
  | .redeem caller amount =>
      if amount == 0 then .error (.Revert "INVALID_ZERO_AMOUNT")
      else
        let cdStart := s.stakersCooldowns caller
        if !(s.timestamp > cdStart + COOLDOWN_SECONDS) then .error (.Revert "INSUFFICIENT_COOLDOWN")
        else if s.timestamp - (cdStart + COOLDOWN_SECONDS) > UNSTAKE_WINDOW then .error (.Revert "UNSTAKE_WINDOW_FINISHED")
        else
          let bal := s.balances caller; let amtToRedeem := min amount bal; let newBal := bal - amtToRedeem
          let newIdx := getAssetIndex s.assetIndex s.emissionPerSecond s.lastUpdateTimestamp s.totalSupply s.timestamp s.distributionEnd
          let accrued := if s.userIndex caller != newIdx && bal != 0 then getRewards bal newIdx (s.userIndex caller) else 0
          .ok { s with
            totalSupply := s.totalSupply - amtToRedeem, balances := updAcc s.balances caller newBal,
            stakedPoolBalance := s.stakedPoolBalance - amtToRedeem,
            stakersCooldowns := updAcc s.stakersCooldowns caller (if newBal == 0 then 0 else cdStart),
            stakerRewardsToClaim := updAcc s.stakerRewardsToClaim caller (s.stakerRewardsToClaim caller + accrued),
            assetIndex := newIdx, userIndex := updAcc s.userIndex caller newIdx, lastUpdateTimestamp := s.timestamp }
  | .transfer fromAcc toAcc amount =>
      if amount > s.balances fromAcc then .error .InsufficientBalance
      else
        let balFrom := s.balances fromAcc
        let newIdx := getAssetIndex s.assetIndex s.emissionPerSecond s.lastUpdateTimestamp s.totalSupply s.timestamp s.distributionEnd
        let accFrom := if s.userIndex fromAcc != newIdx && balFrom != 0 then getRewards balFrom newIdx (s.userIndex fromAcc) else 0
        let rew1 := updAcc s.stakerRewardsToClaim fromAcc (s.stakerRewardsToClaim fromAcc + accFrom); let uIdx1 := updAcc s.userIndex fromAcc newIdx
        if fromAcc == toAcc then
          .ok { s with stakerRewardsToClaim := rew1, assetIndex := newIdx, userIndex := uIdx1, lastUpdateTimestamp := s.timestamp }
        else
          let balTo := s.balances toAcc; let prevFromCd := s.stakersCooldowns fromAcc
          let accTo := if uIdx1 toAcc != newIdx && balTo != 0 then getRewards balTo newIdx (uIdx1 toAcc) else 0
          let rew2 := updAcc rew1 toAcc (rew1 toAcc + accTo); let uIdx2 := updAcc uIdx1 toAcc newIdx
          match getNextCooldownTimestamp prevFromCd amount (s.stakersCooldowns toAcc) balTo s.timestamp with
          | .error e => .error e
          | .ok nextToCd =>
              let cds1 := updAcc s.stakersCooldowns toAcc nextToCd
              let cds2 := if balFrom == amount && prevFromCd != 0 then updAcc cds1 fromAcc 0 else cds1
              .ok { s with
                balances := updAcc (updAcc s.balances fromAcc (balFrom - amount)) toAcc (balTo + amount),
                stakersCooldowns := cds2, stakerRewardsToClaim := rew2, assetIndex := newIdx, userIndex := uIdx2, lastUpdateTimestamp := s.timestamp }
/-- Raw reward-claim, emission-configuration, and monotone clock subsystem
    (`StakedTokenV2.sol:190-200`, `AaveDistributionManager.sol:45-67, 76-131`). -/
def stepRewardsAndTime (s : StakeWorld) (act : RewardsTimeAction) : RuntimeResult StakeWorld :=
  match act with
  | .claimRewards caller amount =>
      let bal := s.balances caller
      let newIdx := getAssetIndex s.assetIndex s.emissionPerSecond s.lastUpdateTimestamp s.totalSupply s.timestamp s.distributionEnd
      let accrued := if s.userIndex caller != newIdx && bal != 0 then getRewards bal newIdx (s.userIndex caller) else 0
      let newTotal := s.stakerRewardsToClaim caller + accrued
      if amount > newTotal then .error (.Revert "INVALID_AMOUNT")
      else .ok { s with
        stakerRewardsToClaim := updAcc s.stakerRewardsToClaim caller (newTotal - amount),
        assetIndex := newIdx, userIndex := updAcc s.userIndex caller newIdx, lastUpdateTimestamp := s.timestamp }
  | .configureEmission newEmission =>
      let newIdx := getAssetIndex s.assetIndex s.emissionPerSecond s.lastUpdateTimestamp s.totalSupply s.timestamp s.distributionEnd
      .ok { s with assetIndex := newIdx, emissionPerSecond := newEmission, lastUpdateTimestamp := s.timestamp }
  | .advanceTime dt => .ok { s with timestamp := s.timestamp + dt }
/-- **Aave Safety Module Global Solvency & Share Conservation Invariant**: exact stkAAVE supply conservation,
    1:1 staked-token backing solvency, monotone reward index (`userIndex ≤ assetIndex`), monotone timestamp, zero FoT. -/
def StakeGlobalInv (s : StakeWorld) : Prop :=
  sumAcc s.balances = s.totalSupply ∧ s.totalSupply ≤ s.stakedPoolBalance ∧
  (∀ a, s.userIndex a ≤ s.assetIndex) ∧ s.lastUpdateTimestamp ≤ s.timestamp ∧ s.stakedToken.flags.feeBps = 0
/-- Wrapper-free composed Aave Safety Module system (`stepStakeLifecycle` + `stepRewardsAndTime`). -/
def aaveStakeV2System (init : StakeWorld → Prop) : EvmSystem StakeWorld (Action2 StakeLifecycleAction RewardsTimeAction) :=
  compose2 init stepStakeLifecycle stepRewardsAndTime

private theorem sum_upd (f : StakeAccount → Nat) (a : StakeAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v ∧ f a ≤ sumAcc f := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem getAssetIndex_ge (curIdx emission lastTs totalBal ts distEnd : Nat) :
    curIdx ≤ getAssetIndex curIdx emission lastTs totalBal ts distEnd := by
  unfold getAssetIndex; split <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
private theorem updAcc_userIdx_le (u : StakeAccount → Nat) (a : StakeAccount) (oldIdx newIdx : Nat)
    (hOld : ∀ x, u x ≤ oldIdx) (hGe : oldIdx ≤ newIdx) : ∀ x, updAcc u a newIdx x ≤ newIdx := by
  intro x; unfold updAcc; split <;> first | exact Nat.le_refl _ | exact Nat.le_trans (hOld x) hGe

theorem stepStakeLifecycle_preserves_inv (s : StakeWorld) (act : StakeLifecycleAction) (s' : StakeWorld)
    (hInv : StakeGlobalInv s) (hStep : stepStakeLifecycle s act = .ok s') : StakeGlobalInv s' := by
  rcases hInv with ⟨hSum, hBack, hIdx, hTs, hFee⟩
  have hGe := getAssetIndex_ge s.assetIndex s.emissionPerSecond s.lastUpdateTimestamp s.totalSupply s.timestamp s.distributionEnd
  cases act with
  | stake caller onBehalfOf amount =>
      simp only [stepStakeLifecycle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hCd : getNextCooldownTimestamp 0 amount (s.stakersCooldowns onBehalfOf) (s.balances onBehalfOf) s.timestamp with
      | error e => simp [hCd] at hStep
      | ok nextCd =>
          simp only [hCd] at hStep; injection hStep with hEq; subst hEq; simp only [StakeGlobalInv]
          have ⟨h1, _⟩ := sum_upd s.balances onBehalfOf (s.balances onBehalfOf + amount)
          exact ⟨by omega, by omega, updAcc_userIdx_le _ _ _ _ hIdx hGe, Nat.le_refl _, hFee⟩
  | cooldown caller =>
      simp only [stepStakeLifecycle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hBack, hIdx, hTs, hFee⟩
  | redeem caller amount =>
      simp only [stepStakeLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; simp only [StakeGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.balances caller (s.balances caller - min amount (s.balances caller))
      exact ⟨by omega, by omega, updAcc_userIdx_le _ _ _ _ hIdx hGe, Nat.le_refl _, hFee⟩
  | transfer fromAcc toAcc amount =>
      simp only [stepStakeLifecycle] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hSame : fromAcc = toAcc
      · subst hSame; simp only [beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        exact ⟨hSum, hBack, updAcc_userIdx_le _ _ _ _ hIdx hGe, Nat.le_refl _, hFee⟩
      · have hNe : (fromAcc == toAcc) = false := by cases fromAcc <;> cases toAcc <;> simp_all
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hCd : getNextCooldownTimestamp (s.stakersCooldowns fromAcc) amount (s.stakersCooldowns toAcc) (s.balances toAcc) s.timestamp with
        | error e => simp [hCd] at hStep
        | ok nextToCd =>
            simp only [hCd] at hStep; injection hStep with hEq; subst hEq; simp only [StakeGlobalInv]
            have hBalEq : sumAcc (updAcc (updAcc s.balances fromAcc (s.balances fromAcc - amount)) toAcc (s.balances toAcc + amount)) = sumAcc s.balances := by
              cases fromAcc <;> cases toAcc <;> simp_all [sumAcc, updAcc] <;> omega
            have hIdx1 := updAcc_userIdx_le s.userIndex fromAcc s.assetIndex _ hIdx hGe
            exact ⟨by omega, hBack, updAcc_userIdx_le _ toAcc _ _ hIdx1 (Nat.le_refl _), Nat.le_refl _, hFee⟩

theorem stepRewardsAndTime_preserves_inv (s : StakeWorld) (act : RewardsTimeAction) (s' : StakeWorld)
    (hInv : StakeGlobalInv s) (hStep : stepRewardsAndTime s act = .ok s') : StakeGlobalInv s' := by
  rcases hInv with ⟨hSum, hBack, hIdx, hTs, hFee⟩
  have hGe := getAssetIndex_ge s.assetIndex s.emissionPerSecond s.lastUpdateTimestamp s.totalSupply s.timestamp s.distributionEnd
  cases act with
  | claimRewards caller amount =>
      simp only [stepRewardsAndTime] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hBack, updAcc_userIdx_le _ _ _ _ hIdx hGe, Nat.le_refl _, hFee⟩
  | configureEmission newEmission =>
      simp only [stepRewardsAndTime] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSum, hBack, fun x => Nat.le_trans (hIdx x) hGe, Nat.le_refl _, hFee⟩
  | advanceTime dt =>
      simp only [stepRewardsAndTime] at hStep; injection hStep with hEq; subst hEq; simp only [StakeGlobalInv]
      exact ⟨hSum, hBack, hIdx, by omega, hFee⟩

/-- **Inductive Share-Supply Conservation & Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem aave_stake_v2_solvency_inductive (init : StakeWorld → Prop) (hInit : ∀ s, init s → StakeGlobalInv s) :
    ∀ s, Reachable (aaveStakeV2System init) s → StakeGlobalInv s :=
  compose2_inductive_invariant init StakeGlobalInv stepStakeLifecycle stepRewardsAndTime
    hInit stepStakeLifecycle_preserves_inv stepRewardsAndTime_preserves_inv

def witnessStakeInit : StakeWorld :=
  { totalSupply := 0, balances := fun _ => 0, stakedPoolBalance := 0, stakersCooldowns := fun _ => 0,
    stakerRewardsToClaim := fun _ => 0, assetIndex := 0, userIndex := fun _ => 0, emissionPerSecond := 0,
    lastUpdateTimestamp := 2_000_000, distributionEnd := 10_000_000, timestamp := 2_000_000, stakedToken := specWeth }
def witnessS1 : StakeWorld := { witnessStakeInit with totalSupply := 1000, balances := fun a => if a == .alice then 1000 else 0, stakedPoolBalance := 1000 }
def witnessS2 : StakeWorld := { witnessS1 with stakersCooldowns := fun a => if a == .alice then 2_000_000 else 0 }
def witnessS3 : StakeWorld := { witnessS2 with timestamp := 2_864_001 }
def witnessS4 : StakeWorld :=
  { witnessS3 with
    totalSupply := 1001, balances := fun a => if a == .alice then 1001 else 0, stakedPoolBalance := 1001,
    stakersCooldowns := fun a => if a == .alice then 2_000_863 else 0, lastUpdateTimestamp := 2_864_001 }
def witnessS5 : StakeWorld := { witnessS3 with timestamp := 3_036_801 }
theorem witnessStakeInit_valid : StakeGlobalInv witnessStakeInit := ⟨rfl, Nat.le_refl _, fun _ => Nat.le_refl _, Nat.le_refl _, rfl⟩

/-- **Real Seam / Counterexample Theorem (Permissionless Cooldown-Delay Griefing & Unstake-Window Expiry Liveness DoS)**
    (`StakedTokenV2.sol:120-171, 278-310`, `StakedTokenV2Rev3.sol:1549-1600, 1707-1739`):
    Alice stakes `1000`, activates `cooldown()` at `t = 2_000_000`, and enters her unstake window at `t = 2_864_001`.
    (1) Attacker calls permissionless `stake(alice, 1)` (0.1% dust); `getNextCooldownTimestamp` shifts Alice's cooldown
    to `2_000_863`, making her immediate `redeem` revert (`"INSUFFICIENT_COOLDOWN"`).
    (2) From `witnessS3`, advancing by `UNSTAKE_WINDOW` (`172_800`) makes `redeem` revert (`"UNSTAKE_WINDOW_FINISHED"`). -/
theorem counterexample_aave_stake_v2_cooldown_griefing_and_window_expiry_seam :
    StakeGlobalInv witnessStakeInit ∧
    (∃ s1 s2 s3 s4 s5,
      stepStakeLifecycle witnessStakeInit (.stake .alice .alice 1000) = .ok s1 ∧ StakeGlobalInv s1 ∧
      stepStakeLifecycle s1 (.cooldown .alice) = .ok s2 ∧ StakeGlobalInv s2 ∧
      stepRewardsAndTime s2 (.advanceTime 864_001) = .ok s3 ∧ StakeGlobalInv s3 ∧
      stepStakeLifecycle s3 (.stake .attacker .alice 1) = .ok s4 ∧ StakeGlobalInv s4 ∧
      s4.stakersCooldowns .alice = 2_000_863 ∧
      stepStakeLifecycle s4 (.redeem .alice 1000) = .error (.Revert "INSUFFICIENT_COOLDOWN") ∧
      stepRewardsAndTime s3 (.advanceTime 172_800) = .ok s5 ∧ StakeGlobalInv s5 ∧
      stepStakeLifecycle s5 (.redeem .alice 1000) = .error (.Revert "UNSTAKE_WINDOW_FINISHED")) := by
  have h1 : stepStakeLifecycle witnessStakeInit (.stake .alice .alice 1000) = .ok witnessS1 := by
    simp [stepStakeLifecycle, witnessStakeInit, witnessS1, getAssetIndex, getNextCooldownTimestamp]
    refine ⟨?_, ?_⟩ <;> (funext a; cases a <;> rfl)
  have h2 : stepStakeLifecycle witnessS1 (.cooldown .alice) = .ok witnessS2 := by
    simp [stepStakeLifecycle, witnessS1, witnessS2, witnessStakeInit]; funext a; cases a <;> rfl
  have h3 : stepRewardsAndTime witnessS2 (.advanceTime 864_001) = .ok witnessS3 := rfl
  have h4 : stepStakeLifecycle witnessS3 (.stake .attacker .alice 1) = .ok witnessS4 := by
    simp [stepStakeLifecycle, witnessS3, witnessS2, witnessS1, witnessStakeInit, witnessS4,
          getAssetIndex, getNextCooldownTimestamp, COOLDOWN_SECONDS, UNSTAKE_WINDOW]
    refine ⟨?_, ?_, ?_⟩ <;> (funext a; cases a <;> rfl)
  have h5 : stepRewardsAndTime witnessS3 (.advanceTime 172_800) = .ok witnessS5 := rfl
  have hInv1 := stepStakeLifecycle_preserves_inv _ _ _ witnessStakeInit_valid h1
  have hInv2 := stepStakeLifecycle_preserves_inv _ _ _ hInv1 h2; have hInv3 := stepRewardsAndTime_preserves_inv _ _ _ hInv2 h3
  have hInv4 := stepStakeLifecycle_preserves_inv _ _ _ hInv3 h4; have hInv5 := stepRewardsAndTime_preserves_inv _ _ _ hInv3 h5
  refine ⟨witnessStakeInit_valid, witnessS1, witnessS2, witnessS3, witnessS4, witnessS5,
    h1, hInv1, h2, hInv2, h3, hInv3, h4, hInv4, rfl, by simp [stepStakeLifecycle, witnessS4, witnessS3, COOLDOWN_SECONDS],
    h5, hInv5, by simp [stepStakeLifecycle, witnessS5, witnessS3, witnessS2, COOLDOWN_SECONDS, UNSTAKE_WINDOW]⟩
end Evm.Protocols.AaveStakeV2
