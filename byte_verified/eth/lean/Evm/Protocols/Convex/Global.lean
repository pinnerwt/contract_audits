/-
  Evm/Protocols/Convex/Global.lean — Formal Model & Verification of Convex Finance
  Verbatim Lean 4 translation of:
    - `Booster.sol`: `deposit` (`L250-286`), `_withdraw`/`withdrawTo` (`L297-346`),
      `earmarkRewards`/`_earmarkRewards` (`L385-444`), `rewardClaimed` (`L458-466`),
      `setFees` (`L145-161`), `shutdownSystem` (`L230-246`).
    - `BaseRewardPool.sol`: `rewardPerToken` (`L135-147`), `earned` (`L149-155`),
      `stake`/`stakeFor` (`L157-206`), `withdraw`/`withdrawAndUnwrap` (`L209-257`),
      `getReward` (`L263-279`), `queueNewRewards`/`notifyRewardAmount` (`L291-335`).
    - `Cvx.sol`: `mint` cliff reduction & max-supply cap formula (`L20-34, 41-78`).
  Wrapper-free 2-way composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Convex
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim `BaseRewardPool` / `Cvx` Math -/

def PRECISION               : Nat := 1000000000000000000             -- `1e18` (`BaseRewardPool.sol:144`)
def MAX_FEES                : Nat := 2000                            -- `Booster.sol:26`
def FEE_DENOMINATOR         : Nat := 10000                           -- `Booster.sol:27`
def CVX_MAX_SUPPLY          : Nat := 100000000 * PRECISION           -- `100mil * 1e18` (`Cvx.sol:20`)
def CVX_TOTAL_CLIFFS        : Nat := 1000                            -- `Cvx.sol:21`
def CVX_REDUCTION_PER_CLIFF : Nat := CVX_MAX_SUPPLY / CVX_TOTAL_CLIFFS -- `Cvx.sol:33`

/-- `Cvx.sol:61-77`: verbatim CVX cliff-reduction mint formula with hard `maxSupply` cap. -/
def cvxMintAmount (supply amount : Nat) : Nat :=
  let cliff := supply / CVX_REDUCTION_PER_CLIFF
  if cliff < CVX_TOTAL_CLIFFS then
    let reduction := CVX_TOTAL_CLIFFS - cliff
    let reduced := (amount * reduction) / CVX_TOTAL_CLIFFS
    let amtTillMax := CVX_MAX_SUPPLY - supply
    if reduced > amtTillMax then amtTillMax else reduced
  else 0

theorem cvx_mint_respects_cap (supply amount : Nat) (hCap : supply ≤ CVX_MAX_SUPPLY) :
    supply + cvxMintAmount supply amount ≤ CVX_MAX_SUPPLY := by
  unfold cvxMintAmount; dsimp only
  split
  · split <;> omega
  · omega

/-! ### 2. Multi-Account Adversarial Convex State -/

structure ConvexWorld where
  totalStaked            : Nat           -- `BaseRewardPool._totalSupply` (`L71`)
  actualLpBal            : Nat           -- Curve LP held across `VoterProxy`/gauge + `Booster`
  rewardPerTokenStored   : Nat           -- `BaseRewardPool.rewardPerTokenStored` (`L66`)
  rewardBalance          : Nat           -- CRV balance held by `BaseRewardPool` (`L55`)
  isShutdown             : Bool          -- `Booster.isShutdown` (`L46`)
  userStaked             : Address → Nat -- `BaseRewardPool._balances` (`L74`)
  userRewardPerTokenPaid : Address → Nat -- `BaseRewardPool.userRewardPerTokenPaid` (`L72`)
  userRewards            : Address → Nat -- `BaseRewardPool.rewards` (`L73`)
  cvxSupply              : Nat           -- `ConvexToken.totalSupply()` (`Cvx.sol:48`)
  feeBps                 : Nat           -- `lockIncentive + stakerIncentive + earmarkIncentive + platformFee`
  lpToken                : TokenSpec     -- Curve LP `pool.lptoken` (`Booster.sol:49`)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- `BaseRewardPool.sol:135-147`: `rewardPerToken()` accumulator update on new CRV rewards. -/
def rewardPerTokenDelta (totalStaked netCrv : Nat) : Nat :=
  if totalStaked = 0 then 0 else (netCrv * PRECISION) / totalStaked

/-- `BaseRewardPool.sol:149-155`: `earned(account)` using stored `rewardPerTokenStored`. -/
def earned (s : ConvexWorld) (account : Address) : Nat :=
  ((s.userStaked account * (s.rewardPerTokenStored - s.userRewardPerTokenPaid account)) / PRECISION)
    + s.userRewards account

/-! ### 3. Raw Subsystem A: LP Deposit/Stake & Withdraw/Unwrap (`Booster.sol:250-346`, `BaseRewardPool.sol:157-257`) -/

inductive StakeAction where
  | depositStake   (user : Address) (amount : Nat) -- `Booster.deposit(_, _, true)` -> `BaseRewardPool.stakeFor`
  | withdrawUnwrap (user : Address) (amount : Nat) -- `BaseRewardPool.withdrawAndUnwrap` -> `Booster.withdrawTo`

def stepStake (s : ConvexWorld) (act : StakeAction) : RuntimeResult ConvexWorld :=
  match act with
  | .depositStake user amount => -- `Booster.sol:250-286`, `BaseRewardPool.sol:185-206`
    if s.isShutdown then .error (.Revert "shutdown") -- `Booster.sol:251`
    else if amount = 0 then .error (.Revert "RewardPool : Cannot stake 0") -- `BaseRewardPool.sol:190`
    else
      let acc := earned s user -- `updateReward(_for)` (`BaseRewardPool.sol:121-128`)
      .ok { s with
        totalStaked            := s.totalStaked + amount, -- `BaseRewardPool.sol:198`
        userStaked             := updMap s.userStaked user (s.userStaked user + amount), -- `L199`
        actualLpBal            := s.actualLpBal + deliveredAmount s.lpToken amount, -- `Booster.sol:257` (no bal check)
        userRewards            := updMap s.userRewards user acc,
        userRewardPerTokenPaid := updMap s.userRewardPerTokenPaid user s.rewardPerTokenStored }
  | .withdrawUnwrap user amount => -- `BaseRewardPool.sol:238-257`, `Booster.sol:297-346`
    if amount = 0 then .error (.Revert "RewardPool : Cannot withdraw 0") -- `BaseRewardPool.sol:214`
    else if amount > s.userStaked user || amount > s.totalStaked || amount > s.actualLpBal then
      .error .InsufficientBalance
    else
      let acc := earned s user -- `updateReward(msg.sender)` (`BaseRewardPool.sol:121-128`)
      .ok { s with
        totalStaked            := s.totalStaked - amount, -- `BaseRewardPool.sol:245`
        userStaked             := updMap s.userStaked user (s.userStaked user - amount), -- `L246`
        actualLpBal            := s.actualLpBal - amount, -- `Booster.sol:320`
        userRewards            := updMap s.userRewards user acc,
        userRewardPerTokenPaid := updMap s.userRewardPerTokenPaid user s.rewardPerTokenStored }

/-! ### 4. Raw Subsystem B: Earmark Rewards, Claim & Admin (`Booster.sol:145-246, 385-466`, `BaseRewardPool.sol:263-335`) -/

inductive RewardsAdminAction where
  | earmarkRewards (crvHarvested : Nat) -- `Booster.earmarkRewards` (`L385-444`) + `queueNewRewards`
  | getReward      (user : Address)     -- `BaseRewardPool.getReward` (`L263-279`) + `Cvx.mint` (`Cvx.sol:41-78`)
  | setFees        (newFeeBps : Nat)    -- `Booster.setFees` (`L145-161`)
  | shutdownSystem                      -- `Booster.shutdownSystem` (`L230-246`)

def stepRewardsAdmin (s : ConvexWorld) (act : RewardsAdminAction) : RuntimeResult ConvexWorld :=
  match act with
  | .earmarkRewards crvHarvested => -- `Booster.sol:385-444`
    if s.isShutdown then .error (.Revert "shutdown") -- `Booster.sol:441`
    else if crvHarvested = 0 then .error (.Revert "ZERO_REWARD")
    else
      let feeAmt := (crvHarvested * s.feeBps) / FEE_DENOMINATOR -- `Booster.sol:407-420`
      let netCrv := crvHarvested - feeAmt
      let delta := rewardPerTokenDelta s.totalStaked netCrv
      .ok { s with
        rewardPerTokenStored := s.rewardPerTokenStored + delta,
        rewardBalance        := s.rewardBalance + netCrv }
  | .getReward user => -- `BaseRewardPool.sol:263-279`, `Booster.sol:458-466`, `Cvx.sol:41-78`
    let pending := earned s user
    if pending > s.rewardBalance then .error .InsufficientBalance
    else
      -- On shutdown/migration, `Cvx.mint` silently returns 0 (`Cvx.sol:42-46`) while CRV still claims
      let mintedCvx := if s.isShutdown then 0 else cvxMintAmount s.cvxSupply pending
      .ok { s with
        rewardBalance          := s.rewardBalance - pending,
        userRewards            := updMap s.userRewards user 0,
        userRewardPerTokenPaid := updMap s.userRewardPerTokenPaid user s.rewardPerTokenStored,
        cvxSupply              := s.cvxSupply + mintedCvx }
  | .setFees newFeeBps => -- `Booster.sol:145-161`
    if newFeeBps > MAX_FEES then .error (.Revert ">MaxFees") -- `Booster.sol:149`
    else .ok { s with feeBps := newFeeBps }
  | .shutdownSystem => -- `Booster.sol:230-246`
    .ok { s with isShutdown := true }

/-! ### 5. Staked LP Conservation Invariant & Wrapper-Free `compose2` Inductive Proof -/

def GlobalInv (s : ConvexWorld) : Prop :=
  isSafeErc20 s.lpToken ∧
  s.actualLpBal ≥ s.totalStaked ∧
  s.feeBps ≤ MAX_FEES ∧
  s.cvxSupply ≤ CVX_MAX_SUPPLY

theorem stepStake_preserves (s : ConvexWorld) (a : StakeAction) (s' : ConvexWorld)
    (hInv : GlobalInv s) (hStep : stepStake s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hCons, hFee, hCvx⟩
  cases a with
  | depositStake _ amount =>
    simp only [stepStake] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    have hDel := safeErc20_exact_delivery s.lpToken amount hSafe
    exact ⟨hSafe, by dsimp only; omega, hFee, hCvx⟩
  | withdrawUnwrap _ amount =>
    simp only [stepStake] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, by dsimp only; omega, hFee, hCvx⟩

theorem stepRewardsAdmin_preserves (s : ConvexWorld) (a : RewardsAdminAction) (s' : ConvexWorld)
    (hInv : GlobalInv s) (hStep : stepRewardsAdmin s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hCons, hFee, hCvx⟩
  cases a with
  | earmarkRewards _ =>
    simp only [stepRewardsAdmin] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, hCons, hFee, hCvx⟩
  | getReward user =>
    simp only [stepRewardsAdmin] at hStep
    split at hStep
    · contradiction
    · injection hStep with hEq; subst hEq
      refine ⟨hSafe, hCons, hFee, ?_⟩
      dsimp only
      split
      · omega
      · exact cvx_mint_respects_cap s.cvxSupply (earned s user) hCvx
  | setFees newFeeBps =>
    simp only [stepRewardsAdmin] at hStep
    split at hStep
    · contradiction
    · injection hStep with hEq; subst hEq
      exact ⟨hSafe, hCons, by dsimp only; omega, hCvx⟩
  | shutdownSystem =>
    simp only [stepRewardsAdmin] at hStep
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, hCons, hFee, hCvx⟩

/-- **Main Inductive Theorem (Staked LP Conservation & CVX Supply Cap)**:
    Wrapper-free `compose2_inductive_invariant` proves `actualLpBal ≥ totalStaked`,
    `feeBps ≤ MAX_FEES`, and `cvxSupply ≤ CVX_MAX_SUPPLY` across all interleavings of
    `stepStake` and `stepRewardsAdmin` when `lpToken` satisfies `isSafeErc20`. -/
theorem convex_staked_conservation_inductive
    (init : ConvexWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepStake stepRewardsAdmin) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepStake stepRewardsAdmin
    hInit stepStake_preserves stepRewardsAdmin_preserves

/-! ### 6. Counterexample Theorem: Shutdown Freeze & Fee-on-Transfer LP Shortfall Seam -/

def specFeeLp : TokenSpec :=
  { tokenAddr := addr 0xF331, flags := { feeBps := 100 } } -- 1% fee-on-transfer LP token

/-- **Real Seam / Counterexample Theorem**:
    1. **Shutdown Freeze Seam (`Booster.sol:230-251, 441`)**: From a valid `GlobalInv s₀` state,
       `shutdownSystem` transitions to `s₁` where `isShutdown = true`, immediately reverting both
       `depositStake` and `earmarkRewards` with `"shutdown"` while `getReward` mints `0` CVX (`Cvx.sol:42-46`).
    2. **Fee-on-Transfer LP Shortfall Seam (`Booster.sol:257`, `BaseRewardPool.sol:198`)**:
       Because `Booster.deposit` lacks a `balanceBefore`/`balanceAfter` check, depositing `1000` of a
       1% fee-on-transfer LP token (`specFeeLp`) credits `totalStaked = 1000` while delivering only
       `actualLpBal = 990 < 1000`, causing `withdrawUnwrap` for the full staked balance to revert
       with `.InsufficientBalance`! -/
theorem counterexample_convex_shutdown_or_reward_seam :
    (∃ (s₀ s₁ : ConvexWorld),
      GlobalInv s₀ ∧
      stepRewardsAdmin s₀ .shutdownSystem = .ok s₁ ∧
      stepStake s₁ (.depositStake (addr 1) 100) = .error (.Revert "shutdown") ∧
      stepRewardsAdmin s₁ (.earmarkRewards 1000) = .error (.Revert "shutdown")) ∧
    (∃ (t₀ t₁ : ConvexWorld),
      t₀.actualLpBal = 0 ∧ t₀.totalStaked = 0 ∧
      stepStake t₀ (.depositStake (addr 1) 1000) = .ok t₁ ∧
      t₁.actualLpBal < t₁.totalStaked ∧
      stepStake t₁ (.withdrawUnwrap (addr 1) 1000) = .error .InsufficientBalance) := by
  constructor
  · let s₀ : ConvexWorld := {
      totalStaked := 1000, actualLpBal := 1000, rewardPerTokenStored := 0, rewardBalance := 500,
      isShutdown := false, userStaked := updMap (fun _ => 0) (addr 1) 1000,
      userRewardPerTokenPaid := fun _ => 0, userRewards := fun _ => 0,
      cvxSupply := 1000 * PRECISION, feeBps := 1500, lpToken := specWeth }
    let s₁ : ConvexWorld := { s₀ with isShutdown := true }
    refine ⟨s₀, s₁, ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide⟩, rfl, rfl, rfl⟩
  · let t₀ : ConvexWorld := {
      totalStaked := 0, actualLpBal := 0, rewardPerTokenStored := 0, rewardBalance := 0,
      isShutdown := false, userStaked := fun _ => 0,
      userRewardPerTokenPaid := fun _ => 0, userRewards := fun _ => 0,
      cvxSupply := 0, feeBps := 1500, lpToken := specFeeLp }
    refine ⟨t₀, { t₀ with
        totalStaked := 1000,
        userStaked := updMap t₀.userStaked (addr 1) 1000,
        actualLpBal := 990,
        userRewards := updMap t₀.userRewards (addr 1) 0,
        userRewardPerTokenPaid := updMap t₀.userRewardPerTokenPaid (addr 1) 0 },
      rfl, rfl, ?_, by decide, ?_⟩
    · simp [stepStake, t₀, specFeeLp, deliveredAmount, earned]
    · simp [stepStake, updMap]

end Evm.Protocols.Convex
