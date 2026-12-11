/-
  Evm/Protocols/Aura/Global.lean — Formal Model & Verification of Aura Finance
  Verbatim Lean 4 translation (`aurafinance/convex-platform` commit `e7c23cfe`):
    - `Booster.sol`: `setFees` (`L283-300`), `shutdownPool` (`L386-399`), `shutdownSystem` (`L405-421`),
      `deposit` (`L427-463`), `_withdraw`/`withdrawTo` (`L483-539`), `_earmarkRewards`/`earmarkRewards`
      (`L611-688`), `rewardClaimed` (`L720-732`).
    - `BaseRewardPool4626.sol`: `totalAssets` (`L49-51`), `deposit`/`mint` (`L57-82`),
      `withdraw`/`redeem` (`L88-113`), `convertToShares`/`convertToAssets` (`L120-131`), `_transfer` (`L302-317`).
    - `BaseRewardPool.sol`: `rewardPerToken` (`L171-183`), `earned` (`L185-191`),
      `_processStake` (`L230-242`), `_withdrawAndUnwrapTo` (`L284-300`), `getReward` (`L311-327`).
  Wrapper-free 2-way composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Aura
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim `BaseRewardPool4626` / `Booster` Math -/

def PRECISION                     : Nat := 1000000000000000000 -- `1e18` (`BaseRewardPool.sol:180,189`)
def MAX_FEES                      : Nat := 4000                -- `Booster.sol:31`
def FEE_DENOMINATOR               : Nat := 10000               -- `Booster.sol:32`
def REWARD_MULTIPLIER_DENOMINATOR : Nat := 10000               -- `Booster.sol:74`

@[inline] def convertToShares (assets : Nat) : Nat := assets   -- `BaseRewardPool4626.sol:120-122`
@[inline] def convertToAssets (shares : Nat) : Nat := shares   -- `BaseRewardPool4626.sol:129-131`

/-! ### 2. Multi-Account Adversarial Aura State -/

structure AuraWorld where
  totalStaked            : Nat           -- `BaseRewardPool._totalSupply` (`L86`) = `totalAssets()` (`4626:L49-51`)
  actualBptBal           : Nat           -- BPT (`lptoken`) held across `VoterProxy`/gauge + `Booster`
  rewardPoolBal          : Nat           -- BAL (`rewardToken`) held by `BaseRewardPool4626` (`BaseRewardPool.sol:70`)
  rewardPerTokenStored   : Nat           -- `BaseRewardPool.rewardPerTokenStored` (`BaseRewardPool.sol:81`)
  isShutdown             : Bool          -- `Booster.isShutdown` (`Booster.sol:58`)
  userStaked             : Address → Nat -- `BaseRewardPool._balances` (`BaseRewardPool.sol:89`)
  userRewardPerTokenPaid : Address → Nat -- `BaseRewardPool.userRewardPerTokenPaid` (`BaseRewardPool.sol:87`)
  userRewards            : Address → Nat -- `BaseRewardPool.rewards` (`BaseRewardPool.sol:88`)
  feeBps                 : Nat           -- `lockIncentive + stakerIncentive + earmarkIncentive + platformFee` (`L27-30`)
  bptToken               : TokenSpec     -- Balancer LP token `pool.lptoken` / `asset` (`Booster.sol:61`, `4626:L27`)

@[inline] def totalAssets (s : AuraWorld) : Nat := s.totalStaked -- `BaseRewardPool4626.sol:49-51`

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- `BaseRewardPool.sol:171-183`: `rewardPerToken()` accumulator delta on new BAL rewards. -/
def rewardPerTokenDelta (totalStaked netBal : Nat) : Nat :=
  if totalStaked = 0 then 0 else (netBal * PRECISION) / totalStaked

/-- `BaseRewardPool.sol:185-191`: `earned(account)` using stored `rewardPerTokenStored`. -/
def earned (s : AuraWorld) (account : Address) : Nat :=
  ((s.userStaked account * (s.rewardPerTokenStored - s.userRewardPerTokenPaid account)) / PRECISION)
    + s.userRewards account

/-! ### 3. Raw Subsystem A: ERC-4626 Deposit, Withdraw/Redeem & Share Transfer -/

inductive StakeAction where
  | deposit4626    (user : Address) (assets : Nat)            -- `BaseRewardPool4626.deposit`/`mint` -> `Booster.deposit`
  | withdraw4626   (user : Address) (assets : Nat)            -- `BaseRewardPool4626.withdraw`/`redeem` -> `Booster.withdrawTo`
  | transferShares (fromUser toUser : Address) (amount : Nat) -- `BaseRewardPool4626._transfer` (`L302-317`)

def stepStake (s : AuraWorld) (act : StakeAction) : RuntimeResult AuraWorld :=
  match act with
  | .deposit4626 user assets => -- `BaseRewardPool4626.sol:57-74`, `Booster.sol:427-463`, `BaseRewardPool.sol:230-242`
    if s.isShutdown then .error (.Revert "shutdown") -- `Booster.sol:428`
    else if assets = 0 then .error (.Revert "RewardPool : Cannot stake 0") -- `BaseRewardPool.sol:231`
    else
      let shares := convertToShares assets
      let acc := earned s user
      -- No `balanceAfter - balanceBefore` check on `asset`/`lptoken` (`4626:L59`, `Booster:L434`)
      .ok { s with
        totalStaked            := s.totalStaked + shares, -- `BaseRewardPool.sol:238`
        userStaked             := updMap s.userStaked user (s.userStaked user + shares), -- `L239`
        actualBptBal           := s.actualBptBal + deliveredAmount s.bptToken assets, -- `Booster.sol:434`
        userRewards            := updMap s.userRewards user acc,
        userRewardPerTokenPaid := updMap s.userRewardPerTokenPaid user s.rewardPerTokenStored }
  | .withdraw4626 user assets => -- `BaseRewardPool4626.sol:88-113`, `BaseRewardPool.sol:284-300`, `Booster.sol:483-539`
    let shares := convertToAssets assets
    if shares > s.userStaked user || shares > s.totalStaked || assets > s.actualBptBal then
      .error .InsufficientBalance
    else
      let acc := earned s user
      .ok { s with
        totalStaked            := s.totalStaked - shares, -- `BaseRewardPool.sol:290`
        userStaked             := updMap s.userStaked user (s.userStaked user - shares), -- `L291`
        actualBptBal           := s.actualBptBal - assets, -- `Booster.sol:506`
        userRewards            := updMap s.userRewards user acc,
        userRewardPerTokenPaid := updMap s.userRewardPerTokenPaid user s.rewardPerTokenStored }
  | .transferShares fromUser toUser amount => -- `BaseRewardPool4626.sol:302-317`
    if amount > s.userStaked fromUser then .error (.Revert "ERC20: transfer amount exceeds balance") -- `L307`
    else
      let accFrom := earned s fromUser
      let accTo := earned s toUser
      let stakedAfterFrom := updMap s.userStaked fromUser (s.userStaked fromUser - amount)
      .ok { s with
        userStaked             := updMap stakedAfterFrom toUser (stakedAfterFrom toUser + amount),
        userRewards            := updMap (updMap s.userRewards fromUser accFrom) toUser accTo,
        userRewardPerTokenPaid := updMap (updMap s.userRewardPerTokenPaid fromUser s.rewardPerTokenStored)
                                    toUser s.rewardPerTokenStored }

/-! ### 4. Raw Subsystem B: Earmark Rewards, Claim & Admin -/

inductive AdminRewardsAction where
  | earmarkRewards (balHarvested : Nat) -- `Booster.earmarkRewards` (`L611-688`) + `queueNewRewards`
  | getReward      (user : Address)     -- `BaseRewardPool.getReward` (`L311-327`) + `Booster.rewardClaimed` (`L720-732`)
  | setFees        (newFeeBps : Nat)    -- `Booster.setFees` (`L283-300`)
  | shutdownSystem                      -- `Booster.shutdownSystem` (`L405-421`)

def stepAdminRewards (s : AuraWorld) (act : AdminRewardsAction) : RuntimeResult AuraWorld :=
  match act with
  | .earmarkRewards balHarvested => -- `Booster.sol:611-688`
    if s.isShutdown then .error (.Revert "shutdown") -- `Booster.sol:685`
    else if balHarvested = 0 then .error (.Revert "ZERO_REWARD")
    else
      let netBal := balHarvested - (balHarvested * s.feeBps) / FEE_DENOMINATOR -- `Booster.sol:645-660`
      .ok { s with
        rewardPerTokenStored := s.rewardPerTokenStored + rewardPerTokenDelta s.totalStaked netBal,
        rewardPoolBal        := s.rewardPoolBal + netBal } -- `Booster.sol:667-668`
  | .getReward user => -- `BaseRewardPool.sol:311-327`, `Booster.sol:720-732`
    let pending := earned s user
    if pending > s.rewardPoolBal then .error .InsufficientBalance
    else
      .ok { s with
        rewardPoolBal          := s.rewardPoolBal - pending, -- `BaseRewardPool.sol:315`
        userRewards            := updMap s.userRewards user 0, -- `BaseRewardPool.sol:314`
        userRewardPerTokenPaid := updMap s.userRewardPerTokenPaid user s.rewardPerTokenStored }
  | .setFees newFeeBps => -- `Booster.sol:283-300`
    if newFeeBps > MAX_FEES then .error (.Revert ">MaxFees") -- `Booster.sol:287`
    else .ok { s with feeBps := newFeeBps }
  | .shutdownSystem => -- `Booster.sol:405-421`
    .ok { s with isShutdown := true }

/-! ### 5. Staked BPT & 4626 Share Conservation Invariant & Wrapper-Free `compose2` Proof -/

def GlobalInv (s : AuraWorld) : Prop :=
  isSafeErc20 s.bptToken ∧
  s.actualBptBal ≥ totalAssets s ∧
  s.feeBps ≤ MAX_FEES

theorem stepStake_preserves (s : AuraWorld) (a : StakeAction) (s' : AuraWorld)
    (hInv : GlobalInv s) (hStep : stepStake s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hCons, hFee⟩
  cases a with
  | deposit4626 _ assets =>
    simp only [stepStake] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    have hDel := safeErc20_exact_delivery s.bptToken assets hSafe
    exact ⟨hSafe, by dsimp only [totalAssets, convertToShares] at hCons ⊢; omega, hFee⟩
  | withdraw4626 _ assets =>
    simp only [stepStake] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, by dsimp only [totalAssets, convertToAssets] at hCons ⊢; omega, hFee⟩
  | transferShares _ _ _ =>
    simp only [stepStake] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hCons, hFee⟩

theorem stepAdminRewards_preserves (s : AuraWorld) (a : AdminRewardsAction) (s' : AuraWorld)
    (hInv : GlobalInv s) (hStep : stepAdminRewards s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hCons, hFee⟩
  cases a with
  | earmarkRewards _ =>
    simp only [stepAdminRewards] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hCons, hFee⟩
  | getReward _ =>
    simp only [stepAdminRewards] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hCons, hFee⟩
  | setFees newFeeBps =>
    simp only [stepAdminRewards] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hCons, by dsimp only; omega⟩
  | shutdownSystem =>
    simp only [stepAdminRewards] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hCons, hFee⟩

/-- **Main Inductive Theorem (Staked BPT & 4626 Share Conservation)**:
    Wrapper-free `compose2_inductive_invariant` proves `actualBptBal ≥ totalAssets` (`= totalStaked`)
    and `feeBps ≤ MAX_FEES` across all interleavings of `stepStake` and `stepAdminRewards`. -/
theorem aura_solvency_inductive
    (init : AuraWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepStake stepAdminRewards) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepStake stepAdminRewards
    hInit stepStake_preserves stepAdminRewards_preserves

/-! ### 6. Real Seam / Counterexample Theorem: Shutdown Freeze + FoT / Rebasing BPT Shortfall -/

def specFeeBpt : TokenSpec :=
  { tokenAddr := addr 0xB971, flags := { feeBps := 100 } } -- 1% fee-on-transfer BPT

def specRebaseBpt : TokenSpec :=
  { tokenAddr := addr 0xB972, flags := { isRebasing := true } } -- rebasing BPT (1-wei transfer rounding)

/-- **Real Seam / Counterexample Theorem**:
    1. Shutdown Freeze (`Booster.sol:405-428, 685`): `shutdownSystem` freezes `deposit4626` &
       `earmarkRewards` (`"shutdown"`) while `withdraw4626` remains open (`Booster.sol:494-506`).
    2. Fee-on-Transfer BPT (`BaseRewardPool4626.sol:59`, `Booster.sol:434`): depositing `1000` delivers
       `990 < 1000`, so full `withdraw4626` reverts with `.InsufficientBalance`.
    3. Rebasing BPT (`BaseRewardPool4626.sol:59`, `Booster.sol:434`): depositing `1000` delivers
       `999 < 1000`, so full `withdraw4626` reverts with `.InsufficientBalance`. -/
theorem counterexample_aura_shutdown_and_fot_seam :
    (∃ (s₀ s₁ s₂ : AuraWorld),
      GlobalInv s₀ ∧
      stepAdminRewards s₀ .shutdownSystem = .ok s₁ ∧
      stepStake s₁ (.deposit4626 (addr 1) 100) = .error (.Revert "shutdown") ∧
      stepAdminRewards s₁ (.earmarkRewards 1000) = .error (.Revert "shutdown") ∧
      stepStake s₁ (.withdraw4626 (addr 1) 1000) = .ok s₂) ∧
    (∃ (t₀ t₁ : AuraWorld),
      t₀.actualBptBal = 0 ∧ totalAssets t₀ = 0 ∧
      stepStake t₀ (.deposit4626 (addr 1) 1000) = .ok t₁ ∧
      t₁.actualBptBal < totalAssets t₁ ∧
      stepStake t₁ (.withdraw4626 (addr 1) 1000) = .error .InsufficientBalance) ∧
    (∃ (r₀ r₁ : AuraWorld),
      r₀.actualBptBal = 0 ∧ totalAssets r₀ = 0 ∧
      stepStake r₀ (.deposit4626 (addr 1) 1000) = .ok r₁ ∧
      r₁.actualBptBal < totalAssets r₁ ∧
      stepStake r₁ (.withdraw4626 (addr 1) 1000) = .error .InsufficientBalance) := by
  refine ⟨?_, ?_, ?_⟩
  · let s₀ : AuraWorld := {
      totalStaked := 1000, actualBptBal := 1000, rewardPoolBal := 500, rewardPerTokenStored := 0,
      isShutdown := false, userStaked := updMap (fun _ => 0) (addr 1) 1000,
      userRewardPerTokenPaid := fun _ => 0, userRewards := fun _ => 0,
      feeBps := 1700, bptToken := specWeth }
    let s₁ : AuraWorld := { s₀ with isShutdown := true }
    let s₂ : AuraWorld := { s₁ with
      totalStaked := 0, userStaked := updMap s₁.userStaked (addr 1) 0, actualBptBal := 0,
      userRewards := updMap s₁.userRewards (addr 1) 0,
      userRewardPerTokenPaid := updMap s₁.userRewardPerTokenPaid (addr 1) 0 }
    refine ⟨s₀, s₁, s₂, ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide⟩, rfl, rfl, rfl, ?_⟩
    simp [stepStake, s₁, s₂, s₀, convertToAssets, earned, updMap]
  · let t₀ : AuraWorld := {
      totalStaked := 0, actualBptBal := 0, rewardPoolBal := 0, rewardPerTokenStored := 0,
      isShutdown := false, userStaked := fun _ => 0, userRewardPerTokenPaid := fun _ => 0,
      userRewards := fun _ => 0, feeBps := 1700, bptToken := specFeeBpt }
    refine ⟨t₀, { t₀ with
        totalStaked := 1000, userStaked := updMap t₀.userStaked (addr 1) 1000, actualBptBal := 990,
        userRewards := updMap t₀.userRewards (addr 1) 0,
        userRewardPerTokenPaid := updMap t₀.userRewardPerTokenPaid (addr 1) 0 },
      rfl, rfl, ?_, by decide, ?_⟩
    · simp [stepStake, t₀, specFeeBpt, deliveredAmount, convertToShares, earned]
    · simp [stepStake, convertToAssets, updMap]
  · let r₀ : AuraWorld := {
      totalStaked := 0, actualBptBal := 0, rewardPoolBal := 0, rewardPerTokenStored := 0,
      isShutdown := false, userStaked := fun _ => 0, userRewardPerTokenPaid := fun _ => 0,
      userRewards := fun _ => 0, feeBps := 1700, bptToken := specRebaseBpt }
    refine ⟨r₀, { r₀ with
        totalStaked := 1000, userStaked := updMap r₀.userStaked (addr 1) 1000, actualBptBal := 999,
        userRewards := updMap r₀.userRewards (addr 1) 0,
        userRewardPerTokenPaid := updMap r₀.userRewardPerTokenPaid (addr 1) 0 },
      rfl, rfl, ?_, by decide, ?_⟩
    · simp [stepStake, r₀, specRebaseBpt, deliveredAmount, convertToShares, earned]
    · simp [stepStake, convertToAssets, updMap]

end Evm.Protocols.Aura
