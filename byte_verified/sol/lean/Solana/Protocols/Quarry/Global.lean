/-
  Solana/Protocols/Quarry/Global.lean — Formal First-Principles Security Model
  for Quarry (`quarry-mine`, `quarry-merge-mine`, `quarry-mint-wrapper`, `quarry-redeemer`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
namespace Solana.Protocols.Quarry
open Solana.Runtime Solana.Ecosystem.FirstPrinciples Solana.Protocols.SplToken Solana.Protocols.TokenRisk
def SECONDS_PER_YEAR : Nat := 86400 * 365
def PRECISION_MULTIPLIER : Nat := MAX_U64
def MAX_ANNUAL_REWARDS_RATE : Nat := MAX_U64 / 8
def MAX_BPS : Nat := 10000
def DEFAULT_CLAIM_FEE_MILLIBPS : Nat := 1000
def FEE_DENOM : Nat := MAX_BPS * DEFAULT_CLAIM_FEE_MILLIBPS
def PRIMARY_VAULT_KEY : Pubkey := 101
def REPLICA_VAULT_KEY : Pubkey := 102
def REDEMPTION_VAULT_KEY : Pubkey := 103
def USER_PK : Pubkey := 42
inductive QuarryError where
  | Paused | Unauthorized | InsufficientBalance | InvalidTimestamp | NotEnoughTokens
  | UpperboundExceeded | MinterAllowanceExceeded | HardcapExceeded | InvalidMaxClaimFee
  | OutstandingReplicaTokens | CannotWithdrawReplicaMint | MathOverflow | MintMismatch
  deriving DecidableEq, Repr
abbrev QResult (α : Type) := Except QuarryError α
def toRuntimeResult {α : Type} : QResult α → RuntimeResult α
  | .ok a => .ok a | .error _ => .error (.ProgramError 1)
theorem toRuntimeResult_ok {α : Type} {r : QResult α} {a : α}
    (h : toRuntimeResult r = .ok a) : r = .ok a := by
  cases r with | ok _ => simpa [toRuntimeResult] using h | error _ => simp [toRuntimeResult] at h
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : QuarryError}
    {k : QResult α} {x : α} (h : (if c then .error e else k) = .ok x) : ¬ c ∧ k = .ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem ite_ok_eq_ok {α : Type} {c : Prop} [Decidable c] {a x : α} {k : QResult α}
    (h : (if c then .ok a else k) = .ok x) : (c ∧ x = a) ∨ (¬ c ∧ k = .ok x) := by
  by_cases hc : c
  · simp only [hc, ite_true] at h; injection h with hEq; exact Or.inl ⟨hc, hEq.symm⟩
  · simp only [hc, ite_false] at h; exact Or.inr ⟨hc, h⟩
/-! ### 1. On-Chain State Structs (1:1 from Rust) -/
/-- `quarry-mine/src/state.rs:9-45` `Rewarder`. -/
structure Rewarder where
  annualRewardsRate : Nat
  totalRewardsShares : Nat
  maxClaimFeeMillibps : Nat
  isPaused : Bool
  deriving DecidableEq, Repr
/-- `quarry-mine/src/state.rs:60-87` `Quarry`. -/
structure QuarryPool where
  famineTs : Nat
  lastUpdateTs : Nat
  rewardsPerTokenStored : Nat
  annualRewardsRate : Nat
  rewardsShare : Nat
  totalTokensDeposited : Nat
  deriving DecidableEq, Repr
/-- `quarry-mine/src/state.rs:96-128` `Miner`. -/
structure Miner where
  rewardsEarned : Nat
  rewardsPerTokenPaid : Nat
  balance : Nat
  deriving DecidableEq, Repr
/-- `quarry-mint-wrapper/src/state.rs:16-72` `MintWrapper` + `Minter`. -/
structure MintWrapperState where
  hardCap : Nat
  totalAllowance : Nat
  totalMinted : Nat
  minterAllowance : Nat
  minterTotalMinted : Nat
  rewardMintSupply : Nat
  deriving DecidableEq, Repr
/-- `quarry-redeemer/src/state.rs:8-18` `Redeemer`. -/
structure RedeemerState where
  totalTokensRedeemed : Nat
  iouMintSupply : Nat
  redemptionVaultBal : Nat
  deriving DecidableEq, Repr
/-- `quarry-merge-mine/src/state.rs:17-79` `MergePool` + `MergeMiner`. -/
structure MergeState where
  totalPrimaryBalance : Nat
  totalReplicaBalance : Nat
  replicaMintSupply : Nat
  mmPrimaryBalance : Nat
  mmReplicaBalance : Nat
  deriving DecidableEq, Repr
/-- Unified Quarry protocol state covering all 4 programs. -/
structure QuarryState where
  primaryRewarder : Rewarder
  replicaRewarder : Rewarder
  primaryQuarry : QuarryPool
  replicaQuarry : QuarryPool
  primaryMiner : Miner
  replicaMiner : Miner
  primaryVaultBal : Nat
  replicaVaultBal : Nat
  mintWrapper : MintWrapperState
  redeemer : RedeemerState
  merge : MergeState
  userPrimaryBal : Nat
  userRewardBal : Nat
  userIouBal : Nat
  userRedeemBal : Nat
  feeVaultBal : Nat
  deriving DecidableEq, Repr
/-! ### 2. Verbatim Payroll Math (`quarry-mine/src/payroll.rs:67-201`) -/
def lastTimeRewardApplicable (q : QuarryPool) (currentTs : Nat) : Nat := Nat.min currentTs q.famineTs
def computeTimeWorked (q : QuarryPool) (currentTs : Nat) : Nat :=
  let applicable := lastTimeRewardApplicable q currentTs
  if applicable ≥ q.lastUpdateTs then applicable - q.lastUpdateTs else 0
/-- `payroll.rs:67-91` `calculate_reward_per_token`. -/
def calcRewardPerToken (q : QuarryPool) (currentTs : Nat) : QResult Nat :=
  if currentTs < q.lastUpdateTs then .error .InvalidTimestamp
  else if q.totalTokensDeposited = 0 then .ok q.rewardsPerTokenStored
  else .ok (q.rewardsPerTokenStored +
    (computeTimeWorked q currentTs * PRECISION_MULTIPLIER * q.annualRewardsRate) / SECONDS_PER_YEAR / q.totalTokensDeposited)
/-- `payroll.rs:95-135` `calculate_rewards_earned`. -/
def calcRewardsEarned (q : QuarryPool) (m : Miner) (currentTs : Nat) : QResult Nat :=
  if m.balance > q.totalTokensDeposited then .error .NotEnoughTokens
  else if currentTs < q.lastUpdateTs then .error .InvalidTimestamp
  else match calcRewardPerToken q currentTs with
    | .error e => .error e
    | .ok rpt => if rpt < m.rewardsPerTokenPaid then .error .MathOverflow
        else .ok (((m.balance * (rpt - m.rewardsPerTokenPaid)) / PRECISION_MULTIPLIER) + m.rewardsEarned)
/-- `payroll.rs:137-156` `calculate_claimable_upper_bound_unsafe`. -/
def calcClaimableUpperBound (q : QuarryPool) (rewardsPerTokenPaid currentTs : Nat) : QResult Nat :=
  if q.rewardsPerTokenStored < rewardsPerTokenPaid then .error .MathOverflow
  else .ok (((computeTimeWorked q currentTs * q.annualRewardsRate) / SECONDS_PER_YEAR) +
    (((q.rewardsPerTokenStored - rewardsPerTokenPaid) * q.totalTokensDeposited) / PRECISION_MULTIPLIER))
/-- `payroll.rs:159-187` `Payroll::sanity_check` (1:1 verbatim, including line 181 bug!). -/
def sanityCheck (q : QuarryPool) (m : Miner) (amountClaimable currentTs : Nat) : QResult Unit :=
  match calcClaimableUpperBound q m.rewardsPerTokenPaid currentTs with
  | .error e => .error e
  | .ok ub =>
    if amountClaimable < m.rewardsEarned then .error .MathOverflow
    else if ub < amountClaimable - m.rewardsEarned then
      if ub + 1 ≥ amountClaimable then .ok () else .error .UpperboundExceeded
    else .ok ()
/-! ### 3. Verbatim Instructions Across All 4 Programs -/
/-- `quarry-mint-wrapper/src/lib.rs:130-170` & `account_validators.rs:44` `perform_mint`. -/
def stepPerformMint (mw : MintWrapperState) (amount : Nat) : QResult MintWrapperState :=
  if mw.minterAllowance = 0 then .error .MinterAllowanceExceeded
  else if mw.minterAllowance < amount then .error .MinterAllowanceExceeded
  else if mw.rewardMintSupply + amount > mw.hardCap then .error .HardcapExceeded
  else if mw.totalAllowance < amount then .error .MathOverflow
  else .ok { mw with
    minterAllowance := mw.minterAllowance - amount, minterTotalMinted := mw.minterTotalMinted + amount
    totalAllowance := mw.totalAllowance - amount, totalMinted := mw.totalMinted + amount
    rewardMintSupply := mw.rewardMintSupply + amount }
/-- `quarry-redeemer/src/lib.rs:48-75` `redeem_tokens`. -/
def stepRedeemTokens (s : QuarryState) (amount : Nat) : QResult QuarryState :=
  if amount > s.userIouBal then .error .InsufficientBalance
  else if amount > s.redeemer.redemptionVaultBal then .error .InsufficientBalance
  else if amount > s.redeemer.iouMintSupply then .error .MathOverflow
  else .ok { s with
    userIouBal := s.userIouBal - amount, userRedeemBal := s.userRedeemBal + amount
    redeemer := { s.redeemer with
      iouMintSupply := s.redeemer.iouMintSupply - amount, redemptionVaultBal := s.redeemer.redemptionVaultBal - amount
      totalTokensRedeemed := s.redeemer.totalTokensRedeemed + amount } }
/-- `quarry-merge-mine/src/processor/deposit.rs:10-35` `stake_primary_miner`. -/
def stepStakePrimary (s : QuarryState) (amount : Nat) : QResult QuarryState :=
  if s.primaryRewarder.isPaused then .error .Paused
  else if amount = 0 then .ok s
  else if amount > s.userPrimaryBal then .error .InsufficientBalance
  else if s.merge.mmPrimaryBalance ≠ s.primaryMiner.balance then .error .InsufficientBalance
  else .ok { s with
    userPrimaryBal := s.userPrimaryBal - amount, primaryVaultBal := s.primaryVaultBal + amount
    primaryMiner := { s.primaryMiner with balance := s.primaryMiner.balance + amount }
    primaryQuarry := { s.primaryQuarry with totalTokensDeposited := s.primaryQuarry.totalTokensDeposited + amount }
    merge := { s.merge with
      mmPrimaryBalance := s.merge.mmPrimaryBalance + amount, totalPrimaryBalance := s.merge.totalPrimaryBalance + amount } }
/-- `quarry-merge-mine/src/processor/deposit.rs:40-77` & `mm_cpi.rs:48-78` `stake_replica_miner`. -/
def stepStakeReplica (s : QuarryState) : QResult QuarryState :=
  if s.replicaRewarder.isPaused then .error .Paused
  else if s.replicaMiner.balance ≠ s.replicaVaultBal then .error .InsufficientBalance
  else if s.merge.mmPrimaryBalance < s.replicaMiner.balance then .error .MathOverflow
  else
    let amt := s.merge.mmPrimaryBalance - s.replicaMiner.balance
    if amt = 0 then .ok s
    else .ok { s with
      replicaVaultBal := s.replicaVaultBal + amt, replicaMiner := { s.replicaMiner with balance := s.replicaMiner.balance + amt }
      replicaQuarry := { s.replicaQuarry with totalTokensDeposited := s.replicaQuarry.totalTokensDeposited + amt }
      merge := { s.merge with
        mmReplicaBalance := s.merge.mmReplicaBalance + amt, totalReplicaBalance := s.merge.totalReplicaBalance + amt
        replicaMintSupply := s.merge.replicaMintSupply + amt } }
/-- `quarry-merge-mine/src/processor/withdraw.rs:46-78` & `mm_cpi.rs:101-129` `unstake_all_replica_miner`. -/
def stepUnstakeReplica (s : QuarryState) : QResult QuarryState :=
  if s.replicaRewarder.isPaused then .error .Paused
  else if s.replicaMiner.balance ≠ s.replicaVaultBal then .error .InsufficientBalance
  else
    let amt := s.replicaMiner.balance
    if amt = 0 then .ok s
    else if s.merge.mmReplicaBalance < amt ∨ s.merge.totalReplicaBalance < amt ∨
            s.merge.replicaMintSupply < amt ∨ s.replicaQuarry.totalTokensDeposited < amt then .error .MathOverflow
    else .ok { s with
      replicaVaultBal := s.replicaVaultBal - amt, replicaMiner := { s.replicaMiner with balance := 0 }
      replicaQuarry := { s.replicaQuarry with totalTokensDeposited := s.replicaQuarry.totalTokensDeposited - amt }
      merge := { s.merge with
        mmReplicaBalance := s.merge.mmReplicaBalance - amt, totalReplicaBalance := s.merge.totalReplicaBalance - amt
        replicaMintSupply := s.merge.replicaMintSupply - amt } }
/-- `quarry-merge-mine/src/processor/withdraw.rs:8-43` `unstake_primary_miner` + `withdraw_tokens`. -/
def stepUnstakePrimary (s : QuarryState) (amount : Nat) : QResult QuarryState :=
  if s.primaryRewarder.isPaused then .error .Paused
  else if amount > s.merge.mmPrimaryBalance then .error .InsufficientBalance
  else if s.merge.mmReplicaBalance ≠ 0 then .error .OutstandingReplicaTokens
  else if amount = 0 then .ok s
  else if amount > s.primaryVaultBal ∨ amount > s.primaryMiner.balance ∨
          amount > s.primaryQuarry.totalTokensDeposited ∨ amount > s.merge.totalPrimaryBalance then .error .InsufficientBalance
  else .ok { s with
    userPrimaryBal := s.userPrimaryBal + amount, primaryVaultBal := s.primaryVaultBal - amount
    primaryMiner := { s.primaryMiner with balance := s.primaryMiner.balance - amount }
    primaryQuarry := { s.primaryQuarry with totalTokensDeposited := s.primaryQuarry.totalTokensDeposited - amount }
    merge := { s.merge with
      mmPrimaryBalance := s.merge.mmPrimaryBalance - amount, totalPrimaryBalance := s.merge.totalPrimaryBalance - amount } }
/-- `quarry-mine/src/instructions/claim_rewards_v2.rs:17-57` `claim_rewards_v2` (2-CPI mint). -/
def stepClaimRewards (s : QuarryState) : QResult QuarryState :=
  if s.primaryRewarder.isPaused then .error .Paused
  else
    let amt := s.primaryMiner.rewardsEarned
    if amt = 0 then .ok s
    else if s.primaryRewarder.maxClaimFeeMillibps ≥ FEE_DENOM then .error .InvalidMaxClaimFee
    else
      let fee := (amt * s.primaryRewarder.maxClaimFeeMillibps) / FEE_DENOM
      let userAmt := amt - fee
      match stepPerformMint s.mintWrapper userAmt with
      | .error e => .error e
      | .ok mw1 =>
        match stepPerformMint mw1 fee with -- claim_rewards_v2.rs:44: called even when fee = 0!
        | .error e => .error e
        | .ok mw2 => .ok { s with
            primaryMiner := { s.primaryMiner with rewardsEarned := 0 }
            mintWrapper := mw2, userRewardBal := s.userRewardBal + userAmt, feeVaultBal := s.feeVaultBal + fee }
/-- `quarry-mine/src/lib.rs:93-97` `pause` on replica rewarder (privileged `pause_authority`). -/
def stepPauseReplica (s : QuarryState) : QResult QuarryState :=
  .ok { s with replicaRewarder := { s.replicaRewarder with isPaused := true } }
inductive QuarryAction where
  | stakePrimary (amount : Nat) | stakeReplica | unstakeReplica
  | unstakePrimary (amount : Nat) | claimRewards | redeemTokens (amount : Nat) | pauseReplica
  deriving DecidableEq, Repr
def stepQuarry (s : QuarryState) : QuarryAction → QResult QuarryState
  | .stakePrimary amt => stepStakePrimary s amt | .stakeReplica => stepStakeReplica s
  | .unstakeReplica => stepUnstakeReplica s | .unstakePrimary amt => stepUnstakePrimary s amt
  | .claimRewards => stepClaimRewards s | .redeemTokens amt => stepRedeemTokens s amt
  | .pauseReplica => stepPauseReplica s
/-! ### 4. Protocol Invariant & Universal First-Principles Laws -/
def QuarryInv (s : QuarryState) : Prop :=
  s.primaryVaultBal ≥ s.merge.mmPrimaryBalance ∧ s.merge.mmPrimaryBalance = s.primaryMiner.balance ∧
  s.primaryQuarry.totalTokensDeposited ≥ s.primaryMiner.balance ∧ s.merge.totalPrimaryBalance ≥ s.merge.mmPrimaryBalance ∧
  s.replicaVaultBal = s.replicaMiner.balance ∧ s.merge.mmReplicaBalance ≥ s.replicaMiner.balance ∧
  s.merge.totalReplicaBalance = s.merge.replicaMintSupply ∧ s.merge.totalReplicaBalance ≥ s.merge.mmReplicaBalance ∧
  s.replicaQuarry.totalTokensDeposited ≥ s.replicaMiner.balance ∧ s.mintWrapper.rewardMintSupply ≤ s.mintWrapper.hardCap ∧
  s.mintWrapper.totalAllowance ≥ s.mintWrapper.minterAllowance ∧ s.redeemer.redemptionVaultBal ≥ s.userIouBal
def userNetValue (s : QuarryState) : Nat :=
  s.userPrimaryBal + s.merge.mmPrimaryBalance + s.userRewardBal + s.primaryMiner.rewardsEarned +
  s.userIouBal + s.userRedeemBal
def quarryEco : DeFiEcosystem QuarryState QuarryAction where
  sys := { init := QuarryInv, step := fun s a => toRuntimeResult (stepQuarry s a) }
  isPermissionless := fun a => match a with | .pauseReplica => False | _ => True
  netValue := fun u s => if u = USER_PK then userNetValue s else 0
  vaultBal := fun s v =>
    if v = PRIMARY_VAULT_KEY then s.primaryVaultBal else if v = REPLICA_VAULT_KEY then s.replicaVaultBal
    else if v = REDEMPTION_VAULT_KEY then s.redeemer.redemptionVaultBal else 0
  vaultLiabilities := fun s v =>
    if v = PRIMARY_VAULT_KEY then s.merge.mmPrimaryBalance else if v = REPLICA_VAULT_KEY then s.replicaMiner.balance
    else if v = REDEMPTION_VAULT_KEY then s.userIouBal else 0
  maturedClaim := fun u v s => if u = USER_PK ∧ v = PRIMARY_VAULT_KEY then s.merge.mmPrimaryBalance else 0
  receivedValue := fun u s s' => if u = USER_PK then s'.userPrimaryBal - s.userPrimaryBal else 0
theorem stepPerformMint_preserves {mw mw' : MintWrapperState} {amt : Nat}
    (hAlw : mw.totalAllowance ≥ mw.minterAllowance) (hOk : stepPerformMint mw amt = .ok mw') :
    mw'.rewardMintSupply ≤ mw'.hardCap ∧ mw'.totalAllowance ≥ mw'.minterAllowance ∧
    mw'.rewardMintSupply = mw.rewardMintSupply + amt := by
  unfold stepPerformMint at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨h1, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨h2, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨h3, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hEq; subst hEq; dsimp only; exact ⟨by omega, by omega, rfl⟩
theorem stepQuarry_preserves_inv {s s' : QuarryState} {a : QuarryAction}
    (hInv : QuarryInv s) (hOk : stepQuarry s a = .ok s') : QuarryInv s' := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  cases a with
  | stakePrimary amt =>
      dsimp only [stepQuarry] at hOk; unfold stepStakePrimary at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        injection hOk with hEq; subst hEq; dsimp only [QuarryInv]
        exact ⟨by omega, by omega, by omega, by omega, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | stakeReplica =>
      dsimp only [stepQuarry] at hOk; unfold stepStakeReplica at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
      rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      · injection hOk with hEq; subst hEq; dsimp only [QuarryInv]
        exact ⟨h1, h2, h3, h4, by omega, by omega, by omega, by omega, by omega, h10, h11, h12⟩
  | unstakeReplica =>
      dsimp only [stepQuarry] at hOk; unfold stepUnstakeReplica at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
      rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only [QuarryInv]
        exact ⟨h1, h2, h3, h4, by omega, by omega, by omega, by omega, by omega, h10, h11, h12⟩
  | unstakePrimary amt =>
      dsimp only [stepQuarry] at hOk; unfold stepUnstakePrimary at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only [QuarryInv]
        exact ⟨by omega, by omega, by omega, by omega, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | claimRewards =>
      dsimp only [stepQuarry] at hOk; unfold stepClaimRewards at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
      rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        cases hm1 : stepPerformMint s.mintWrapper _ with
        | error _ => rw [hm1] at hOk; cases hOk
        | ok mw1 =>
          rw [hm1] at hOk; dsimp only at hOk
          cases hm2 : stepPerformMint mw1 _ with
          | error _ => rw [hm2] at hOk; cases hOk
          | ok mw2 =>
            rw [hm2] at hOk; injection hOk with hEq; subst hEq
            have ⟨_, ha1, _⟩ := stepPerformMint_preserves h11 hm1
            have ⟨hc2, ha2, _⟩ := stepPerformMint_preserves ha1 hm2
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hc2, ha2, h12⟩
  | redeemTokens amt =>
      dsimp only [stepQuarry] at hOk; unfold stepRedeemTokens at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only [QuarryInv]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by omega⟩
  | pauseReplica =>
      dsimp only [stepQuarry, stepPauseReplica] at hOk; injection hOk with hEq; subst hEq
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
/-- **Law I (`NoRiskFreeExtraction`)**: No finite permissionless sequence increases `attacker`'s net value. -/
theorem quarry_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction quarryEco attacker := by
  have hReach : ∀ s, Reachable quarryEco.sys s → QuarryInv s :=
    inductive_invariant quarryEco.sys QuarryInv (fun _ h => h)
      (fun _ _ _ hi hs => stepQuarry_preserves_inv hi (toRuntimeResult_ok hs))
  apply noRiskFreeExtraction_of_step quarryEco QuarryInv attacker hReach
    (fun _ _ _ hi hs => stepQuarry_preserves_inv hi (toRuntimeResult_ok hs))
  intro s a s' _ hPerm hStep
  have hOk := toRuntimeResult_ok hStep
  by_cases hu : attacker = USER_PK
  · subst hu; simp only [quarryEco, ite_true, userNetValue]
    cases a with
    | stakePrimary amt =>
        dsimp only [stepQuarry] at hOk; unfold stepStakePrimary at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
        · omega
        · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only; omega
    | stakeReplica =>
        dsimp only [stepQuarry] at hOk; unfold stepStakeReplica at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
        rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
        · omega
        · injection hOk with hEq; subst hEq; dsimp only; omega
    | unstakeReplica =>
        dsimp only [stepQuarry] at hOk; unfold stepUnstakeReplica at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
        rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
        · omega
        · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only; omega
    | unstakePrimary amt =>
        dsimp only [stepQuarry] at hOk; unfold stepUnstakePrimary at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
        · omega
        · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only; omega
    | claimRewards =>
        dsimp only [stepQuarry] at hOk; unfold stepClaimRewards at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
        rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨_, hOk⟩
        · omega
        · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
          cases hm1 : stepPerformMint s.mintWrapper _ with
          | error _ => rw [hm1] at hOk; cases hOk
          | ok mw1 =>
            rw [hm1] at hOk; dsimp only at hOk
            cases hm2 : stepPerformMint mw1 _ with
            | error _ => rw [hm2] at hOk; cases hOk
            | ok mw2 =>
              rw [hm2] at hOk; injection hOk with hEq; subst hEq; dsimp only
              have := Nat.sub_le s.primaryMiner.rewardsEarned (s.primaryMiner.rewardsEarned * s.primaryRewarder.maxClaimFeeMillibps / FEE_DENOM); omega
    | redeemTokens amt =>
        dsimp only [stepQuarry] at hOk; unfold stepRedeemTokens at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; dsimp only; omega
    | pauseReplica => exact False.elim hPerm
  · simp [quarryEco, hu]
/-- **Law II (`GlobalVaultSolvency`)**: Every Quarry vault covers its liabilities in all reachable states. -/
theorem quarry_law2_global_vault_solvency : GlobalVaultSolvency quarryEco := by
  apply globalVaultSolvency_of_inv quarryEco QuarryInv (fun _ h => h)
    (fun _ _ _ hi hs => stepQuarry_preserves_inv hi (toRuntimeResult_ok hs))
  intro s v hInv; rcases hInv with ⟨h1, _, _, _, h5, _, _, _, _, _, _, h12⟩
  simp only [quarryEco]; split; exact h1; split; omega; split; exact h12; exact Nat.le_refl 0
/-! ### 5. Concrete Counterexamples & Law III (`VaultLiveness`) Refutation -/
def baseQuarryState : QuarryState :=
  { primaryRewarder := ⟨1000000, 100, DEFAULT_CLAIM_FEE_MILLIBPS, false⟩
    replicaRewarder := ⟨1000000, 100, DEFAULT_CLAIM_FEE_MILLIBPS, false⟩
    primaryQuarry := ⟨10 ^ 12, 0, 0, 1000000, 100, 0⟩, replicaQuarry := ⟨10 ^ 12, 0, 0, 1000000, 100, 0⟩
    primaryMiner := ⟨0, 0, 0⟩, replicaMiner := ⟨0, 0, 0⟩, primaryVaultBal := 0, replicaVaultBal := 0
    mintWrapper := ⟨10 ^ 12, 10 ^ 9, 0, 10 ^ 9, 0, 0⟩, redeemer := ⟨0, 1000, 1000⟩, merge := ⟨0, 0, 0, 0, 0⟩
    userPrimaryBal := 1000, userRewardBal := 0, userIouBal := 1000, userRedeemBal := 0, feeVaultBal := 0 }
/-- **Finding 1 (HIGH — Permanent Freeze / Law III Violation)**:
    `quarry-mine/src/account_validators.rs:107` + `quarry-merge-mine/src/processor/withdraw.rs:17,58`.
    Pausing ANY third-party Replica `Rewarder` permanently freezes Primary LP withdrawal even when
    the Primary `Rewarder` is unpaused (`primaryRewarder.isPaused = false`). -/
theorem quarry_law3_primary_liveness_refuted :
    ¬ VaultLiveness quarryEco (fun s => s.primaryRewarder.isPaused = false) := by
  intro hLive
  have hInv0 : QuarryInv baseQuarryState := by simp [QuarryInv, baseQuarryState]
  let s1 : QuarryState := { baseQuarryState with
      userPrimaryBal := 0, primaryVaultBal := 1000, primaryMiner := ⟨0, 0, 1000⟩
      primaryQuarry := ⟨10 ^ 12, 0, 0, 1000000, 100, 1000⟩, merge := ⟨1000, 0, 0, 1000, 0⟩ }
  let s2 : QuarryState := { s1 with
      replicaVaultBal := 1000, replicaMiner := ⟨0, 0, 1000⟩
      replicaQuarry := ⟨10 ^ 12, 0, 0, 1000000, 100, 1000⟩, merge := ⟨1000, 1000, 1000, 1000, 1000⟩ }
  let s3 : QuarryState := { s2 with replicaRewarder := { s2.replicaRewarder with isPaused := true } }
  have hReach3 : Reachable quarryEco.sys s3 := .step (.step (.step (.init hInv0) (a := .stakePrimary 1000) rfl) (a := .stakeReplica) rfl) (a := .pauseReplica) rfl
  rcases hLive s3 USER_PK PRIMARY_VAULT_KEY hReach3 rfl (by decide) with ⟨act, s', hPerm, hStep, hRec⟩
  have hOk := toRuntimeResult_ok hStep
  cases act with
  | stakePrimary amt =>
      dsimp only [stepQuarry] at hOk; unfold stepStakePrimary at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      rcases ite_ok_eq_ok hOk with ⟨_, rfl⟩ | ⟨hz, hOk⟩
      · simp [quarryEco, s3, s2, s1] at hRec
      · obtain ⟨hLe, _⟩ := ite_err_eq_ok hOk; simp [s3, s2, s1] at hLe; exact hz hLe
  | stakeReplica => simp [stepQuarry, stepStakeReplica, s3] at hOk
  | unstakeReplica => simp [stepQuarry, stepUnstakeReplica, s3] at hOk
  | unstakePrimary amt =>
      dsimp only [stepQuarry] at hOk; unfold stepUnstakePrimary at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨hZero, _⟩ := ite_err_eq_ok hOk; simp [s3, s2] at hZero
  | claimRewards => simp [stepQuarry, stepClaimRewards, s3, s2, s1, baseQuarryState] at hOk; subst hOk; simp [quarryEco, s3, s2, s1] at hRec
  | redeemTokens amt =>
      dsimp only [stepQuarry] at hOk; unfold stepRedeemTokens at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hEq; subst hEq; simp [quarryEco, s3, s2, s1] at hRec
  | pauseReplica => exact False.elim hPerm
/-- **Finding 2 (MEDIUM — Temporary Revert DoS)**: `quarry-mine/src/payroll.rs:171-184` off-by-one bug. -/
theorem counterexample_sanity_check_reverts_when_rewards_earned_pos :
    let q : QuarryPool := ⟨10 ^ 12, 0, 576247267536447296791024, 365000000000000, 100, 1000000⟩
    let m : Miner := ⟨1, 0, 1000000⟩
    ∃ amt, calcRewardsEarned q m 6 = .ok amt ∧ sanityCheck q m amt 6 = .error .UpperboundExceeded :=
  ⟨31307871413, rfl, rfl⟩
/-- **Finding 3 (LOW — Conditional Revert DoS)**: `claim_rewards_v2.rs:43-44` + `account_validators.rs:44`. -/
theorem counterexample_claim_zero_fee_reverts_at_exact_allowance :
    let s : QuarryState := { baseQuarryState with
      primaryMiner := ⟨5000, 0, 1000⟩, mintWrapper := ⟨10 ^ 12, 5000, 0, 5000, 0, 0⟩ }
    stepClaimRewards s = .error .MinterAllowanceExceeded := rfl
end Solana.Protocols.Quarry
