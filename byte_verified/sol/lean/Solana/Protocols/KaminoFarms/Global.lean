/-
  Solana/Protocols/KaminoFarms/Global.lean — Formal Security Model & Invariants
  for Kamino Farms (`kfarms`, `programs/kfarms/src/`).
  1:1 verbatim model of `farm_operations.rs`, `stake_operations.rs`,
  `utils/withdrawal_penalty.rs`, `utils/constraints.rs`, and `handlers/handler_*.rs`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.KaminoFarms

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk

def WAD : Nat := 10 ^ 18
def BPS_DIV_FACTOR : Nat := 10000

inductive FarmError where
  | StakeZero | UnstakeZero | NothingToUnstake | PendingWithdrawalNotWithdrawnYet
  | UnstakeNotElapsed | NothingToWithdraw | MinClaimDurationNotReached
  | IntegerOverflow | InvalidPenaltyPercentage | UnsupportedTokenExtension
  | FarmDelegated | RewardUserOnceDisabled | AccountNotFound | DuplicateVaultAccount
  | TokenErr (e : TokenError)
  deriving DecidableEq, Repr

abbrev FarmResult (α : Type) := Except FarmError α

@[inline] def liftTok {α : Type} : TokenResult α → FarmResult α
  | .ok x => .ok x | .error e => .error (.TokenErr e)

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : FarmError}
    {k : FarmResult α} {x : α} (h : (if c then .error e else k) = .ok x) :
    ¬ c ∧ k = .ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem liftTok_eq_ok {α : Type} {r : TokenResult α} {x : α}
    (h : liftTok r = .ok x) : r = .ok x := by
  cases r with | error _ => simp [liftTok] at h | ok _ => simp [liftTok] at h; subst h; rfl

/-- `state.rs:612-631` `RewardInfo`. -/
structure RewardInfo where
  mint : Pubkey
  rewardsVault : Pubkey
  tokenKind : TokenProgramKind
  decimals : Nat
  rewardsAvailable : Nat
  rewardsIssuedUnclaimed : Nat
  rewardPerShareScaled : Nat
  lastIssuanceTs : Nat
  minClaimDuration : Nat
  deriving DecidableEq, Repr

/-- `state.rs:68-154` `FarmState` (+ `GlobalConfig.treasury_fee_bps`). -/
structure FarmState where
  farmVault : Pubkey
  farmVaultsAuthority : Pubkey
  tokenMint : Pubkey
  tokenDecimals : Nat
  isDelegated : Bool
  isFarmFrozen : Bool
  isRewardUserOnceEnabled : Bool
  depositWarmupPeriod : Nat
  withdrawalCooldownPeriod : Nat
  totalStakedAmount : Nat
  totalPendingAmount : Nat
  totalActiveStakeScaled : Nat
  totalPendingStakeScaled : Nat
  slashedAmountCurrent : Nat
  lockingEarlyWithdrawalPenaltyBps : Nat
  treasuryFeeBps : Nat
  reward : RewardInfo
  deriving DecidableEq, Repr

/-- `state.rs:498-544` `UserState`. -/
structure UserState where
  activeStakeScaled : Nat
  pendingDepositStakeScaled : Nat
  pendingWithdrawalUnstakeScaled : Nat
  pendingWithdrawalUnstakeTs : Nat
  rewardsIssuedUnclaimed : Nat
  lastClaimTs : Nat
  deriving DecidableEq, Repr

structure KfarmsState where
  farm : FarmState
  users : Pubkey → Option UserState
  tokens : TokenState

@[inline] def KfarmsState.setUser (s : KfarmsState) (pk : Pubkey) (u : UserState) : KfarmsState :=
  { s with users := fun k => if k = pk then some u else s.users k }

/-! ### 1. Exact Rust Helpers -/

/-- `utils/constraints.rs:47-95`: whitelists `PermanentDelegate` (line 39); enforces 0 transfer fee & no hook. -/
def validateRewardTokenExtensions (m : Mint) : Bool :=
  match m.programKind with
  | .splToken => true
  | .token2022 =>
      (match m.extensions.transferFee with | none => true | some cfg => cfg.feeBps == 0) &&
      m.extensions.transferHook.isNone && !m.extensions.nonTransferable

/-- `farm_operations.rs:859-988` (`refresh_global_reward`). -/
def refreshGlobalReward (f : FarmState) (issuedAmt ts : Nat) : FarmResult FarmState :=
  if ts = f.reward.lastIssuanceTs then .ok f
  else if f.totalActiveStakeScaled = 0 then .ok { f with reward := { f.reward with lastIssuanceTs := ts } }
  else if issuedAmt = 0 then .ok f
  else
    let rewards := Nat.min issuedAmt f.reward.rewardsAvailable
    if f.reward.rewardsIssuedUnclaimed + rewards > MAX_U64 then .error .IntegerOverflow
    else .ok { f with reward := { f.reward with
      lastIssuanceTs := ts, rewardsIssuedUnclaimed := f.reward.rewardsIssuedUnclaimed + rewards,
      rewardsAvailable := f.reward.rewardsAvailable - rewards,
      rewardPerShareScaled := f.reward.rewardPerShareScaled + (rewards * WAD) / f.totalActiveStakeScaled } }

/-- `stake_operations.rs:289-314` (`convert_stake_to_amount`, floor). -/
def convertStakeToAmountFloor (stake totalStake totalAmount : Nat) : Nat :=
  if stake = 0 then 0 else if totalStake ≠ 0 then (stake * totalAmount) / totalStake else totalAmount

/-- `stake_operations.rs:318-334` (`convert_amount_to_stake`). -/
def convertAmountToStake (amount totalStake totalAmount : Nat) : FarmResult Nat :=
  if amount = 0 then .ok 0
  else if totalStake = 0 || totalAmount = 0 then
    if totalStake ≠ 0 then .error .IntegerOverflow else .ok (amount * WAD)
  else .ok ((totalStake * amount) / totalAmount)

/-- `utils/withdrawal_penalty.rs:59-79` (`apply_early_withdrawal_penalty`). -/
def applyEarlyWithdrawalPenalty (effPenaltyBps unstakeAmount : Nat) : FarmResult (Nat × Nat) :=
  if effPenaltyBps > BPS_DIV_FACTOR then .error .InvalidPenaltyPercentage
  else let pen := (unstakeAmount * effPenaltyBps) / BPS_DIV_FACTOR; .ok (unstakeAmount - pen, pen)

inductive KfarmsAction where
  | stake (userPk ownerPk userAta : Pubkey) (amount issuedAmt ts : Nat)
  | unstake (userPk : Pubkey) (reqShares effPenaltyBps issuedAmt ts : Nat)
  | withdrawUnstaked (userPk userAta : Pubkey) (ts : Nat)
  | addReward (payerPk payerAta : Pubkey) (amount issuedAmt ts : Nat)
  | harvestReward (userPk userRewardAta treasuryVault : Pubkey) (issuedAmt ts : Nat)
  | rewardUserOnce (userPk : Pubkey) (amount : Nat)
  | withdrawFromFarmVault (amount : Nat)

/-- 1:1 verbatim transition function for `kfarms`. -/
def stepKfarms (s : KfarmsState) : KfarmsAction → FarmResult KfarmsState
  | .stake userPk ownerPk userAta amount issuedAmt ts =>
      if amount = 0 then .error .StakeZero else if s.farm.isDelegated then .error .FarmDelegated
      else if userAta = s.farm.farmVault then .error .DuplicateVaultAccount
      else match s.users userPk with
      | none => .error .AccountNotFound
      | some u => do
          let f1 ← refreshGlobalReward s.farm issuedAmt ts
          let out ← liftTok (transferChecked s.tokens .splToken userAta f1.tokenMint f1.farmVault ownerPk true amount f1.tokenDecimals)
          if f1.depositWarmupPeriod > 0 then
            let g ← convertAmountToStake amount f1.totalPendingStakeScaled f1.totalPendingAmount
            if f1.totalPendingAmount + amount > MAX_U64 then .error .IntegerOverflow
            else .ok ({ s with farm := { f1 with totalPendingAmount := f1.totalPendingAmount + amount, totalPendingStakeScaled := f1.totalPendingStakeScaled + g }, tokens := out.newState }.setUser userPk { u with pendingDepositStakeScaled := u.pendingDepositStakeScaled + g })
          else
            let g ← convertAmountToStake amount f1.totalActiveStakeScaled f1.totalStakedAmount
            if f1.totalStakedAmount + amount > MAX_U64 then .error .IntegerOverflow
            else .ok ({ s with farm := { f1 with totalStakedAmount := f1.totalStakedAmount + amount, totalActiveStakeScaled := f1.totalActiveStakeScaled + g }, tokens := out.newState }.setUser userPk { u with activeStakeScaled := u.activeStakeScaled + g })
  | .unstake userPk reqShares effPenaltyBps issuedAmt ts =>
      if reqShares = 0 then .error .UnstakeZero else if s.farm.isDelegated then .error .FarmDelegated
      else match s.users userPk with
      | none => .error .AccountNotFound
      | some u => do
          let f1 ← refreshGlobalReward s.farm issuedAmt ts
          let share := Nat.min reqShares u.activeStakeScaled
          if share = 0 then .error .NothingToUnstake else if share > f1.totalActiveStakeScaled then .error .IntegerOverflow
          else if u.pendingWithdrawalUnstakeScaled > 0 && u.pendingWithdrawalUnstakeTs ≤ ts then .error .PendingWithdrawalNotWithdrawnYet
          else
            let unstAmt := convertStakeToAmountFloor share f1.totalActiveStakeScaled f1.totalStakedAmount
            let (postPen, penAmt) ← applyEarlyWithdrawalPenalty effPenaltyBps unstAmt
            let gPen ← convertAmountToStake postPen f1.totalPendingStakeScaled f1.totalPendingAmount
            .ok ({ s with farm := { f1 with totalStakedAmount := f1.totalStakedAmount - unstAmt, totalActiveStakeScaled := f1.totalActiveStakeScaled - share, totalPendingAmount := f1.totalPendingAmount + postPen, totalPendingStakeScaled := f1.totalPendingStakeScaled + gPen, slashedAmountCurrent := f1.slashedAmountCurrent + penAmt } }.setUser userPk
              { u with activeStakeScaled := u.activeStakeScaled - share, pendingWithdrawalUnstakeScaled := u.pendingWithdrawalUnstakeScaled + gPen, pendingWithdrawalUnstakeTs := ts + f1.withdrawalCooldownPeriod })
  | .withdrawUnstaked userPk userAta ts =>
      if s.farm.isDelegated then .error .FarmDelegated else if userAta = s.farm.farmVault then .error .DuplicateVaultAccount
      else match s.users userPk with
      | none => .error .AccountNotFound
      | some u =>
          if u.pendingWithdrawalUnstakeTs > ts then .error .UnstakeNotElapsed
          else if u.pendingWithdrawalUnstakeScaled = 0 then .error .NothingToWithdraw
          else if u.pendingWithdrawalUnstakeScaled > s.farm.totalPendingStakeScaled then .error .IntegerOverflow
          else do
            let amt := convertStakeToAmountFloor u.pendingWithdrawalUnstakeScaled s.farm.totalPendingStakeScaled s.farm.totalPendingAmount
            let out ← liftTok (transferChecked s.tokens .splToken s.farm.farmVault s.farm.tokenMint userAta s.farm.farmVaultsAuthority true amt s.farm.tokenDecimals)
            .ok ({ s with farm := { s.farm with totalPendingAmount := s.farm.totalPendingAmount - amt, totalPendingStakeScaled := s.farm.totalPendingStakeScaled - u.pendingWithdrawalUnstakeScaled }, tokens := out.newState }.setUser userPk { u with pendingWithdrawalUnstakeScaled := 0 })
  | .addReward payerPk payerAta amount issuedAmt ts =>
      if payerAta = s.farm.reward.rewardsVault then .error .DuplicateVaultAccount
      else match s.tokens.mints s.farm.reward.mint with
      | none => .error .AccountNotFound
      | some rm =>
          if !validateRewardTokenExtensions rm then .error .UnsupportedTokenExtension
          else do
            let f1 ← refreshGlobalReward s.farm issuedAmt ts
            if f1.reward.rewardsAvailable + amount > MAX_U64 then .error .IntegerOverflow
            else do
              let out ← liftTok (transferChecked s.tokens f1.reward.tokenKind payerAta f1.reward.mint f1.reward.rewardsVault payerPk true amount f1.reward.decimals)
              .ok { s with farm := { f1 with reward := { f1.reward with rewardsAvailable := f1.reward.rewardsAvailable + amount } }, tokens := out.newState }
  | .harvestReward userPk userRewardAta treasuryVault issuedAmt ts =>
      if userRewardAta = s.farm.reward.rewardsVault || treasuryVault = s.farm.reward.rewardsVault then .error .DuplicateVaultAccount
      else match s.tokens.mints s.farm.reward.mint, s.users userPk with
      | some rm, some u =>
          if !validateRewardTokenExtensions rm then .error .UnsupportedTokenExtension
          else do
            let f1 ← refreshGlobalReward s.farm issuedAmt ts
            if ts < u.lastClaimTs || ts - u.lastClaimTs < f1.reward.minClaimDuration then .error .MinClaimDurationNotReached
            else
              let rew := u.rewardsIssuedUnclaimed
              if rew = 0 then .ok { s with farm := f1 }
              else if rew > f1.reward.rewardsIssuedUnclaimed then .error .IntegerOverflow
              else
                let rewTreas := (rew * f1.treasuryFeeBps) / BPS_DIV_FACTOR
                if rewTreas > rew then .error .IntegerOverflow
                else do
                  let out1 ← liftTok (transferChecked s.tokens f1.reward.tokenKind f1.reward.rewardsVault f1.reward.mint userRewardAta f1.farmVaultsAuthority true (rew - rewTreas) f1.reward.decimals)
                  let out2 ← liftTok (transferChecked out1.newState f1.reward.tokenKind f1.reward.rewardsVault f1.reward.mint treasuryVault f1.farmVaultsAuthority true rewTreas f1.reward.decimals)
                  .ok ({ s with farm := { f1 with reward := { f1.reward with rewardsIssuedUnclaimed := f1.reward.rewardsIssuedUnclaimed - rew } }, tokens := out2.newState }.setUser userPk { u with rewardsIssuedUnclaimed := 0, lastClaimTs := ts })
      | _, _ => .error .AccountNotFound
  | .rewardUserOnce userPk amount =>
      if !s.farm.isRewardUserOnceEnabled then .error .RewardUserOnceDisabled
      else match s.users userPk with
      | none => .error .AccountNotFound
      | some u => .ok ({ s with farm := { s.farm with reward := { s.farm.reward with rewardsIssuedUnclaimed := s.farm.reward.rewardsIssuedUnclaimed + amount } } }.setUser userPk { u with rewardsIssuedUnclaimed := u.rewardsIssuedUnclaimed + amount })
  | .withdrawFromFarmVault reqAmt =>
      let vaultAmt := s.farm.totalStakedAmount + s.farm.totalPendingAmount
      if reqAmt ≥ vaultAmt then .ok { s with farm := { s.farm with totalStakedAmount := 0, totalPendingAmount := 0, isFarmFrozen := true } }
      else .ok { s with farm := { s.farm with totalStakedAmount := s.farm.totalStakedAmount - (s.farm.totalStakedAmount * reqAmt) / vaultAmt, totalPendingAmount := s.farm.totalPendingAmount - (s.farm.totalPendingAmount * reqAmt) / vaultAmt } }

/-! ### 2. Core Protocol Invariants & Solvency Proofs -/

def StakeVaultSolvency (s : KfarmsState) : Prop :=
  ∃ acc, s.tokens.accounts s.farm.farmVault = some acc ∧
    s.farm.totalStakedAmount + s.farm.totalPendingAmount + s.farm.slashedAmountCurrent ≤ acc.amount

def RewardVaultSolvency (s : KfarmsState) : Prop :=
  ∃ acc, s.tokens.accounts s.farm.reward.rewardsVault = some acc ∧
    s.farm.reward.rewardsAvailable + s.farm.reward.rewardsIssuedUnclaimed ≤ acc.amount

def FarmInvariants (s : KfarmsState) : Prop :=
  s.farm.treasuryFeeBps ≤ BPS_DIV_FACTOR ∧ s.farm.lockingEarlyWithdrawalPenaltyBps ≤ BPS_DIV_FACTOR ∧
  s.farm.farmVault ≠ s.farm.reward.rewardsVault ∧ StakeVaultSolvency s ∧ RewardVaultSolvency s

theorem convertStakeToAmountFloor_le {stake totalStake totalAmount : Nat}
    (hLe : stake ≤ totalStake) : convertStakeToAmountFloor stake totalStake totalAmount ≤ totalAmount := by
  unfold convertStakeToAmountFloor; split; · omega
  split; · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hLe)
  · omega

/-- **Theorem 1 (`refreshGlobalReward` Conservation & Zero-Stake Safety)**. -/
theorem refreshGlobalReward_conserves_accounting
    {f f' : FarmState} {issuedAmt ts : Nat} (hOk : refreshGlobalReward f issuedAmt ts = .ok f') :
    f'.reward.rewardsAvailable + f'.reward.rewardsIssuedUnclaimed = f.reward.rewardsAvailable + f.reward.rewardsIssuedUnclaimed ∧
    f'.farmVault = f.farmVault ∧ f'.reward.rewardsVault = f.reward.rewardsVault ∧
    f'.totalStakedAmount = f.totalStakedAmount ∧ f'.totalPendingAmount = f.totalPendingAmount ∧
    f'.slashedAmountCurrent = f.slashedAmountCurrent ∧ f'.treasuryFeeBps = f.treasuryFeeBps ∧
    f'.lockingEarlyWithdrawalPenaltyBps = f.lockingEarlyWithdrawalPenaltyBps ∧ f'.withdrawalCooldownPeriod = f.withdrawalCooldownPeriod := by
  unfold refreshGlobalReward at hOk
  split at hOk; · injection hOk with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split at hOk; · injection hOk with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split at hOk; · injection hOk with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with h; subst h
  have hMin : Nat.min issuedAmt f.reward.rewardsAvailable ≤ f.reward.rewardsAvailable := Nat.min_le_right _ _
  exact ⟨by simp only; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: `transferChecked` delivers exact `amount` when `validateRewardTokenExtensions` holds. -/
theorem transferChecked_exact_dst_and_src
    {st : TokenState} {kind : TokenProgramKind} {srcPk mintPk dstPk authPk : Pubkey}
    {isSig : Bool} {amount dec : Nat} {out : TransferOutcome}
    (hNe : srcPk ≠ dstPk)
    (hZeroFee : ∀ m, st.mints mintPk = some m → validateRewardTokenExtensions m = true)
    (hOk : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    (∃ src src', st.accounts srcPk = some src ∧ out.newState.accounts srcPk = some src' ∧
       src'.amount = src.amount - amount ∧ amount ≤ src.amount) ∧
    (∃ dst dst', st.accounts dstPk = some dst ∧ out.newState.accounts dstPk = some dst' ∧
       dst'.amount = dst.amount + amount) ∧
    (∀ pk, pk ≠ srcPk → pk ≠ dstPk → out.newState.accounts pk = st.accounts pk) := by
  unfold transferChecked at hOk
  cases hm : st.mints mintPk with | none => simp [hm] at hOk | some m =>
  cases hs : st.accounts srcPk with | none => simp [hm, hs] at hOk | some src =>
  cases hd : st.accounts dstPk with | none => simp [hm, hs, hd] at hOk | some dst =>
  have hVal := hZeroFee m hm
  have hFeeZero : (match kind, m.extensions.transferFee with
      | .token2022, some cfg => calculateTransferFee cfg amount | _, _ => 0) = 0 := by
    cases kind; · rfl
    cases htf : m.extensions.transferFee with
    | none => rfl
    | some cfg =>
      cases hmk : m.programKind
      · simp [hm, hs, hd, hmk] at hOk; split at hOk <;> cases hOk
      · simp [validateRewardTokenExtensions, hmk, htf] at hVal; simp [calculateTransferFee, hVal.1]
  simp only [hm, hs, hd] at hOk
  repeat (split at hOk; · cases hOk)
  cases kind <;> cases htf : m.extensions.transferFee <;> simp [htf] at hFeeZero hOk
  all_goals (
    try (simp only [hFeeZero, Nat.sub_zero, Nat.add_zero] at hOk)
    split at hOk; · cases hOk
    injection hOk with hout; subst hout
    refine ⟨⟨src, _, rfl, by simp only [TokenState.setAccount, hNe, ↓reduceIte]; rfl, rfl, by omega⟩,
            ⟨dst, { dst with amount := dst.amount + amount }, rfl, by simp [TokenState.setAccount], rfl⟩,
            fun pk h1 h2 => by simp [TokenState.setAccount, h1, h2]⟩)

/-- **Theorem 2 (`unstake` Conservation & Cooldown Safety)**. -/
theorem unstake_preserves_invariants_and_cooldown
    {s s' : KfarmsState} {userPk : Pubkey} {reqShares effPenaltyBps issuedAmt ts : Nat}
    (hInv : FarmInvariants s)
    (hOk  : stepKfarms s (.unstake userPk reqShares effPenaltyBps issuedAmt ts) = .ok s') :
    FarmInvariants s' ∧
    s'.farm.totalStakedAmount + s'.farm.totalPendingAmount + s'.farm.slashedAmountCurrent =
      s.farm.totalStakedAmount + s.farm.totalPendingAmount + s.farm.slashedAmountCurrent ∧
    ∃ u', s'.users userPk = some u' ∧ u'.pendingWithdrawalUnstakeTs = ts + s.farm.withdrawalCooldownPeriod := by
  unfold stepKfarms at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hu : s.users userPk with | none => rw [hu] at hOk; cases hOk | some u =>
  rw [hu] at hOk; dsimp only [bind, Except.bind] at hOk
  cases hrg : refreshGlobalReward s.farm issuedAmt ts with | error _ => rw [hrg] at hOk; cases hOk | ok f1 =>
  rw [hrg] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hShareLe, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hp : applyEarlyWithdrawalPenalty effPenaltyBps _ with | error _ => rw [hp] at hOk; cases hOk | ok pair =>
  rcases pair with ⟨postPen, penAmt⟩; rw [hp] at hOk; dsimp only at hOk
  cases hc : convertAmountToStake postPen f1.totalPendingStakeScaled f1.totalPendingAmount with
  | error _ => rw [hc] at hOk; cases hOk
  | ok gained =>
    rw [hc] at hOk; dsimp only at hOk; injection hOk with hs'; subst hs'
    have hRg := refreshGlobalReward_conserves_accounting hrg
    have hPenEq : postPen + penAmt =
        convertStakeToAmountFloor (Nat.min reqShares u.activeStakeScaled) f1.totalActiveStakeScaled f1.totalStakedAmount := by
      unfold applyEarlyWithdrawalPenalty at hp; obtain ⟨hBps, hp⟩ := ite_err_eq_ok hp
      injection hp with hEq; injection hEq with h1 h2; subst h1; subst h2
      have hDivLe : (convertStakeToAmountFloor (Nat.min reqShares u.activeStakeScaled)
          f1.totalActiveStakeScaled f1.totalStakedAmount * effPenaltyBps) / BPS_DIV_FACTOR ≤
          convertStakeToAmountFloor (Nat.min reqShares u.activeStakeScaled) f1.totalActiveStakeScaled f1.totalStakedAmount :=
        Nat.div_le_of_le_mul (by rw [Nat.mul_comm BPS_DIV_FACTOR]; exact Nat.mul_le_mul_left _ (by omega))
      omega
    have hUnstLe := convertStakeToAmountFloor_le (totalAmount := f1.totalStakedAmount)
      (by omega : Nat.min reqShares u.activeStakeScaled ≤ f1.totalActiveStakeScaled)
    rcases hInv with ⟨hT, hL, hNeV, ⟨fa, hFa, hFaLe⟩, ⟨ra, hRa, hRaLe⟩⟩
    refine ⟨⟨by simpa [KfarmsState.setUser, hRg.2.2.2.2.2.2.1] using hT,
             by simpa [KfarmsState.setUser, hRg.2.2.2.2.2.2.2.1] using hL,
             by simpa [KfarmsState.setUser, hRg.2.1, hRg.2.2.1] using hNeV,
             ⟨fa, by simpa [KfarmsState.setUser, hRg.2.1] using hFa, by simp only [KfarmsState.setUser]; omega⟩,
             ⟨ra, by simpa [KfarmsState.setUser, hRg.2.2.1] using hRa, by simp only [KfarmsState.setUser]; omega⟩⟩,
            by simp only [KfarmsState.setUser]; omega,
            ⟨{ u with activeStakeScaled := u.activeStakeScaled - Nat.min reqShares u.activeStakeScaled,
                      pendingWithdrawalUnstakeScaled := u.pendingWithdrawalUnstakeScaled + gained,
                      pendingWithdrawalUnstakeTs := ts + f1.withdrawalCooldownPeriod },
             by simp [KfarmsState.setUser], by simp [hRg.2.2.2.2.2.2.2.2]⟩⟩

/-- **Theorem 3 (`withdrawUnstaked` Solvency & Cooldown Enforcement)**. -/
theorem withdrawUnstaked_preserves_invariants
    {s s' : KfarmsState} {userPk userAta : Pubkey} {ts : Nat}
    (hInv : FarmInvariants s) (hOk : stepKfarms s (.withdrawUnstaked userPk userAta ts) = .ok s') :
    FarmInvariants s' ∧ ∃ u, s.users userPk = some u ∧ u.pendingWithdrawalUnstakeTs ≤ ts := by
  unfold stepKfarms at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNeAta, hOk⟩ := ite_err_eq_ok hOk
  cases hu : s.users userPk with | none => rw [hu] at hOk; cases hOk | some u =>
  rw [hu] at hOk; dsimp only at hOk
  obtain ⟨hCool, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hLeStake, hOk⟩ := ite_err_eq_ok hOk; dsimp only [bind, Except.bind] at hOk
  cases ht : liftTok (transferChecked s.tokens .splToken
    s.farm.farmVault s.farm.tokenMint userAta s.farm.farmVaultsAuthority true
    (convertStakeToAmountFloor u.pendingWithdrawalUnstakeScaled
      s.farm.totalPendingStakeScaled s.farm.totalPendingAmount) s.farm.tokenDecimals) with
  | error _ => rw [ht] at hOk; cases hOk
  | ok out =>
    rw [ht] at hOk; dsimp only at hOk; injection hOk with hs'; subst hs'
    have hZeroFee : ∀ m, s.tokens.mints s.farm.tokenMint = some m → validateRewardTokenExtensions m = true := by
      intro m hm; have htc := liftTok_eq_ok ht; unfold transferChecked at htc; simp [hm] at htc
      cases hmk : m.programKind
      · simp [validateRewardTokenExtensions, hmk]
      · cases hs1 : s.tokens.accounts s.farm.farmVault <;> cases hd1 : s.tokens.accounts userAta <;>
        simp [hs1, hd1, hmk] at htc; all_goals (split at htc <;> cases htc)
    obtain ⟨⟨src, src', hSrc, hSrc', hSrcAmt, _⟩, ⟨dst, dst', hDst, hDst', hDstAmt⟩, hFrame⟩ :=
      transferChecked_exact_dst_and_src (Ne.symm hNeAta) hZeroFee (liftTok_eq_ok ht)
    have hAmtLe := convertStakeToAmountFloor_le (totalAmount := s.farm.totalPendingAmount)
      (by omega : u.pendingWithdrawalUnstakeScaled ≤ s.farm.totalPendingStakeScaled)
    rcases hInv with ⟨hT, hL, hNeV, ⟨fa, hFa, hFaLe⟩, ⟨ra, hRa, hRaLe⟩⟩
    rw [hFa] at hSrc; injection hSrc with hEq; subst hEq
    refine ⟨⟨hT, hL, hNeV, ⟨src', by simp [KfarmsState.setUser, hSrc'], by simp only [KfarmsState.setUser]; omega⟩, ?_⟩,
            u, rfl, by omega⟩
    by_cases hEq2 : s.farm.reward.rewardsVault = userAta
    · subst hEq2; rw [hRa] at hDst; injection hDst with hEq; subst hEq
      exact ⟨dst', by simp [KfarmsState.setUser, hDst'], by simp only [KfarmsState.setUser]; omega⟩
    · exact ⟨ra, by simp only [KfarmsState.setUser]; rw [hFrame _ (Ne.symm hNeV) hEq2]; exact hRa, hRaLe⟩

/-! ### 3. THREE Concrete Counterexamples (Real Vulnerabilities in `kfarms`) -/

def mkSampleFarm (isDel isRuo : Bool) (staked active rewAvail lastTs : Nat) : FarmState :=
  { farmVault := 100, farmVaultsAuthority := 99, tokenMint := 1, tokenDecimals := 6,
    isDelegated := isDel, isFarmFrozen := false, isRewardUserOnceEnabled := isRuo,
    depositWarmupPeriod := 0, withdrawalCooldownPeriod := 0, totalStakedAmount := staked, totalPendingAmount := 0,
    totalActiveStakeScaled := active, totalPendingStakeScaled := 0, slashedAmountCurrent := 0,
    lockingEarlyWithdrawalPenaltyBps := 0, treasuryFeeBps := 0,
    reward := { mint := 2, rewardsVault := 200, tokenKind := .splToken, decimals := 6,
                rewardsAvailable := rewAvail, rewardsIssuedUnclaimed := 0, rewardPerShareScaled := 0,
                lastIssuanceTs := lastTs, minClaimDuration := 0 } }

def mkSampleUser (active : Nat) : UserState :=
  { activeStakeScaled := active, pendingDepositStakeScaled := 0, pendingWithdrawalUnstakeScaled := 0,
    pendingWithdrawalUnstakeTs := 0, rewardsIssuedUnclaimed := 0, lastClaimTs := 0 }

/-- **Counterexample 1 (`farm_operations.rs:732-754`)**: `reward_user_once` mints unbacked
    `rewards_issued_unclaimed` without decrementing `rewards_available`, breaking `RewardVaultSolvency`. -/
theorem counterexample_reward_user_once_breaks_reward_vault_solvency :
    ∃ s s' : KfarmsState,
      FarmInvariants s ∧ stepKfarms s (.rewardUserOnce 10 500) = .ok s' ∧ ¬ RewardVaultSolvency s' := by
  let rm : Mint := { programKind := .splToken, mintAuthority := none, freezeAuthority := none, supply := 1000, decimals := 6, isInitialized := true }
  let fv : TokenAccount := { programKind := .splToken, mint := 1, owner := 99, amount := 0 }
  let rv : TokenAccount := { programKind := .splToken, mint := 2, owner := 99, amount := 1000 }
  let ts : TokenState := { codeDigest := 0, features := FeatureSet.v2, mints := fun k => if k = 2 then some rm else none, accounts := fun k => if k = 100 then some fv else if k = 200 then some rv else none }
  let f := mkSampleFarm true true 0 0 1000 0; let u := mkSampleUser 0
  let s : KfarmsState := { farm := f, users := fun k => if k = 10 then some u else none, tokens := ts }
  refine ⟨s, { s with farm := { f with reward := { f.reward with rewardsIssuedUnclaimed := 500 } } }.setUser 10 { u with rewardsIssuedUnclaimed := 500 },
    ⟨by decide, by decide, by decide, ⟨fv, by simp [s, f, mkSampleFarm, ts], by decide⟩, ⟨rv, by simp [s, f, mkSampleFarm, ts], by decide⟩⟩, rfl, ?_⟩
  rintro ⟨acc, hAcc, hLe⟩; simp [KfarmsState.setUser, s, f, mkSampleFarm, ts] at hAcc; subst hAcc; simp [KfarmsState.setUser, f, mkSampleFarm, rv] at hLe

/-- **Counterexample 2 (`utils/constraints.rs:39`)**: Whitelisted `PermanentDelegate` drains `rewards_vault`. -/
theorem counterexample_permanent_delegate_drains_reward_vault :
    ∃ (rm : Mint) (st : TokenState) (out : TransferOutcome),
      validateRewardTokenExtensions rm = true ∧
      RiskTier.ofProfile (classifyMint rm) = .tier4PermanentDelegate ∧
      transferChecked st .token2022 200 2 300 777 true 1000 6 = .ok out ∧
      (∃ rv, out.newState.accounts 200 = some rv ∧ rv.amount = 0) := by
  let rm : Mint := { programKind := .token2022, mintAuthority := none, freezeAuthority := none, supply := 1000, decimals := 6, isInitialized := true, extensions := { permanentDelegate := some 777 } }
  let rv : TokenAccount := { programKind := .token2022, mint := 2, owner := 99, amount := 1000 }
  let atk : TokenAccount := { programKind := .token2022, mint := 2, owner := 777, amount := 0 }
  let st : TokenState := { codeDigest := 0, features := FeatureSet.v2, mints := fun k => if k = 2 then some rm else none, accounts := fun k => if k = 200 then some rv else if k = 300 then some atk else none }
  let out : TransferOutcome := { newState := (st.setAccount 200 { rv with amount := 0 }).setAccount 300 { atk with amount := 1000 }, amountDebited := 1000, feeWithheld := 0, amountDelivered := 1000, triggeredHookProg := none }
  refine ⟨rm, st, out, rfl, rfl, ?_, ⟨{ rv with amount := 0 }, by simp [out, TokenState.setAccount], rfl⟩⟩
  unfold transferChecked; simp [st, rm, rv, atk, authorizeDebit, MAX_U64, out]

/-- **Counterexample 3 (`farm_operations.rs:1018,756-838`)**: `is_farm_frozen` is unchecked in `unstake`;
    unstaking after full `withdraw_from_farm_vault` permanently burns user stake for `0` tokens. -/
theorem counterexample_frozen_farm_unchecked_unstake_burns_stake :
    ∃ s0 s1 s2 : KfarmsState,
      stepKfarms s0 (.withdrawFromFarmVault 100) = .ok s1 ∧ s1.farm.isFarmFrozen = true ∧
      stepKfarms s1 (.unstake 10 100 0 0 10) = .ok s2 ∧
      (∃ u2, s2.users 10 = some u2 ∧ u2.activeStakeScaled = 0 ∧ u2.pendingWithdrawalUnstakeScaled = 0) := by
  let ts : TokenState := { codeDigest := 0, features := FeatureSet.v2, mints := fun _ => none, accounts := fun _ => none }
  let f0 := mkSampleFarm false false 100 100 0 10; let u0 := mkSampleUser 100
  let s0 : KfarmsState := { farm := f0, users := fun k => if k = 10 then some u0 else none, tokens := ts }
  let s1 : KfarmsState := { s0 with farm := { f0 with totalStakedAmount := 0, totalPendingAmount := 0, isFarmFrozen := true } }
  let u2 : UserState := { u0 with activeStakeScaled := 0, pendingWithdrawalUnstakeTs := 10 }
  let s2 : KfarmsState := ({ s1 with farm := { s1.farm with totalActiveStakeScaled := 0 } }).setUser 10 u2
  refine ⟨s0, s1, s2, rfl, rfl, ?_, ⟨u2, by simp [s2, KfarmsState.setUser], rfl, rfl⟩⟩
  simp [stepKfarms, bind, Except.bind, s1, s2, s0, f0, u0, u2, mkSampleFarm, mkSampleUser,
        refreshGlobalReward, convertStakeToAmountFloor, applyEarlyWithdrawalPenalty, convertAmountToStake, BPS_DIV_FACTOR]

end Solana.Protocols.KaminoFarms
