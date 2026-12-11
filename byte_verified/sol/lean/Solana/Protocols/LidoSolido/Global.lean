/-
  Solana/Protocols/LidoSolido/Global.lean — Formal Security Verification of Lido Solido (`stSOL`)
  Source: `audits/lido-solido/program/src/`
  NOTE: Workspace `Cargo.toml:17-18` does NOT set `overflow-checks = true` (only `panic = "abort"`),
        though `token.rs` wraps `Lamports`/`StLamports` in checked arithmetic (`ArithmeticError`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.LidoSolido
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples

def LAMPORTS_PER_SOL : Nat := 1_000_000_000
def MINIMUM_STAKE_ACCOUNT_BALANCE : Nat := 1_000_000_000 -- `lib.rs:61` (1 SOL)
def MAXIMUM_UNSTAKE_ACCOUNTS : Nat := 3                   -- `lib.rs:64`
def RENT_EXEMPT_RESERVE_0 : Nat := 890_880
def SPL_TOKEN_PROGRAM_ID : Pubkey := 1001
def TOKEN_2022_PROGRAM_ID : Pubkey := 1002
def RESERVE_VAULT_KEY : Pubkey := 9001
def ATTACKER : Pubkey := 4242
def VICTIM : Pubkey := 7777
def MAINTAINER : Pubkey := 5555

inductive LidoErr where
  | invalidAmount | exchangeRateAlreadyUpToDate | exchangeRateNotUpdatedInThisEpoch
  | calculationFailure | reserveIsNotRentExempt | amountExceedsReserve
  | invalidMaintainer | stakeToInactiveValidator | maxUnstakeAccountsReached
  | validatorBalanceDecreased | invalidStSolAccountOwner | effectiveBalanceUnderflowPanic
  deriving DecidableEq, Repr

abbrev LidoResult (α : Type) := Except LidoErr α

private theorem ite_err_eq_ok {c : Prop} [Decidable c] {e : LidoErr} {x : LidoResult α} {y : α}
    (h : (if c then .error e else x) = .ok y) : ¬ c ∧ x = .ok y := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

/-! ### Core State & Math (`state.rs`, `token.rs`, `logic.rs`) -/

structure ExchangeRate where
  computedInEpoch : Nat
  stSolSupply : Nat
  solBalance : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `state.rs:146-162` — Exact 1:1 `ExchangeRate::exchange_sol` (floor division). -/
def exchangeSol (r : ExchangeRate) (amount : Nat) : Nat :=
  if r.stSolSupply == 0 || r.solBalance == 0 then amount else (amount * r.stSolSupply) / r.solBalance

structure RewardDistribution where
  treasuryFee : Nat
  developerFee : Nat
  stSolAppreciation : Nat
  deriving DecidableEq, Repr, Inhabited

def rdSum (rd : RewardDistribution) : Nat := rd.treasuryFee + rd.developerFee + rd.stSolAppreciation

structure ValidatorEntry where
  stakeSeedsBegin : Nat
  stakeSeedsEnd : Nat
  unstakeSeedsBegin : Nat
  unstakeSeedsEnd : Nat
  stakeAccountsBalance : Nat   -- tracked sum of stake + unstake (`state.rs:589`)
  unstakeAccountsBalance : Nat -- tracked sum of unstake (`state.rs:592`)
  actualStakeLamports : Nat    -- live on-chain lamports in stake account
  actualUnstakeLamports : Nat  -- live on-chain lamports in unstake account
  active : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `state.rs:651-654` — Exact 1:1 `Validator::effective_stake_balance`. Panics if `stake < unstake`! -/
def effectiveStakeBalance (v : ValidatorEntry) : LidoResult Nat :=
  if v.stakeAccountsBalance < v.unstakeAccountsBalance then .error .effectiveBalanceUnderflowPanic
  else .ok (v.stakeAccountsBalance - v.unstakeAccountsBalance)

structure LidoState where
  epoch : Nat
  maintainers : Pubkey → Bool
  stSolMintProgram : Pubkey
  stSolSupply : Nat
  exchangeRate : ExchangeRate
  rewardDist : RewardDistribution
  reserveLamports : Nat
  val : ValidatorEntry
  userSol : Pubkey → Nat
  userStSol : Pubkey → Nat
  userWithdrawnStake : Pubkey → Nat
  paused : Bool

/-! ### State Transformers & Instructions (`processor.rs`, `logic.rs`) -/

def applyDeposit (s : LidoState) (user : Pubkey) (amount : Nat) : LidoState :=
  let stSolAmt := exchangeSol s.exchangeRate amount
  { s with
    reserveLamports := s.reserveLamports + amount, stSolSupply := s.stSolSupply + stSolAmt
    userSol := fun u => if u == user then s.userSol u - amount else s.userSol u
    userStSol := fun u => if u == user then s.userStSol u + stSolAmt else s.userStSol u }

def applyUpdateExchangeRate (s : LidoState) : LidoState :=
  { s with exchangeRate := {
    computedInEpoch := s.epoch
    solBalance := s.val.stakeAccountsBalance + (s.reserveLamports - RENT_EXEMPT_RESERVE_0)
    stSolSupply := s.stSolSupply } }

def applyWithdraw (s : LidoState) (user : Pubkey) (stSolAmt solOut : Nat) : LidoState :=
  { s with
    stSolSupply := s.stSolSupply - stSolAmt
    val := { s.val with stakeAccountsBalance := s.val.stakeAccountsBalance - solOut,
                        actualStakeLamports := s.val.actualStakeLamports - solOut }
    userStSol := fun u => if u == user then s.userStSol u - stSolAmt else s.userStSol u
    userWithdrawnStake := fun u => if u == user then s.userWithdrawnStake u + solOut else s.userWithdrawnStake u }

def applyDonate (s : LidoState) (donor : Pubkey) (amount : Nat) : LidoState :=
  { s with val := { s.val with actualStakeLamports := s.val.actualStakeLamports + amount },
           userSol := fun u => if u == donor then s.userSol u - amount else s.userSol u }

def applyUnstake (s : LidoState) (amount : Nat) : LidoState :=
  { s with val := { s.val with
    stakeSeedsBegin := if s.val.active then s.val.stakeSeedsBegin else s.val.stakeSeedsBegin + 1
    unstakeSeedsEnd := s.val.unstakeSeedsEnd + 1
    unstakeAccountsBalance := s.val.unstakeAccountsBalance + amount
    actualStakeLamports := s.val.actualStakeLamports - amount
    actualUnstakeLamports := s.val.actualUnstakeLamports + amount } }

/-- `processor.rs:140-187` — `process_deposit` (NO `check_exchange_rate_last_epoch`, NO `stSolAmt > 0` check!). -/
def stepDeposit (s : LidoState) (user : Pubkey) (amount : Nat) : LidoResult LidoState :=
  if amount == 0 then .error .invalidAmount
  else if s.stSolMintProgram != SPL_TOKEN_PROGRAM_ID then .error .invalidStSolAccountOwner
  else if s.userSol user < amount then .error .invalidAmount
  else .ok (applyDeposit s user amount)

/-- `processor.rs:517-542` — `process_update_exchange_rate` (permissionless, once per epoch). -/
def stepUpdateExchangeRate (s : LidoState) : LidoResult LidoState :=
  if s.exchangeRate.computedInEpoch >= s.epoch then .error .exchangeRateAlreadyUpToDate
  else if s.reserveLamports < RENT_EXEMPT_RESERVE_0 then .error .reserveIsNotRentExempt
  else .ok (applyUpdateExchangeRate s)

/-- `processor.rs:827-959` — `process_withdraw` (permissionless).
    Checks `remaining_balance` vs live `actualStakeLamports`, then subtracts `solOut` from tracked
    `stakeAccountsBalance` WITHOUT verifying `stakeAccountsBalance - solOut >= unstakeAccountsBalance`! -/
def stepWithdraw (s : LidoState) (user : Pubkey) (stSolAmt : Nat) : LidoResult LidoState :=
  if s.exchangeRate.computedInEpoch < s.epoch then .error .exchangeRateNotUpdatedInThisEpoch
  else if s.stSolMintProgram != SPL_TOKEN_PROGRAM_ID then .error .invalidStSolAccountOwner
  else if s.val.stakeAccountsBalance < s.val.unstakeAccountsBalance then .error .effectiveBalanceUnderflowPanic
  else if s.exchangeRate.stSolSupply == 0 then .error .invalidAmount
  else if s.userStSol user < stSolAmt then .error .invalidAmount
  else if s.stSolSupply < stSolAmt then .error .invalidAmount
  else
    let solOut := (stSolAmt * s.exchangeRate.solBalance) / s.exchangeRate.stSolSupply
    let srcBal := s.val.actualStakeLamports
    if solOut > srcBal / 10 + 10 * LAMPORTS_PER_SOL then .error .invalidAmount
    else if srcBal < solOut then .error .calculationFailure
    else if srcBal - solOut < MINIMUM_STAKE_ACCOUNT_BALANCE then .error .invalidAmount
    else if s.val.stakeAccountsBalance < solOut then .error .calculationFailure
    else .ok (applyWithdraw s user stSolAmt solOut)

/-- `processor.rs:189-400` — `process_stake_deposit` (maintainer-only). -/
def stepStakeDeposit (s : LidoState) (caller : Pubkey) (amount : Nat) : LidoResult LidoState :=
  if !s.maintainers caller then .error .invalidMaintainer
  else if amount < MINIMUM_STAKE_ACCOUNT_BALANCE then .error .invalidAmount
  else if s.reserveLamports < RENT_EXEMPT_RESERVE_0 then .error .reserveIsNotRentExempt
  else if amount > s.reserveLamports - RENT_EXEMPT_RESERVE_0 then .error .amountExceedsReserve
  else if !s.val.active then .error .stakeToInactiveValidator
  else if s.val.stakeAccountsBalance < s.val.unstakeAccountsBalance then .error .effectiveBalanceUnderflowPanic
  else .ok { s with
    reserveLamports := s.reserveLamports - amount
    val := { s.val with stakeAccountsBalance := s.val.stakeAccountsBalance + amount,
                        actualStakeLamports := s.val.actualStakeLamports + amount,
                        stakeSeedsEnd := s.val.stakeSeedsEnd + 1 } }

/-- `processor.rs:404-515` — `process_unstake` (maintainer-only).
    Adds `amount` (for inactive validators `amount == actualStakeLamports`) to `unstakeAccountsBalance`
    WITHOUT updating `stakeAccountsBalance` or checking `<= stakeAccountsBalance`! -/
def stepUnstake (s : LidoState) (caller : Pubkey) (amount : Nat) : LidoResult LidoState :=
  if !s.maintainers caller then .error .invalidMaintainer
  else if s.val.unstakeSeedsEnd - s.val.unstakeSeedsBegin >= MAXIMUM_UNSTAKE_ACCOUNTS then .error .maxUnstakeAccountsReached
  else if s.val.actualStakeLamports < amount then .error .calculationFailure
  else if s.val.active && (s.val.actualStakeLamports - amount < MINIMUM_STAKE_ACCOUNT_BALANCE) then .error .invalidAmount
  else if !s.val.active && (amount != s.val.actualStakeLamports) then .error .invalidAmount
  else .ok (applyUnstake s amount)

/-- `processor.rs:654-822` + `logic.rs:322-378` — `process_update_stake_account_balance`. -/
def stepUpdateStakeBalance (s : LidoState) : LidoResult LidoState :=
  if s.val.stakeAccountsBalance < s.val.unstakeAccountsBalance then .error .effectiveBalanceUnderflowPanic
  else
    let eff := s.val.stakeAccountsBalance - s.val.unstakeAccountsBalance
    if s.val.actualStakeLamports < eff then .error .validatorBalanceDecreased
    else if s.val.actualUnstakeLamports < s.val.unstakeAccountsBalance then .error .validatorBalanceDecreased
    else
      let totalObs := s.val.actualStakeLamports + s.val.actualUnstakeLamports
      let rewards := totalObs - s.val.stakeAccountsBalance
      if rewards == 0 then
        .ok { s with val := { s.val with unstakeAccountsBalance := s.val.actualUnstakeLamports, stakeAccountsBalance := totalObs } }
      else if s.exchangeRate.computedInEpoch < s.epoch then .error .exchangeRateNotUpdatedInThisEpoch
      else if rdSum s.rewardDist == 0 then .error .calculationFailure
      else
        let tFee := (rewards * s.rewardDist.treasuryFee) / rdSum s.rewardDist
        let dFee := (rewards * s.rewardDist.developerFee) / rdSum s.rewardDist
        .ok { s with
          stSolSupply := s.stSolSupply + exchangeSol s.exchangeRate tFee + exchangeSol s.exchangeRate dFee
          val := { s.val with unstakeAccountsBalance := s.val.actualUnstakeLamports, stakeAccountsBalance := totalObs } }

def stepDonateToStake (s : LidoState) (donor : Pubkey) (amount : Nat) : LidoResult LidoState :=
  if amount == 0 then .error .invalidAmount
  else if s.userSol donor < amount then .error .invalidAmount
  else .ok (applyDonate s donor amount)

def stepAdvanceEpoch (s : LidoState) : LidoResult LidoState := .ok { s with epoch := s.epoch + 1 }

/-! ### Transition System & First-Principles Ecosystem -/

inductive LidoAction where
  | deposit (user : Pubkey) (amount : Nat) | updateExchangeRate
  | withdraw (user : Pubkey) (stSolAmt : Nat) | stakeDeposit (caller : Pubkey) (amount : Nat)
  | unstake (caller : Pubkey) (amount : Nat) | updateStakeBalance
  | donateToStake (donor : Pubkey) (amount : Nat) | advanceEpoch
  deriving DecidableEq, Repr

def lidoStep (s : LidoState) : LidoAction → LidoResult LidoState
  | .deposit u amt => stepDeposit s u amt | .updateExchangeRate => stepUpdateExchangeRate s
  | .withdraw u amt => stepWithdraw s u amt | .stakeDeposit c amt => stepStakeDeposit s c amt
  | .unstake c amt => stepUnstake s c amt | .updateStakeBalance => stepUpdateStakeBalance s
  | .donateToStake d amt => stepDonateToStake s d amt | .advanceEpoch => stepAdvanceEpoch s

def lidoRuntimeStep (s : LidoState) (a : LidoAction) : RuntimeResult LidoState :=
  match lidoStep s a with | .ok s' => .ok s' | .error _ => .error (.ProgramError 0)

def lidoPermissionless : LidoAction → Prop
  | .deposit _ _ | .updateExchangeRate | .withdraw _ _ | .updateStakeBalance | .donateToStake _ _ => True
  | .stakeDeposit _ _ | .unstake _ _ | .advanceEpoch => False

def LidoInv (s : LidoState) : Prop :=
  s.stSolMintProgram = SPL_TOKEN_PROGRAM_ID ∧ s.reserveLamports ≥ RENT_EXEMPT_RESERVE_0 ∧
  s.val.actualStakeLamports + s.val.actualUnstakeLamports ≥ s.val.stakeAccountsBalance

def lidoInit (s : LidoState) : Prop :=
  LidoInv s ∧ s.val.stakeAccountsBalance ≥ s.val.unstakeAccountsBalance

def lidoEco : DeFiEcosystem LidoState LidoAction := {
  sys := { init := lidoInit, step := lidoRuntimeStep }, isPermissionless := lidoPermissionless
  netValue := fun u s => s.userSol u + s.userWithdrawnStake u
  vaultBal := fun s _ => (s.reserveLamports - RENT_EXEMPT_RESERVE_0) + s.val.actualStakeLamports + s.val.actualUnstakeLamports
  vaultLiabilities := fun s _ => (s.reserveLamports - RENT_EXEMPT_RESERVE_0) + s.val.stakeAccountsBalance
  maturedClaim := fun u _ s =>
    if s.exchangeRate.stSolSupply == 0 then 0 else (s.userStSol u * s.exchangeRate.solBalance) / s.exchangeRate.stSolSupply
  receivedValue := fun u s s' => s'.userWithdrawnStake u - s.userWithdrawnStake u
}

/-! ### Law II (`GlobalVaultSolvency`) & Same-Epoch Rounding — PROVED -/

theorem lidoStep_preserves_inv {s s' : LidoState} {a : LidoAction}
    (hInv : LidoInv s) (hStep : lidoStep s a = .ok s') : LidoInv s' := by
  rcases hInv with ⟨hMint, hRent, hCov⟩
  cases a with
  | deposit u amt =>
    unfold lidoStep stepDeposit at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
    have ⟨_, h3⟩ := ite_err_eq_ok h2; cases h3; exact ⟨hMint, by dsimp [applyDeposit]; omega, hCov⟩
  | updateExchangeRate =>
    unfold lidoStep stepUpdateExchangeRate at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1; cases h2
    exact ⟨hMint, hRent, hCov⟩
  | withdraw u amt =>
    unfold lidoStep stepWithdraw at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
    have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
    have ⟨_, h5⟩ := ite_err_eq_ok h4; have ⟨_, h6⟩ := ite_err_eq_ok h5
    have ⟨_, h7⟩ := ite_err_eq_ok h6; have ⟨h8, h9⟩ := ite_err_eq_ok h7
    have ⟨_, h10⟩ := ite_err_eq_ok h9; have ⟨h11, h12⟩ := ite_err_eq_ok h10; cases h12
    exact ⟨hMint, hRent, by dsimp [applyWithdraw]; omega⟩
  | stakeDeposit c amt =>
    unfold lidoStep stepStakeDeposit at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
    have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨h4, h5⟩ := ite_err_eq_ok h3
    have ⟨_, h6⟩ := ite_err_eq_ok h5; have ⟨_, h7⟩ := ite_err_eq_ok h6; cases h7
    exact ⟨hMint, by dsimp only; omega, by dsimp only; omega⟩
  | unstake c amt =>
    unfold lidoStep stepUnstake at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
    have ⟨h3, h4⟩ := ite_err_eq_ok h2; have ⟨_, h5⟩ := ite_err_eq_ok h4
    have ⟨_, h6⟩ := ite_err_eq_ok h5; cases h6; exact ⟨hMint, hRent, by dsimp [applyUnstake]; omega⟩
  | updateStakeBalance =>
    unfold lidoStep stepUpdateStakeBalance at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2
    by_cases hr : (s.val.actualStakeLamports + s.val.actualUnstakeLamports - s.val.stakeAccountsBalance == 0)
    · simp [hr] at h3; cases h3; exact ⟨hMint, hRent, Nat.le_refl _⟩
    · simp [hr] at h3; have ⟨_, h4⟩ := ite_err_eq_ok h3; have ⟨_, h5⟩ := ite_err_eq_ok h4
      cases h5; exact ⟨hMint, hRent, Nat.le_refl _⟩
  | donateToStake d amt =>
    unfold lidoStep stepDonateToStake at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1; cases h2
    exact ⟨hMint, hRent, by dsimp [applyDonate]; omega⟩
  | advanceEpoch => unfold lidoStep stepAdvanceEpoch at hStep; cases hStep; exact ⟨hMint, hRent, hCov⟩

/-- **Law II (`GlobalVaultSolvency`) — PROVED**: Actual on-chain SOL covers tracked liabilities. -/
theorem lido_law2_global_vault_solvency : GlobalVaultSolvency lidoEco := by
  apply globalVaultSolvency_of_inv lidoEco LidoInv
  · intro s hInit; exact hInit.1
  · intro s a s' hInv hStep
    unfold lidoEco lidoRuntimeStep at hStep
    cases h : lidoStep s a with
    | error _ => simp [h] at hStep
    | ok s'' => simp [h] at hStep; subst hStep; exact lidoStep_preserves_inv hInv h
  · intro s _ ⟨_, _, hCov⟩; simp only [lidoEco]; omega

/-- **Same-Epoch Rounding Soundness (`state.rs:146-180`)**: `floor(floor(x * S / B) * B / S) ≤ x`. -/
theorem lido_same_epoch_roundtrip_safe (r : ExchangeRate) (x : Nat)
    (hS : r.stSolSupply > 0) (hB : r.solBalance > 0) :
    (exchangeSol r x * r.solBalance) / r.stSolSupply ≤ x := by
  have hNe : (r.stSolSupply == 0 || r.solBalance == 0) = false := by
    simp [beq_false_of_ne (Nat.ne_of_gt hS), beq_false_of_ne (Nat.ne_of_gt hB)]
  simp only [exchangeSol, hNe]
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (x * r.stSolSupply) r.solBalance)

/-! ### Vulnerability 1 (HIGH): Law I (`NoRiskFreeExtraction`) REFUTED -/

private def mkSt (ep sup erEp erSup erBal res trk unst actS actU : Nat) (act : Bool)
    (maint : Pubkey → Bool) (uSol uSt uW : Pubkey → Nat) : LidoState :=
  { epoch := ep, maintainers := maint, stSolMintProgram := SPL_TOKEN_PROGRAM_ID, stSolSupply := sup
    exchangeRate := ⟨erEp, erSup, erBal⟩, rewardDist := ⟨0, 0, 100⟩, reserveLamports := res
    val := ⟨0, 1, 0, 1, trk, unst, actS, actU, act⟩, userSol := uSol, userStSol := uSt
    userWithdrawnStake := uW, paused := false }

private def s1Base : LidoState :=
  mkSt 1 1000000000000 1 1000000000000 1000000000000 890880 1100000000000 0 1100000000000 0 true
    (fun _ => false) (fun u => if u == ATTACKER then 100000000000 else 0) (fun _ => 0) (fun _ => 0)

/-- **COUNTEREXAMPLE 1 (`processor.rs:140-187` missing `check_exchange_rate_last_epoch`)**:
    Refutes Law I! In epoch 2, `[Deposit(100 SOL), UpdateExchangeRate, Withdraw(100 stSOL)]`
    extracts `109.090909090 SOL` from `100 SOL` (`+9.090909090 SOL` risk-free). -/
theorem lido_law1_stale_deposit_extraction_refuted : ¬ NoRiskFreeExtraction lidoEco ATTACKER := by
  intro hLaw1
  have hInit0 : lidoEco.sys.init s1Base := ⟨⟨rfl, Nat.le_refl _, Nat.le_refl _⟩, Nat.zero_le _⟩
  let s1 := { s1Base with epoch := 2 }
  have hStep2 : lidoEco.sys.step s1 (.deposit ATTACKER 100000000000) = .ok (applyDeposit s1 ATTACKER 100000000000) := by
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepDeposit, s1, s1Base, mkSt, SPL_TOKEN_PROGRAM_ID, ATTACKER]
  let s2 := applyDeposit s1 ATTACKER 100000000000
  have hStep3 : lidoEco.sys.step s2 .updateExchangeRate = .ok (applyUpdateExchangeRate s2) := by
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepUpdateExchangeRate, s2, applyDeposit, s1, s1Base, mkSt, RENT_EXEMPT_RESERVE_0]
  let s3 := applyUpdateExchangeRate s2
  have hStep4 : lidoEco.sys.step s3 (.withdraw ATTACKER 100000000000) = .ok (applyWithdraw s3 ATTACKER 100000000000 109090909090) := by
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepWithdraw, s3, applyUpdateExchangeRate, s2, applyDeposit,
          exchangeSol, s1, s1Base, mkSt, SPL_TOKEN_PROGRAM_ID, RENT_EXEMPT_RESERVE_0, LAMPORTS_PER_SOL, MINIMUM_STAKE_ACCOUNT_BALANCE, ATTACKER]
  have hPerm : ReachablePermissionless lidoEco s1 (applyWithdraw s3 ATTACKER 100000000000 109090909090) :=
    .step (.step (.step .refl (a := .deposit ATTACKER 100000000000) trivial hStep2)
      (a := .updateExchangeRate) trivial hStep3) (a := .withdraw ATTACKER 100000000000) trivial hStep4
  have hLe := hLaw1 s1 (applyWithdraw s3 ATTACKER 100000000000 109090909090)
    (.step (.init hInit0) (a := .advanceEpoch) rfl) hPerm
  simp [lidoEco, applyWithdraw, s3, applyUpdateExchangeRate, s2, applyDeposit, s1, s1Base, mkSt, ATTACKER] at hLe

/-! ### Vulnerability 2 (CRITICAL): Law III (`VaultLiveness`) REFUTED — Permanent Freeze Panic -/

private def sFreezeBase : LidoState :=
  mkSt 2 100000000000 2 100000000000 100000000000 890880 100000000000 90000000000 10000000000 90000000000 true
    (fun _ => false) (fun u => if u == ATTACKER then 2000000000 else 0)
    (fun u => if u == ATTACKER then 11000000000 else if u == VICTIM then 50000000000 else 0) (fun _ => 0)

/-- **COUNTEREXAMPLE 2 (`processor.rs:892, 918-928` + `state.rs:651-654`)**:
    Refutes Law III! `ATTACKER` donates `2 SOL` and withdraws `10.5 stSOL`, writing
    `stakeAccountsBalance = 89.5 SOL < 90 SOL`, so `effectiveStakeBalance` PANICS on every exit! -/
theorem lido_law3_withdraw_underflow_permanent_freeze_refuted :
    ¬ VaultLiveness lidoEco (fun s => s.paused = false) := by
  intro hLaw3
  have hInit : lidoEco.sys.init sFreezeBase := by
    simp [lidoEco, lidoInit, LidoInv, sFreezeBase, mkSt, RENT_EXEMPT_RESERVE_0]
  let sDon := applyDonate sFreezeBase ATTACKER 2000000000
  have hStep1 : lidoEco.sys.step sFreezeBase (.donateToStake ATTACKER 2000000000) = .ok sDon := by
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepDonateToStake, sDon, sFreezeBase, mkSt, ATTACKER]
  let sFrozen := applyWithdraw sDon ATTACKER 10500000000 10500000000
  have hStep2 : lidoEco.sys.step sDon (.withdraw ATTACKER 10500000000) = .ok sFrozen := by
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepWithdraw, sFrozen, sDon, applyDonate, sFreezeBase, mkSt,
          SPL_TOKEN_PROGRAM_ID, LAMPORTS_PER_SOL, MINIMUM_STAKE_ACCOUNT_BALANCE, ATTACKER]
  have hClaimPos : lidoEco.maturedClaim VICTIM RESERVE_VAULT_KEY sFrozen > 0 := by
    simp [lidoEco, sFrozen, applyWithdraw, sDon, applyDonate, sFreezeBase, mkSt, VICTIM, ATTACKER]
  obtain ⟨a, s', hPerm, hOk, hRec⟩ := hLaw3 sFrozen VICTIM RESERVE_VAULT_KEY (.step (.step (.init hInit) hStep1) hStep2) rfl hClaimPos
  cases a with
  | withdraw u amt =>
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepWithdraw, sFrozen, applyWithdraw, sDon, applyDonate, sFreezeBase, mkSt, SPL_TOKEN_PROGRAM_ID] at hOk
  | deposit u amt =>
    unfold lidoEco lidoRuntimeStep lidoStep at hOk
    cases h : stepDeposit sFrozen u amt with
    | error _ => simp [h] at hOk
    | ok s'' =>
      simp [h] at hOk; subst hOk; unfold stepDeposit at h
      have ⟨_, h1⟩ := ite_err_eq_ok h; have ⟨_, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2; cases h3
      have hZ : lidoEco.receivedValue VICTIM sFrozen (applyDeposit sFrozen u amt) = 0 := by simp [lidoEco, applyDeposit]
      omega
  | updateExchangeRate =>
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepUpdateExchangeRate, sFrozen, applyWithdraw, sDon, applyDonate, sFreezeBase, mkSt] at hOk
  | updateStakeBalance =>
    simp [lidoEco, lidoRuntimeStep, lidoStep, stepUpdateStakeBalance, sFrozen, applyWithdraw, sDon, applyDonate, sFreezeBase, mkSt] at hOk
  | donateToStake d amt =>
    unfold lidoEco lidoRuntimeStep lidoStep at hOk
    cases h : stepDonateToStake sFrozen d amt with
    | error _ => simp [h] at hOk
    | ok s'' =>
      simp [h] at hOk; subst hOk; unfold stepDonateToStake at h
      have ⟨_, h1⟩ := ite_err_eq_ok h; have ⟨_, h2⟩ := ite_err_eq_ok h1; cases h2
      have hZ : lidoEco.receivedValue VICTIM sFrozen (applyDonate sFrozen d amt) = 0 := by simp [lidoEco, applyDonate]
      omega
  | stakeDeposit _ _ | unstake _ _ | advanceEpoch => exact False.elim hPerm

/-- **COUNTEREXAMPLE 2B (`processor.rs:438, 499-511` + `state.rs:651-654`)**:
    Inactive validator with `1 lamport` reward/donation: `process_unstake` panics `effectiveStakeBalance`! -/
theorem lido_inactive_unstake_1lamport_panic_counterexample :
    ∃ s s', lidoInit s ∧ stepUnstake s MAINTAINER 10000000001 = .ok s' ∧
      effectiveStakeBalance s'.val = .error .effectiveBalanceUnderflowPanic := by
  let s := mkSt 2 10000000000 2 10000000000 10000000000 890880 10000000000 0 10000000001 0 false
    (fun c => c == MAINTAINER) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  refine ⟨s, applyUnstake s 10000000001, ?_, ?_, ?_⟩
  · simp [lidoInit, LidoInv, s, mkSt, RENT_EXEMPT_RESERVE_0]
  · simp [stepUnstake, s, mkSt, MAXIMUM_UNSTAKE_ACCOUNTS, MAINTAINER]
  · simp [effectiveStakeBalance, applyUnstake, s, mkSt]

/-- **COUNTEREXAMPLE 3 (`processor.rs:164-174`)**: Dust deposit (`1 lamport`) mints `0 stSOL`. -/
theorem lido_deposit_dust_zero_mint_counterexample :
    ∃ s s', LidoInv s ∧ stepDeposit s ATTACKER 1 = .ok s' ∧
      s'.reserveLamports = s.reserveLamports + 1 ∧ s'.userStSol ATTACKER = s.userStSol ATTACKER := by
  let s := mkSt 2 1000000000000 2 1000000000000 1100000000000 890880 1100000000000 0 1100000000000 0 true
    (fun _ => false) (fun u => if u == ATTACKER then 100000000000 else 0) (fun _ => 0) (fun _ => 0)
  refine ⟨s, applyDeposit s ATTACKER 1, ?_, ?_, rfl, ?_⟩
  · simp [LidoInv, s, mkSt, RENT_EXEMPT_RESERVE_0]
  · simp [stepDeposit, s, mkSt, SPL_TOKEN_PROGRAM_ID, ATTACKER]
  · simp [applyDeposit, exchangeSol, s, mkSt, ATTACKER]

end Solana.Protocols.LidoSolido
