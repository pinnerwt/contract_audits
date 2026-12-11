/-
  Solana/Protocols/SplStake/Shared.lean — Shared Types, Helpers & 1:1 Transition System
  for Solana Foundation Native/BPF Stake Program (`spl-stake` v5.1.0, `Stake11111111111111111111111111111111111111`).

  Translates 1:1 from:
    - `program/src/processor.rs` (`Initialize`, `Authorize`, `SetLockup`, `DelegateStake`,
      `Split`, `Withdraw`, `Deactivate`, `DeactivateDelinquent`, `Merge`, `MoveStake`, `MoveLamports`)
    - `program/src/helpers/merge.rs` (`MergeKind`, `metas_can_merge`, `stake_weighted_credits_observed`)
    - `program/src/helpers/delegate.rs` (`validate_delegated_amount`)
    - `interface/src/state.rs` (`Lockup::is_in_force`, `Authorized::authorize`, `Meta::set_lockup`, `Stake::deactivate`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.SplStake

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-! ### 1. Constants & Core Types (`lib.rs:28-38`, `interface/src/state.rs:200-540`) -/

def LAMPORTS_PER_SOL : Nat := 1_000_000_000
def PSEUDO_RENT_EXEMPT_RESERVE : Nat := 2_282_880
def EPOCH_MAX : Nat := 18446744073709551615

def ERR_INVALID_INSTRUCTION_DATA : Nat := 1
def ERR_INVALID_ARGUMENT         : Nat := 2
def ERR_INVALID_ACCOUNT_DATA     : Nat := 3
def ERR_INSUFFICIENT_FUNDS       : Nat := 4
def ERR_MISSING_SIGNATURE        : Nat := 5
def ERR_LOCKUP_IN_FORCE          : Nat := 101
def ERR_ALREADY_DEACTIVATED      : Nat := 102
def ERR_TOO_SOON_TO_REDELEGATE   : Nat := 103
def ERR_MERGE_TRANSIENT_STAKE    : Nat := 104
def ERR_MERGE_MISMATCH           : Nat := 105
def ERR_CUSTODIAN_MISSING        : Nat := 106
def ERR_VOTE_MISMATCH            : Nat := 107
def ERR_INSUFFICIENT_DELEGATION  : Nat := 108
def ERR_EPOCH_REWARDS_ACTIVE     : Nat := 109

inductive StakeAuthorize where | staker | withdrawer deriving DecidableEq, Repr

structure Lockup where
  unixTimestamp : Nat
  epoch         : Nat
  custodian     : Pubkey
  deriving DecidableEq, Repr, Inhabited

/-- `interface/src/state.rs:376-381`: `Lockup::is_in_force`. -/
def Lockup.isInForce (l : Lockup) (clockEpoch clockTs : Nat) (custodian : Option Pubkey) : Bool :=
  if custodian == some l.custodian then false
  else decide (l.unixTimestamp > clockTs ∨ l.epoch > clockEpoch)

structure Authorized where
  staker     : Pubkey
  withdrawer : Pubkey
  deriving DecidableEq, Repr, Inhabited

/-- Combined `StakeStateV2` + `MergeKind` status (`helpers/merge.rs:13-73`). -/
inductive StakeStatus where
  | uninitialized | initialized | activating | fullyActive | deactivating | inactiveStake
  deriving DecidableEq, Repr, Inhabited

structure StakeAccount where
  status            : StakeStatus
  lamports          : Nat
  delegatedStake    : Nat
  voter             : Pubkey
  creditsObserved   : Nat
  deactivationEpoch : Nat
  authorized        : Authorized
  lockup            : Lockup
  deriving DecidableEq, Repr, Inhabited

structure StakeWorld where
  accounts           : Pubkey → StakeAccount
  wallets            : Pubkey → Nat
  clockEpoch         : Nat
  clockTimestamp     : Nat
  rentReserve        : Nat
  minDelegation      : Nat
  epochRewardsActive : Bool

@[inline] def StakeWorld.setAcc (s : StakeWorld) (pk : Pubkey) (acc : StakeAccount) : StakeWorld :=
  { s with accounts := fun k => if k = pk then acc else s.accounts k }

@[inline] def StakeWorld.setWallet (s : StakeWorld) (pk : Pubkey) (bal : Nat) : StakeWorld :=
  { s with wallets := fun k => if k = pk then bal else s.wallets k }

/-! ### 2. Merge & Credits Helpers (`helpers/merge.rs:75-227`) -/

/-- `helpers/merge.rs:75-90`: `MergeKind::metas_can_merge`. -/
def metasCanMerge (a b : StakeAccount) (clockEpoch clockTs : Nat) : Bool :=
  (a.authorized == b.authorized) &&
  ((a.lockup == b.lockup) ||
   (!a.lockup.isInForce clockEpoch clockTs none && !b.lockup.isInForce clockEpoch clockTs none))

/-- `helpers/merge.rs:206-227`: `stake_weighted_credits_observed` (ceiling division). -/
def stakeWeightedCreditsObserved (s1 c1 s2 c2 : Nat) : Option Nat :=
  if c1 == c2 then some c1
  else
    let totalStake := s1 + s2
    if totalStake == 0 then none
    else some ((c1 * s1 + c2 * s2 + totalStake - 1) / totalStake)

/-- **Theorem (No Reward Inflation via `Merge` / `MoveStake`, `helpers/merge.rs:206-227`)**:
    Ceiling division guarantees `cNew * (s1 + s2) ≥ c1 * s1 + c2 * s2`, so future claimable
    rewards `(voteCredits - creditsObserved) * stake` are strictly non-increasing. -/
theorem stake_weighted_credits_observed_no_reward_inflation
    (s1 c1 s2 c2 cNew : Nat) (hTot : s1 + s2 > 0)
    (hCalc : stakeWeightedCreditsObserved s1 c1 s2 c2 = some cNew) :
    cNew * (s1 + s2) ≥ c1 * s1 + c2 * s2 := by
  unfold stakeWeightedCreditsObserved at hCalc
  by_cases hEq : c1 == c2
  · simp [hEq] at hCalc; subst hCalc
    have hc : c1 = c2 := by simpa using hEq
    subst hc; rw [Nat.mul_add]; exact Nat.le_refl _
  · have hEqF : (c1 == c2) = false := by cases h : (c1 == c2) <;> simp_all
    have hNe : (s1 + s2 == 0) = false := beq_false_of_ne (by omega)
    simp only [hEqF, hNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hCalc
    subst hCalc
    have hMod := Nat.div_add_mod (c1 * s1 + c2 * s2 + (s1 + s2) - 1) (s1 + s2)
    have hLt := Nat.mod_lt (c1 * s1 + c2 * s2 + (s1 + s2) - 1) hTot
    have hMul : (c1 * s1 + c2 * s2 + (s1 + s2) - 1) / (s1 + s2) * (s1 + s2) =
                (s1 + s2) * ((c1 * s1 + c2 * s2 + (s1 + s2) - 1) / (s1 + s2)) := Nat.mul_comm _ _
    omega

/-! ### 3. Exact 1:1 Instruction Transition System (`processor.rs:134-1511`) -/

inductive StakeAction where
  | initStake (pk : Pubkey) (auth : Authorized) (lockup : Lockup)
  | authorize (pk newAuth : Pubkey) (authType : StakeAuthorize) (signers : List Pubkey) (cust : Option Pubkey)
  | setLockup (pk : Pubkey) (newTs newEpoch : Option Nat) (newCust : Option Pubkey) (signers : List Pubkey)
  | delegate (pk voter : Pubkey) (voteCredits : Nat) (signers : List Pubkey)
  | split (src dst : Pubkey) (lamports : Nat) (signers : List Pubkey)
  | withdraw (src dst : Pubkey) (lamports : Nat) (signers : List Pubkey) (cust : Option Pubkey)
  | deactivate (pk : Pubkey) (signers : List Pubkey)
  | deactivateDelinquent (pk voter : Pubkey) (delinquentEligible : Bool)
  | merge (dst src : Pubkey) (signers : List Pubkey)
  | moveStake (src dst : Pubkey) (amount : Nat) (signers : List Pubkey)
  | moveLamports (src dst : Pubkey) (amount : Nat) (signers : List Pubkey)
  deriving Repr

/-- Exact 1:1 step function for `Processor::process` (`processor.rs:1420-1511`). -/
def stepStake (s : StakeWorld) (act : StakeAction) : RuntimeResult StakeWorld :=
  if s.epochRewardsActive then .error (.ProgramError ERR_EPOCH_REWARDS_ACTIVE)
  else match act with
  | .initStake pk auth lockup => -- `do_initialize` (`processor.rs:134-161`)
    let acc := s.accounts pk
    if acc.status != .uninitialized then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else if acc.lamports < s.rentReserve then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
    else
      let newAcc := { acc with status := .initialized, delegatedStake := 0, deactivationEpoch := EPOCH_MAX, authorized := auth, lockup := lockup }
      .ok (s.setAcc pk newAcc)
  | .authorize pk newAuth authType signers cust => -- `do_authorize` (`processor.rs:163-202`, `state.rs:434-473`)
    let acc := s.accounts pk
    if acc.status == .uninitialized then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else match authType with
    | .staker =>
      if !(signers.contains acc.authorized.staker || signers.contains acc.authorized.withdrawer) then
        .error (.ProgramError ERR_MISSING_SIGNATURE)
      else .ok (s.setAcc pk { acc with authorized := { acc.authorized with staker := newAuth } })
    | .withdrawer =>
      if acc.lockup.isInForce s.clockEpoch s.clockTimestamp none then
        match cust with
        | none => .error (.ProgramError ERR_CUSTODIAN_MISSING)
        | some c =>
          if !signers.contains c then .error (.ProgramError ERR_MISSING_SIGNATURE)
          else if acc.lockup.isInForce s.clockEpoch s.clockTimestamp (some c) then .error (.ProgramError ERR_LOCKUP_IN_FORCE)
          else if !signers.contains acc.authorized.withdrawer then .error (.ProgramError ERR_MISSING_SIGNATURE)
          else .ok (s.setAcc pk { acc with authorized := { acc.authorized with withdrawer := newAuth } })
      else if !signers.contains acc.authorized.withdrawer then .error (.ProgramError ERR_MISSING_SIGNATURE)
      else .ok (s.setAcc pk { acc with authorized := { acc.authorized with withdrawer := newAuth } })
  | .setLockup pk newTs newEpoch newCust signers => -- `do_set_lockup` (`processor.rs:204-228`, `state.rs:513-539`)
    let acc := s.accounts pk
    if acc.status == .uninitialized then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else
      let okSig := if acc.lockup.isInForce s.clockEpoch s.clockTimestamp none then signers.contains acc.lockup.custodian
                   else signers.contains acc.authorized.withdrawer
      if !okSig then .error (.ProgramError ERR_MISSING_SIGNATURE)
      else
        let nl : Lockup := { unixTimestamp := newTs.getD acc.lockup.unixTimestamp, epoch := newEpoch.getD acc.lockup.epoch, custodian := newCust.getD acc.lockup.custodian }
        .ok (s.setAcc pk { acc with lockup := nl })
  | .delegate pk voter voteCredits signers => -- `process_delegate` (`processor.rs:384-483`, `delegate.rs:33-45`)
    let acc := s.accounts pk
    if acc.status == .uninitialized then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else if !signers.contains acc.authorized.staker then .error (.ProgramError ERR_MISSING_SIGNATURE)
    else
      let stakeAmount := acc.lamports - s.rentReserve
      if stakeAmount < s.minDelegation then .error (.ProgramError ERR_INSUFFICIENT_DELEGATION)
      else match acc.status with
      | .initialized | .inactiveStake | .activating =>
        let newAcc := { acc with status := .activating, delegatedStake := stakeAmount, voter := voter, creditsObserved := voteCredits, deactivationEpoch := EPOCH_MAX }
        .ok (s.setAcc pk newAcc)
      | .deactivating =>
        if s.clockEpoch == acc.deactivationEpoch && acc.voter == voter then
          if stakeAmount < acc.delegatedStake then .error (.ProgramError ERR_INSUFFICIENT_DELEGATION)
          else .ok (s.setAcc pk { acc with status := .fullyActive, deactivationEpoch := EPOCH_MAX })
        else .error (.ProgramError ERR_TOO_SOON_TO_REDELEGATE)
      | _ => .error (.ProgramError ERR_TOO_SOON_TO_REDELEGATE)
  | .split src dst lamports signers => -- `process_split` (`processor.rs:485-727`)
    if src == dst then .error (.ProgramError ERR_INVALID_ARGUMENT)
    else
      let sAcc := s.accounts src; let dAcc := s.accounts dst
      if dAcc.status != .uninitialized then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
      else if lamports == 0 || lamports > sAcc.lamports then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
      else
        let sigOk := if sAcc.status == .uninitialized then signers.contains src
                     else signers.contains sAcc.authorized.staker
        if !sigOk then .error (.ProgramError ERR_MISSING_SIGNATURE)
        else
          let isAct := sAcc.status == .activating || sAcc.status == .fullyActive || sAcc.status == .deactivating
          if lamports == sAcc.lamports then
            let del := if isAct then sAcc.delegatedStake else 0
            if dAcc.lamports + lamports - del < s.rentReserve then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
            else if isAct && del < s.minDelegation then .error (.ProgramError ERR_INSUFFICIENT_DELEGATION)
            else
              let dstNew := { sAcc with lamports := dAcc.lamports + lamports }
              let srcNew := { sAcc with status := .uninitialized, lamports := 0, delegatedStake := 0 }
              .ok ((s.setAcc dst dstNew).setAcc src srcNew)
          else if !isAct then
            if sAcc.lamports - lamports < s.rentReserve || dAcc.lamports + lamports < s.rentReserve then
              .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
            else
              let dstNew := { sAcc with lamports := dAcc.lamports + lamports }
              let srcNew := { sAcc with lamports := sAcc.lamports - lamports }
              .ok ((s.setAcc dst dstNew).setAcc src srcNew)
          else
            if dAcc.lamports < s.rentReserve then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
            else if lamports > sAcc.delegatedStake then .error (.ProgramError ERR_INSUFFICIENT_DELEGATION)
            else
              let remStake := sAcc.delegatedStake - lamports
              if remStake < s.minDelegation || lamports < s.minDelegation then .error (.ProgramError ERR_INSUFFICIENT_DELEGATION)
              else if sAcc.lamports - lamports - remStake < s.rentReserve then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
              else
                let srcNew := { sAcc with lamports := sAcc.lamports - lamports, delegatedStake := remStake }
                let dstNew := { sAcc with lamports := dAcc.lamports + lamports, delegatedStake := lamports }
                .ok ((s.setAcc src srcNew).setAcc dst dstNew)
  | .withdraw src dst lamports signers cust => -- `process_withdraw` (`processor.rs:729-847`)
    if src == dst then .error (.ProgramError ERR_INVALID_ARGUMENT)
    else
      let acc := s.accounts src; let validCust := cust.filter (fun c => signers.contains c)
      match acc.status with
      | .uninitialized =>
        if !signers.contains src then .error (.ProgramError ERR_MISSING_SIGNATURE)
        else if lamports > acc.lamports then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
        else .ok ((s.setAcc src { acc with lamports := acc.lamports - lamports }).setWallet dst (s.wallets dst + lamports))
      | _ =>
        if !signers.contains acc.authorized.withdrawer then .error (.ProgramError ERR_MISSING_SIGNATURE)
        else if acc.lockup.isInForce s.clockEpoch s.clockTimestamp validCust then .error (.ProgramError ERR_LOCKUP_IN_FORCE)
        else
          let staked := match acc.status with | .initialized | .inactiveStake => 0 | _ => acc.delegatedStake
          let reserve := staked + s.rentReserve
          if lamports == acc.lamports then
            if staked != 0 then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
            else
              let closed := { acc with status := .uninitialized, lamports := 0, delegatedStake := 0 }
              .ok ((s.setAcc src closed).setWallet dst (s.wallets dst + lamports))
          else if lamports + reserve > acc.lamports then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
          else .ok ((s.setAcc src { acc with lamports := acc.lamports - lamports }).setWallet dst (s.wallets dst + lamports))
  | .deactivate pk signers => -- `process_deactivate` (`processor.rs:849-888`)
    let acc := s.accounts pk
    match acc.status with
    | .activating | .fullyActive | .deactivating =>
      if !signers.contains acc.authorized.staker then .error (.ProgramError ERR_MISSING_SIGNATURE)
      else if acc.deactivationEpoch != EPOCH_MAX then .error (.ProgramError ERR_ALREADY_DEACTIVATED)
      else
        let nextSt := if acc.status == .activating then .inactiveStake else .deactivating
        .ok (s.setAcc pk { acc with status := nextSt, deactivationEpoch := s.clockEpoch })
    | .inactiveStake => .error (.ProgramError ERR_ALREADY_DEACTIVATED)
    | _ => .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
  | .deactivateDelinquent pk voter delElig => -- `process_deactivate_delinquent` (`processor.rs:1194-1237`)
    let acc := s.accounts pk
    match acc.status with
    | .activating | .fullyActive | .deactivating =>
      if acc.voter != voter then .error (.ProgramError ERR_VOTE_MISMATCH)
      else if !delElig then .error (.ProgramError ERR_INVALID_ARGUMENT)
      else if acc.deactivationEpoch != EPOCH_MAX then .error (.ProgramError ERR_ALREADY_DEACTIVATED)
      else
        let nextSt := if acc.status == .activating then .inactiveStake else .deactivating
        .ok (s.setAcc pk { acc with status := nextSt, deactivationEpoch := s.clockEpoch })
    | .inactiveStake => .error (.ProgramError ERR_ALREADY_DEACTIVATED)
    | _ => .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
  | .merge dst src signers => -- `process_merge` (`processor.rs:909-979`, `helpers/merge.rs:36-164`)
    if src == dst then .error (.ProgramError ERR_INVALID_ARGUMENT)
    else
      let dAcc := s.accounts dst; let sAcc := s.accounts src
      if dAcc.status == .uninitialized || sAcc.status == .uninitialized then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
      else if dAcc.status == .deactivating || sAcc.status == .deactivating then .error (.ProgramError ERR_MERGE_TRANSIENT_STAKE)
      else if !signers.contains dAcc.authorized.staker then .error (.ProgramError ERR_MISSING_SIGNATURE)
      else if !metasCanMerge dAcc sAcc s.clockEpoch s.clockTimestamp then .error (.ProgramError ERR_MERGE_MISMATCH)
      else
        let closedSrc := { sAcc with status := .uninitialized, lamports := 0, delegatedStake := 0 }
        match dAcc.status, sAcc.status with
        | .initialized, .initialized | .initialized, .inactiveStake | .initialized, .activating
        | .inactiveStake, .initialized | .inactiveStake, .inactiveStake | .inactiveStake, .activating =>
          .ok ((s.setAcc dst { dAcc with lamports := dAcc.lamports + sAcc.lamports }).setAcc src closedSrc)
        | .activating, .initialized | .activating, .inactiveStake =>
          let dstNew := { dAcc with lamports := dAcc.lamports + sAcc.lamports, delegatedStake := dAcc.delegatedStake + sAcc.lamports }
          .ok ((s.setAcc dst dstNew).setAcc src closedSrc)
        | .activating, .activating =>
          if dAcc.voter != sAcc.voter || dAcc.deactivationEpoch != EPOCH_MAX || sAcc.deactivationEpoch != EPOCH_MAX then
            .error (.ProgramError ERR_MERGE_MISMATCH)
          else match stakeWeightedCreditsObserved dAcc.delegatedStake dAcc.creditsObserved sAcc.lamports sAcc.creditsObserved with
          | none => .error (.ProgramError ERR_INVALID_ARGUMENT)
          | some nc =>
            let dstNew := { dAcc with lamports := dAcc.lamports + sAcc.lamports, delegatedStake := dAcc.delegatedStake + sAcc.lamports, creditsObserved := nc }
            .ok ((s.setAcc dst dstNew).setAcc src closedSrc)
        | .fullyActive, .fullyActive =>
          if dAcc.voter != sAcc.voter || dAcc.deactivationEpoch != EPOCH_MAX || sAcc.deactivationEpoch != EPOCH_MAX then
            .error (.ProgramError ERR_MERGE_MISMATCH)
          else match stakeWeightedCreditsObserved dAcc.delegatedStake dAcc.creditsObserved sAcc.delegatedStake sAcc.creditsObserved with
          | none => .error (.ProgramError ERR_INVALID_ARGUMENT)
          | some nc =>
            let dstNew := { dAcc with lamports := dAcc.lamports + sAcc.lamports, delegatedStake := dAcc.delegatedStake + sAcc.delegatedStake, creditsObserved := nc }
            .ok ((s.setAcc dst dstNew).setAcc src closedSrc)
        | _, _ => .error (.ProgramError ERR_MERGE_MISMATCH)
  | .moveStake src dst amount signers => -- `process_move_stake` (`processor.rs:230-291, 1239-1374`)
    if src == dst then .error (.ProgramError ERR_INVALID_INSTRUCTION_DATA)
    else if amount == 0 then .error (.ProgramError ERR_INVALID_ARGUMENT)
    else
      let sAcc := s.accounts src; let dAcc := s.accounts dst
      if sAcc.status != .fullyActive then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
      else if !signers.contains sAcc.authorized.staker then .error (.ProgramError ERR_MISSING_SIGNATURE)
      else if dAcc.status != .fullyActive && dAcc.status != .initialized && dAcc.status != .inactiveStake then
        .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
      else if !metasCanMerge sAcc dAcc s.clockEpoch s.clockTimestamp then .error (.ProgramError ERR_MERGE_MISMATCH)
      else if amount > sAcc.delegatedStake then .error (.ProgramError ERR_INVALID_ARGUMENT)
      else
        let srcFinal := sAcc.delegatedStake - amount
        if srcFinal != 0 && srcFinal < s.minDelegation then .error (.ProgramError ERR_INVALID_ARGUMENT)
        else if amount > sAcc.lamports then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
        else
          let postSrcL := sAcc.lamports - amount; let postDstL := dAcc.lamports + amount
          if postSrcL < s.rentReserve || postDstL < s.rentReserve then .error (.ProgramError ERR_INVALID_ARGUMENT)
          else
            let newSrc := if srcFinal == 0 then { sAcc with status := .initialized, lamports := postSrcL, delegatedStake := 0 }
                          else { sAcc with lamports := postSrcL, delegatedStake := srcFinal }
            if dAcc.status == .fullyActive then
              if sAcc.voter != dAcc.voter then .error (.ProgramError ERR_VOTE_MISMATCH)
              else if dAcc.delegatedStake + amount < s.minDelegation then .error (.ProgramError ERR_INVALID_ARGUMENT)
              else match stakeWeightedCreditsObserved dAcc.delegatedStake dAcc.creditsObserved amount sAcc.creditsObserved with
              | none => .error (.ProgramError ERR_INVALID_ARGUMENT)
              | some nc =>
                let dstNew := { dAcc with lamports := postDstL, delegatedStake := dAcc.delegatedStake + amount, creditsObserved := nc }
                .ok ((s.setAcc dst dstNew).setAcc src newSrc)
            else if amount < s.minDelegation then .error (.ProgramError ERR_INVALID_ARGUMENT)
            else
              let dstNew := { dAcc with status := .fullyActive, lamports := postDstL, delegatedStake := amount, voter := sAcc.voter, creditsObserved := sAcc.creditsObserved, deactivationEpoch := EPOCH_MAX }
              .ok ((s.setAcc dst dstNew).setAcc src newSrc)
  | .moveLamports src dst amount signers => -- `process_move_lamports` (`processor.rs:230-291, 1376-1417`)
    if src == dst then .error (.ProgramError ERR_INVALID_INSTRUCTION_DATA)
    else if amount == 0 then .error (.ProgramError ERR_INVALID_ARGUMENT)
    else
      let sAcc := s.accounts src; let dAcc := s.accounts dst
      if dAcc.status == .uninitialized || dAcc.status == .deactivating then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
      else if sAcc.status != .fullyActive && sAcc.status != .initialized && sAcc.status != .inactiveStake then
        .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
      else if !signers.contains sAcc.authorized.staker then .error (.ProgramError ERR_MISSING_SIGNATURE)
      else if !metasCanMerge sAcc dAcc s.clockEpoch s.clockTimestamp then .error (.ProgramError ERR_MERGE_MISMATCH)
      else
        let freeL := if sAcc.status == .fullyActive then sAcc.lamports - sAcc.delegatedStake - s.rentReserve
                     else sAcc.lamports - s.rentReserve
        if amount > freeL then .error (.ProgramError ERR_INVALID_ARGUMENT)
        else .ok ((s.setAcc src { sAcc with lamports := sAcc.lamports - amount }).setAcc dst
                  { dAcc with lamports := dAcc.lamports + amount })

end Solana.Protocols.SplStake
