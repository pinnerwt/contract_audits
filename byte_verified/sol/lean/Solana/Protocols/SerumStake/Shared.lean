/-
  Solana/Protocols/SerumStake/Shared.lean — 1:1 Verbatim State & Transition Model
  for Serum Staking (`registry` + `lockup`, Anchor 0.4.4, `solana-program 1.6.6`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.SerumStake

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬c ∧ t = .ok v := by
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

@[simp] def U64_MAX : Nat := 18446744073709551615

/-- `registry/src/lib.rs:1116-1125` -/
structure BalanceSandbox where
  spt        : Pubkey := 0
  vault      : Pubkey := 0
  vaultStake : Pubkey := 0
  vaultPw    : Pubkey := 0
  deriving DecidableEq, Repr, Inhabited

/-- `registry/src/lib.rs:1088-1107` -/
structure Member where
  initialized    : Bool           := false
  beneficiary    : Pubkey         := 0
  balances       : BalanceSandbox := {}
  balancesLocked : BalanceSandbox := {}
  rewardsCursor  : Nat            := 0
  lastStakeTs    : Int            := 0
  deriving DecidableEq, Repr, Inhabited

/-- `registry/src/lib.rs:1128-1145` -/
structure PendingWithdrawal where
  initialized : Bool   := false
  member      : Pubkey := 0
  burned      : Bool   := false
  endTs       : Int    := 0
  amount      : Nat    := 0
  locked      : Bool   := false
  deriving DecidableEq, Repr, Inhabited

/-- `registry/src/lib.rs:1199-1203` -/
structure RewardEvent where
  vendor : Pubkey := 0
  ts     : Int    := 0
  deriving DecidableEq, Repr, Inhabited

/-- `registry/src/lib.rs:1206-1220` -/
structure RewardVendor where
  initialized     : Bool   := false
  vault           : Pubkey := 0
  poolTokenSupply : Nat    := 0
  cursor          : Nat    := 0
  startTs         : Int    := 0
  expiryTs        : Int    := 0
  expiryReceiver  : Pubkey := 0
  total           : Nat    := 0
  expired         : Bool   := false
  deriving DecidableEq, Repr, Inhabited

/-- `lockup/src/lib.rs:302-337` -/
structure Vesting where
  initialized    : Bool   := false
  beneficiary    : Pubkey := 0
  vault          : Pubkey := 0
  outstanding    : Nat    := 0
  startBalance   : Nat    := 0
  startTs        : Int    := 0
  endTs          : Int    := 0
  periodCount    : Nat    := 0
  whitelistOwned : Nat    := 0
  deriving DecidableEq, Repr, Inhabited

structure SerumWorld where
  stakeRate          : Nat := 1
  withdrawalTimelock : Int := 10
  poolMintSupply     : Nat := 0
  clock              : Int := 100
  rewardQ            : List RewardEvent            := []
  members            : Pubkey → Member             := fun _ => {}
  pws                : Pubkey → PendingWithdrawal  := fun _ => {}
  vendors            : Pubkey → RewardVendor       := fun _ => {}
  vestings           : Pubkey → Vesting            := fun _ => {}
  tokens             : Pubkey → Nat                := fun _ => 0

def SerumWorld.setMember  (s : SerumWorld) (k : Pubkey) (v : Member) : SerumWorld :=
  { s with members  := fun x => if x = k then v else s.members x }
def SerumWorld.setPw      (s : SerumWorld) (k : Pubkey) (v : PendingWithdrawal) : SerumWorld :=
  { s with pws      := fun x => if x = k then v else s.pws x }
def SerumWorld.setVendor  (s : SerumWorld) (k : Pubkey) (v : RewardVendor) : SerumWorld :=
  { s with vendors  := fun x => if x = k then v else s.vendors x }
def SerumWorld.setVesting (s : SerumWorld) (k : Pubkey) (v : Vesting) : SerumWorld :=
  { s with vestings := fun x => if x = k then v else s.vestings x }
def SerumWorld.setToken   (s : SerumWorld) (k : Pubkey) (v : Nat) : SerumWorld :=
  { s with tokens   := fun x => if x = k then v else s.tokens x }

/-- SPL Token `transfer`: self-transfer (`src = dst`) with `amt ≤ bal` succeeds as a no-op. -/
def splTransfer (s : SerumWorld) (src dst : Pubkey) (amt : Nat) : RuntimeResult SerumWorld :=
  if s.tokens src < amt then .error (.ProgramError 1)
  else if src = dst then .ok s
  else .ok ((s.setToken src (s.tokens src - amt)).setToken dst (s.tokens dst + amt))

/-- `registry/src/lib.rs:1358-1384` — verbatim `no_available_rewards` (strict `<`). -/
def hasBlockingRewardAux (lastTs : Int) (hasSpt : Bool) (cursor : Nat) : List RewardEvent → Bool
  | [] => false
  | ev :: rest =>
      if cursor = 0 then
        (if decide (lastTs < ev.ts) && hasSpt then true else hasBlockingRewardAux lastTs hasSpt 0 rest)
      else hasBlockingRewardAux lastTs hasSpt (cursor - 1) rest

def noAvailableRewards (s : SerumWorld) (m : Member) : Bool :=
  !hasBlockingRewardAux m.lastStakeTs (s.tokens m.balances.spt > 0 || s.tokens m.balancesLocked.spt > 0) m.rewardsCursor s.rewardQ

/-- `lockup/src/lib.rs:490-501` — verbatim `is_valid_schedule`. -/
def isValidSchedule (startTs endTs : Int) (periodCount : Nat) : Bool :=
  if endTs ≤ startTs || periodCount > (endTs - startTs).toNat || periodCount = 0 then false else true

/-- `lockup/src/calculator.rs:45-84` — verbatim `linear_unlock` for `startTs ≥ 0`. -/
def linearUnlock (startTs endTs periodCount startBal currentTs : Nat) : Option Nat :=
  if endTs < startTs || periodCount = 0 then none
  else
    let rem := (endTs - startTs) % periodCount
    if startTs < rem then none
    else
      let shiftedStart := startTs - rem
      let rewardOverflow := startBal % periodCount
      let rewardPerPeriod := (startBal - rewardOverflow) / periodCount
      let periodSecs := (endTs - shiftedStart) / periodCount
      if periodSecs = 0 || currentTs < shiftedStart then none
      else
        let curPeriod := min ((currentTs - shiftedStart) / periodSecs) periodCount
        if curPeriod = 0 then some 0 else some (curPeriod * rewardPerPeriod + rewardOverflow)

inductive SerumAction where
  | createMember (mPk benef : Pubkey) (bal balLocked : BalanceSandbox)
  | deposit (mPk benef src : Pubkey) (amt : Nat)
  | stake (mPk benef : Pubkey) (sptAmt : Nat) (locked : Bool)
  | startUnstake (mPk benef pwPk : Pubkey) (sptAmt : Nat) (locked : Bool)
  | endUnstake (mPk benef pwPk : Pubkey)
  | withdraw (mPk benef dst : Pubkey) (amt : Nat)
  | dropReward (vPk vVault src : Pubkey) (total : Nat) (expiryTs : Int) (expiryRecv : Pubkey)
  | claimReward (mPk benef vPk dst : Pubkey)
  | expireReward (vPk recv recvTok : Pubkey)
  | lockupWhitelistDepositLocked (vPk mPk benef : Pubkey) (amt : Nat)
  | advanceClock (dt : Nat)

/-- 1:1 verbatim transition model of `registry/src/lib.rs` + `lockup/src/lib.rs`. -/
def stepRaw (s : SerumWorld) (a : SerumAction) : RuntimeResult SerumWorld :=
  match a with
  | .createMember mPk benef bal balLocked =>
      -- `registry/src/lib.rs:113-121, 621-684`: NO disjointness check on `bal` vs `balLocked` or internal vaults!
      if (s.members mPk).initialized then .error (.ProgramError 10)
      else .ok (s.setMember mPk { initialized := true, beneficiary := benef, balances := bal, balancesLocked := balLocked })
  | .deposit mPk benef src amt =>
      let m := s.members mPk
      if !m.initialized || m.beneficiary ≠ benef then .error (.ProgramError 11)
      else splTransfer s src m.balances.vault amt
  | .stake mPk benef sptAmt locked =>
      -- `registry/src/lib.rs:147-205`
      let m := s.members mPk
      if !m.initialized || m.beneficiary ≠ benef || !noAvailableRewards s m then .error (.ProgramError 20)
      else
        let b := if locked then m.balancesLocked else m.balances
        match splTransfer s b.vault b.vaultStake (sptAmt * s.stakeRate) with
        | .error e => .error e
        | .ok s1 =>
            let s2 := s1.setToken b.spt (s1.tokens b.spt + sptAmt)
            .ok ({ s2 with poolMintSupply := s2.poolMintSupply + sptAmt }.setMember mPk { m with lastStakeTs := s.clock })
  | .startUnstake mPk benef pwPk sptAmt locked =>
      -- `registry/src/lib.rs:213-280, 823-824`: `member` lacks `#[account(mut)]`, so `lastStakeTs` is NOT persisted!
      let m := s.members mPk
      if !m.initialized || m.beneficiary ≠ benef || (s.pws pwPk).initialized || !noAvailableRewards s m then
        .error (.ProgramError 30)
      else
        let b := if locked then m.balancesLocked else m.balances
        if s.tokens b.spt < sptAmt then .error (.ProgramError 31)
        else
          let s1 := { s.setToken b.spt (s.tokens b.spt - sptAmt) with poolMintSupply := s.poolMintSupply - sptAmt }
          match splTransfer s1 b.vaultStake b.vaultPw (sptAmt * s.stakeRate) with
          | .error e => .error e
          | .ok s2 => .ok (s2.setPw pwPk { initialized := true, member := mPk, burned := false,
                                           endTs := s.clock + s.withdrawalTimelock, amount := sptAmt * s.stakeRate, locked := locked })
  | .endUnstake mPk benef pwPk =>
      let m := s.members mPk; let pw := s.pws pwPk
      if !m.initialized || !pw.initialized || m.beneficiary ≠ benef || pw.member ≠ mPk || pw.burned || pw.endTs > s.clock then
        .error (.ProgramError 40)
      else
        let b := if pw.locked then m.balancesLocked else m.balances
        match splTransfer s b.vaultPw b.vault pw.amount with
        | .error e => .error e
        | .ok s1 => .ok (s1.setPw pwPk { pw with burned := true })
  | .withdraw mPk benef dst amt =>
      let m := s.members mPk
      if !m.initialized || m.beneficiary ≠ benef then .error (.ProgramError 50)
      else splTransfer s m.balances.vault dst amt
  | .dropReward vPk vVault src total expiryTs expiryRecv =>
      -- `registry/src/lib.rs:367-449`: 100% permissionless!
      if (s.vendors vPk).initialized || total < s.poolMintSupply || s.clock ≥ expiryTs then .error (.ProgramError 60)
      else match splTransfer s src vVault total with
      | .error e => .error e
      | .ok s1 =>
          let s2 := { s1 with rewardQ := s1.rewardQ ++ [RewardEvent.mk vPk s.clock] }
          .ok (s2.setVendor vPk { initialized := true, vault := vVault, poolTokenSupply := s.poolMintSupply,
                                  cursor := s.rewardQ.length, startTs := s.clock, expiryTs := expiryTs,
                                  expiryReceiver := expiryRecv, total := total, expired := false })
  | .claimReward mPk benef vPk dst =>
      -- `registry/src/lib.rs:452-489, 1341-1354`: strict `>` on `lastStakeTs > startTs`, rejects expired!
      let m := s.members mPk; let v := s.vendors vPk
      if !m.initialized || !v.initialized || m.beneficiary ≠ benef || v.expired ||
         m.rewardsCursor > v.cursor || m.lastStakeTs > v.startTs then .error (.ProgramError 70)
      else
        let sptTotal := s.tokens m.balances.spt + s.tokens m.balancesLocked.spt
        if sptTotal * v.total > U64_MAX || v.poolTokenSupply = 0 then .error (.ProgramError 71)
        else
          let rewardAmt := (sptTotal * v.total) / v.poolTokenSupply
          if rewardAmt = 0 then .error (.ProgramError 72)
          else match splTransfer s v.vault dst rewardAmt with
          | .error e => .error e
          | .ok s1 => .ok (s1.setMember mPk { m with rewardsCursor := v.cursor + 1 })
  | .expireReward vPk recv recvTok =>
      let v := s.vendors vPk
      if !v.initialized || v.expiryReceiver ≠ recv || s.clock < v.expiryTs then .error (.ProgramError 80)
      else match splTransfer s v.vault recvTok (s.tokens v.vault) with
      | .error e => .error e
      | .ok s1 => .ok (s1.setVendor vPk { v with expired := true })
  | .lockupWhitelistDepositLocked vPk mPk benef amt =>
      -- `lockup/src/lib.rs:134-157` -> CPI `registry::deposit_locked` (`registry/src/lib.rs:137-139`)
      let vest := s.vestings vPk; let m := s.members mPk
      if !vest.initialized || !m.initialized || vest.beneficiary ≠ benef || m.beneficiary ≠ benef then .error (.ProgramError 90)
      else match splTransfer s vest.vault m.balancesLocked.vault amt with
      | .error e => .error e
      | .ok s1 => .ok (s1.setVesting vPk { vest with whitelistOwned := vest.whitelistOwned + amt })
  | .advanceClock dt => .ok { s with clock := s.clock + dt }

end Solana.Protocols.SerumStake
