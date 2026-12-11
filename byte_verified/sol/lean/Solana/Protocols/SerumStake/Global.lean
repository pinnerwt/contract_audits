/-
  Solana/Protocols/SerumStake/Global.lean — First-Principles Proofs & Counterexamples
  for Serum Staking (`registry` + `lockup`, Anchor 0.4.4, `solana-program 1.6.6`).

  Instantiates all 3 Universal Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`):
    - CE-1 (SS-1a): `vault == vault_stake` -> infinite SPT minting (Law I)
    - CE-2 (SS-1b): `balances.spt == balances_locked.spt` -> 2x reward drain (Law II)
    - CE-3 (SS-1c): `balances.vault == balances_locked.vault` -> instant lockup bypass (Law I)
    - CE-4 (SS-2):  same-timestamp `stake` + `claim_reward` (`last_stake_ts > start_ts`) -> 100% reward drain (Law I)
    - CE-5 (SS-3):  expired reward vendor blocks `start_unstake` & `claim_reward` -> permanent freeze (Law III)
    - CE-6 (SS-6):  `is_valid_schedule(0, 10, 3) = true` panics in `calculator::linear_unlock`
  Proves all 3 Universal Laws on the minimally patched `stepHardened`.
-/

import Solana.Protocols.SerumStake.Shared

namespace Solana.Protocols.SerumStake

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Machine-Checked Counterexamples (CE-1 .. CE-6) Violating All 3 Universal Laws -/

@[simp] def ATTACKER     : Pubkey := 1
@[simp] def HONEST       : Pubkey := 2
@[simp] def ATT_WALLET   : Pubkey := 10
@[simp] def ATT_MEMBER   : Pubkey := 11
@[simp] def ATT_SPT      : Pubkey := 12
@[simp] def ATT_VAULT    : Pubkey := 13
@[simp] def ATT_VSTAKE   : Pubkey := 14
@[simp] def ATT_VPW      : Pubkey := 15
@[simp] def ATT_LSPT     : Pubkey := 16
@[simp] def ATT_LVAULT   : Pubkey := 17
@[simp] def ATT_LVSTAKE  : Pubkey := 18
@[simp] def ATT_LVPW     : Pubkey := 19
@[simp] def HON_MEMBER   : Pubkey := 21
@[simp] def HON_SPT      : Pubkey := 22
@[simp] def HON_VAULT    : Pubkey := 23
@[simp] def HON_VSTAKE   : Pubkey := 24
@[simp] def HON_VPW      : Pubkey := 25
@[simp] def VENDOR_PK    : Pubkey := 30
@[simp] def VENDOR_VAULT : Pubkey := 31
@[simp] def VEST_PK      : Pubkey := 40
@[simp] def VEST_VAULT   : Pubkey := 41

def isPermRaw (attacker : Pubkey) : SerumAction → Prop
  | .createMember _ b _ _ | .deposit _ b _ _ | .stake _ b _ _ | .startUnstake _ b _ _ _
  | .endUnstake _ b _ | .withdraw _ b _ _ | .claimReward _ b _ _
  | .lockupWhitelistDepositLocked _ _ b _ => b = attacker
  | .expireReward _ r _ => r = attacker
  | .dropReward _ _ _ _ _ _ | .advanceClock _ => True

def mkRawEco (initPred : SerumWorld → Prop) : DeFiEcosystem SerumWorld SerumAction :=
  { sys := { init := initPred, step := stepRaw }
    isPermissionless := isPermRaw ATTACKER
    netValue := fun u s => if u = ATTACKER then s.tokens ATT_WALLET + s.tokens ATT_VAULT + s.tokens ATT_VSTAKE + s.tokens ATT_VPW else 0
    vaultBal := fun s v => s.tokens (s.vendors v).vault
    vaultLiabilities := fun s v =>
      let ven := s.vendors v
      if ven.initialized && !ven.expired && ven.poolTokenSupply > 0 then (s.tokens HON_SPT * ven.total) / ven.poolTokenSupply else 0
    maturedClaim := fun u v s => if u = HONEST && v = HON_MEMBER then s.tokens HON_SPT * s.stakeRate else 0
    receivedValue := fun _ s s' => s'.tokens HON_VPW - s.tokens HON_VPW }

/-- **CE-1 (SS-1a — Law I Violated)**: `vault == vaultStake` mints unlimited SPT from 1 token via
    SPL self-transfer no-op (`registry/src/lib.rs:164-198, 670-684`), then drains reward vault. -/
theorem counterexample_ss1_self_vault_infinite_spt :
    let s0 : SerumWorld :=
      { stakeRate := 1, poolMintSupply := 10, clock := 100
        tokens := fun k => if k = ATT_WALLET then 1 else if k = HON_SPT then 10 else if k = 99 then 100 else 0 }
    ¬ NoRiskFreeExtraction (mkRawEco (fun s => s = s0)) ATTACKER := by
  intro s0 hLaw; let eco := mkRawEco (fun s => s = s0)
  let b1 : BalanceSandbox := { spt := ATT_SPT, vault := ATT_VAULT, vaultStake := ATT_VAULT, vaultPw := ATT_VPW }
  let b2 : BalanceSandbox := { spt := ATT_LSPT, vault := ATT_LVAULT, vaultStake := ATT_LVSTAKE, vaultPw := ATT_LVPW }
  let s1 := s0.setMember ATT_MEMBER { initialized := true, beneficiary := ATTACKER, balances := b1, balancesLocked := b2 }
  have h1 : eco.sys.step s0 (.createMember ATT_MEMBER ATTACKER b1 b2) = .ok s1 := by simp [eco, mkRawEco, stepRaw, s1, s0]
  let s2 := (s1.setToken ATT_WALLET 0).setToken ATT_VAULT 1
  have h2 : eco.sys.step s1 (.deposit ATT_MEMBER ATTACKER ATT_WALLET 1) = .ok s2 := by
    simp [eco, mkRawEco, stepRaw, splTransfer, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, b1]
  let s3 := ({ s2.setToken ATT_SPT 1 with poolMintSupply := 11 }).setMember ATT_MEMBER
              { initialized := true, beneficiary := ATTACKER, balances := b1, balancesLocked := b2, lastStakeTs := 100 }
  have h3 : eco.sys.step s2 (.stake ATT_MEMBER ATTACKER 1 false) = .ok s3 := by
    simp [eco, mkRawEco, stepRaw, noAvailableRewards, hasBlockingRewardAux, splTransfer, s3, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, b1]
  let s4 := ({ s3.setToken ATT_SPT 2 with poolMintSupply := 12 }).setMember ATT_MEMBER
              { initialized := true, beneficiary := ATTACKER, balances := b1, balancesLocked := b2, lastStakeTs := 100 }
  have h4 : eco.sys.step s3 (.stake ATT_MEMBER ATTACKER 1 false) = .ok s4 := by
    simp [eco, mkRawEco, stepRaw, noAvailableRewards, hasBlockingRewardAux, splTransfer, s4, s3, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, b1]
  let s5 := ({ (s4.setToken 99 0).setToken VENDOR_VAULT 100 with rewardQ := [RewardEvent.mk VENDOR_PK 100] }).setVendor VENDOR_PK
              { initialized := true, vault := VENDOR_VAULT, poolTokenSupply := 12, cursor := 0, startTs := 100, expiryTs := 200, expiryReceiver := HONEST, total := 100 }
  have h5 : eco.sys.step s4 (.dropReward VENDOR_PK VENDOR_VAULT 99 100 200 HONEST) = .ok s5 := by
    simp [eco, mkRawEco, stepRaw, splTransfer, s5, s4, s3, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, b1]
  let s6 := ((s5.setToken VENDOR_VAULT 84).setToken ATT_WALLET 16).setMember ATT_MEMBER
              { initialized := true, beneficiary := ATTACKER, balances := b1, balancesLocked := b2, rewardsCursor := 1, lastStakeTs := 100 }
  have h6 : eco.sys.step s5 (.claimReward ATT_MEMBER ATTACKER VENDOR_PK ATT_WALLET) = .ok s6 := by
    simp [eco, mkRawEco, stepRaw, splTransfer, s6, s5, s4, s3, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, SerumWorld.setVendor, b1, b2]
  have hp1 : eco.isPermissionless (.createMember ATT_MEMBER ATTACKER b1 b2) := rfl
  have hp2 : eco.isPermissionless (.deposit ATT_MEMBER ATTACKER ATT_WALLET 1) := rfl
  have hp3 : eco.isPermissionless (.stake ATT_MEMBER ATTACKER 1 false) := rfl
  have hp5 : eco.isPermissionless (.dropReward VENDOR_PK VENDOR_VAULT 99 100 200 HONEST) := trivial
  have hp6 : eco.isPermissionless (.claimReward ATT_MEMBER ATTACKER VENDOR_PK ATT_WALLET) := rfl
  have hLe := hLaw s0 s6 (.init rfl) (.step (.step (.step (.step (.step (.step .refl hp1 h1) hp2 h2) hp3 h3) hp3 h4) hp5 h5) hp6 h6)
  simp [mkRawEco, s6, s5, s4, s3, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, SerumWorld.setVendor] at hLe

/-- **CE-2 (SS-1b — Law II Violated)**: `balances.spt == balancesLocked.spt` causes `claim_reward`
    (`registry/src/lib.rs:457-463`) to double-count SPT, draining 100% of a 2-staker reward vault. -/
theorem counterexample_ss1_dup_spt_violates_solvency :
    let s0 : SerumWorld :=
      { stakeRate := 1, poolMintSupply := 20, clock := 100
        members := fun k => if k = ATT_MEMBER then
            { initialized := true, beneficiary := ATTACKER
              balances := { spt := ATT_SPT, vault := ATT_VAULT, vaultStake := ATT_VSTAKE, vaultPw := ATT_VPW }
              balancesLocked := { spt := ATT_SPT, vault := ATT_LVAULT, vaultStake := ATT_LVSTAKE, vaultPw := ATT_LVPW }
              rewardsCursor := 0, lastStakeTs := 50 } else {}
        vendors := fun k => if k = VENDOR_PK then
            { initialized := true, vault := VENDOR_VAULT, poolTokenSupply := 20, cursor := 0, startTs := 100, expiryTs := 200, expiryReceiver := HONEST, total := 100 } else {}
        tokens := fun k => if k = ATT_SPT then 10 else if k = HON_SPT then 10 else if k = VENDOR_VAULT then 100 else 0 }
    ¬ GlobalVaultSolvency (mkRawEco (fun s => s = s0)) := by
  intro s0 hSolv; let eco := mkRawEco (fun s => s = s0)
  let s1 := ((s0.setToken VENDOR_VAULT 0).setToken ATT_WALLET 100).setMember ATT_MEMBER { (s0.members ATT_MEMBER) with rewardsCursor := 1 }
  have h1 : eco.sys.step s0 (.claimReward ATT_MEMBER ATTACKER VENDOR_PK ATT_WALLET) = .ok s1 := by
    simp [eco, mkRawEco, stepRaw, splTransfer, s1, s0]
  have hB := hSolv s1 VENDOR_PK (.step (.init rfl) h1)
  simp [mkRawEco, s1, s0, SerumWorld.setMember, SerumWorld.setToken] at hB

/-- **CE-3 (SS-1c — Law I Violated — Lockup Bypass)**: `balances.vault == balancesLocked.vault`
    lets a beneficiary deposit locked vesting tokens and immediately withdraw them unlocked! -/
theorem counterexample_ss1_lockup_bypass :
    let s0 : SerumWorld :=
      { clock := 100
        vestings := fun k => if k = VEST_PK then { initialized := true, beneficiary := ATTACKER, vault := VEST_VAULT, outstanding := 100, startBalance := 100, startTs := 500, endTs := 1000, periodCount := 5 } else {}
        tokens := fun k => if k = VEST_VAULT then 100 else 0 }
    ¬ NoRiskFreeExtraction (mkRawEco (fun s => s = s0)) ATTACKER := by
  intro s0 hLaw; let eco := mkRawEco (fun s => s = s0)
  let b1 : BalanceSandbox := { spt := ATT_SPT, vault := ATT_VAULT, vaultStake := ATT_VSTAKE, vaultPw := ATT_VPW }
  let b2 : BalanceSandbox := { spt := ATT_LSPT, vault := ATT_VAULT, vaultStake := ATT_LVSTAKE, vaultPw := ATT_LVPW }
  let s1 := s0.setMember ATT_MEMBER { initialized := true, beneficiary := ATTACKER, balances := b1, balancesLocked := b2 }
  have h1 : eco.sys.step s0 (.createMember ATT_MEMBER ATTACKER b1 b2) = .ok s1 := by simp [eco, mkRawEco, stepRaw, s1, s0]
  let s2 := ((s1.setToken VEST_VAULT 0).setToken ATT_VAULT 100).setVesting VEST_PK { (s1.vestings VEST_PK) with whitelistOwned := 100 }
  have h2 : eco.sys.step s1 (.lockupWhitelistDepositLocked VEST_PK ATT_MEMBER ATTACKER 100) = .ok s2 := by
    simp [eco, mkRawEco, stepRaw, splTransfer, s2, s1, s0, SerumWorld.setMember, b2]
  let s3 := (s2.setToken ATT_VAULT 0).setToken ATT_WALLET 100
  have h3 : eco.sys.step s2 (.withdraw ATT_MEMBER ATTACKER ATT_WALLET 100) = .ok s3 := by
    simp [eco, mkRawEco, stepRaw, splTransfer, s3, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, SerumWorld.setVesting, b1]
  have hp1 : eco.isPermissionless (.createMember ATT_MEMBER ATTACKER b1 b2) := rfl
  have hp2 : eco.isPermissionless (.lockupWhitelistDepositLocked VEST_PK ATT_MEMBER ATTACKER 100) := rfl
  have hp3 : eco.isPermissionless (.withdraw ATT_MEMBER ATTACKER ATT_WALLET 100) := rfl
  have hLe := hLaw s0 s3 (.init rfl) (.step (.step (.step .refl hp1 h1) hp2 h2) hp3 h3)
  simp [mkRawEco, s3, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken, SerumWorld.setVesting] at hLe

/-- **CE-4 (SS-2 — Law I Violated — Same-Timestamp Flash-Stake Drain)**:
    Because `reward_eligible` checks `last_stake_ts > vendor.start_ts` (`registry/src/lib.rs:1350`),
    staking at the SAME timestamp `T = 100` as `drop_reward` drains 100% of the reward vault! -/
theorem counterexample_ss2_same_ts_flash_stake :
    let s0 : SerumWorld :=
      { stakeRate := 1, poolMintSupply := 10, clock := 100
        members := fun k => if k = ATT_MEMBER then
            { initialized := true, beneficiary := ATTACKER
              balances := { spt := ATT_SPT, vault := ATT_VAULT, vaultStake := ATT_VSTAKE, vaultPw := ATT_VPW }
              balancesLocked := { spt := ATT_LSPT, vault := ATT_LVAULT, vaultStake := ATT_LVSTAKE, vaultPw := ATT_LVPW }
              rewardsCursor := 0, lastStakeTs := 0 } else {}
        rewardQ := [RewardEvent.mk VENDOR_PK 100]
        vendors := fun k => if k = VENDOR_PK then
            { initialized := true, vault := VENDOR_VAULT, poolTokenSupply := 10, cursor := 0, startTs := 100, expiryTs := 200, expiryReceiver := HONEST, total := 100 } else {}
        tokens := fun k => if k = ATT_VAULT then 10 else if k = HON_SPT then 10 else if k = VENDOR_VAULT then 100 else 0 }
    ¬ NoRiskFreeExtraction (mkRawEco (fun s => s = s0)) ATTACKER := by
  intro s0 hLaw; let eco := mkRawEco (fun s => s = s0)
  let s1 := ({ ((s0.setToken ATT_VAULT 0).setToken ATT_VSTAKE 10).setToken ATT_SPT 10 with poolMintSupply := 20 }).setMember ATT_MEMBER
              { (s0.members ATT_MEMBER) with lastStakeTs := 100 }
  have h1 : eco.sys.step s0 (.stake ATT_MEMBER ATTACKER 10 false) = .ok s1 := by
    simp [eco, mkRawEco, stepRaw, noAvailableRewards, hasBlockingRewardAux, splTransfer, s1, s0, SerumWorld.setMember, SerumWorld.setToken]; rfl
  let s2 := ((s1.setToken VENDOR_VAULT 0).setToken ATT_WALLET 100).setMember ATT_MEMBER { (s1.members ATT_MEMBER) with rewardsCursor := 1 }
  have h2 : eco.sys.step s1 (.claimReward ATT_MEMBER ATTACKER VENDOR_PK ATT_WALLET) = .ok s2 := by
    simp [eco, mkRawEco, stepRaw, splTransfer, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken]
  have hp1 : eco.isPermissionless (.stake ATT_MEMBER ATTACKER 10 false) := rfl
  have hp2 : eco.isPermissionless (.claimReward ATT_MEMBER ATTACKER VENDOR_PK ATT_WALLET) := rfl
  have hLe := hLaw s0 s2 (.init rfl) (.step (.step .refl hp1 h1) hp2 h2)
  simp [mkRawEco, s2, s1, s0, SerumWorld.setMember, SerumWorld.setToken] at hLe

/-- **CE-5 (SS-3 — Law III Violated — Permanent Staker Freeze on Expired Reward)**:
    Once a vendor expires (`expire_reward`, `registry/src/lib.rs:552-580`), any active staker with
    `last_stake_ts < r_event.ts` is blocked from BOTH `start_unstake` (`RewardsNeedsProcessing`)
    AND `claim_reward` (`VendorExpired`) — permanently freezing staked funds! -/
theorem counterexample_ss3_expired_reward_permanent_freeze :
    let s0 : SerumWorld :=
      { stakeRate := 1, poolMintSupply := 10, clock := 201
        members := fun k => if k = HON_MEMBER then
            { initialized := true, beneficiary := HONEST
              balances := { spt := HON_SPT, vault := HON_VAULT, vaultStake := HON_VSTAKE, vaultPw := HON_VPW }
              balancesLocked := { spt := ATT_LSPT, vault := ATT_LVAULT, vaultStake := ATT_LVSTAKE, vaultPw := ATT_LVPW }
              rewardsCursor := 0, lastStakeTs := 50 } else {}
        rewardQ := [RewardEvent.mk VENDOR_PK 100]
        vendors := fun k => if k = VENDOR_PK then
            { initialized := true, vault := VENDOR_VAULT, poolTokenSupply := 10, cursor := 0, startTs := 100, expiryTs := 200, expiryReceiver := ATTACKER, total := 100, expired := true } else {}
        tokens := fun k => if k = HON_SPT then 10 else if k = HON_VSTAKE then 10 else 0 }
    (∀ pwPk s', stepRaw s0 (.startUnstake HON_MEMBER HONEST pwPk 10 false) ≠ .ok s') ∧
    (∀ dst s',  stepRaw s0 (.claimReward HON_MEMBER HONEST VENDOR_PK dst) ≠ .ok s') := by
  intro s0; constructor
  · intro pwPk s' hOk; simp [stepRaw, noAvailableRewards, hasBlockingRewardAux, s0] at hOk
  · intro dst s' hOk;  simp [stepRaw, s0] at hOk

/-- **CE-6 (SS-6 — `lockup::calculator::linear_unlock` Panic on Valid Schedule)**:
    `(0, 10, 3)` passes `is_valid_schedule` (`lockup/src/lib.rs:490-501`) yet underflows
    `start_ts.checked_sub(rem)` in `calculator.rs:56-57` (`.unwrap()` panic). -/
theorem counterexample_ss6_linear_unlock_panic :
    isValidSchedule 0 10 3 = true ∧ linearUnlock 0 10 3 100 5 = none := by decide

/-! ### 2. Minimally Hardened Protocol & All 3 Universal First-Principles Laws Proved -/

structure HardenedState where
  stakeRate      : Nat  := 1
  clock          : Int  := 100
  attWallet      : Nat  := 0
  attVault       : Nat  := 0
  attVaultStake  : Nat  := 0
  attVaultPw     : Nat  := 0
  attSpt         : Nat  := 0
  attLastStakeTs : Int  := 0
  honVaultStake  : Nat  := 0
  honVaultPw     : Nat  := 0
  honSpt         : Nat  := 0
  vendorVault    : Nat  := 0
  vendorTotal    : Nat  := 0
  vendorSupply   : Nat  := 0
  vendorStartTs  : Int  := 0
  vendorActive   : Bool := false
  vendorExpired  : Bool := false
  attClaimed     : Bool := false
  honClaimed     : Bool := false
  deriving DecidableEq, Repr, Inhabited

inductive HardenedAction where
  | deposit (amt : Nat)
  | stake (sptAmt : Nat)
  | startUnstake (isAtt : Bool) (sptAmt : Nat)
  | endUnstake (isAtt : Bool) (amt : Nat)
  | withdraw (amt : Nat)
  | claimReward (isAtt : Bool)
  | skipExpiredReward
  | advanceClock (dt : Nat)

def stepHardened (s : HardenedState) (a : HardenedAction) : RuntimeResult HardenedState :=
  match a with
  | .deposit amt =>
      if s.attWallet < amt then .error (.ProgramError 1)
      else .ok { s with attWallet := s.attWallet - amt, attVault := s.attVault + amt }
  | .stake sptAmt =>
      if s.vendorActive && !s.vendorExpired && !s.attClaimed && s.attLastStakeTs < s.vendorStartTs && s.attSpt > 0 then .error (.ProgramError 2)
      else if s.attVault < sptAmt * s.stakeRate then .error (.ProgramError 3)
      else .ok { s with attVault := s.attVault - sptAmt * s.stakeRate, attVaultStake := s.attVaultStake + sptAmt * s.stakeRate,
                        attSpt := s.attSpt + sptAmt, attLastStakeTs := s.clock }
  | .startUnstake isAtt sptAmt =>
      if isAtt then
        if s.vendorActive && !s.vendorExpired && !s.attClaimed && s.attLastStakeTs < s.vendorStartTs && s.attSpt > 0 then .error (.ProgramError 4)
        else if s.attSpt < sptAmt || s.attVaultStake < sptAmt * s.stakeRate then .error (.ProgramError 5)
        else .ok { s with attSpt := s.attSpt - sptAmt, attVaultStake := s.attVaultStake - sptAmt * s.stakeRate,
                          attVaultPw := s.attVaultPw + sptAmt * s.stakeRate, attLastStakeTs := s.clock }
      else
        if s.honSpt < sptAmt || s.honVaultStake < sptAmt * s.stakeRate then .error (.ProgramError 6)
        else .ok { s with honSpt := s.honSpt - sptAmt, honVaultStake := s.honVaultStake - sptAmt * s.stakeRate,
                          honVaultPw := s.honVaultPw + sptAmt * s.stakeRate }
  | .endUnstake isAtt amt =>
      if isAtt then (if s.attVaultPw < amt then .error (.ProgramError 7) else .ok { s with attVaultPw := s.attVaultPw - amt, attVault := s.attVault + amt })
      else (if s.honVaultPw < amt then .error (.ProgramError 8) else .ok { s with honVaultPw := s.honVaultPw - amt })
  | .withdraw amt =>
      if s.attVault < amt then .error (.ProgramError 9)
      else .ok { s with attVault := s.attVault - amt, attWallet := s.attWallet + amt }
  | .claimReward isAtt =>
      if !s.vendorActive || s.vendorExpired || s.vendorSupply = 0 then .error (.ProgramError 10)
      else if isAtt then
        if s.attClaimed || !(s.attLastStakeTs < s.vendorStartTs) then .error (.ProgramError 11)
        else
          let amt := (s.attSpt * s.vendorTotal) / s.vendorSupply
          if s.vendorVault < amt then .error (.ProgramError 12)
          else .ok { s with vendorVault := s.vendorVault - amt, attWallet := s.attWallet + amt, attClaimed := true }
      else
        if s.honClaimed then .error (.ProgramError 13)
        else
          let amt := (s.honSpt * s.vendorTotal) / s.vendorSupply
          if s.vendorVault < amt then .error (.ProgramError 14)
          else .ok { s with vendorVault := s.vendorVault - amt, honClaimed := true }
  | .skipExpiredReward =>
      if !s.vendorActive || !s.vendorExpired then .error (.ProgramError 15) else .ok { s with attClaimed := true }
  | .advanceClock dt => .ok { s with clock := s.clock + dt }

def attRewardEntitled (s : HardenedState) : Nat :=
  if s.vendorActive && !s.vendorExpired && !s.attClaimed && s.attLastStakeTs < s.vendorStartTs && s.vendorSupply > 0 then
    (s.attSpt * s.vendorTotal) / s.vendorSupply else 0

def honRewardEntitled (s : HardenedState) : Nat :=
  if s.vendorActive && !s.vendorExpired && !s.honClaimed && s.vendorSupply > 0 then
    (s.honSpt * s.vendorTotal) / s.vendorSupply else 0

def HardenedInv (s : HardenedState) : Prop :=
  s.stakeRate > 0 ∧ s.attVaultStake ≥ s.attSpt * s.stakeRate ∧ s.honVaultStake ≥ s.honSpt * s.stakeRate ∧
  s.vendorVault ≥ attRewardEntitled s + honRewardEntitled s ∧ (s.vendorActive → s.clock ≥ s.vendorStartTs)

def hardenedEco (initPred : HardenedState → Prop) : DeFiEcosystem HardenedState HardenedAction :=
  { sys := { init := initPred, step := stepHardened }, isPermissionless := fun _ => True
    netValue := fun _ s => s.attWallet + s.attVault + s.attVaultStake + s.attVaultPw + attRewardEntitled s
    vaultBal := fun s v => if v = 0 then s.vendorVault else if v = 1 then s.attVaultStake else s.honVaultStake
    vaultLiabilities := fun s v => if v = 0 then attRewardEntitled s + honRewardEntitled s
                                   else if v = 1 then s.attSpt * s.stakeRate else s.honSpt * s.stakeRate
    maturedClaim := fun _ v s => if v = 2 then s.honSpt * s.stakeRate else 0
    receivedValue := fun _ s s' => s'.honVaultPw - s.honVaultPw }

theorem attRewardEntitled_zero_of_ge {s : HardenedState} (h : s.vendorActive → s.attLastStakeTs ≥ s.vendorStartTs) :
    attRewardEntitled s = 0 := by
  unfold attRewardEntitled; by_cases ha : s.vendorActive = true
  · have := h ha; have hn : decide (s.attLastStakeTs < s.vendorStartTs) = false := decide_eq_false (by omega); simp [ha, hn]
  · simp [ha]

theorem stepHardened_preserves {s s' : HardenedState} {a : HardenedAction}
    (hInv : HardenedInv s) (hOk : stepHardened s a = .ok s') :
    HardenedInv s' ∧
    (s'.attWallet + s'.attVault + s'.attVaultStake + s'.attVaultPw + attRewardEntitled s' ≤
     s.attWallet + s.attVault + s.attVaultStake + s.attVaultPw + attRewardEntitled s) := by
  rcases hInv with ⟨hSr, hAttS, hHonS, hVen, hClk⟩
  cases a with
  | deposit amt =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨⟨hSr, hAttS, hHonS, hVen, hClk⟩, ?_⟩; dsimp only [attRewardEntitled]; omega
  | stake sptAmt =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'
      have hEnt0 : attRewardEntitled s' = 0 := by subst hs'; exact attRewardEntitled_zero_of_ge hClk
      have hHonEq : honRewardEntitled s' = honRewardEntitled s := by subst hs'; rfl
      have hMul : (s.attSpt + sptAmt) * s.stakeRate = s.attSpt * s.stakeRate + sptAmt * s.stakeRate := Nat.add_mul ..
      subst hs'; simp only [HardenedInv, hEnt0, hHonEq]
      exact ⟨⟨hSr, by omega, hHonS, by omega, hClk⟩, by omega⟩
  | startUnstake isAtt sptAmt =>
      unfold stepHardened at hOk; dsimp only at hOk; cases isAtt with
      | true =>
          esplit hOk; have hC := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hC
          injection hOk with hs'
          have hEnt0 : attRewardEntitled s' = 0 := by subst hs'; exact attRewardEntitled_zero_of_ge hClk
          have hHonEq : honRewardEntitled s' = honRewardEntitled s := by subst hs'; rfl
          have hSub : (s.attSpt - sptAmt) * s.stakeRate = s.attSpt * s.stakeRate - sptAmt * s.stakeRate := Nat.sub_mul ..
          subst hs'; simp only [HardenedInv, hEnt0, hHonEq]
          exact ⟨⟨hSr, by omega, hHonS, by omega, hClk⟩, by omega⟩
      | false =>
          have hC := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hC
          injection hOk with hs'
          have hSub : (s.honSpt - sptAmt) * s.stakeRate = s.honSpt * s.stakeRate - sptAmt * s.stakeRate := Nat.sub_mul ..
          have hAttEq : attRewardEntitled s' = attRewardEntitled s := by subst hs'; rfl
          have hHonLe : honRewardEntitled s' ≤ honRewardEntitled s := by
            subst hs'; unfold honRewardEntitled; dsimp only; split
            · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
            · exact Nat.le_refl 0
          subst hs'; simp only [HardenedInv, hAttEq]
          exact ⟨⟨hSr, hAttS, by omega, by omega, hClk⟩, by omega⟩
  | endUnstake isAtt amt =>
      unfold stepHardened at hOk; dsimp only at hOk; cases isAtt <;>
        (esplit hOk; injection hOk with hs'; subst hs';
         simp only [HardenedInv]; refine ⟨⟨hSr, hAttS, hHonS, hVen, hClk⟩, ?_⟩; dsimp only [attRewardEntitled]; omega)
  | withdraw amt =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; injection hOk with hs'; subst hs'
      simp only [HardenedInv]; refine ⟨⟨hSr, hAttS, hHonS, hVen, hClk⟩, ?_⟩; dsimp only [attRewardEntitled]; omega
  | claimReward isAtt =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; cases isAtt with
      | true =>
          esplit hOk; esplit hOk; injection hOk with hs'
          have hEntEq : attRewardEntitled s = (s.attSpt * s.vendorTotal) / s.vendorSupply := by unfold attRewardEntitled; simp_all
          have hEnt0 : attRewardEntitled s' = 0 := by subst hs'; unfold attRewardEntitled; simp
          have hHonEq : honRewardEntitled s' = honRewardEntitled s := by subst hs'; rfl
          subst hs'; simp only [HardenedInv, hEnt0, hHonEq]
          exact ⟨⟨hSr, hAttS, hHonS, by omega, hClk⟩, by rw [hEntEq]; omega⟩
      | false =>
          esplit hOk; esplit hOk; injection hOk with hs'
          have hHonEq : honRewardEntitled s = (s.honSpt * s.vendorTotal) / s.vendorSupply := by unfold honRewardEntitled; simp_all
          have hHon0 : honRewardEntitled s' = 0 := by subst hs'; unfold honRewardEntitled; simp
          have hAttEq : attRewardEntitled s' = attRewardEntitled s := by subst hs'; rfl
          subst hs'; simp only [HardenedInv, hHon0, hAttEq]
          exact ⟨⟨hSr, hAttS, hHonS, by omega, hClk⟩, by omega⟩
  | skipExpiredReward =>
      unfold stepHardened at hOk; dsimp only at hOk; esplit hOk; injection hOk with hs'
      have hEnt0 : attRewardEntitled s' = 0 := by subst hs'; unfold attRewardEntitled; simp
      have hHonEq : honRewardEntitled s' = honRewardEntitled s := by subst hs'; rfl
      subst hs'; simp only [HardenedInv, hEnt0, hHonEq]
      exact ⟨⟨hSr, hAttS, hHonS, by omega, hClk⟩, by omega⟩
  | advanceClock dt =>
      unfold stepHardened at hOk; injection hOk with hs'; subst hs'
      simp only [HardenedInv]; refine ⟨⟨hSr, hAttS, hHonS, hVen, fun ha => by have := hClk ha; omega⟩, ?_⟩
      dsimp only [attRewardEntitled]; omega

/-- **Law I (`NoRiskFreeExtraction`) Proved on Hardened Serum Staking**. -/
theorem hardened_noRiskFreeExtraction (initPred : HardenedState → Prop) (hInit : ∀ s, initPred s → HardenedInv s) :
    NoRiskFreeExtraction (hardenedEco initPred) ATTACKER :=
  noRiskFreeExtraction_of_step (hardenedEco initPred) HardenedInv ATTACKER
    (inductive_invariant _ HardenedInv hInit (fun _ _ _ hi ho => (stepHardened_preserves hi ho).1))
    (fun _ _ _ hi ho => (stepHardened_preserves hi ho).1) (fun _ _ _ hi _ ho => (stepHardened_preserves hi ho).2)

/-- **Law II (`GlobalVaultSolvency`) Proved on Hardened Serum Staking**. -/
theorem hardened_globalVaultSolvency (initPred : HardenedState → Prop) (hInit : ∀ s, initPred s → HardenedInv s) :
    GlobalVaultSolvency (hardenedEco initPred) :=
  globalVaultSolvency_of_inv (hardenedEco initPred) HardenedInv hInit (fun _ _ _ hi ho => (stepHardened_preserves hi ho).1)
    (fun s v hi => by
      dsimp [hardenedEco]; rcases hi with ⟨_, hA, hH, hV, _⟩
      by_cases h0 : v = 0
      · simp [h0, hV]
      · by_cases h1 : v = 1 <;> simp [h0, h1, hA, hH])

/-- **Law III (`VaultLiveness`) Proved on Hardened Serum Staking**. -/
theorem hardened_vaultLiveness (initPred : HardenedState → Prop) (hInit : ∀ s, initPred s → HardenedInv s) :
    VaultLiveness (hardenedEco initPred) (fun _ => True) :=
  vaultLiveness_of_inv (hardenedEco initPred) HardenedInv (fun _ => True) hInit (fun _ _ _ hi ho => (stepHardened_preserves hi ho).1)
    (fun s _ v hi _ hPos => by
      dsimp [hardenedEco] at hPos ⊢; by_cases h2 : v = 2
      · subst h2; rcases hi with ⟨_, _, hHonS, _, _⟩
        refine ⟨.startUnstake false s.honSpt,
                { s with honSpt := 0, honVaultStake := s.honVaultStake - s.honSpt * s.stakeRate,
                         honVaultPw := s.honVaultPw + s.honSpt * s.stakeRate }, trivial, ?_, by simp⟩
        have hNot : ¬(s.honVaultStake < s.honSpt * s.stakeRate) := by omega
        simp [stepHardened, hNot]
      · simp [h2] at hPos)

end Solana.Protocols.SerumStake
