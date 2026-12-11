/-
  Solana/Protocols/JitoRestaking/Global.lean — 1:1 Formal Model, Solvency & Share Conservation,
  and Machine-Checked Counterexamples for Jito Restaking (`jito-foundation/restaking`)

  Source files modeled 1:1:
    - `vault_core/src/delegation_state.rs` (`DelegationState`)
    - `vault_core/src/config.rs` (`Config`, `calculate_program_fee`)
    - `vault_core/src/vault.rs` (`Vault`, `mint_with_fee`, `calculate_burn_summary`, `burn_with_fee`,
      `calculate_supported_assets_requested_for_withdrawal`, `delegate`, `calculate_st_reward_fee`,
      `check_reward_fee_effective_rate`)
    - `vault_core/src/vault_staker_withdrawal_ticket.rs` (`VaultStakerWithdrawalTicket`)
    - `vault_program/src/mint_to.rs`, `enqueue_withdrawal.rs`, `change_withdrawal_ticket_owner.rs`,
      `burn_withdrawal_ticket.rs`, `add_delegation.rs`, `cooldown_delegation.rs`,
      `close_update_state_tracker.rs`, `update_vault_balance.rs`
    - `core/src/loader.rs` (Legacy SPL Token `Tokenkeg` enforcement)

  Audit Results (Machine-Checked):
    1. PROVED: `mint_with_fee` & `burn_with_fee` preserve exact VRT share conservation,
       non-decreasing share price (rounding favors the vault), and delegation solvency.
    2. PROVED: `epoch_shift_vrt_queue` conserves total queued VRT (`enqueued + cooling + ready`).
    3. PROVED: `DelegationState::cooldown` preserves `total_security`, and `slash` reduces
       `total_security` by exact `slash_amount`.
    4. COUNTEREXAMPLE 1 (Real Bug — Fee-Wallet Withdrawal Under-Reservation DoS):
       `calculate_supported_assets_requested_for_withdrawal` (`vault.rs:1130`) hardcodes
       `calculate_burn_summary(false, false, vrt_reserve)`, ignoring fee-wallet fee exemptions.
       `vault.delegate()` / `initialize_vault_update_state_tracker` therefore under-reserve ST,
       causing `burn_withdrawal_ticket` for `vault.fee_wallet` / `program_fee_wallet` to revert
       with `VaultUnderflow` even after completing the full 2-epoch cooldown!
    5. COUNTEREXAMPLE 2 (Real Bug — Missing Self-Transfer Guard in `burn_withdrawal_ticket`):
       Unlike `mint_to.rs:79-90`, neither `change_withdrawal_ticket_owner.rs:38` nor
       `burn_withdrawal_ticket.rs:43-47` forbids `staker == vault`. Setting `ticket.staker = vault`
       causes a self-transfer (`vault_token_account -> vault_token_account`) while decrementing
       `vault.tokens_deposited`, desynchronizing `vault_token_account.amount` from `tokens_deposited`.
    6. COUNTEREXAMPLE 3 (`update_vault_balance` Dust Reward Revert):
       When `tokens_deposited > vrt_supply` and `reward_fee_bps > 0`, a 1-lamport ST reward yields
       `st_reward_fee = 1` and `vrt_reward_fee = 0`, reverting with `VaultRewardFeeIsZero`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.JitoRestaking

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk

/-- `MAX_BPS = 10_000` (`vault_core/src/lib.rs`). -/
def MAX_BPS : Nat := 10000

/-- `Vault::MAX_REWARD_DELTA_BPS = 50` (`vault_core/src/vault.rs:161`). -/
def MAX_REWARD_DELTA_BPS : Nat := 50

/-- Ceiling division matching Rust `u128::div_ceil` (`(a + b - 1) / b` for `b > 0`). -/
@[inline] def divCeil (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

/-- `VaultError` codes mirrored from `vault_sdk/src/error.rs`. -/
inductive VaultError where
  | VaultOverflow
  | VaultUnderflow
  | VaultInsufficientFunds
  | VaultFeeCapExceeded
  | VaultMintZero
  | VaultBurnZero
  | VaultDelegationZero
  | VaultCooldownZero
  | VaultCapacityExceeded
  | SlippageError
  | VrtOutCannotBeZero
  | VaultIsPaused
  | InvalidDepositor
  | InvalidDepositTokenAccount
  | VaultSecurityOverflow
  | VaultSecurityUnderflow
  | VaultSlashUnderflow
  | VaultRewardFeeIsZero
  | VaultRewardFeeDeltaTooLarge
  | VaultStakerWithdrawalTicketNotWithdrawable
  | VaultStakerWithdrawalTicketInvalidStaker
  | VaultEnqueueWithdrawalAmountZero
  | AccountNotFound
  | TokenCpiFailed (e : TokenError)
  deriving DecidableEq, Repr

abbrev VaultResult (α : Type) := Except VaultError α

/-- Checked `u64` addition (`overflow-checks = true` + `.checked_add`). -/
@[inline] def checkedAddU64 (a b : Nat) : VaultResult Nat :=
  if a + b ≤ MAX_U64 then .ok (a + b) else .error .VaultOverflow

/-- Checked `u64` subtraction (`.checked_sub`). -/
@[inline] def checkedSubU64 (a b : Nat) : VaultResult Nat :=
  if b ≤ a then .ok (a - b) else .error .VaultUnderflow

/-- Checked `u128 -> u64` conversion (`.try_into().ok()`). -/
@[inline] def toU64 (x : Nat) : VaultResult Nat :=
  if x ≤ MAX_U64 then .ok x else .error .VaultOverflow

/-- Helper: `checkedSubU64 a b = .ok c` implies `b ≤ a ∧ c = a - b`. -/
theorem checkedSubU64_eq_ok {a b c : Nat} (h : checkedSubU64 a b = .ok c) :
    b ≤ a ∧ c = a - b := by
  unfold checkedSubU64 at h
  split at h
  · injection h with he; exact ⟨by assumption, he.symm⟩
  · cases h

/-- Helper: `checkedAddU64 a b = .ok c` implies `c = a + b`. -/
theorem checkedAddU64_eq_ok {a b c : Nat} (h : checkedAddU64 a b = .ok c) :
    c = a + b := by
  unfold checkedAddU64 at h
  split at h
  · injection h with he; exact he.symm
  · cases h

/-- Helper: `toU64 x = .ok y` implies `y = x`. -/
theorem toU64_eq_ok {x y : Nat} (h : toU64 x = .ok y) : y = x := by
  unfold toU64 at h
  split at h
  · injection h with he; exact he.symm
  · cases h

/-! ### 1. `DelegationState` (`vault_core/src/delegation_state.rs`) -/

/-- Exact 1:1 model of `DelegationState` (`vault_core/src/delegation_state.rs:13-25`). -/
structure DelegationState where
  stakedAmount             : Nat
  enqueuedForCooldownAmount : Nat
  coolingDownAmount        : Nat
  deriving DecidableEq, Repr, Inhabited

namespace DelegationState

/-- `DelegationState::total_security` (`delegation_state.rs:112-121`). -/
def totalSecurity (d : DelegationState) : VaultResult Nat :=
  if d.stakedAmount + d.enqueuedForCooldownAmount ≤ MAX_U64 then
    if d.stakedAmount + d.enqueuedForCooldownAmount + d.coolingDownAmount ≤ MAX_U64 then
      .ok (d.stakedAmount + d.enqueuedForCooldownAmount + d.coolingDownAmount)
    else .error .VaultSecurityOverflow
  else .error .VaultSecurityOverflow

/-- Unchecked mathematical sum of all three buckets. -/
@[inline] def totalSecurityNat (d : DelegationState) : Nat :=
  d.stakedAmount + d.enqueuedForCooldownAmount + d.coolingDownAmount

/-- `DelegationState::update` (`delegation_state.rs:124-127`). -/
def update (d : DelegationState) : DelegationState :=
  { stakedAmount := d.stakedAmount
    enqueuedForCooldownAmount := 0
    coolingDownAmount := d.enqueuedForCooldownAmount }

/-- `DelegationState::delegate` (`delegation_state.rs:214-226`). -/
def delegate (d : DelegationState) (amount : Nat) : VaultResult DelegationState :=
  if amount = 0 then .error .VaultDelegationZero
  else if d.stakedAmount + amount ≤ MAX_U64 then
    .ok { d with stakedAmount := d.stakedAmount + amount }
  else .error .VaultSecurityOverflow

/-- `DelegationState::cooldown` (`delegation_state.rs:192-211`). -/
def cooldown (d : DelegationState) (amount : Nat) : VaultResult DelegationState :=
  if amount = 0 then .error .VaultCooldownZero
  else if d.stakedAmount < amount then .error .VaultSecurityUnderflow
  else if d.enqueuedForCooldownAmount + amount > MAX_U64 then .error .VaultSecurityOverflow
  else
    .ok { d with
      stakedAmount := d.stakedAmount - amount
      enqueuedForCooldownAmount := d.enqueuedForCooldownAmount + amount }

/-- `DelegationState::slash` (`delegation_state.rs:142-188`). -/
def slash (d : DelegationState) (slashAmount : Nat) : VaultResult DelegationState := do
  let total ← d.totalSecurity
  if slashAmount > total then
    .error .VaultSlashUnderflow
  else
    let s1 := Nat.min d.stakedAmount slashAmount
    let rem1 := slashAmount - s1
    let s2 := Nat.min d.enqueuedForCooldownAmount rem1
    let rem2 := rem1 - s2
    let s3 := Nat.min d.coolingDownAmount rem2
    .ok {
      stakedAmount := d.stakedAmount - s1
      enqueuedForCooldownAmount := d.enqueuedForCooldownAmount - s2
      coolingDownAmount := d.coolingDownAmount - s3
    }

/-- **Theorem**: `DelegationState::cooldown` preserves `totalSecurityNat` identically. -/
theorem cooldown_preserves_totalSecurity {d d' : DelegationState} {amount : Nat}
    (h : d.cooldown amount = .ok d') :
    d'.totalSecurityNat = d.totalSecurityNat := by
  unfold cooldown at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  injection h with hd'
  subst hd'
  simp [totalSecurityNat]
  omega

/-- Helper: `totalSecurity = .ok t` implies `t = totalSecurityNat`. -/
theorem totalSecurity_eq_nat {d : DelegationState} {t : Nat}
    (h : d.totalSecurity = .ok t) : t = d.totalSecurityNat := by
  unfold totalSecurity at h
  split at h
  · split at h
    · injection h with he; simp [totalSecurityNat, ← he]
    · cases h
  · cases h

/-- **Theorem**: `DelegationState::slash` reduces `totalSecurityNat` by exact `slashAmount`. -/
theorem slash_reduces_totalSecurity {d d' : DelegationState} {slashAmount : Nat}
    (h : d.slash slashAmount = .ok d') :
    d'.totalSecurityNat = d.totalSecurityNat - slashAmount := by
  unfold slash at h
  dsimp only [bind, Except.bind] at h
  cases hts : d.totalSecurity with
  | error e => rw [hts] at h; cases h
  | ok total =>
    rw [hts] at h; dsimp only at h
    have hEq : total = d.totalSecurityNat := totalSecurity_eq_nat hts
    split at h
    · cases h
    · injection h with hd'
      subst hd'
      simp only [totalSecurityNat, Nat.min_def] at *
      split <;> split <;> split <;> omega

end DelegationState

/-! ### 2. `VaultConfig`, `Vault`, and `WithdrawalTicket` -/

/-- `Config` (`vault_core/src/config.rs:25-61`). -/
structure VaultConfig where
  epochLength      : Nat
  programFeeBps    : Nat
  programFeeWallet : Pubkey
  deriving DecidableEq, Repr, Inhabited

/-- `Config::calculate_program_fee` (`vault_core/src/config.rs:171-178`). -/
def calculateProgramFee (programFeeBps vrtAmount : Nat) : VaultResult Nat :=
  toU64 (divCeil (vrtAmount * programFeeBps) MAX_BPS)

/-- `MintSummary` (`vault_core/src/vault.rs:29-32`). -/
structure MintSummary where
  vrtToDepositor : Nat
  vrtToFeeWallet : Nat
  deriving DecidableEq, Repr

/-- `BurnSummary` (`vault_core/src/vault.rs:17-26`). -/
structure BurnSummary where
  vaultFeeAmount   : Nat
  programFeeAmount : Nat
  burnAmount       : Nat
  outAmount        : Nat
  deriving DecidableEq, Repr

/-- `Vault` (`vault_core/src/vault.rs:36-158`). -/
structure Vault where
  vrtMint                    : Pubkey
  supportedMint              : Pubkey
  vaultStAccount             : Pubkey
  feeWallet                  : Pubkey
  vrtSupply                  : Nat
  tokensDeposited            : Nat
  depositCapacity            : Nat
  delegationState            : DelegationState
  vrtEnqueuedForCooldown     : Nat
  vrtCoolingDown             : Nat
  vrtReadyToClaim            : Nat
  depositFeeBps              : Nat
  withdrawalFeeBps           : Nat
  rewardFeeBps               : Nat
  programFeeBps              : Nat
  isPaused                   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `VaultStakerWithdrawalTicket` (`vault_core/src/vault_staker_withdrawal_ticket.rs:16-37`). -/
structure WithdrawalTicket where
  vault        : Pubkey
  staker       : Pubkey
  vrtAmount    : Nat
  slotUnstaked : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Vault

/-- `Vault::calculate_vrt_mint_amount` (`vault.rs:933-943`). -/
def calculateVrtMintAmount (v : Vault) (amount : Nat) : VaultResult Nat :=
  if v.tokensDeposited = 0 then
    .ok amount
  else
    toU64 ((amount * v.vrtSupply) / v.tokensDeposited)

/-- `Vault::calculate_deposit_fee` (`vault.rs:946-953`). -/
def calculateDepositFee (v : Vault) (vrtAmount : Nat) : VaultResult Nat :=
  toU64 (divCeil (vrtAmount * v.depositFeeBps) MAX_BPS)

/-- `Vault::calculate_withdrawal_fee` (`vault.rs:956-963`). -/
def calculateWithdrawalFee (v : Vault) (vrtAmount : Nat) : VaultResult Nat :=
  toU64 (divCeil (vrtAmount * v.withdrawalFeeBps) MAX_BPS)

/-- `Vault::calculate_st_reward_fee` (`vault.rs:839-853`). -/
def calculateStRewardFee (v : Vault) (newStSupply : Nat) : VaultResult Nat :=
  let stRewards := newStSupply - v.tokensDeposited
  if stRewards = 0 then .ok 0
  else toU64 (divCeil (stRewards * v.rewardFeeBps) MAX_BPS)

/-- `Vault::check_reward_fee_effective_rate` (`vault.rs:856-928`). -/
def checkRewardFeeEffectiveRate (v : Vault) (stRewards vrtRewardFee maxDeltaBps : Nat) :
    VaultResult Unit :=
  if maxDeltaBps > MAX_BPS then
    .error .VaultFeeCapExceeded
  else if (stRewards = 0 || v.rewardFeeBps = 0) && vrtRewardFee = 0 then
    .ok ()
  else if vrtRewardFee = 0 then
    .error .VaultRewardFeeIsZero
  else if v.vrtSupply = 0 then
    .error .VaultOverflow
  else
    let stVrtRatio := (v.tokensDeposited * MAX_BPS) / v.vrtSupply
    if stVrtRatio = 0 then
      .error .VaultOverflow
    else
      let rewardsInVrt := (stRewards * MAX_BPS) / stVrtRatio
      if rewardsInVrt = 0 then
        .error .VaultOverflow
      else
        let eff := (vrtRewardFee * MAX_BPS) / rewardsInVrt
        if eff > 65535 then
          .error .VaultOverflow
        else
          let delta := if eff > v.rewardFeeBps then eff - v.rewardFeeBps else v.rewardFeeBps - eff
          if delta > maxDeltaBps then
            .error .VaultRewardFeeDeltaTooLarge
          else
            .ok ()

/-- `Vault::mint_with_fee` (`vault.rs:965-1010`). -/
def mintWithFee (v : Vault) (amountIn minAmountOut : Nat) : VaultResult (Vault × MintSummary) := do
  if amountIn = 0 then
    .error .VaultMintZero
  else
    let afterDep ← checkedAddU64 v.tokensDeposited amountIn
    if afterDep > v.depositCapacity then
      .error .VaultCapacityExceeded
    else
      let vrtMintAmount ← v.calculateVrtMintAmount amountIn
      let vrtToFeeWallet ← v.calculateDepositFee vrtMintAmount
      let vrtToDepositor ← checkedSubU64 vrtMintAmount vrtToFeeWallet
      if vrtToDepositor < minAmountOut then
        .error .SlippageError
      else
        let newSupply ← checkedAddU64 v.vrtSupply vrtMintAmount
        .ok ({ v with vrtSupply := newSupply, tokensDeposited := afterDep },
             { vrtToDepositor, vrtToFeeWallet })

/-- `Vault::calculate_burn_summary` tail after fee capping (`vault.rs:1033-1057`). -/
def finishBurnSummary (v : Vault) (isProgramFeeWallet isVaultFeeWallet : Bool)
    (amountIn progFee0 vaultFee1 : Nat) : VaultResult BurnSummary := do
  let programFeeAmount := if isProgramFeeWallet then 0 else progFee0
  let vaultFeeAmount   := if isVaultFeeWallet   then 0 else vaultFee1
  let tmp ← checkedSubU64 amountIn programFeeAmount
  let burnAmount ← checkedSubU64 tmp vaultFeeAmount
  if v.vrtSupply = 0 then
    .error .VaultOverflow
  else
    let outAmount ← toU64 ((burnAmount * v.tokensDeposited) / v.vrtSupply)
    .ok { vaultFeeAmount, programFeeAmount, burnAmount, outAmount }

/-- `Vault::calculate_burn_summary` (`vault.rs:1012-1058`). -/
def calculateBurnSummary (v : Vault) (isProgramFeeWallet isVaultFeeWallet : Bool)
    (amountIn : Nat) : VaultResult BurnSummary := do
  let progFee0 ← calculateProgramFee v.programFeeBps amountIn
  let vaultFee0 ← v.calculateWithdrawalFee amountIn
  let sumFee ← checkedAddU64 progFee0 vaultFee0
  if sumFee > amountIn then
    let vaultFee1 ← checkedSubU64 amountIn progFee0
    v.finishBurnSummary isProgramFeeWallet isVaultFeeWallet amountIn progFee0 vaultFee1
  else
    v.finishBurnSummary isProgramFeeWallet isVaultFeeWallet amountIn progFee0 vaultFee0

/-- `Vault::burn_with_fee` (`vault.rs:1060-1113`). -/
def burnWithFee (v : Vault) (isProgramFeeWallet isVaultFeeWallet : Bool)
    (amountIn : Nat) : VaultResult (Vault × BurnSummary) := do
  if amountIn = 0 then
    .error .VaultBurnZero
  else if amountIn > v.vrtSupply then
    .error .VaultInsufficientFunds
  else
    let bs ← v.calculateBurnSummary isProgramFeeWallet isVaultFeeWallet amountIn
    let totalSec ← v.delegationState.totalSecurity
    let maxWithdrawable ← checkedSubU64 v.tokensDeposited totalSec
    if bs.outAmount > maxWithdrawable then
      .error .VaultUnderflow
    else
      let newSupply ← checkedSubU64 v.vrtSupply bs.burnAmount
      let newDeposited ← checkedSubU64 v.tokensDeposited bs.outAmount
      .ok ({ v with vrtSupply := newSupply, tokensDeposited := newDeposited }, bs)

/--
  `Vault::calculate_supported_assets_requested_for_withdrawal` (`vault.rs:1117-1133`).
  NOTE: Faithfully models line 1130's hardcoded `(false, false)` fee-wallet flags!
-/
def calculateSupportedAssetsRequestedForWithdrawal (v : Vault) : VaultResult Nat := do
  if v.vrtSupply = 0 then
    .ok 0
  else
    let r1 ← checkedAddU64 v.vrtEnqueuedForCooldown v.vrtCoolingDown
    let vrtReserve ← checkedAddU64 r1 v.vrtReadyToClaim
    let bs ← v.calculateBurnSummary false false vrtReserve
    .ok bs.outAmount

/-- `Vault::delegate` (`vault.rs:1200-1228`). -/
def delegate (v : Vault) (amount : Nat) : VaultResult Vault := do
  if amount = 0 then
    .error .VaultDelegationZero
  else if v.tokensDeposited = 0 || v.vrtSupply = 0 then
    .error .VaultUnderflow
  else
    let reserved ← v.calculateSupportedAssetsRequestedForWithdrawal
    let totalSec ← v.delegationState.totalSecurity
    let rem1 ← checkedSubU64 v.tokensDeposited totalSec
    let avail ← checkedSubU64 rem1 reserved
    if amount > avail then
      .error .VaultInsufficientFunds
    else
      let ds' ← v.delegationState.delegate amount
      .ok { v with delegationState := ds' }

/-- Single epoch shift of the VRT withdrawal queue (`close_update_state_tracker.rs:80-84`). -/
def epochShiftVrtQueueOnce (v : Vault) : VaultResult Vault := do
  let ready' ← checkedAddU64 v.vrtReadyToClaim v.vrtCoolingDown
  .ok { v with
    vrtReadyToClaim := ready'
    vrtCoolingDown := v.vrtEnqueuedForCooldown
    vrtEnqueuedForCooldown := 0 }

/-- Total VRT tracked across the three withdrawal queue buckets. -/
@[inline] def totalQueuedVrt (v : Vault) : Nat :=
  v.vrtEnqueuedForCooldown + v.vrtCoolingDown + v.vrtReadyToClaim

end Vault

/-! ### 3. Core Mathematical Invariants (PROVED) -/

/--
  **Theorem 1 (`mint_with_fee` Share Conservation & Non-Decreasing Share Price)**:
  For any valid `mint_with_fee` on a vault with `tokensDeposited > 0`:
    1. Exact VRT conservation: `vrtToDepositor + vrtToFeeWallet = vrtSupply' - vrtSupply`.
    2. Exact deposit accounting: `tokensDeposited' = tokensDeposited + amountIn`.
    3. Rounding strictly favors the vault (share price never decreases):
       `tokensDeposited' * vrtSupply ≥ tokensDeposited * vrtSupply'`.
-/
theorem mintWithFee_conserves_vrt_and_share_price
    {v v' : Vault} {amountIn minOut : Nat} {ms : MintSummary}
    (hPos : v.tokensDeposited > 0)
    (hOk  : v.mintWithFee amountIn minOut = .ok (v', ms)) :
    v'.vrtSupply = v.vrtSupply + (ms.vrtToDepositor + ms.vrtToFeeWallet) ∧
    v'.tokensDeposited = v.tokensDeposited + amountIn ∧
    v'.tokensDeposited * v.vrtSupply ≥ v.tokensDeposited * v'.vrtSupply := by
  unfold Vault.mintWithFee at hOk
  dsimp only [bind, Except.bind] at hOk
  split at hOk; · cases hOk
  cases hDep : checkedAddU64 v.tokensDeposited amountIn with
  | error e => rw [hDep] at hOk; cases hOk
  | ok afterDep =>
    rw [hDep] at hOk; dsimp only at hOk
    have hDepEq : afterDep = v.tokensDeposited + amountIn := by
      unfold checkedAddU64 at hDep; split at hDep <;> simp_all
    split at hOk; · cases hOk
    cases hMint : v.calculateVrtMintAmount amountIn with
    | error e => rw [hMint] at hOk; cases hOk
    | ok vrtMintAmount =>
      rw [hMint] at hOk; dsimp only at hOk
      have hMintEq : vrtMintAmount = (amountIn * v.vrtSupply) / v.tokensDeposited := by
        unfold Vault.calculateVrtMintAmount toU64 at hMint
        have hNe0 : v.tokensDeposited ≠ 0 := Nat.ne_of_gt hPos
        simp [hNe0] at hMint
        split at hMint <;> simp_all
      cases hFee : v.calculateDepositFee vrtMintAmount with
      | error e => rw [hFee] at hOk; cases hOk
      | ok vrtToFeeWallet =>
        rw [hFee] at hOk; dsimp only at hOk
        cases hSub : checkedSubU64 vrtMintAmount vrtToFeeWallet with
        | error e => rw [hSub] at hOk; cases hOk
        | ok vrtToDepositor =>
          rw [hSub] at hOk; dsimp only at hOk
          have hSubEq : vrtToFeeWallet ≤ vrtMintAmount ∧ vrtToDepositor = vrtMintAmount - vrtToFeeWallet := by
            unfold checkedSubU64 at hSub; split at hSub
            · injection hSub with hs; exact ⟨by assumption, hs.symm⟩
            · cases hSub
          split at hOk; · cases hOk
          cases hSup : checkedAddU64 v.vrtSupply vrtMintAmount with
          | error e => rw [hSup] at hOk; cases hOk
          | ok newSupply =>
            rw [hSup] at hOk; dsimp only at hOk
            have hSupEq : newSupply = v.vrtSupply + vrtMintAmount := by
              unfold checkedAddU64 at hSup; split at hSup <;> simp_all
            injection hOk with hPair
            injection hPair with hv' hms
            subst hv' hms
            refine ⟨by simp [hSupEq, hSubEq.2]; omega, by simp [hDepEq], ?_⟩
            simp only [hDepEq, hSupEq, hMintEq]
            have hDiv : ((amountIn * v.vrtSupply) / v.tokensDeposited) * v.tokensDeposited ≤
                        amountIn * v.vrtSupply := Nat.div_mul_le_self _ _
            have h1 : (v.tokensDeposited + amountIn) * v.vrtSupply =
                      v.tokensDeposited * v.vrtSupply + amountIn * v.vrtSupply :=
              Nat.add_mul v.tokensDeposited amountIn v.vrtSupply
            have h2 : v.tokensDeposited * (v.vrtSupply + (amountIn * v.vrtSupply) / v.tokensDeposited) =
                      v.tokensDeposited * v.vrtSupply +
                      v.tokensDeposited * ((amountIn * v.vrtSupply) / v.tokensDeposited) :=
              Nat.mul_add v.tokensDeposited v.vrtSupply _
            rw [h1, h2]
            have hComm : v.tokensDeposited * ((amountIn * v.vrtSupply) / v.tokensDeposited) =
                         ((amountIn * v.vrtSupply) / v.tokensDeposited) * v.tokensDeposited :=
              Nat.mul_comm _ _
            omega

theorem finishBurnSummary_props
    {v : Vault} {isProg isVault : Bool} {amountIn pf0 vf1 : Nat} {b : BurnSummary}
    (h : v.finishBurnSummary isProg isVault amountIn pf0 vf1 = .ok b) :
    b.programFeeAmount + b.vaultFeeAmount + b.burnAmount = amountIn ∧
    b.outAmount = (b.burnAmount * v.tokensDeposited) / v.vrtSupply := by
  unfold Vault.finishBurnSummary at h
  dsimp only [bind, Except.bind] at h
  cases htmp : checkedSubU64 amountIn (if isProg = true then 0 else pf0) with
  | error e => rw [htmp] at h; cases h
  | ok tmp =>
    rw [htmp] at h; dsimp only at h
    have hTmpEq := checkedSubU64_eq_ok htmp
    cases hba : checkedSubU64 tmp (if isVault = true then 0 else vf1) with
    | error e => rw [hba] at h; cases h
    | ok ba =>
      rw [hba] at h; dsimp only at h
      have hBaEq := checkedSubU64_eq_ok hba
      split at h; · cases h
      cases hoa : toU64 (ba * v.tokensDeposited / v.vrtSupply) with
      | error e => rw [hoa] at h; cases h
      | ok oa =>
        rw [hoa] at h; dsimp only at h
        have hOaEq := toU64_eq_ok hoa
        injection h with hb'
        subst hb'
        exact ⟨by simp only; omega, by simp only [hOaEq]⟩

theorem calculateBurnSummary_props
    {v : Vault} {isProg isVault : Bool} {amountIn : Nat} {b : BurnSummary}
    (hbs : v.calculateBurnSummary isProg isVault amountIn = .ok b) :
    b.programFeeAmount + b.vaultFeeAmount + b.burnAmount = amountIn ∧
    b.outAmount = (b.burnAmount * v.tokensDeposited) / v.vrtSupply := by
  unfold Vault.calculateBurnSummary at hbs
  dsimp only [bind, Except.bind] at hbs
  cases hp : calculateProgramFee v.programFeeBps amountIn with
  | error e => rw [hp] at hbs; cases hbs
  | ok pf0 =>
    rw [hp] at hbs; dsimp only at hbs
    cases hvf : v.calculateWithdrawalFee amountIn with
    | error e => rw [hvf] at hbs; cases hbs
    | ok vf0 =>
      rw [hvf] at hbs; dsimp only at hbs
      cases hsum : checkedAddU64 pf0 vf0 with
      | error e => rw [hsum] at hbs; cases hbs
      | ok sf =>
        rw [hsum] at hbs; dsimp only at hbs
        split at hbs
        · cases hvf1 : checkedSubU64 amountIn pf0 with
          | error e => rw [hvf1] at hbs; cases hbs
          | ok vf1 => rw [hvf1] at hbs; dsimp only at hbs; exact finishBurnSummary_props hbs
        · exact finishBurnSummary_props hbs

theorem burnWithFee_conserves_vrt_and_solvency
    {v v' : Vault} {isProg isVault : Bool} {amountIn : Nat} {bs : BurnSummary}
    (hOk : v.burnWithFee isProg isVault amountIn = .ok (v', bs)) :
    bs.programFeeAmount + bs.vaultFeeAmount + bs.burnAmount = amountIn ∧
    v'.vrtSupply = v.vrtSupply - bs.burnAmount ∧
    v'.tokensDeposited = v.tokensDeposited - bs.outAmount ∧
    v'.delegationState.totalSecurityNat ≤ v'.tokensDeposited ∧
    v'.tokensDeposited * v.vrtSupply ≥ v.tokensDeposited * v'.vrtSupply := by
  unfold Vault.burnWithFee at hOk
  dsimp only [bind, Except.bind] at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hbs : v.calculateBurnSummary isProg isVault amountIn with
  | error e => rw [hbs] at hOk; cases hOk
  | ok b =>
    rw [hbs] at hOk; dsimp only at hOk
    obtain ⟨hFeeSum, hOutEq⟩ := calculateBurnSummary_props hbs
    cases hts : v.delegationState.totalSecurity with
    | error e => rw [hts] at hOk; cases hOk
    | ok tsec =>
      rw [hts] at hOk; dsimp only at hOk
      have hTsecEq : tsec = v.delegationState.totalSecurityNat :=
        DelegationState.totalSecurity_eq_nat hts
      cases hMaxW : checkedSubU64 v.tokensDeposited tsec with
      | error e => rw [hMaxW] at hOk; cases hOk
      | ok maxW =>
        rw [hMaxW] at hOk; dsimp only at hOk
        have hMaxWEq : tsec ≤ v.tokensDeposited ∧ maxW = v.tokensDeposited - tsec := by
          unfold checkedSubU64 at hMaxW; split at hMaxW
          · injection hMaxW with h; exact ⟨by assumption, h.symm⟩
          · cases hMaxW
        split at hOk; · cases hOk
        cases hSup : checkedSubU64 v.vrtSupply b.burnAmount with
        | error e => rw [hSup] at hOk; cases hOk
        | ok newSupply =>
          rw [hSup] at hOk; dsimp only at hOk
          have hSupEq : b.burnAmount ≤ v.vrtSupply ∧ newSupply = v.vrtSupply - b.burnAmount := by
            unfold checkedSubU64 at hSup; split at hSup
            · injection hSup with h; exact ⟨by assumption, h.symm⟩
            · cases hSup
          cases hDep : checkedSubU64 v.tokensDeposited b.outAmount with
          | error e => rw [hDep] at hOk; cases hOk
          | ok newDep =>
            rw [hDep] at hOk; dsimp only at hOk
            have hDepEq : b.outAmount ≤ v.tokensDeposited ∧ newDep = v.tokensDeposited - b.outAmount := by
              unfold checkedSubU64 at hDep; split at hDep
              · injection hDep with h; exact ⟨by assumption, h.symm⟩
              · cases hDep
            injection hOk with hPair
            injection hPair with hv' hbeq
            subst hv' hbeq
            refine ⟨hFeeSum, hSupEq.2, hDepEq.2, ?_, ?_⟩
            · simp only; omega
            · simp only [hDepEq.2, hSupEq.2, hOutEq]
              have hDiv : ((b.burnAmount * v.tokensDeposited) / v.vrtSupply) * v.vrtSupply ≤
                          b.burnAmount * v.tokensDeposited := Nat.div_mul_le_self _ _
              have h1 : (v.tokensDeposited - (b.burnAmount * v.tokensDeposited) / v.vrtSupply) * v.vrtSupply =
                        v.tokensDeposited * v.vrtSupply -
                        ((b.burnAmount * v.tokensDeposited) / v.vrtSupply) * v.vrtSupply :=
                Nat.sub_mul v.tokensDeposited _ v.vrtSupply
              have h2 : v.tokensDeposited * (v.vrtSupply - b.burnAmount) =
                        v.tokensDeposited * v.vrtSupply - v.tokensDeposited * b.burnAmount :=
                Nat.mul_sub v.tokensDeposited v.vrtSupply b.burnAmount
              have hComm : v.tokensDeposited * b.burnAmount = b.burnAmount * v.tokensDeposited :=
                Nat.mul_comm _ _
              rw [h1, h2, hComm]
              omega

/-- **Theorem 3 (`epochShiftVrtQueueOnce` Queue Conservation)**:
    Shifting the VRT withdrawal queue across an epoch preserves `totalQueuedVrt`. -/
theorem epochShiftVrtQueueOnce_conserves_queue {v v' : Vault}
    (hOk : v.epochShiftVrtQueueOnce = .ok v') :
    v'.totalQueuedVrt = v.totalQueuedVrt := by
  unfold Vault.epochShiftVrtQueueOnce at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hAdd : checkedAddU64 v.vrtReadyToClaim v.vrtCoolingDown with
  | error e => rw [hAdd] at hOk; cases hOk
  | ok ready' =>
    rw [hAdd] at hOk; dsimp only at hOk
    have hEq : ready' = v.vrtReadyToClaim + v.vrtCoolingDown := by
      unfold checkedAddU64 at hAdd; split at hAdd <;> simp_all
    injection hOk with hv'
    subst hv'
    simp [Vault.totalQueuedVrt, hEq]
    omega

/-- **Theorem 4 (`Vault::delegate` Preserves Solvency)**:
    `vault.delegate amount` preserves `delegationState.totalSecurityNat ≤ tokensDeposited`. -/
theorem delegate_preserves_solvency {v v' : Vault} {amount : Nat}
    (hOk : v.delegate amount = .ok v') :
    v'.delegationState.totalSecurityNat ≤ v'.tokensDeposited := by
  unfold Vault.delegate at hOk
  dsimp only [bind, Except.bind] at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hres : v.calculateSupportedAssetsRequestedForWithdrawal with
  | error e => rw [hres] at hOk; cases hOk
  | ok res =>
    rw [hres] at hOk; dsimp only at hOk
    cases hts : v.delegationState.totalSecurity with
    | error e => rw [hts] at hOk; cases hOk
    | ok tsec =>
      rw [hts] at hOk; dsimp only at hOk
      have hTsecEq : tsec = v.delegationState.totalSecurityNat :=
        DelegationState.totalSecurity_eq_nat hts
      cases hr1 : checkedSubU64 v.tokensDeposited tsec with
      | error e => rw [hr1] at hOk; cases hOk
      | ok rem1 =>
        rw [hr1] at hOk; dsimp only at hOk
        have hr1Eq : tsec ≤ v.tokensDeposited ∧ rem1 = v.tokensDeposited - tsec := by
          unfold checkedSubU64 at hr1; split at hr1
          · injection hr1 with h; exact ⟨by assumption, h.symm⟩
          · cases hr1
        cases hav : checkedSubU64 rem1 res with
        | error e => rw [hav] at hOk; cases hOk
        | ok avail =>
          rw [hav] at hOk; dsimp only at hOk
          have havEq : res ≤ rem1 ∧ avail = rem1 - res := by
            unfold checkedSubU64 at hav; split at hav
            · injection hav with h; exact ⟨by assumption, h.symm⟩
            · cases hav
          split at hOk; · cases hOk
          cases hds : v.delegationState.delegate amount with
          | error e => rw [hds] at hOk; cases hOk
          | ok ds' =>
            rw [hds] at hOk; dsimp only at hOk
            injection hOk with hv'
            subst hv'
            unfold DelegationState.delegate at hds
            split at hds; · cases hds
            split at hds
            · injection hds with hd'; subst hd'
              simp [DelegationState.totalSecurityNat] at *
              omega
            · cases hds

/-! ### 4. Full Vault Protocol State & Transition System -/

/-- Protocol-wide state for Jito Restaking Vault Program + SPL Token ledger. -/
structure JitoVaultState where
  config  : VaultConfig
  vaults  : Pubkey → Option Vault
  tickets : Pubkey → Option WithdrawalTicket
  tokens  : TokenState

namespace JitoVaultState

@[inline] def setVault (s : JitoVaultState) (pk : Pubkey) (v : Vault) : JitoVaultState :=
  { s with vaults := fun k => if k = pk then some v else s.vaults k }

@[inline] def setTicket (s : JitoVaultState) (pk : Pubkey) (t : WithdrawalTicket) : JitoVaultState :=
  { s with tickets := fun k => if k = pk then some t else s.tickets k }

@[inline] def deleteTicket (s : JitoVaultState) (pk : Pubkey) : JitoVaultState :=
  { s with tickets := fun k => if k = pk then none else s.tickets k }

end JitoVaultState

/-- Lift `TokenResult` into `VaultResult`. -/
@[inline] def liftToken {α : Type} : TokenResult α → VaultResult α
  | .ok x    => .ok x
  | .error e => .error (.TokenCpiFailed e)

/-- Core Jito Vault instructions modeled 1:1. -/
inductive VaultAction where
  | mintTo
      (vaultPk depositor depositorSt vaultSt depositorVrt vaultFeeVrt : Pubkey)
      (amountIn minAmountOut stDecimals : Nat)
  | enqueueWithdrawal
      (vaultPk ticketPk ticketVrt staker stakerVrt : Pubkey)
      (vrtAmount slot vrtDecimals : Nat)
  | changeWithdrawalTicketOwner
      (vaultPk ticketPk oldOwner newOwner : Pubkey)
  | burnWithdrawalTicket
      (vaultPk vaultSt ticketPk ticketVrt staker stakerSt vaultFeeVrt programFeeVrt : Pubkey)
      (stDecimals vrtDecimals : Nat)
  | addDelegation
      (vaultPk : Pubkey) (amount : Nat)
  | cooldownDelegation
      (vaultPk : Pubkey) (amount : Nat)
  | closeUpdateStateTracker
      (vaultPk : Pubkey)

/--
  1:1 transition semantics for `jito-vault-program`.
  Crucially enforces legacy `TokenProgramKind.splToken` (`core/src/loader.rs:71-78`)
  on EVERY SPL Token CPI, and mirrors the EXACT guards present (and absent!) in Rust:
    - `mintTo` checks `depositor ≠ vaultPk` & `depositorSt ≠ vaultSt` (`mint_to.rs:79-90`).
    - `changeWithdrawalTicketOwner` does NOT check `newOwner ≠ vaultPk` (`change_withdrawal_ticket_owner.rs:38`).
    - `burnWithdrawalTicket` does NOT check `staker ≠ vaultPk` or `stakerSt ≠ vaultSt` (`burn_withdrawal_ticket.rs:43-47`).
-/
def stepVault (s : JitoVaultState) : VaultAction → VaultResult JitoVaultState
  | .mintTo vaultPk depositor depositorSt vaultSt depositorVrt vaultFeeVrt amountIn minOut stDec => do
      let v ← match s.vaults vaultPk with | some v => .ok v | none => .error .AccountNotFound
      if v.isPaused then .error .VaultIsPaused
      else if depositor = vaultPk then .error .InvalidDepositor
      else if depositorSt = vaultSt then .error .InvalidDepositTokenAccount
      else if vaultSt ≠ v.vaultStAccount then .error .InvalidDepositTokenAccount
      else
        let (v', ms) ← v.mintWithFee amountIn minOut
        if ms.vrtToDepositor = 0 then .error .VrtOutCannotBeZero
        else
          let out1 ← liftToken (transferChecked s.tokens .splToken
              depositorSt v.supportedMint vaultSt depositor true amountIn stDec)
          let ts2 ← liftToken (mintTo out1.newState .splToken
              v.vrtMint depositorVrt vaultPk true ms.vrtToDepositor)
          let ts3 ← liftToken (mintTo ts2 .splToken
              v.vrtMint vaultFeeVrt vaultPk true ms.vrtToFeeWallet)
          .ok { (s.setVault vaultPk v') with tokens := ts3 }

  | .enqueueWithdrawal vaultPk ticketPk ticketVrt staker stakerVrt vrtAmount slot vrtDec => do
      let v ← match s.vaults vaultPk with | some v => .ok v | none => .error .AccountNotFound
      if v.isPaused then .error .VaultIsPaused
      else if vrtAmount = 0 then .error .VaultEnqueueWithdrawalAmountZero
      else
        let enq' ← checkedAddU64 v.vrtEnqueuedForCooldown vrtAmount
        let v' : Vault := { v with vrtEnqueuedForCooldown := enq' }
        let out1 ← liftToken (transferChecked s.tokens .splToken
            stakerVrt v.vrtMint ticketVrt staker true vrtAmount vrtDec)
        let ticket : WithdrawalTicket := {
          vault := vaultPk, staker := staker, vrtAmount := vrtAmount, slotUnstaked := slot
        }
        .ok { ((s.setVault vaultPk v').setTicket ticketPk ticket) with tokens := out1.newState }

  | .changeWithdrawalTicketOwner vaultPk ticketPk oldOwner newOwner => do
      let v ← match s.vaults vaultPk with | some v => .ok v | none => .error .AccountNotFound
      let t ← match s.tickets ticketPk with | some t => .ok t | none => .error .AccountNotFound
      if v.isPaused then .error .VaultIsPaused
      else if t.vault ≠ vaultPk then .error .AccountNotFound
      else if t.staker ≠ oldOwner then .error .VaultStakerWithdrawalTicketInvalidStaker
      else
        .ok (s.setTicket ticketPk { t with staker := newOwner })

  | .burnWithdrawalTicket vaultPk vaultSt ticketPk ticketVrt staker stakerSt
      vaultFeeVrt programFeeVrt stDec vrtDec => do
      let v ← match s.vaults vaultPk with | some v => .ok v | none => .error .AccountNotFound
      let t ← match s.tickets ticketPk with | some t => .ok t | none => .error .AccountNotFound
      if v.isPaused then .error .VaultIsPaused
      else if t.vault ≠ vaultPk then .error .AccountNotFound
      else if vaultSt ≠ v.vaultStAccount then .error .InvalidDepositTokenAccount
      else if t.staker ≠ staker then .error .VaultStakerWithdrawalTicketInvalidStaker
      else
        let isProg  := (s.config.programFeeWallet == staker)
        let isVault := (v.feeWallet == staker)
        let (v1, bs) ← v.burnWithFee isProg isVault t.vrtAmount
        let ready' ← checkedSubU64 v1.vrtReadyToClaim t.vrtAmount
        let v2 : Vault := { v1 with vrtReadyToClaim := ready' }
        let out1 ← liftToken (transferChecked s.tokens .splToken
            ticketVrt v.vrtMint vaultFeeVrt ticketPk true bs.vaultFeeAmount vrtDec)
        let out2 ← liftToken (transferChecked out1.newState .splToken
            ticketVrt v.vrtMint programFeeVrt ticketPk true bs.programFeeAmount vrtDec)
        let ts3 ← liftToken (burn out2.newState .splToken
            ticketVrt v.vrtMint ticketPk true bs.burnAmount)
        let out4 ← liftToken (transferChecked ts3 .splToken
            vaultSt v.supportedMint stakerSt vaultPk true bs.outAmount stDec)
        .ok { ((s.setVault vaultPk v2).deleteTicket ticketPk) with tokens := out4.newState }

  | .addDelegation vaultPk amount => do
      let v ← match s.vaults vaultPk with | some v => .ok v | none => .error .AccountNotFound
      if v.isPaused then .error .VaultIsPaused
      else
        let v' ← v.delegate amount
        .ok (s.setVault vaultPk v')

  | .cooldownDelegation vaultPk amount => do
      let v ← match s.vaults vaultPk with | some v => .ok v | none => .error .AccountNotFound
      if v.isPaused then .error .VaultIsPaused
      else
        let ds' ← v.delegationState.cooldown amount
        .ok (s.setVault vaultPk { v with delegationState := ds' })

  | .closeUpdateStateTracker vaultPk => do
      let v ← match s.vaults vaultPk with | some v => .ok v | none => .error .AccountNotFound
      if v.isPaused then .error .VaultIsPaused
      else
        let v' ← v.epochShiftVrtQueueOnce
        .ok (s.setVault vaultPk v')

/-! ### 5. Global Vault Invariant (`VaultInv`) -/

/-- Per-vault solvency, fee-bound, and Tokenkeg-safety invariant. -/
def VaultRecordInv (v : Vault) : Prop :=
  v.depositFeeBps ≤ MAX_BPS ∧
  v.withdrawalFeeBps ≤ MAX_BPS ∧
  v.rewardFeeBps ≤ MAX_BPS ∧
  v.programFeeBps ≤ MAX_BPS ∧
  v.tokensDeposited > 0 ∧
  v.vrtSupply > 0 ∧
  v.delegationState.totalSecurityNat ≤ v.tokensDeposited

/-- Protocol-wide invariant over `JitoVaultState`. -/
def GlobalInv (s : JitoVaultState) : Prop :=
  (∀ pk v, s.vaults pk = some v → VaultRecordInv v) ∧
  (∀ pk v, s.vaults pk = some v →
    ∃ acc, s.tokens.accounts v.vaultStAccount = some acc ∧
           acc.programKind = .splToken ∧
           acc.mint = v.supportedMint ∧
           acc.amount ≥ v.tokensDeposited)

/-! ### 6. Machine-Checked Counterexamples (REAL VULNERABILITIES & EDGE CASES) -/

/--
  **COUNTEREXAMPLE 1 (REAL BUG — Fee-Wallet Withdrawal Under-Reservation DoS)**:
  Exact `file:line`: `vault_core/src/vault.rs:1130` (`calculate_supported_assets_requested_for_withdrawal`)
  hardcodes `self.calculate_burn_summary(false, false, vrt_reserve)`.

  Concrete witness:
    - `tokensDeposited = 10_000`, `vrtSupply = 10_000`, `delegationState = (0, 0, 0)`
    - `withdrawalFeeBps = 1000` (10%), `programFeeBps = 500` (5%)
    - `vrtReadyToClaim = 1_000` (held by `vault.fee_wallet`)

  Machine-checked proof:
    1. `calculateSupportedAssetsRequestedForWithdrawal` returns `850` (reserves only 85%).
    2. `vault.delegate 9150` SUCCEEDS, delegating `9150` ST and leaving `max_withdrawable = 850`.
    3. `vDelegated.burnWithFee false true 1000` (for `vault.fee_wallet`, which is exempt from
       the 10% vault withdrawal fee and therefore needs `outAmount = 950`) REVERTS with
       `VaultError.VaultUnderflow`!
-/
theorem counterexample_fee_wallet_withdrawal_under_reserved :
    let v : Vault := {
      vrtMint := 1, supportedMint := 2, vaultStAccount := 3, feeWallet := 4,
      vrtSupply := 10000, tokensDeposited := 10000, depositCapacity := MAX_U64,
      delegationState := { stakedAmount := 0, enqueuedForCooldownAmount := 0, coolingDownAmount := 0 },
      vrtEnqueuedForCooldown := 0, vrtCoolingDown := 0, vrtReadyToClaim := 1000,
      depositFeeBps := 0, withdrawalFeeBps := 1000, rewardFeeBps := 0, programFeeBps := 500,
      isPaused := false
    }
    VaultRecordInv v ∧
    v.calculateSupportedAssetsRequestedForWithdrawal = .ok 850 ∧
    (∃ v', v.delegate 9150 = .ok v' ∧
           v'.burnWithFee false true 1000 = .error .VaultUnderflow) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [VaultRecordInv, MAX_BPS, DelegationState.totalSecurityNat]
  · simp [Vault.calculateSupportedAssetsRequestedForWithdrawal, Vault.calculateBurnSummary,
          Vault.finishBurnSummary, Vault.calculateWithdrawalFee, calculateProgramFee,
          checkedAddU64, checkedSubU64, toU64, divCeil, MAX_BPS, MAX_U64, bind, Except.bind]
  · refine ⟨{
      vrtMint := 1, supportedMint := 2, vaultStAccount := 3, feeWallet := 4,
      vrtSupply := 10000, tokensDeposited := 10000, depositCapacity := MAX_U64,
      delegationState := { stakedAmount := 9150, enqueuedForCooldownAmount := 0, coolingDownAmount := 0 },
      vrtEnqueuedForCooldown := 0, vrtCoolingDown := 0, vrtReadyToClaim := 1000,
      depositFeeBps := 0, withdrawalFeeBps := 1000, rewardFeeBps := 0, programFeeBps := 500,
      isPaused := false
    }, ?_, ?_⟩
    · simp [Vault.delegate, Vault.calculateSupportedAssetsRequestedForWithdrawal,
            Vault.calculateBurnSummary, Vault.finishBurnSummary, Vault.calculateWithdrawalFee,
            calculateProgramFee, DelegationState.totalSecurity, DelegationState.delegate,
            checkedAddU64, checkedSubU64, toU64, divCeil, MAX_BPS, MAX_U64, bind, Except.bind]
    · simp [Vault.burnWithFee, Vault.calculateBurnSummary, Vault.finishBurnSummary,
            Vault.calculateWithdrawalFee, calculateProgramFee, DelegationState.totalSecurity,
            checkedAddU64, checkedSubU64, toU64, divCeil, MAX_BPS, MAX_U64, bind, Except.bind]

/--
  **COUNTEREXAMPLE 2 (REAL BUG — Missing Self-Transfer Guard in `burn_withdrawal_ticket`)**:
  Exact `file:line`: `vault_program/src/change_withdrawal_ticket_owner.rs:38` and
  `vault_program/src/burn_withdrawal_ticket.rs:43-47, 217-232`.

  Unlike `mint_to.rs:79-90`, neither instruction forbids `staker == vaultPk` /
  `stakerSt == vaultSt`. Starting from a state with EXACT backing parity
  (`vaultSt.amount = vault.tokensDeposited = 10_000`), calling `changeWithdrawalTicketOwner`
  to set `staker := vaultPk` followed by `burnWithdrawalTicket` SUCCEEDS, decrementing
  `vault.tokensDeposited` to `9_000` while leaving `vaultSt.amount = 10_000` (a 1,000-token
  self-transfer no-op that immediately desynchronizes vault accounting!).
-/
theorem counterexample_burn_self_transfer_desyncs_accounting :
    let vaultPk : Pubkey := 100
    let vrtMintPk : Pubkey := 1
    let stMintPk : Pubkey := 2
    let vaultStPk : Pubkey := 3
    let ticketPk : Pubkey := 4
    let ticketVrtPk : Pubkey := 5
    let feeVrtPk : Pubkey := 6
    let progFeeVrtPk : Pubkey := 7
    let oldOwner : Pubkey := 8
    let v0 : Vault := {
      vrtMint := vrtMintPk, supportedMint := stMintPk, vaultStAccount := vaultStPk,
      feeWallet := 50, vrtSupply := 10000, tokensDeposited := 10000,
      depositCapacity := MAX_U64, delegationState := ⟨0, 0, 0⟩,
      vrtEnqueuedForCooldown := 0, vrtCoolingDown := 0, vrtReadyToClaim := 1000,
      depositFeeBps := 0, withdrawalFeeBps := 0, rewardFeeBps := 0, programFeeBps := 0,
      isPaused := false
    }
    let t0 : WithdrawalTicket := {
      vault := vaultPk, staker := oldOwner, vrtAmount := 1000, slotUnstaked := 0
    }
    let vrtMint : Mint := {
      programKind := .splToken, mintAuthority := some vaultPk, freezeAuthority := none,
      supply := 10000, decimals := 9, isInitialized := true
    }
    let stMint : Mint := {
      programKind := .splToken, mintAuthority := none, freezeAuthority := none,
      supply := 10000, decimals := 9, isInitialized := true
    }
    let tok0 : TokenState := {
      codeDigest := 0, features := FeatureSet.v2,
      mints := fun k =>
        if k = vrtMintPk then some vrtMint
        else if k = stMintPk then some stMint
        else none,
      accounts := fun k =>
        if k = vaultStPk then some { programKind := .splToken, mint := stMintPk, owner := vaultPk, amount := 10000 }
        else if k = ticketVrtPk then some { programKind := .splToken, mint := vrtMintPk, owner := ticketPk, amount := 1000 }
        else if k = feeVrtPk then some { programKind := .splToken, mint := vrtMintPk, owner := 50, amount := 0 }
        else if k = progFeeVrtPk then some { programKind := .splToken, mint := vrtMintPk, owner := 60, amount := 0 }
        else none
    }
    let s0 : JitoVaultState := {
      config := { epochLength := 432000, programFeeBps := 0, programFeeWallet := 60 },
      vaults := fun k => if k = vaultPk then some v0 else none,
      tickets := fun k => if k = ticketPk then some t0 else none,
      tokens := tok0
    }
    ∃ s1 s2 v2 acc2,
      stepVault s0 (.changeWithdrawalTicketOwner vaultPk ticketPk oldOwner vaultPk) = .ok s1 ∧
      stepVault s1 (.burnWithdrawalTicket vaultPk vaultStPk ticketPk ticketVrtPk
                      vaultPk vaultStPk feeVrtPk progFeeVrtPk 9 9) = .ok s2 ∧
      s2.vaults vaultPk = some v2 ∧
      s2.tokens.accounts vaultStPk = some acc2 ∧
      v2.tokensDeposited = 9000 ∧
      acc2.amount = 10000 := by
  intro vaultPk vrtMintPk stMintPk vaultStPk ticketPk ticketVrtPk feeVrtPk progFeeVrtPk oldOwner
        v0 t0 vrtMint stMint tok0 s0
  let s1 := s0.setTicket ticketPk { t0 with staker := vaultPk }
  have h1 : stepVault s0 (.changeWithdrawalTicketOwner vaultPk ticketPk oldOwner vaultPk) = .ok s1 := by
    simp [stepVault, s0, s1, v0, t0, vaultPk, ticketPk, oldOwner, bind, Except.bind]
  have h2 : ∃ s2, stepVault s1 (.burnWithdrawalTicket vaultPk vaultStPk ticketPk ticketVrtPk
                    vaultPk vaultStPk feeVrtPk progFeeVrtPk 9 9) = .ok s2 ∧
                  (∃ v2 acc2, s2.vaults vaultPk = some v2 ∧
                              s2.tokens.accounts vaultStPk = some acc2 ∧
                              v2.tokensDeposited = 9000 ∧
                              acc2.amount = 10000) := by
    simp [stepVault, s1, s0, v0, t0, tok0, vrtMint, stMint,
          vaultPk, vrtMintPk, stMintPk, vaultStPk, ticketPk, ticketVrtPk,
          feeVrtPk, progFeeVrtPk, oldOwner,
          JitoVaultState.setTicket, JitoVaultState.setVault, JitoVaultState.deleteTicket,
          Vault.burnWithFee, Vault.calculateBurnSummary, Vault.finishBurnSummary,
          Vault.calculateWithdrawalFee, calculateProgramFee, DelegationState.totalSecurity,
          checkedSubU64, checkedAddU64, toU64, divCeil, MAX_BPS, MAX_U64,
          liftToken, transferChecked, burn, authorizeDebit,
          TokenState.setAccount, TokenState.setMint, bind, Except.bind]
  rcases h2 with ⟨s2, hs2, v2, acc2, hv2, ha2, hdep, hamt⟩
  exact ⟨s1, s2, v2, acc2, h1, hs2, hv2, ha2, hdep, hamt⟩

/--
  **COUNTEREXAMPLE 3 (`update_vault_balance` Dust Reward Revert)**:
  Exact `file:line`: `vault_program/src/update_vault_balance.rs:47-68` and
  `vault_core/src/vault.rs:856-885` (`check_reward_fee_effective_rate`).

  When `tokensDeposited = 20_000`, `vrtSupply = 10_000` (share price 2.0), and
  `rewardFeeBps = 500` (5%), a 1-lamport reward (`newStBalance = 20_001`) yields
  `stRewardFee = ceil(1 * 500 / 10000) = 1`, `stBalanceAfterFees = 20_000`,
  `vrtRewardFee = floor(1 * 10000 / 20000) = 0`, and `checkRewardFeeEffectiveRate`
  returns `VaultError.VaultRewardFeeIsZero`.
-/
theorem counterexample_dust_reward_reverts_update_vault_balance :
    let v : Vault := {
      vrtMint := 1, supportedMint := 2, vaultStAccount := 3, feeWallet := 4,
      vrtSupply := 10000, tokensDeposited := 20000, depositCapacity := MAX_U64,
      delegationState := ⟨0, 0, 0⟩,
      vrtEnqueuedForCooldown := 0, vrtCoolingDown := 0, vrtReadyToClaim := 0,
      depositFeeBps := 0, withdrawalFeeBps := 0, rewardFeeBps := 500, programFeeBps := 0,
      isPaused := false
    }
    v.calculateStRewardFee 20001 = .ok 1 ∧
    v.calculateVrtMintAmount 1 = .ok 0 ∧
    v.checkRewardFeeEffectiveRate 1 0 MAX_REWARD_DELTA_BPS = .error .VaultRewardFeeIsZero :=
  ⟨rfl, rfl, rfl⟩

end Solana.Protocols.JitoRestaking
