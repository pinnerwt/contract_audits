/-
  Solana/Protocols/RaydiumCpmm/SubD.lean — Subsystem D: Admin, Config, Permissions & Excess Lamports

  1:1 verbatim formal model & inductive invariant proof for:
    - `lib.rs` (entry points & `create_amm_config` rate assertions)
    - `instructions/admin/create_config.rs` (`create_amm_config`)
    - `instructions/admin/update_config.rs` (`update_amm_config`)
    - `instructions/admin/update_pool_status.rs` (`update_pool_status`)
    - `instructions/admin/create_permission_pda.rs` (`create_permission_pda`)
    - `instructions/admin/close_permission_pda.rs` (`close_permission_pda`)
    - `instructions/admin/create_support_mint_associated.rs` (`create_support_mint_associated`)
    - `instructions/admin/close_support_mint_associated.rs` (`close_support_mint_associated`)
    - `instructions/admin/collect_excess_lamports.rs` (`collect_excess_lamports`, `withdraw_excess_lamports_from_pda`)
    - `utils/token.rs:118-251` (`withdraw_excess_lamports`, `unwrap_lamports`, `withdraw_excess_lamports_from_token`)

  Audit Result: LOCAL INVARIANT PROVED (`stepD_preserves_inv`) with 0 sorry, 0 custom axioms.
  All SPO-1..SPO-7 checks hold in Subsystem D under `overflow-checks = true` (workspace `Cargo.toml:9`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.RaydiumCpmm.Shared

namespace Solana.Protocols.RaydiumCpmm.SubD

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.RaydiumCpmm

/-- Canonical error codes from `programs/cp-swap/src/error.rs`. -/
def ERR_NOT_APPROVED            : Nat := 6000
def ERR_INVALID_OWNER           : Nat := 6001
def ERR_INVALID_INPUT           : Nat := 6003
def ERR_LAMPORTS_CALC_ERROR     : Nat := 6015
def ERR_PANIC_ASSERT            : Nat := 6999
def ERR_INSUFFICIENT_FUNDS      : Nat := 7000
def ERR_ARITHMETIC_OVERFLOW     : Nat := 7001
def ERR_ACCOUNT_ALREADY_IN_USE  : Nat := 7002
def ERR_ACCOUNT_NOT_INITIALIZED : Nat := 7003

/-- Role constants modeled parametrically (mainnet IDs in `lib.rs:27-80`,
    `create_permission_pda.rs:6-12`, `create_support_mint_associated.rs:7-13`). -/
structure AdminRoles where
  protocolFeeOwner           : Pubkey
  fundFeeOwner               : Pubkey
  collectLamportsId          : Pubkey
  createPermissionPdaOwner   : Pubkey
  createSupportMintOwner     : Pubkey
  programId                  : Pubkey
  authorityPda               : Pubkey
  deriving DecidableEq, Repr, Inhabited

/-- Checked `u64` addition modeling Rust `overflow-checks = true` (`Cargo.toml:9`). -/
@[inline] def checkedAddU64 (a b : Nat) : Option Nat :=
  if a ≤ U64_MAX && b ≤ U64_MAX && a + b ≤ U64_MAX then some (a + b) else none

/-- Checked `u64` subtraction modeling Rust `checked_sub`. -/
@[inline] def checkedSubU64 (a b : Nat) : Option Nat :=
  if b ≤ a then some (a - b) else none

/--
  1:1 model of `create_amm_config` (`lib.rs:97-119`, `instructions/admin/create_config.rs:6-53`).
  - Checks `owner` is signer and `owner.pubkey = s.admin` (`create_config.rs:10-14`).
  - Checks `amm_config` is uninitialized (`init` constraint, `create_config.rs:18`).
  - Enforces all 4 `assert!` bounds in `lib.rs:106-109` with `u64` overflow checks (`Cargo.toml:9`).
  - Initializes `creator_fee_share_rate := 0` (zero-initialized by Anchor `init`, `states/config.rs:32`).
-/
def execCreateAmmConfig
    (s : CpmmState) (roles : AdminRoles)
    (owner : AccountMeta) (ammConfigPk : Pubkey)
    (index tradeFeeRate protocolFeeRate fundFeeRate createPoolFee creatorFeeRate : Nat)
    : RuntimeResult CpmmState :=
  -- Signer & admin address check (`create_config.rs:10-14`)
  if !owner.isSigner then
    .error (.MissingRequiredSignature owner.pubkey)
  else if owner.pubkey ≠ s.admin then
    .error (.ProgramError ERR_INVALID_OWNER)
  -- `init` requires account does not already exist (`create_config.rs:18`)
  else if (s.configs ammConfigPk).isSome then
    .error (.ProgramError ERR_ACCOUNT_ALREADY_IN_USE)
  -- u64 input range checks (`lib.rs:99-104`)
  else if index > 65535 || createPoolFee > U64_MAX then
    .error (.ProgramError ERR_INVALID_INPUT)
  else
    -- `assert!(trade_fee_rate + creator_fee_rate < FEE_RATE_DENOMINATOR_VALUE)` (`lib.rs:106`)
    match checkedAddU64 tradeFeeRate creatorFeeRate with
    | none => .error (.ProgramError ERR_PANIC_ASSERT)
    | some tradePlusCreator =>
      if !(tradePlusCreator < FEE_RATE_DENOMINATOR) then
        .error (.ProgramError ERR_PANIC_ASSERT)
      -- `assert!(protocol_fee_rate <= FEE_RATE_DENOMINATOR_VALUE)` (`lib.rs:107`)
      else if !(protocolFeeRate ≤ FEE_RATE_DENOMINATOR) then
        .error (.ProgramError ERR_PANIC_ASSERT)
      -- `assert!(fund_fee_rate <= FEE_RATE_DENOMINATOR_VALUE)` (`lib.rs:108`)
      else if !(fundFeeRate ≤ FEE_RATE_DENOMINATOR) then
        .error (.ProgramError ERR_PANIC_ASSERT)
      else
        -- `assert!(fund_fee_rate + protocol_fee_rate <= FEE_RATE_DENOMINATOR_VALUE)` (`lib.rs:109`)
        match checkedAddU64 fundFeeRate protocolFeeRate with
        | none => .error (.ProgramError ERR_PANIC_ASSERT)
        | some fundPlusProtocol =>
          if !(fundPlusProtocol ≤ FEE_RATE_DENOMINATOR) then
            .error (.ProgramError ERR_PANIC_ASSERT)
          else
            let cfg : AmmConfig := {
              index               := index
              disableCreatePool   := false
              tradeFeeRate        := tradeFeeRate
              protocolFeeRate     := protocolFeeRate
              fundFeeRate         := fundFeeRate
              createPoolFee       := createPoolFee
              protocolOwner       := roles.protocolFeeOwner
              fundOwner           := roles.fundFeeOwner
              creatorFeeRate      := creatorFeeRate
              creatorFeeShareRate := 0
            }
            .ok { s with configs := fun k => if k = ammConfigPk then some cfg else s.configs k }

/--
  1:1 model of `update_amm_config` (`lib.rs:137-139`, `instructions/admin/update_config.rs:6-94`).
  - Checks `owner` is signer and `owner.pubkey = s.admin` (`update_config.rs:9-10`).
  - Checks `amm_config` exists (`Account<'info, AmmConfig>`, `update_config.rs:14`).
  - Models every `param` branch `0..8` verbatim with `u64` overflow checks (`Cargo.toml:9`).
  - For `param = 3 | 4`, checks `remaining_accounts.next().unwrap()` and `new_owner != Pubkey::default()` (`0`).
-/
def execUpdateAmmConfig
    (s : CpmmState)
    (owner : AccountMeta) (ammConfigPk : Pubkey)
    (param value : Nat) (remainingOwner : Option Pubkey)
    : RuntimeResult CpmmState :=
  if !owner.isSigner then
    .error (.MissingRequiredSignature owner.pubkey)
  else if owner.pubkey ≠ s.admin then
    .error (.ProgramError ERR_INVALID_OWNER)
  else if value > U64_MAX then
    .error (.ProgramError ERR_INVALID_INPUT)
  else
    match s.configs ammConfigPk with
    | none => .error (.ProgramError ERR_ACCOUNT_NOT_INITIALIZED)
    | some cfg =>
      let setCfg (cfg' : AmmConfig) : RuntimeResult CpmmState :=
        .ok { s with configs := fun k => if k = ammConfigPk then some cfg' else s.configs k }
      match param with
      | 0 =>
        -- `update_trade_fee_rate` (`update_config.rs:48-51`)
        match checkedAddU64 value cfg.creatorFeeRate with
        | none => .error (.ProgramError ERR_PANIC_ASSERT)
        | some sum =>
          if sum < FEE_RATE_DENOMINATOR then
            setCfg { cfg with tradeFeeRate := value }
          else
            .error (.ProgramError ERR_PANIC_ASSERT)
      | 1 =>
        -- `update_protocol_fee_rate` (`update_config.rs:42-46`)
        if !(value ≤ FEE_RATE_DENOMINATOR) then
          .error (.ProgramError ERR_PANIC_ASSERT)
        else
          match checkedAddU64 value cfg.fundFeeRate with
          | none => .error (.ProgramError ERR_PANIC_ASSERT)
          | some sum =>
            if sum ≤ FEE_RATE_DENOMINATOR then
              setCfg { cfg with protocolFeeRate := value }
            else
              .error (.ProgramError ERR_PANIC_ASSERT)
      | 2 =>
        -- `update_fund_fee_rate` (`update_config.rs:53-57`)
        if !(value ≤ FEE_RATE_DENOMINATOR) then
          .error (.ProgramError ERR_PANIC_ASSERT)
        else
          match checkedAddU64 value cfg.protocolFeeRate with
          | none => .error (.ProgramError ERR_PANIC_ASSERT)
          | some sum =>
            if sum ≤ FEE_RATE_DENOMINATOR then
              setCfg { cfg with fundFeeRate := value }
            else
              .error (.ProgramError ERR_PANIC_ASSERT)
      | 3 =>
        -- `set_new_protocol_owner` (`update_config.rs:24-27, 72-82`)
        match remainingOwner with
        | none => .error (.ProgramError ERR_PANIC_ASSERT)
        | some newOwner =>
          if newOwner = 0 then .error (.ProgramError ERR_INVALID_INPUT)
          else setCfg { cfg with protocolOwner := newOwner }
      | 4 =>
        -- `set_new_fund_owner` (`update_config.rs:28-31, 84-94`)
        match remainingOwner with
        | none => .error (.ProgramError ERR_PANIC_ASSERT)
        | some newFundOwner =>
          if newFundOwner = 0 then .error (.ProgramError ERR_INVALID_INPUT)
          else setCfg { cfg with fundOwner := newFundOwner }
      | 5 =>
        -- `amm_config.create_pool_fee = value` (`update_config.rs:32`)
        setCfg { cfg with createPoolFee := value }
      | 6 =>
        -- `amm_config.disable_create_pool = if value == 0 { false } else { true }` (`update_config.rs:33`)
        setCfg { cfg with disableCreatePool := value != 0 }
      | 7 =>
        -- `update_creator_fee_rate` (`update_config.rs:59-62`)
        match checkedAddU64 value cfg.tradeFeeRate with
        | none => .error (.ProgramError ERR_PANIC_ASSERT)
        | some sum =>
          if sum < FEE_RATE_DENOMINATOR then
            setCfg { cfg with creatorFeeRate := value }
          else
            .error (.ProgramError ERR_PANIC_ASSERT)
      | 8 =>
        -- `update_creator_fee_share_rate` (`update_config.rs:64-70`)
        if value ≤ FEE_RATE_DENOMINATOR then
          setCfg { cfg with creatorFeeShareRate := value }
        else
          .error (.ProgramError ERR_PANIC_ASSERT)
      | _ =>
        -- `_ => return err!(ErrorCode::InvalidInput)` (`update_config.rs:36`)
        .error (.ProgramError ERR_INVALID_INPUT)

/--
  1:1 model of `update_pool_status` (`lib.rs:148-150`, `instructions/admin/update_pool_status.rs:4-21`).
  - Checks `authority` is signer and `authority.pubkey = s.admin` (`update_pool_status.rs:6-9`).
  - Checks `status ≤ 255` (`update_pool_status.rs:16`).
  - Updates only `pool_state.status` (`update_pool_status.rs:18`).
-/
def execUpdatePoolStatus
    (s : CpmmState)
    (authority : AccountMeta) (poolPk : Pubkey) (status : Nat)
    : RuntimeResult CpmmState :=
  if !authority.isSigner then
    .error (.MissingRequiredSignature authority.pubkey)
  else if authority.pubkey ≠ s.admin then
    .error (.ProgramError ERR_INVALID_OWNER)
  else if status > 255 then
    .error (.ProgramError ERR_INVALID_INPUT)
  else
    match s.pools poolPk with
    | none => .error (.ProgramError ERR_ACCOUNT_NOT_INITIALIZED)
    | some p =>
      .ok { s with pools := fun k => if k = poolPk then some { p with status := status } else s.pools k }

/--
  1:1 model of `create_permission_pda` (`instructions/admin/create_permission_pda.rs:14-45`).
  - Checks `owner` is signer and `owner.pubkey ∈ {s.admin, roles.createPermissionPdaOwner}`.
  - Does not mutate configs, pools, or token accounts.
-/
def execCreatePermissionPda
    (s : CpmmState) (roles : AdminRoles)
    (owner : AccountMeta) (_permissionAuthority : Pubkey)
    : RuntimeResult CpmmState :=
  if !owner.isSigner then
    .error (.MissingRequiredSignature owner.pubkey)
  else if owner.pubkey ≠ s.admin && owner.pubkey ≠ roles.createPermissionPdaOwner then
    .error (.ProgramError ERR_INVALID_OWNER)
  else
    .ok s

/--
  1:1 model of `close_permission_pda` (`instructions/admin/close_permission_pda.rs:5-33`).
  - Checks `owner` is signer and `owner.pubkey ∈ {s.admin, roles.createPermissionPdaOwner}`.
  - Anchor `close = owner` zeroes data, sets `CLOSED_ACCOUNT_DISCRIMINATOR`, and reassigns to SystemProgram,
    preventing same-transaction revival. Does not mutate configs, pools, or token accounts.
-/
def execClosePermissionPda
    (s : CpmmState) (roles : AdminRoles)
    (owner : AccountMeta) (_permissionAuthority : Pubkey)
    : RuntimeResult CpmmState :=
  if !owner.isSigner then
    .error (.MissingRequiredSignature owner.pubkey)
  else if owner.pubkey ≠ s.admin && owner.pubkey ≠ roles.createPermissionPdaOwner then
    .error (.ProgramError ERR_INVALID_OWNER)
  else
    .ok s

/--
  1:1 model of `create_support_mint_associated`
  (`instructions/admin/create_support_mint_associated.rs:15-50`).
  - Checks `owner` is signer and `owner.pubkey ∈ {s.admin, roles.createSupportMintOwner}`.
  - Checks `token_mint` is a valid Token-2022 mint (`owner = token_2022::ID @ ErrorCode::NotApproved`).
  - Checks PDA is not already initialized (`init`).
-/
def execCreateSupportMintAssociated
    (s : CpmmState) (roles : AdminRoles)
    (owner : AccountMeta) (tokenMint : Pubkey)
    : RuntimeResult CpmmState :=
  if !owner.isSigner then
    .error (.MissingRequiredSignature owner.pubkey)
  else if owner.pubkey ≠ s.admin && owner.pubkey ≠ roles.createSupportMintOwner then
    .error (.ProgramError ERR_NOT_APPROVED)
  else
    match s.tokens.mints tokenMint with
    | none => .error (.ProgramError ERR_NOT_APPROVED)
    | some m =>
      if m.programKind ≠ .token2022 then
        .error (.ProgramError ERR_NOT_APPROVED)
      else if s.supportedMints tokenMint then
        .error (.ProgramError ERR_ACCOUNT_ALREADY_IN_USE)
      else
        .ok { s with supportedMints := fun k => if k = tokenMint then true else s.supportedMints k }

/--
  1:1 model of `close_support_mint_associated`
  (`instructions/admin/close_support_mint_associated.rs:6-36`).
  - Checks `owner` is signer and `owner.pubkey ∈ {s.admin, roles.createSupportMintOwner}`.
  - Checks `token_mint` is a Token-2022 mint (`owner = token_2022::ID @ ErrorCode::NotApproved`).
  - Checks PDA exists and closes it (`close = owner`).
-/
def execCloseSupportMintAssociated
    (s : CpmmState) (roles : AdminRoles)
    (owner : AccountMeta) (tokenMint : Pubkey)
    : RuntimeResult CpmmState :=
  if !owner.isSigner then
    .error (.MissingRequiredSignature owner.pubkey)
  else if owner.pubkey ≠ s.admin && owner.pubkey ≠ roles.createSupportMintOwner then
    .error (.ProgramError ERR_NOT_APPROVED)
  else
    match s.tokens.mints tokenMint with
    | none => .error (.ProgramError ERR_NOT_APPROVED)
    | some m =>
      if m.programKind ≠ .token2022 then
        .error (.ProgramError ERR_NOT_APPROVED)
      else if !s.supportedMints tokenMint then
        .error (.ProgramError ERR_ACCOUNT_NOT_INITIALIZED)
      else
        .ok { s with supportedMints := fun k => if k = tokenMint then false else s.supportedMints k }

/--
  Model of a single account passed in `remaining_accounts` to `collect_excess_lamports`
  (`collect_excess_lamports.rs:29-72`, `utils/token.rs:118-251`).
-/
inductive ExcessLamportsSource where
  /-- Non-native SPL Token / Token-2022 account or Mint owned by `authority`
      (uses CPI `TokenInstruction::WithdrawExcessLamports = 38`, `utils/token.rs:118-141, 207-216`). -/
  | nonNativeToken (pk : Pubkey) (programKind : TokenProgramKind)
      (lamports rentMin : Nat)
  /-- Native WSOL SPL Token / Token-2022 account owned by `authority`
      (uses CPI `SyncNative = 17` + `UnwrapLamports = 45` + `require_eq!` assertion,
       `utils/token.rs:218-250`). -/
  | nativeWsolToken (pk : Pubkey) (programKind : TokenProgramKind)
      (lamports rentReserve : Nat)
  /-- Program-owned PDA (`*source.owner == crate::id()`), drained directly in Loop 2
      (`collect_excess_lamports.rs:63-105`). -/
  | programPda (pk : Pubkey) (lamports rentMin : Nat)
  /-- Account owned by any other program (skipped in both loops). -/
  | otherAccount (pk : Pubkey)
  deriving DecidableEq, Repr

/--
  Exact 1:1 model of `withdraw_excess_lamports_from_token` (`utils/token.rs:197-251`)
  on a single `TokenState` and source descriptor.
  Returns `(updatedTokenState, lamportsCollected)`.

  Key security property verified below (`withdrawExcessLamportsFromToken_preserves_tokens`):
  For BOTH non-native accounts (ix 38) and native WSOL accounts (ix 17 `SyncNative` followed by
  ix 45 `UnwrapLamports(Some(excess))` and `require_eq!(amount_before_sync, amount_after_unwrap)`),
  the token account's `.amount` (and entire `TokenState`) is strictly UNCHANGED!
-/
def execWithdrawExcessFromToken
    (tokens : TokenState) (authorityPda : Pubkey)
    (src : ExcessLamportsSource) : RuntimeResult (TokenState × Nat) :=
  match src with
  | .nonNativeToken pk progKind lamports rentMin =>
    -- Verify owner == authorityPda if it is a token account; if mint, WithdrawExcessLamports
    -- checks mint_authority == authorityPda. Never modifies `amount`.
    match tokens.accounts pk with
    | some acc =>
      if acc.programKind ≠ progKind then
        .error (.ProgramError ERR_INVALID_OWNER)
      else if acc.owner ≠ authorityPda then
        .error (.ProgramError ERR_INVALID_OWNER)
      else if lamports < rentMin then
        .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
      else
        -- CPI `WithdrawExcessLamports` (ix 38): transfers `lamports - rentMin`, `acc.amount` untouched
        .ok (tokens, lamports - rentMin)
    | none =>
      -- Mint account (`utils/token.rs:184-187`)
      match tokens.mints pk with
      | some m =>
        if m.programKind ≠ progKind || m.mintAuthority ≠ some authorityPda then
          .error (.ProgramError ERR_INVALID_OWNER)
        else if lamports < rentMin then
          .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
        else
          .ok (tokens, lamports - rentMin)
      | none =>
        .error (.ProgramError ERR_ACCOUNT_NOT_INITIALIZED)
  | .nativeWsolToken pk progKind lamports rentReserve =>
    match tokens.accounts pk with
    | none => .error (.ProgramError ERR_ACCOUNT_NOT_INITIALIZED)
    | some acc =>
      if acc.programKind ≠ progKind then
        .error (.ProgramError ERR_INVALID_OWNER)
      else if acc.owner ≠ authorityPda then
        .error (.ProgramError ERR_INVALID_OWNER)
      else if lamports < rentReserve then
        -- `SyncNative` fails if `lamports < rent_exempt_reserve`
        .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
      else
        let amountBeforeSync := acc.amount
        -- Step 1: CPI `SyncNative` (ix 17) sets `acc.amount := lamports - rentReserve` (`utils/token.rs:219-223`)
        let amountAfterSync := lamports - rentReserve
        -- Step 2: `excess_lamports = amount_after_sync.checked_sub(amount_before_sync)` (`utils/token.rs:226-228`)
        match checkedSubU64 amountAfterSync amountBeforeSync with
        | none => .error (.ProgramError ERR_LAMPORTS_CALC_ERROR)
        | some excessLamports =>
          if excessLamports = 0 then
            -- `amountAfterSync = amountBeforeSync`, so `acc` is completely unchanged (`utils/token.rs:229-231`)
            .ok (tokens, 0)
          else
            -- Step 3: CPI `UnwrapLamports(Some(excessLamports))` (ix 45) (`utils/token.rs:233-241`)
            let amountAfterUnwrap := amountAfterSync - excessLamports
            -- Step 4: `require_eq!(amount_before_sync, amount_after_unwrap)` (`utils/token.rs:245-249`)
            if amountBeforeSync ≠ amountAfterUnwrap then
              .error (.ProgramError ERR_LAMPORTS_CALC_ERROR)
            else
              -- Since `amountAfterUnwrap = amountBeforeSync = acc.amount`, `tokens` is identically unchanged!
              .ok (tokens, excessLamports)
  | .programPda _ _ _ => .ok (tokens, 0)
  | .otherAccount _   => .ok (tokens, 0)

/--
  1:1 model of `withdraw_excess_lamports_from_pda` (`collect_excess_lamports.rs:74-105`).
  Returns `(newSourceLamports, newDestLamports)` with exact lamport conservation.
-/
def execWithdrawExcessFromPda
    (sourceLamports rentMin destLamports : Nat) : RuntimeResult (Nat × Nat) :=
  match checkedSubU64 sourceLamports rentMin with
  | none => .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
  | some excessLamports =>
    if excessLamports = 0 then
      .ok (sourceLamports, destLamports)
    else
      match checkedSubU64 sourceLamports excessLamports with
      | none => .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
      | some newSource =>
        match checkedAddU64 destLamports excessLamports with
        | none => .error (.ProgramError ERR_ARITHMETIC_OVERFLOW)
        | some newDest => .ok (newSource, newDest)

/-- Helper folding Loop 1 (`collect_excess_lamports.rs:45-61`) over `remaining_accounts`. -/
def runTokenExcessLoop (tokens : TokenState) (authorityPda : Pubkey) :
    List ExcessLamportsSource → RuntimeResult TokenState
  | [] => .ok tokens
  | src :: rest =>
    match execWithdrawExcessFromToken tokens authorityPda src with
    | .error e => .error e
    | .ok (tokens', _) => runTokenExcessLoop tokens' authorityPda rest

/-- Helper folding Loop 2 (`collect_excess_lamports.rs:63-70`) over `remaining_accounts`. -/
def runPdaExcessLoop (destLamports : Nat) :
    List ExcessLamportsSource → RuntimeResult Nat
  | [] => .ok destLamports
  | .programPda _ lamports rentMin :: rest =>
    match execWithdrawExcessFromPda lamports rentMin destLamports with
    | .error e => .error e
    | .ok (_, destLamports') => runPdaExcessLoop destLamports' rest
  | _ :: rest => runPdaExcessLoop destLamports rest

/--
  1:1 model of `collect_excess_lamports` (`lib.rs:410-414`, `collect_excess_lamports.rs:6-105`).
  - Enforces `collect_lamports_wallet` is a mutable `Signer` and equals `collect_lamports::ID` or `admin::ID`.
  - Runs Loop 1 (all SPL Token / Token-2022 CPIs) BEFORE Loop 2 (direct PDA lamport debits),
    matching the runtime `UnbalancedInstruction` ordering constraint (`collect_excess_lamports.rs:37-70`).
-/
def execCollectExcessLamports
    (s : CpmmState) (roles : AdminRoles)
    (wallet : AccountMeta) (walletLamports : Nat)
    (sources : List ExcessLamportsSource)
    : RuntimeResult CpmmState :=
  if !wallet.isSigner then
    .error (.MissingRequiredSignature wallet.pubkey)
  else if !wallet.isWritable then
    .error (.ReadonlyAccountModified wallet.pubkey)
  else if wallet.pubkey ≠ roles.collectLamportsId && wallet.pubkey ≠ s.admin then
    .error (.ProgramError ERR_INVALID_OWNER)
  else
    -- Loop 1: CPI token excess lamports withdrawal
    match runTokenExcessLoop s.tokens roles.authorityPda sources with
    | .error e => .error e
    | .ok tokens' =>
      -- Loop 2: Direct program-owned PDA excess lamports withdrawal
      match runPdaExcessLoop walletLamports sources with
      | .error e => .error e
      | .ok _ => .ok { s with tokens := tokens' }

/-- All Subsystem D (Admin, Config, Permissions & Excess Lamports) actions. -/
inductive ActionD where
  | createAmmConfig
      (roles : AdminRoles) (owner : AccountMeta) (ammConfigPk : Pubkey)
      (index tradeFeeRate protocolFeeRate fundFeeRate createPoolFee creatorFeeRate : Nat)
  | updateAmmConfig
      (owner : AccountMeta) (ammConfigPk : Pubkey)
      (param value : Nat) (remainingOwner : Option Pubkey)
  | updatePoolStatus
      (authority : AccountMeta) (poolPk : Pubkey) (status : Nat)
  | createPermissionPda
      (roles : AdminRoles) (owner : AccountMeta) (permissionAuthority : Pubkey)
  | closePermissionPda
      (roles : AdminRoles) (owner : AccountMeta) (permissionAuthority : Pubkey)
  | createSupportMintAssociated
      (roles : AdminRoles) (owner : AccountMeta) (tokenMint : Pubkey)
  | closeSupportMintAssociated
      (roles : AdminRoles) (owner : AccountMeta) (tokenMint : Pubkey)
  | collectExcessLamports
      (roles : AdminRoles) (wallet : AccountMeta) (walletLamports : Nat)
      (sources : List ExcessLamportsSource)
  deriving DecidableEq, Repr

/-- Unified transition function for Subsystem D. -/
def stepD (s : CpmmState) : ActionD → RuntimeResult CpmmState
  | .createAmmConfig roles owner cfgPk idx tfr pfr ffr cpf cfr =>
      execCreateAmmConfig s roles owner cfgPk idx tfr pfr ffr cpf cfr
  | .updateAmmConfig owner cfgPk param val rem =>
      execUpdateAmmConfig s owner cfgPk param val rem
  | .updatePoolStatus auth poolPk status =>
      execUpdatePoolStatus s auth poolPk status
  | .createPermissionPda roles owner permAuth =>
      execCreatePermissionPda s roles owner permAuth
  | .closePermissionPda roles owner permAuth =>
      execClosePermissionPda s roles owner permAuth
  | .createSupportMintAssociated roles owner mint =>
      execCreateSupportMintAssociated s roles owner mint
  | .closeSupportMintAssociated roles owner mint =>
      execCloseSupportMintAssociated s roles owner mint
  | .collectExcessLamports roles wallet wLamports sources =>
      execCollectExcessLamports s roles wallet wLamports sources

/-!
  ==============================================================================
  SECURITY LEMMAS & INDUCTIVE INVARIANT PROOFS (SPO-1..SPO-7)
  ==============================================================================
-/

/-- **Lemma (Token Balance Preservation in `withdraw_excess_lamports_from_token`)**:
    Neither non-native `WithdrawExcessLamports` (ix 38) nor native WSOL
    `SyncNative` + `UnwrapLamports` + `require_eq!` can EVER alter `TokenState` (or any vault `.amount`). -/
theorem execWithdrawExcessFromToken_preserves_tokens
    {tokens tokens' : TokenState} {auth : Pubkey} {src : ExcessLamportsSource} {amt : Nat}
    (h : execWithdrawExcessFromToken tokens auth src = .ok (tokens', amt)) :
    tokens' = tokens := by
  cases src with
  | nonNativeToken pk progKind lamports rentMin =>
    simp only [execWithdrawExcessFromToken] at h
    split at h
    · split at h; · contradiction
      split at h; · contradiction
      split at h; · contradiction
      cases h; rfl
    · split at h
      · split at h; · contradiction
        split at h; · contradiction
        cases h; rfl
      · contradiction
  | nativeWsolToken pk progKind lamports rentReserve =>
    simp only [execWithdrawExcessFromToken] at h
    split at h; · contradiction
    split at h; · contradiction
    split at h; · contradiction
    split at h; · contradiction
    split at h; · contradiction
    split at h
    · cases h; rfl
    · split at h; · contradiction
      cases h; rfl
  | programPda pk lamports rentMin =>
    simp only [execWithdrawExcessFromToken] at h
    cases h; rfl
  | otherAccount pk =>
    simp only [execWithdrawExcessFromToken] at h
    cases h; rfl

/-- **Lemma**: Loop 1 of `collect_excess_lamports` leaves `TokenState` identically unchanged. -/
theorem runTokenExcessLoop_preserves_tokens
    {tokens tokens' : TokenState} {auth : Pubkey} {sources : List ExcessLamportsSource}
    (h : runTokenExcessLoop tokens auth sources = .ok tokens') :
    tokens' = tokens := by
  induction sources generalizing tokens with
  | nil =>
    simp only [runTokenExcessLoop] at h
    cases h; rfl
  | cons src rest ih =>
    simp only [runTokenExcessLoop] at h
    cases h1 : execWithdrawExcessFromToken tokens auth src with
    | error e => rw [h1] at h; contradiction
    | ok res =>
      rcases res with ⟨t1, amt⟩
      rw [h1] at h
      have ht : t1 = tokens := execWithdrawExcessFromToken_preserves_tokens h1
      subst ht
      exact ih h

private theorem checkedAddU64_eq_some {a b c : Nat} (h : checkedAddU64 a b = some c) :
    c = a + b ∧ a ≤ U64_MAX ∧ b ≤ U64_MAX ∧ a + b ≤ U64_MAX := by
  simp only [checkedAddU64] at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨rfl, hcond.1.1, hcond.1.2, hcond.2⟩
  · contradiction

private theorem checkedSubU64_eq_some {a b c : Nat} (h : checkedSubU64 a b = some c) :
    c = a - b ∧ b ≤ a := by
  simp only [checkedSubU64] at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · contradiction

/-- **Theorem (PDA Excess Lamports Conservation & Rent-Exemption)**:
    `withdraw_excess_lamports_from_pda` preserves total lamports (`src + dst = src' + dst'`)
    and leaves the PDA rent-exempt (`src' ≥ rentMin`). -/
theorem execWithdrawExcessFromPda_conserves_lamports
    {src rentMin dst src' dst' : Nat}
    (h : execWithdrawExcessFromPda src rentMin dst = .ok (src', dst')) :
    src' + dst' = src + dst ∧ src' ≥ rentMin := by
  simp only [execWithdrawExcessFromPda] at h
  cases hsub1 : checkedSubU64 src rentMin with
  | none => rw [hsub1] at h; simp only at h; contradiction
  | some ex =>
    rw [hsub1] at h; simp only at h
    have ⟨hex, hge⟩ := checkedSubU64_eq_some hsub1
    split at h
    · cases h; omega
    · cases hsub2 : checkedSubU64 src ex with
      | none => rw [hsub2] at h; simp only at h; contradiction
      | some newSrc =>
        rw [hsub2] at h; simp only at h
        have ⟨hns, hle2⟩ := checkedSubU64_eq_some hsub2
        cases hadd : checkedAddU64 dst ex with
        | none => rw [hadd] at h; simp only at h; contradiction
        | some newDst =>
          rw [hadd] at h; simp only at h
          have ⟨hnd, _, _, _⟩ := checkedAddU64_eq_some hadd
          cases h; omega

/-- **Theorem (SPO-1 Access Control — `collect_excess_lamports` is NOT permissionless)**:
    Any caller who is not a writable signer matching `collect_lamports::ID` or `admin::ID` is rejected. -/
theorem collectExcessLamports_requires_authorized_signer
    {s s' : CpmmState} {roles : AdminRoles} {wallet : AccountMeta}
    {wLamports : Nat} {sources : List ExcessLamportsSource}
    (h : execCollectExcessLamports s roles wallet wLamports sources = .ok s') :
    wallet.isSigner = true ∧
    wallet.isWritable = true ∧
    (wallet.pubkey = roles.collectLamportsId ∨ wallet.pubkey = s.admin) := by
  simp only [execCollectExcessLamports] at h
  split at h; · contradiction
  split at h; · contradiction
  split at h; · contradiction
  rename_i hsign hwrit hauth
  simp only [Bool.not_eq_true'] at hsign hwrit
  have h1 : wallet.isSigner = true := by cases h' : wallet.isSigner <;> simp_all
  have h2 : wallet.isWritable = true := by cases h' : wallet.isWritable <;> simp_all
  have h3 : wallet.pubkey = roles.collectLamportsId ∨ wallet.pubkey = s.admin := by
    by_cases heq1 : wallet.pubkey = roles.collectLamportsId
    · exact Or.inl heq1
    · by_cases heq2 : wallet.pubkey = s.admin
      · exact Or.inr heq2
      · simp_all
  exact ⟨h1, h2, h3⟩

/-- **Theorem (SPO-1 Access Control — `create_amm_config` requires admin signer)**. -/
theorem createAmmConfig_requires_admin
    {s s' : CpmmState} {roles : AdminRoles} {owner : AccountMeta} {cfgPk : Pubkey}
    {idx tfr pfr ffr cpf cfr : Nat}
    (h : execCreateAmmConfig s roles owner cfgPk idx tfr pfr ffr cpf cfr = .ok s') :
    owner.isSigner = true ∧ owner.pubkey = s.admin := by
  simp only [execCreateAmmConfig] at h
  split at h; · contradiction
  split at h; · contradiction
  rename_i hsign hadm
  constructor
  · cases h' : owner.isSigner <;> simp_all
  · exact Classical.byContradiction hadm

/-- **Theorem (SPO-1 Access Control — `update_amm_config` requires admin signer)**. -/
theorem updateAmmConfig_requires_admin
    {s s' : CpmmState} {owner : AccountMeta} {cfgPk : Pubkey}
    {param val : Nat} {rem : Option Pubkey}
    (h : execUpdateAmmConfig s owner cfgPk param val rem = .ok s') :
    owner.isSigner = true ∧ owner.pubkey = s.admin := by
  simp only [execUpdateAmmConfig] at h
  split at h; · contradiction
  split at h; · contradiction
  rename_i hsign hadm
  constructor
  · cases h' : owner.isSigner <;> simp_all
  · exact Classical.byContradiction hadm

/-- `execCreateAmmConfig` preserves `GlobalInv`. -/
theorem execCreateAmmConfig_preserves_inv
    {s s' : CpmmState} {roles : AdminRoles} {owner : AccountMeta} {cfgPk : Pubkey}
    {idx tfr pfr ffr cpf cfr : Nat}
    (hinv : GlobalInv s)
    (hstep : execCreateAmmConfig s roles owner cfgPk idx tfr pfr ffr cpf cfr = .ok s') :
    GlobalInv s' := by
  simp only [execCreateAmmConfig] at hstep
  split at hstep; · contradiction
  split at hstep; · contradiction
  split at hstep; · contradiction
  split at hstep; · contradiction
  cases hadd1 : checkedAddU64 tfr cfr with
  | none => rw [hadd1] at hstep; simp only at hstep; contradiction
  | some tc =>
    rw [hadd1] at hstep; simp only at hstep
    have ⟨htc, _, _, _⟩ := checkedAddU64_eq_some hadd1
    split at hstep; · contradiction
    rename_i htcLt
    split at hstep; · contradiction
    rename_i hpfrLe
    split at hstep; · contradiction
    rename_i hffrLe
    cases hadd2 : checkedAddU64 ffr pfr with
    | none => rw [hadd2] at hstep; simp only at hstep; contradiction
    | some fp =>
      rw [hadd2] at hstep; simp only at hstep
      have ⟨hfp, _, _, _⟩ := checkedAddU64_eq_some hadd2
      split at hstep; · contradiction
      rename_i hfpLe
      cases hstep
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at htcLt hpfrLe hffrLe hfpLe
      constructor
      · intro pk cfg hcfg
        by_cases heq : pk = cfgPk
        · subst heq
          simp only [ite_true, Option.some.injEq] at hcfg
          subst hcfg
          refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
                  by dsimp; omega, by dsimp; omega, by dsimp; unfold FEE_RATE_DENOMINATOR; omega⟩
        · simp only [heq, ite_false] at hcfg
          exact hinv.1 pk cfg hcfg
      · intro pk p hp
        exact hinv.2 pk p hp

/-- `execUpdateAmmConfig` preserves `GlobalInv`. -/
theorem execUpdateAmmConfig_preserves_inv
    {s s' : CpmmState} {owner : AccountMeta} {cfgPk : Pubkey}
    {param val : Nat} {rem : Option Pubkey}
    (hinv : GlobalInv s)
    (hstep : execUpdateAmmConfig s owner cfgPk param val rem = .ok s') :
    GlobalInv s' := by
  simp only [execUpdateAmmConfig] at hstep
  split at hstep; · contradiction
  split at hstep; · contradiction
  split at hstep; · contradiction
  cases hcfg0 : s.configs cfgPk with
  | none => rw [hcfg0] at hstep; simp only at hstep; contradiction
  | some cfg0 =>
    rw [hcfg0] at hstep; simp only at hstep
    have hci0 : ConfigInvariant cfg0 := hinv.1 cfgPk cfg0 hcfg0
    rcases hci0 with ⟨ht0, hp0, hf0, hpf0, hc0, htc0, hs0⟩
    have lift : ∀ cfg', ConfigInvariant cfg' →
        s' = { s with configs := fun k => if k = cfgPk then some cfg' else s.configs k } →
        GlobalInv s' := by
      intro cfg' hci' hs'
      subst hs'
      refine ⟨?_, hinv.2⟩
      intro pk cfg hcfg
      by_cases heq : pk = cfgPk
      · subst heq; simp only [ite_true, Option.some.injEq] at hcfg; subst hcfg; exact hci'
      · simp only [heq, ite_false] at hcfg; exact hinv.1 pk cfg hcfg
    match param with
    | 0 =>
      simp only at hstep
      cases hadd : checkedAddU64 val cfg0.creatorFeeRate with
      | none => rw [hadd] at hstep; simp only at hstep; contradiction
      | some sum =>
        rw [hadd] at hstep; simp only at hstep
        have ⟨hsum, _, _, _⟩ := checkedAddU64_eq_some hadd
        split at hstep
        · rename_i hlt
          cases hstep
          exact lift { cfg0 with tradeFeeRate := val }
            ⟨by dsimp; omega, hp0, hf0, hpf0, hc0, by dsimp; omega, hs0⟩ rfl
        · contradiction
    | 1 =>
      simp only at hstep
      split at hstep; · contradiction
      cases hadd : checkedAddU64 val cfg0.fundFeeRate with
      | none => rw [hadd] at hstep; simp only at hstep; contradiction
      | some sum =>
        rw [hadd] at hstep; simp only at hstep
        have ⟨hsum, _, _, _⟩ := checkedAddU64_eq_some hadd
        split at hstep
        · rename_i hvalLe hsumLe
          cases hstep
          exact lift { cfg0 with protocolFeeRate := val }
            ⟨ht0, by dsimp; omega, hf0, by dsimp; omega, hc0, htc0, hs0⟩ rfl
        · contradiction
    | 2 =>
      simp only at hstep
      split at hstep; · contradiction
      cases hadd : checkedAddU64 val cfg0.protocolFeeRate with
      | none => rw [hadd] at hstep; simp only at hstep; contradiction
      | some sum =>
        rw [hadd] at hstep; simp only at hstep
        have ⟨hsum, _, _, _⟩ := checkedAddU64_eq_some hadd
        split at hstep
        · rename_i hvalLe hsumLe
          cases hstep
          exact lift { cfg0 with fundFeeRate := val }
            ⟨ht0, hp0, by dsimp; omega, by dsimp; omega, hc0, htc0, hs0⟩ rfl
        · contradiction
    | 3 =>
      simp only at hstep
      cases rem with
      | none => simp only at hstep; contradiction
      | some newOwner =>
        simp only at hstep
        split at hstep; · contradiction
        cases hstep
        exact lift { cfg0 with protocolOwner := newOwner }
          ⟨ht0, hp0, hf0, hpf0, hc0, htc0, hs0⟩ rfl
    | 4 =>
      simp only at hstep
      cases rem with
      | none => simp only at hstep; contradiction
      | some newFundOwner =>
        simp only at hstep
        split at hstep; · contradiction
        cases hstep
        exact lift { cfg0 with fundOwner := newFundOwner }
          ⟨ht0, hp0, hf0, hpf0, hc0, htc0, hs0⟩ rfl
    | 5 =>
      simp only at hstep
      cases hstep
      exact lift { cfg0 with createPoolFee := val }
        ⟨ht0, hp0, hf0, hpf0, hc0, htc0, hs0⟩ rfl
    | 6 =>
      simp only at hstep
      cases hstep
      exact lift { cfg0 with disableCreatePool := val != 0 }
        ⟨ht0, hp0, hf0, hpf0, hc0, htc0, hs0⟩ rfl
    | 7 =>
      simp only at hstep
      cases hadd : checkedAddU64 val cfg0.tradeFeeRate with
      | none => rw [hadd] at hstep; simp only at hstep; contradiction
      | some sum =>
        rw [hadd] at hstep; simp only at hstep
        have ⟨hsum, _, _, _⟩ := checkedAddU64_eq_some hadd
        split at hstep
        · rename_i hlt
          cases hstep
          exact lift { cfg0 with creatorFeeRate := val }
            ⟨ht0, hp0, hf0, hpf0, by dsimp; omega, by dsimp; omega, hs0⟩ rfl
        · contradiction
    | 8 =>
      simp only at hstep
      split at hstep
      · rename_i hle
        cases hstep
        exact lift { cfg0 with creatorFeeShareRate := val }
          ⟨ht0, hp0, hf0, hpf0, hc0, htc0, hle⟩ rfl
      · contradiction
    | n + 9 =>
      simp only at hstep; contradiction

/-- `execUpdatePoolStatus` preserves `GlobalInv`. -/
theorem execUpdatePoolStatus_preserves_inv
    {s s' : CpmmState} {auth : AccountMeta} {poolPk : Pubkey} {status : Nat}
    (hinv : GlobalInv s)
    (hstep : execUpdatePoolStatus s auth poolPk status = .ok s') :
    GlobalInv s' := by
  simp only [execUpdatePoolStatus] at hstep
  split at hstep; · contradiction
  split at hstep; · contradiction
  split at hstep; · contradiction
  cases hp0 : s.pools poolPk with
  | none => rw [hp0] at hstep; simp only at hstep; contradiction
  | some p0 =>
    rw [hp0] at hstep; simp only at hstep
    cases hstep
    refine ⟨hinv.1, ?_⟩
    intro pk p hp
    by_cases heq : pk = poolPk
    · subst heq
      simp only [ite_true, Option.some.injEq] at hp
      subst hp
      exact hinv.2 pk p0 hp0
    · simp only [heq, ite_false] at hp
      exact hinv.2 pk p hp

/-- `execCollectExcessLamports` preserves `GlobalInv` (and leaves all vault balances untouched). -/
theorem execCollectExcessLamports_preserves_inv
    {s s' : CpmmState} {roles : AdminRoles} {wallet : AccountMeta}
    {wLamports : Nat} {sources : List ExcessLamportsSource}
    (hinv : GlobalInv s)
    (hstep : execCollectExcessLamports s roles wallet wLamports sources = .ok s') :
    GlobalInv s' := by
  simp only [execCollectExcessLamports] at hstep
  split at hstep; · contradiction
  split at hstep; · contradiction
  split at hstep; · contradiction
  cases hloop1 : runTokenExcessLoop s.tokens roles.authorityPda sources with
  | error e => rw [hloop1] at hstep; simp only at hstep; contradiction
  | ok tokens' =>
    rw [hloop1] at hstep; simp only at hstep
    have htok : tokens' = s.tokens := runTokenExcessLoop_preserves_tokens hloop1
    cases hloop2 : runPdaExcessLoop wLamports sources with
    | error e => rw [hloop2] at hstep; simp only at hstep; contradiction
    | ok _ =>
      rw [hloop2] at hstep; simp only at hstep
      cases hstep
      rw [htok]
      exact hinv

/--
  **Main Inductive Invariant Theorem for Subsystem D (`stepD_preserves_inv`)**:
  Every valid execution of any Subsystem D instruction (`create_amm_config`, `update_amm_config`,
  `update_pool_status`, `create_permission_pda`, `close_permission_pda`,
  `create_support_mint_associated`, `close_support_mint_associated`, `collect_excess_lamports`)
  preserves `GlobalInv` (both `ConfigInvariant` for all configs and `PoolInvariant` for all pools).
-/
theorem stepD_preserves_inv
    {s s' : CpmmState} {a : ActionD}
    (hinv : GlobalInv s)
    (hstep : stepD s a = .ok s') :
    GlobalInv s' := by
  cases a with
  | createAmmConfig roles owner cfgPk idx tfr pfr ffr cpf cfr =>
    exact execCreateAmmConfig_preserves_inv hinv hstep
  | updateAmmConfig owner cfgPk param val rem =>
    exact execUpdateAmmConfig_preserves_inv hinv hstep
  | updatePoolStatus auth poolPk status =>
    exact execUpdatePoolStatus_preserves_inv hinv hstep
  | createPermissionPda roles owner permAuth =>
    simp only [stepD, execCreatePermissionPda] at hstep
    split at hstep; · contradiction
    split at hstep; · contradiction
    cases hstep; exact hinv
  | closePermissionPda roles owner permAuth =>
    simp only [stepD, execClosePermissionPda] at hstep
    split at hstep; · contradiction
    split at hstep; · contradiction
    cases hstep; exact hinv
  | createSupportMintAssociated roles owner mint =>
    simp only [stepD, execCreateSupportMintAssociated] at hstep
    split at hstep; · contradiction
    split at hstep; · contradiction
    cases hm : s.tokens.mints mint with
    | none => rw [hm] at hstep; simp only at hstep; contradiction
    | some m =>
      rw [hm] at hstep; simp only at hstep
      split at hstep; · contradiction
      split at hstep; · contradiction
      cases hstep; exact hinv
  | closeSupportMintAssociated roles owner mint =>
    simp only [stepD, execCloseSupportMintAssociated] at hstep
    split at hstep; · contradiction
    split at hstep; · contradiction
    cases hm : s.tokens.mints mint with
    | none => rw [hm] at hstep; simp only at hstep; contradiction
    | some m =>
      rw [hm] at hstep; simp only at hstep
      split at hstep; · contradiction
      split at hstep; · contradiction
      cases hstep; exact hinv
  | collectExcessLamports roles wallet wLamports sources =>
    exact execCollectExcessLamports_preserves_inv hinv hstep

end Solana.Protocols.RaydiumCpmm.SubD
