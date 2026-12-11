/-
  Solana/Protocols/RaydiumCpmm/SubA.lean — Formal Verification of Subsystem A:
  Pool Initialization (`initialize`, `initialize_v2`, `initialize_with_permission`) &
  Liquidity (`deposit`, `withdraw`) for `raydium-cp-swap`.

  1:1 verbatim translation of:
    - `programs/cp-swap/src/instructions/initialize.rs`
    - `programs/cp-swap/src/instructions/initialize_v2.rs` (PR #83)
    - `programs/cp-swap/src/instructions/initialize_with_permission.rs`
    - `programs/cp-swap/src/instructions/deposit.rs`
    - `programs/cp-swap/src/instructions/withdraw.rs`
    - `programs/cp-swap/src/utils/token.rs`
    - `programs/cp-swap/src/curve/constant_product.rs`
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.RaydiumCpmm.Shared

namespace Solana.Protocols.RaydiumCpmm

open Solana.Runtime
open Solana.Protocols.SplToken

/-! ### 1. Exact Curve & Token-2022 Fee Helpers (`curve/constant_product.rs`, `utils/token.rs`) -/

/-- Minimum permanently locked LP tokens (`instructions/initialize.rs:378`). -/
def LOCK_LP_AMOUNT : Nat := 100

/-- Rounding direction for LP-to-trading-token conversions (`curve/calculator.rs:30-35`). -/
inductive RoundDirection where
  | floor
  | ceiling
  deriving DecidableEq, Repr

/-- Bitwise pool status check (`states/pool.rs:196-199`):
    bit 0 = Deposit, bit 1 = Withdraw, bit 2 = Swap. `true` means enabled (bit = 0). -/
@[inline] def getStatusByBit (status : Nat) (bit : Nat) : Bool :=
  (status / (2 ^ bit)) % 2 == 0

/-- Exact `ConstantProductCurve::lp_tokens_to_trading_tokens` (`curve/constant_product.rs:50-90`). -/
def lpTokensToTradingTokens
    (lpTokenAmount lpTokenSupply token0VaultAmount token1VaultAmount : Nat)
    (roundDir : RoundDirection) : Option (Nat × Nat) :=
  if lpTokenSupply == 0 then none
  else
    let t0 := (lpTokenAmount * token0VaultAmount) / lpTokenSupply
    let t1 := (lpTokenAmount * token1VaultAmount) / lpTokenSupply
    match roundDir with
    | .floor => some (t0, t1)
    | .ceiling =>
      let r0 := (lpTokenAmount * token0VaultAmount) % lpTokenSupply
      let t0' := if r0 > 0 && t0 > 0 then t0 + 1 else t0
      let r1 := (lpTokenAmount * token1VaultAmount) % lpTokenSupply
      let t1' := if r1 > 0 && t1 > 0 then t1 + 1 else t1
      some (t0', t1')

/-- Exact `utils/token.rs:335-360` (`is_supported_mint` + `support_mint_associated_is_initialized`).
    Allows Legacy SPL Token, admin-whitelisted `SupportMintAssociated` PDAs, or Token-2022 mints
    without `TransferHook`, `PermanentDelegate`, or `NonTransferable`. -/
def isSupportedMint (s : CpmmState) (mintPk : Pubkey) (mint : Mint) : Bool :=
  match mint.programKind with
  | .splToken => true
  | .token2022 =>
    if s.supportedMints mintPk then true
    else
      mint.extensions.transferHook.isNone &&
      mint.extensions.permanentDelegate.isNone &&
      !mint.extensions.nonTransferable

/-- Exact `utils/token.rs:289-304` (`get_transfer_fee`). -/
def getTransferFee (mint : Mint) (preFeeAmount : Nat) : Nat :=
  match mint.programKind, mint.extensions.transferFee with
  | .token2022, some cfg => calculateTransferFee cfg preFeeAmount
  | _, _                 => 0

/-- Exact `utils/token.rs:254-286` (`get_transfer_inverse_fee`). -/
def getTransferInverseFee (mint : Mint) (postFeeAmount : Nat) : RuntimeResult Nat :=
  match mint.programKind with
  | .splToken => .ok 0
  | .token2022 =>
    if postFeeAmount == 0 then
      .error (.ProgramError 6001) -- InvalidInput
    else
      match mint.extensions.transferFee with
      | none => .ok 0
      | some cfg =>
        if cfg.feeBps ≥ MAX_FEE_BPS then
          .ok cfg.maxFee
        else if cfg.feeBps == 0 then
          .ok 0
        else
          let denom := MAX_FEE_BPS - cfg.feeBps
          let num := postFeeAmount * cfg.feeBps
          let rawInv := (num + denom - 1) / denom
          let invFee := Nat.min rawInv cfg.maxFee
          if postFeeAmount + invFee > U64_MAX then
            .error (.ProgramError 6003) -- MathOverflow
          else
            let feeCheck := calculateTransferFee cfg (postFeeAmount + invFee)
            if invFee != feeCheck then
              .error (.ProgramError 6012) -- TransferFeeCalculateNotMatch
            else
              .ok invFee

/-! ### 2. Exact On-Chain Authority & Disjointness Invariant -/

/--
  On-chain PDA & Authority Invariant for Raydium CPMM (`authPda` = PDA `[AUTH_SEED]`):
    1. Every pool's vaults are owned by `authPda` (`create_token_account(&accounts.authority, ...)`).
    2. Distinct pools have disjoint vault pubkeys (enforced by PDA `[POOL_VAULT_SEED, pool_state, mint]`
       and `initialize_account3` failing on already-initialized accounts).
-/
def PoolAuthorityInv (authPda : Pubkey) (s : CpmmState) : Prop :=
  (∀ pk p, s.pools pk = some p →
    (∃ v0, s.tokens.accounts p.token0Vault = some v0 ∧ v0.owner = authPda) ∧
    (∃ v1, s.tokens.accounts p.token1Vault = some v1 ∧ v1.owner = authPda)) ∧
  (∀ pk1 pk2 p1 p2,
    s.pools pk1 = some p1 → s.pools pk2 = some p2 → pk1 ≠ pk2 →
    p1.token0Vault ≠ p2.token0Vault ∧
    p1.token0Vault ≠ p2.token1Vault ∧
    p1.token1Vault ≠ p2.token0Vault ∧
    p1.token1Vault ≠ p2.token1Vault)

/-- Combined inductive invariant for Subsystem A (directly implies `GlobalInv`). -/
def InvA (authPda : Pubkey) (s : CpmmState) : Prop :=
  GlobalInv s ∧ PoolAuthorityInv authPda s

/-! ### 3. Subsystem A Actions & Exact 1:1 State Transitions -/

/-- Parameters shared by `initialize`, `initialize_v2`, and `initialize_with_permission`. -/
structure InitParams where
  payer          : Pubkey
  poolCreator    : Pubkey
  ammConfigPk    : Pubkey
  poolPk         : Pubkey
  token0MintPk   : Pubkey
  token1MintPk   : Pubkey
  lpMintPk       : Pubkey
  payerToken0Pk  : Pubkey
  payerToken1Pk  : Pubkey
  payerLpTokenPk : Pubkey
  token0VaultPk  : Pubkey
  token1VaultPk  : Pubkey
  initAmount0    : Nat
  initAmount1    : Nat
  openTime       : Nat
  blockTimestamp : Nat

/-- All 5 instructions in Subsystem A. -/
inductive ActionA where
  | initPool (p : InitParams)
  | initializeV2 (p : InitParams) (creatorFeeOn : Option CreatorFeeOn)
  | initializeWithPermission (p : InitParams) (hasPermission : Bool) (creatorFeeOn : CreatorFeeOn)
  | deposit
      (owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk : Pubkey)
      (lpTokenAmount maxToken0 maxToken1 : Nat)
  | withdraw
      (owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk : Pubkey)
      (lpTokenAmount minToken0 minToken1 : Nat)

/-- Helper: lift `TokenError` to `RuntimeError`. -/
@[inline] def liftTokenResult {α : Type} : TokenResult α → RuntimeResult α
  | .ok a    => .ok a
  | .error _ => .error (.ProgramError 7000)

/--
  Exact 1:1 translation of `initialize_pool` (`instructions/initialize.rs:263-441`),
  shared by `initialize`, `initialize_v2`, and `initialize_with_permission`.
-/
def execInitializePool (authPda : Pubkey) (s : CpmmState) (p : InitParams)
    (enableCreatorFee : Bool) (creatorFeeOn : CreatorFeeOn) : RuntimeResult CpmmState :=
  -- Off-curve PDA `authPda` can never be a transaction `Signer`
  if p.payer == authPda then
    .error (.MissingRequiredSignature p.payer)
  -- `pool_state` must be uninitialized (`owner == system_program::ID`, `initialize.rs:451`)
  else if (s.pools p.poolPk).isSome then
    .error (.ProgramError 6002) -- NotApproved
  -- `token_0_mint.key() < token_1_mint.key()` implies distinct mints & distinct vault PDAs (`initialize.rs:54`)
  else if p.token0MintPk == p.token1MintPk || p.token0VaultPk == p.token1VaultPk then
    .error (.ProgramError 6001)
  -- `create_token_account` / `initialize_account3` requires uninitialized vault & lp_mint accounts
  else if (s.tokens.accounts p.token0VaultPk).isSome ||
          (s.tokens.accounts p.token1VaultPk).isSome ||
          (s.tokens.mints p.lpMintPk).isSome ||
          (s.tokens.accounts p.payerLpTokenPk).isSome then
    .error (.ProgramError 6002)
  else if p.payerLpTokenPk == p.token0VaultPk || p.payerLpTokenPk == p.token1VaultPk then
    .error (.ProgramError 6001)
  else
    match s.configs p.ammConfigPk, s.tokens.mints p.token0MintPk, s.tokens.mints p.token1MintPk,
          s.tokens.accounts p.payerToken0Pk, s.tokens.accounts p.payerToken1Pk with
    | some cfg, some m0, some m1, some pt0, some pt1 =>
      -- `initialize.rs:271-279`: `is_supported_mint`
      if !isSupportedMint s p.token0MintPk m0 || !isSupportedMint s p.token1MintPk m1 then
        .error (.ProgramError 6009) -- NotSupportMint
      -- `initialize.rs:281-283`: `disable_create_pool`
      else if cfg.disableCreatePool then
        .error (.ProgramError 6002) -- NotApproved
      -- `initialize.rs:81-94`: `token::mint` and `token::authority = payer`
      else if pt0.mint != p.token0MintPk || pt0.owner != p.payer ||
              pt1.mint != p.token1MintPk || pt1.owner != p.payer then
        .error (.ProgramError 6001)
      else if p.initAmount0 > U64_MAX || p.initAmount1 > U64_MAX then
        .error (.ProgramError 6003)
      else
        -- `initialize.rs:289-317`: create vaults owned by `authPda`, plus `lp_mint` & `payer_lp_token`
        let v0Init : TokenAccount := {
          programKind := m0.programKind, mint := p.token0MintPk, owner := authPda, amount := 0
        }
        let v1Init : TokenAccount := {
          programKind := m1.programKind, mint := p.token1MintPk, owner := authPda, amount := 0
        }
        let lpMintInit : Mint := {
          programKind := .splToken, mintAuthority := some authPda, freezeAuthority := none,
          supply := 0, decimals := 9, isInitialized := true
        }
        let payerLpInit : TokenAccount := {
          programKind := .splToken, mint := p.lpMintPk, owner := p.payer, amount := 0
        }
        let ts0 := (((s.tokens.setAccount p.token0VaultPk v0Init)
          |>.setAccount p.token1VaultPk v1Init)
          |>.setMint p.lpMintPk lpMintInit)
          |>.setAccount p.payerLpTokenPk payerLpInit
        -- `initialize.rs:332-340`: transfer `init_amount_0` to `token_0_vault`
        match (if p.initAmount0 == 0 then .ok ts0
               else (liftTokenResult (transferChecked ts0 m0.programKind p.payerToken0Pk p.token0MintPk
                       p.token0VaultPk p.payer true p.initAmount0 m0.decimals)).map (·.newState)) with
        | .error e => .error e
        | .ok ts1 =>
          -- `initialize.rs:342-350`: transfer `init_amount_1` to `token_1_vault`
          match (if p.initAmount1 == 0 then .ok ts1
                 else (liftTokenResult (transferChecked ts1 m1.programKind p.payerToken1Pk p.token1MintPk
                         p.token1VaultPk p.payer true p.initAmount1 m1.decimals)).map (·.newState)) with
          | .error e => .error e
          | .ok ts2 =>
            -- `initialize.rs:352-371`: unpack actual post-transfer vault balances & `validate_supply`
            match ts2.accounts p.token0VaultPk, ts2.accounts p.token1VaultPk with
            | some v0, some v1 =>
              if v0.amount == 0 || v1.amount == 0 then
                .error (.ProgramError 6005) -- EmptySupply
              else
                -- `initialize.rs:373-395`: `liquidity = isqrt(v0 * v1)`, `lock_lp_amount = 100`
                let liquidity := (v0.amount * v1.amount).sqrt
                if liquidity < LOCK_LP_AMOUNT || liquidity > U64_MAX then
                  .error (.ProgramError 6010) -- InitLpAmountTooLess
                else
                  let mintAmt := liquidity - LOCK_LP_AMOUNT
                  match liftTokenResult (mintTo ts2 .splToken p.lpMintPk p.payerLpTokenPk authPda true mintAmt) with
                  | .error e => .error e
                  | .ok ts3 =>
                    let effOpenTime := if p.openTime ≤ p.blockTimestamp then p.blockTimestamp + 1 else p.openTime
                    let newPool : PoolState := {
                      ammConfig := p.ammConfigPk
                      poolCreator := p.poolCreator
                      token0Vault := p.token0VaultPk
                      token1Vault := p.token1VaultPk
                      lpMint := p.lpMintPk
                      token0Mint := p.token0MintPk
                      token1Mint := p.token1MintPk
                      token0Program := m0.programKind
                      token1Program := m1.programKind
                      status := 0
                      lpSupply := liquidity
                      protocolFeesToken0 := 0
                      protocolFeesToken1 := 0
                      fundFeesToken0 := 0
                      fundFeesToken1 := 0
                      creatorFeesToken0 := 0
                      creatorFeesToken1 := 0
                      openTime := effOpenTime
                      creatorFeeOn := creatorFeeOn
                      enableCreatorFee := enableCreatorFee
                    }
                    .ok { s with
                      tokens := ts3
                      pools := fun k => if k = p.poolPk then some newPool else s.pools k
                    }
            | _, _ => .error (.ProgramError 6004)
    | _, _, _, _, _ => .error (.ProgramError 6001)

/-- Exact 1:1 translation of `deposit` (`instructions/deposit.rs:87-205`). -/
def execDeposit (authPda : Pubkey) (s : CpmmState)
    (owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk : Pubkey)
    (lpTokenAmount maxToken0 maxToken1 : Nat) : RuntimeResult CpmmState :=
  -- Off-curve PDA `authPda` can never be a transaction `Signer`
  if owner == authPda then
    .error (.MissingRequiredSignature owner)
  -- `deposit.rs:93`: `require_gt!(lp_token_amount, 0)`
  else if lpTokenAmount == 0 || lpTokenAmount > U64_MAX then
    .error (.ProgramError 6001)
  else
    match s.pools poolPk with
    | none => .error (.ProgramError 6001)
    | some pool =>
      -- `deposit.rs:96-98`: `get_status_by_bit(Deposit)`
      if !getStatusByBit pool.status 0 then
        .error (.ProgramError 6002) -- NotApproved
      else
        match s.tokens.accounts pool.token0Vault, s.tokens.accounts pool.token1Vault,
              s.tokens.accounts token0AcctPk, s.tokens.accounts token1AcctPk,
              s.tokens.accounts ownerLpTokenPk,
              s.tokens.mints pool.token0Mint, s.tokens.mints pool.token1Mint with
        | some v0, some v1, some u0, some u1, some ulp, some m0, some m1 =>
          -- `deposit.rs:28-45`: `token::authority = owner`, `token::mint = vault.mint`
          if u0.owner != owner || u1.owner != owner || ulp.owner != owner ||
             u0.mint != v0.mint || u1.mint != v1.mint then
            .error (.ProgramError 6001)
          else
            -- `deposit.rs:99-102`: `vault_amount_without_fee`
            match pool.vaultAmountWithoutFee v0.amount v1.amount with
            | .error e => .error e
            | .ok (total0, total1) =>
              -- `deposit.rs:103-113`: `lp_tokens_to_trading_tokens(..., Ceiling)`
              match lpTokensToTradingTokens lpTokenAmount pool.lpSupply total0 total1 .ceiling with
              | none => .error (.ProgramError 6006) -- ZeroTradingTokens
              | some (t0, t1) =>
                if t0 == 0 || t1 == 0 then
                  .error (.ProgramError 6006)
                else if t0 > U64_MAX || t1 > U64_MAX then
                  .error (.ProgramError 6003)
                else
                  -- `deposit.rs:115-132`: `get_transfer_inverse_fee`
                  match getTransferInverseFee m0 t0, getTransferInverseFee m1 t1 with
                  | .ok fee0, .ok fee1 =>
                    if t0 + fee0 > U64_MAX || t1 + fee1 > U64_MAX then
                      .error (.ProgramError 6003)
                    else
                      let xfer0 := t0 + fee0
                      let xfer1 := t1 + fee1
                      -- `deposit.rs:158-162`: slippage check
                      if xfer0 > maxToken0 || xfer1 > maxToken1 then
                        .error (.ProgramError 6007) -- ExceededSlippage
                      else if pool.lpSupply + lpTokenAmount > U64_MAX then
                        .error (.ProgramError 6003)
                      else
                        -- `deposit.rs:164-176`: transfer token 0
                        match liftTokenResult (transferChecked s.tokens m0.programKind token0AcctPk
                                pool.token0Mint pool.token0Vault owner true xfer0 m0.decimals) with
                        | .error e => .error e
                        | .ok out0 =>
                          -- `deposit.rs:178-190`: transfer token 1
                          match liftTokenResult (transferChecked out0.newState m1.programKind token1AcctPk
                                  pool.token1Mint pool.token1Vault owner true xfer1 m1.decimals) with
                          | .error e => .error e
                          | .ok out1 =>
                            -- `deposit.rs:192-201`: update `lp_supply` and `token_mint_to`
                            match liftTokenResult (mintTo out1.newState .splToken pool.lpMint
                                    ownerLpTokenPk authPda true lpTokenAmount) with
                            | .error e => .error e
                            | .ok tsFinal =>
                              let pool' := { pool with lpSupply := pool.lpSupply + lpTokenAmount }
                              .ok { s with
                                tokens := tsFinal
                                pools := fun k => if k = poolPk then some pool' else s.pools k
                              }
                  | .error e, _ => .error e
                  | _, .error e => .error e
        | _, _, _, _, _, _, _ => .error (.ProgramError 6001)

/-- Exact 1:1 translation of `withdraw` (`instructions/withdraw.rs:99-220`).
    NOTE: Faithfully omits `token::authority = owner` and `token_i_account != token_i_vault`
    on `token_0_account` / `token_1_account` (`withdraw.rs:38-50`), matching the real Rust code! -/
def execWithdraw (authPda : Pubkey) (s : CpmmState)
    (owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk : Pubkey)
    (lpTokenAmount minToken0 minToken1 : Nat) : RuntimeResult CpmmState :=
  if owner == authPda then
    .error (.MissingRequiredSignature owner)
  -- `withdraw.rs:105`: `require_gt!(lp_token_amount, 0)`
  else if lpTokenAmount == 0 || lpTokenAmount > U64_MAX then
    .error (.ProgramError 6001)
  else
    match s.pools poolPk with
    | none => .error (.ProgramError 6001)
    | some pool =>
      -- `withdraw.rs:109-111`: `get_status_by_bit(Withdraw)`
      if !getStatusByBit pool.status 1 then
        .error (.ProgramError 6002)
      else
        match s.tokens.accounts pool.token0Vault, s.tokens.accounts pool.token1Vault,
              s.tokens.accounts token0AcctPk, s.tokens.accounts token1AcctPk,
              s.tokens.accounts ownerLpTokenPk,
              s.tokens.mints pool.token0Mint, s.tokens.mints pool.token1Mint with
        | some v0, some v1, some u0, some u1, some ulp, some m0, some m1 =>
          -- `withdraw.rs:32-50, 106`
          if ulp.owner != owner || ulp.amount < lpTokenAmount ||
             u0.mint != v0.mint || u1.mint != v1.mint then
            .error (.ProgramError 6001)
          else
            -- `withdraw.rs:112-115`: `vault_amount_without_fee`
            match pool.vaultAmountWithoutFee v0.amount v1.amount with
            | .error e => .error e
            | .ok (total0, total1) =>
              -- `withdraw.rs:116-126`: `lp_tokens_to_trading_tokens(..., Floor)`
              match lpTokensToTradingTokens lpTokenAmount pool.lpSupply total0 total1 .floor with
              | none => .error (.ProgramError 6006)
              | some (r0, r1) =>
                if r0 == 0 || r1 == 0 then
                  .error (.ProgramError 6006)
                else if r0 > U64_MAX || r1 > U64_MAX then
                  .error (.ProgramError 6003)
                else
                  -- `withdraw.rs:127-147`: clamp to `total_token_i_amount` & compute post-fee receive amount
                  let t0 := Nat.min total0 r0
                  let t1 := Nat.min total1 r1
                  let fee0 := getTransferFee m0 t0
                  let fee1 := getTransferFee m1 t1
                  if t0 < fee0 || t1 < fee1 then
                    .error (.ProgramError 6003)
                  else
                    let recv0 := t0 - fee0
                    let recv1 := t1 - fee1
                    -- `withdraw.rs:172-176`: slippage check on post-fee received amount
                    if recv0 < minToken0 || recv1 < minToken1 then
                      .error (.ProgramError 6007)
                    -- `withdraw.rs:178`: `pool_state.lp_supply.checked_sub(lp_token_amount)`
                    else if pool.lpSupply < lpTokenAmount then
                      .error (.ProgramError 6003)
                    else
                      -- `withdraw.rs:179-186`: `token_burn`
                      match liftTokenResult (burn s.tokens .splToken ownerLpTokenPk pool.lpMint
                              owner true lpTokenAmount) with
                      | .error e => .error e
                      | .ok ts1 =>
                        -- `withdraw.rs:188-201`: transfer token 0 from vault to user
                        match liftTokenResult (transferChecked ts1 m0.programKind pool.token0Vault
                                pool.token0Mint token0AcctPk authPda true t0 m0.decimals) with
                        | .error e => .error e
                        | .ok out0 =>
                          -- `withdraw.rs:203-216`: transfer token 1 from vault to user
                          match liftTokenResult (transferChecked out0.newState m1.programKind pool.token1Vault
                                  pool.token1Mint token1AcctPk authPda true t1 m1.decimals) with
                          | .error e => .error e
                          | .ok out1 =>
                            let pool' := { pool with lpSupply := pool.lpSupply - lpTokenAmount }
                            .ok { s with
                              tokens := out1.newState
                              pools := fun k => if k = poolPk then some pool' else s.pools k
                            }
        | _, _, _, _, _, _, _ => .error (.ProgramError 6001)

/-- Unified Subsystem A transition function (`stepA`). -/
def stepA (authPda : Pubkey) (s : CpmmState) (act : ActionA) : RuntimeResult CpmmState :=
  match act with
  | .initPool p =>
    -- `instructions/initialize.rs:222-230`
    execInitializePool authPda s p false .bothToken
  | .initializeV2 p feeOnOpt =>
    -- `instructions/initialize_v2.rs:217-229`
    match feeOnOpt with
    | some feeOn => execInitializePool authPda s p true feeOn
    | none       => execInitializePool authPda s p false .bothToken
  | .initializeWithPermission p hasPerm feeOn =>
    -- `instructions/initialize_with_permission.rs:144-151, 226-234`
    if !hasPerm then .error (.ProgramError 6002)
    else execInitializePool authPda s p true feeOn
  | .deposit owner poolPk lpPk t0Pk t1Pk lpAmt max0 max1 =>
    execDeposit authPda s owner poolPk lpPk t0Pk t1Pk lpAmt max0 max1
  | .withdraw owner poolPk lpPk t0Pk t1Pk lpAmt min0 min1 =>
    execWithdraw authPda s owner poolPk lpPk t0Pk t1Pk lpAmt min0 min1

/-! ### 4. Machine-Checked Economic, Rounding & Fee-Delivery Theorems -/

/-- **Theorem A1 (Exact Token-2022 Inverse-Fee Delivery in `deposit`)**:
    Whenever `getTransferInverseFee mint postFee = .ok fee` and `postFee + fee ≤ U64_MAX`,
    transferring `postFee + fee` delivers EXACTLY `postFee` after Token-2022 transfer fee deduction. -/
theorem getTransferInverseFee_exact_delivery
    (mint : Mint) (postFee fee : Nat)
    (h : getTransferInverseFee mint postFee = .ok fee) :
    (postFee + fee) - getTransferFee mint (postFee + fee) = postFee := by
  unfold getTransferInverseFee at h
  unfold getTransferFee
  cases hk : mint.programKind with
  | splToken =>
    simp [hk] at h; cases h; simp
  | token2022 =>
    simp [hk] at h
    by_cases hp0 : postFee = 0
    · simp [hp0] at h
    · simp [hp0] at h
      cases htf : mint.extensions.transferFee with
      | none => simp [htf] at h; cases h; simp
      | some cfg =>
        simp [htf] at h
        by_cases hbps : cfg.feeBps ≥ MAX_FEE_BPS
        · simp [hbps] at h; cases h
          dsimp only
          unfold calculateTransferFee
          have hbps0 : cfg.feeBps ≠ 0 := by unfold MAX_FEE_BPS at hbps; omega
          have h1 : ¬((decide (cfg.feeBps = 0) || decide (postFee + cfg.maxFee = 0)) = true) := by
            simp [hbps0]; omega
          rw [ite_eq_right h1, ite_eq_left hbps]
          simp
        · simp [hbps] at h
          by_cases hbps0 : cfg.feeBps = 0
          · simp [hbps0] at h; cases h
            dsimp only; unfold calculateTransferFee; simp [hbps0]
          · simp [hbps0] at h
            dsimp only
            by_cases hovf : postFee + Nat.min ((postFee * cfg.feeBps + (MAX_FEE_BPS - cfg.feeBps) - 1) / (MAX_FEE_BPS - cfg.feeBps)) cfg.maxFee > U64_MAX
            · rw [ite_eq_left hovf] at h; cases h
            · rw [ite_eq_right hovf] at h
              generalize hinv_def : Nat.min ((postFee * cfg.feeBps + (MAX_FEE_BPS - cfg.feeBps) - 1) / (MAX_FEE_BPS - cfg.feeBps)) cfg.maxFee = invFee at h ⊢
              by_cases hchk : invFee = calculateTransferFee cfg (postFee + invFee)
              · rw [ite_eq_left hchk] at h
                cases h
                rw [← hchk]; omega
              · rw [ite_eq_right hchk] at h
                cases h

/-- **Theorem A2 (`deposit` Ceiling Rounding Prevents LP Dilution)**:
    When `lpTokensToTradingTokens` runs with `RoundDirection.ceiling` and returns `(t0, t1)`
    with `t0 > 0 ∧ t1 > 0`, the pool's reserve-per-LP ratio NEVER decreases for either token. -/
theorem deposit_ceiling_no_dilution
    (lpAmt lpSup v0 v1 t0 t1 : Nat)
    (h : lpTokensToTradingTokens lpAmt lpSup v0 v1 .ceiling = some (t0, t1))
    (ht0 : t0 > 0) (ht1 : t1 > 0) :
    (v0 + t0) * lpSup ≥ v0 * (lpSup + lpAmt) ∧
    (v1 + t1) * lpSup ≥ v1 * (lpSup + lpAmt) := by
  unfold lpTokensToTradingTokens at h
  by_cases hsup0 : lpSup = 0
  · simp [hsup0] at h
  · rw [ite_eq_right (by simp [hsup0])] at h
    dsimp only at h
    cases h
    have hsupPos : lpSup > 0 := Nat.pos_of_ne_zero hsup0
    have hceil : ∀ v : Nat,
        (if (decide (lpAmt * v % lpSup > 0) && decide (lpAmt * v / lpSup > 0)) = true
         then lpAmt * v / lpSup + 1 else lpAmt * v / lpSup) > 0 →
        (if (decide (lpAmt * v % lpSup > 0) && decide (lpAmt * v / lpSup > 0)) = true
         then lpAmt * v / lpSup + 1 else lpAmt * v / lpSup) * lpSup ≥ lpAmt * v := by
      intro v hpos
      have hdiv := Nat.div_add_mod (lpAmt * v) lpSup
      have hmod := Nat.mod_lt (lpAmt * v) hsupPos
      by_cases hc : (decide (lpAmt * v % lpSup > 0) && decide (lpAmt * v / lpSup > 0)) = true
      · rw [ite_eq_left hc]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (lpAmt * v / lpSup) lpSup]
        omega
      · rw [ite_eq_right hc] at hpos ⊢
        have hr0 : lpAmt * v % lpSup = 0 := by
          by_cases hrem : lpAmt * v % lpSup = 0
          · exact hrem
          · exfalso
            have h1 : decide (lpAmt * v % lpSup > 0) = true := decide_eq_true (by omega)
            have h2 : decide (lpAmt * v / lpSup > 0) = true := decide_eq_true hpos
            exact hc (by rw [h1, h2]; rfl)
        rw [Nat.mul_comm (lpAmt * v / lpSup) lpSup]
        omega
    have h0 := hceil v0 ht0
    have h1 := hceil v1 ht1
    constructor
    · rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm v0 lpAmt]; omega
    · rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm v1 lpAmt]; omega

/-- **Theorem A3 (`withdraw` Floor Rounding Prevents Value Extraction & Vault Draining)**:
    When `lpTokensToTradingTokens` runs with `RoundDirection.floor` and `lpAmt ≤ lpSup`,
    (1) the withdrawn amounts never exceed proportional share (remaining LP value never decreases), and
    (2) whenever `lpAmt < lpSup` and `v0, v1 > 0`, withdrawn amounts are STRICTLY less than `v0, v1`. -/
theorem withdraw_floor_no_extraction
    (lpAmt lpSup v0 v1 t0 t1 : Nat)
    (h : lpTokensToTradingTokens lpAmt lpSup v0 v1 .floor = some (t0, t1))
    (hle : lpAmt ≤ lpSup) :
    t0 ≤ v0 ∧ t1 ≤ v1 ∧
    (v0 - t0) * lpSup ≥ v0 * (lpSup - lpAmt) ∧
    (v1 - t1) * lpSup ≥ v1 * (lpSup - lpAmt) ∧
    (lpAmt < lpSup → v0 > 0 → t0 < v0) ∧
    (lpAmt < lpSup → v1 > 0 → t1 < v1) := by
  unfold lpTokensToTradingTokens at h
  by_cases hsup0 : lpSup = 0
  · simp [hsup0] at h
  · simp [hsup0] at h
    rcases h with ⟨rfl, rfl⟩
    have hsupPos : lpSup > 0 := Nat.pos_of_ne_zero hsup0
    have hmul0 : ((lpAmt * v0) / lpSup) * lpSup ≤ lpAmt * v0 := by
      have := Nat.div_add_mod (lpAmt * v0) lpSup
      rw [Nat.mul_comm] at this; omega
    have hmul1 : ((lpAmt * v1) / lpSup) * lpSup ≤ lpAmt * v1 := by
      have := Nat.div_add_mod (lpAmt * v1) lpSup
      rw [Nat.mul_comm] at this; omega
    have hle0 : (lpAmt * v0) / lpSup ≤ v0 :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right v0 hle)
    have hle1 : (lpAmt * v1) / lpSup ≤ v1 :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right v1 hle)
    refine ⟨hle0, hle1, ?_, ?_, ?_, ?_⟩
    · rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm v0 lpAmt]; omega
    · rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm v1 lpAmt]; omega
    · intro hlt hv0
      rw [Nat.div_lt_iff_lt_mul hsupPos]
      have : lpAmt * v0 < lpSup * v0 := Nat.mul_lt_mul_of_pos_right hlt hv0
      rwa [Nat.mul_comm v0 lpSup]
    · intro hlt hv1
      rw [Nat.div_lt_iff_lt_mul hsupPos]
      have : lpAmt * v1 < lpSup * v1 := Nat.mul_lt_mul_of_pos_right hlt hv1
      rwa [Nat.mul_comm v1 lpSup]

/-! ### 5. Helper Lemmas on `TokenState` Operations -/

private theorem transferChecked_account_effect
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    (∀ k, k ≠ srcPk → k ≠ dstPk → out.newState.accounts k = st.accounts k) ∧
    (∀ src, st.accounts srcPk = some src →
      ∃ src', out.newState.accounts srcPk = some src' ∧
        src'.mint = src.mint ∧ src'.programKind = src.programKind ∧ src'.owner = src.owner ∧
        src'.amount ≥ src.amount - amount) ∧
    (∀ dst, st.accounts dstPk = some dst →
      ∃ dst', out.newState.accounts dstPk = some dst' ∧
        dst'.mint = dst.mint ∧ dst'.programKind = dst.programKind ∧ dst'.owner = dst.owner ∧
        (srcPk ≠ dstPk → dst'.amount = dst.amount + out.amountDelivered) ∧
        (srcPk = dstPk → dst'.amount = dst.amount - out.feeWithheld ∧ out.feeWithheld ≤ amount)) ∧
    (∀ k, out.newState.mints k = st.mints k) ∧
    (∀ mint, st.mints mintPk = some mint → out.amountDelivered = amount - getTransferFee mint amount) := by
  unfold transferChecked at h
  cases kind <;>
  (cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro k hk1 hk2
            simp [TokenState.setAccount, hk1, hk2]
          · intro src0 hsrc0
            cases hsrc0
            by_cases hself : srcPk = dstPk
            · subst hself; simp_all [TokenState.setAccount]
              try (
                cases mint.extensions.transferFee with
                | none => simp
                | some cfg => simp; have := calculateTransferFee_le_amount cfg amount; omega)
            · simp_all [TokenState.setAccount]
          · intro dst0 hdst0
            cases hdst0
            by_cases hself : srcPk = dstPk
            · subst hself; simp_all [TokenState.setAccount]
              try (
                cases mint.extensions.transferFee with
                | none => simp
                | some cfg => simp; exact calculateTransferFee_le_amount cfg amount)
            · simp_all [TokenState.setAccount]
          · intro k; simp [TokenState.setAccount]
          · intro mint0 hmint0; cases hmint0
            unfold getTransferFee
            cases htf : mint.extensions.transferFee <;> simp_all)

private theorem mintTo_account_effect
    {st st' : TokenState} {kind : TokenProgramKind}
    {mintPk dstPk authPk : Pubkey} {isSig : Bool} {amount : Nat}
    (h : mintTo st kind mintPk dstPk authPk isSig amount = .ok st') :
    (∀ k, k ≠ dstPk → st'.accounts k = st.accounts k) ∧
    (∀ dst, st.accounts dstPk = some dst →
      ∃ dst', st'.accounts dstPk = some dst' ∧
        dst'.mint = dst.mint ∧ dst'.programKind = dst.programKind ∧
        dst'.owner = dst.owner ∧ dst'.amount = dst.amount + amount) := by
  unfold mintTo at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hd : st.accounts dstPk with
    | none => simp [hm, hd] at h
    | some dst =>
      simp [hm, hd] at h
      repeat (any_goals (first | cases h | split at h))
      refine ⟨?_, ?_⟩
      · intro k hk; simp [TokenState.setAccount, TokenState.setMint, hk]
      · intro dst0 hdst0; cases hdst0
        simp [TokenState.setAccount, TokenState.setMint]

private theorem burn_account_effect
    {st st' : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk authPk : Pubkey} {isSig : Bool} {amount : Nat}
    (h : burn st kind srcPk mintPk authPk isSig amount = .ok st') :
    (∀ k, k ≠ srcPk → st'.accounts k = st.accounts k) ∧
    (∀ src, st.accounts srcPk = some src →
      ∃ src', st'.accounts srcPk = some src' ∧
        src'.mint = src.mint ∧ src'.programKind = src.programKind ∧
        src'.owner = src.owner ∧ src'.amount = src.amount - amount) := by
  unfold burn at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      simp [hm, hs] at h
      repeat (any_goals (first | cases h | split at h))
      refine ⟨?_, ?_⟩
      · intro k hk; simp [TokenState.setAccount, TokenState.setMint, hk]
      · intro src0 hsrc0; cases hsrc0
        simp [TokenState.setAccount, TokenState.setMint]

private theorem ite_err_eq_ok {α β : Type} {c : Bool} {e : α} {body : Except α β} {x : β}
    (h : (if c = true then .error e else body) = .ok x) : c = false ∧ body = .ok x := by
  cases c <;> simp at h ⊢; exact h

private theorem dite_err_eq_ok {α β : Type} {P : Prop} [Decidable P] {e : α} {body : Except α β} {x : β}
    (h : (if P then .error e else body) = .ok x) : ¬ P ∧ body = .ok x := by
  by_cases hp : P <;> simp [hp] at h ⊢; exact h

/-! ### 6. Main Inductive Invariant Preservation Proof (`stepA_preserves_invA`) -/

private theorem execInitializePool_preserves_invA
    (authPda : Pubkey) (s s' : CpmmState) (p : InitParams)
    (enableCreatorFee : Bool) (creatorFeeOn : CreatorFeeOn)
    (hInv : InvA authPda s)
    (hStep : execInitializePool authPda s p enableCreatorFee creatorFeeOn = .ok s') :
    InvA authPda s' := by
  rcases hInv with ⟨⟨hCfg, hPools⟩, ⟨hAuth, hDisj⟩⟩
  unfold execInitializePool at hStep
  rcases ite_err_eq_ok hStep with ⟨hPayerNe, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hPoolNone, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hMintsNe, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hFreshAccts, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hLpNeVaults, hStep⟩
  cases hcfg : s.configs p.ammConfigPk with
  | none => rw [hcfg] at hStep; cases hStep
  | some cfg =>
    cases hm0 : s.tokens.mints p.token0MintPk with
    | none => rw [hcfg, hm0] at hStep; cases hStep
    | some m0 =>
      cases hm1 : s.tokens.mints p.token1MintPk with
      | none => rw [hcfg, hm0, hm1] at hStep; cases hStep
      | some m1 =>
        cases hpt0 : s.tokens.accounts p.payerToken0Pk with
        | none => rw [hcfg, hm0, hm1, hpt0] at hStep; cases hStep
        | some pt0 =>
          cases hpt1 : s.tokens.accounts p.payerToken1Pk with
          | none => rw [hcfg, hm0, hm1, hpt0, hpt1] at hStep; cases hStep
          | some pt1 =>
            rw [hcfg, hm0, hm1, hpt0, hpt1] at hStep
            dsimp only at hStep
            rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
            rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
            rcases ite_err_eq_ok hStep with ⟨hPayerOwn, hStep⟩
            rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
            generalize hts0_def :
              ((((s.tokens.setAccount p.token0VaultPk { programKind := m0.programKind, mint := p.token0MintPk, owner := authPda, amount := 0 })
                |>.setAccount p.token1VaultPk { programKind := m1.programKind, mint := p.token1MintPk, owner := authPda, amount := 0 })
                |>.setMint p.lpMintPk { programKind := .splToken, mintAuthority := some authPda, freezeAuthority := none, supply := 0, decimals := 9, isInitialized := true })
                |>.setAccount p.payerLpTokenPk { programKind := .splToken, mint := p.lpMintPk, owner := p.payer, amount := 0 }) = ts0 at hStep
            cases hts1 : (if p.initAmount0 == 0 then .ok ts0
                          else (liftTokenResult (transferChecked ts0 m0.programKind p.payerToken0Pk p.token0MintPk
                                  p.token0VaultPk p.payer true p.initAmount0 m0.decimals)).map (·.newState)) with
            | error e => rw [hts1] at hStep; cases hStep
            | ok ts1 =>
              rw [hts1] at hStep; dsimp only at hStep
              cases hts2 : (if p.initAmount1 == 0 then .ok ts1
                            else (liftTokenResult (transferChecked ts1 m1.programKind p.payerToken1Pk p.token1MintPk
                                    p.token1VaultPk p.payer true p.initAmount1 m1.decimals)).map (·.newState)) with
              | error e => rw [hts2] at hStep; cases hStep
              | ok ts2 =>
                rw [hts2] at hStep; dsimp only at hStep
                cases hv0 : ts2.accounts p.token0VaultPk with
                | none => rw [hv0] at hStep; cases hStep
                | some v0 =>
                  cases hv1 : ts2.accounts p.token1VaultPk with
                  | none => rw [hv0, hv1] at hStep; cases hStep
                  | some v1 =>
                    rw [hv0, hv1] at hStep; dsimp only at hStep
                    rcases ite_err_eq_ok hStep with ⟨hNonEmpty, hStep⟩
                    rcases dite_err_eq_ok hStep with ⟨hLiqOk, hStep⟩
                    cases hts3 : liftTokenResult (mintTo ts2 .splToken p.lpMintPk p.payerLpTokenPk authPda true
                                    ((v0.amount * v1.amount).sqrt - LOCK_LP_AMOUNT)) with
                    | error e => rw [hts3] at hStep; cases hStep
                    | ok ts3 =>
                      rw [hts3] at hStep; dsimp only at hStep
                      cases hStep
                      -- Key boolean/equality facts
                      have hPayerNeAuth : p.payer ≠ authPda := by simpa using hPayerNe
                      have hPoolIsNone : s.pools p.poolPk = none := by
                        cases h : s.pools p.poolPk <;> simp [h] at hPoolNone ⊢
                      have hVaultsNe : p.token0VaultPk ≠ p.token1VaultPk := by
                        simp at hMintsNe; exact hMintsNe.2
                      have hv0None : s.tokens.accounts p.token0VaultPk = none := by
                        simp at hFreshAccts
                        cases h : s.tokens.accounts p.token0VaultPk <;> simp [h] at hFreshAccts ⊢
                      have hv1None : s.tokens.accounts p.token1VaultPk = none := by
                        simp at hFreshAccts
                        cases h : s.tokens.accounts p.token1VaultPk <;> simp [h] at hFreshAccts ⊢
                      have hlpNone : s.tokens.accounts p.payerLpTokenPk = none := by
                        simp at hFreshAccts
                        cases h : s.tokens.accounts p.payerLpTokenPk <;> simp [h] at hFreshAccts ⊢
                      have hlpNeV0 : p.payerLpTokenPk ≠ p.token0VaultPk := by
                        simp at hLpNeVaults; exact hLpNeVaults.1
                      have hlpNeV1 : p.payerLpTokenPk ≠ p.token1VaultPk := by
                        simp at hLpNeVaults; exact hLpNeVaults.2
                      have hpt0Own : pt0.owner = p.payer := by
                        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hPayerOwn
                        exact hPayerOwn.1.1.2
                      have hpt1Own : pt1.owner = p.payer := by
                        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hPayerOwn
                        exact hPayerOwn.2
                      -- Extract `mintTo` effect
                      have hMint : mintTo ts2 .splToken p.lpMintPk p.payerLpTokenPk authPda true
                          ((v0.amount * v1.amount).sqrt - LOCK_LP_AMOUNT) = .ok ts3 := by
                        unfold liftTokenResult at hts3
                        cases hm : mintTo ts2 .splToken p.lpMintPk p.payerLpTokenPk authPda true
                            ((v0.amount * v1.amount).sqrt - LOCK_LP_AMOUNT) with
                        | error _ => simp [hm] at hts3
                        | ok x => simp [hm] at hts3; cases hts3; rfl
                      have hMintEff := mintTo_account_effect hMint
                      -- Helper: any account `k` with `s.tokens.accounts k = some a` and `a.owner = authPda` is untouched!
                      have hOldUntouched : ∀ k a, s.tokens.accounts k = some a → a.owner = authPda →
                          ts3.accounts k = some a := by
                        intro k a hk hown
                        have hkNeV0 : k ≠ p.token0VaultPk := by
                          intro heq; subst heq; rw [hv0None] at hk; cases hk
                        have hkNeV1 : k ≠ p.token1VaultPk := by
                          intro heq; subst heq; rw [hv1None] at hk; cases hk
                        have hkNeLp : k ≠ p.payerLpTokenPk := by
                          intro heq; subst heq; rw [hlpNone] at hk; cases hk
                        have hkNePt0 : k ≠ p.payerToken0Pk := by
                          intro heq; subst heq; rw [hpt0] at hk; cases hk; exact hPayerNeAuth (hpt0Own.symm.trans hown)
                        have hkNePt1 : k ≠ p.payerToken1Pk := by
                          intro heq; subst heq; rw [hpt1] at hk; cases hk; exact hPayerNeAuth (hpt1Own.symm.trans hown)
                        have h0 : ts0.accounts k = some a := by
                          rw [← hts0_def]
                          simp [TokenState.setAccount, TokenState.setMint, hkNeLp, hkNeV1, hkNeV0, hk]
                        have h1 : ts1.accounts k = some a := by
                          by_cases hz : p.initAmount0 = 0
                          · simp [hz] at hts1; cases hts1; exact h0
                          · simp only [beq_iff_eq, hz, ↓reduceIte, Except.map, liftTokenResult] at hts1
                            cases hx : transferChecked ts0 m0.programKind p.payerToken0Pk p.token0MintPk
                                p.token0VaultPk p.payer true p.initAmount0 m0.decimals with
                            | error _ => simp [hx] at hts1
                            | ok out0 =>
                              simp [hx] at hts1; cases hts1
                              rw [(transferChecked_account_effect hx).1 k hkNePt0 hkNeV0]; exact h0
                        have h2 : ts2.accounts k = some a := by
                          by_cases hz : p.initAmount1 = 0
                          · simp [hz] at hts2; cases hts2; exact h1
                          · simp only [beq_iff_eq, hz, ↓reduceIte, Except.map, liftTokenResult] at hts2
                            cases hx : transferChecked ts1 m1.programKind p.payerToken1Pk p.token1MintPk
                                p.token1VaultPk p.payer true p.initAmount1 m1.decimals with
                            | error _ => simp [hx] at hts2
                            | ok out1 =>
                              simp [hx] at hts2; cases hts2
                              rw [(transferChecked_account_effect hx).1 k hkNePt1 hkNeV1]; exact h1
                        rw [hMintEff.1 k hkNeLp]; exact h2
                      -- Metadata of new vaults `v0`, `v1` in `ts2` (and hence `ts3`)
                      have hv0Init : ts0.accounts p.token0VaultPk = some { programKind := m0.programKind, mint := p.token0MintPk, owner := authPda, amount := 0 } := by
                        rw [← hts0_def]; simp [TokenState.setAccount, TokenState.setMint, hlpNeV0.symm, hVaultsNe]
                      have hv1Init : ts0.accounts p.token1VaultPk = some { programKind := m1.programKind, mint := p.token1MintPk, owner := authPda, amount := 0 } := by
                        rw [← hts0_def]; simp [TokenState.setAccount, TokenState.setMint, hlpNeV1.symm]
                      have hpt0NeV0 : p.payerToken0Pk ≠ p.token0VaultPk := by
                        intro heq; rw [heq, hv0None] at hpt0; cases hpt0
                      have hpt0NeV1 : p.payerToken0Pk ≠ p.token1VaultPk := by
                        intro heq; rw [heq, hv1None] at hpt0; cases hpt0
                      have hpt1NeV0 : p.payerToken1Pk ≠ p.token0VaultPk := by
                        intro heq; rw [heq, hv0None] at hpt1; cases hpt1
                      have hpt1NeV1 : p.payerToken1Pk ≠ p.token1VaultPk := by
                        intro heq; rw [heq, hv1None] at hpt1; cases hpt1
                      have hv0Meta : v0.mint = p.token0MintPk ∧ v0.programKind = m0.programKind ∧ v0.owner = authPda := by
                        have hts1v0 : ∃ a, ts1.accounts p.token0VaultPk = some a ∧ a.mint = p.token0MintPk ∧ a.programKind = m0.programKind ∧ a.owner = authPda := by
                          by_cases hz : p.initAmount0 = 0
                          · simp [hz] at hts1; cases hts1; exact ⟨_, hv0Init, rfl, rfl, rfl⟩
                          · simp only [beq_iff_eq, hz, ↓reduceIte, Except.map, liftTokenResult] at hts1
                            cases hx : transferChecked ts0 m0.programKind p.payerToken0Pk p.token0MintPk
                                p.token0VaultPk p.payer true p.initAmount0 m0.decimals with
                            | error _ => simp [hx] at hts1
                            | ok out0 =>
                              simp [hx] at hts1; cases hts1
                              rcases (transferChecked_account_effect hx).2.2.1 _ hv0Init with ⟨a, ha, hm, hp, ho, _⟩
                              exact ⟨a, ha, hm, hp, ho⟩
                        rcases hts1v0 with ⟨a, ha, hm, hp, ho⟩
                        have hts2v0 : ts2.accounts p.token0VaultPk = some a := by
                          by_cases hz : p.initAmount1 = 0
                          · simp [hz] at hts2; cases hts2; exact ha
                          · simp only [beq_iff_eq, hz, ↓reduceIte, Except.map, liftTokenResult] at hts2
                            cases hx : transferChecked ts1 m1.programKind p.payerToken1Pk p.token1MintPk
                                p.token1VaultPk p.payer true p.initAmount1 m1.decimals with
                            | error _ => simp [hx] at hts2
                            | ok out1 =>
                              simp [hx] at hts2; cases hts2
                              rw [(transferChecked_account_effect hx).1 _ hpt1NeV0.symm hVaultsNe]; exact ha
                        rw [hts2v0] at hv0; cases hv0; exact ⟨hm, hp, ho⟩
                      have hv1Meta : v1.mint = p.token1MintPk ∧ v1.programKind = m1.programKind ∧ v1.owner = authPda := by
                        have hts1v1 : ts1.accounts p.token1VaultPk = some { programKind := m1.programKind, mint := p.token1MintPk, owner := authPda, amount := 0 } := by
                          by_cases hz : p.initAmount0 = 0
                          · simp [hz] at hts1; cases hts1; exact hv1Init
                          · simp only [beq_iff_eq, hz, ↓reduceIte, Except.map, liftTokenResult] at hts1
                            cases hx : transferChecked ts0 m0.programKind p.payerToken0Pk p.token0MintPk
                                p.token0VaultPk p.payer true p.initAmount0 m0.decimals with
                            | error _ => simp [hx] at hts1
                            | ok out0 =>
                              simp [hx] at hts1; cases hts1
                              rw [(transferChecked_account_effect hx).1 _ hpt0NeV1.symm hVaultsNe.symm]; exact hv1Init
                        by_cases hz : p.initAmount1 = 0
                        · simp [hz] at hts2; cases hts2; rw [hts1v1] at hv1; cases hv1; exact ⟨rfl, rfl, rfl⟩
                        · simp only [beq_iff_eq, hz, ↓reduceIte, Except.map, liftTokenResult] at hts2
                          cases hx : transferChecked ts1 m1.programKind p.payerToken1Pk p.token1MintPk
                              p.token1VaultPk p.payer true p.initAmount1 m1.decimals with
                          | error _ => simp [hx] at hts2
                          | ok out1 =>
                            simp [hx] at hts2; cases hts2
                            rcases (transferChecked_account_effect hx).2.2.1 _ hts1v1 with ⟨a, ha, hm, hp, ho, _⟩
                            rw [ha] at hv1; cases hv1; exact ⟨hm, hp, ho⟩
                      have hv0Ts3 : ts3.accounts p.token0VaultPk = some v0 := by
                        rw [hMintEff.1 _ hlpNeV0.symm]; exact hv0
                      have hv1Ts3 : ts3.accounts p.token1VaultPk = some v1 := by
                        rw [hMintEff.1 _ hlpNeV1.symm]; exact hv1
                      -- Now prove `InvA authPda s'`!
                      refine ⟨⟨hCfg, ?_⟩, ⟨?_, ?_⟩⟩
                      · -- `PoolInvariant` for all pools
                        intro pk pool hpool
                        by_cases hpk : pk = p.poolPk
                        · subst hpk; simp at hpool; subst hpool
                          refine ⟨hVaultsNe, by simp [PoolState.totalFees0, U64_MAX],
                                  by simp [PoolState.totalFees1, U64_MAX],
                                  v0, v1, hv0Ts3, hv1Ts3, hv0Meta.1, hv1Meta.1, hv0Meta.2.1, hv1Meta.2.1,
                                  by simp [PoolState.totalFees0], by simp [PoolState.totalFees1], ?_⟩
                          intro _; simp [PoolState.totalFees0, PoolState.totalFees1]
                          simp at hNonEmpty; omega
                        · simp [hpk] at hpool
                          rcases hPools pk pool hpool with ⟨hne, hf0, hf1, ov0, ov1, hov0, hov1, hm0', hm1', hp0', hp1', hge0, hge1, hlp⟩
                          rcases hAuth pk pool hpool with ⟨⟨av0, hav0, haown0⟩, ⟨av1, hav1, haown1⟩⟩
                          rw [hov0] at hav0; cases hav0
                          rw [hov1] at hav1; cases hav1
                          exact ⟨hne, hf0, hf1, ov0, ov1,
                            hOldUntouched _ _ hov0 haown0, hOldUntouched _ _ hov1 haown1,
                            hm0', hm1', hp0', hp1', hge0, hge1, hlp⟩
                      · -- `PoolAuthorityInv` part 1: vault owners
                        intro pk pool hpool
                        by_cases hpk : pk = p.poolPk
                        · subst hpk; simp at hpool; subst hpool
                          exact ⟨⟨v0, hv0Ts3, hv0Meta.2.2⟩, ⟨v1, hv1Ts3, hv1Meta.2.2⟩⟩
                        · simp [hpk] at hpool
                          rcases hAuth pk pool hpool with ⟨⟨av0, hav0, haown0⟩, ⟨av1, hav1, haown1⟩⟩
                          exact ⟨⟨av0, hOldUntouched _ _ hav0 haown0, haown0⟩,
                                 ⟨av1, hOldUntouched _ _ hav1 haown1, haown1⟩⟩
                      · -- `PoolAuthorityInv` part 2: pairwise vault disjointness
                        intro pk1 pk2 p1 p2 hp1 hp2 hne
                        by_cases h1 : pk1 = p.poolPk
                        · subst h1; simp at hp1; subst hp1
                          have h2 : pk2 ≠ p.poolPk := hne.symm
                          simp [h2] at hp2
                          rcases hAuth pk2 p2 hp2 with ⟨⟨av0, hav0, _⟩, ⟨av1, hav1, _⟩⟩
                          refine ⟨?_, ?_, ?_, ?_⟩
                          · intro heq; rw [← heq, hv0None] at hav0; cases hav0
                          · intro heq; rw [← heq, hv0None] at hav1; cases hav1
                          · intro heq; rw [← heq, hv1None] at hav0; cases hav0
                          · intro heq; rw [← heq, hv1None] at hav1; cases hav1
                        · simp [h1] at hp1
                          by_cases h2 : pk2 = p.poolPk
                          · subst h2; simp at hp2; subst hp2
                            rcases hAuth pk1 p1 hp1 with ⟨⟨av0, hav0, _⟩, ⟨av1, hav1, _⟩⟩
                            refine ⟨?_, ?_, ?_, ?_⟩
                            · intro heq; rw [heq, hv0None] at hav0; cases hav0
                            · intro heq; rw [heq, hv1None] at hav0; cases hav0
                            · intro heq; rw [heq, hv0None] at hav1; cases hav1
                            · intro heq; rw [heq, hv1None] at hav1; cases hav1
                          · simp [h2] at hp2
                            exact hDisj pk1 pk2 p1 p2 hp1 hp2 hne

private theorem execDeposit_preserves_invA
    (authPda : Pubkey) (s s' : CpmmState)
    (owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk : Pubkey)
    (lpTokenAmount maxToken0 maxToken1 : Nat)
    (hInv : InvA authPda s)
    (hStep : execDeposit authPda s owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk
               lpTokenAmount maxToken0 maxToken1 = .ok s') :
    InvA authPda s' := by
  rcases hInv with ⟨⟨hCfg, hPools⟩, ⟨hAuth, hDisj⟩⟩
  unfold execDeposit at hStep
  rcases ite_err_eq_ok hStep with ⟨hOwnerNe, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hLpAmtOk, hStep⟩
  cases hp : s.pools poolPk with
  | none => rw [hp] at hStep; cases hStep
  | some pool =>
    rw [hp] at hStep; dsimp only at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    cases hv0 : s.tokens.accounts pool.token0Vault with
    | none => rw [hv0] at hStep; cases hStep
    | some v0 =>
      cases hv1 : s.tokens.accounts pool.token1Vault with
      | none => rw [hv0, hv1] at hStep; cases hStep
      | some v1 =>
        cases hu0 : s.tokens.accounts token0AcctPk with
        | none => rw [hv0, hv1, hu0] at hStep; cases hStep
        | some u0 =>
          cases hu1 : s.tokens.accounts token1AcctPk with
          | none => rw [hv0, hv1, hu0, hu1] at hStep; cases hStep
          | some u1 =>
            cases hulp : s.tokens.accounts ownerLpTokenPk with
            | none => rw [hv0, hv1, hu0, hu1, hulp] at hStep; cases hStep
            | some ulp =>
              cases hm0 : s.tokens.mints pool.token0Mint with
              | none => rw [hv0, hv1, hu0, hu1, hulp, hm0] at hStep; cases hStep
              | some m0 =>
                cases hm1 : s.tokens.mints pool.token1Mint with
                | none => rw [hv0, hv1, hu0, hu1, hulp, hm0, hm1] at hStep; cases hStep
                | some m1 =>
                  rw [hv0, hv1, hu0, hu1, hulp, hm0, hm1] at hStep; dsimp only at hStep
                  rcases ite_err_eq_ok hStep with ⟨hUserOwn, hStep⟩
                  cases hvwf : pool.vaultAmountWithoutFee v0.amount v1.amount with
                  | error e => rw [hvwf] at hStep; cases hStep
                  | ok tot =>
                    rcases tot with ⟨total0, total1⟩
                    rw [hvwf] at hStep; dsimp only at hStep
                    cases hcurve : lpTokensToTradingTokens lpTokenAmount pool.lpSupply total0 total1 .ceiling with
                    | none => rw [hcurve] at hStep; cases hStep
                    | some res =>
                      rcases res with ⟨t0, t1⟩
                      rw [hcurve] at hStep; dsimp only at hStep
                      rcases ite_err_eq_ok hStep with ⟨hNonZeroT, hStep⟩
                      rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
                      cases hf0 : getTransferInverseFee m0 t0 with
                      | error e => rw [hf0] at hStep; cases hStep
                      | ok fee0 =>
                        cases hf1 : getTransferInverseFee m1 t1 with
                        | error e => rw [hf0, hf1] at hStep; cases hStep
                        | ok fee1 =>
                          rw [hf0, hf1] at hStep; dsimp only at hStep
                          rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
                          rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
                          rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
                          cases hx0 : liftTokenResult (transferChecked s.tokens m0.programKind token0AcctPk
                                  pool.token0Mint pool.token0Vault owner true (t0 + fee0) m0.decimals) with
                          | error e => rw [hx0] at hStep; cases hStep
                          | ok out0 =>
                            rw [hx0] at hStep; dsimp only at hStep
                            cases hx1 : liftTokenResult (transferChecked out0.newState m1.programKind token1AcctPk
                                    pool.token1Mint pool.token1Vault owner true (t1 + fee1) m1.decimals) with
                            | error e => rw [hx1] at hStep; cases hStep
                            | ok out1 =>
                              rw [hx1] at hStep; dsimp only at hStep
                              cases hmt : liftTokenResult (mintTo out1.newState .splToken pool.lpMint
                                      ownerLpTokenPk authPda true lpTokenAmount) with
                              | error e => rw [hmt] at hStep; cases hStep
                              | ok tsFinal =>
                                rw [hmt] at hStep; dsimp only at hStep
                                cases hStep
                                -- Extract core facts
                                have hOwnerNeAuth : owner ≠ authPda := by simpa using hOwnerNe
                                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hUserOwn
                                have hu0Own : u0.owner = owner := hUserOwn.1.1.1.1
                                have hu1Own : u1.owner = owner := hUserOwn.1.1.1.2
                                have hulpOwn : ulp.owner = owner := hUserOwn.1.1.2
                                rcases hPools poolPk pool hp with
                                  ⟨hVaultsNe, hTotF0, hTotF1, pv0, pv1, hpv0, hpv1, hpm0, hpm1, hpp0, hpp1, hge0, hge1, hlpInv⟩
                                rw [hv0] at hpv0; cases hpv0
                                rw [hv1] at hpv1; cases hpv1
                                rcases hAuth poolPk pool hp with ⟨⟨av0, hav0, haown0⟩, ⟨av1, hav1, haown1⟩⟩
                                rw [hv0] at hav0; cases hav0
                                rw [hv1] at hav1; cases hav1
                                -- Unpack transfer/mint results
                                have hX0 : transferChecked s.tokens m0.programKind token0AcctPk
                                    pool.token0Mint pool.token0Vault owner true (t0 + fee0) m0.decimals = .ok out0 := by
                                  unfold liftTokenResult at hx0
                                  cases h : transferChecked s.tokens m0.programKind token0AcctPk
                                    pool.token0Mint pool.token0Vault owner true (t0 + fee0) m0.decimals with
                                  | error _ => simp [h] at hx0
                                  | ok x => simp [h] at hx0; cases hx0; rfl
                                have hX1 : transferChecked out0.newState m1.programKind token1AcctPk
                                    pool.token1Mint pool.token1Vault owner true (t1 + fee1) m1.decimals = .ok out1 := by
                                  unfold liftTokenResult at hx1
                                  cases h : transferChecked out0.newState m1.programKind token1AcctPk
                                    pool.token1Mint pool.token1Vault owner true (t1 + fee1) m1.decimals with
                                  | error _ => simp [h] at hx1
                                  | ok x => simp [h] at hx1; cases hx1; rfl
                                have hMt : mintTo out1.newState .splToken pool.lpMint
                                    ownerLpTokenPk authPda true lpTokenAmount = .ok tsFinal := by
                                  unfold liftTokenResult at hmt
                                  cases h : mintTo out1.newState .splToken pool.lpMint
                                    ownerLpTokenPk authPda true lpTokenAmount with
                                  | error _ => simp [h] at hmt
                                  | ok x => simp [h] at hmt; cases hmt; rfl
                                have hEff0 := transferChecked_account_effect hX0
                                have hEff1 := transferChecked_account_effect hX1
                                have hEffM := mintTo_account_effect hMt
                                -- User accounts cannot equal any `authPda`-owned vault!
                                have hUserNeAuthAcct : ∀ k a, s.tokens.accounts k = some a → a.owner = authPda →
                                    k ≠ token0AcctPk ∧ k ≠ token1AcctPk ∧ k ≠ ownerLpTokenPk := by
                                  intro k a hk hown
                                  refine ⟨?_, ?_, ?_⟩
                                  · intro heq; subst heq; rw [hu0] at hk; cases hk; exact hOwnerNeAuth (hu0Own.symm.trans hown)
                                  · intro heq; subst heq; rw [hu1] at hk; cases hk; exact hOwnerNeAuth (hu1Own.symm.trans hown)
                                  · intro heq; subst heq; rw [hulp] at hk; cases hk; exact hOwnerNeAuth (hulpOwn.symm.trans hown)
                                have hv0NeU := hUserNeAuthAcct _ _ hv0 haown0
                                have hv1NeU := hUserNeAuthAcct _ _ hv1 haown1
                                -- Exact new balances of `pool.token0Vault` and `pool.token1Vault`
                                rcases hEff0.2.2.1 v0 hv0 with ⟨v0', hv0', hv0'm, hv0'p, hv0'o, hv0'amt, _⟩
                                have hv0'amtEq : v0'.amount = v0.amount + out0.amountDelivered := hv0'amt hv0NeU.1.symm
                                have hv1After0 : out0.newState.accounts pool.token1Vault = some v1 := by
                                  rw [hEff0.1 _ hv1NeU.1 hVaultsNe.symm]; exact hv1
                                rcases hEff1.2.2.1 v1 hv1After0 with ⟨v1', hv1', hv1'm, hv1'p, hv1'o, hv1'amt, _⟩
                                have hv1'amtEq : v1'.amount = v1.amount + out1.amountDelivered := hv1'amt hv1NeU.2.1.symm
                                have hv0After1 : out1.newState.accounts pool.token0Vault = some v0' := by
                                  rw [hEff1.1 _ hv0NeU.2.1 hVaultsNe]; exact hv0'
                                have hv0Final : tsFinal.accounts pool.token0Vault = some v0' := by
                                  rw [hEffM.1 _ hv0NeU.2.2]; exact hv0After1
                                have hv1Final : tsFinal.accounts pool.token1Vault = some v1' := by
                                  rw [hEffM.1 _ hv1NeU.2.2]; exact hv1'
                                -- Furthermore, `out0.amountDelivered = t0 > 0` and `out1.amountDelivered = t1 > 0`!
                                have hDel0 : out0.amountDelivered = t0 := by
                                  rw [hEff0.2.2.2.2 m0 hm0]
                                  exact getTransferInverseFee_exact_delivery m0 t0 fee0 hf0
                                have hDel1 : out1.amountDelivered = t1 := by
                                  have hm1' : out0.newState.mints pool.token1Mint = some m1 := by
                                    rw [hEff0.2.2.2.1]; exact hm1
                                  rw [hEff1.2.2.2.2 m1 hm1']
                                  exact getTransferInverseFee_exact_delivery m1 t1 fee1 hf1
                                -- Any other pool's vaults are completely untouched
                                have hOtherUntouched : ∀ pk q, s.pools pk = some q → pk ≠ poolPk →
                                    ∀ k a, (k = q.token0Vault ∨ k = q.token1Vault) →
                                    s.tokens.accounts k = some a → a.owner = authPda →
                                    tsFinal.accounts k = some a := by
                                  intro pk q hq hne k a hk hka hown
                                  have hdisj := hDisj pk poolPk q pool hq hp hne
                                  have hkne := hUserNeAuthAcct k a hka hown
                                  have hkNePV0 : k ≠ pool.token0Vault := by
                                    rcases hk with rfl | rfl; exact hdisj.1; exact hdisj.2.2.1
                                  have hkNePV1 : k ≠ pool.token1Vault := by
                                    rcases hk with rfl | rfl; exact hdisj.2.1; exact hdisj.2.2.2
                                  rw [hEffM.1 k hkne.2.2, hEff1.1 k hkne.2.1 hkNePV1, hEff0.1 k hkne.1 hkNePV0]
                                  exact hka
                                refine ⟨⟨hCfg, ?_⟩, ⟨?_, ?_⟩⟩
                                · intro pk q hq
                                  by_cases hpk : pk = poolPk
                                  · subst hpk; simp at hq; subst hq
                                    refine ⟨hVaultsNe, hTotF0, hTotF1, v0', v1', hv0Final, hv1Final,
                                      by rw [hv0'm, hpm0], by rw [hv1'm, hpm1],
                                      by rw [hv0'p, hpp0], by rw [hv1'p, hpp1], ?_, ?_, ?_⟩
                                    · simp [PoolState.totalFees0] at hge0 ⊢; omega
                                    · simp [PoolState.totalFees1] at hge1 ⊢; omega
                                    · intro _
                                      simp [PoolState.totalFees0, PoolState.totalFees1] at hge0 hge1 ⊢
                                      simp at hNonZeroT; omega
                                  · simp [hpk] at hq
                                    rcases hPools pk q hq with ⟨hne, hf0', hf1', ov0, ov1, hov0, hov1, om0, om1, op0, op1, oge0, oge1, olp⟩
                                    rcases hAuth pk q hq with ⟨⟨av0', hav0', haown0'⟩, ⟨av1', hav1', haown1'⟩⟩
                                    rw [hov0] at hav0'; cases hav0'
                                    rw [hov1] at hav1'; cases hav1'
                                    exact ⟨hne, hf0', hf1', ov0, ov1,
                                      hOtherUntouched pk q hq hpk _ _ (Or.inl rfl) hov0 haown0',
                                      hOtherUntouched pk q hq hpk _ _ (Or.inr rfl) hov1 haown1',
                                      om0, om1, op0, op1, oge0, oge1, olp⟩
                                · intro pk q hq
                                  by_cases hpk : pk = poolPk
                                  · subst hpk; simp at hq; subst hq
                                    exact ⟨⟨v0', hv0Final, by rw [hv0'o, haown0]⟩,
                                           ⟨v1', hv1Final, by rw [hv1'o, haown1]⟩⟩
                                  · simp [hpk] at hq
                                    rcases hAuth pk q hq with ⟨⟨av0', hav0', haown0'⟩, ⟨av1', hav1', haown1'⟩⟩
                                    exact ⟨⟨av0', hOtherUntouched pk q hq hpk _ _ (Or.inl rfl) hav0' haown0', haown0'⟩,
                                           ⟨av1', hOtherUntouched pk q hq hpk _ _ (Or.inr rfl) hav1' haown1', haown1'⟩⟩
                                · intro pk1 pk2 p1 p2 hp1 hp2 hne
                                  by_cases h1 : pk1 = poolPk
                                  · rcases h1 with rfl; simp at hp1; subst hp1
                                    have h2 : pk2 ≠ pk1 := hne.symm
                                    simp [h2] at hp2
                                    exact hDisj pk1 pk2 pool p2 hp hp2 hne
                                  · simp [h1] at hp1
                                    by_cases h2 : pk2 = poolPk
                                    · rcases h2 with rfl; simp at hp2; subst hp2
                                      exact hDisj pk1 pk2 p1 pool hp1 hp hne
                                    · simp [h2] at hp2
                                      exact hDisj pk1 pk2 p1 p2 hp1 hp2 hne

private theorem execWithdraw_preserves_invA
    (authPda : Pubkey) (s s' : CpmmState)
    (owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk : Pubkey)
    (lpTokenAmount minToken0 minToken1 : Nat)
    (hInv : InvA authPda s)
    (hStep : execWithdraw authPda s owner poolPk ownerLpTokenPk token0AcctPk token1AcctPk
               lpTokenAmount minToken0 minToken1 = .ok s') :
    InvA authPda s' := by
  rcases hInv with ⟨⟨hCfg, hPools⟩, ⟨hAuth, hDisj⟩⟩
  unfold execWithdraw at hStep
  rcases ite_err_eq_ok hStep with ⟨hOwnerNe, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  cases hp : s.pools poolPk with
  | none => rw [hp] at hStep; cases hStep
  | some pool =>
    rw [hp] at hStep; dsimp only at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    cases hv0 : s.tokens.accounts pool.token0Vault with
    | none => rw [hv0] at hStep; cases hStep
    | some v0 =>
      cases hv1 : s.tokens.accounts pool.token1Vault with
      | none => rw [hv0, hv1] at hStep; cases hStep
      | some v1 =>
        cases hu0 : s.tokens.accounts token0AcctPk with
        | none => rw [hv0, hv1, hu0] at hStep; cases hStep
        | some u0 =>
          cases hu1 : s.tokens.accounts token1AcctPk with
          | none => rw [hv0, hv1, hu0, hu1] at hStep; cases hStep
          | some u1 =>
            cases hulp : s.tokens.accounts ownerLpTokenPk with
            | none => rw [hv0, hv1, hu0, hu1, hulp] at hStep; cases hStep
            | some ulp =>
              cases hm0 : s.tokens.mints pool.token0Mint with
              | none => rw [hv0, hv1, hu0, hu1, hulp, hm0] at hStep; cases hStep
              | some m0 =>
                cases hm1 : s.tokens.mints pool.token1Mint with
                | none => rw [hv0, hv1, hu0, hu1, hulp, hm0, hm1] at hStep; cases hStep
                | some m1 =>
                  rw [hv0, hv1, hu0, hu1, hulp, hm0, hm1] at hStep; dsimp only at hStep
                  rcases ite_err_eq_ok hStep with ⟨hUserCheck, hStep⟩
                  cases hvwf : pool.vaultAmountWithoutFee v0.amount v1.amount with
                  | error e => rw [hvwf] at hStep; cases hStep
                  | ok tot =>
                    rcases tot with ⟨total0, total1⟩
                    rw [hvwf] at hStep; dsimp only at hStep
                    cases hcurve : lpTokensToTradingTokens lpTokenAmount pool.lpSupply total0 total1 .floor with
                    | none => rw [hcurve] at hStep; cases hStep
                    | some res =>
                      rcases res with ⟨r0, r1⟩
                      rw [hcurve] at hStep; dsimp only at hStep
                      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
                      rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
                      rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
                      rcases dite_err_eq_ok hStep with ⟨_, hStep⟩
                      rcases dite_err_eq_ok hStep with ⟨hLpLe, hStep⟩
                      have hLpLeNat : lpTokenAmount ≤ pool.lpSupply := by omega
                      cases hbn : liftTokenResult (burn s.tokens .splToken ownerLpTokenPk pool.lpMint
                              owner true lpTokenAmount) with
                      | error e => rw [hbn] at hStep; cases hStep
                      | ok ts1 =>
                        rw [hbn] at hStep; dsimp only at hStep
                        cases hx0 : liftTokenResult (transferChecked ts1 m0.programKind pool.token0Vault
                                pool.token0Mint token0AcctPk authPda true (Nat.min total0 r0) m0.decimals) with
                        | error e => rw [hx0] at hStep; cases hStep
                        | ok out0 =>
                          rw [hx0] at hStep; dsimp only at hStep
                          cases hx1 : liftTokenResult (transferChecked out0.newState m1.programKind pool.token1Vault
                                  pool.token1Mint token1AcctPk authPda true (Nat.min total1 r1) m1.decimals) with
                          | error e => rw [hx1] at hStep; cases hStep
                          | ok out1 =>
                            rw [hx1] at hStep; dsimp only at hStep
                            cases hStep
                            -- Extract core facts
                            have hOwnerNeAuth : owner ≠ authPda := by simpa using hOwnerNe
                            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hUserCheck
                            have hulpOwn : ulp.owner = owner := hUserCheck.1.1.1
                            rcases hPools poolPk pool hp with
                              ⟨hVaultsNe, hTotF0, hTotF1, pv0, pv1, hpv0, hpv1, hpm0, hpm1, hpp0, hpp1, hge0, hge1, hlpInv⟩
                            rw [hv0] at hpv0; cases hpv0
                            rw [hv1] at hpv1; cases hpv1
                            rcases hAuth poolPk pool hp with ⟨⟨av0, hav0, haown0⟩, ⟨av1, hav1, haown1⟩⟩
                            rw [hv0] at hav0; cases hav0
                            rw [hv1] at hav1; cases hav1
                            -- Extract `total0 = v0.amount - pool.totalFees0`, `total1 = v1.amount - pool.totalFees1`
                            have hTotEq : total0 = v0.amount - pool.totalFees0 ∧ total1 = v1.amount - pool.totalFees1 := by
                              unfold PoolState.vaultAmountWithoutFee at hvwf
                              rcases ite_err_eq_ok hvwf with ⟨_, hvwf⟩
                              rcases ite_err_eq_ok hvwf with ⟨_, hvwf⟩
                              cases hvwf; exact ⟨rfl, rfl⟩
                            -- Unpack burn & transferChecked
                            have hBn : burn s.tokens .splToken ownerLpTokenPk pool.lpMint owner true lpTokenAmount = .ok ts1 := by
                              unfold liftTokenResult at hbn
                              cases h : burn s.tokens .splToken ownerLpTokenPk pool.lpMint owner true lpTokenAmount with
                              | error _ => simp [h] at hbn
                              | ok x => simp [h] at hbn; cases hbn; rfl
                            have hX0 : transferChecked ts1 m0.programKind pool.token0Vault
                                pool.token0Mint token0AcctPk authPda true (Nat.min total0 r0) m0.decimals = .ok out0 := by
                              unfold liftTokenResult at hx0
                              cases h : transferChecked ts1 m0.programKind pool.token0Vault
                                pool.token0Mint token0AcctPk authPda true (Nat.min total0 r0) m0.decimals with
                              | error _ => simp [h] at hx0
                              | ok x => simp [h] at hx0; cases hx0; rfl
                            have hX1 : transferChecked out0.newState m1.programKind pool.token1Vault
                                pool.token1Mint token1AcctPk authPda true (Nat.min total1 r1) m1.decimals = .ok out1 := by
                              unfold liftTokenResult at hx1
                              cases h : transferChecked out0.newState m1.programKind pool.token1Vault
                                pool.token1Mint token1AcctPk authPda true (Nat.min total1 r1) m1.decimals with
                              | error _ => simp [h] at hx1
                              | ok x => simp [h] at hx1; cases hx1; rfl
                            have hEffB := burn_account_effect hBn
                            have hEff0 := transferChecked_account_effect hX0
                            have hEff1 := transferChecked_account_effect hX1
                            -- `ownerLpTokenPk` is owned by `owner ≠ authPda`, so it cannot equal any pool vault
                            have hLpNeAuthAcct : ∀ k a, s.tokens.accounts k = some a → a.owner = authPda →
                                k ≠ ownerLpTokenPk := by
                              intro k a hk hown heq; subst heq; rw [hulp] at hk; cases hk
                              exact hOwnerNeAuth (hulpOwn.symm.trans hown)
                            -- Floor rounding bounds
                            have hFloor := withdraw_floor_no_extraction lpTokenAmount pool.lpSupply total0 total1 r0 r1 hcurve hLpLeNat
                            -- Helper: effect of `transferChecked` on any account `k ≠ srcPk` is monotonic (non-decreasing amount, preserves mint/program/owner)
                            have hNonSrcMono : ∀ (st : TokenState) (kind : TokenProgramKind)
                                (srcPk mPk dstPk aPk : Pubkey) (isSig : Bool) (amt dec : Nat) (out : TransferOutcome)
                                (k : Pubkey) (a : TokenAccount),
                                transferChecked st kind srcPk mPk dstPk aPk isSig amt dec = .ok out →
                                k ≠ srcPk → st.accounts k = some a →
                                ∃ a', out.newState.accounts k = some a' ∧
                                  a'.mint = a.mint ∧ a'.programKind = a.programKind ∧ a'.owner = a.owner ∧
                                  a'.amount ≥ a.amount := by
                              intro st kind srcPk mPk dstPk aPk isSig amt dec out k a htc hne hka
                              have heff := transferChecked_account_effect htc
                              by_cases hkdst : k = dstPk
                              · subst hkdst
                                rcases heff.2.2.1 a hka with ⟨a', ha', hm, hp', ho, hneAmt, _⟩
                                exact ⟨a', ha', hm, hp', ho, by rw [hneAmt hne.symm]; omega⟩
                              · exact ⟨a, by rw [heff.1 k hne hkdst]; exact hka, rfl, rfl, rfl, Nat.le_refl _⟩
                            -- Track `pool.token0Vault` and `pool.token1Vault` through `burn`, `hX0`, `hX1`
                            have hv0AfterB : ts1.accounts pool.token0Vault = some v0 := by
                              rw [hEffB.1 _ (hLpNeAuthAcct _ _ hv0 haown0)]; exact hv0
                            have hv1AfterB : ts1.accounts pool.token1Vault = some v1 := by
                              rw [hEffB.1 _ (hLpNeAuthAcct _ _ hv1 haown1)]; exact hv1
                            rcases hEff0.2.1 v0 hv0AfterB with ⟨v0_1, hv0_1, hv0_1m, hv0_1p, hv0_1o, hv0_1amt⟩
                            rcases hNonSrcMono _ _ _ _ _ _ _ _ _ _ _ _ hX0 hVaultsNe.symm hv1AfterB with
                              ⟨v1_1, hv1_1, hv1_1m, hv1_1p, hv1_1o, hv1_1amt⟩
                            rcases hNonSrcMono _ _ _ _ _ _ _ _ _ _ _ _ hX1 hVaultsNe hv0_1 with
                              ⟨v0_2, hv0_2, hv0_2m, hv0_2p, hv0_2o, hv0_2amt⟩
                            rcases hEff1.2.1 v1_1 hv1_1 with ⟨v1_2, hv1_2, hv1_2m, hv1_2p, hv1_2o, hv1_2amt⟩
                            -- Track any OTHER pool's vault (both `hX0` and `hX1` can only credit it, never debit!)
                            have hOtherMono : ∀ pk q, s.pools pk = some q → pk ≠ poolPk →
                                ∀ k a, (k = q.token0Vault ∨ k = q.token1Vault) →
                                s.tokens.accounts k = some a → a.owner = authPda →
                                ∃ a', out1.newState.accounts k = some a' ∧
                                  a'.mint = a.mint ∧ a'.programKind = a.programKind ∧ a'.owner = a.owner ∧
                                  a'.amount ≥ a.amount := by
                              intro pk q hq hne k a hk hka hown
                              have hdisj := hDisj pk poolPk q pool hq hp hne
                              have hkNePV0 : k ≠ pool.token0Vault := by
                                rcases hk with rfl | rfl; exact hdisj.1; exact hdisj.2.2.1
                              have hkNePV1 : k ≠ pool.token1Vault := by
                                rcases hk with rfl | rfl; exact hdisj.2.1; exact hdisj.2.2.2
                              have hkaB : ts1.accounts k = some a := by
                                rw [hEffB.1 k (hLpNeAuthAcct k a hka hown)]; exact hka
                              rcases hNonSrcMono _ _ _ _ _ _ _ _ _ _ _ _ hX0 hkNePV0 hkaB with
                                ⟨a1, ha1, ha1m, ha1p, ha1o, ha1amt⟩
                              rcases hNonSrcMono _ _ _ _ _ _ _ _ _ _ _ _ hX1 hkNePV1 ha1 with
                                ⟨a2, ha2, ha2m, ha2p, ha2o, ha2amt⟩
                              exact ⟨a2, ha2, by rw [ha2m, ha1m], by rw [ha2p, ha1p], by rw [ha2o, ha1o], by omega⟩
                            refine ⟨⟨hCfg, ?_⟩, ⟨?_, ?_⟩⟩
                            · intro pk q hq
                              by_cases hpk : pk = poolPk
                              · subst hpk; simp at hq; subst hq
                                refine ⟨hVaultsNe, hTotF0, hTotF1, v0_2, v1_2, hv0_2, hv1_2,
                                  by rw [hv0_2m, hv0_1m, hpm0], by rw [hv1_2m, hv1_1m, hpm1],
                                  by rw [hv0_2p, hv0_1p, hpp0], by rw [hv1_2p, hv1_1p, hpp1], ?_, ?_, ?_⟩
                                · have hmin0 : Nat.min total0 r0 ≤ total0 := Nat.min_le_left _ _
                                  simp [PoolState.totalFees0] at hge0 hTotEq ⊢; omega
                                · have hmin1 : Nat.min total1 r1 ≤ total1 := Nat.min_le_left _ _
                                  simp [PoolState.totalFees1] at hge1 hTotEq ⊢; omega
                                · intro hSupPos
                                  dsimp only at hSupPos
                                  have hlt : lpTokenAmount < pool.lpSupply := by omega
                                  have hOldPos : pool.lpSupply > 0 := by omega
                                  have hOldGt := hlpInv hOldPos
                                  have ht0Pos : total0 > 0 := by omega
                                  have ht1Pos : total1 > 0 := by omega
                                  have hr0Lt : r0 < total0 := hFloor.2.2.2.2.1 hlt ht0Pos
                                  have hr1Lt : r1 < total1 := hFloor.2.2.2.2.2 hlt ht1Pos
                                  have hmin0 : Nat.min total0 r0 ≤ r0 := Nat.min_le_right _ _
                                  have hmin1 : Nat.min total1 r1 ≤ r1 := Nat.min_le_right _ _
                                  simp [PoolState.totalFees0, PoolState.totalFees1] at hge0 hge1 hOldGt hTotEq ⊢
                                  omega
                              · simp [hpk] at hq
                                rcases hPools pk q hq with ⟨hne, hf0', hf1', ov0, ov1, hov0, hov1, om0, om1, op0, op1, oge0, oge1, olp⟩
                                rcases hAuth pk q hq with ⟨⟨av0', hav0', haown0'⟩, ⟨av1', hav1', haown1'⟩⟩
                                rw [hov0] at hav0'; cases hav0'
                                rw [hov1] at hav1'; cases hav1'
                                rcases hOtherMono pk q hq hpk _ _ (Or.inl rfl) hov0 haown0' with
                                  ⟨ov0', hov0', om0', op0', _, oamt0'⟩
                                rcases hOtherMono pk q hq hpk _ _ (Or.inr rfl) hov1 haown1' with
                                  ⟨ov1', hov1', om1', op1', _, oamt1'⟩
                                refine ⟨hne, hf0', hf1', ov0', ov1', hov0', hov1',
                                  by rw [om0', om0], by rw [om1', om1], by rw [op0', op0], by rw [op1', op1],
                                  by omega, by omega, ?_⟩
                                intro hpos; have := olp hpos; omega
                            · intro pk q hq
                              by_cases hpk : pk = poolPk
                              · subst hpk; simp at hq; subst hq
                                exact ⟨⟨v0_2, hv0_2, by rw [hv0_2o, hv0_1o, haown0]⟩,
                                       ⟨v1_2, hv1_2, by rw [hv1_2o, hv1_1o, haown1]⟩⟩
                              · simp [hpk] at hq
                                rcases hAuth pk q hq with ⟨⟨av0', hav0', haown0'⟩, ⟨av1', hav1', haown1'⟩⟩
                                rcases hOtherMono pk q hq hpk _ _ (Or.inl rfl) hav0' haown0' with ⟨a0', ha0', _, _, ho0', _⟩
                                rcases hOtherMono pk q hq hpk _ _ (Or.inr rfl) hav1' haown1' with ⟨a1', ha1', _, _, ho1', _⟩
                                exact ⟨⟨a0', ha0', by rw [ho0', haown0']⟩, ⟨a1', ha1', by rw [ho1', haown1']⟩⟩
                            · intro pk1 pk2 p1 p2 hp1 hp2 hne
                              by_cases h1 : pk1 = poolPk
                              · rcases h1 with rfl; simp at hp1; subst hp1
                                have h2 : pk2 ≠ pk1 := hne.symm
                                simp [h2] at hp2
                                exact hDisj pk1 pk2 pool p2 hp hp2 hne
                              · simp [h1] at hp1
                                by_cases h2 : pk2 = poolPk
                                · rcases h2 with rfl; simp at hp2; subst hp2
                                  exact hDisj pk1 pk2 p1 pool hp1 hp hne
                                · simp [h2] at hp2
                                  exact hDisj pk1 pk2 p1 p2 hp1 hp2 hne

/-- **Main Subsystem A Theorem (`stepA_preserves_invA`)**:
    Every instruction in Subsystem A (`initialize`, `initialize_v2`, `initialize_with_permission`,
    `deposit`, `withdraw`) preserves `InvA authPda` (and hence `GlobalInv`) under adversarial
    Token-2022 transfer fees and duplicate mutable accounts (`token_i_account == token_i_vault`). -/
theorem stepA_preserves_invA (authPda : Pubkey) (s s' : CpmmState) (act : ActionA)
    (hInv : InvA authPda s) (hStep : stepA authPda s act = .ok s') :
    InvA authPda s' := by
  cases act with
  | initPool p =>
    exact execInitializePool_preserves_invA authPda s s' p false .bothToken hInv hStep
  | initializeV2 p feeOnOpt =>
    cases feeOnOpt with
    | none => exact execInitializePool_preserves_invA authPda s s' p false .bothToken hInv hStep
    | some feeOn => exact execInitializePool_preserves_invA authPda s s' p true feeOn hInv hStep
  | initializeWithPermission p hasPerm feeOn =>
    unfold stepA at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    exact execInitializePool_preserves_invA authPda s s' p true feeOn hInv hStep
  | deposit owner poolPk lpPk t0Pk t1Pk lpAmt max0 max1 =>
    exact execDeposit_preserves_invA authPda s s' owner poolPk lpPk t0Pk t1Pk lpAmt max0 max1 hInv hStep
  | withdraw owner poolPk lpPk t0Pk t1Pk lpAmt min0 min1 =>
    exact execWithdraw_preserves_invA authPda s s' owner poolPk lpPk t0Pk t1Pk lpAmt min0 min1 hInv hStep

end Solana.Protocols.RaydiumCpmm
