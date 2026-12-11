/-
  Solana/Protocols/RaydiumCpmm/SubC.lean — Subsystem C: Fee Settlement & Collection
  (Protocol Fee, Fund Fee, Creator Fee, Permissionless Creator Fee Collect PR #76,
   and Creator Fee Share Override PDAs PR #80)

  1:1 Verbatim Lean 4 Translation of:
    - `instructions/collect_creator_fee.rs`
    - `instructions/collect_creator_fee_permissionless.rs`
    - `instructions/admin/collect_protocol_fee.rs`
    - `instructions/admin/collect_fund_fee.rs`
    - `instructions/admin/create_creator_fee_share.rs`
    - `instructions/admin/close_creator_fee_share.rs`
    - `states/creator_fee_share.rs`
    - `states/pool.rs` (`settle_creator_fee`, `vault_amount_without_fee`)
    - `curve/fees.rs` (`creator_fee_shared_amount`)
    - `utils/token.rs` (`transfer_from_pool_vault_to_user`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.RaydiumCpmm.Shared

namespace Solana.Protocols.RaydiumCpmm.SubC

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.RaydiumCpmm

/-! ### Canonical Program & Authority Constants -/

/-- Canonical pool vault authority PDA (`seeds = [AUTH_SEED]`, `lib.rs`). -/
def AUTH_PDA : Pubkey := 100

/-- Authorized creator-fee-share operator (`create_creator_fee_share.rs:7-13`). -/
def CREATE_CREATOR_FEE_SHARE_OWNER : Pubkey := 101

/-- Raydium CPMM ErrorCode mappings (`error.rs`). -/
def ERR_INVALID_OWNER   : Nat := 6000
def ERR_INVALID_INPUT   : Nat := 6002
def ERR_MATH_OVERFLOW   : Nat := 6003
def ERR_NO_FEE_COLLECT  : Nat := 6012
def ERR_INVALID_ACCOUNT : Nat := 6013
def ERR_TOKEN_CPI       : Nat := 7000

/-! ### 1:1 Verbatim Translation of Fee Math & Settlement -/

/-- `Fees::creator_fee_shared_amount` (`curve/fees.rs:66-72`).
    `floor_div(amount, share_rate, FEE_RATE_DENOMINATOR_VALUE)`. -/
@[inline] def creatorFeeSharedAmount (amount shareRate : Nat) : Nat :=
  (amount * shareRate) / FEE_RATE_DENOMINATOR

/-- `split_creator_fee_shared_amount` (`states/creator_fee_share.rs:52-66`).
    Splits accrued `creatorFee` into `(creatorAmount, sharedAmount)` where the protocol's
    share rounds down (`floor_div`) so dust goes to the creator. -/
def splitCreatorFeeSharedAmount (creatorFee shareRate : Nat) : RuntimeResult (Nat × Nat) :=
  if shareRate > FEE_RATE_DENOMINATOR then
    .error (.ProgramError ERR_INVALID_INPUT)
  else
    let sharedAmount := creatorFeeSharedAmount creatorFee shareRate
    if sharedAmount > U64_MAX || sharedAmount > creatorFee then
      .error (.ProgramError ERR_MATH_OVERFLOW)
    else
      .ok (creatorFee - sharedAmount, sharedAmount)

/-- `resolve_creator_fee_share_rate` (`states/creator_fee_share.rs:36-46`).
    Because Anchor strictly derives `creator_fee_share` with
    `seeds = [CREATOR_FEE_SHARE_SEED, creator.key(), amm_config.key()], bump`,
    the PDA is uniquely keyed by `(creator, ammConfigPk)`.
    If initialized (owned by program with valid discriminator), returns its `share_rate`;
    otherwise falls back to `amm_config.creator_fee_share_rate`. -/
@[inline] def resolveCreatorFeeShareRate
    (s : CpmmState) (creator ammConfigPk : Pubkey) (cfg : AmmConfig) : Nat :=
  match s.creatorFeeShares creator ammConfigPk with
  | some cfs => cfs.shareRate
  | none     => cfg.creatorFeeShareRate

/-- `PoolState::settle_creator_fee` (`states/pool.rs:204-223`).
    Splits `creator_fees_token_{0,1}` at `shareRate`, adds the protocol share to
    `protocol_fees_token_{0,1}` with checked `u64` addition, zeroes `creator_fees_token_{0,1}`,
    and returns `(updatedPool, creatorAmount0, creatorAmount1)`. -/
def settleCreatorFee (p : PoolState) (shareRate : Nat) :
    RuntimeResult (PoolState × Nat × Nat) :=
  match splitCreatorFeeSharedAmount p.creatorFeesToken0 shareRate with
  | .error e => .error e
  | .ok (creatorAmt0, sharedAmt0) =>
    match splitCreatorFeeSharedAmount p.creatorFeesToken1 shareRate with
    | .error e => .error e
    | .ok (creatorAmt1, sharedAmt1) =>
      if p.protocolFeesToken0 + sharedAmt0 > U64_MAX ||
         p.protocolFeesToken1 + sharedAmt1 > U64_MAX then
        .error (.ProgramError ERR_MATH_OVERFLOW)
      else
        let p' : PoolState := {
          p with
          protocolFeesToken0 := p.protocolFeesToken0 + sharedAmt0
          protocolFeesToken1 := p.protocolFeesToken1 + sharedAmt1
          creatorFeesToken0  := 0
          creatorFeesToken1  := 0
        }
        .ok (p', creatorAmt0, creatorAmt1)

/-! ### 1:1 Verbatim Translation of Token CPI Helpers -/

/-- `transfer_from_pool_vault_to_user` (`utils/token.rs:44-71`).
    Returns `Ok` immediately when `amount == 0`; otherwise invokes `SplToken.transferChecked`
    signed by `AUTH_PDA` with full Token-2022 `TransferFee` and self-transfer semantics. -/
def transferFromPoolVaultToUser (st : TokenState) (kind : TokenProgramKind)
    (fromVaultPk toPk mintPk : Pubkey) (amount : Nat) : RuntimeResult TokenState :=
  if amount = 0 then
    .ok st
  else
    match st.mints mintPk with
    | none => .error (.ProgramError ERR_TOKEN_CPI)
    | some m =>
      match transferChecked st kind fromVaultPk mintPk toPk AUTH_PDA true amount m.decimals with
      | .error _ => .error (.ProgramError ERR_TOKEN_CPI)
      | .ok out  => .ok out.newState

/-- Anchor `#[account(init_if_needed, associated_token::mint = ..., associated_token::authority = ...,
    associated_token::token_program = ...)]` (`collect_creator_fee.rs:59-76`,
    `collect_creator_fee_permissionless.rs:62-79`).
    - If the ATA already exists, strictly verifies `mint`, `owner == authority`, and `programKind`.
    - If the ATA does not exist, verifies the mint exists under `kind` and initializes a fresh
      zero-balance token account owned by `authority`. -/
def initAtaIfNeeded (st : TokenState) (kind : TokenProgramKind)
    (ataPk mintPk authorityPk : Pubkey) : RuntimeResult TokenState :=
  match st.mints mintPk with
  | none => .error (.ProgramError ERR_INVALID_ACCOUNT)
  | some m =>
    if !m.isInitialized || m.programKind ≠ kind then
      .error (.ProgramError ERR_INVALID_ACCOUNT)
    else
      match st.accounts ataPk with
      | some acc =>
        if acc.state = .uninitialized || acc.mint ≠ mintPk ||
           acc.owner ≠ authorityPk || acc.programKind ≠ kind then
          .error (.ProgramError ERR_INVALID_ACCOUNT)
        else
          .ok st
      | none =>
        let newAta : TokenAccount := {
          programKind := kind
          mint        := mintPk
          owner       := authorityPk
          amount      := 0
          state       := .initialized
        }
        .ok (st.setAccount ataPk newAta)

/-! ### State Update Helpers -/

@[inline] def setPool (s : CpmmState) (pk : Pubkey) (p : PoolState) : CpmmState :=
  { s with pools := fun k => if k = pk then some p else s.pools k }

@[inline] def setCreatorFeeShare (s : CpmmState) (creator cfgPk : Pubkey)
    (val : Option CreatorFeeShare) : CpmmState :=
  { s with
    creatorFeeShares := fun c k =>
      if c = creator ∧ k = cfgPk then val else s.creatorFeeShares c k }

/-! ### Subsystem C Actions (All 6 Instructions) -/

inductive ActionC where
  /-- `instructions/admin/collect_protocol_fee.rs:74-131` -/
  | collectProtocolFee
      (ownerMeta : AccountMeta)
      (poolPk recipient0Pk recipient1Pk : Pubkey)
      (amount0Requested amount1Requested : Nat)
  /-- `instructions/admin/collect_fund_fee.rs:73-122` -/
  | collectFundFee
      (ownerMeta : AccountMeta)
      (poolPk recipient0Pk recipient1Pk : Pubkey)
      (amount0Requested amount1Requested : Nat)
  /-- `instructions/collect_creator_fee.rs:101-137` -/
  | collectCreatorFee
      (creatorMeta : AccountMeta)
      (poolPk creatorToken0Pk creatorToken1Pk : Pubkey)
      (token0Program token1Program : TokenProgramKind)
  /-- `instructions/collect_creator_fee_permissionless.rs:108-146` (PR #76) -/
  | collectCreatorFeePermissionless
      (payerMeta : AccountMeta)
      (creatorPk poolPk creatorToken0Pk creatorToken1Pk : Pubkey)
      (token0Program token1Program : TokenProgramKind)
  /-- `instructions/admin/create_creator_fee_share.rs:46-64` (PR #80) -/
  | createCreatorFeeShare
      (ownerMeta : AccountMeta)
      (creatorPk ammConfigPk : Pubkey)
      (shareRate : Nat)
  /-- `instructions/admin/close_creator_fee_share.rs:36-38` (PR #80) -/
  | closeCreatorFeeShare
      (ownerMeta : AccountMeta)
      (creatorPk ammConfigPk : Pubkey)
  deriving DecidableEq, Repr

/-! ### 1:1 Verbatim Transition Function `stepC` -/

def stepC (s : CpmmState) (act : ActionC) : RuntimeResult CpmmState :=
  match act with
  | .collectProtocolFee ownerMeta poolPk recipient0Pk recipient1Pk amt0Req amt1Req =>
    -- `collect_protocol_fee.rs:13-14`
    if !ownerMeta.isSigner then
      .error (.MissingRequiredSignature ownerMeta.pubkey)
    else
      match s.pools poolPk with
      | none => .error (.AccountNotFound poolPk)
      | some p =>
        -- `collect_protocol_fee.rs:30-31`
        match s.configs p.ammConfig with
        | none => .error (.AccountNotFound p.ammConfig)
        | some cfg =>
          -- `collect_protocol_fee.rs:13`
          if ownerMeta.pubkey ≠ cfg.protocolOwner && ownerMeta.pubkey ≠ s.admin then
            .error (.ProgramError ERR_INVALID_OWNER)
          else
            -- `collect_protocol_fee.rs:85-95`
            let amt0 := Nat.min amt0Req p.protocolFeesToken0
            let amt1 := Nat.min amt1Req p.protocolFeesToken1
            let p' : PoolState := {
              p with
              protocolFeesToken0 := p.protocolFeesToken0 - amt0
              protocolFeesToken1 := p.protocolFeesToken1 - amt1
            }
            -- `collect_protocol_fee.rs:100-113`
            match transferFromPoolVaultToUser s.tokens p.token0Program
                    p.token0Vault recipient0Pk p.token0Mint amt0 with
            | .error e => .error e
            | .ok tok1 =>
              -- `collect_protocol_fee.rs:115-128`
              match transferFromPoolVaultToUser tok1 p.token1Program
                      p.token1Vault recipient1Pk p.token1Mint amt1 with
              | .error e => .error e
              | .ok tok2 =>
                .ok { (setPool s poolPk p') with tokens := tok2 }

  | .collectFundFee ownerMeta poolPk recipient0Pk recipient1Pk amt0Req amt1Req =>
    -- `collect_fund_fee.rs:12-13`
    if !ownerMeta.isSigner then
      .error (.MissingRequiredSignature ownerMeta.pubkey)
    else
      match s.pools poolPk with
      | none => .error (.AccountNotFound poolPk)
      | some p =>
        -- `collect_fund_fee.rs:29-30`
        match s.configs p.ammConfig with
        | none => .error (.AccountNotFound p.ammConfig)
        | some cfg =>
          -- `collect_fund_fee.rs:12`
          if ownerMeta.pubkey ≠ cfg.fundOwner && ownerMeta.pubkey ≠ s.admin then
            .error (.ProgramError ERR_INVALID_OWNER)
          else
            -- `collect_fund_fee.rs:83-87`
            let amt0 := Nat.min amt0Req p.fundFeesToken0
            let amt1 := Nat.min amt1Req p.fundFeesToken1
            let p' : PoolState := {
              p with
              fundFeesToken0 := p.fundFeesToken0 - amt0
              fundFeesToken1 := p.fundFeesToken1 - amt1
            }
            -- `collect_fund_fee.rs:91-104`
            match transferFromPoolVaultToUser s.tokens p.token0Program
                    p.token0Vault recipient0Pk p.token0Mint amt0 with
            | .error e => .error e
            | .ok tok1 =>
              -- `collect_fund_fee.rs:106-119`
              match transferFromPoolVaultToUser tok1 p.token1Program
                      p.token1Vault recipient1Pk p.token1Mint amt1 with
              | .error e => .error e
              | .ok tok2 =>
                .ok { (setPool s poolPk p') with tokens := tok2 }

  | .collectCreatorFee creatorMeta poolPk creatorTok0Pk creatorTok1Pk tok0Prog tok1Prog =>
    -- `collect_creator_fee.rs:12-13`
    if !creatorMeta.isSigner then
      .error (.MissingRequiredSignature creatorMeta.pubkey)
    else
      match s.pools poolPk with
      | none => .error (.AccountNotFound poolPk)
      | some p =>
        if creatorMeta.pubkey ≠ p.poolCreator then
          .error (.ProgramError ERR_INVALID_OWNER)
        else
          -- `collect_creator_fee.rs:29-30`
          match s.configs p.ammConfig with
          | none => .error (.AccountNotFound p.ammConfig)
          | some cfg =>
            -- `collect_creator_fee.rs:59-76` (`init_if_needed` ATA constraints)
            match initAtaIfNeeded s.tokens tok0Prog creatorTok0Pk p.token0Mint p.poolCreator with
            | .error e => .error e
            | .ok tokA =>
              match initAtaIfNeeded tokA tok1Prog creatorTok1Pk p.token1Mint p.poolCreator with
              | .error e => .error e
              | .ok tokB =>
                -- `collect_creator_fee.rs:102-103`
                let shareRate := resolveCreatorFeeShareRate s p.poolCreator p.ammConfig cfg
                -- `collect_creator_fee.rs:106-108`
                if p.creatorFeesToken0 = 0 && p.creatorFeesToken1 = 0 then
                  .error (.ProgramError ERR_NO_FEE_COLLECT)
                else
                  -- `collect_creator_fee.rs:109`
                  match settleCreatorFee p shareRate with
                  | .error e => .error e
                  | .ok (p', creatorAmt0, creatorAmt1) =>
                    -- `collect_creator_fee.rs:114-123`
                    match transferFromPoolVaultToUser tokB tok0Prog
                            p.token0Vault creatorTok0Pk p.token0Mint creatorAmt0 with
                    | .error e => .error e
                    | .ok tok1 =>
                      -- `collect_creator_fee.rs:125-134`
                      match transferFromPoolVaultToUser tok1 tok1Prog
                              p.token1Vault creatorTok1Pk p.token1Mint creatorAmt1 with
                      | .error e => .error e
                      | .ok tok2 =>
                        .ok { (setPool s poolPk p') with tokens := tok2 }

  | .collectCreatorFeePermissionless payerMeta creatorPk poolPk
      creatorTok0Pk creatorTok1Pk tok0Prog tok1Prog =>
    -- `collect_creator_fee_permissionless.rs:14-15` (anyone can be payer!)
    if !payerMeta.isSigner then
      .error (.MissingRequiredSignature payerMeta.pubkey)
    else
      match s.pools poolPk with
      | none => .error (.AccountNotFound poolPk)
      | some p =>
        -- `collect_creator_fee_permissionless.rs:19-20`
        if creatorPk ≠ p.poolCreator then
          .error (.ProgramError ERR_INVALID_OWNER)
        else
          -- `collect_creator_fee_permissionless.rs:91-92`
          match s.configs p.ammConfig with
          | none => .error (.AccountNotFound p.ammConfig)
          | some cfg =>
            -- `collect_creator_fee_permissionless.rs:62-79` (`init_if_needed` ATA for `creator`)
            match initAtaIfNeeded s.tokens tok0Prog creatorTok0Pk p.token0Mint creatorPk with
            | .error e => .error e
            | .ok tokA =>
              match initAtaIfNeeded tokA tok1Prog creatorTok1Pk p.token1Mint creatorPk with
              | .error e => .error e
              | .ok tokB =>
                -- `collect_creator_fee_permissionless.rs:111-112`
                let shareRate := resolveCreatorFeeShareRate s creatorPk p.ammConfig cfg
                -- `collect_creator_fee_permissionless.rs:115-117`
                if p.creatorFeesToken0 = 0 && p.creatorFeesToken1 = 0 then
                  .error (.ProgramError ERR_NO_FEE_COLLECT)
                else
                  -- `collect_creator_fee_permissionless.rs:118`
                  match settleCreatorFee p shareRate with
                  | .error e => .error e
                  | .ok (p', creatorAmt0, creatorAmt1) =>
                    -- `collect_creator_fee_permissionless.rs:123-132`
                    match transferFromPoolVaultToUser tokB tok0Prog
                            p.token0Vault creatorTok0Pk p.token0Mint creatorAmt0 with
                    | .error e => .error e
                    | .ok tok1 =>
                      -- `collect_creator_fee_permissionless.rs:134-143`
                      match transferFromPoolVaultToUser tok1 tok1Prog
                              p.token1Vault creatorTok1Pk p.token1Mint creatorAmt1 with
                      | .error e => .error e
                      | .ok tok2 =>
                        .ok { (setPool s poolPk p') with tokens := tok2 }

  | .createCreatorFeeShare ownerMeta creatorPk ammConfigPk shareRate =>
    -- `create_creator_fee_share.rs:18-21`
    if !ownerMeta.isSigner then
      .error (.MissingRequiredSignature ownerMeta.pubkey)
    else if ownerMeta.pubkey ≠ s.admin && ownerMeta.pubkey ≠ CREATE_CREATOR_FEE_SHARE_OWNER then
      .error (.ProgramError ERR_INVALID_OWNER)
    else
      -- `create_creator_fee_share.rs:27`
      match s.configs ammConfigPk with
      | none => .error (.AccountNotFound ammConfigPk)
      | some _ =>
        -- `create_creator_fee_share.rs:31` (`init` rejects already-existing PDA)
        match s.creatorFeeShares creatorPk ammConfigPk with
        | some _ => .error (.ProgramError ERR_INVALID_ACCOUNT)
        | none =>
          -- `create_creator_fee_share.rs:50-54`
          if shareRate > FEE_RATE_DENOMINATOR then
            .error (.ProgramError ERR_INVALID_INPUT)
          else
            let cfs : CreatorFeeShare := {
              creator   := creatorPk
              ammConfig := ammConfigPk
              shareRate := shareRate
            }
            .ok (setCreatorFeeShare s creatorPk ammConfigPk (some cfs))

  | .closeCreatorFeeShare ownerMeta creatorPk ammConfigPk =>
    -- `close_creator_fee_share.rs:8-11`
    if !ownerMeta.isSigner then
      .error (.MissingRequiredSignature ownerMeta.pubkey)
    else if ownerMeta.pubkey ≠ s.admin && ownerMeta.pubkey ≠ CREATE_CREATOR_FEE_SHARE_OWNER then
      .error (.ProgramError ERR_INVALID_OWNER)
    else
      -- `close_creator_fee_share.rs:17`
      match s.configs ammConfigPk with
      | none => .error (.AccountNotFound ammConfigPk)
      | some _ =>
        -- `close_creator_fee_share.rs:21-31` (`close = owner` requires existing account)
        match s.creatorFeeShares creatorPk ammConfigPk with
        | none => .error (.AccountNotFound creatorPk)
        | some _ =>
          .ok (setCreatorFeeShare s creatorPk ammConfigPk none)

/-! ### Auxiliary Cross-Pool & PDA Preconditions -/

/-- Disjointness of vault PDAs across distinct pools (`seeds = [POOL_VAULT_SEED, pool, mint]`). -/
def DisjointPoolVaults (s : CpmmState) : Prop :=
  ∀ pk1 pk2 p1 p2, pk1 ≠ pk2 →
    s.pools pk1 = some p1 → s.pools pk2 = some p2 →
    p1.token0Vault ≠ p2.token0Vault ∧
    p1.token0Vault ≠ p2.token1Vault ∧
    p1.token1Vault ≠ p2.token0Vault ∧
    p1.token1Vault ≠ p2.token1Vault

/-- Every initialized `CreatorFeeShare` PDA has `shareRate ≤ FEE_RATE_DENOMINATOR`. -/
def CreatorFeeShareInvariant (s : CpmmState) : Prop :=
  ∀ c cfgPk cfs, s.creatorFeeShares c cfgPk = some cfs →
    cfs.shareRate ≤ FEE_RATE_DENOMINATOR

/-! ### Machine-Checked Math & Token CPI Lemmas -/

/-- `creatorFeeSharedAmount` never exceeds `amount` when `shareRate ≤ FEE_RATE_DENOMINATOR`. -/
theorem creatorFeeSharedAmount_le (amount shareRate : Nat)
    (hRate : shareRate ≤ FEE_RATE_DENOMINATOR) :
    creatorFeeSharedAmount amount shareRate ≤ amount := by
  unfold creatorFeeSharedAmount
  have hMul : amount * shareRate ≤ amount * FEE_RATE_DENOMINATOR :=
    Nat.mul_le_mul_left amount hRate
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm FEE_RATE_DENOMINATOR amount]; exact hMul)

/-- `splitCreatorFeeSharedAmount` strictly conserves `creatorAmt + sharedAmt = creatorFee`. -/
theorem splitCreatorFeeSharedAmount_conserves
    {creatorFee shareRate creatorAmt sharedAmt : Nat}
    (h : splitCreatorFeeSharedAmount creatorFee shareRate = .ok (creatorAmt, sharedAmt)) :
    creatorAmt + sharedAmt = creatorFee ∧ sharedAmt ≤ creatorFee ∧ shareRate ≤ FEE_RATE_DENOMINATOR := by
  unfold splitCreatorFeeSharedAmount at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i hRate hOk
      cases h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hOk
      omega

/-- `settleCreatorFee` strictly conserves total accrued fees minus the amounts sent to the creator. -/
theorem settleCreatorFee_conserves_totalFees
    {p p' : PoolState} {shareRate c0 c1 : Nat}
    (h : settleCreatorFee p shareRate = .ok (p', c0, c1)) :
    p'.token0Vault = p.token0Vault ∧
    p'.token1Vault = p.token1Vault ∧
    p'.token0Mint = p.token0Mint ∧
    p'.token1Mint = p.token1Mint ∧
    p'.token0Program = p.token0Program ∧
    p'.token1Program = p.token1Program ∧
    p'.lpSupply = p.lpSupply ∧
    c0 ≤ p.creatorFeesToken0 ∧
    c1 ≤ p.creatorFeesToken1 ∧
    p'.totalFees0 + c0 = p.totalFees0 ∧
    p'.totalFees1 + c1 = p.totalFees1 := by
  unfold settleCreatorFee at h
  cases h0 : splitCreatorFeeSharedAmount p.creatorFeesToken0 shareRate with
  | error e => simp [h0] at h
  | ok res0 =>
    rcases res0 with ⟨ca0, sa0⟩
    simp [h0] at h
    cases h1 : splitCreatorFeeSharedAmount p.creatorFeesToken1 shareRate with
    | error e => simp [h1] at h
    | ok res1 =>
      rcases res1 with ⟨ca1, sa1⟩
      simp [h1] at h
      split at h
      · cases h
      · cases h
        have ⟨hc0, hs0, _⟩ := splitCreatorFeeSharedAmount_conserves h0
        have ⟨hc1, hs1, _⟩ := splitCreatorFeeSharedAmount_conserves h1
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega, ?_, ?_⟩
        · simp [PoolState.totalFees0]; omega
        · simp [PoolState.totalFees1]; omega

/-- Under `PoolInvariant`, `settleCreatorFee` NEVER overflows `u64` for any valid `shareRate`. -/
theorem settleCreatorFee_no_overflow
    {s : CpmmState} {p : PoolState} {shareRate : Nat}
    (hPool : PoolInvariant s p)
    (hRate : shareRate ≤ FEE_RATE_DENOMINATOR) :
    ∃ p' c0 c1, settleCreatorFee p shareRate = .ok (p', c0, c1) := by
  rcases hPool with ⟨_, hF0, hF1, _⟩
  have hS0 := creatorFeeSharedAmount_le p.creatorFeesToken0 shareRate hRate
  have hS1 := creatorFeeSharedAmount_le p.creatorFeesToken1 shareRate hRate
  have hC0 : p.creatorFeesToken0 ≤ U64_MAX := by
    simp [PoolState.totalFees0] at hF0; omega
  have hC1 : p.creatorFeesToken1 ≤ U64_MAX := by
    simp [PoolState.totalFees1] at hF1; omega
  have hAdd0 : p.protocolFeesToken0 + creatorFeeSharedAmount p.creatorFeesToken0 shareRate ≤ U64_MAX := by
    simp [PoolState.totalFees0] at hF0; omega
  have hAdd1 : p.protocolFeesToken1 + creatorFeeSharedAmount p.creatorFeesToken1 shareRate ≤ U64_MAX := by
    simp [PoolState.totalFees1] at hF1; omega
  refine ⟨{ p with
            protocolFeesToken0 := p.protocolFeesToken0 + creatorFeeSharedAmount p.creatorFeesToken0 shareRate
            protocolFeesToken1 := p.protocolFeesToken1 + creatorFeeSharedAmount p.creatorFeesToken1 shareRate
            creatorFeesToken0  := 0
            creatorFeesToken1  := 0
          },
          p.creatorFeesToken0 - creatorFeeSharedAmount p.creatorFeesToken0 shareRate,
          p.creatorFeesToken1 - creatorFeeSharedAmount p.creatorFeesToken1 shareRate, ?_⟩
  unfold settleCreatorFee splitCreatorFeeSharedAmount
  have hr : ¬ (shareRate > FEE_RATE_DENOMINATOR) := by omega
  have ho0 : ¬ (creatorFeeSharedAmount p.creatorFeesToken0 shareRate > U64_MAX ||
                creatorFeeSharedAmount p.creatorFeesToken0 shareRate > p.creatorFeesToken0) := by
    simp; omega
  have ho1 : ¬ (creatorFeeSharedAmount p.creatorFeesToken1 shareRate > U64_MAX ||
                creatorFeeSharedAmount p.creatorFeesToken1 shareRate > p.creatorFeesToken1) := by
    simp; omega
  have ha : ¬ (p.protocolFeesToken0 + creatorFeeSharedAmount p.creatorFeesToken0 shareRate > U64_MAX ||
               p.protocolFeesToken1 + creatorFeeSharedAmount p.creatorFeesToken1 shareRate > U64_MAX) := by
    simp; omega
  simp [hr, ho0, ho1, ha]

/-- `initAtaIfNeeded` NEVER modifies any existing account in `st.accounts`. -/
theorem initAtaIfNeeded_preserves_existing
    {st st' : TokenState} {kind : TokenProgramKind}
    {ataPk mintPk authPk k : Pubkey} {acc : TokenAccount}
    (hInit : initAtaIfNeeded st kind ataPk mintPk authPk = .ok st')
    (hAcc  : st.accounts k = some acc) :
    st'.accounts k = some acc := by
  unfold initAtaIfNeeded at hInit
  cases hm : st.mints mintPk with
  | none => simp [hm] at hInit
  | some m =>
    simp [hm] at hInit
    split at hInit
    · cases hInit
    · cases ha : st.accounts ataPk with
      | some a =>
        simp [ha] at hInit
        split at hInit
        · cases hInit
        · cases hInit; exact hAcc
      | none =>
        simp [ha] at hInit
        cases hInit
        have hne : k ≠ ataPk := by
          intro heq; subst heq; rw [ha] at hAcc; cases hAcc
        simp [TokenState.setAccount, hne, hAcc]

/-- `initAtaIfNeeded` guarantees the target ATA exists afterwards and is owned by `authPk`! -/
theorem initAtaIfNeeded_owner
    {st st' : TokenState} {kind : TokenProgramKind}
    {ataPk mintPk authPk : Pubkey}
    (hInit : initAtaIfNeeded st kind ataPk mintPk authPk = .ok st') :
    ∃ acc, st'.accounts ataPk = some acc ∧ acc.owner = authPk ∧ acc.mint = mintPk ∧ acc.programKind = kind := by
  unfold initAtaIfNeeded at hInit
  cases hm : st.mints mintPk with
  | none => simp [hm] at hInit
  | some m =>
    simp [hm] at hInit
    split at hInit
    · cases hInit
    · cases ha : st.accounts ataPk with
      | some a =>
        simp [ha] at hInit
        split at hInit
        · cases hInit
        · rename_i hok
          cases hInit
          simp only [not_or] at hok
          exact ⟨a, ha, Classical.byContradiction hok.1.2,
                 Classical.byContradiction hok.1.1.2, Classical.byContradiction hok.2⟩
      | none =>
        simp [ha] at hInit
        cases hInit
        exact ⟨{ programKind := kind, mint := mintPk, owner := authPk,
                 amount := 0, state := .initialized },
               by simp [TokenState.setAccount], rfl, rfl, rfl⟩

/-- `transferFromPoolVaultToUser` preserves EVERY account's existence, `mint`, and `programKind`,
    decreases `fromVaultPk`'s balance by AT MOST `amount` (exact `amount` when `fromVault ≠ toPk`,
    or `fee ≤ amount` on self-transfer!), and NEVER decreases any OTHER account's balance! -/
theorem transferFromPoolVaultToUser_effect
    {st st' : TokenState} {kind : TokenProgramKind}
    {fromPk toPk mintPk : Pubkey} {amount : Nat}
    (hTx : transferFromPoolVaultToUser st kind fromPk toPk mintPk amount = .ok st') :
    (∀ a, st.accounts fromPk = some a →
      ∃ a', st'.accounts fromPk = some a' ∧
            a'.mint = a.mint ∧ a'.programKind = a.programKind ∧
            a'.amount + amount ≥ a.amount ∧ a'.amount ≤ a.amount) ∧
    (∀ k a, k ≠ fromPk → st.accounts k = some a →
      ∃ a', st'.accounts k = some a' ∧
            a'.mint = a.mint ∧ a'.programKind = a.programKind ∧
            a'.amount ≥ a.amount) := by
  unfold transferFromPoolVaultToUser at hTx
  split at hTx
  · rename_i hzero
    cases hTx
    constructor
    · intro a ha; exact ⟨a, ha, rfl, rfl, by omega, by omega⟩
    · intro k a _ ha; exact ⟨a, ha, rfl, rfl, by omega⟩
  · cases hm : st.mints mintPk with
    | none => simp [hm] at hTx
    | some m =>
      simp [hm] at hTx
      cases htc : transferChecked st kind fromPk mintPk toPk AUTH_PDA true amount m.decimals with
      | error e => simp [htc] at hTx
      | ok out =>
        simp [htc] at hTx
        subst hTx
        unfold transferChecked at htc
        simp [hm] at htc
        cases hsrc : st.accounts fromPk with
        | none => simp [hsrc] at htc
        | some src =>
          cases hdst : st.accounts toPk with
          | none => simp [hsrc, hdst] at htc
          | some dst =>
            simp [hsrc, hdst] at htc
            repeat (any_goals (first | cases htc | split at htc))
            all_goals
              constructor
              · intro a ha
                simp at ha; subst ha
                simp only [TokenState.setAccount, ite_true]
                try (have hne : fromPk ≠ toPk := ‹_›; simp only [hne, ite_false])
                refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
                · dsimp only
                  first
                  | omega
                  | (split
                     · have := calculateTransferFee_le_amount ‹_› amount; omega
                     · omega)
                · dsimp only
                  first
                  | omega
                  | (split
                     · have := calculateTransferFee_le_amount ‹_› amount; omega
                     · omega)
              · intro k a hne ha
                by_cases hkt : k = toPk
                · subst hkt
                  first
                  | exact absurd ‹fromPk = k›.symm hne
                  | (simp [hdst] at ha; subst ha
                     simp only [TokenState.setAccount, ite_true]
                     exact ⟨_, rfl, rfl, rfl, by dsimp only; omega⟩)
                · simp only [TokenState.setAccount, hne, hkt, ite_false, ha]
                  exact ⟨a, rfl, rfl, rfl, Nat.le_refl _⟩

/-- Helper: applying two sequential vault transfers (`token0Vault` then `token1Vault`) where
    `p'.totalFees0 + amt0 = p.totalFees0` and `p'.totalFees1 + amt1 = p.totalFees1`
    preserves `PoolInvariant` for BOTH the target pool `p'` AND every other disjoint pool `q`. -/
theorem two_transfers_preserve_pools
    {s : CpmmState} {poolPk : Pubkey} {p p' : PoolState}
    {tok0 tok1 tok2 : TokenState}
    {kind0 kind1 : TokenProgramKind}
    {to0 to1 : Pubkey} {amt0 amt1 : Nat}
    (hInv  : GlobalInv s)
    (hDisj : DisjointPoolVaults s)
    (hPool : s.pools poolPk = some p)
    (hTok0 : ∀ k a, s.tokens.accounts k = some a → tok0.accounts k = some a)
    (hTx0  : transferFromPoolVaultToUser tok0 kind0 p.token0Vault to0 p.token0Mint amt0 = .ok tok1)
    (hTx1  : transferFromPoolVaultToUser tok1 kind1 p.token1Vault to1 p.token1Mint amt1 = .ok tok2)
    (hV0   : p'.token0Vault = p.token0Vault)
    (hV1   : p'.token1Vault = p.token1Vault)
    (hM0   : p'.token0Mint = p.token0Mint)
    (hM1   : p'.token1Mint = p.token1Mint)
    (hP0   : p'.token0Program = p.token0Program)
    (hP1   : p'.token1Program = p.token1Program)
    (hLp   : p'.lpSupply = p.lpSupply)
    (hF0   : p'.totalFees0 + amt0 = p.totalFees0)
    (hF1   : p'.totalFees1 + amt1 = p.totalFees1) :
    GlobalInv { (setPool s poolPk p') with tokens := tok2 } := by
  have ⟨hCfgInv, hPoolInv⟩ := hInv
  have ⟨hEff0Self, hEff0Other⟩ := transferFromPoolVaultToUser_effect hTx0
  have ⟨hEff1Self, hEff1Other⟩ := transferFromPoolVaultToUser_effect hTx1
  refine ⟨hCfgInv, ?_⟩
  intro pk q hq
  by_cases hEq : pk = poolPk
  · -- Target pool `p'`
    subst hEq
    simp [setPool] at hq
    subst hq
    have hpInv := hPoolInv pk p hPool
    rcases hpInv with ⟨hNe, hMax0, hMax1, v0, v1, hv0, hv1, hm0, hm1, hk0, hk1, hge0, hge1, hlp⟩
    have hv0' := hTok0 p.token0Vault v0 hv0
    have hv1' := hTok0 p.token1Vault v1 hv1
    -- After transfer 0 (`from = p.token0Vault`)
    have ⟨v0_1, hv0_1, hm0_1, hk0_1, hge0_1, _⟩ := hEff0Self v0 hv0'
    have ⟨v1_1, hv1_1, hm1_1, hk1_1, hge1_1⟩ := hEff0Other p.token1Vault v1 (Ne.symm hNe) hv1'
    -- After transfer 1 (`from = p.token1Vault`)
    have ⟨v0_2, hv0_2, hm0_2, hk0_2, hge0_2⟩ := hEff1Other p.token0Vault v0_1 hNe hv0_1
    have ⟨v1_2, hv1_2, hm1_2, hk1_2, hge1_2, _⟩ := hEff1Self v1_1 hv1_1
    refine ⟨by rw [hV0, hV1]; exact hNe, by omega, by omega, v0_2, v1_2,
            by rw [hV0]; exact hv0_2, by rw [hV1]; exact hv1_2,
            by rw [hm0_2, hm0_1, hm0, hM0], by rw [hm1_2, hm1_1, hm1, hM1],
            by rw [hk0_2, hk0_1, hk0, hP0], by rw [hk1_2, hk1_1, hk1, hP1],
            by omega, by omega, ?_⟩
    intro hLpPos
    rw [hLp] at hLpPos
    have ⟨hgt0, hgt1⟩ := hlp hLpPos
    omega
  · -- Any other pool `q` (`pk ≠ poolPk`)
    simp [setPool, hEq] at hq
    have hqInv := hPoolInv pk q hq
    have ⟨hD00, hD01, hD10, hD11⟩ := hDisj poolPk pk p q (Ne.symm hEq) hPool hq
    rcases hqInv with ⟨hNe, hMax0, hMax1, v0, v1, hv0, hv1, hm0, hm1, hk0, hk1, hge0, hge1, hlp⟩
    have hv0' := hTok0 q.token0Vault v0 hv0
    have hv1' := hTok0 q.token1Vault v1 hv1
    have ⟨v0_1, hv0_1, hm0_1, hk0_1, hge0_1⟩ := hEff0Other q.token0Vault v0 (Ne.symm hD00) hv0'
    have ⟨v1_1, hv1_1, hm1_1, hk1_1, hge1_1⟩ := hEff0Other q.token1Vault v1 (Ne.symm hD01) hv1'
    have ⟨v0_2, hv0_2, hm0_2, hk0_2, hge0_2⟩ := hEff1Other q.token0Vault v0_1 (Ne.symm hD10) hv0_1
    have ⟨v1_2, hv1_2, hm1_2, hk1_2, hge1_2⟩ := hEff1Other q.token1Vault v1_1 (Ne.symm hD11) hv1_1
    refine ⟨hNe, hMax0, hMax1, v0_2, v1_2, hv0_2, hv1_2,
            by rw [hm0_2, hm0_1, hm0], by rw [hm1_2, hm1_1, hm1],
            by rw [hk0_2, hk0_1, hk0], by rw [hk1_2, hk1_1, hk1],
            by omega, by omega, ?_⟩
    intro hLpPos
    have ⟨hgt0, hgt1⟩ := hlp hLpPos
    omega

/-! ### Main Inductive Invariant Preservation Theorems (SPO-1..SPO-7) -/

/-- **Main Theorem 1**: Every instruction in Subsystem C (`collect_protocol_fee`,
    `collect_fund_fee`, `collect_creator_fee`, `collect_creator_fee_permissionless`,
    `create_creator_fee_share`, `close_creator_fee_share`) preserves `GlobalInv`
    under `DisjointPoolVaults` — including Token-2022 `TransferFee` and adversarial
    self-transfer / duplicate recipient accounts! -/
theorem stepC_preserves_inv
    (s : CpmmState) (act : ActionC) (s' : CpmmState)
    (hInv  : GlobalInv s)
    (hDisj : DisjointPoolVaults s)
    (hStep : stepC s act = .ok s') :
    GlobalInv s' := by
  cases act with
  | collectProtocolFee ownerMeta poolPk recipient0Pk recipient1Pk amt0Req amt1Req =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        cases hc : s.configs p.ammConfig with
        | none => simp [hc] at hStep
        | some cfg =>
          simp [hc] at hStep
          split at hStep
          · cases hStep
          · cases ht1 : transferFromPoolVaultToUser s.tokens p.token0Program
                p.token0Vault recipient0Pk p.token0Mint (Nat.min amt0Req p.protocolFeesToken0) with
            | error e => simp [ht1] at hStep
            | ok tok1 =>
              simp [ht1] at hStep
              cases ht2 : transferFromPoolVaultToUser tok1 p.token1Program
                  p.token1Vault recipient1Pk p.token1Mint (Nat.min amt1Req p.protocolFeesToken1) with
              | error e => simp [ht2] at hStep
              | ok tok2 =>
                simp [ht2] at hStep
                subst hStep
                exact two_transfers_preserve_pools hInv hDisj hp
                  (fun _ _ h => h) ht1 ht2 rfl rfl rfl rfl rfl rfl rfl
                  (by simp [PoolState.totalFees0, Nat.min_def]; split <;> omega)
                  (by simp [PoolState.totalFees1, Nat.min_def]; split <;> omega)

  | collectFundFee ownerMeta poolPk recipient0Pk recipient1Pk amt0Req amt1Req =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        cases hc : s.configs p.ammConfig with
        | none => simp [hc] at hStep
        | some cfg =>
          simp [hc] at hStep
          split at hStep
          · cases hStep
          · cases ht1 : transferFromPoolVaultToUser s.tokens p.token0Program
                p.token0Vault recipient0Pk p.token0Mint (Nat.min amt0Req p.fundFeesToken0) with
            | error e => simp [ht1] at hStep
            | ok tok1 =>
              simp [ht1] at hStep
              cases ht2 : transferFromPoolVaultToUser tok1 p.token1Program
                  p.token1Vault recipient1Pk p.token1Mint (Nat.min amt1Req p.fundFeesToken1) with
              | error e => simp [ht2] at hStep
              | ok tok2 =>
                simp [ht2] at hStep
                subst hStep
                exact two_transfers_preserve_pools hInv hDisj hp
                  (fun _ _ h => h) ht1 ht2 rfl rfl rfl rfl rfl rfl rfl
                  (by simp [PoolState.totalFees0, Nat.min_def]; split <;> omega)
                  (by simp [PoolState.totalFees1, Nat.min_def]; split <;> omega)

  | collectCreatorFee creatorMeta poolPk creatorTok0Pk creatorTok1Pk tok0Prog tok1Prog =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        split at hStep
        · cases hc : s.configs p.ammConfig with
          | none => simp [hc] at hStep
          | some cfg =>
            simp [hc] at hStep
            cases ha1 : initAtaIfNeeded s.tokens tok0Prog creatorTok0Pk p.token0Mint p.poolCreator with
            | error e => simp [ha1] at hStep
            | ok tokA =>
              simp [ha1] at hStep
              cases ha2 : initAtaIfNeeded tokA tok1Prog creatorTok1Pk p.token1Mint p.poolCreator with
              | error e => simp [ha2] at hStep
              | ok tokB =>
                simp [ha2] at hStep
                split at hStep
                · cases hStep
                · cases hs : settleCreatorFee p (resolveCreatorFeeShareRate s p.poolCreator p.ammConfig cfg) with
                  | error e => simp [hs] at hStep
                  | ok res =>
                    rcases res with ⟨p', c0, c1⟩
                    simp [hs] at hStep
                    cases ht1 : transferFromPoolVaultToUser tokB tok0Prog p.token0Vault creatorTok0Pk p.token0Mint c0 with
                    | error e => simp [ht1] at hStep
                    | ok tok1 =>
                      simp [ht1] at hStep
                      cases ht2 : transferFromPoolVaultToUser tok1 tok1Prog p.token1Vault creatorTok1Pk p.token1Mint c1 with
                      | error e => simp [ht2] at hStep
                      | ok tok2 =>
                        simp [ht2] at hStep
                        subst hStep
                        have hSet := settleCreatorFee_conserves_totalFees hs
                        exact two_transfers_preserve_pools hInv hDisj hp
                          (fun k a h => initAtaIfNeeded_preserves_existing ha2
                            (initAtaIfNeeded_preserves_existing ha1 h))
                          ht1 ht2 hSet.1 hSet.2.1 hSet.2.2.1 hSet.2.2.2.1
                          hSet.2.2.2.2.1 hSet.2.2.2.2.2.1 hSet.2.2.2.2.2.2.1
                          hSet.2.2.2.2.2.2.2.2.2.1 hSet.2.2.2.2.2.2.2.2.2.2
        · cases hStep

  | collectCreatorFeePermissionless payerMeta creatorPk poolPk
      creatorTok0Pk creatorTok1Pk tok0Prog tok1Prog =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        split at hStep
        · cases hc : s.configs p.ammConfig with
          | none => simp [hc] at hStep
          | some cfg =>
            simp [hc] at hStep
            cases ha1 : initAtaIfNeeded s.tokens tok0Prog creatorTok0Pk p.token0Mint creatorPk with
            | error e => simp [ha1] at hStep
            | ok tokA =>
              simp [ha1] at hStep
              cases ha2 : initAtaIfNeeded tokA tok1Prog creatorTok1Pk p.token1Mint creatorPk with
              | error e => simp [ha2] at hStep
              | ok tokB =>
                simp [ha2] at hStep
                split at hStep
                · cases hStep
                · cases hs : settleCreatorFee p (resolveCreatorFeeShareRate s creatorPk p.ammConfig cfg) with
                  | error e => simp [hs] at hStep
                  | ok res =>
                    rcases res with ⟨p', c0, c1⟩
                    simp [hs] at hStep
                    cases ht1 : transferFromPoolVaultToUser tokB tok0Prog p.token0Vault creatorTok0Pk p.token0Mint c0 with
                    | error e => simp [ht1] at hStep
                    | ok tok1 =>
                      simp [ht1] at hStep
                      cases ht2 : transferFromPoolVaultToUser tok1 tok1Prog p.token1Vault creatorTok1Pk p.token1Mint c1 with
                      | error e => simp [ht2] at hStep
                      | ok tok2 =>
                        simp [ht2] at hStep
                        subst hStep
                        have hSet := settleCreatorFee_conserves_totalFees hs
                        exact two_transfers_preserve_pools hInv hDisj hp
                          (fun k a h => initAtaIfNeeded_preserves_existing ha2
                            (initAtaIfNeeded_preserves_existing ha1 h))
                          ht1 ht2 hSet.1 hSet.2.1 hSet.2.2.1 hSet.2.2.2.1
                          hSet.2.2.2.2.1 hSet.2.2.2.2.2.1 hSet.2.2.2.2.2.2.1
                          hSet.2.2.2.2.2.2.2.2.2.1 hSet.2.2.2.2.2.2.2.2.2.2
        · cases hStep

  | createCreatorFeeShare ownerMeta creatorPk ammConfigPk shareRate =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hc : s.configs ammConfigPk with
        | none => simp [hc] at hStep
        | some cfg =>
          simp [hc] at hStep
          cases hcs : s.creatorFeeShares creatorPk ammConfigPk with
          | some _ => simp [hcs] at hStep
          | none =>
            simp [hcs] at hStep
            split at hStep
            · cases hStep
            · cases hStep; exact hInv

  | closeCreatorFeeShare ownerMeta creatorPk ammConfigPk =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hc : s.configs ammConfigPk with
        | none => simp [hc] at hStep
        | some cfg =>
          simp [hc] at hStep
          cases hcs : s.creatorFeeShares creatorPk ammConfigPk with
          | none => simp [hcs] at hStep
          | some _ =>
            simp [hcs] at hStep
            cases hStep; exact hInv

/-- **Main Theorem 2**: `stepC` preserves `DisjointPoolVaults` (vault pubkeys are never mutated). -/
theorem stepC_preserves_disjoint_vaults
    (s : CpmmState) (act : ActionC) (s' : CpmmState)
    (hDisj : DisjointPoolVaults s)
    (hStep : stepC s act = .ok s') :
    DisjointPoolVaults s' := by
  have hPreserveVaults :
      ∀ pk p', s'.pools pk = some p' →
        ∃ p, s.pools pk = some p ∧ p'.token0Vault = p.token0Vault ∧ p'.token1Vault = p.token1Vault := by
    cases act with
    | collectProtocolFee ownerMeta poolPk r0 r1 a0 a1 =>
      simp only [stepC] at hStep
      split at hStep
      · cases hStep
      · cases hp : s.pools poolPk with
        | none => simp [hp] at hStep
        | some p =>
          simp [hp] at hStep
          cases hc : s.configs p.ammConfig with
          | none => simp [hc] at hStep
          | some cfg =>
            simp [hc] at hStep
            split at hStep
            · cases hStep
            · cases ht1 : transferFromPoolVaultToUser s.tokens p.token0Program
                  p.token0Vault r0 p.token0Mint (Nat.min a0 p.protocolFeesToken0) with
              | error e => simp [ht1] at hStep
              | ok tok1 =>
                simp [ht1] at hStep
                cases ht2 : transferFromPoolVaultToUser tok1 p.token1Program
                    p.token1Vault r1 p.token1Mint (Nat.min a1 p.protocolFeesToken1) with
                | error e => simp [ht2] at hStep
                | ok tok2 =>
                  simp [ht2] at hStep
                  subst hStep
                  intro pk q hq
                  by_cases heq : pk = poolPk
                  · subst heq; simp [setPool] at hq; subst hq; exact ⟨p, hp, rfl, rfl⟩
                  · simp [setPool, heq] at hq; exact ⟨q, hq, rfl, rfl⟩
    | collectFundFee ownerMeta poolPk r0 r1 a0 a1 =>
      simp only [stepC] at hStep
      split at hStep
      · cases hStep
      · cases hp : s.pools poolPk with
        | none => simp [hp] at hStep
        | some p =>
          simp [hp] at hStep
          cases hc : s.configs p.ammConfig with
          | none => simp [hc] at hStep
          | some cfg =>
            simp [hc] at hStep
            split at hStep
            · cases hStep
            · cases ht1 : transferFromPoolVaultToUser s.tokens p.token0Program
                  p.token0Vault r0 p.token0Mint (Nat.min a0 p.fundFeesToken0) with
              | error e => simp [ht1] at hStep
              | ok tok1 =>
                simp [ht1] at hStep
                cases ht2 : transferFromPoolVaultToUser tok1 p.token1Program
                    p.token1Vault r1 p.token1Mint (Nat.min a1 p.fundFeesToken1) with
                | error e => simp [ht2] at hStep
                | ok tok2 =>
                  simp [ht2] at hStep
                  subst hStep
                  intro pk q hq
                  by_cases heq : pk = poolPk
                  · subst heq; simp [setPool] at hq; subst hq; exact ⟨p, hp, rfl, rfl⟩
                  · simp [setPool, heq] at hq; exact ⟨q, hq, rfl, rfl⟩
    | collectCreatorFee creatorMeta poolPk t0 t1 p0 p1 =>
      simp only [stepC] at hStep
      split at hStep
      · cases hStep
      · cases hp : s.pools poolPk with
        | none => simp [hp] at hStep
        | some p =>
          simp [hp] at hStep
          split at hStep
          · cases hc : s.configs p.ammConfig with
            | none => simp [hc] at hStep
            | some cfg =>
              simp [hc] at hStep
              cases ha1 : initAtaIfNeeded s.tokens p0 t0 p.token0Mint p.poolCreator with
              | error e => simp [ha1] at hStep
              | ok tokA =>
                simp [ha1] at hStep
                cases ha2 : initAtaIfNeeded tokA p1 t1 p.token1Mint p.poolCreator with
                | error e => simp [ha2] at hStep
                | ok tokB =>
                  simp [ha2] at hStep
                  split at hStep
                  · cases hStep
                  · cases hs : settleCreatorFee p (resolveCreatorFeeShareRate s p.poolCreator p.ammConfig cfg) with
                    | error e => simp [hs] at hStep
                    | ok res =>
                      rcases res with ⟨p', c0, c1⟩
                      simp [hs] at hStep
                      cases ht1 : transferFromPoolVaultToUser tokB p0 p.token0Vault t0 p.token0Mint c0 with
                      | error e => simp [ht1] at hStep
                      | ok tok1 =>
                        simp [ht1] at hStep
                        cases ht2 : transferFromPoolVaultToUser tok1 p1 p.token1Vault t1 p.token1Mint c1 with
                        | error e => simp [ht2] at hStep
                        | ok tok2 =>
                          simp [ht2] at hStep
                          subst hStep
                          have hSet := settleCreatorFee_conserves_totalFees hs
                          intro pk q hq
                          by_cases heq : pk = poolPk
                          · subst heq; simp [setPool] at hq; subst hq; exact ⟨p, hp, hSet.1, hSet.2.1⟩
                          · simp [setPool, heq] at hq; exact ⟨q, hq, rfl, rfl⟩
          · cases hStep
    | collectCreatorFeePermissionless payerMeta creatorPk poolPk t0 t1 p0 p1 =>
      simp only [stepC] at hStep
      split at hStep
      · cases hStep
      · cases hp : s.pools poolPk with
        | none => simp [hp] at hStep
        | some p =>
          simp [hp] at hStep
          split at hStep
          · cases hc : s.configs p.ammConfig with
            | none => simp [hc] at hStep
            | some cfg =>
              simp [hc] at hStep
              cases ha1 : initAtaIfNeeded s.tokens p0 t0 p.token0Mint creatorPk with
              | error e => simp [ha1] at hStep
              | ok tokA =>
                simp [ha1] at hStep
                cases ha2 : initAtaIfNeeded tokA p1 t1 p.token1Mint creatorPk with
                | error e => simp [ha2] at hStep
                | ok tokB =>
                  simp [ha2] at hStep
                  split at hStep
                  · cases hStep
                  · cases hs : settleCreatorFee p (resolveCreatorFeeShareRate s creatorPk p.ammConfig cfg) with
                    | error e => simp [hs] at hStep
                    | ok res =>
                      rcases res with ⟨p', c0, c1⟩
                      simp [hs] at hStep
                      cases ht1 : transferFromPoolVaultToUser tokB p0 p.token0Vault t0 p.token0Mint c0 with
                      | error e => simp [ht1] at hStep
                      | ok tok1 =>
                        simp [ht1] at hStep
                        cases ht2 : transferFromPoolVaultToUser tok1 p1 p.token1Vault t1 p.token1Mint c1 with
                        | error e => simp [ht2] at hStep
                        | ok tok2 =>
                          simp [ht2] at hStep
                          subst hStep
                          have hSet := settleCreatorFee_conserves_totalFees hs
                          intro pk q hq
                          by_cases heq : pk = poolPk
                          · subst heq; simp [setPool] at hq; subst hq; exact ⟨p, hp, hSet.1, hSet.2.1⟩
                          · simp [setPool, heq] at hq; exact ⟨q, hq, rfl, rfl⟩
          · cases hStep
    | createCreatorFeeShare ownerMeta creatorPk ammConfigPk shareRate =>
      simp only [stepC] at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · cases hc : s.configs ammConfigPk with
          | none => simp [hc] at hStep
          | some _ =>
            simp [hc] at hStep
            cases hcs : s.creatorFeeShares creatorPk ammConfigPk with
            | some _ => simp [hcs] at hStep
            | none =>
              simp [hcs] at hStep
              split at hStep
              · cases hStep
              · cases hStep; intro pk q hq; exact ⟨q, hq, rfl, rfl⟩
    | closeCreatorFeeShare ownerMeta creatorPk ammConfigPk =>
      simp only [stepC] at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · cases hc : s.configs ammConfigPk with
          | none => simp [hc] at hStep
          | some _ =>
            simp [hc] at hStep
            cases hcs : s.creatorFeeShares creatorPk ammConfigPk with
            | none => simp [hcs] at hStep
            | some _ =>
              simp [hcs] at hStep
              cases hStep; intro pk q hq; exact ⟨q, hq, rfl, rfl⟩
  intro pk1 pk2 p1' p2' hne hp1' hp2'
  have ⟨p1, hp1, hv10, hv11⟩ := hPreserveVaults pk1 p1' hp1'
  have ⟨p2, hp2, hv20, hv21⟩ := hPreserveVaults pk2 p2' hp2'
  rw [hv10, hv11, hv20, hv21]
  exact hDisj pk1 pk2 p1 p2 hne hp1 hp2

/-- **Main Theorem 3**: `stepC` preserves `CreatorFeeShareInvariant` (`shareRate ≤ 1_000_000`). -/
theorem stepC_preserves_creatorFeeShareInv
    (s : CpmmState) (act : ActionC) (s' : CpmmState)
    (hCfs  : CreatorFeeShareInvariant s)
    (hStep : stepC s act = .ok s') :
    CreatorFeeShareInvariant s' := by
  cases act with
  | createCreatorFeeShare ownerMeta creatorPk ammConfigPk shareRate =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hc : s.configs ammConfigPk with
        | none => simp [hc] at hStep
        | some _ =>
          simp [hc] at hStep
          cases hcs : s.creatorFeeShares creatorPk ammConfigPk with
          | some _ => simp [hcs] at hStep
          | none =>
            simp [hcs] at hStep
            split at hStep
            · cases hStep
            · rename_i hle
              cases hStep
              intro c cfgPk cfs hcfs
              simp [setCreatorFeeShare] at hcfs
              split at hcfs
              · cases hcfs; simp_all
              · exact hCfs c cfgPk cfs hcfs
  | closeCreatorFeeShare ownerMeta creatorPk ammConfigPk =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hc : s.configs ammConfigPk with
        | none => simp [hc] at hStep
        | some _ =>
          simp [hc] at hStep
          cases hcs : s.creatorFeeShares creatorPk ammConfigPk with
          | none => simp [hcs] at hStep
          | some _ =>
            simp [hcs] at hStep
            cases hStep
            intro c cfgPk cfs hcfs
            simp [setCreatorFeeShare] at hcfs
            exact hCfs c cfgPk cfs hcfs.2
  | collectProtocolFee _ poolPk r0 r1 a0 a1 =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        cases hc : s.configs p.ammConfig with
        | none => simp [hc] at hStep
        | some _ =>
          simp [hc] at hStep
          split at hStep
          · cases hStep
          · cases ht1 : transferFromPoolVaultToUser s.tokens p.token0Program
                p.token0Vault r0 p.token0Mint (Nat.min a0 p.protocolFeesToken0) with
            | error _ => simp [ht1] at hStep
            | ok tok1 =>
              simp [ht1] at hStep
              cases ht2 : transferFromPoolVaultToUser tok1 p.token1Program
                  p.token1Vault r1 p.token1Mint (Nat.min a1 p.protocolFeesToken1) with
              | error _ => simp [ht2] at hStep
              | ok _ => simp [ht2] at hStep; subst hStep; exact hCfs
  | collectFundFee _ poolPk r0 r1 a0 a1 =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        cases hc : s.configs p.ammConfig with
        | none => simp [hc] at hStep
        | some _ =>
          simp [hc] at hStep
          split at hStep
          · cases hStep
          · cases ht1 : transferFromPoolVaultToUser s.tokens p.token0Program
                p.token0Vault r0 p.token0Mint (Nat.min a0 p.fundFeesToken0) with
            | error _ => simp [ht1] at hStep
            | ok tok1 =>
              simp [ht1] at hStep
              cases ht2 : transferFromPoolVaultToUser tok1 p.token1Program
                  p.token1Vault r1 p.token1Mint (Nat.min a1 p.fundFeesToken1) with
              | error _ => simp [ht2] at hStep
              | ok _ => simp [ht2] at hStep; subst hStep; exact hCfs
  | collectCreatorFee _ poolPk t0 t1 p0 p1 =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        split at hStep
        · cases hc : s.configs p.ammConfig with
          | none => simp [hc] at hStep
          | some cfg =>
            simp [hc] at hStep
            cases ha1 : initAtaIfNeeded s.tokens p0 t0 p.token0Mint p.poolCreator with
            | error _ => simp [ha1] at hStep
            | ok tokA =>
              simp [ha1] at hStep
              cases ha2 : initAtaIfNeeded tokA p1 t1 p.token1Mint p.poolCreator with
              | error _ => simp [ha2] at hStep
              | ok tokB =>
                simp [ha2] at hStep
                split at hStep
                · cases hStep
                · cases hs : settleCreatorFee p (resolveCreatorFeeShareRate s p.poolCreator p.ammConfig cfg) with
                  | error _ => simp [hs] at hStep
                  | ok res =>
                    rcases res with ⟨p', c0, c1⟩
                    simp [hs] at hStep
                    cases ht1 : transferFromPoolVaultToUser tokB p0 p.token0Vault t0 p.token0Mint c0 with
                    | error _ => simp [ht1] at hStep
                    | ok tok1 =>
                      simp [ht1] at hStep
                      cases ht2 : transferFromPoolVaultToUser tok1 p1 p.token1Vault t1 p.token1Mint c1 with
                      | error _ => simp [ht2] at hStep
                      | ok _ => simp [ht2] at hStep; subst hStep; exact hCfs
        · cases hStep
  | collectCreatorFeePermissionless _ creatorPk poolPk t0 t1 p0 p1 =>
    simp only [stepC] at hStep
    split at hStep
    · cases hStep
    · cases hp : s.pools poolPk with
      | none => simp [hp] at hStep
      | some p =>
        simp [hp] at hStep
        split at hStep
        · cases hc : s.configs p.ammConfig with
          | none => simp [hc] at hStep
          | some cfg =>
            simp [hc] at hStep
            cases ha1 : initAtaIfNeeded s.tokens p0 t0 p.token0Mint creatorPk with
            | error _ => simp [ha1] at hStep
            | ok tokA =>
              simp [ha1] at hStep
              cases ha2 : initAtaIfNeeded tokA p1 t1 p.token1Mint creatorPk with
              | error _ => simp [ha2] at hStep
              | ok tokB =>
                simp [ha2] at hStep
                split at hStep
                · cases hStep
                · cases hs : settleCreatorFee p (resolveCreatorFeeShareRate s creatorPk p.ammConfig cfg) with
                  | error _ => simp [hs] at hStep
                  | ok res =>
                    rcases res with ⟨p', c0, c1⟩
                    simp [hs] at hStep
                    cases ht1 : transferFromPoolVaultToUser tokB p0 p.token0Vault t0 p.token0Mint c0 with
                    | error _ => simp [ht1] at hStep
                    | ok tok1 =>
                      simp [ht1] at hStep
                      cases ht2 : transferFromPoolVaultToUser tok1 p1 p.token1Vault t1 p.token1Mint c1 with
                      | error _ => simp [ht2] at hStep
                      | ok _ => simp [ht2] at hStep; subst hStep; exact hCfs
        · cases hStep

/-- **Security Property (PR #76 Permissionless Collect Anti-Theft)**:
    Even when an arbitrary adversarial `payerMeta` invokes `collectCreatorFeePermissionless`,
    both destination token accounts `creatorTok0Pk` and `creatorTok1Pk` MUST be owned by
    `p.poolCreator` (and match the pool's mints). An attacker can NEVER redirect creator fees! -/
theorem collectCreatorFeePermissionless_only_pays_creator
    {s s' : CpmmState} {payerMeta : AccountMeta}
    {creatorPk poolPk tok0Pk tok1Pk : Pubkey}
    {prog0 prog1 : TokenProgramKind} {p : PoolState}
    (hp    : s.pools poolPk = some p)
    (hStep : stepC s (.collectCreatorFeePermissionless payerMeta creatorPk poolPk
                        tok0Pk tok1Pk prog0 prog1) = .ok s') :
    creatorPk = p.poolCreator ∧
    (∃ a0, s'.tokens.accounts tok0Pk = some a0 ∧ a0.mint = p.token0Mint) ∧
    (∃ a1, s'.tokens.accounts tok1Pk = some a1 ∧ a1.mint = p.token1Mint) := by
  unfold stepC at hStep
  simp [hp] at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · rename_i hCreatorEq
      cases hc : s.configs p.ammConfig with
      | none => simp [hc] at hStep
      | some cfg =>
        simp [hc] at hStep
        cases ha1 : initAtaIfNeeded s.tokens prog0 tok0Pk p.token0Mint creatorPk with
        | error e => simp [ha1] at hStep
        | ok tokA =>
          simp [ha1] at hStep
          cases ha2 : initAtaIfNeeded tokA prog1 tok1Pk p.token1Mint creatorPk with
          | error e => simp [ha2] at hStep
          | ok tokB =>
            simp [ha2] at hStep
            split at hStep
            · cases hStep
            · cases hs : settleCreatorFee p (resolveCreatorFeeShareRate s creatorPk p.ammConfig cfg) with
              | error e => simp [hs] at hStep
              | ok res =>
                rcases res with ⟨p', c0, c1⟩
                simp [hs] at hStep
                cases ht1 : transferFromPoolVaultToUser tokB prog0 p.token0Vault tok0Pk p.token0Mint c0 with
                | error e => simp [ht1] at hStep
                | ok tok1 =>
                  simp [ht1] at hStep
                  cases ht2 : transferFromPoolVaultToUser tok1 prog1 p.token1Vault tok1Pk p.token1Mint c1 with
                  | error e => simp [ht2] at hStep
                  | ok tok2 =>
                    simp [ht2] at hStep
                    subst hStep
                    have ⟨a0A, ha0A, _, hm0A, _⟩ := initAtaIfNeeded_owner ha1
                    have ha0B := initAtaIfNeeded_preserves_existing ha2 ha0A
                    have ⟨a1B, ha1B, _, hm1B, _⟩ := initAtaIfNeeded_owner ha2
                    have hEff1 := transferFromPoolVaultToUser_effect ht1
                    have hEff2 := transferFromPoolVaultToUser_effect ht2
                    -- Existence & mint preservation across both transfers
                    have hExist0_1 : ∃ x, tok1.accounts tok0Pk = some x ∧ x.mint = p.token0Mint := by
                      by_cases h : tok0Pk = p.token0Vault
                      · subst h; have ⟨x, hx, hmx, _, _⟩ := hEff1.1 a0A ha0B; exact ⟨x, hx, by rw [hmx, hm0A]⟩
                      · have ⟨x, hx, hmx, _, _⟩ := hEff1.2 tok0Pk a0A h ha0B; exact ⟨x, hx, by rw [hmx, hm0A]⟩
                    have hExist1_1 : ∃ x, tok1.accounts tok1Pk = some x ∧ x.mint = p.token1Mint := by
                      by_cases h : tok1Pk = p.token0Vault
                      · subst h; have ⟨x, hx, hmx, _, _⟩ := hEff1.1 a1B ha1B; exact ⟨x, hx, by rw [hmx, hm1B]⟩
                      · have ⟨x, hx, hmx, _, _⟩ := hEff1.2 tok1Pk a1B h ha1B; exact ⟨x, hx, by rw [hmx, hm1B]⟩
                    rcases hExist0_1 with ⟨x0, hx0, hmx0⟩
                    rcases hExist1_1 with ⟨x1, hx1, hmx1⟩
                    have hExist0_2 : ∃ x, tok2.accounts tok0Pk = some x ∧ x.mint = p.token0Mint := by
                      by_cases h : tok0Pk = p.token1Vault
                      · subst h; have ⟨x, hx, hmx, _, _⟩ := hEff2.1 x0 hx0; exact ⟨x, hx, by rw [hmx, hmx0]⟩
                      · have ⟨x, hx, hmx, _, _⟩ := hEff2.2 tok0Pk x0 h hx0; exact ⟨x, hx, by rw [hmx, hmx0]⟩
                    have hExist1_2 : ∃ x, tok2.accounts tok1Pk = some x ∧ x.mint = p.token1Mint := by
                      by_cases h : tok1Pk = p.token1Vault
                      · subst h; have ⟨x, hx, hmx, _, _⟩ := hEff2.1 x1 hx1; exact ⟨x, hx, by rw [hmx, hmx1]⟩
                      · have ⟨x, hx, hmx, _, _⟩ := hEff2.2 tok1Pk x1 h hx1; exact ⟨x, hx, by rw [hmx, hmx1]⟩
                    exact ⟨hCreatorEq, hExist0_2, hExist1_2⟩
    · cases hStep

/-- **Informational Witness (Dust Rounding in `split_creator_fee_shared_amount`)**:
    When `shareRate = 200_000` (20%) and `creatorFee = 4`, the protocol's share rounds down
    to `0` (`floor(4 * 200_000 / 1_000_000) = 0`), leaving all `4` units to the creator.
    This matches the intentional design documented in `states/creator_fee_share.rs:48-51`. -/
theorem creatorFeeShare_dust_rounds_to_creator :
    splitCreatorFeeSharedAmount 4 200_000 = .ok (4, 0) := rfl

end Solana.Protocols.RaydiumCpmm.SubC
