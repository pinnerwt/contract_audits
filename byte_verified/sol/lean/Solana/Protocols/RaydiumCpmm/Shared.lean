/-
  Solana/Protocols/RaydiumCpmm/Shared.lean — Shared Adversarial State & Invariants for Raydium CPMM

  Grounded in:
    - `Solana.FeatureGates` (Solana CLI 3.1.10 / SBPFv2+, `overflow-checks = true` in workspace Cargo.toml)
    - `Solana.Runtime.Accounts`, `Solana.Runtime.Cpi`, `Solana.Runtime.Composition`
    - `Solana.Protocols.SplToken` (Legacy SPL Token + Token-2022 with TransferFee & extensions)

  Target: `raydium-io/raydium-cp-swap` (`CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken

namespace Solana.Protocols.RaydiumCpmm

open Solana.Runtime
open Solana.Protocols.SplToken

/-- Exact Raydium CPMM fee rate denominator (`1_000_000 = 100%`, `curve/fees.rs`). -/
def FEE_RATE_DENOMINATOR : Nat := 1_000_000

/-- Maximum `u64` value (`2^64 - 1`). -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- Creator fee collection mode (`states/pool.rs:26-34`). -/
inductive CreatorFeeOn where
  | bothToken   -- 0
  | onlyToken0  -- 1
  | onlyToken1  -- 2
  deriving DecidableEq, Repr, Inhabited

/-- Trade direction (`curve/calculator.rs`). -/
inductive TradeDirection where
  | zeroForOne
  | oneForZero
  deriving DecidableEq, Repr, Inhabited

/-- `AmmConfig` account (`states/config.rs:8-35`). -/
structure AmmConfig where
  index               : Nat
  disableCreatePool   : Bool
  tradeFeeRate        : Nat
  protocolFeeRate     : Nat
  fundFeeRate         : Nat
  createPoolFee       : Nat
  protocolOwner       : Pubkey
  fundOwner           : Pubkey
  creatorFeeRate      : Nat
  creatorFeeShareRate : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `CreatorFeeShare` override PDA (`states/creator_fee_share.rs:14-26`). -/
structure CreatorFeeShare where
  creator   : Pubkey
  ammConfig : Pubkey
  shareRate : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `PoolState` account (`states/pool.rs:67-130`). -/
structure PoolState where
  ammConfig           : Pubkey
  poolCreator         : Pubkey
  token0Vault         : Pubkey
  token1Vault         : Pubkey
  lpMint              : Pubkey
  token0Mint          : Pubkey
  token1Mint          : Pubkey
  token0Program       : TokenProgramKind
  token1Program       : TokenProgramKind
  status              : Nat
  lpSupply            : Nat
  protocolFeesToken0  : Nat
  protocolFeesToken1  : Nat
  fundFeesToken0      : Nat
  fundFeesToken1      : Nat
  creatorFeesToken0   : Nat
  creatorFeesToken1   : Nat
  openTime            : Nat
  creatorFeeOn        : CreatorFeeOn
  enableCreatorFee    : Bool
  deriving DecidableEq, Repr, Inhabited

namespace PoolState

/-- Total accrued unpaid fees in token 0 (`states/pool.rs:226-231`). -/
@[inline] def totalFees0 (p : PoolState) : Nat :=
  p.protocolFeesToken0 + p.fundFeesToken0 + p.creatorFeesToken0

/-- Total accrued unpaid fees in token 1 (`states/pool.rs:232-237`). -/
@[inline] def totalFees1 (p : PoolState) : Nat :=
  p.protocolFeesToken1 + p.fundFeesToken1 + p.creatorFeesToken1

/-- `PoolState::vault_amount_without_fee` (`states/pool.rs:225-246`). -/
def vaultAmountWithoutFee (p : PoolState) (vault0 vault1 : Nat) : RuntimeResult (Nat × Nat) :=
  let f0 := p.totalFees0
  let f1 := p.totalFees1
  if f0 > U64_MAX || f1 > U64_MAX then
    .error (.ProgramError 6003) -- MathOverflow
  else if vault0 < f0 || vault1 < f1 then
    .error (.ProgramError 6004) -- InsufficientVault
  else
    .ok (vault0 - f0, vault1 - f1)

/-- `PoolState::is_creator_fee_on_input` (`states/pool.rs:278-286`). -/
@[inline] def isCreatorFeeOnInput (p : PoolState) (dir : TradeDirection) : Bool :=
  match p.creatorFeeOn, dir with
  | .bothToken,  _           => true
  | .onlyToken0, .zeroForOne => true
  | .onlyToken1, .oneForZero => true
  | _,           _           => false

end PoolState

/-- Complete adversarial global state for Raydium CPMM + SPL Token / Token-2022 ledger. -/
structure CpmmState where
  /-- Active Solana VM feature set (Solana 3.1.10 / SBPFv2+). -/
  features         : FeatureSet := FeatureSet.v2
  /-- Protocol admin pubkey (`crate::admin::ID`). -/
  admin            : Pubkey
  /-- Live SPL Token / Token-2022 state (mints + vault & user token accounts). -/
  tokens           : TokenState
  /-- Active `AmmConfig` PDAs keyed by Pubkey. -/
  configs          : Pubkey → Option AmmConfig
  /-- Active `PoolState` PDAs keyed by Pubkey. -/
  pools            : Pubkey → Option PoolState
  /-- Optional `CreatorFeeShare` PDAs keyed by `(creator, ammConfig)`. -/
  creatorFeeShares : Pubkey → Pubkey → Option CreatorFeeShare
  /-- Optional `SupportMintAssociated` whitelist PDAs keyed by mint Pubkey. -/
  supportedMints   : Pubkey → Bool
  /-- Active CPI call stack depth (for reentrancy / Token-2022 transfer hook tracking). -/
  cpiDepth         : Nat := 0

/--
  Core Economic & Accounting Invariant for a single `PoolState` in `CpmmState`:
    1. Distinct vaults (`token0Vault ≠ token1Vault`).
    2. Both vault token accounts exist in `tokens` and match the pool's mints & token programs.
    3. **Vault Solvency (Fee Backing)**: Actual vault token balances are ALWAYS ≥ total accrued
       unpaid protocol + fund + creator fees (`vault0 ≥ totalFees0 ∧ vault1 ≥ totalFees1`).
    4. **Fee Sum u64 Safety**: Accrued fees do not overflow `u64`.
    5. **LP Supply Non-Zero Backing**: If `lpSupply > 0`, both net reserves (`vault - fees`) are `> 0`.
-/
def PoolInvariant (s : CpmmState) (p : PoolState) : Prop :=
  p.token0Vault ≠ p.token1Vault ∧
  p.totalFees0 ≤ U64_MAX ∧
  p.totalFees1 ≤ U64_MAX ∧
  ∃ v0 v1,
    s.tokens.accounts p.token0Vault = some v0 ∧
    s.tokens.accounts p.token1Vault = some v1 ∧
    v0.mint = p.token0Mint ∧
    v1.mint = p.token1Mint ∧
    v0.programKind = p.token0Program ∧
    v1.programKind = p.token1Program ∧
    v0.amount ≥ p.totalFees0 ∧
    v1.amount ≥ p.totalFees1 ∧
    (p.lpSupply > 0 → v0.amount > p.totalFees0 ∧ v1.amount > p.totalFees1)

/--
  Config Safety Invariant: every `AmmConfig` has valid fee rates bounded by `FEE_RATE_DENOMINATOR`.
-/
def ConfigInvariant (cfg : AmmConfig) : Prop :=
  cfg.tradeFeeRate < FEE_RATE_DENOMINATOR ∧
  cfg.protocolFeeRate ≤ FEE_RATE_DENOMINATOR ∧
  cfg.fundFeeRate ≤ FEE_RATE_DENOMINATOR ∧
  cfg.protocolFeeRate + cfg.fundFeeRate ≤ FEE_RATE_DENOMINATOR ∧
  cfg.creatorFeeRate < FEE_RATE_DENOMINATOR ∧
  cfg.tradeFeeRate + cfg.creatorFeeRate < FEE_RATE_DENOMINATOR ∧
  cfg.creatorFeeShareRate ≤ FEE_RATE_DENOMINATOR

/-- Global Raydium CPMM Inductive Invariant across ALL configs and ALL pools. -/
def GlobalInv (s : CpmmState) : Prop :=
  (∀ pk cfg, s.configs pk = some cfg → ConfigInvariant cfg) ∧
  (∀ pk p, s.pools pk = some p → PoolInvariant s p)

end Solana.Protocols.RaydiumCpmm
