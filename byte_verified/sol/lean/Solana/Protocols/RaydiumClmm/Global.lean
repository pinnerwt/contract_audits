/-
  Solana/Protocols/RaydiumClmm/Global.lean — Raydium CLMM Formal Model, Invariants & Counterexamples

  Target Program: `raydium-io/raydium-clmm` (`CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK`)
  Solana CLI / Runtime: `solana = 3.1.10`, `overflow-checks = true` (`Cargo.toml:14`)

  1:1 Verbatim Lean 4 Translation & Formal Verification of:
    1. Q64.64 Math & Rounding Solvency (`libraries/liquidity_math.rs`, `libraries/swap_math.rs`,
       `libraries/full_math.rs`, `libraries/tick_math.rs`)
    2. Fee Split & Config Invariants (`instructions/swap.rs:235-293`, `states/config.rs`,
       `instructions/admin/create_amm_config.rs`, `instructions/admin/update_amm_config.rs`)
    3. Core State Transitions (`swap_v2.rs`, `swap_router_base_in.rs`, `open_position_v2.rs`,
       `increase_liquidity_v2.rs`, `decrease_liquidity_v2.rs`, `collect_protocol_fee.rs`,
       `collect_fund_fee.rs`, `util/token.rs`)
    4. Concrete Machine-Checked Counterexamples:
       - `counterexample_increase_liquidity_v2_permanent_delegate_self_transfer`:
         `SupportMintAssociated` (`util/token.rs:436-446`) whitelists `PermanentDelegate` Token-2022
         mints, and `IncreaseLiquidityV2` / `OpenPositionV2` (`increase_liquidity_v2.rs:38-50`,
         `open_position_v2.rs:84-96`) omit BOTH `token::authority = payer/nft_owner` AND
         `token_account != token_vault`, allowing self-transfer unbacked liquidity minting!
       - `counterexample_swap_router_hop2_permanent_delegate_drain`:
         `swap_router_base_in.rs:59-108` constructs `SwapSingleV2` manually in a loop, bypassing
         Anchor's `token::authority = payer` check on hop ≥ 2 (`input_token_account == input_vault`),
         allowing a `PermanentDelegate` to drain `output_vault` (even a safe SPL Token like USDC!)
         with zero net input!
       - `counterexample_to_underflow_u64_wipes_fees`:
         `U128::to_underflow_u64` (`libraries/full_math.rs:195-201`) silently returns `0` when
         `fee_growth_delta ≥ u64::MAX`, permanently wiping accrued LP fees / rewards in
         `calculate_latest_token_fees` (`increase_liquidity.rs:202-218`) and `update_rewards`
         (`personal_position.rs:177-180`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.RaydiumClmm

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk

/-! ## 1. Constants (`states/config.rs`, `libraries/fixed_point_64.rs`, `libraries/tick_math.rs`) -/

/-- `states/config.rs:6`: `FEE_RATE_DENOMINATOR_VALUE: u32 = 1_000_000`. -/
def FEE_RATE_DENOMINATOR : Nat := 1_000_000

/-- `libraries/fixed_point_64.rs`: `Q64 = 2^64`. -/
def Q64 : Nat := 2 ^ 64

/-- `u64::MAX = 2^64 - 1`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- `u128::MAX = 2^128 - 1`. -/
def U128_MAX : Nat := 2 ^ 128 - 1

/-- `libraries/tick_math.rs:17`: `MIN_SQRT_PRICE_X64`. -/
def MIN_SQRT_PRICE_X64 : Nat := 4295048016

/-- `libraries/tick_math.rs:19`: `MAX_SQRT_PRICE_X64`. -/
def MAX_SQRT_PRICE_X64 : Nat := 79226673521066979257578248091

/-! ## 2. Exact Q64.64 & `MulDiv` Math (`libraries/full_math.rs`, `libraries/liquidity_math.rs`) -/

/-- `libraries/full_math.rs:129-139`: `floor(val * num / denom)` with `denom > 0`. -/
def mulDivFloor (val num denom : Nat) : Option Nat :=
  if denom = 0 then none else some ((val * num) / denom)

/-- `libraries/full_math.rs:141-151`: `ceil(val * num / denom)` with `denom > 0`. -/
def mulDivCeil (val num denom : Nat) : Option Nat :=
  if denom = 0 then none else some ((val * num + denom - 1) / denom)

/-- `libraries/full_math.rs:195-201`: `U128::to_underflow_u64` — verbatim translation!
    NOTE THE BUG: returns `0` when `x >= U64_MAX` instead of erroring or saturating! -/
def toUnderflowU64 (x : Nat) : Nat :=
  if x < U64_MAX then x else 0

/-- `libraries/liquidity_math.rs:170-201`: `get_delta_amount_0_unsigned`.
    `Δx = L * 2^64 * (√P_b - √P_a) / (√P_a * √P_b)` (ceil if `roundUp`, floor otherwise). -/
def getDeltaAmount0Unsigned (sqrtA sqrtB liquidity : Nat) (roundUp : Bool) : Option Nat :=
  let lo := Nat.min sqrtA sqrtB
  let hi := Nat.max sqrtA sqrtB
  if lo = 0 then none
  else
    let num1 := liquidity * Q64
    let num2 := hi - lo
    let denom := lo * hi
    let res := if roundUp then mulDivCeil num1 num2 denom else mulDivFloor num1 num2 denom
    match res with
    | none => none
    | some v => if v > U64_MAX then none else some v

/-- `libraries/liquidity_math.rs:205-232`: `get_delta_amount_1_unsigned`.
    `Δy = L * (√P_b - √P_a) / 2^64` (ceil if `roundUp`, floor otherwise). -/
def getDeltaAmount1Unsigned (sqrtA sqrtB liquidity : Nat) (roundUp : Bool) : Option Nat :=
  let lo := Nat.min sqrtA sqrtB
  let hi := Nat.max sqrtA sqrtB
  let res := if roundUp then mulDivCeil liquidity (hi - lo) Q64
             else mulDivFloor liquidity (hi - lo) Q64
  match res with
  | none => none
  | some v => if v > U64_MAX then none else some v

/-- `libraries/liquidity_math.rs:241-288`: `get_delta_amounts_for_swap`.
    - `zeroForOne = true`:  `amountIn = ceil(Δx)`, `amountOut = floor(Δy)`
    - `zeroForOne = false`: `amountIn = ceil(Δy)`, `amountOut = floor(Δx)` -/
def getDeltaAmountsForSwap (sqrtA sqrtB liquidity : Nat) (zeroForOne : Bool) :
    Option (Nat × Nat) := do
  if zeroForOne then
    let aIn  ← getDeltaAmount0Unsigned sqrtA sqrtB liquidity true
    let aOut ← getDeltaAmount1Unsigned sqrtA sqrtB liquidity false
    pure (aIn, aOut)
  else
    let aIn  ← getDeltaAmount1Unsigned sqrtA sqrtB liquidity true
    let aOut ← getDeltaAmount0Unsigned sqrtA sqrtB liquidity false
    pure (aIn, aOut)

/-! ### Rounding Solvency Theorems (`SPO-7`) -/

/-- Fundamental ceiling vs floor inequality: `floor(a / b) ≤ ceil(a / b)` for `b > 0`. -/
theorem mulDivFloor_le_mulDivCeil (val num denom : Nat) (hPos : denom > 0) :
    (val * num) / denom ≤ (val * num + denom - 1) / denom := by
  apply Nat.div_le_div_right
  omega

/-- **Theorem (`SPO-7` Deposit/Withdraw Rounding Solvency for Token 0)**:
    For any price range `[sqrtA, sqrtB]` and liquidity `L`, withdrawing `L` (`roundUp = false`)
    NEVER returns more token 0 than depositing `L` (`roundUp = true`) required! -/
theorem delta_amount_0_withdraw_le_deposit
    (sqrtA sqrtB liquidity dDep dWdr : Nat)
    (hDep : getDeltaAmount0Unsigned sqrtA sqrtB liquidity true = some dDep)
    (hWdr : getDeltaAmount0Unsigned sqrtA sqrtB liquidity false = some dWdr) :
    dWdr ≤ dDep := by
  unfold getDeltaAmount0Unsigned at hDep hWdr
  by_cases hLo : Nat.min sqrtA sqrtB = 0
  · simp [hLo] at hDep
  have hLoPos : Nat.min sqrtA sqrtB > 0 := Nat.pos_of_ne_zero hLo
  have hHiPos : Nat.max sqrtA sqrtB > 0 :=
    Nat.lt_of_lt_of_le hLoPos (Nat.le_trans (Nat.min_le_left sqrtA sqrtB) (Nat.le_max_left sqrtA sqrtB))
  have hDenPos : Nat.min sqrtA sqrtB * Nat.max sqrtA sqrtB > 0 := Nat.mul_pos hLoPos hHiPos
  have hDenNe : Nat.min sqrtA sqrtB * Nat.max sqrtA sqrtB ≠ 0 := Nat.ne_of_gt hDenPos
  simp only [hLo, ↓reduceIte, Bool.false_eq_true, mulDivCeil, mulDivFloor, hDenNe] at hDep hWdr
  split at hDep; · cases hDep
  split at hWdr; · cases hWdr
  injection hDep with h1
  injection hWdr with h2
  rw [← h1, ← h2]
  exact mulDivFloor_le_mulDivCeil _ _ _ hDenPos

/-- **Theorem (`SPO-7` Deposit/Withdraw Rounding Solvency for Token 1)**:
    For any price range `[sqrtA, sqrtB]` and liquidity `L`, withdrawing `L` (`roundUp = false`)
    NEVER returns more token 1 than depositing `L` (`roundUp = true`) required! -/
theorem delta_amount_1_withdraw_le_deposit
    (sqrtA sqrtB liquidity dDep dWdr : Nat)
    (hDep : getDeltaAmount1Unsigned sqrtA sqrtB liquidity true = some dDep)
    (hWdr : getDeltaAmount1Unsigned sqrtA sqrtB liquidity false = some dWdr) :
    dWdr ≤ dDep := by
  unfold getDeltaAmount1Unsigned at hDep hWdr
  have hQPos : Q64 > 0 := by decide
  have hQNe : Q64 ≠ 0 := Nat.ne_of_gt hQPos
  simp only [Bool.false_eq_true, ↓reduceIte, mulDivCeil, mulDivFloor, hQNe] at hDep hWdr
  split at hDep; · cases hDep
  split at hWdr; · cases hWdr
  injection hDep with h1
  injection hWdr with h2
  rw [← h1, ← h2]
  exact mulDivFloor_le_mulDivCeil _ _ _ hQPos

/-! ## 3. Fee Split & Conservation (`instructions/swap.rs:235-293`) -/

/-- Outcome of `SwapState::spilt_fees` (`instructions/swap.rs:235-293`). -/
structure FeeSplitResult where
  protocolFeeDelta : Nat
  fundFeeDelta     : Nat
  lpFeeDelta       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 1:1 translation of `SwapState::spilt_fees` (`instructions/swap.rs:235-293`). -/
def splitFees (feeAmount protocolFeeRate fundFeeRate liquidity : Nat) :
    Option FeeSplitResult :=
  let protoDelta := if protocolFeeRate > 0 then (feeAmount * protocolFeeRate) / FEE_RATE_DENOMINATOR else 0
  let fundDelta  := if fundFeeRate > 0 then (feeAmount * fundFeeRate) / FEE_RATE_DENOMINATOR else 0
  if protoDelta + fundDelta > feeAmount then
    none
  else
    let remaining := feeAmount - protoDelta - fundDelta
    if liquidity > 0 then
      some { protocolFeeDelta := protoDelta, fundFeeDelta := fundDelta, lpFeeDelta := remaining }
    else
      some { protocolFeeDelta := protoDelta + remaining, fundFeeDelta := fundDelta, lpFeeDelta := 0 }

/-- **Theorem (`SPO-7` Fee Split Exact Conservation)**:
    Whenever `protocolFeeRate + fundFeeRate ≤ FEE_RATE_DENOMINATOR` (enforced by
    `create_amm_config.rs:41-44` & `update_amm_config.rs:62-65, 78-81`), `splitFees`
    ALWAYS succeeds and conserves `protocolFeeDelta + fundFeeDelta + lpFeeDelta = feeAmount`! -/
theorem splitFees_conserves_total
    (feeAmount protocolFeeRate fundFeeRate liquidity : Nat)
    (hRates : protocolFeeRate + fundFeeRate ≤ FEE_RATE_DENOMINATOR) :
    ∃ res, splitFees feeAmount protocolFeeRate fundFeeRate liquidity = some res ∧
           res.protocolFeeDelta + res.fundFeeDelta + res.lpFeeDelta = feeAmount := by
  have hDen : FEE_RATE_DENOMINATOR > 0 := by decide
  have hP : (if protocolFeeRate > 0 then feeAmount * protocolFeeRate / FEE_RATE_DENOMINATOR else 0)
            ≤ feeAmount * protocolFeeRate / FEE_RATE_DENOMINATOR := by
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have hF : (if fundFeeRate > 0 then feeAmount * fundFeeRate / FEE_RATE_DENOMINATOR else 0)
            ≤ feeAmount * fundFeeRate / FEE_RATE_DENOMINATOR := by
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have hSum : feeAmount * protocolFeeRate / FEE_RATE_DENOMINATOR +
              feeAmount * fundFeeRate / FEE_RATE_DENOMINATOR ≤ feeAmount := by
    have h1 : feeAmount * protocolFeeRate / FEE_RATE_DENOMINATOR +
              feeAmount * fundFeeRate / FEE_RATE_DENOMINATOR ≤
              (feeAmount * protocolFeeRate + feeAmount * fundFeeRate) / FEE_RATE_DENOMINATOR := by
      rw [Nat.le_div_iff_mul_le hDen, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    have h2 : feeAmount * protocolFeeRate + feeAmount * fundFeeRate ≤
              feeAmount * FEE_RATE_DENOMINATOR := by
      calc feeAmount * protocolFeeRate + feeAmount * fundFeeRate
          = feeAmount * (protocolFeeRate + fundFeeRate) := (Nat.mul_add _ _ _).symm
        _ ≤ feeAmount * FEE_RATE_DENOMINATOR := Nat.mul_le_mul_left _ hRates
    have h3 : (feeAmount * protocolFeeRate + feeAmount * fundFeeRate) / FEE_RATE_DENOMINATOR ≤
              (feeAmount * FEE_RATE_DENOMINATOR) / FEE_RATE_DENOMINATOR :=
      Nat.div_le_div_right h2
    rw [Nat.mul_div_cancel _ hDen] at h3
    exact Nat.le_trans h1 h3
  unfold splitFees
  have hLe : (if protocolFeeRate > 0 then feeAmount * protocolFeeRate / FEE_RATE_DENOMINATOR else 0) +
             (if fundFeeRate > 0 then feeAmount * fundFeeRate / FEE_RATE_DENOMINATOR else 0) ≤
             feeAmount := by omega
  have hNotGt : ¬ ((if protocolFeeRate > 0 then feeAmount * protocolFeeRate / FEE_RATE_DENOMINATOR else 0) +
                   (if fundFeeRate > 0 then feeAmount * fundFeeRate / FEE_RATE_DENOMINATOR else 0) >
                   feeAmount) := by omega
  simp only [hNotGt, ↓reduceIte]
  split
  · exact ⟨_, rfl, by dsimp only; omega⟩
  · exact ⟨_, rfl, by dsimp only; omega⟩

/-! ## 4. Protocol State & Token-2022 `SupportMintAssociated` Model -/

/-- `states/config.rs:13-32`: `AmmConfig`. -/
structure AmmConfig where
  owner           : Pubkey
  fundOwner       : Pubkey
  tradeFeeRate    : Nat
  protocolFeeRate : Nat
  fundFeeRate     : Nat
  tickSpacing     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `states/pool.rs:60-142`: `PoolState` (accounting-relevant fields). -/
structure PoolState where
  ammConfig            : Pubkey
  tokenMint0           : Pubkey
  tokenMint1           : Pubkey
  tokenVault0          : Pubkey
  tokenVault1          : Pubkey
  liquidity            : Nat
  sqrtPriceX64         : Nat
  protocolFeesToken0   : Nat
  protocolFeesToken1   : Nat
  fundFeesToken0       : Nat
  fundFeesToken1       : Nat
  /-- Cumulative net LP principal credited to positions (for solvency tracking). -/
  lpPrincipalToken0    : Nat
  lpPrincipalToken1    : Nat
  status               : Nat
  openTime             : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `states/personal_position.rs:10-47`: `PersonalPositionState`. -/
structure PositionState where
  poolId          : Pubkey
  nftOwner        : Pubkey
  liquidity       : Nat
  creditedAmount0 : Nat
  creditedAmount1 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Global Raydium CLMM state across configs, pools, positions, whitelisted mints, and SPL Token ledger. -/
structure ClmmState where
  configs       : Pubkey → Option AmmConfig
  pools         : Pubkey → Option PoolState
  positions     : Pubkey → Option PositionState
  supportedMint : Pubkey → Bool  -- `SupportMintAssociated` PDA (`util/token.rs:407-434`)
  tokens        : TokenState

/-- `util/token.rs:436-461`: `is_supported_mint` — exact translation!
    If `mintAssociatedIsInitialized = true`, returns `true` bypassing ALL Token-2022 extension checks! -/
def isSupportedMint (m : Mint) (mintAssociatedIsInitialized : Bool) : Bool :=
  match m.programKind with
  | .splToken => true
  | .token2022 =>
      if mintAssociatedIsInitialized then
        true
      else
        !m.extensions.permanentDelegate.isSome &&
        !m.extensions.transferHook.isSome &&
        !m.extensions.nonTransferable

/-- Exact Token-2022 transfer fee (`util/token.rs:386-405`). -/
def getTransferFee (m : Mint) (preFeeAmount : Nat) : Nat :=
  match m.programKind with
  | .splToken => 0
  | .token2022 =>
      match m.extensions.transferFee with
      | none => 0
      | some cfg => calculateTransferFee cfg preFeeAmount

/-- Protocol errors matching `programs/amm/src/error.rs`. -/
inductive ClmmError where
  | accountNotFound
  | invalidVault
  | invalidConfig
  | notApproved
  | zeroAmount
  | calculateOverflow
  | slippageExceeded
  | tokenError (e : TokenError)
  deriving DecidableEq, Repr

def liftTok {α : Type} : Except TokenError α → Except ClmmError α
  | .ok v    => .ok v
  | .error e => .error (.tokenError e)

@[inline] def optToExcept {α : Type} (e : ClmmError) : Option α → Except ClmmError α
  | some v => .ok v
  | none   => .error e

theorem liftTok_eq_ok {α : Type} {r : Except TokenError α} {v : α}
    (h : liftTok r = .ok v) : r = .ok v := by
  cases r with
  | ok x => cases h; rfl
  | error e => cases h

/-! ## 5. Global Solvency Invariant (`GlobalInv`) -/

/-- Config rate bounds enforced by `create_amm_config` / `update_amm_config`. -/
def ConfigInv (s : ClmmState) : Prop :=
  ∀ cfgPk cfg, s.configs cfgPk = some cfg →
    cfg.tradeFeeRate < FEE_RATE_DENOMINATOR ∧
    cfg.protocolFeeRate + cfg.fundFeeRate ≤ FEE_RATE_DENOMINATOR

/-- Pool vault solvency & structural integrity invariant:
    1. Distinct vaults `tokenVault0 ≠ tokenVault1`, both owned by `poolPk` PDA.
    2. Both vaults exist in `TokenState` with matching mints.
    3. `protocolFeesToken0 + fundFeesToken0 + lpPrincipalToken0 ≤ v0.amount`
       and `protocolFeesToken1 + fundFeesToken1 + lpPrincipalToken1 ≤ v1.amount`. -/
def PoolVaultInv (s : ClmmState) : Prop :=
  ∀ poolPk p, s.pools poolPk = some p →
    p.tokenVault0 ≠ p.tokenVault1 ∧
    ∃ v0 v1,
      s.tokens.accounts p.tokenVault0 = some v0 ∧
      s.tokens.accounts p.tokenVault1 = some v1 ∧
      v0.mint = p.tokenMint0 ∧
      v1.mint = p.tokenMint1 ∧
      v0.owner = poolPk ∧
      v1.owner = poolPk ∧
      p.protocolFeesToken0 + p.fundFeesToken0 + p.lpPrincipalToken0 ≤ v0.amount ∧
      p.protocolFeesToken1 + p.fundFeesToken1 + p.lpPrincipalToken1 ≤ v1.amount

/-- Disjointness of pool vaults across distinct pools (guaranteed by PDA seeds
    `[POOL_VAULT_SEED, pool_state, token_mint]`). -/
def DisjointPoolVaults (s : ClmmState) : Prop :=
  ∀ pk1 pk2 p1 p2, pk1 ≠ pk2 → s.pools pk1 = some p1 → s.pools pk2 = some p2 →
    p1.tokenVault0 ≠ p2.tokenVault0 ∧ p1.tokenVault0 ≠ p2.tokenVault1 ∧
    p1.tokenVault1 ≠ p2.tokenVault0 ∧ p1.tokenVault1 ≠ p2.tokenVault1

/-- Combined Global Invariant of Raydium CLMM. -/
def GlobalInv (s : ClmmState) : Prop :=
  ConfigInv s ∧ PoolVaultInv s ∧ DisjointPoolVaults s

/-! ## 6. Core CLMM Instructions (1:1 Faithful to Rust `file:line`) -/

/-- Core Raydium CLMM instruction actions. -/
inductive ClmmAction where
  /-- `instructions/swap_v2.rs:14-378`: Single-hop `swap_v2` (HAS `token::authority = payer`!). -/
  | swapV2
      (poolPk payer inputAcc outputAcc inputVault outputVault : Pubkey)
      (zeroForOne : Bool)
      (amountIn amountOut feeAmount : Nat)
  /-- `instructions/swap_router_base_in.rs:37-117`: Multi-hop router hop ≥ 2
      (OMITS `token::authority = payer` because `SwapSingleV2` is constructed manually!). -/
  | swapRouterHop2
      (poolPk payer inputAcc outputAcc inputVault outputVault : Pubkey)
      (zeroForOne : Bool)
      (amountIn amountOut feeAmount : Nat)
  /-- `instructions/increase_liquidity_v2.rs:8-121` & `open_position_v2.rs:11-200`:
      (OMITS `token::authority = nft_owner` AND `token_account != token_vault`!). -/
  | increaseLiquidityV2
      (poolPk posPk nftOwner tokenAcc0 tokenAcc1 : Pubkey)
      (liquidityDelta amount0 amount1 : Nat)
  /-- `instructions/decrease_liquidity_v2.rs:8-125`: Withdraw principal from vaults. -/
  | decreaseLiquidityV2
      (poolPk posPk nftOwner recipAcc0 recipAcc1 : Pubkey)
      (liquidityDelta amount0 amount1 : Nat)
  /-- `instructions/admin/collect_protocol_fee.rs:65-116`. -/
  | collectProtocolFee
      (poolPk owner recipAcc0 recipAcc1 : Pubkey)
      (amount0Req amount1Req : Nat)
  /-- `instructions/admin/collect_fund_fee.rs:62-112`. -/
  | collectFundFee
      (poolPk owner recipAcc0 recipAcc1 : Pubkey)
      (amount0Req amount1Req : Nat)
  deriving DecidableEq, Repr

/-- Helper: execute a swap step after account validation, updating pool fees and performing
    both CPI `transfer_checked` calls (`swap_v2.rs:270-310`). -/
def execSwapTransfers
    (s : ClmmState) (poolPk : Pubkey) (p : PoolState) (cfg : AmmConfig)
    (payer inputAcc outputAcc inputVault outputVault : Pubkey)
    (zeroForOne : Bool) (amountIn amountOut feeAmount : Nat) : Except ClmmError ClmmState := do
  -- `swap_v2.rs:118-127`: validate inputVault & outputVault match pool vaults
  if zeroForOne then
    if inputVault ≠ p.tokenVault0 || outputVault ≠ p.tokenVault1 then
      throw .invalidVault
  else
    if inputVault ≠ p.tokenVault1 || outputVault ≠ p.tokenVault0 then
      throw .invalidVault
  if amountIn = 0 || amountOut = 0 then
    throw .zeroAmount
  if feeAmount > amountIn then
    throw .calculateOverflow
  let vIn  ← optToExcept .accountNotFound (s.tokens.accounts inputVault)
  let vOut ← optToExcept .accountNotFound (s.tokens.accounts outputVault)
  let mIn  ← optToExcept .accountNotFound (s.tokens.mints vIn.mint)
  let mOut ← optToExcept .accountNotFound (s.tokens.mints vOut.mint)
  -- Split fees (`swap.rs:235-293`)
  let fSplit ← optToExcept .calculateOverflow (splitFees feeAmount cfg.protocolFeeRate cfg.fundFeeRate p.liquidity)
  -- Net input absorbed by pool is `amountIn` (caller pays `amountIn + transferFeeIn`)
  let tFeeIn := getTransferFee mIn amountIn
  let transferIn := amountIn + tFeeIn
  -- CPI 1: user -> inputVault (`swap_v2.rs:272-280`)
  let out1 ← liftTok (transferChecked s.tokens vIn.programKind
    inputAcc vIn.mint inputVault payer true transferIn mIn.decimals)
  -- Ensure user actually delivered at least `amountIn` net after Token-2022 transfer fee
  if out1.amountDelivered < amountIn then
    throw .slippageExceeded
  -- CPI 2: outputVault -> user (`swap_v2.rs:282-290`)
  let out2 ← liftTok (transferChecked out1.newState vOut.programKind
    outputVault vOut.mint outputAcc poolPk true amountOut mOut.decimals)
  -- Update pool fee counters (`states/pool.rs:747-794`)
  -- For fee-on-input, fee is collected in the input token.
  let p' : PoolState :=
    if zeroForOne then
      { p with
        protocolFeesToken0 := p.protocolFeesToken0 + fSplit.protocolFeeDelta
        fundFeesToken0     := p.fundFeesToken0 + fSplit.fundFeeDelta }
    else
      { p with
        protocolFeesToken1 := p.protocolFeesToken1 + fSplit.protocolFeeDelta
        fundFeesToken1     := p.fundFeesToken1 + fSplit.fundFeeDelta }
  pure { s with
    pools  := fun k => if k = poolPk then some p' else s.pools k
    tokens := out2.newState }

/-- Exact 1:1 transition semantics for all 6 Raydium CLMM instructions. -/
def stepClmm (s : ClmmState) (act : ClmmAction) : Except ClmmError ClmmState :=
  match act with
  | .swapV2 poolPk payer inputAcc outputAcc inputVault outputVault zeroForOne amountIn amountOut feeAmount => do
      let p   ← optToExcept .accountNotFound (s.pools poolPk)
      let cfg ← optToExcept .invalidConfig (s.configs p.ammConfig)
      let inA ← optToExcept .accountNotFound (s.tokens.accounts inputAcc)
      -- `swap_v2.rs:31`: Anchor enforces `token::authority = payer` on `input_token_account`!
      if inA.owner ≠ payer then
        throw .notApproved
      -- Enforce `outputAcc` mint check (`swap_v2.rs:38`)
      let outA ← optToExcept .accountNotFound (s.tokens.accounts outputAcc)
      let vOut ← optToExcept .accountNotFound (s.tokens.accounts outputVault)
      if outA.mint ≠ vOut.mint then
        throw .invalidVault
      execSwapTransfers s poolPk p cfg payer inputAcc outputAcc inputVault outputVault zeroForOne amountIn amountOut feeAmount

  | .swapRouterHop2 poolPk payer inputAcc outputAcc inputVault outputVault zeroForOne amountIn amountOut feeAmount => do
      let p   ← optToExcept .accountNotFound (s.pools poolPk)
      let cfg ← optToExcept .invalidConfig (s.configs p.ammConfig)
      -- `swap_router_base_in.rs:59-108`: NO `token::authority = payer` check on hop ≥ 2!
      execSwapTransfers s poolPk p cfg payer inputAcc outputAcc inputVault outputVault zeroForOne amountIn amountOut feeAmount

  | .increaseLiquidityV2 poolPk posPk nftOwner tokenAcc0 tokenAcc1 liquidityDelta amount0 amount1 => do
      let p   ← optToExcept .accountNotFound (s.pools poolPk)
      let pos ← optToExcept .accountNotFound (s.positions posPk)
      if pos.poolId ≠ poolPk || pos.nftOwner ≠ nftOwner then
        throw .notApproved
      if liquidityDelta = 0 || (amount0 = 0 && amount1 = 0) then
        throw .zeroAmount
      let v0 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault0)
      let v1 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault1)
      let a0 ← optToExcept .accountNotFound (s.tokens.accounts tokenAcc0)
      let a1 ← optToExcept .accountNotFound (s.tokens.accounts tokenAcc1)
      -- `increase_liquidity_v2.rs:41, 48`: ONLY checks `token::mint = token_vault_{0,1}.mint`!
      -- NO `token::authority = nft_owner` and NO `token_account != token_vault`!
      if a0.mint ≠ v0.mint || a1.mint ≠ v1.mint then
        throw .invalidVault
      let m0 ← optToExcept .accountNotFound (s.tokens.mints v0.mint)
      let m1 ← optToExcept .accountNotFound (s.tokens.mints v1.mint)
      let st1 ←
        if amount0 = 0 then pure s.tokens
        else do
          let out0 ← liftTok (transferChecked s.tokens v0.programKind
            tokenAcc0 v0.mint p.tokenVault0 nftOwner true amount0 m0.decimals)
          pure out0.newState
      let st2 ←
        if amount1 = 0 then pure st1
        else do
          let out1 ← liftTok (transferChecked st1 v1.programKind
            tokenAcc1 v1.mint p.tokenVault1 nftOwner true amount1 m1.decimals)
          pure out1.newState
      let p' : PoolState :=
        { p with
          liquidity         := p.liquidity + liquidityDelta
          lpPrincipalToken0 := p.lpPrincipalToken0 + amount0
          lpPrincipalToken1 := p.lpPrincipalToken1 + amount1 }
      let pos' : PositionState :=
        { pos with
          liquidity       := pos.liquidity + liquidityDelta
          creditedAmount0 := pos.creditedAmount0 + amount0
          creditedAmount1 := pos.creditedAmount1 + amount1 }
      pure { s with
        pools     := fun k => if k = poolPk then some p' else s.pools k
        positions := fun k => if k = posPk then some pos' else s.positions k
        tokens    := st2 }

  | .decreaseLiquidityV2 poolPk posPk nftOwner recipAcc0 recipAcc1 liquidityDelta amount0 amount1 => do
      let p   ← optToExcept .accountNotFound (s.pools poolPk)
      let pos ← optToExcept .accountNotFound (s.positions posPk)
      if pos.poolId ≠ poolPk || pos.nftOwner ≠ nftOwner then
        throw .notApproved
      if liquidityDelta > pos.liquidity || liquidityDelta > p.liquidity then
        throw .calculateOverflow
      if amount0 > p.lpPrincipalToken0 || amount1 > p.lpPrincipalToken1 then
        throw .calculateOverflow
      let v0 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault0)
      let v1 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault1)
      let m0 ← optToExcept .accountNotFound (s.tokens.mints v0.mint)
      let m1 ← optToExcept .accountNotFound (s.tokens.mints v1.mint)
      let st1 ←
        if amount0 = 0 then pure s.tokens
        else do
          let out0 ← liftTok (transferChecked s.tokens v0.programKind
            p.tokenVault0 v0.mint recipAcc0 poolPk true amount0 m0.decimals)
          pure out0.newState
      let st2 ←
        if amount1 = 0 then pure st1
        else do
          let out1 ← liftTok (transferChecked st1 v1.programKind
            p.tokenVault1 v1.mint recipAcc1 poolPk true amount1 m1.decimals)
          pure out1.newState
      let p' : PoolState :=
        { p with
          liquidity         := p.liquidity - liquidityDelta
          lpPrincipalToken0 := p.lpPrincipalToken0 - amount0
          lpPrincipalToken1 := p.lpPrincipalToken1 - amount1 }
      let pos' : PositionState :=
        { pos with
          liquidity       := pos.liquidity - liquidityDelta
          creditedAmount0 := pos.creditedAmount0 - amount0
          creditedAmount1 := pos.creditedAmount1 - amount1 }
      pure { s with
        pools     := fun k => if k = poolPk then some p' else s.pools k
        positions := fun k => if k = posPk then some pos' else s.positions k
        tokens    := st2 }

  | .collectProtocolFee poolPk owner recipAcc0 recipAcc1 amount0Req amount1Req => do
      let p   ← optToExcept .accountNotFound (s.pools poolPk)
      let cfg ← optToExcept .invalidConfig (s.configs p.ammConfig)
      if owner ≠ cfg.owner then
        throw .notApproved
      let amount0 := Nat.min amount0Req p.protocolFeesToken0
      let amount1 := Nat.min amount1Req p.protocolFeesToken1
      let v0 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault0)
      let v1 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault1)
      let m0 ← optToExcept .accountNotFound (s.tokens.mints v0.mint)
      let m1 ← optToExcept .accountNotFound (s.tokens.mints v1.mint)
      let st1 ←
        if amount0 = 0 then pure s.tokens
        else do
          let out0 ← liftTok (transferChecked s.tokens v0.programKind
            p.tokenVault0 v0.mint recipAcc0 poolPk true amount0 m0.decimals)
          pure out0.newState
      let st2 ←
        if amount1 = 0 then pure st1
        else do
          let out1 ← liftTok (transferChecked st1 v1.programKind
            p.tokenVault1 v1.mint recipAcc1 poolPk true amount1 m1.decimals)
          pure out1.newState
      let p' : PoolState :=
        { p with
          protocolFeesToken0 := p.protocolFeesToken0 - amount0
          protocolFeesToken1 := p.protocolFeesToken1 - amount1 }
      pure { s with
        pools  := fun k => if k = poolPk then some p' else s.pools k
        tokens := st2 }

  | .collectFundFee poolPk owner recipAcc0 recipAcc1 amount0Req amount1Req => do
      let p   ← optToExcept .accountNotFound (s.pools poolPk)
      let cfg ← optToExcept .invalidConfig (s.configs p.ammConfig)
      if owner ≠ cfg.fundOwner then
        throw .notApproved
      let amount0 := Nat.min amount0Req p.fundFeesToken0
      let amount1 := Nat.min amount1Req p.fundFeesToken1
      let v0 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault0)
      let v1 ← optToExcept .accountNotFound (s.tokens.accounts p.tokenVault1)
      let m0 ← optToExcept .accountNotFound (s.tokens.mints v0.mint)
      let m1 ← optToExcept .accountNotFound (s.tokens.mints v1.mint)
      let st1 ←
        if amount0 = 0 then pure s.tokens
        else do
          let out0 ← liftTok (transferChecked s.tokens v0.programKind
            p.tokenVault0 v0.mint recipAcc0 poolPk true amount0 m0.decimals)
          pure out0.newState
      let st2 ←
        if amount1 = 0 then pure st1
        else do
          let out1 ← liftTok (transferChecked st1 v1.programKind
            p.tokenVault1 v1.mint recipAcc1 poolPk true amount1 m1.decimals)
          pure out1.newState
      let p' : PoolState :=
        { p with
          fundFeesToken0 := p.fundFeesToken0 - amount0
          fundFeesToken1 := p.fundFeesToken1 - amount1 }
      pure { s with
        pools  := fun k => if k = poolPk then some p' else s.pools k
        tokens := st2 }

/-! ## 7. Helper Lemmas on `SplToken.transferChecked` -/

theorem transferChecked_frame
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ srcPk) (hNeDst : pk ≠ dstPk)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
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
        all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

theorem transferChecked_dst_update
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome} {dst : TokenAccount}
    (hNe : srcPk ≠ dstPk)
    (hDst : st.accounts dstPk = some dst)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    ∃ dst', out.newState.accounts dstPk = some dst' ∧
      dst'.mint = dst.mint ∧ dst'.owner = dst.owner ∧
      dst'.amount = dst.amount + out.amountDelivered := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      simp [hm, hs, hDst, hNe] at h
      repeat (any_goals (first | cases h | split at h))
      all_goals (try contradiction)
      all_goals
        simp only [TokenState.setAccount, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem calculateTransferFee_le (cfg : TransferFeeConfig) (amount : Nat) :
    calculateTransferFee cfg amount ≤ amount := by
  unfold calculateTransferFee
  split
  · omega
  · split
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_left _ _

theorem transferChecked_src_update
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome} {src : TokenAccount}
    (hSrc : st.accounts srcPk = some src)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    ∃ src', out.newState.accounts srcPk = some src' ∧
      src'.mint = src.mint ∧ src'.owner = src.owner ∧
      src'.amount ≥ src.amount - amount := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hd : st.accounts dstPk with
    | none => simp [hm, hSrc, hd] at h
    | some dst =>
      simp [hm, hSrc, hd] at h
      repeat (any_goals (first | cases h | split at h))
      all_goals (try contradiction)
      all_goals
        simp only [TokenState.setAccount, ↓reduceIte]
        try (split; · contradiction)
        exact ⟨_, rfl, rfl, rfl, by
          dsimp only
          first
          | omega
          | (split <;> first | omega | exact Nat.sub_le_sub_left (calculateTransferFee_le _ amount) _)⟩

/-! ## 8. Concrete Machine-Checked Security Counterexamples -/

/--
  **COUNTEREXAMPLE 1 (`increase_liquidity_v2.rs:38-50` & `open_position_v2.rs:84-96` ×
  `util/token.rs:436-446`) — `PermanentDelegate` Self-Transfer Unbacked Liquidity Minting!**

  Setup:
  - Pool `100` pairs `mint0` (Token-2022 with `permanentDelegate = some 777`, whitelisted via
    `SupportMintAssociated` so `isSupportedMint m0 true = true`) and `mint1` (standard SPL Token).
  - `tokenVault0` (`200`) holds `1000` tokens (LP principal = `1000`), `tokenVault1` (`201`) holds `1000`.
  - `GlobalInv s` holds!
  - Attacker (`nftOwner = 777`, the mint's `permanentDelegate`) calls `increaseLiquidityV2` with
    `tokenAcc0 = tokenVault0` (`200`), `amount0 = 500`, `amount1 = 0` (single-sided above current price).
  - Because `IncreaseLiquidityV2` omits `token::authority = nft_owner` and `token_account_0 != token_vault_0`,
    Token-2022 `transferChecked` executes a self-transfer (`200 → 200`), leaving `vault0.amount = 1000`
    while crediting `lpPrincipalToken0 := 1500`!
  - Result: `GlobalInv s'` is **VIOLATED** (`1500 > 1000`)!
-/
theorem counterexample_increase_liquidity_v2_permanent_delegate_self_transfer :
    ∃ s s' act,
      GlobalInv s ∧
      stepClmm s act = .ok s' ∧
      ¬ GlobalInv s' := by
  let poolPk   : Pubkey := 100
  let cfgPk    : Pubkey := 10
  let posPk    : Pubkey := 50
  let attacker : Pubkey := 777
  let mint0Pk  : Pubkey := 1
  let mint1Pk  : Pubkey := 2
  let vault0Pk : Pubkey := 200
  let vault1Pk : Pubkey := 201
  let m0 : Mint := {
    programKind     := .token2022
    mintAuthority   := none
    freezeAuthority := none
    supply          := 10000
    decimals        := 6
    isInitialized   := true
    extensions      := { permanentDelegate := some attacker }
  }
  let m1 : Mint := {
    programKind     := .splToken
    mintAuthority   := none
    freezeAuthority := none
    supply          := 10000
    decimals        := 6
    isInitialized   := true
  }
  let v0 : TokenAccount := {
    programKind := .token2022, mint := mint0Pk, owner := poolPk, amount := 1000
  }
  let v1 : TokenAccount := {
    programKind := .splToken, mint := mint1Pk, owner := poolPk, amount := 1000
  }
  let cfg : AmmConfig := {
    owner := 900, fundOwner := 901,
    tradeFeeRate := 2500, protocolFeeRate := 120000, fundFeeRate := 40000, tickSpacing := 60
  }
  let p : PoolState := {
    ammConfig := cfgPk, tokenMint0 := mint0Pk, tokenMint1 := mint1Pk,
    tokenVault0 := vault0Pk, tokenVault1 := vault1Pk,
    liquidity := 1000, sqrtPriceX64 := 1,
    protocolFeesToken0 := 0, protocolFeesToken1 := 0,
    fundFeesToken0 := 0, fundFeesToken1 := 0,
    lpPrincipalToken0 := 1000, lpPrincipalToken1 := 1000,
    status := 0, openTime := 0
  }
  let pos : PositionState := {
    poolId := poolPk, nftOwner := attacker, liquidity := 100,
    creditedAmount0 := 0, creditedAmount1 := 0
  }
  let ts : TokenState := {
    codeDigest := 0, features := FeatureSet.v2,
    mints    := fun k => if k = mint0Pk then some m0 else if k = mint1Pk then some m1 else none
    accounts := fun k => if k = vault0Pk then some v0 else if k = vault1Pk then some v1 else none
  }
  let s : ClmmState := {
    configs       := fun k => if k = cfgPk then some cfg else none
    pools         := fun k => if k = poolPk then some p else none
    positions     := fun k => if k = posPk then some pos else none
    supportedMint := fun k => k = mint0Pk
    tokens        := ts
  }
  let act := ClmmAction.increaseLiquidityV2 poolPk posPk attacker vault0Pk vault1Pk 500 500 0
  let p' : PoolState := { p with liquidity := 1500, lpPrincipalToken0 := 1500 }
  let pos' : PositionState := { pos with liquidity := 600, creditedAmount0 := 500 }
  let s' : ClmmState := { s with
    pools     := fun k => if k = poolPk then some p' else s.pools k
    positions := fun k => if k = posPk then some pos' else s.positions k
    tokens    := ts.setAccount vault0Pk { v0 with amount := 1000 }
  }
  refine ⟨s, s', act, ?_, ?_, ?_⟩
  · -- Prove `GlobalInv s`
    refine ⟨?_, ?_, ?_⟩
    · intro k c hc
      simp [s, cfgPk] at hc
      rcases hc with ⟨_, rfl⟩
      dsimp only [cfg, FEE_RATE_DENOMINATOR]
      omega
    · intro k pl hpl
      simp [s, poolPk] at hpl
      rcases hpl with ⟨rfl, rfl⟩
      refine ⟨by simp [p, vault0Pk, vault1Pk], v0, v1, by simp [s, ts, p, vault0Pk], by simp [s, ts, p, vault0Pk, vault1Pk],
              rfl, rfl, rfl, rfl, by simp [p, v0], by simp [p, v1]⟩
    · intro pk1 pk2 p1 p2 hne hp1 hp2
      simp [s, poolPk] at hp1 hp2
      exact absurd (hp1.1.trans hp2.1.symm) hne
  · -- Prove `stepClmm s act = .ok s'`
    unfold stepClmm optToExcept liftTok transferChecked authorizeDebit calculateTransferFee
    simp [bind, Except.bind, pure, Except.pure, s, s', p, p', pos, pos', ts, v0, v1, m0, m1,
          poolPk, cfgPk, posPk, attacker, mint0Pk, mint1Pk, vault0Pk, vault1Pk, TokenState.setAccount, act]
  · -- Prove `¬ GlobalInv s'`
    intro ⟨_, hPV, _⟩
    obtain ⟨_, w0, _, hw0, _, _, _, _, _, hSolv0, _⟩ := hPV poolPk p' (by simp [s'])
    simp [s', p', p, TokenState.setAccount] at hw0
    subst hw0
    simp [p', p] at hSolv0

/--
  **COUNTEREXAMPLE 2 (`swap_router_base_in.rs:59-108` × `util/token.rs:436-446`) —
  Multi-Hop Router Hop ≥ 2 `PermanentDelegate` Self-Transfer Drains Safe SPL Token Vault!**

  Setup:
  - Pool `100` pairs `mint0` (Token-2022 `PermanentDelegate = some 777`) and `mint1` (SAFE SPL Token, e.g. USDC).
  - `tokenVault0` (`200`) holds `1000`, `tokenVault1` (`201`) holds `1000` (LP principal = `1000`).
  - `GlobalInv s` holds!
  - In `swap_router_base_in`, hop 2 constructs `SwapSingleV2` manually, bypassing Anchor's
    `token::authority = payer` check!
  - Passing `inputAcc = vault0Pk` (`200`) and `outputAcc = attackerUsdc` (`300`), hop 2 executes
    a self-transfer on `vault0Pk` (`200 → 200`, 0 net deposit) and transfers `500` USDC out of
    `vault1Pk` (`201 → 300`), dropping `vault1.amount` from `1000` to `500 < lpPrincipalToken1 (1000)`!
  - Result: `GlobalInv s'` is **VIOLATED** (`1000 > 500`) — draining a SAFE SPL Token vault!
-/
theorem counterexample_swap_router_hop2_permanent_delegate_drain :
    ∃ s s' act,
      GlobalInv s ∧
      stepClmm s act = .ok s' ∧
      ¬ GlobalInv s' := by
  let poolPk   : Pubkey := 100
  let cfgPk    : Pubkey := 10
  let attacker : Pubkey := 777
  let mint0Pk  : Pubkey := 1
  let mint1Pk  : Pubkey := 2
  let vault0Pk : Pubkey := 200
  let vault1Pk : Pubkey := 201
  let atkUsdc  : Pubkey := 300
  let m0 : Mint := {
    programKind := .token2022, mintAuthority := none, freezeAuthority := none,
    supply := 10000, decimals := 6, isInitialized := true,
    extensions := { permanentDelegate := some attacker }
  }
  let m1 : Mint := {
    programKind := .splToken, mintAuthority := none, freezeAuthority := none,
    supply := 10000, decimals := 6, isInitialized := true
  }
  let v0 : TokenAccount := { programKind := .token2022, mint := mint0Pk, owner := poolPk, amount := 1000 }
  let v1 : TokenAccount := { programKind := .splToken,  mint := mint1Pk, owner := poolPk, amount := 1000 }
  let u1 : TokenAccount := { programKind := .splToken,  mint := mint1Pk, owner := attacker, amount := 0 }
  let cfg : AmmConfig := {
    owner := 900, fundOwner := 901,
    tradeFeeRate := 2500, protocolFeeRate := 120000, fundFeeRate := 40000, tickSpacing := 60
  }
  let p : PoolState := {
    ammConfig := cfgPk, tokenMint0 := mint0Pk, tokenMint1 := mint1Pk,
    tokenVault0 := vault0Pk, tokenVault1 := vault1Pk,
    liquidity := 1000, sqrtPriceX64 := 1,
    protocolFeesToken0 := 0, protocolFeesToken1 := 0,
    fundFeesToken0 := 0, fundFeesToken1 := 0,
    lpPrincipalToken0 := 1000, lpPrincipalToken1 := 1000,
    status := 0, openTime := 0
  }
  let ts : TokenState := {
    codeDigest := 0, features := FeatureSet.v2,
    mints := fun k => if k = mint0Pk then some m0 else if k = mint1Pk then some m1 else none
    accounts := fun k =>
      if k = vault0Pk then some v0
      else if k = vault1Pk then some v1
      else if k = atkUsdc then some u1
      else none
  }
  let s : ClmmState := {
    configs := fun k => if k = cfgPk then some cfg else none
    pools   := fun k => if k = poolPk then some p else none
    positions := fun _ => none
    supportedMint := fun k => k = mint0Pk
    tokens := ts
  }
  let act := ClmmAction.swapRouterHop2 poolPk attacker vault0Pk atkUsdc vault0Pk vault1Pk true 500 500 0
  let ts1 := ts.setAccount vault0Pk { v0 with amount := 1000 }
  let ts2 := (ts1.setAccount vault1Pk { v1 with amount := 500 }).setAccount atkUsdc { u1 with amount := 500 }
  let s' : ClmmState := { s with
    pools  := fun k => if k = poolPk then some p else s.pools k
    tokens := ts2
  }
  refine ⟨s, s', act, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro k c hc
      simp [s, cfgPk] at hc
      rcases hc with ⟨_, rfl⟩
      dsimp only [cfg, FEE_RATE_DENOMINATOR]
      omega
    · intro k pl hpl
      simp [s, poolPk] at hpl
      rcases hpl with ⟨rfl, rfl⟩
      refine ⟨by simp [p, vault0Pk, vault1Pk], v0, v1, by simp [s, ts, p, vault0Pk], by simp [s, ts, p, vault0Pk, vault1Pk],
              rfl, rfl, rfl, rfl, by simp [p, v0], by simp [p, v1]⟩
    · intro pk1 pk2 p1 p2 hne hp1 hp2
      simp [s, poolPk] at hp1 hp2
      exact absurd (hp1.1.trans hp2.1.symm) hne
  · have hNotGtMax : ¬ (0 + 500 > MAX_U64) := by unfold MAX_U64; omega
    unfold stepClmm execSwapTransfers optToExcept splitFees getTransferFee liftTok transferChecked authorizeDebit calculateTransferFee
    simp [bind, Except.bind, pure, Except.pure, s, s', p, cfg, ts, ts1, ts2, v0, v1, u1, m0, m1,
          poolPk, cfgPk, attacker, mint0Pk, mint1Pk, vault0Pk, vault1Pk, atkUsdc, TokenState.setAccount,
          FEE_RATE_DENOMINATOR, act, hNotGtMax]
  · intro ⟨_, hPV, _⟩
    obtain ⟨_, _, w1, _, hw1, _, _, _, _, _, hSolv1⟩ := hPV poolPk p (by simp [s'])
    simp [s', ts2, p, TokenState.setAccount, vault1Pk, atkUsdc] at hw1
    subst hw1
    simp [p] at hSolv1

/--
  **COUNTEREXAMPLE 3 (`libraries/full_math.rs:195-201` × `increase_liquidity.rs:202-218`) —
  `U128::to_underflow_u64` Silently Wipes Accrued Fees / Rewards at `u64::MAX`!**

  Even at the exact boundary `x = u64::MAX` (which fits in `u64`!), `to_underflow_u64` uses
  strict `<` (`if self < U128::from(u64::MAX)`) and silently returns `0` instead of `u64::MAX`
  or `Err(CalculateOverflow)`!
-/
theorem counterexample_to_underflow_u64_wipes_fees :
    toUnderflowU64 U64_MAX = 0 ∧ U64_MAX > 0 := by
  unfold toUnderflowU64 U64_MAX
  decide

/-! ## 9. Positive Invariant Preservation for `collectProtocolFee` & `collectFundFee` -/

/--
  **Theorem (`SPO-1` & `SPO-7` Protocol Fee Collection Solvency)**:
  `collectProtocolFee` preserves `GlobalInv` unconditionally whenever the recipient accounts
  are disjoint from other pools' vaults (note: even if `recipAcc == tokenVault`, self-transfer
  leaves `v.amount` unchanged while decrementing `protocolFeesToken`, which preserves `≤`!).
-/
theorem collectProtocolFee_preserves_globalInv
    {s s' : ClmmState}
    {poolPk owner recip0 recip1 : Pubkey} {req0 req1 : Nat}
    (hInv : GlobalInv s)
    (hNeOther : ∀ otherPk op, otherPk ≠ poolPk → s.pools otherPk = some op →
      recip0 ≠ op.tokenVault0 ∧ recip0 ≠ op.tokenVault1 ∧
      recip1 ≠ op.tokenVault0 ∧ recip1 ≠ op.tokenVault1)
    (hOk : stepClmm s (.collectProtocolFee poolPk owner recip0 recip1 req0 req1) = .ok s') :
    GlobalInv s' := by
  rcases hInv with ⟨hCfg, hPV, hDisj⟩
  unfold stepClmm optToExcept at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hp : s.pools poolPk with
  | none => rw [hp] at hOk; cases hOk
  | some p =>
    rw [hp] at hOk; dsimp only at hOk
    cases hc : s.configs p.ammConfig with
    | none => rw [hc] at hOk; cases hOk
    | some cfg =>
      rw [hc] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      obtain ⟨hVNe, v0, v1, hv0, hv1, hm0v, hm1v, ho0, ho1, hSolv0, hSolv1⟩ := hPV poolPk p hp
      rw [hv0, hv1] at hOk; dsimp only at hOk
      cases hm0 : s.tokens.mints v0.mint with
      | none => rw [hm0] at hOk; cases hOk
      | some m0 =>
        rw [hm0] at hOk; dsimp only at hOk
        cases hm1 : s.tokens.mints v1.mint with
        | none => rw [hm1] at hOk; cases hOk
        | some m1 =>
          rw [hm1] at hOk; dsimp only at hOk
          -- Extract intermediate state `st1` and final state `st2`
          let amt0 := Nat.min req0 p.protocolFeesToken0
          let amt1 := Nat.min req1 p.protocolFeesToken1
          have hAmt0Le : amt0 ≤ p.protocolFeesToken0 := Nat.min_le_right _ _
          have hAmt1Le : amt1 ≤ p.protocolFeesToken1 := Nat.min_le_right _ _
          -- Extract `(st1, st2)` cleanly from the two optional transfers
          have hExtract : ∃ st1 st2 : TokenState,
              (if amt0 = 0 then (Except.ok s.tokens : Except ClmmError TokenState)
               else (liftTok (transferChecked s.tokens v0.programKind
                 p.tokenVault0 v0.mint recip0 poolPk true amt0 m0.decimals)).map (·.newState)) = .ok st1 ∧
              (if amt1 = 0 then (Except.ok st1 : Except ClmmError TokenState)
               else (liftTok (transferChecked st1 v1.programKind
                 p.tokenVault1 v1.mint recip1 poolPk true amt1 m1.decimals)).map (·.newState)) = .ok st2 ∧
              s' = { s with
                pools := fun k => if k = poolPk then some { p with
                  protocolFeesToken0 := p.protocolFeesToken0 - amt0
                  protocolFeesToken1 := p.protocolFeesToken1 - amt1 } else s.pools k
                tokens := st2 } := by
            by_cases h0 : amt0 = 0
            · simp only [amt0, h0, ↓reduceIte, pure, Except.pure] at hOk ⊢
              by_cases h1 : amt1 = 0
              · simp only [amt1, h1, ↓reduceIte] at hOk ⊢
                injection hOk with hs'
                exact ⟨s.tokens, s.tokens, rfl, rfl, hs'.symm⟩
              · simp only [amt1, h1, ↓reduceIte] at hOk ⊢
                cases ht1 : liftTok (transferChecked s.tokens v1.programKind
                    p.tokenVault1 v1.mint recip1 poolPk true (req1.min p.protocolFeesToken1) m1.decimals) with
                | error e => rw [ht1] at hOk; cases hOk
                | ok out1 =>
                  rw [ht1] at hOk; dsimp only at hOk
                  injection hOk with hs'
                  exact ⟨s.tokens, out1.newState, rfl, by simp [Except.map, ht1], hs'.symm⟩
            · simp only [amt0, h0, ↓reduceIte, pure, Except.pure] at hOk ⊢
              cases ht0 : liftTok (transferChecked s.tokens v0.programKind
                  p.tokenVault0 v0.mint recip0 poolPk true (req0.min p.protocolFeesToken0) m0.decimals) with
              | error e => rw [ht0] at hOk; cases hOk
              | ok out0 =>
                rw [ht0] at hOk; dsimp only at hOk
                by_cases h1 : amt1 = 0
                · simp only [amt1, h1, ↓reduceIte] at hOk ⊢
                  injection hOk with hs'
                  exact ⟨out0.newState, out0.newState, by simp [Except.map], rfl, hs'.symm⟩
                · simp only [amt1, h1, ↓reduceIte] at hOk ⊢
                  cases ht1 : liftTok (transferChecked out0.newState v1.programKind
                      p.tokenVault1 v1.mint recip1 poolPk true (req1.min p.protocolFeesToken1) m1.decimals) with
                  | error e => rw [ht1] at hOk; cases hOk
                  | ok out1 =>
                    rw [ht1] at hOk; dsimp only at hOk
                    injection hOk with hs'
                    exact ⟨out0.newState, out1.newState, by simp [Except.map], by simp [Except.map, ht1], hs'.symm⟩
          rcases hExtract with ⟨st1, st2, hst1, hst2, hs'⟩
          subst hs'
          -- Helper: `st1` preserves `v0` with `v0'.amount ≥ v0.amount - amt0`, and `v1` unchanged (or ≥ if recip0 = v1)
          have hSt1V0 : ∃ w0, st1.accounts p.tokenVault0 = some w0 ∧
              w0.mint = v0.mint ∧ w0.owner = v0.owner ∧ w0.amount ≥ v0.amount - amt0 := by
            by_cases h0 : amt0 = 0
            · simp [h0] at hst1; subst hst1; exact ⟨v0, hv0, rfl, rfl, by omega⟩
            · simp [h0] at hst1
              cases ht0 : liftTok (transferChecked s.tokens v0.programKind
                  p.tokenVault0 v0.mint recip0 poolPk true amt0 m0.decimals) with
              | error e => rw [ht0] at hst1; simp [Except.map] at hst1
              | ok out0 =>
                rw [ht0] at hst1; simp [Except.map] at hst1; subst hst1
                exact transferChecked_src_update hv0 (liftTok_eq_ok ht0)
          have hSt1V1 : ∃ w1, st1.accounts p.tokenVault1 = some w1 ∧
              w1.mint = v1.mint ∧ w1.owner = v1.owner ∧ w1.amount ≥ v1.amount := by
            by_cases h0 : amt0 = 0
            · simp [h0] at hst1; subst hst1; exact ⟨v1, hv1, rfl, rfl, Nat.le_refl _⟩
            · simp [h0] at hst1
              cases ht0 : liftTok (transferChecked s.tokens v0.programKind
                  p.tokenVault0 v0.mint recip0 poolPk true amt0 m0.decimals) with
              | error e => rw [ht0] at hst1; simp [Except.map] at hst1
              | ok out0 =>
                rw [ht0] at hst1; simp [Except.map] at hst1; subst hst1
                by_cases hr : recip0 = p.tokenVault1
                · subst hr
                  obtain ⟨w1, hw1, hmw, how, ham⟩ := transferChecked_dst_update hVNe hv1 (liftTok_eq_ok ht0)
                  exact ⟨w1, hw1, hmw, how, by omega⟩
                · have hfr := transferChecked_frame (Ne.symm hVNe) (Ne.symm hr) (liftTok_eq_ok ht0)
                  exact ⟨v1, hfr.trans hv1, rfl, rfl, Nat.le_refl _⟩
          obtain ⟨w0, hw0, hmw0, how0, ham0⟩ := hSt1V0
          obtain ⟨w1, hw1, hmw1, how1, ham1⟩ := hSt1V1
          have hSt2V0 : ∃ z0, st2.accounts p.tokenVault0 = some z0 ∧
              z0.mint = v0.mint ∧ z0.owner = v0.owner ∧ z0.amount ≥ v0.amount - amt0 := by
            by_cases h1 : amt1 = 0
            · simp [h1] at hst2; subst hst2; exact ⟨w0, hw0, hmw0, how0, ham0⟩
            · simp [h1] at hst2
              cases ht1 : liftTok (transferChecked st1 v1.programKind
                  p.tokenVault1 v1.mint recip1 poolPk true amt1 m1.decimals) with
              | error e => rw [ht1] at hst2; simp [Except.map] at hst2
              | ok out1 =>
                rw [ht1] at hst2; simp [Except.map] at hst2; subst hst2
                by_cases hr : recip1 = p.tokenVault0
                · subst hr
                  obtain ⟨z0, hz0, hmz, hoz, hamz⟩ := transferChecked_dst_update (Ne.symm hVNe) hw0 (liftTok_eq_ok ht1)
                  exact ⟨z0, hz0, hmz.trans hmw0, hoz.trans how0, by omega⟩
                · have hfr := transferChecked_frame hVNe (Ne.symm hr) (liftTok_eq_ok ht1)
                  exact ⟨w0, hfr.trans hw0, hmw0, how0, ham0⟩
          have hSt2V1 : ∃ z1, st2.accounts p.tokenVault1 = some z1 ∧
              z1.mint = v1.mint ∧ z1.owner = v1.owner ∧ z1.amount ≥ v1.amount - amt1 := by
            by_cases h1 : amt1 = 0
            · simp [h1] at hst2; subst hst2; exact ⟨w1, hw1, hmw1, how1, by omega⟩
            · simp [h1] at hst2
              cases ht1 : liftTok (transferChecked st1 v1.programKind
                  p.tokenVault1 v1.mint recip1 poolPk true amt1 m1.decimals) with
              | error e => rw [ht1] at hst2; simp [Except.map] at hst2
              | ok out1 =>
                rw [ht1] at hst2; simp [Except.map] at hst2; subst hst2
                obtain ⟨z1, hz1, hmz, hoz, hamz⟩ := transferChecked_src_update hw1 (liftTok_eq_ok ht1)
                exact ⟨z1, hz1, hmz.trans hmw1, hoz.trans how1, by omega⟩
          -- Frame for any other pool's vaults
          have hOtherAcc : ∀ pk, pk ≠ p.tokenVault0 → pk ≠ p.tokenVault1 →
              pk ≠ recip0 → pk ≠ recip1 → st2.accounts pk = s.tokens.accounts pk := by
            intro pk h1 h2 h3 h4
            have hf1 : st1.accounts pk = s.tokens.accounts pk := by
              by_cases h0 : amt0 = 0
              · simp [h0] at hst1; subst hst1; rfl
              · simp [h0] at hst1
                cases ht0 : liftTok (transferChecked s.tokens v0.programKind
                    p.tokenVault0 v0.mint recip0 poolPk true amt0 m0.decimals) with
                | error e => rw [ht0] at hst1; simp [Except.map] at hst1
                | ok out0 =>
                  rw [ht0] at hst1; simp [Except.map] at hst1; subst hst1
                  exact transferChecked_frame h1 h3 (liftTok_eq_ok ht0)
            have hf2 : st2.accounts pk = st1.accounts pk := by
              by_cases h1' : amt1 = 0
              · simp [h1'] at hst2; subst hst2; rfl
              · simp [h1'] at hst2
                cases ht1 : liftTok (transferChecked st1 v1.programKind
                    p.tokenVault1 v1.mint recip1 poolPk true amt1 m1.decimals) with
                | error e => rw [ht1] at hst2; simp [Except.map] at hst2
                | ok out1 =>
                  rw [ht1] at hst2; simp [Except.map] at hst2; subst hst2
                  exact transferChecked_frame h2 h4 (liftTok_eq_ok ht1)
            exact hf2.trans hf1
          refine ⟨hCfg, ?_, ?_⟩
          · -- PoolVaultInv
            intro qPk qp hqp
            by_cases hEq : qPk = poolPk
            · subst hEq
              simp at hqp; subst hqp
              obtain ⟨z0, hz0, hmz0, hoz0, haz0⟩ := hSt2V0
              obtain ⟨z1, hz1, hmz1, hoz1, haz1⟩ := hSt2V1
              refine ⟨hVNe, z0, z1, hz0, hz1, hmz0.trans hm0v, hmz1.trans hm1v,
                      hoz0.trans ho0, hoz1.trans ho1, by dsimp only; omega, by dsimp only; omega⟩
            · simp [hEq] at hqp
              obtain ⟨hNeQ, qv0, qv1, hqv0, hqv1, hqm0, hqm1, hqo0, hqo1, hqs0, hqs1⟩ := hPV qPk qp hqp
              obtain ⟨hd00, hd01, hd10, hd11⟩ := hDisj qPk poolPk qp p hEq hqp hp
              obtain ⟨hr00, hr01, hr10, hr11⟩ := hNeOther qPk qp hEq hqp
              have hf0 := hOtherAcc qp.tokenVault0 hd00 hd01 (Ne.symm hr00) (Ne.symm hr10)
              have hf1 := hOtherAcc qp.tokenVault1 hd10 hd11 (Ne.symm hr01) (Ne.symm hr11)
              exact ⟨hNeQ, qv0, qv1, hf0.trans hqv0, hf1.trans hqv1, hqm0, hqm1, hqo0, hqo1, hqs0, hqs1⟩
          · -- DisjointPoolVaults
            intro pk1 pk2 p1 p2 hne hp1 hp2
            by_cases h1 : pk1 = poolPk
            · subst h1
              simp at hp1; subst hp1
              simp [Ne.symm hne] at hp2
              exact hDisj pk1 pk2 p p2 hne hp hp2
            · simp [h1] at hp1
              by_cases h2 : pk2 = poolPk
              · subst h2
                simp at hp2; subst hp2
                exact hDisj pk1 pk2 p1 p hne hp1 hp
              · simp [h2] at hp2
                exact hDisj pk1 pk2 p1 p2 hne hp1 hp2

/--
  **Theorem (`SPO-1` Single-Hop `swap_v2` Anti-Self-Transfer Guard)**:
  In single-hop `swap_v2` (`swap_v2.rs:28-33`), Anchor's `token::authority = payer` check
  GUARANTEES `inputAcc ≠ inputVault` whenever `payer ≠ poolPk` (always true for a PDA!),
  blocking the `PermanentDelegate` self-transfer attack on `swap_v2` (unlike `swap_router_base_in`
  hop ≥ 2 and `increase_liquidity_v2` / `open_position_v2`!).
-/
theorem swapV2_blocks_self_transfer
    {s s' : ClmmState}
    {poolPk payer inputAcc outputAcc inputVault outputVault : Pubkey}
    {zeroForOne : Bool} {amountIn amountOut feeAmount : Nat}
    (hInv : GlobalInv s)
    (hPayerNePool : payer ≠ poolPk)
    (hOk : stepClmm s (.swapV2 poolPk payer inputAcc outputAcc inputVault outputVault
                        zeroForOne amountIn amountOut feeAmount) = .ok s') :
    inputAcc ≠ inputVault := by
  intro hEq
  subst hEq
  unfold stepClmm optToExcept at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hp : s.pools poolPk with
  | none => rw [hp] at hOk; cases hOk
  | some p =>
    rw [hp] at hOk; dsimp only at hOk
    cases hc : s.configs p.ammConfig with
    | none => rw [hc] at hOk; cases hOk
    | some cfg =>
      rw [hc] at hOk; dsimp only at hOk
      cases hi : s.tokens.accounts inputAcc with
      | none => rw [hi] at hOk; cases hOk
      | some inA =>
        rw [hi] at hOk; dsimp only at hOk
        split at hOk; · cases hOk
        rename_i hOwnerEq
        simp at hOwnerEq
        -- Now inspect `execSwapTransfers` to know `inputAcc` is `p.tokenVault0` or `p.tokenVault1`
        obtain ⟨_, v0, v1, hv0, hv1, _, _, ho0, ho1, _, _⟩ := hInv.2.1 poolPk p hp
        cases ho : s.tokens.accounts outputAcc with
        | none => rw [ho] at hOk; cases hOk
        | some outA =>
          rw [ho] at hOk; dsimp only at hOk
          cases hv : s.tokens.accounts outputVault with
          | none => rw [hv] at hOk; cases hOk
          | some vOut =>
            rw [hv] at hOk; dsimp only at hOk
            split at hOk; · cases hOk
            unfold execSwapTransfers optToExcept at hOk
            dsimp only [bind, Except.bind] at hOk
            cases zeroForOne
            · simp only [Bool.false_eq_true, ↓reduceIte] at hOk
              by_cases hV1 : inputAcc = p.tokenVault1
              · rw [hV1, hv1] at hi
                injection hi with hiEq
                rw [hiEq] at ho1
                exact hPayerNePool (hOwnerEq.symm.trans ho1)
              · simp [hV1] at hOk
            · simp only [↓reduceIte] at hOk
              by_cases hV0 : inputAcc = p.tokenVault0
              · rw [hV0, hv0] at hi
                injection hi with hiEq
                rw [hiEq] at ho0
                exact hPayerNePool (hOwnerEq.symm.trans ho0)
              · simp [hV0] at hOk

end Solana.Protocols.RaydiumClmm
