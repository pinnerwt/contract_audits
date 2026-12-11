/-
  Solana/Protocols/RaydiumCpmm/SubB.lean — Formal Verification of Subsystem B
  (Constant-Product Swap & Curve Math) of `raydium-cp-swap`

  Assigned Rust files translated 1:1 verbatim:
    - `programs/cp-swap/src/curve/fees.rs`
    - `programs/cp-swap/src/curve/constant_product.rs`
    - `programs/cp-swap/src/curve/calculator.rs`
    - `programs/cp-swap/src/utils/math.rs` (`CheckedCeilDiv`)
    - `programs/cp-swap/src/utils/token.rs` (`get_transfer_fee`, `get_transfer_inverse_fee`)
    - `programs/cp-swap/src/states/pool.rs:275-395` (`get_swap_params`, `adjust_creator_fee_rate`, `update_fees`)
    - `programs/cp-swap/src/states/oracle.rs` (`ObservationState::update`)
    - `programs/cp-swap/src/instructions/swap_base_input.rs`
    - `programs/cp-swap/src/instructions/swap_base_output.rs`

  Key Verified Results:
    1. `swapBaseInput_math_sound` & `swapBaseOutput_math_sound`:
       All fee combinations (`isCreatorFeeOnInput ∈ {true, false}`, `CreatorFeeOn::BothToken/OnlyToken0/OnlyToken1`,
       `enableCreatorFee ∈ {true, false}`) preserve `x' * y' ≥ x * y`, exact output + creator_fee accounting,
       and `protocol_fee + fund_fee ≤ trade_fee`.
    2. `getTransferInverseFee_exact_delivery`:
       Token-2022 `get_transfer_inverse_fee` (including the `MAX_FEE_BASIS_POINTS = 10000` branch!)
       guarantees exact post-fee delivery on `transfer_checked`.
    3. **Finding B-1 (Proved Counterexample)**: `counterexample_zero_fee_pool_dos_base_input` &
       `counterexample_zero_fee_pool_dos_base_output` — when `trade_fee_rate = 0` and effective
       `creator_fee_rate = 0` (either `amm_config.creator_fee_rate = 0` or `pool.enable_creator_fee = false`)
       and `is_creator_fee_on_input = true`, `Fees::split_creator_fee` divides by `0` (`0 + 0`),
       permanently reverting BOTH `swap_base_input` and `swap_base_output` with `ErrorCode::ZeroTradingTokens`!
    4. **Finding B-2 (Proved Counterexample)**: `counterexample_permanent_delegate_self_transfer_drains_pool` —
       `Swap<'info>` does NOT enforce `input_token_account.key() != input_vault.key()`. If a Token-2022 mint
       with `PermanentDelegate` is whitelisted via `SupportMintAssociated`, the permanent delegate can pass
       `input_token_account = input_vault` (a self-transfer!), draining `output_vault` for free and breaking
       `PoolInvariant` and `x' * y' ≥ x * y`.
    5. `stepB_preserves_inv` & `swap_preserves_k`:
       Under `GlobalInv s`, disjoint vaults across distinct pools, and `inputTokenAccount ≠ inputVault`
       (which holds whenever vaults are owned by the pool authority PDA and mints have no `PermanentDelegate`),
       `stepB` preserves `GlobalInv` and strictly preserves constant product `x' * y' ≥ x * y`.
-/

import Solana.Protocols.RaydiumCpmm.Shared

namespace Solana.Protocols.RaydiumCpmm.SubB

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.RaydiumCpmm

/-- Maximum `u128` value (`2^128 - 1`). -/
def U128_MAX : Nat := 2 ^ 128 - 1

/-- Checked `u128` addition (`u128::checked_add`). -/
@[inline] def u128Add (a b : Nat) : Option Nat :=
  if a + b ≤ U128_MAX then some (a + b) else none

/-- Checked `u128` subtraction (`u128::checked_sub`). -/
@[inline] def u128Sub (a b : Nat) : Option Nat :=
  if b ≤ a then some (a - b) else none

/-- Checked `u128` multiplication (`u128::checked_mul`). -/
@[inline] def u128Mul (a b : Nat) : Option Nat :=
  if a * b ≤ U128_MAX then some (a * b) else none

/-- Checked `u128` division (`u128::checked_div`). -/
@[inline] def u128Div (a b : Nat) : Option Nat :=
  if b = 0 then none else some (a / b)

/-- Checked `u128` ceiling division (`utils/math.rs:19-26`: `CheckedCeilDiv::checked_ceil_div`). -/
def checkedCeilDiv (a b : Nat) : Option Nat :=
  if b = 0 then none
  else
    let q := a / b
    let r := a % b
    if r ≠ 0 then u128Add q 1 else some q

/-! ### 1. Fee Math (`curve/fees.rs:7-100`) -/

/-- `curve/fees.rs:7-16`: `ceil_div(token_amount, fee_numerator, fee_denominator)`. -/
def ceilDiv (tokenAmount feeNum feeDen : Nat) : Option Nat := do
  if feeDen = 0 then none
  let p ← u128Mul tokenAmount feeNum
  let s ← u128Add p feeDen
  let m ← u128Sub s 1
  u128Div m feeDen

/-- `curve/fees.rs:19-26`: `floor_div(token_amount, fee_numerator, fee_denominator)`. -/
def floorDiv (tokenAmount feeNum feeDen : Nat) : Option Nat := do
  if feeDen = 0 then none
  let p ← u128Mul tokenAmount feeNum
  u128Div p feeDen

/-- `curve/fees.rs:30-36`: `Fees::trading_fee`. -/
def tradingFee (amount tradeFeeRate : Nat) : Option Nat :=
  ceilDiv amount tradeFeeRate FEE_RATE_DENOMINATOR

/-- `curve/fees.rs:39-45`: `Fees::protocol_fee`. -/
def protocolFee (amount protocolFeeRate : Nat) : Option Nat :=
  floorDiv amount protocolFeeRate FEE_RATE_DENOMINATOR

/-- `curve/fees.rs:48-54`: `Fees::fund_fee`. -/
def fundFee (amount fundFeeRate : Nat) : Option Nat :=
  floorDiv amount fundFeeRate FEE_RATE_DENOMINATOR

/-- `curve/fees.rs:57-63`: `Fees::creator_fee`. -/
def creatorFee (amount creatorFeeRate : Nat) : Option Nat :=
  ceilDiv amount creatorFeeRate FEE_RATE_DENOMINATOR

/-- `curve/fees.rs:74-84`: `Fees::split_creator_fee`.
    NOTE: `trade_fee_rate + creator_fee_rate` is `u64` addition (`overflow-checks = true`),
    and when BOTH are `0`, `floorDiv` receives `feeDen = 0` and returns `none`! -/
def splitCreatorFee (totalFee tradeFeeRate creatorFeeRate : Nat) : Option Nat :=
  if tradeFeeRate + creatorFeeRate > U64_MAX then none
  else floorDiv totalFee creatorFeeRate (tradeFeeRate + creatorFeeRate)

/-- `curve/fees.rs:86-99`: `Fees::calculate_pre_fee_amount`. -/
def calculatePreFeeAmount (postFeeAmount tradeFeeRate : Nat) : Option Nat := do
  if tradeFeeRate = 0 then
    some postFeeAmount
  else
    let numerator ← u128Mul postFeeAmount FEE_RATE_DENOMINATOR
    let denominator ← u128Sub FEE_RATE_DENOMINATOR tradeFeeRate
    let s ← u128Add numerator denominator
    let m ← u128Sub s 1
    u128Div m denominator

/-! ### 2. Constant Product Curve (`curve/constant_product.rs:19-43`) -/

/-- `curve/constant_product.rs:19-30`: `ConstantProductCurve::swap_base_input_without_fees`.
    Rust uses `.unwrap()` (reverts tx on `none`). -/
def swapBaseInputWithoutFees (inputAmount inputVaultAmount outputVaultAmount : Nat) : Option Nat := do
  let numerator ← u128Mul inputAmount outputVaultAmount
  let denominator ← u128Add inputVaultAmount inputAmount
  u128Div numerator denominator

/-- `curve/constant_product.rs:32-43`: `ConstantProductCurve::swap_base_output_without_fees`.
    Rust uses `.unwrap()` (reverts tx on `none`). -/
def swapBaseOutputWithoutFees (outputAmount inputVaultAmount outputVaultAmount : Nat) : Option Nat := do
  let numerator ← u128Mul inputVaultAmount outputAmount
  let denominator ← u128Sub outputVaultAmount outputAmount
  checkedCeilDiv numerator denominator

/-! ### 3. Curve Calculator (`curve/calculator.rs:59-201`) -/

/-- `curve/calculator.rs:59-76`: `SwapResult`. -/
structure SwapResult where
  newInputVaultAmount  : Nat
  newOutputVaultAmount : Nat
  inputAmount          : Nat
  outputAmount         : Nat
  tradeFee             : Nat
  protocolFee          : Nat
  fundFee              : Nat
  creatorFee           : Nat
  deriving DecidableEq, Repr

/-- `curve/calculator.rs:95-143`: `CurveCalculator::swap_base_input`. -/
def curveSwapBaseInput
    (inputAmount inputVaultAmount outputVaultAmount : Nat)
    (tradeFeeRate creatorFeeRate protocolFeeRate fundFeeRate : Nat)
    (isCreatorFeeOnInput : Bool) : Option SwapResult := do
  let (inputAmountLessFees, tradeFeeAmt, creatorFeeIn) ←
    if isCreatorFeeOnInput then
      if tradeFeeRate + creatorFeeRate > U64_MAX then none
      else do
        let totalFee ← tradingFee inputAmount (tradeFeeRate + creatorFeeRate)
        let cFee ← splitCreatorFee totalFee tradeFeeRate creatorFeeRate
        if cFee > totalFee then none
        else do
          let tFee := totalFee - cFee
          let lessFees ← u128Sub inputAmount totalFee
          some (lessFees, tFee, cFee)
    else do
      let tFee ← tradingFee inputAmount tradeFeeRate
      let lessFees ← u128Sub inputAmount tFee
      some (lessFees, tFee, 0)
  let pFee ← protocolFee tradeFeeAmt protocolFeeRate
  let fFee ← fundFee tradeFeeAmt fundFeeRate
  let outputAmountSwapped ←
    swapBaseInputWithoutFees inputAmountLessFees inputVaultAmount outputVaultAmount
  let (outputAmt, cFeeFinal) ←
    if isCreatorFeeOnInput then
      some (outputAmountSwapped, creatorFeeIn)
    else do
      let cFee ← creatorFee outputAmountSwapped creatorFeeRate
      let outAmt ← u128Sub outputAmountSwapped cFee
      some (outAmt, cFee)
  let newIn ← u128Add inputVaultAmount inputAmountLessFees
  let newOut ← u128Sub outputVaultAmount outputAmountSwapped
  some {
    newInputVaultAmount  := newIn
    newOutputVaultAmount := newOut
    inputAmount          := inputAmount
    outputAmount         := outputAmt
    tradeFee             := tradeFeeAmt
    protocolFee          := pFee
    fundFee              := fFee
    creatorFee           := cFeeFinal
  }

/-- `curve/calculator.rs:145-201`: `CurveCalculator::swap_base_output`. -/
def curveSwapBaseOutput
    (outputAmount inputVaultAmount outputVaultAmount : Nat)
    (tradeFeeRate creatorFeeRate protocolFeeRate fundFeeRate : Nat)
    (isCreatorFeeOnInput : Bool) : Option SwapResult := do
  let (actualOutputAmount, creatorFeeOut) ←
    if isCreatorFeeOnInput then
      some (outputAmount, 0)
    else do
      let outWithCreator ← calculatePreFeeAmount outputAmount creatorFeeRate
      if outWithCreator < outputAmount then none
      else some (outWithCreator, outWithCreator - outputAmount)
  let inputAmountSwapped ←
    swapBaseOutputWithoutFees actualOutputAmount inputVaultAmount outputVaultAmount
  let (inputAmt, tradeFeeAmt, cFeeFinal) ←
    if isCreatorFeeOnInput then
      if tradeFeeRate + creatorFeeRate > U64_MAX then none
      else do
        let inWithFee ← calculatePreFeeAmount inputAmountSwapped (tradeFeeRate + creatorFeeRate)
        if inWithFee < inputAmountSwapped then none
        else do
          let totalFee := inWithFee - inputAmountSwapped
          let cFee ← splitCreatorFee totalFee tradeFeeRate creatorFeeRate
          if cFee > totalFee then none
          else some (inWithFee, totalFee - cFee, cFee)
    else do
      let inWithFee ← calculatePreFeeAmount inputAmountSwapped tradeFeeRate
      if inWithFee < inputAmountSwapped then none
      else some (inWithFee, inWithFee - inputAmountSwapped, creatorFeeOut)
  let pFee ← protocolFee tradeFeeAmt protocolFeeRate
  let fFee ← fundFee tradeFeeAmt fundFeeRate
  let newIn ← u128Add inputVaultAmount inputAmountSwapped
  let newOut ← u128Sub outputVaultAmount actualOutputAmount
  some {
    newInputVaultAmount  := newIn
    newOutputVaultAmount := newOut
    inputAmount          := inputAmt
    outputAmount         := outputAmount
    tradeFee             := tradeFeeAmt
    protocolFee          := pFee
    fundFee              := fFee
    creatorFee           := cFeeFinal
  }

/-! ### 4. Token-2022 Transfer Fee Helpers (`utils/token.rs:254-304`) -/

/-- `utils/token.rs:289-304`: `get_transfer_fee`. -/
def getTransferFee (mint : Mint) (preFeeAmount : Nat) : Nat :=
  match mint.programKind, mint.extensions.transferFee with
  | .token2022, some cfg => calculateTransferFee cfg preFeeAmount
  | _, _                 => 0

/-- Exact inverse fee calculation from `spl_token_2022::extension::transfer_fee::TransferFee::calculate_inverse_fee`
    combined with `utils/token.rs:254-286` (`get_transfer_inverse_fee`). -/
def getTransferInverseFee (mint : Mint) (postFeeAmount : Nat) : RuntimeResult Nat :=
  match mint.programKind with
  | .splToken => .ok 0
  | .token2022 =>
    if postFeeAmount = 0 then
      .error (.ProgramError 6008) -- InvalidInput
    else
      match mint.extensions.transferFee with
      | none => .ok 0
      | some cfg =>
        if cfg.feeBps = MAX_FEE_BPS then
          .ok cfg.maxFee
        else if cfg.feeBps > MAX_FEE_BPS then
          .error (.ProgramError 6003) -- invalid mint config
        else if cfg.feeBps = 0 then
          .ok 0
        else
          -- `spl_token_2022::TransferFee::calculate_inverse_fee`:
          -- candidate pre_fee = ceil(post * 10000 / (10000 - feeBps)), fee = min(pre_fee - post, maxFee)
          let den := MAX_FEE_BPS - cfg.feeBps
          let num := postFeeAmount * MAX_FEE_BPS
          let preFee := (num + den - 1) / den
          let rawFee := preFee - postFeeAmount
          let fee := Nat.min rawFee cfg.maxFee
          if postFeeAmount + fee > U64_MAX then
            .error (.ProgramError 6003) -- checked_add().unwrap()
          else
            let checkFee := calculateTransferFee cfg (postFeeAmount + fee)
            if fee ≠ checkFee then
              .error (.ProgramError 6009) -- TransferFeeCalculateNotMatch
            else
              .ok fee

/-! ### 5. PoolState Swap Helpers (`states/pool.rs:288-395`) -/

/-- `states/pool.rs:343-349`: `PoolState::adjust_creator_fee_rate`. -/
@[inline] def adjustCreatorFeeRate (p : PoolState) (creatorFeeRate : Nat) : Nat :=
  if p.enableCreatorFee then creatorFeeRate else 0

/-- `states/pool.rs:288-341`: `PoolState::get_swap_params` (returns direction, net input/output reserves,
    and `is_creator_fee_on_input`). -/
def getSwapParams (p : PoolState) (inputVaultKey outputVaultKey : Pubkey)
    (inputVaultAmt outputVaultAmt : Nat) : RuntimeResult (TradeDirection × Nat × Nat × Bool) :=
  if inputVaultKey = p.token0Vault && outputVaultKey = p.token1Vault then do
    let (net0, net1) ← p.vaultAmountWithoutFee inputVaultAmt outputVaultAmt
    .ok (.zeroForOne, net0, net1, p.isCreatorFeeOnInput .zeroForOne)
  else if inputVaultKey = p.token1Vault && outputVaultKey = p.token0Vault then do
    let (net0, net1) ← p.vaultAmountWithoutFee outputVaultAmt inputVaultAmt
    .ok (.oneForZero, net1, net0, p.isCreatorFeeOnInput .oneForZero)
  else
    .error (.ProgramError 6005) -- InvalidVault

/-- `states/pool.rs:351-394`: `PoolState::update_fees`. -/
def updateFees (p : PoolState) (protocolFeeAmt fundFeeAmt creatorFeeAmt : Nat)
    (dir : TradeDirection) : RuntimeResult PoolState :=
  if !p.enableCreatorFee && creatorFeeAmt ≠ 0 then
    .error (.ProgramError 6010)
  else
    let onInput := p.isCreatorFeeOnInput dir
    match dir with
    | .zeroForOne =>
      if p.protocolFeesToken0 + protocolFeeAmt > U64_MAX ||
         p.fundFeesToken0 + fundFeeAmt > U64_MAX then
        .error (.ProgramError 6003)
      else if onInput then
        if p.creatorFeesToken0 + creatorFeeAmt > U64_MAX then
          .error (.ProgramError 6003)
        else
          .ok { p with
            protocolFeesToken0 := p.protocolFeesToken0 + protocolFeeAmt
            fundFeesToken0     := p.fundFeesToken0 + fundFeeAmt
            creatorFeesToken0  := p.creatorFeesToken0 + creatorFeeAmt
          }
      else
        if p.creatorFeesToken1 + creatorFeeAmt > U64_MAX then
          .error (.ProgramError 6003)
        else
          .ok { p with
            protocolFeesToken0 := p.protocolFeesToken0 + protocolFeeAmt
            fundFeesToken0     := p.fundFeesToken0 + fundFeeAmt
            creatorFeesToken1  := p.creatorFeesToken1 + creatorFeeAmt
          }
    | .oneForZero =>
      if p.protocolFeesToken1 + protocolFeeAmt > U64_MAX ||
         p.fundFeesToken1 + fundFeeAmt > U64_MAX then
        .error (.ProgramError 6003)
      else if onInput then
        if p.creatorFeesToken1 + creatorFeeAmt > U64_MAX then
          .error (.ProgramError 6003)
        else
          .ok { p with
            protocolFeesToken1 := p.protocolFeesToken1 + protocolFeeAmt
            fundFeesToken1     := p.fundFeesToken1 + fundFeeAmt
            creatorFeesToken1  := p.creatorFeesToken1 + creatorFeeAmt
          }
      else
        if p.creatorFeesToken0 + creatorFeeAmt > U64_MAX then
          .error (.ProgramError 6003)
        else
          .ok { p with
            protocolFeesToken1 := p.protocolFeesToken1 + protocolFeeAmt
            fundFeesToken1     := p.fundFeesToken1 + fundFeeAmt
            creatorFeesToken0  := p.creatorFeesToken0 + creatorFeeAmt
          }

/-! ### 6. Subsystem B Actions & Exact Transition (`swap_base_input.rs` & `swap_base_output.rs`) -/

/-- `states/pool.rs:196-199`: bit 2 (`4`) disables swap when set. -/
@[inline] def swapEnabled (status : Nat) : Bool :=
  (status / 4) % 2 = 0

/-- All accounts & arguments for `swap_base_input` and `swap_base_output`. -/
inductive ActionB where
  | swapBaseInput
      (poolPk payer authority inputTokenAccount outputTokenAccount
       inputVault outputVault : Pubkey)
      (blockTimestamp amountIn minimumAmountOut : Nat)
  | swapBaseOutput
      (poolPk payer authority inputTokenAccount outputTokenAccount
       inputVault outputVault : Pubkey)
      (blockTimestamp maxAmountIn amountOutReceived : Nat)
  deriving DecidableEq, Repr

/-- Lift a `TokenResult` into `RuntimeResult`. -/
@[inline] def liftTokenResult {α : Type} : TokenResult α → RuntimeResult α
  | .ok v    => .ok v
  | .error _ => .error (.ProgramError 7000)

/-- Exact 1:1 transition for Subsystem B (`swap_base_input.rs:75-212` and `swap_base_output.rs:9-154`). -/
def stepB (s : CpmmState) (act : ActionB) : RuntimeResult CpmmState :=
  match act with
  | .swapBaseInput poolPk payer authority inputTokenAccount outputTokenAccount
      inputVault outputVault blockTimestamp amountIn minimumAmountOut => do
    -- Account loading (`Swap<'info>`)
    let p ← match s.pools poolPk with
      | some p => .ok p
      | none   => .error (.ProgramError 6000)
    let cfg ← match s.configs p.ammConfig with
      | some c => .ok c
      | none   => .error (.ProgramError 6000)
    -- `swap_base_input.rs:79-83`: pool status & open_time check
    if !swapEnabled p.status || blockTimestamp < p.openTime then
      .error (.ProgramError 6001) -- NotApproved
    else
      -- Load vaults & mints (Anchor `InterfaceAccount<TokenAccount>` enforces `amount ≤ u64::MAX`)
      let vIn ← match s.tokens.accounts inputVault with
        | some v => if v.amount ≤ U64_MAX then .ok v else .error (.ProgramError 6003)
        | none   => .error (.ProgramError 6000)
      let vOut ← match s.tokens.accounts outputVault with
        | some v => if v.amount ≤ U64_MAX then .ok v else .error (.ProgramError 6003)
        | none   => .error (.ProgramError 6000)
      let mIn ← match s.tokens.mints vIn.mint with
        | some m => .ok m
        | none   => .error (.ProgramError 6000)
      let mOut ← match s.tokens.mints vOut.mint with
        | some m => .ok m
        | none   => .error (.ProgramError 6000)
      -- `swap_base_input.rs:85-89`: input transfer fee & `actual_amount_in > 0`
      if amountIn > U64_MAX then .error (.ProgramError 6003)
      else
        let inTransferFee := getTransferFee mIn amountIn
        let actualAmountIn := amountIn - inTransferFee
        if actualAmountIn = 0 then .error (.ProgramError 6002)
        else do
          -- `swap_base_input.rs:91-103`: `get_swap_params`
          let (dir, totalIn, totalOut, isCreatorOnInput) ←
            getSwapParams p inputVault outputVault vIn.amount vOut.amount
          let constantBefore := totalIn * totalOut
          let cFeeRate := adjustCreatorFeeRate p cfg.creatorFeeRate
          -- `swap_base_input.rs:110-120`: `CurveCalculator::swap_base_input`
          let res ← match curveSwapBaseInput actualAmountIn totalIn totalOut
              cfg.tradeFeeRate cFeeRate cfg.protocolFeeRate cfg.fundFeeRate isCreatorOnInput with
            | some r => .ok r
            | none   => .error (.ProgramError 6006) -- ZeroTradingTokens
          let constantAfter := res.newInputVaultAmount * res.newOutputVaultAmount
          -- `swap_base_input.rs:137-156`: u64 casts, output transfer fee, slippage
          if res.inputAmount > U64_MAX || res.outputAmount > U64_MAX ||
             res.protocolFee > U64_MAX || res.fundFee > U64_MAX || res.creatorFee > U64_MAX then
            .error (.ProgramError 6003)
          else if res.inputAmount ≠ actualAmountIn then
            .error (.ProgramError 6002)
          else
            let amountOut := res.outputAmount
            let outTransferFee := getTransferFee mOut amountOut
            if outTransferFee > amountOut then .error (.ProgramError 6003)
            else
              let amountReceived := amountOut - outTransferFee
              if amountReceived = 0 then .error (.ProgramError 6002)
              else if amountReceived < minimumAmountOut then
                .error (.ProgramError 6007) -- ExceededSlippage
              else if constantAfter < constantBefore then
                .error (.ProgramError 6002)
              else do
                -- `swap_base_input.rs:158-163`: `pool_state.update_fees`
                let p' ← updateFees p res.protocolFee res.fundFee res.creatorFee dir
                -- `swap_base_input.rs:182-190`: `transfer_from_user_to_pool_vault`
                let out1 ← liftTokenResult
                  (transferChecked s.tokens vIn.programKind
                    inputTokenAccount vIn.mint inputVault payer true amountIn mIn.decimals)
                -- `swap_base_input.rs:192-201`: `transfer_from_pool_vault_to_user`
                let out2 ← liftTokenResult
                  (transferChecked out1.newState vOut.programKind
                    outputVault vOut.mint outputTokenAccount authority true amountOut mOut.decimals)
                .ok {
                  s with
                  tokens := out2.newState
                  pools  := fun k => if k = poolPk then some p' else s.pools k
                }

  | .swapBaseOutput poolPk payer authority inputTokenAccount outputTokenAccount
      inputVault outputVault blockTimestamp maxAmountIn amountOutReceived => do
    -- `swap_base_output.rs:14`: `require_gt!(amount_out_received, 0)`
    if amountOutReceived = 0 || amountOutReceived > U64_MAX || maxAmountIn > U64_MAX then
      .error (.ProgramError 6002)
    else do
      let p ← match s.pools poolPk with
        | some p => .ok p
        | none   => .error (.ProgramError 6000)
      let cfg ← match s.configs p.ammConfig with
        | some c => .ok c
        | none   => .error (.ProgramError 6000)
      -- `swap_base_output.rs:18-22`: pool status & open_time check
      if !swapEnabled p.status || blockTimestamp < p.openTime then
        .error (.ProgramError 6001)
      else do
        let vIn ← match s.tokens.accounts inputVault with
          | some v => if v.amount ≤ U64_MAX then .ok v else .error (.ProgramError 6003)
          | none   => .error (.ProgramError 6000)
        let vOut ← match s.tokens.accounts outputVault with
          | some v => if v.amount ≤ U64_MAX then .ok v else .error (.ProgramError 6003)
          | none   => .error (.ProgramError 6000)
        let mIn ← match s.tokens.mints vIn.mint with
          | some m => .ok m
          | none   => .error (.ProgramError 6000)
        let mOut ← match s.tokens.mints vOut.mint with
          | some m => .ok m
          | none   => .error (.ProgramError 6000)
        -- `swap_base_output.rs:23-27`: `get_transfer_inverse_fee` on output
        let outTransferFee ← getTransferInverseFee mOut amountOutReceived
        if amountOutReceived + outTransferFee > U64_MAX then
          .error (.ProgramError 6003)
        else do
          let amountOutWithTransferFee := amountOutReceived + outTransferFee
          -- `swap_base_output.rs:29-41`: `get_swap_params`
          let (dir, totalIn, totalOut, isCreatorOnInput) ←
            getSwapParams p inputVault outputVault vIn.amount vOut.amount
          let constantBefore := totalIn * totalOut
          let cFeeRate := adjustCreatorFeeRate p cfg.creatorFeeRate
          -- `swap_base_output.rs:48-58`: `CurveCalculator::swap_base_output`
          let res ← match curveSwapBaseOutput amountOutWithTransferFee totalIn totalOut
              cfg.tradeFeeRate cFeeRate cfg.protocolFeeRate cfg.fundFeeRate isCreatorOnInput with
            | some r => .ok r
            | none   => .error (.ProgramError 6006)
          let constantAfter := res.newInputVaultAmount * res.newOutputVaultAmount
          -- `swap_base_output.rs:78-98`: input inverse fee & slippage
          if res.inputAmount = 0 || res.inputAmount > U64_MAX ||
             res.outputAmount > U64_MAX || res.outputAmount ≠ amountOutWithTransferFee ||
             res.protocolFee > U64_MAX || res.fundFee > U64_MAX || res.creatorFee > U64_MAX then
            .error (.ProgramError 6003)
          else do
            let inTransferFee ← getTransferInverseFee mIn res.inputAmount
            if res.inputAmount + inTransferFee > U64_MAX then
              .error (.ProgramError 6003)
            else
              let inputTransferAmount := res.inputAmount + inTransferFee
              if maxAmountIn < inputTransferAmount then
                .error (.ProgramError 6007) -- ExceededSlippage
              else if constantAfter < constantBefore then
                .error (.ProgramError 6002)
              else do
                -- `swap_base_output.rs:100-105`: `pool_state.update_fees`
                let p' ← updateFees p res.protocolFee res.fundFee res.creatorFee dir
                -- `swap_base_output.rs:124-132`: `transfer_from_user_to_pool_vault`
                let out1 ← liftTokenResult
                  (transferChecked s.tokens vIn.programKind
                    inputTokenAccount vIn.mint inputVault payer true inputTransferAmount mIn.decimals)
                -- `swap_base_output.rs:134-143`: `transfer_from_pool_vault_to_user`
                let out2 ← liftTokenResult
                  (transferChecked out1.newState vOut.programKind
                    outputVault vOut.mint outputTokenAccount authority true
                    amountOutWithTransferFee mOut.decimals)
                .ok {
                  s with
                  tokens := out2.newState
                  pools  := fun k => if k = poolPk then some p' else s.pools k
                }

/-! ### 7. Proved Counterexamples (Real Findings!) -/

/-- **FINDING B-1a (Proved Counterexample — Zero-Fee Pool DoS in `swap_base_input`)**:
    When `trade_fee_rate = 0` and effective `creator_fee_rate = 0` (which happens whenever
    `amm_config.trade_fee_rate = 0` and either `amm_config.creator_fee_rate = 0` OR
    `pool.enable_creator_fee = false`) and `is_creator_fee_on_input = true`,
    `CurveCalculator::swap_base_input` (`curve/calculator.rs:110`) calls
    `Fees::split_creator_fee(0, 0, 0)` → `floor_div(0, 0, 0)` → `None`!
    Even with healthy reserves (`x = 1_000_000, y = 1_000_000, input = 1_000`), ALL swaps
    in that direction permanently revert with `ErrorCode::ZeroTradingTokens`. -/
theorem counterexample_zero_fee_pool_dos_base_input :
    curveSwapBaseInput 1000 1000000 1000000 0 0 0 0 true = none := by
  decide

/-- **FINDING B-1b (Proved Counterexample — Zero-Fee Pool DoS in `swap_base_output`)**:
    The exact same division-by-zero in `Fees::split_creator_fee` (`curve/calculator.rs:180`)
    permanently bricks `CurveCalculator::swap_base_output` when `trade_fee_rate = 0`,
    effective `creator_fee_rate = 0`, and `is_creator_fee_on_input = true`. -/
theorem counterexample_zero_fee_pool_dos_base_output :
    curveSwapBaseOutput 1000 1000000 1000000 0 0 0 0 true = none := by
  decide

set_option maxRecDepth 4096 in
/-- **FINDING B-2 (Proved Counterexample — Self-Transfer Vault Drain via Token-2022 `PermanentDelegate`)**:
    `Swap<'info>` (`instructions/swap_base_input.rs:32-51`) does NOT enforce
    `input_token_account.key() != input_vault.key()`.
    If a Token-2022 mint with `permanentDelegate = some attacker` is whitelisted via
    `SupportMintAssociated` (`utils/token.rs:343`), the attacker passes `inputTokenAccount = inputVault`.
    `transfer_from_user_to_pool_vault` succeeds as a self-transfer (`inputVault.amount` does NOT increase!),
    while `transfer_from_pool_vault_to_user` drains `outputVault` into `attackerOut`,
    **breaking `PoolInvariant` (vault solvency) and decreasing `x * y`**! -/
theorem counterexample_permanent_delegate_self_transfer_drains_pool :
    ∃ (s s' : CpmmState) (act : ActionB),
      GlobalInv s ∧
      stepB s act = .ok s' ∧
      ¬ GlobalInv s' := by
  -- Concrete pubkeys
  let poolPk      : Pubkey := 1
  let cfgPk       : Pubkey := 2
  let authority   : Pubkey := 3
  let attacker    : Pubkey := 4
  let mint0Pk     : Pubkey := 10
  let mint1Pk     : Pubkey := 11
  let vault0Pk    : Pubkey := 20
  let vault1Pk    : Pubkey := 21
  let attackerOut : Pubkey := 22
  let lpMintPk    : Pubkey := 30
  let cfg : AmmConfig := {
    index               := 0
    disableCreatePool   := false
    tradeFeeRate        := 10000      -- 1%
    protocolFeeRate     := 100000     -- 10% of trade fee
    fundFeeRate         := 0
    createPoolFee       := 0
    protocolOwner       := 99
    fundOwner           := 99
    creatorFeeRate      := 0
    creatorFeeShareRate := 0
  }
  let pool : PoolState := {
    ammConfig          := cfgPk
    poolCreator        := 99
    token0Vault        := vault0Pk
    token1Vault        := vault1Pk
    lpMint             := lpMintPk
    token0Mint         := mint0Pk
    token1Mint         := mint1Pk
    token0Program      := .token2022
    token1Program      := .splToken
    status             := 0
    lpSupply           := 10000
    protocolFeesToken0 := 9000       -- vault0 has 10000, net x = 1000
    protocolFeesToken1 := 0
    fundFeesToken0     := 0
    fundFeesToken1     := 0
    creatorFeesToken0  := 0
    creatorFeesToken1  := 0
    openTime           := 0
    creatorFeeOn       := .bothToken
    enableCreatorFee   := false
  }
  let mint0 : Mint := {
    programKind     := .token2022
    mintAuthority   := none
    freezeAuthority := none
    supply          := 10000
    decimals        := 6
    isInitialized   := true
    extensions      := { permanentDelegate := some attacker }
  }
  let mint1 : Mint := {
    programKind     := .splToken
    mintAuthority   := none
    freezeAuthority := none
    supply          := 10000
    decimals        := 6
    isInitialized   := true
  }
  let v0 : TokenAccount := {
    programKind := .token2022, mint := mint0Pk, owner := authority, amount := 10000
  }
  let v1 : TokenAccount := {
    programKind := .splToken, mint := mint1Pk, owner := authority, amount := 10000
  }
  let aOut : TokenAccount := {
    programKind := .splToken, mint := mint1Pk, owner := attacker, amount := 0
  }
  let tokSt : TokenState := {
    codeDigest := 0
    features   := FeatureSet.v2
    mints      := fun k => if k = mint0Pk then some mint0 else if k = mint1Pk then some mint1 else none
    accounts   := fun k =>
      if k = vault0Pk then some v0
      else if k = vault1Pk then some v1
      else if k = attackerOut then some aOut
      else none
  }
  let s : CpmmState := {
    admin            := 99
    tokens           := tokSt
    configs          := fun k => if k = cfgPk then some cfg else none
    pools            := fun k => if k = poolPk then some pool else none
    creatorFeeShares := fun _ _ => none
    supportedMints   := fun _ => true
  }
  -- Attacker passes `inputTokenAccount = vault0Pk` (self-transfer!) with `amountIn = 10000`
  -- `protocol_fee = floor(ceil(10000 * 10000 / 1e6) * 100000 / 1e6) = 10`.
  -- With `protocolFeesToken0 = 9995` (net x = 5), after swap `protocolFeesToken0 = 10005 > 10000 = v0.amount`!
  let pool2 : PoolState := { pool with protocolFeesToken0 := 9995 }
  let s2 : CpmmState := { s with pools := fun k => if k = poolPk then some pool2 else none }
  let act : ActionB := .swapBaseInput poolPk attacker authority vault0Pk attackerOut vault0Pk vault1Pk 1 10000 1
  -- Construct the exact post-state `s'` explicitly
  let pool2' : PoolState := { pool2 with protocolFeesToken0 := 10005 }
  let v1' : TokenAccount := { v1 with amount := 10000 - 9994 }
  let aOut' : TokenAccount := { aOut with amount := 9994 }
  let tokSt1 : TokenState := tokSt.setAccount vault0Pk v0
  let tokSt2 : TokenState := (tokSt1.setAccount vault1Pk v1').setAccount attackerOut aOut'
  let s' : CpmmState := {
    s2 with
    tokens := tokSt2
    pools  := fun k => if k = poolPk then some pool2' else s2.pools k
  }
  refine ⟨s2, s', act, ?_, ?_, ?_⟩
  · -- GlobalInv s2 holds
    constructor
    · intro pk c hc
      simp only [s2, s] at hc
      split at hc
      · injection hc with hc; subst hc
        simp [ConfigInvariant, cfg, FEE_RATE_DENOMINATOR]
      · simp at hc
    · intro pk p hp
      simp only [s2] at hp
      split at hp
      · injection hp with hp; subst hp
        refine ⟨by decide, by decide, by decide, v0, v1, rfl, rfl, rfl, rfl, rfl, rfl,
          by decide, by decide, fun _ => ⟨by decide, by decide⟩⟩
      · simp at hp
  · -- stepB s2 act = .ok s'
    -- Evaluate all pure arithmetic sub-steps by `decide` / `simp`
    have hcurve : curveSwapBaseInput (10000 - getTransferFee mint0 10000) 5 10000 10000 0 100000 0 true =
        some {
          newInputVaultAmount := 9905, newOutputVaultAmount := 6,
          inputAmount := 10000, outputAmount := 9994,
          tradeFee := 100, protocolFee := 10, fundFee := 0, creatorFee := 0
        } := by decide
    have hupd : updateFees pool2 10 0 0 .zeroForOne = .ok pool2' := by
      simp [updateFees, pool2, pool2', pool, PoolState.isCreatorFeeOnInput, U64_MAX]
    have hgp : getSwapParams pool2 vault0Pk vault1Pk 10000 10000 = .ok (.zeroForOne, 5, 10000, true) := by
      unfold getSwapParams PoolState.vaultAmountWithoutFee PoolState.totalFees0 PoolState.totalFees1
        PoolState.isCreatorFeeOnInput U64_MAX
      simp [pool2, pool, vault0Pk, vault1Pk, bind, Except.bind]
    have htf0 : getTransferFee mint0 10000 = 0 := rfl
    have htf1 : getTransferFee mint1 9994 = 0 := rfl
    have hsw : swapEnabled pool2.status = true := by decide
    have ht1 : transferChecked tokSt .token2022 vault0Pk mint0Pk vault0Pk attacker true 10000 6 =
        .ok {
          newState := tokSt1, amountDebited := 10000, feeWithheld := 0,
          amountDelivered := 10000, triggeredHookProg := none
        } := by
      unfold transferChecked
      simp only [tokSt, mint0, v0, authorizeDebit, tokSt1, vault0Pk, mint0Pk, attacker,
        authority, MAX_U64]
      rfl
    have ht2 : transferChecked tokSt1 .splToken vault1Pk mint1Pk attackerOut authority true 9994 6 =
        .ok {
          newState := tokSt2, amountDebited := 9994, feeWithheld := 0,
          amountDelivered := 9994, triggeredHookProg := none
        } := by
      have hm1 : tokSt1.mints mint1Pk = some mint1 := rfl
      have hv1' : tokSt1.accounts vault1Pk = some v1 := by
        simp [tokSt1, tokSt, TokenState.setAccount, vault0Pk, vault1Pk]
      have haOut' : tokSt1.accounts attackerOut = some aOut := by
        simp [tokSt1, tokSt, TokenState.setAccount, vault0Pk, vault1Pk, attackerOut]
      unfold transferChecked
      rw [hm1, hv1', haOut']
      simp [mint1, v1, aOut, authorizeDebit, vault1Pk, mint1Pk, attackerOut, authority, MAX_U64,
        tokSt2, v1', aOut']
    unfold stepB
    dsimp only [act, s2, s, bind, Except.bind]
    have hpool2 : (if poolPk = poolPk then some pool2 else none) = some pool2 := ite_eq_left rfl
    have hcfg : (if pool2.ammConfig = cfgPk then some cfg else none) = some cfg := ite_eq_left rfl
    have hv0a : tokSt.accounts vault0Pk = some v0 := rfl
    have hv1a : tokSt.accounts vault1Pk = some v1 := by simp [tokSt, vault0Pk, vault1Pk]
    have hm0a : tokSt.mints v0.mint = some mint0 := rfl
    have hm1a : tokSt.mints v1.mint = some mint1 := by simp [tokSt, v1, mint0Pk, mint1Pk]
    rw [hpool2]; dsimp only
    rw [hcfg]; dsimp only
    rw [hsw]
    have hopen : (!true || decide (1 < pool2.openTime)) = false := by decide
    rw [hopen]
    rw [ite_eq_right (by decide : ¬ (false = true))]
    rw [hv0a]; dsimp only
    have hv0u : v0.amount ≤ U64_MAX := by decide
    rw [ite_eq_left hv0u]
    rw [hv1a]; dsimp only
    have hv1u : v1.amount ≤ U64_MAX := by decide
    rw [ite_eq_left hv1u]
    rw [hm0a]; dsimp only
    rw [hm1a]; dsimp only
    have hamtu : ¬ (10000 > U64_MAX) := by decide
    rw [ite_eq_right hamtu]
    rw [htf0]
    have hactnz : ¬ (10000 - 0 = 0) := by decide
    rw [ite_eq_right hactnz]
    rw [hgp]; dsimp only
    have hadj : adjustCreatorFeeRate pool2 cfg.creatorFeeRate = 0 := rfl
    rw [hadj]
    have hcurve' : curveSwapBaseInput (10000 - 0) 5 10000 cfg.tradeFeeRate 0 cfg.protocolFeeRate cfg.fundFeeRate true =
        some {
          newInputVaultAmount := 9905, newOutputVaultAmount := 6,
          inputAmount := 10000, outputAmount := 9994,
          tradeFee := 100, protocolFee := 10, fundFee := 0, creatorFee := 0
        } := hcurve
    rw [hcurve']; dsimp only
    have hb1 : (decide (10000 > U64_MAX) || decide (9994 > U64_MAX) ||
        decide (10 > U64_MAX) || decide (0 > U64_MAX) || decide (0 > U64_MAX)) = false := by decide
    rw [hb1]
    rw [ite_eq_right (by decide : ¬ (false = true))]
    rw [ite_eq_right (by decide : ¬ (10000 ≠ 10000 - 0))]
    rw [htf1]
    rw [ite_eq_right (by decide : ¬ (0 > 9994))]
    rw [ite_eq_right (by decide : ¬ (9994 - 0 = 0))]
    rw [ite_eq_right (by decide : ¬ (9994 - 0 < 1))]
    rw [ite_eq_right (by decide : ¬ (9905 * 6 < 5 * 10000))]
    rw [hupd]; dsimp only
    have ht1' : liftTokenResult (transferChecked tokSt v0.programKind vault0Pk v0.mint vault0Pk attacker true 10000 mint0.decimals) =
        .ok { newState := tokSt1, amountDebited := 10000, feeWithheld := 0,
              amountDelivered := 10000, triggeredHookProg := none } := by
      unfold liftTokenResult; rw [ht1]
    rw [ht1']; dsimp only
    have ht2' : liftTokenResult (transferChecked tokSt1 v1.programKind vault1Pk v1.mint attackerOut authority true 9994 mint1.decimals) =
        .ok { newState := tokSt2, amountDebited := 9994, feeWithheld := 0,
              amountDelivered := 9994, triggeredHookProg := none } := by
      unfold liftTokenResult; rw [ht2]
    rw [ht2']
  · -- ¬ GlobalInv s': vault0Pk.amount stays 10000, while protocolFeesToken0 = 10005 > 10000!
    intro hinv
    have hpool := hinv.2 poolPk pool2' (by simp [s'])
    rcases hpool with ⟨_, _, _, v0', _, hv0', _, _, _, _, _, hsolv0, _, _⟩
    simp only [s', tokSt2, tokSt1, tokSt, TokenState.setAccount, vault0Pk, vault1Pk, attackerOut,
      pool2', pool2, pool] at hv0'
    injection hv0' with hv0'
    subst hv0'
    simp [PoolState.totalFees0, pool2', pool2, pool, v0] at hsolv0

/-! ### 8. Pure Curve & Fee Arithmetic Lemmas (0 `sorry`) -/

theorem floorDiv_some_iff {a num den q : Nat} (h : floorDiv a num den = some q) :
    den > 0 ∧ a * num ≤ U128_MAX ∧ q = (a * num) / den := by
  unfold floorDiv u128Mul u128Div at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h
  · split at h
    · simp_all; omega
    · simp at h

theorem protocol_plus_fund_le_trade_fee
    {tFee pRate fRate pFee fFee : Nat}
    (hRate : pRate + fRate ≤ FEE_RATE_DENOMINATOR)
    (hp : protocolFee tFee pRate = some pFee)
    (hf : fundFee tFee fRate = some fFee) :
    pFee + fFee ≤ tFee := by
  have ⟨_, _, hpeq⟩ := floorDiv_some_iff hp
  have ⟨_, _, hfeq⟩ := floorDiv_some_iff hf
  rw [hpeq, hfeq]
  have hden : FEE_RATE_DENOMINATOR > 0 := by unfold FEE_RATE_DENOMINATOR; omega
  have h1 : (tFee * pRate) / FEE_RATE_DENOMINATOR + (tFee * fRate) / FEE_RATE_DENOMINATOR
      ≤ (tFee * pRate + tFee * fRate) / FEE_RATE_DENOMINATOR := by
    have ha := Nat.div_add_mod (tFee * pRate) FEE_RATE_DENOMINATOR
    have hb := Nat.div_add_mod (tFee * fRate) FEE_RATE_DENOMINATOR
    have hmul : FEE_RATE_DENOMINATOR *
        ((tFee * pRate) / FEE_RATE_DENOMINATOR + (tFee * fRate) / FEE_RATE_DENOMINATOR)
        ≤ tFee * pRate + tFee * fRate := by
      rw [Nat.mul_add]; omega
    exact (Nat.le_div_iff_mul_le hden).mpr (by rw [Nat.mul_comm]; exact hmul)
  have h2 : tFee * pRate + tFee * fRate ≤ tFee * FEE_RATE_DENOMINATOR := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left tFee hRate
  have h3 : (tFee * pRate + tFee * fRate) / FEE_RATE_DENOMINATOR
      ≤ (tFee * FEE_RATE_DENOMINATOR) / FEE_RATE_DENOMINATOR := Nat.div_le_div_right h2
  rw [Nat.mul_div_cancel _ hden] at h3
  omega

/-- Constant-product conservation for `swap_base_input_without_fees`:
    `dy = floor(dx * y / (x + dx))` implies `(x + dx) * (y - dy) ≥ x * y` and `x > 0 ∧ y > 0 → dy < y`. -/
theorem swapBaseInputWithoutFees_sound
    {dx x y dy : Nat}
    (h : swapBaseInputWithoutFees dx x y = some dy) :
    dy ≤ y ∧ (x + dx) * (y - dy) ≥ x * y ∧ (x > 0 → y > 0 → dy < y) := by
  unfold swapBaseInputWithoutFees u128Mul u128Add u128Div at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp only [Option.bind_some] at h
    split at h
    · simp only [Option.bind_some] at h
      split at h
      · simp at h
      · injection h with h; subst h
        have hpos : x + dx > 0 := by omega
        have hdy_le_y : (dx * y) / (x + dx) ≤ y := by
          have h1 : dx * y ≤ (x + dx) * y := Nat.mul_le_mul_right y (by omega)
          have h2 : dx * y ≤ y * (x + dx) := by rw [Nat.mul_comm y]; exact h1
          exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by omega)
        have hk : (x + dx) * (y - (dx * y) / (x + dx)) ≥ x * y := by
          have hmul_le : (x + dx) * ((dx * y) / (x + dx)) ≤ dx * y := Nat.mul_div_le (dx * y) (x + dx)
          have hsub : (x + dx) * (y - (dx * y) / (x + dx)) =
              (x + dx) * y - (x + dx) * ((dx * y) / (x + dx)) := Nat.mul_sub_left_distrib _ _ _
          rw [hsub, Nat.add_mul]
          omega
        refine ⟨hdy_le_y, hk, ?_⟩
        intro hx hy
        have hstrict : dx * y < (x + dx) * y := by
          rw [Nat.add_mul]
          have : x * y > 0 := Nat.mul_pos hx hy
          omega
        have hstrict' : dx * y < y * (x + dx) := by rw [Nat.mul_comm y]; exact hstrict
        exact (Nat.div_lt_iff_lt_mul hpos).mpr hstrict'
    · simp at h
  · simp at h

/-- Constant-product conservation for `swap_base_output_without_fees`:
    `dx = ceil(x * dy / (y - dy))` implies `dy < y` and `(x + dx) * (y - dy) ≥ x * y`. -/
theorem swapBaseOutputWithoutFees_sound
    {dy x y dx : Nat}
    (h : swapBaseOutputWithoutFees dy x y = some dx) :
    dy < y ∧ (x + dx) * (y - dy) ≥ x * y := by
  unfold swapBaseOutputWithoutFees checkedCeilDiv u128Mul u128Sub u128Add at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp only [Option.bind_some] at h
    split at h
    · simp only [Option.bind_some] at h
      split at h
      · simp at h
      · have hpos : y - dy > 0 := by omega
        have hdy_lt : dy < y := by omega
        have hdiv := Nat.div_add_mod (x * dy) (y - dy)
        have hmod_lt := Nat.mod_lt (x * dy) hpos
        split at h
        · split at h
          · injection h with h; subst h
            have hge : (y - dy) * ((x * dy) / (y - dy) + 1) ≥ x * dy := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            have hge' : ((x * dy) / (y - dy) + 1) * (y - dy) ≥ x * dy := by
              rw [Nat.mul_comm]; exact hge
            have hexp : (x + ((x * dy) / (y - dy) + 1)) * (y - dy) =
                x * (y - dy) + ((x * dy) / (y - dy) + 1) * (y - dy) := Nat.add_mul _ _ _
            have hsub : x * (y - dy) = x * y - x * dy := Nat.mul_sub_left_distrib _ _ _
            have hle : x * dy ≤ x * y := Nat.mul_le_mul_left x (Nat.le_of_lt hdy_lt)
            exact ⟨hdy_lt, by omega⟩
          · simp at h
        · injection h with h; subst h
          have hrem0 : (x * dy) % (y - dy) = 0 := by omega
          have heq : (y - dy) * ((x * dy) / (y - dy)) = x * dy := by omega
          have heq' : ((x * dy) / (y - dy)) * (y - dy) = x * dy := by rw [Nat.mul_comm]; exact heq
          have hexp : (x + (x * dy) / (y - dy)) * (y - dy) =
              x * (y - dy) + ((x * dy) / (y - dy)) * (y - dy) := Nat.add_mul _ _ _
          have hsub : x * (y - dy) = x * y - x * dy := Nat.mul_sub_left_distrib _ _ _
          have hle : x * dy ≤ x * y := Nat.mul_le_mul_left x (Nat.le_of_lt hdy_lt)
          exact ⟨hdy_lt, by omega⟩
    · simp at h
  · simp at h

theorem u128Add_eq_some {a b c : Nat} (h : u128Add a b = some c) : a + b ≤ U128_MAX ∧ c = a + b := by
  unfold u128Add at h; split at h
  · injection h with h; exact ⟨by assumption, h.symm⟩
  · simp at h

theorem u128Sub_eq_some {a b c : Nat} (h : u128Sub a b = some c) : b ≤ a ∧ c = a - b := by
  unfold u128Sub at h; split at h
  · injection h with h; exact ⟨by assumption, h.symm⟩
  · simp at h

/-- **Main Curve Soundness Theorem for `swap_base_input`**:
    For ALL fee configurations satisfying `pRate + fRate ≤ FEE_RATE_DENOMINATOR`,
    and BOTH `isCreatorFeeOnInput = true` and `false`:
    1. Constant product is preserved: `newIn * newOut ≥ x * y`.
    2. Input reserve accounting:
       - If `isCreatorFeeOnInput = true`:  `protocolFee + fundFee + creatorFee + (newIn - x) ≤ inputAmount`
       - If `isCreatorFeeOnInput = false`: `protocolFee + fundFee + (newIn - x) ≤ inputAmount`
    3. Output reserve accounting:
       - If `isCreatorFeeOnInput = true`:  `outputAmount + newOut = y`
       - If `isCreatorFeeOnInput = false`: `outputAmount + creatorFee + newOut = y`
    4. Non-depletion: `x > 0 ∧ y > 0 → newOut > 0` and `newIn ≥ x`. -/
theorem curveSwapBaseInput_sound
    {amountIn x y tRate cRate pRate fRate : Nat} {onInput : Bool} {res : SwapResult}
    (hpf : pRate + fRate ≤ FEE_RATE_DENOMINATOR)
    (h   : curveSwapBaseInput amountIn x y tRate cRate pRate fRate onInput = some res) :
    res.newInputVaultAmount * res.newOutputVaultAmount ≥ x * y ∧
    res.newInputVaultAmount ≥ x ∧
    res.newOutputVaultAmount ≤ y ∧
    (x > 0 → y > 0 → res.newOutputVaultAmount > 0) ∧
    (onInput = true →
      res.protocolFee + res.fundFee + res.creatorFee + (res.newInputVaultAmount - x) ≤ res.inputAmount ∧
      res.outputAmount + res.newOutputVaultAmount = y) ∧
    (onInput = false →
      res.protocolFee + res.fundFee + (res.newInputVaultAmount - x) ≤ res.inputAmount ∧
      res.outputAmount + res.creatorFee + res.newOutputVaultAmount = y) := by
  unfold curveSwapBaseInput at h
  cases onInput
  · -- isCreatorFeeOnInput = false
    simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
    cases ht : tradingFee amountIn tRate with
    | none => simp [ht] at h
    | some tFee =>
      simp only [ht, Option.bind_some] at h
      cases hsub : u128Sub amountIn tFee with
      | none => simp [hsub] at h
      | some lessFees =>
        simp only [hsub, Option.bind_some] at h
        cases hp : protocolFee tFee pRate with
        | none => simp [hp] at h
        | some pFee =>
          simp only [hp, Option.bind_some] at h
          cases hf : fundFee tFee fRate with
          | none => simp [hf] at h
          | some fFee =>
            simp only [hf, Option.bind_some] at h
            cases hsw : swapBaseInputWithoutFees lessFees x y with
            | none => simp [hsw] at h
            | some outSwapped =>
              simp only [hsw, Option.bind_some] at h
              cases hc : creatorFee outSwapped cRate with
              | none => simp [hc] at h
              | some cFee =>
                simp only [hc, Option.bind_some] at h
                cases hsubOut : u128Sub outSwapped cFee with
                | none => simp [hsubOut] at h
                | some outAmt =>
                  simp only [hsubOut, Option.bind_some] at h
                  cases hnewIn : u128Add x lessFees with
                  | none => simp [hnewIn] at h
                  | some newIn =>
                    simp only [hnewIn, Option.bind_some] at h
                    cases hnewOut : u128Sub y outSwapped with
                    | none => simp [hnewOut] at h
                    | some newOut =>
                      simp only [hnewOut, Option.bind_some, Option.some.injEq] at h
                      subst h
                      have ⟨_, hsubEq⟩ := u128Sub_eq_some hsub
                      have ⟨_, hsubOutEq⟩ := u128Sub_eq_some hsubOut
                      have ⟨_, hnewInEq⟩ := u128Add_eq_some hnewIn
                      have ⟨_, hnewOutEq⟩ := u128Sub_eq_some hnewOut
                      have hpfLe := protocol_plus_fund_le_trade_fee hpf hp hf
                      have ⟨hdyLe, hk, hdyLt⟩ := swapBaseInputWithoutFees_sound hsw
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                      · simp only; rw [hnewInEq, hnewOutEq]; exact hk
                      · simp only; omega
                      · simp only; omega
                      · intro hx hy; have := hdyLt hx hy; simp only; omega
                      · intro hfalse; cases hfalse
                      · intro _; simp only; constructor <;> omega
  · -- isCreatorFeeOnInput = true
    simp only [↓reduceIte, Option.bind_eq_bind] at h
    split at h
    · simp at h
    · cases ht : tradingFee amountIn (tRate + cRate) with
      | none => simp [ht] at h
      | some totalFee =>
        simp only [ht, Option.bind_some] at h
        cases hsc : splitCreatorFee totalFee tRate cRate with
        | none => simp [hsc] at h
        | some cFee =>
          simp only [hsc, Option.bind_some] at h
          split at h
          · simp at h
          · cases hsub : u128Sub amountIn totalFee with
            | none => simp [hsub] at h
            | some lessFees =>
              simp only [hsub, Option.bind_some] at h
              cases hp : protocolFee (totalFee - cFee) pRate with
              | none => simp [hp] at h
              | some pFee =>
                simp only [hp, Option.bind_some] at h
                cases hf : fundFee (totalFee - cFee) fRate with
                | none => simp [hf] at h
                | some fFee =>
                  simp only [hf, Option.bind_some] at h
                  cases hsw : swapBaseInputWithoutFees lessFees x y with
                  | none => simp [hsw] at h
                  | some outSwapped =>
                    simp only [hsw, Option.bind_some] at h
                    cases hnewIn : u128Add x lessFees with
                    | none => simp [hnewIn] at h
                    | some newIn =>
                      simp only [hnewIn, Option.bind_some] at h
                      cases hnewOut : u128Sub y outSwapped with
                      | none => simp [hnewOut] at h
                      | some newOut =>
                        simp only [hnewOut, Option.bind_some, Option.some.injEq] at h
                        subst h
                        have ⟨_, hsubEq⟩ := u128Sub_eq_some hsub
                        have ⟨_, hnewInEq⟩ := u128Add_eq_some hnewIn
                        have ⟨_, hnewOutEq⟩ := u128Sub_eq_some hnewOut
                        have hpfLe := protocol_plus_fund_le_trade_fee hpf hp hf
                        have ⟨hdyLe, hk, hdyLt⟩ := swapBaseInputWithoutFees_sound hsw
                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                        · simp only; rw [hnewInEq, hnewOutEq]; exact hk
                        · simp only; omega
                        · simp only; omega
                        · intro hx hy; have := hdyLt hx hy; simp only; omega
                        · intro _; simp only; constructor <;> omega
                        · intro hfalse; cases hfalse

/-- **Main Curve Soundness Theorem for `swap_base_output`**:
    For ALL fee configurations satisfying `pRate + fRate ≤ FEE_RATE_DENOMINATOR`,
    and BOTH `isCreatorFeeOnInput = true` and `false`:
    1. Constant product is preserved: `newIn * newOut ≥ x * y`.
    2. Input reserve accounting:
       - If `isCreatorFeeOnInput = true`:  `protocolFee + fundFee + creatorFee + (newIn - x) ≤ inputAmount`
       - If `isCreatorFeeOnInput = false`: `protocolFee + fundFee + (newIn - x) ≤ inputAmount`
    3. Output reserve accounting:
       - If `isCreatorFeeOnInput = true`:  `outputAmount + newOut = y`
       - If `isCreatorFeeOnInput = false`: `outputAmount + creatorFee + newOut = y`
    4. Non-depletion: `newOut > 0` unconditionally (since `actualOutputAmount < y`) and `newIn ≥ x`. -/
theorem curveSwapBaseOutput_sound
    {amountOut x y tRate cRate pRate fRate : Nat} {onInput : Bool} {res : SwapResult}
    (hpf : pRate + fRate ≤ FEE_RATE_DENOMINATOR)
    (h   : curveSwapBaseOutput amountOut x y tRate cRate pRate fRate onInput = some res) :
    res.newInputVaultAmount * res.newOutputVaultAmount ≥ x * y ∧
    res.newInputVaultAmount ≥ x ∧
    res.newOutputVaultAmount ≤ y ∧
    res.newOutputVaultAmount > 0 ∧
    (onInput = true →
      res.protocolFee + res.fundFee + res.creatorFee + (res.newInputVaultAmount - x) ≤ res.inputAmount ∧
      res.outputAmount + res.newOutputVaultAmount = y) ∧
    (onInput = false →
      res.protocolFee + res.fundFee + (res.newInputVaultAmount - x) ≤ res.inputAmount ∧
      res.outputAmount + res.creatorFee + res.newOutputVaultAmount = y) := by
  unfold curveSwapBaseOutput at h
  cases onInput
  · -- isCreatorFeeOnInput = false
    simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
    cases houtPre : calculatePreFeeAmount amountOut cRate with
    | none => simp [houtPre] at h
    | some outWithC =>
      simp only [houtPre, Option.bind_some] at h
      split at h
      · simp at h
      · cases hsw : swapBaseOutputWithoutFees outWithC x y with
        | none => simp [hsw] at h
        | some inSwapped =>
          simp only [hsw, Option.bind_some] at h
          cases hinPre : calculatePreFeeAmount inSwapped tRate with
          | none => simp [hinPre] at h
          | some inWithFee =>
            simp only [hinPre, Option.bind_some] at h
            split at h
            · simp at h
            · cases hp : protocolFee (inWithFee - inSwapped) pRate with
              | none => simp [hp] at h
              | some pFee =>
                simp only [hp, Option.bind_some] at h
                cases hf : fundFee (inWithFee - inSwapped) fRate with
                | none => simp [hf] at h
                | some fFee =>
                  simp only [hf, Option.bind_some] at h
                  cases hnewIn : u128Add x inSwapped with
                  | none => simp [hnewIn] at h
                  | some newIn =>
                    simp only [hnewIn, Option.bind_some] at h
                    cases hnewOut : u128Sub y outWithC with
                    | none => simp [hnewOut] at h
                    | some newOut =>
                      simp only [hnewOut, Option.bind_some, Option.some.injEq] at h
                      subst h
                      have ⟨_, hnewInEq⟩ := u128Add_eq_some hnewIn
                      have ⟨_, hnewOutEq⟩ := u128Sub_eq_some hnewOut
                      have hpfLe := protocol_plus_fund_le_trade_fee hpf hp hf
                      have ⟨hdyLt, hk⟩ := swapBaseOutputWithoutFees_sound hsw
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                      · simp only; rw [hnewInEq, hnewOutEq]; exact hk
                      · simp only; omega
                      · simp only; omega
                      · simp only; omega
                      · intro hfalse; cases hfalse
                      · intro _; simp only; constructor <;> omega
  · -- isCreatorFeeOnInput = true
    simp only [↓reduceIte, Option.bind_eq_bind] at h
    cases hsw : swapBaseOutputWithoutFees amountOut x y with
    | none => simp [hsw] at h
    | some inSwapped =>
      simp only [hsw, Option.bind_some] at h
      split at h
      · simp at h
      · cases hinPre : calculatePreFeeAmount inSwapped (tRate + cRate) with
        | none => simp [hinPre] at h
        | some inWithFee =>
          simp only [hinPre, Option.bind_some] at h
          split at h
          · simp at h
          · cases hsc : splitCreatorFee (inWithFee - inSwapped) tRate cRate with
            | none => simp [hsc] at h
            | some cFee =>
              simp only [hsc, Option.bind_some] at h
              split at h
              · simp at h
              · cases hp : protocolFee (inWithFee - inSwapped - cFee) pRate with
                | none => simp [hp] at h
                | some pFee =>
                  simp only [hp, Option.bind_some] at h
                  cases hf : fundFee (inWithFee - inSwapped - cFee) fRate with
                  | none => simp [hf] at h
                  | some fFee =>
                    simp only [hf, Option.bind_some] at h
                    cases hnewIn : u128Add x inSwapped with
                    | none => simp [hnewIn] at h
                    | some newIn =>
                      simp only [hnewIn, Option.bind_some] at h
                      cases hnewOut : u128Sub y amountOut with
                      | none => simp [hnewOut] at h
                      | some newOut =>
                        simp only [hnewOut, Option.bind_some, Option.some.injEq] at h
                        subst h
                        have ⟨_, hnewInEq⟩ := u128Add_eq_some hnewIn
                        have ⟨_, hnewOutEq⟩ := u128Sub_eq_some hnewOut
                        have hpfLe := protocol_plus_fund_le_trade_fee hpf hp hf
                        have ⟨hdyLt, hk⟩ := swapBaseOutputWithoutFees_sound hsw
                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                        · simp only; rw [hnewInEq, hnewOutEq]; exact hk
                        · simp only; omega
                        · simp only; omega
                        · simp only; omega
                        · intro _; simp only; constructor <;> omega
                        · intro hfalse; cases hfalse

/-! ### 9. Token-2022 Transfer Fee Exactness Lemmas -/

/-- `getTransferInverseFee` guarantees that `getTransferFee mint (post + fee) = fee`,
    EVEN in the `feeBps = MAX_FEE_BASIS_POINTS` (100% fee) branch! -/
theorem getTransferInverseFee_exact_delivery
    {mint : Mint} {post fee : Nat}
    (hpost : post > 0)
    (hinv  : getTransferInverseFee mint post = .ok fee) :
    getTransferFee mint (post + fee) = fee := by
  unfold getTransferInverseFee at hinv
  unfold getTransferFee
  cases hk : mint.programKind
  · simp [hk] at hinv; subst hinv; rfl
  · simp only [hk] at hinv ⊢
    split at hinv
    · simp at hinv
    · cases htf : mint.extensions.transferFee with
      | none => simp [htf] at hinv; subst hinv; rfl
      | some cfg =>
        simp only [htf] at hinv ⊢
        split at hinv
        · -- `cfg.feeBps = MAX_FEE_BPS` (100% fee branch!)
          rename_i hmax
          injection hinv with hfee; subst hfee
          have hbps : cfg.feeBps ≠ 0 := by unfold MAX_FEE_BPS at hmax; omega
          have hsum : post + cfg.maxFee ≠ 0 := by omega
          simp [calculateTransferFee, hmax]
          omega
        · split at hinv
          · simp at hinv
          · split at hinv
            · rename_i hzero
              injection hinv with hfee; subst hfee
              unfold calculateTransferFee
              simp [hzero]
            · split at hinv
              · simp at hinv
              · split at hinv
                · simp at hinv
                · injection hinv with hfee; subst hfee
                  rename_i _ _ _ _ hmatch
                  have : ¬ (Nat.min ((post * MAX_FEE_BPS + (MAX_FEE_BPS - cfg.feeBps) - 1) / (MAX_FEE_BPS - cfg.feeBps) - post) cfg.maxFee ≠
                      calculateTransferFee cfg (post + Nat.min ((post * MAX_FEE_BPS + (MAX_FEE_BPS - cfg.feeBps) - 1) / (MAX_FEE_BPS - cfg.feeBps) - post) cfg.maxFee)) := hmatch
                  exact (Decidable.not_not.mp this).symm

/-- Single canonical decomposition of `transferChecked = .ok out`. -/
theorem transferChecked_ok_decomp
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    ∃ mint src dst newDel,
      st.mints mintPk = some mint ∧
      st.accounts srcPk = some src ∧
      st.accounts dstPk = some dst ∧
      mint.programKind = kind ∧
      src.amount ≥ amount ∧
      out.newState.mints = st.mints ∧
      let fee := getTransferFee mint amount
      fee ≤ amount ∧
      ((srcPk = dstPk ∧
        out.newState = st.setAccount srcPk {
          src with
          amount          := src.amount - fee
          withheldFees    := src.withheldFees + fee
          delegatedAmount := match newDel with | some d => d | none => src.delegatedAmount
        }) ∨
       (srcPk ≠ dstPk ∧
        dst.amount + (amount - fee) ≤ U64_MAX ∧
        out.newState = (st.setAccount srcPk {
          src with
          amount          := src.amount - amount
          delegatedAmount := match newDel with | some d => d | none => src.delegatedAmount
        }).setAccount dstPk {
          dst with
          amount       := dst.amount + (amount - fee)
          withheldFees := dst.withheldFees + fee
        })) := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => rw [hm] at h; cases h
  | some mint =>
    cases hsrc : st.accounts srcPk with
    | none => rw [hm, hsrc] at h; cases h
    | some src =>
      cases hdst : st.accounts dstPk with
      | none => rw [hm, hsrc, hdst] at h; cases h
      | some dst =>
        rw [hm, hsrc, hdst] at h; dsimp only at h
        by_cases h1 : (!mint.isInitialized || src.state = .uninitialized || dst.state = .uninitialized) = true
        · rw [ite_eq_left h1] at h; cases h
        rw [ite_eq_right h1] at h
        by_cases h2 : (mint.programKind ≠ kind || src.programKind ≠ kind || dst.programKind ≠ kind) = true
        · rw [ite_eq_left h2] at h; cases h
        rw [ite_eq_right h2] at h
        have hmk : mint.programKind = kind := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
          exact Decidable.not_not.mp h2.1.1
        by_cases h3 : (src.mint ≠ mintPk || dst.mint ≠ mintPk) = true
        · rw [ite_eq_left h3] at h; cases h
        rw [ite_eq_right h3] at h
        by_cases h4 : mint.decimals ≠ dec
        · rw [ite_eq_left h4] at h; cases h
        rw [ite_eq_right h4] at h
        by_cases h5 : (src.state = .frozen || dst.state = .frozen) = true
        · rw [ite_eq_left h5] at h; cases h
        rw [ite_eq_right h5] at h
        by_cases h6 : (kind = .token2022 && mint.extensions.nonTransferable) = true
        · rw [ite_eq_left h6] at h; cases h
        rw [ite_eq_right h6] at h
        by_cases h7 : src.amount < amount
        · rw [ite_eq_left h7] at h; cases h
        rw [ite_eq_right h7] at h
        cases hauth : authorizeDebit mint src authPk isSig amount with
        | error e => rw [hauth] at h; cases h
        | ok newDel =>
          rw [hauth] at h; dsimp only at h
          have hfeeLe : getTransferFee mint amount ≤ amount := by
            unfold getTransferFee
            cases mint.programKind <;> cases mint.extensions.transferFee <;> simp
            exact calculateTransferFee_le_amount _ _
          have hmk' := hmk
          cases kind
          · -- splToken
            have hfee0 : getTransferFee mint amount = 0 := by
              unfold getTransferFee; rw [hmk']
            dsimp only at h
            by_cases hsd : srcPk = dstPk
            · rw [ite_eq_left hsd] at h
              injection h with h; subst h
              exact ⟨mint, src, dst, newDel, rfl, rfl, rfl, hmk, by omega, rfl, hfeeLe,
                Or.inl ⟨hsd, by simp only [hfee0]; rfl⟩⟩
            · rw [ite_eq_right hsd] at h
              by_cases hov : dst.amount + (amount - 0) > MAX_U64
              · rw [ite_eq_left hov] at h; cases h
              rw [ite_eq_right hov] at h
              injection h with h; subst h
              refine ⟨mint, src, dst, newDel, rfl, rfl, rfl, hmk, by omega, rfl, hfeeLe,
                Or.inr ⟨hsd, ?_, by simp only [hfee0]; rfl⟩⟩
              rw [hfee0]; unfold U64_MAX MAX_U64 at *; omega
          · -- token2022
            cases htf : mint.extensions.transferFee with
            | none =>
              have hfee0 : getTransferFee mint amount = 0 := by
                unfold getTransferFee; rw [hmk', htf]
              rw [htf] at h; dsimp only at h
              by_cases hsd : srcPk = dstPk
              · rw [ite_eq_left hsd] at h
                injection h with h; subst h
                exact ⟨mint, src, dst, newDel, rfl, rfl, rfl, hmk, by omega, rfl, hfeeLe,
                  Or.inl ⟨hsd, by simp only [hfee0]; rfl⟩⟩
              · rw [ite_eq_right hsd] at h
                by_cases hov : dst.amount + (amount - 0) > MAX_U64
                · rw [ite_eq_left hov] at h; cases h
                rw [ite_eq_right hov] at h
                injection h with h; subst h
                refine ⟨mint, src, dst, newDel, rfl, rfl, rfl, hmk, by omega, rfl, hfeeLe,
                  Or.inr ⟨hsd, ?_, by simp only [hfee0]; rfl⟩⟩
                rw [hfee0]; unfold U64_MAX MAX_U64 at *; omega
            | some cfg =>
              have hfeeC : getTransferFee mint amount = calculateTransferFee cfg amount := by
                unfold getTransferFee; rw [hmk', htf]
              rw [htf] at h; dsimp only at h
              by_cases hsd : srcPk = dstPk
              · rw [ite_eq_left hsd] at h
                injection h with h; subst h
                exact ⟨mint, src, dst, newDel, rfl, rfl, rfl, hmk, by omega, rfl, hfeeLe,
                  Or.inl ⟨hsd, by simp only [hfeeC]; rfl⟩⟩
              · rw [ite_eq_right hsd] at h
                by_cases hov : dst.amount + (amount - calculateTransferFee cfg amount) > MAX_U64
                · rw [ite_eq_left hov] at h; cases h
                rw [ite_eq_right hov] at h
                injection h with h; subst h
                refine ⟨mint, src, dst, newDel, rfl, rfl, rfl, hmk, by omega, rfl, hfeeLe,
                  Or.inr ⟨hsd, ?_, by simp only [hfeeC]; rfl⟩⟩
                rw [hfeeC]; unfold U64_MAX MAX_U64 at *; omega

/-- Extract exact post-transfer vault balances from `transferChecked` when `srcPk ≠ dstPk`. -/
theorem transferChecked_distinct_updates
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    {mint : Mint} {src dst : TokenAccount}
    (hm   : st.mints mintPk = some mint)
    (hsrc : st.accounts srcPk = some src)
    (hdst : st.accounts dstPk = some dst)
    (hne  : srcPk ≠ dstPk)
    (h    : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    let fee := getTransferFee mint amount
    fee ≤ amount ∧
    dst.amount + (amount - fee) ≤ U64_MAX ∧
    (∃ src', out.newState.accounts srcPk = some src' ∧
      src'.mint = src.mint ∧ src'.programKind = src.programKind ∧
      src'.amount = src.amount - amount) ∧
    (∃ dst', out.newState.accounts dstPk = some dst' ∧
      dst'.mint = dst.mint ∧ dst'.programKind = dst.programKind ∧
      dst'.amount = dst.amount + (amount - fee)) ∧
    (∀ k, k ≠ srcPk → k ≠ dstPk → out.newState.accounts k = st.accounts k) := by
  rcases transferChecked_ok_decomp h with
    ⟨mint', src', dst', newDel, hm', hsrc', hdst', _, _, _, hfeeLe, ⟨hsd, _⟩ | ⟨_, hov, hst⟩⟩
  · exact absurd hsd hne
  · rw [hm] at hm'; injection hm' with hm'; subst hm'
    rw [hsrc] at hsrc'; injection hsrc' with hsrc'; subst hsrc'
    rw [hdst] at hdst'; injection hdst' with hdst'; subst hdst'
    refine ⟨hfeeLe, hov, ?_, ?_, ?_⟩
    · refine ⟨{ src with
          amount := src.amount - amount
          delegatedAmount := match newDel with | some d => d | none => src.delegatedAmount },
        ?_, rfl, rfl, rfl⟩
      simp [hst, TokenState.setAccount, hne]; cases newDel <;> rfl
    · refine ⟨{ dst with
          amount := dst.amount + (amount - getTransferFee mint amount)
          withheldFees := dst.withheldFees + getTransferFee mint amount },
        ?_, rfl, rfl, rfl⟩
      simp [hst, TokenState.setAccount]
    · intro k hk1 hk2; simp [hst, TokenState.setAccount, hk1, hk2]

/-- Extract exact post-transfer vault balance from `transferChecked` for `srcPk` even if `srcPk = dstPk`
    (for `transfer_from_pool_vault_to_user`, self-transfer leaves `src.amount - fee ≥ src.amount - amount`!). -/
theorem transferChecked_src_ge_sub
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    {mint : Mint} {src : TokenAccount}
    (hm   : st.mints mintPk = some mint)
    (hsrc : st.accounts srcPk = some src)
    (h    : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    src.amount ≥ amount ∧
    (∃ src', out.newState.accounts srcPk = some src' ∧
      src'.mint = src.mint ∧ src'.programKind = src.programKind ∧
      src'.amount ≥ src.amount - amount ∧ src'.amount ≤ src.amount) ∧
    (∀ k, k ≠ srcPk → k ≠ dstPk → out.newState.accounts k = st.accounts k) := by
  rcases transferChecked_ok_decomp h with
    ⟨mint', src', dst', newDel, hm', hsrc', _, _, hfunds, _, hfeeLe, ⟨hsd, hst⟩ | ⟨hne, _, hst⟩⟩
  · rw [hm] at hm'; injection hm' with hm'; subst hm'
    rw [hsrc] at hsrc'; injection hsrc' with hsrc'; subst hsrc'
    refine ⟨hfunds, ⟨{ src with
          amount := src.amount - getTransferFee mint amount
          withheldFees := src.withheldFees + getTransferFee mint amount
          delegatedAmount := match newDel with | some d => d | none => src.delegatedAmount },
        by simp [hst, TokenState.setAccount]; cases newDel <;> rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    intro k hk1 _; simp [hst, TokenState.setAccount, hk1]
  · rw [hm] at hm'; injection hm' with hm'; subst hm'
    rw [hsrc] at hsrc'; injection hsrc' with hsrc'; subst hsrc'
    refine ⟨hfunds, ⟨{ src with
          amount := src.amount - amount
          delegatedAmount := match newDel with | some d => d | none => src.delegatedAmount },
        by simp [hst, TokenState.setAccount, hne]; cases newDel <;> rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    intro k hk1 hk2; simp [hst, TokenState.setAccount, hk1, hk2]

/-- `transferChecked` NEVER decreases the balance of any account `otherPk ≠ srcPk`,
    and preserves `mint`, `programKind`, and `≤ U64_MAX` (if it was `≤ U64_MAX`). -/
theorem transferChecked_other_account_ge
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk otherPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    {other : TokenAccount}
    (hoth : st.accounts otherPk = some other)
    (hne  : otherPk ≠ srcPk)
    (h    : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    ∃ other', out.newState.accounts otherPk = some other' ∧
      other'.mint = other.mint ∧ other'.programKind = other.programKind ∧
      other'.amount ≥ other.amount ∧ (other.amount ≤ U64_MAX → other'.amount ≤ U64_MAX) := by
  rcases transferChecked_ok_decomp h with
    ⟨mint', src', dst', newDel, _, _, hdst', _, _, _, _, ⟨_, hst⟩ | ⟨_, hov, hst⟩⟩
  · refine ⟨other, by rw [hst]; simp [TokenState.setAccount, hne, hoth], rfl, rfl, Nat.le_refl _, id⟩
  · by_cases hdo : otherPk = dstPk
    · subst hdo
      rw [hoth] at hdst'; injection hdst' with hdst'; subst hdst'
      refine ⟨{ other with
          amount := other.amount + (amount - getTransferFee mint' amount)
          withheldFees := other.withheldFees + getTransferFee mint' amount },
        by rw [hst]; simp [TokenState.setAccount], rfl, rfl, by dsimp only; omega, fun _ => hov⟩
    · refine ⟨other, by rw [hst]; simp [TokenState.setAccount, hne, hdo, hoth], rfl, rfl, Nat.le_refl _, id⟩

/-! ### 10. Explicit Preconditions & Full Global Preservation (`stepB_preserves_inv`, `swap_preserves_k`) -/

/--
  Explicit preconditions for Subsystem B safety (to be discharged in `Global.lean`):
  1. `inputTokenAccount ≠ inputVault`: prevents self-transfer on `inputVault`
     (guaranteed when `inputVault` is owned by the pool authority PDA and the mint has no `PermanentDelegate`,
     cf. `counterexample_permanent_delegate_self_transfer_drains_pool`).
  2. `inputTokenAccount ≠ outputVault`: guaranteed by `token0Mint ≠ token1Mint` (`initialize.rs: token_0_mint < token_1_mint`).
  3. Vault isolation across distinct pools: another pool's vaults are not `inputTokenAccount`
     and not `outputVault` (guaranteed by PDA seeds `[POOL_VAULT_SEED, pool_state, mint]`).
-/
def SwapSafePrecond (s : CpmmState) (act : ActionB) : Prop :=
  match act with
  | .swapBaseInput poolPk _ _ inputTokenAccount _ inputVault outputVault _ _ _
  | .swapBaseOutput poolPk _ _ inputTokenAccount _ inputVault outputVault _ _ _ =>
    inputTokenAccount ≠ inputVault ∧
    inputTokenAccount ≠ outputVault ∧
    (∀ pk p, pk ≠ poolPk → s.pools pk = some p →
      p.token0Vault ≠ inputTokenAccount ∧ p.token1Vault ≠ inputTokenAccount ∧
      p.token0Vault ≠ outputVault ∧ p.token1Vault ≠ outputVault)

/-- Helper: `PoolInvariant` preservation for any other pool `pk ≠ poolPk` whose vaults are
    not debited (`≠ inputTokenAccount`, `≠ outputVault`). -/
theorem other_pool_inv_preserved
    {s s' : CpmmState} {poolPk inTok outVault inVault outTok : Pubkey}
    {p p' : PoolState}
    {kind1 kind2 : TokenProgramKind} {m1 m2 auth1 auth2 : Pubkey}
    {amt1 amt2 dec1 dec2 : Nat} {out1 out2 : TransferOutcome}
    (hinv  : PoolInvariant s p)
    (hiso0 : p.token0Vault ≠ inTok ∧ p.token0Vault ≠ outVault)
    (hiso1 : p.token1Vault ≠ inTok ∧ p.token1Vault ≠ outVault)
    (ht1   : transferChecked s.tokens kind1 inTok m1 inVault auth1 true amt1 dec1 = .ok out1)
    (ht2   : transferChecked out1.newState kind2 outVault m2 outTok auth2 true amt2 dec2 = .ok out2)
    (hs'   : s' = { s with tokens := out2.newState, pools := fun k => if k = poolPk then some p' else s.pools k }) :
    PoolInvariant s' p := by
  rcases hinv with ⟨hvne, hf0, hf1, v0, v1, hv0, hv1, hm0, hm1, hp0, hp1, hs0, hs1, hlp⟩
  have ⟨v0a, hv0a, hm0a, hp0a, ha0a, _⟩ := transferChecked_other_account_ge hv0 hiso0.1 ht1
  have ⟨v1a, hv1a, hm1a, hp1a, ha1a, _⟩ := transferChecked_other_account_ge hv1 hiso1.1 ht1
  have ⟨v0b, hv0b, hm0b, hp0b, ha0b, _⟩ := transferChecked_other_account_ge hv0a hiso0.2 ht2
  have ⟨v1b, hv1b, hm1b, hp1b, ha1b, _⟩ := transferChecked_other_account_ge hv1a hiso1.2 ht2
  subst hs'
  refine ⟨hvne, hf0, hf1, v0b, v1b, hv0b, hv1b,
    by rw [hm0b, hm0a, hm0], by rw [hm1b, hm1a, hm1],
    by rw [hp0b, hp0a, hp0], by rw [hp1b, hp1a, hp1],
    by omega, by omega, fun hpos => by have := hlp hpos; omega⟩

/-- Helper: clean case analysis on `getSwapParams`. -/
theorem getSwapParams_ok_cases
    {p : PoolState} {inVault outVault : Pubkey} {inAmt outAmt totalIn totalOut : Nat}
    {dir : TradeDirection} {onInput : Bool}
    (h : getSwapParams p inVault outVault inAmt outAmt = .ok (dir, totalIn, totalOut, onInput)) :
    (inVault = p.token0Vault ∧ outVault = p.token1Vault ∧ dir = .zeroForOne ∧
      totalIn = inAmt - p.totalFees0 ∧ totalOut = outAmt - p.totalFees1 ∧
      onInput = p.isCreatorFeeOnInput .zeroForOne) ∨
    (inVault = p.token1Vault ∧ outVault = p.token0Vault ∧ dir = .oneForZero ∧
      totalIn = inAmt - p.totalFees1 ∧ totalOut = outAmt - p.totalFees0 ∧
      onInput = p.isCreatorFeeOnInput .oneForZero) := by
  unfold getSwapParams at h
  split at h
  · rename_i hpair
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
    cases hv : p.vaultAmountWithoutFee inAmt outAmt with
    | error e => simp [hv, bind, Except.bind] at h
    | ok pair =>
      rcases pair with ⟨n0, n1⟩
      simp only [hv, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
      unfold PoolState.vaultAmountWithoutFee at hv
      dsimp only at hv
      split at hv; · cases hv
      split at hv; · cases hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at hv
      exact Or.inl ⟨hpair.1, hpair.2, h.1.symm, by omega, by omega, h.2.2.2.symm⟩
  · split at h
    · rename_i _ hpair
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
      cases hv : p.vaultAmountWithoutFee outAmt inAmt with
      | error e => simp [hv, bind, Except.bind] at h
      | ok pair =>
        rcases pair with ⟨n0, n1⟩
        simp only [hv, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
        unfold PoolState.vaultAmountWithoutFee at hv
        dsimp only at hv
        split at hv; · cases hv
        split at hv; · cases hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hv
        exact Or.inr ⟨hpair.1, hpair.2, h.1.symm, by omega, by omega, h.2.2.2.symm⟩
    · simp at h

/-- Helper: extract exact `updateFees` deltas for both directions and both `isCreatorFeeOnInput` modes. -/
theorem updateFees_fields
    {p p' : PoolState} {pFee fFee cFee : Nat} {dir : TradeDirection}
    (h : updateFees p pFee fFee cFee dir = .ok p') :
    p'.token0Vault = p.token0Vault ∧
    p'.token1Vault = p.token1Vault ∧
    p'.token0Mint = p.token0Mint ∧
    p'.token1Mint = p.token1Mint ∧
    p'.token0Program = p.token0Program ∧
    p'.token1Program = p.token1Program ∧
    p'.lpSupply = p.lpSupply ∧
    (dir = .zeroForOne → p.isCreatorFeeOnInput .zeroForOne = true →
      p'.totalFees0 = p.totalFees0 + pFee + fFee + cFee ∧ p'.totalFees1 = p.totalFees1) ∧
    (dir = .zeroForOne → p.isCreatorFeeOnInput .zeroForOne = false →
      p'.totalFees0 = p.totalFees0 + pFee + fFee ∧ p'.totalFees1 = p.totalFees1 + cFee) ∧
    (dir = .oneForZero → p.isCreatorFeeOnInput .oneForZero = true →
      p'.totalFees1 = p.totalFees1 + pFee + fFee + cFee ∧ p'.totalFees0 = p.totalFees0) ∧
    (dir = .oneForZero → p.isCreatorFeeOnInput .oneForZero = false →
      p'.totalFees1 = p.totalFees1 + pFee + fFee ∧ p'.totalFees0 = p.totalFees0 + cFee) := by
  unfold updateFees at h
  split at h
  · simp at h
  · cases dir
    · -- zeroForOne
      simp only at h
      split at h
      · simp at h
      · split at h
        · split at h
          · simp at h
          · injection h with h; subst h
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · intro _ _; dsimp only [PoolState.totalFees0, PoolState.totalFees1]; constructor <;> omega
            · intro _ hfalse; simp_all
            · intro hc; cases hc
            · intro hc; cases hc
        · split at h
          · simp at h
          · injection h with h; subst h
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · intro _ htrue; simp_all
            · intro _ _; dsimp only [PoolState.totalFees0, PoolState.totalFees1]; constructor <;> omega
            · intro hc; cases hc
            · intro hc; cases hc
    · -- oneForZero
      simp only at h
      split at h
      · simp at h
      · split at h
        · split at h
          · simp at h
          · injection h with h; subst h
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · intro hc; cases hc
            · intro hc; cases hc
            · intro _ _; dsimp only [PoolState.totalFees0, PoolState.totalFees1]; constructor <;> omega
            · intro _ hfalse; simp_all
        · split at h
          · simp at h
          · injection h with h; subst h
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · intro hc; cases hc
            · intro hc; cases hc
            · intro _ htrue; simp_all
            · intro _ _; dsimp only [PoolState.totalFees0, PoolState.totalFees1]; constructor <;> omega

/-- Helper: `PoolInvariant` and constant-product `x' * y' ≥ x * y` for the swapped pool. -/
theorem swapped_pool_inv_and_k
    {s : CpmmState} {p p' : PoolState} {dir : TradeDirection}
    {inTok outTok inVault outVault payer authority : Pubkey}
    {vIn vOut : TokenAccount} {mIn mOut : Mint}
    {totalIn totalOut inTransferAmt outTransferAmt actualIn : Nat}
    {onInput : Bool} {res : SwapResult}
    {out1 out2 : TransferOutcome}
    (hinv     : PoolInvariant s p)
    (hvIn     : s.tokens.accounts inVault = some vIn)
    (hvOut    : s.tokens.accounts outVault = some vOut)
    (hmIn     : s.tokens.mints vIn.mint = some mIn)
    (hmOut    : s.tokens.mints vOut.mint = some mOut)
    (hvOutU64 : vOut.amount ≤ U64_MAX)
    (hdisjIn  : inTok ≠ inVault)
    (hdisjOut : inTok ≠ outVault)
    (hparams  : getSwapParams p inVault outVault vIn.amount vOut.amount = .ok (dir, totalIn, totalOut, onInput))
    (hupd     : updateFees p res.protocolFee res.fundFee res.creatorFee dir = .ok p')
    (hactIn   : actualIn = inTransferAmt - getTransferFee mIn inTransferAmt)
    (hresIn   : res.inputAmount = actualIn)
    (hresOut  : res.outputAmount = outTransferAmt)
    (hkCurve  : res.newInputVaultAmount * res.newOutputVaultAmount ≥ totalIn * totalOut)
    (hnewInGe : res.newInputVaultAmount ≥ totalIn)
    (hnewOutP : p.lpSupply > 0 → res.newOutputVaultAmount > 0)
    (haccOn   : onInput = true →
      res.protocolFee + res.fundFee + res.creatorFee + (res.newInputVaultAmount - totalIn) ≤ res.inputAmount ∧
      res.outputAmount + res.newOutputVaultAmount = totalOut)
    (haccOff  : onInput = false →
      res.protocolFee + res.fundFee + (res.newInputVaultAmount - totalIn) ≤ res.inputAmount ∧
      res.outputAmount + res.creatorFee + res.newOutputVaultAmount = totalOut)
    (ht1      : transferChecked s.tokens vIn.programKind inTok vIn.mint inVault payer true inTransferAmt mIn.decimals = .ok out1)
    (ht2      : transferChecked out1.newState vOut.programKind outVault vOut.mint outTok authority true outTransferAmt mOut.decimals = .ok out2) :
    PoolInvariant { s with tokens := out2.newState } p' ∧
    (∃ vIn' vOut',
      out2.newState.accounts inVault = some vIn' ∧
      out2.newState.accounts outVault = some vOut' ∧
      (match dir with
       | .zeroForOne => (vIn'.amount - p'.totalFees0) * (vOut'.amount - p'.totalFees1) ≥ totalIn * totalOut
       | .oneForZero => (vIn'.amount - p'.totalFees1) * (vOut'.amount - p'.totalFees0) ≥ totalIn * totalOut)) := by
  rcases hinv with ⟨hvne, hf0, hf1, v0, v1, hv0, hv1, hm0, hm1, hp0, hp1, hs0, hs1, hlp⟩
  have ⟨htv0, htv1, htm0, htm1, htp0, htp1, htlp, huf0T, huf0F, huf1T, huf1F⟩ := updateFees_fields hupd
  have hmOut1 : out1.newState.mints vOut.mint = some mOut := by
    have ⟨_, _, _, _, _, _, _, _, _, hmEq, _, _⟩ := transferChecked_ok_decomp ht1
    rw [hmEq]; exact hmOut
  rcases getSwapParams_ok_cases hparams with
      ⟨hin0, hout1, hdir, htin, htout, hon⟩ | ⟨hin1, hout0, hdir, htin, htout, hon⟩
  · -- ZeroForOne: inVault = token0Vault, outVault = token1Vault
    subst hin0; subst hout1; subst hdir; subst htin; subst htout
    rw [hv0] at hvIn; injection hvIn with hvIn; subst hvIn
    rw [hv1] at hvOut; injection hvOut with hvOut; subst hvOut
    cases hsrc1 : s.tokens.accounts inTok with
    | none => unfold transferChecked at ht1; simp [hmIn, hsrc1] at ht1
    | some src1 =>
      have ⟨_, hv0MidU64, _, ⟨v0m, hv0m, hv0mMint, hv0mProg, hv0mAmt⟩, hoth1⟩ :=
        transferChecked_distinct_updates hmIn hsrc1 hv0 hdisjIn ht1
      have hv1m : out1.newState.accounts p.token1Vault = some v1 := by
        rw [hoth1 p.token1Vault hdisjOut.symm hvne.symm]; exact hv1
      have ⟨_, ⟨v1f, hv1f, hv1fMint, hv1fProg, hv1fGe, hv1fLe⟩, _⟩ :=
        transferChecked_src_ge_sub hmOut1 hv1m ht2
      have ⟨v0f, hv0f, hv0fMint, hv0fProg, hv0fGe, hv0fU64⟩ :=
        transferChecked_other_account_ge hv0m hvne ht2
      have hv0fU64' : v0f.amount ≤ U64_MAX := hv0fU64 (by omega)
      have hnets :
          v0f.amount ≥ p'.totalFees0 ∧ v1f.amount ≥ p'.totalFees1 ∧
          v0f.amount - p'.totalFees0 ≥ res.newInputVaultAmount ∧
          v1f.amount - p'.totalFees1 ≥ res.newOutputVaultAmount := by
        cases honCase : p.isCreatorFeeOnInput .zeroForOne
        · rw [honCase] at hon; subst hon
          have ⟨hF0, hF1⟩ := huf0F rfl honCase
          have ⟨hInAcc, hOutAcc⟩ := haccOff rfl
          omega
        · rw [honCase] at hon; subst hon
          have ⟨hF0, hF1⟩ := huf0T rfl honCase
          have ⟨hInAcc, hOutAcc⟩ := haccOn rfl
          omega
      have hkFinal : (v0f.amount - p'.totalFees0) * (v1f.amount - p'.totalFees1) ≥
          (v0.amount - p.totalFees0) * (v1.amount - p.totalFees1) := by
        have hmul := Nat.mul_le_mul hnets.2.2.1 hnets.2.2.2
        omega
      refine ⟨⟨by rw [htv0, htv1]; exact hvne, by omega, by omega, v0f, v1f,
        by rw [htv0]; exact hv0f, by rw [htv1]; exact hv1f,
        by rw [hv0fMint, hv0mMint, hm0, htm0], by rw [hv1fMint, hm1, htm1],
        by rw [hv0fProg, hv0mProg, hp0, htp0], by rw [hv1fProg, hp1, htp1],
        hnets.1, hnets.2.1, fun hpos => by
          rw [htlp] at hpos
          have ⟨hxpos, _⟩ := hlp hpos
          have hypos := hnewOutP hpos
          omega⟩,
        ⟨v0f, v1f, hv0f, hv1f, hkFinal⟩⟩
  · -- OneForZero: inVault = token1Vault, outVault = token0Vault
    subst hin1; subst hout0; subst hdir; subst htin; subst htout
    rw [hv1] at hvIn; injection hvIn with hvIn; subst hvIn
    rw [hv0] at hvOut; injection hvOut with hvOut; subst hvOut
    cases hsrc1 : s.tokens.accounts inTok with
    | none => unfold transferChecked at ht1; simp [hmIn, hsrc1] at ht1
    | some src1 =>
      have ⟨_, hv1MidU64, _, ⟨v1m, hv1m, hv1mMint, hv1mProg, hv1mAmt⟩, hoth1⟩ :=
        transferChecked_distinct_updates hmIn hsrc1 hv1 hdisjIn ht1
      have hv0m : out1.newState.accounts p.token0Vault = some v0 := by
        rw [hoth1 p.token0Vault hdisjOut.symm hvne]; exact hv0
      have ⟨_, ⟨v0f, hv0f, hv0fMint, hv0fProg, hv0fGe, hv0fLe⟩, _⟩ :=
        transferChecked_src_ge_sub hmOut1 hv0m ht2
      have ⟨v1f, hv1f, hv1fMint, hv1fProg, hv1fGe, hv1fU64⟩ :=
        transferChecked_other_account_ge hv1m hvne.symm ht2
      have hv1fU64' : v1f.amount ≤ U64_MAX := hv1fU64 (by omega)
      have hnets :
          v1f.amount ≥ p'.totalFees1 ∧ v0f.amount ≥ p'.totalFees0 ∧
          v1f.amount - p'.totalFees1 ≥ res.newInputVaultAmount ∧
          v0f.amount - p'.totalFees0 ≥ res.newOutputVaultAmount := by
        cases honCase : p.isCreatorFeeOnInput .oneForZero
        · rw [honCase] at hon; subst hon
          have ⟨hF1, hF0⟩ := huf1F rfl honCase
          have ⟨hInAcc, hOutAcc⟩ := haccOff rfl
          omega
        · rw [honCase] at hon; subst hon
          have ⟨hF1, hF0⟩ := huf1T rfl honCase
          have ⟨hInAcc, hOutAcc⟩ := haccOn rfl
          omega
      have hkFinal : (v1f.amount - p'.totalFees1) * (v0f.amount - p'.totalFees0) ≥
          (v1.amount - p.totalFees1) * (v0.amount - p.totalFees0) := by
        have hmul := Nat.mul_le_mul hnets.2.2.1 hnets.2.2.2
        omega
      refine ⟨⟨by rw [htv0, htv1]; exact hvne, by omega, by omega, v0f, v1f,
        by rw [htv0]; exact hv0f, by rw [htv1]; exact hv1f,
        by rw [hv0fMint, hm0, htm0], by rw [hv1fMint, hv1mMint, hm1, htm1],
        by rw [hv0fProg, hp0, htp0], by rw [hv1fProg, hv1mProg, hp1, htp1],
        hnets.2.1, hnets.1, fun hpos => by
          rw [htlp] at hpos
          have ⟨_, hypos0⟩ := hlp hpos
          have hxpos := hnewOutP hpos
          omega⟩,
        ⟨v1f, v0f, hv1f, hv0f, hkFinal⟩⟩

/-- Helper: `liftTokenResult r = .ok v` implies `r = .ok v`. -/
theorem liftTokenResult_eq_ok {α : Type} {r : TokenResult α} {v : α}
    (h : liftTokenResult r = .ok v) : r = .ok v := by
  cases r with
  | ok x => simp [liftTokenResult] at h; subst h; rfl
  | error e => simp [liftTokenResult] at h

/-- **MAIN THEOREM 1 (`stepB_preserves_inv`)**:
    For BOTH `swap_base_input` and `swap_base_output`, across ALL fee combinations
    (`trade_fee`, `protocol_fee`, `fund_fee`, `creator_fee`, `CreatorFeeOn::BothToken/OnlyToken0/OnlyToken1`,
    `enable_creator_fee = true/false`, Legacy SPL Token & Token-2022 with TransferFee including 100% fee):
    If `GlobalInv s` and `SwapSafePrecond s act` hold, then `stepB s act = .ok s'` preserves `GlobalInv s'`! -/
theorem stepB_preserves_inv
    {s s' : CpmmState} {act : ActionB}
    (hinv : GlobalInv s)
    (hpre : SwapSafePrecond s act)
    (hstep : stepB s act = .ok s') :
    GlobalInv s' := by
  cases act with
  | swapBaseInput poolPk payer authority inTok outTok inVault outVault ts amtIn minOut =>
    rcases hpre with ⟨hdisjIn, hdisjOut, hiso⟩
    unfold stepB at hstep
    dsimp only [bind, Except.bind] at hstep
    cases hp : s.pools poolPk with
    | none => simp [hp] at hstep
    | some p =>
      rw [hp] at hstep
      dsimp only at hstep
      cases hc : s.configs p.ammConfig with
      | none => rw [hc] at hstep; cases hstep
      | some cfg =>
        rw [hc] at hstep; dsimp only at hstep
        by_cases hstat : (!swapEnabled p.status || ts < p.openTime) = true
        · rw [ite_eq_left hstat] at hstep; cases hstep
        rw [ite_eq_right hstat] at hstep
        cases hvIn : s.tokens.accounts inVault with
        | none => rw [hvIn] at hstep; cases hstep
        | some vIn =>
          rw [hvIn] at hstep; dsimp only at hstep
          by_cases hvInU64 : vIn.amount ≤ U64_MAX
          · rw [ite_eq_left hvInU64] at hstep
            cases hvOut : s.tokens.accounts outVault with
            | none => rw [hvOut] at hstep; cases hstep
            | some vOut =>
              rw [hvOut] at hstep; dsimp only at hstep
              by_cases hvOutU64 : vOut.amount ≤ U64_MAX
              · rw [ite_eq_left hvOutU64] at hstep
                cases hmIn : s.tokens.mints vIn.mint with
                | none => rw [hmIn] at hstep; cases hstep
                | some mIn =>
                  rw [hmIn] at hstep; dsimp only at hstep
                  cases hmOut : s.tokens.mints vOut.mint with
                  | none => rw [hmOut] at hstep; cases hstep
                  | some mOut =>
                    rw [hmOut] at hstep; dsimp only at hstep
                    split at hstep; · cases hstep
                    split at hstep; · cases hstep
                    cases hparams : getSwapParams p inVault outVault vIn.amount vOut.amount with
                    | error e => rw [hparams] at hstep; cases hstep
                    | ok par =>
                      rcases par with ⟨dir, totalIn, totalOut, onInput⟩
                      rw [hparams] at hstep; dsimp only at hstep
                      cases hres : curveSwapBaseInput (amtIn - getTransferFee mIn amtIn) totalIn totalOut
                          cfg.tradeFeeRate (adjustCreatorFeeRate p cfg.creatorFeeRate)
                          cfg.protocolFeeRate cfg.fundFeeRate onInput with
                      | none => rw [hres] at hstep; cases hstep
                      | some res =>
                        rw [hres] at hstep; dsimp only at hstep
                        split at hstep; · cases hstep
                        split at hstep; · cases hstep
                        rename_i _ _ _ hresInNeq
                        split at hstep; · cases hstep
                        split at hstep; · cases hstep
                        split at hstep; · cases hstep
                        split at hstep; · cases hstep
                        cases hupd : updateFees p res.protocolFee res.fundFee res.creatorFee dir with
                        | error e => rw [hupd] at hstep; cases hstep
                        | ok p' =>
                          rw [hupd] at hstep; dsimp only at hstep
                          cases ht1 : liftTokenResult (transferChecked s.tokens vIn.programKind
                              inTok vIn.mint inVault payer true amtIn mIn.decimals) with
                          | error e => rw [ht1] at hstep; cases hstep
                          | ok out1 =>
                            rw [ht1] at hstep; dsimp only at hstep
                            cases ht2 : liftTokenResult (transferChecked out1.newState vOut.programKind
                                outVault vOut.mint outTok authority true res.outputAmount mOut.decimals) with
                            | error e => rw [ht2] at hstep; cases hstep
                            | ok out2 =>
                              rw [ht2] at hstep; dsimp only at hstep
                              injection hstep with hstep
                              have hcfgInv := hinv.1 p.ammConfig cfg hc
                              have hpoolInv := hinv.2 poolPk p hp
                              have ⟨hkC, hnewInGe, _, hnewOutPos, haccOn, haccOff⟩ :=
                                curveSwapBaseInput_sound hcfgInv.2.2.2.1 hres
                              have ht1' := liftTokenResult_eq_ok ht1
                              have ht2' := liftTokenResult_eq_ok ht2
                              have hlpPos : p.lpSupply > 0 → res.newOutputVaultAmount > 0 := by
                                intro hpos
                                rcases hpoolInv with ⟨_, _, _, v0, v1, hv0, hv1, _, _, _, _, _, _, hlp⟩
                                have ⟨h0pos, h1pos⟩ := hlp hpos
                                rcases getSwapParams_ok_cases hparams with
                                    ⟨hi0, ho1, _, htin, htout, _⟩ | ⟨hi1, ho0, _, htin, htout, _⟩
                                · subst hi0; subst ho1
                                  rw [hv0] at hvIn; injection hvIn with hvIn; subst hvIn
                                  rw [hv1] at hvOut; injection hvOut with hvOut; subst hvOut
                                  exact hnewOutPos (by omega) (by omega)
                                · subst hi1; subst ho0
                                  rw [hv1] at hvIn; injection hvIn with hvIn; subst hvIn
                                  rw [hv0] at hvOut; injection hvOut with hvOut; subst hvOut
                                  exact hnewOutPos (by omega) (by omega)
                              have ⟨hswInv, _⟩ := swapped_pool_inv_and_k hpoolInv hvIn hvOut hmIn hmOut
                                hvOutU64 hdisjIn hdisjOut hparams hupd rfl
                                (Decidable.not_not.mp hresInNeq) rfl hkC hnewInGe hlpPos haccOn haccOff ht1' ht2'
                              constructor
                              · intro pk c hck; subst hstep; exact hinv.1 pk c hck
                              · intro pk q hqk
                                subst hstep
                                simp only at hqk
                                split at hqk
                                · injection hqk with hqk; subst hqk; exact hswInv
                                · rename_i hne
                                  have ⟨h0a, h1a, h0b, h1b⟩ := hiso pk q hne hqk
                                  exact other_pool_inv_preserved (hinv.2 pk q hqk) ⟨h0a, h0b⟩ ⟨h1a, h1b⟩ ht1' ht2' rfl
              · rw [ite_eq_right hvOutU64] at hstep; cases hstep
          · rw [ite_eq_right hvInU64] at hstep; cases hstep

  | swapBaseOutput poolPk payer authority inTok outTok inVault outVault ts maxIn amtOutRec =>
    rcases hpre with ⟨hdisjIn, hdisjOut, hiso⟩
    unfold stepB at hstep
    dsimp only [bind, Except.bind] at hstep
    split at hstep; · cases hstep
    cases hp : s.pools poolPk with
    | none => rw [hp] at hstep; cases hstep
    | some p =>
      rw [hp] at hstep; dsimp only at hstep
      cases hc : s.configs p.ammConfig with
      | none => rw [hc] at hstep; cases hstep
      | some cfg =>
        rw [hc] at hstep; dsimp only at hstep
        by_cases hstat : (!swapEnabled p.status || ts < p.openTime) = true
        · rw [ite_eq_left hstat] at hstep; cases hstep
        rw [ite_eq_right hstat] at hstep
        cases hvIn : s.tokens.accounts inVault with
        | none => rw [hvIn] at hstep; cases hstep
        | some vIn =>
          rw [hvIn] at hstep; dsimp only at hstep
          by_cases hvInU64 : vIn.amount ≤ U64_MAX
          · rw [ite_eq_left hvInU64] at hstep
            cases hvOut : s.tokens.accounts outVault with
            | none => rw [hvOut] at hstep; cases hstep
            | some vOut =>
              rw [hvOut] at hstep; dsimp only at hstep
              by_cases hvOutU64 : vOut.amount ≤ U64_MAX
              · rw [ite_eq_left hvOutU64] at hstep
                cases hmIn : s.tokens.mints vIn.mint with
                | none => rw [hmIn] at hstep; cases hstep
                | some mIn =>
                  rw [hmIn] at hstep; dsimp only at hstep
                  cases hmOut : s.tokens.mints vOut.mint with
                  | none => rw [hmOut] at hstep; cases hstep
                  | some mOut =>
                    rw [hmOut] at hstep; dsimp only at hstep
                    cases houtInv : getTransferInverseFee mOut amtOutRec with
                    | error e => rw [houtInv] at hstep; cases hstep
                    | ok outFee =>
                      rw [houtInv] at hstep; dsimp only at hstep
                      split at hstep; · cases hstep
                      cases hparams : getSwapParams p inVault outVault vIn.amount vOut.amount with
                      | error e => rw [hparams] at hstep; cases hstep
                      | ok par =>
                        rcases par with ⟨dir, totalIn, totalOut, onInput⟩
                        rw [hparams] at hstep; dsimp only at hstep
                        cases hres : curveSwapBaseOutput (amtOutRec + outFee) totalIn totalOut
                            cfg.tradeFeeRate (adjustCreatorFeeRate p cfg.creatorFeeRate)
                            cfg.protocolFeeRate cfg.fundFeeRate onInput with
                        | none => rw [hres] at hstep; cases hstep
                        | some res =>
                          rw [hres] at hstep; dsimp only at hstep
                          split at hstep; · cases hstep
                          rename_i hresBounds
                          cases hinInv : getTransferInverseFee mIn res.inputAmount with
                          | error e => rw [hinInv] at hstep; cases hstep
                          | ok inFee =>
                            rw [hinInv] at hstep; dsimp only at hstep
                            split at hstep; · cases hstep
                            split at hstep; · cases hstep
                            split at hstep; · cases hstep
                            cases hupd : updateFees p res.protocolFee res.fundFee res.creatorFee dir with
                            | error e => rw [hupd] at hstep; cases hstep
                            | ok p' =>
                              rw [hupd] at hstep; dsimp only at hstep
                              cases ht1 : liftTokenResult (transferChecked s.tokens vIn.programKind
                                  inTok vIn.mint inVault payer true (res.inputAmount + inFee) mIn.decimals) with
                              | error e => rw [ht1] at hstep; cases hstep
                              | ok out1 =>
                                rw [ht1] at hstep; dsimp only at hstep
                                cases ht2 : liftTokenResult (transferChecked out1.newState vOut.programKind
                                    outVault vOut.mint outTok authority true (amtOutRec + outFee) mOut.decimals) with
                                | error e => rw [ht2] at hstep; cases hstep
                                | ok out2 =>
                                  rw [ht2] at hstep; dsimp only at hstep
                                  injection hstep with hstep
                                  have hcfgInv := hinv.1 p.ammConfig cfg hc
                                  have hpoolInv := hinv.2 poolPk p hp
                                  have ⟨hkC, hnewInGe, _, hnewOutPos, haccOn, haccOff⟩ :=
                                    curveSwapBaseOutput_sound hcfgInv.2.2.2.1 hres
                                  have ht1' := liftTokenResult_eq_ok ht1
                                  have ht2' := liftTokenResult_eq_ok ht2
                                  have hresInPos : res.inputAmount > 0 := by
                                    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hresBounds
                                    omega
                                  have hresOutEq : res.outputAmount = amtOutRec + outFee := by
                                    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hresBounds
                                    exact Decidable.not_not.mp hresBounds.1.1.1.2
                                  have hfeeExact := getTransferInverseFee_exact_delivery hresInPos hinInv
                                  have hactInEq : res.inputAmount =
                                      (res.inputAmount + inFee) - getTransferFee mIn (res.inputAmount + inFee) := by
                                    rw [hfeeExact]; omega
                                  have ⟨hswInv, _⟩ := swapped_pool_inv_and_k hpoolInv hvIn hvOut hmIn hmOut
                                    hvOutU64 hdisjIn hdisjOut hparams hupd hactInEq rfl hresOutEq
                                    hkC hnewInGe (fun _ => hnewOutPos) haccOn haccOff ht1' ht2'
                                  constructor
                                  · intro pk c hck; subst hstep; exact hinv.1 pk c hck
                                  · intro pk q hqk
                                    subst hstep
                                    simp only at hqk
                                    split at hqk
                                    · injection hqk with hqk; subst hqk; exact hswInv
                                    · rename_i hne
                                      have ⟨h0a, h1a, h0b, h1b⟩ := hiso pk q hne hqk
                                      exact other_pool_inv_preserved (hinv.2 pk q hqk) ⟨h0a, h0b⟩ ⟨h1a, h1b⟩ ht1' ht2' rfl
              · rw [ite_eq_right hvOutU64] at hstep; cases hstep
          · rw [ite_eq_right hvInU64] at hstep; cases hstep

/-- **MAIN THEOREM 2 (`swap_preserves_k`)**:
    For ANY successful `stepB` swap (`swapBaseInput` or `swapBaseOutput`) under `GlobalInv s` and
    `SwapSafePrecond s act`, the post-swap net vault reserves `(x', y')` of the swapped pool satisfy
    the Uniswap constant-product invariant `x' * y' ≥ x * y`! -/
theorem swap_preserves_k
    {s s' : CpmmState} {act : ActionB} {poolPk : Pubkey} {p : PoolState}
    (hinv  : GlobalInv s)
    (hpre  : SwapSafePrecond s act)
    (hstep : stepB s act = .ok s')
    (hpk   : match act with
             | .swapBaseInput pk _ _ _ _ _ _ _ _ _  => pk = poolPk
             | .swapBaseOutput pk _ _ _ _ _ _ _ _ _ => pk = poolPk)
    (hp    : s.pools poolPk = some p) :
    ∃ p' v0 v1 v0' v1',
      s'.pools poolPk = some p' ∧
      s.tokens.accounts p.token0Vault = some v0 ∧
      s.tokens.accounts p.token1Vault = some v1 ∧
      s'.tokens.accounts p'.token0Vault = some v0' ∧
      s'.tokens.accounts p'.token1Vault = some v1' ∧
      (v0'.amount - p'.totalFees0) * (v1'.amount - p'.totalFees1) ≥
        (v0.amount - p.totalFees0) * (v1.amount - p.totalFees1) := by
  cases act with
  | swapBaseInput pk payer authority inTok outTok inVault outVault ts amtIn minOut =>
    simp only at hpk; subst hpk
    rcases hpre with ⟨hdisjIn, hdisjOut, _⟩
    unfold stepB at hstep
    dsimp only [bind, Except.bind] at hstep
    rw [hp] at hstep
    dsimp only at hstep
    cases hc : s.configs p.ammConfig with
    | none => rw [hc] at hstep; cases hstep
    | some cfg =>
      rw [hc] at hstep; dsimp only at hstep
      by_cases hstat : (!swapEnabled p.status || ts < p.openTime) = true
      · rw [ite_eq_left hstat] at hstep; cases hstep
      rw [ite_eq_right hstat] at hstep
      cases hvIn : s.tokens.accounts inVault with
      | none => rw [hvIn] at hstep; cases hstep
      | some vIn =>
        rw [hvIn] at hstep; dsimp only at hstep
        by_cases hvInU64 : vIn.amount ≤ U64_MAX
        · rw [ite_eq_left hvInU64] at hstep
          cases hvOut : s.tokens.accounts outVault with
          | none => rw [hvOut] at hstep; cases hstep
          | some vOut =>
            rw [hvOut] at hstep; dsimp only at hstep
            by_cases hvOutU64 : vOut.amount ≤ U64_MAX
            · rw [ite_eq_left hvOutU64] at hstep
              cases hmIn : s.tokens.mints vIn.mint with
              | none => rw [hmIn] at hstep; cases hstep
              | some mIn =>
                rw [hmIn] at hstep; dsimp only at hstep
                cases hmOut : s.tokens.mints vOut.mint with
                | none => rw [hmOut] at hstep; cases hstep
                | some mOut =>
                  rw [hmOut] at hstep; dsimp only at hstep
                  split at hstep; · cases hstep
                  split at hstep; · cases hstep
                  cases hparams : getSwapParams p inVault outVault vIn.amount vOut.amount with
                  | error e => rw [hparams] at hstep; cases hstep
                  | ok par =>
                    rcases par with ⟨dir, totalIn, totalOut, onInput⟩
                    rw [hparams] at hstep; dsimp only at hstep
                    cases hres : curveSwapBaseInput (amtIn - getTransferFee mIn amtIn) totalIn totalOut
                        cfg.tradeFeeRate (adjustCreatorFeeRate p cfg.creatorFeeRate)
                        cfg.protocolFeeRate cfg.fundFeeRate onInput with
                    | none => rw [hres] at hstep; cases hstep
                    | some res =>
                      rw [hres] at hstep; dsimp only at hstep
                      split at hstep; · cases hstep
                      split at hstep; · cases hstep
                      rename_i _ _ _ hresInNeq
                      split at hstep; · cases hstep
                      split at hstep; · cases hstep
                      split at hstep; · cases hstep
                      split at hstep; · cases hstep
                      cases hupd : updateFees p res.protocolFee res.fundFee res.creatorFee dir with
                      | error e => rw [hupd] at hstep; cases hstep
                      | ok p' =>
                        rw [hupd] at hstep; dsimp only at hstep
                        cases ht1 : liftTokenResult (transferChecked s.tokens vIn.programKind
                            inTok vIn.mint inVault payer true amtIn mIn.decimals) with
                        | error e => rw [ht1] at hstep; cases hstep
                        | ok out1 =>
                          rw [ht1] at hstep; dsimp only at hstep
                          cases ht2 : liftTokenResult (transferChecked out1.newState vOut.programKind
                              outVault vOut.mint outTok authority true res.outputAmount mOut.decimals) with
                          | error e => rw [ht2] at hstep; cases hstep
                          | ok out2 =>
                            rw [ht2] at hstep; dsimp only at hstep
                            injection hstep with hstep
                            subst hstep
                            have hcfgInv := hinv.1 p.ammConfig cfg hc
                            have hpoolInv := hinv.2 pk p hp
                            have ⟨hkC, hnewInGe, _, hnewOutPos, haccOn, haccOff⟩ :=
                              curveSwapBaseInput_sound hcfgInv.2.2.2.1 hres
                            have ht1' := liftTokenResult_eq_ok ht1
                            have ht2' := liftTokenResult_eq_ok ht2
                            have ⟨htv0, htv1, _, _, _, _, _, _, _, _, _⟩ := updateFees_fields hupd
                            have hlpPos : p.lpSupply > 0 → res.newOutputVaultAmount > 0 := by
                              intro hpos
                              rcases hpoolInv with ⟨_, _, _, v0, v1, hv0, hv1, _, _, _, _, _, _, hlp⟩
                              have ⟨h0pos, h1pos⟩ := hlp hpos
                              rcases getSwapParams_ok_cases hparams with
                                  ⟨hi0, ho1, _, htin, htout, _⟩ | ⟨hi1, ho0, _, htin, htout, _⟩
                              · subst hi0; subst ho1
                                rw [hv0] at hvIn; injection hvIn with hvIn; subst hvIn
                                rw [hv1] at hvOut; injection hvOut with hvOut; subst hvOut
                                exact hnewOutPos (by omega) (by omega)
                              · subst hi1; subst ho0
                                rw [hv1] at hvIn; injection hvIn with hvIn; subst hvIn
                                rw [hv0] at hvOut; injection hvOut with hvOut; subst hvOut
                                exact hnewOutPos (by omega) (by omega)
                            have ⟨_, vIn', vOut', hvIn', hvOut', hkDir⟩ := swapped_pool_inv_and_k
                              hpoolInv hvIn hvOut hmIn hmOut hvOutU64 hdisjIn hdisjOut hparams hupd rfl
                              (Decidable.not_not.mp hresInNeq) rfl hkC hnewInGe hlpPos haccOn haccOff ht1' ht2'
                            rcases getSwapParams_ok_cases hparams with
                                ⟨hi0, ho1, hdir, htin, htout, _⟩ | ⟨hi1, ho0, hdir, htin, htout, _⟩
                            · subst hi0; subst ho1; subst hdir; subst htin; subst htout
                              exact ⟨p', vIn, vOut, vIn', vOut', by simp, hvIn, hvOut,
                                by rw [htv0]; exact hvIn', by rw [htv1]; exact hvOut', hkDir⟩
                            · subst hi1; subst ho0; subst hdir; subst htin; subst htout
                              refine ⟨p', vOut, vIn, vOut', vIn', by simp, hvOut, hvIn,
                                by rw [htv0]; exact hvOut', by rw [htv1]; exact hvIn', ?_⟩
                              rw [Nat.mul_comm (vOut'.amount - p'.totalFees0),
                                  Nat.mul_comm (vOut.amount - p.totalFees0)]
                              exact hkDir
            · rw [ite_eq_right hvOutU64] at hstep; cases hstep
        · rw [ite_eq_right hvInU64] at hstep; cases hstep

  | swapBaseOutput pk payer authority inTok outTok inVault outVault ts maxIn amtOutRec =>
    simp only at hpk; subst hpk
    rcases hpre with ⟨hdisjIn, hdisjOut, _⟩
    unfold stepB at hstep
    dsimp only [bind, Except.bind] at hstep
    split at hstep; · cases hstep
    rw [hp] at hstep; dsimp only at hstep
    cases hc : s.configs p.ammConfig with
    | none => rw [hc] at hstep; cases hstep
    | some cfg =>
      rw [hc] at hstep; dsimp only at hstep
      by_cases hstat : (!swapEnabled p.status || ts < p.openTime) = true
      · rw [ite_eq_left hstat] at hstep; cases hstep
      rw [ite_eq_right hstat] at hstep
      cases hvIn : s.tokens.accounts inVault with
      | none => rw [hvIn] at hstep; cases hstep
      | some vIn =>
        rw [hvIn] at hstep; dsimp only at hstep
        by_cases hvInU64 : vIn.amount ≤ U64_MAX
        · rw [ite_eq_left hvInU64] at hstep
          cases hvOut : s.tokens.accounts outVault with
          | none => rw [hvOut] at hstep; cases hstep
          | some vOut =>
            rw [hvOut] at hstep; dsimp only at hstep
            by_cases hvOutU64 : vOut.amount ≤ U64_MAX
            · rw [ite_eq_left hvOutU64] at hstep
              cases hmIn : s.tokens.mints vIn.mint with
              | none => rw [hmIn] at hstep; cases hstep
              | some mIn =>
                rw [hmIn] at hstep; dsimp only at hstep
                cases hmOut : s.tokens.mints vOut.mint with
                | none => rw [hmOut] at hstep; cases hstep
                | some mOut =>
                  rw [hmOut] at hstep; dsimp only at hstep
                  cases houtInv : getTransferInverseFee mOut amtOutRec with
                  | error e => rw [houtInv] at hstep; cases hstep
                  | ok outFee =>
                    rw [houtInv] at hstep; dsimp only at hstep
                    split at hstep; · cases hstep
                    cases hparams : getSwapParams p inVault outVault vIn.amount vOut.amount with
                    | error e => rw [hparams] at hstep; cases hstep
                    | ok par =>
                      rcases par with ⟨dir, totalIn, totalOut, onInput⟩
                      rw [hparams] at hstep; dsimp only at hstep
                      cases hres : curveSwapBaseOutput (amtOutRec + outFee) totalIn totalOut
                          cfg.tradeFeeRate (adjustCreatorFeeRate p cfg.creatorFeeRate)
                          cfg.protocolFeeRate cfg.fundFeeRate onInput with
                      | none => rw [hres] at hstep; cases hstep
                      | some res =>
                        rw [hres] at hstep; dsimp only at hstep
                        split at hstep; · cases hstep
                        rename_i hresBounds
                        cases hinInv : getTransferInverseFee mIn res.inputAmount with
                        | error e => rw [hinInv] at hstep; cases hstep
                        | ok inFee =>
                          rw [hinInv] at hstep; dsimp only at hstep
                          split at hstep; · cases hstep
                          split at hstep; · cases hstep
                          split at hstep; · cases hstep
                          cases hupd : updateFees p res.protocolFee res.fundFee res.creatorFee dir with
                          | error e => rw [hupd] at hstep; cases hstep
                          | ok p' =>
                            rw [hupd] at hstep; dsimp only at hstep
                            cases ht1 : liftTokenResult (transferChecked s.tokens vIn.programKind
                                inTok vIn.mint inVault payer true (res.inputAmount + inFee) mIn.decimals) with
                            | error e => rw [ht1] at hstep; cases hstep
                            | ok out1 =>
                              rw [ht1] at hstep; dsimp only at hstep
                              cases ht2 : liftTokenResult (transferChecked out1.newState vOut.programKind
                                  outVault vOut.mint outTok authority true (amtOutRec + outFee) mOut.decimals) with
                              | error e => rw [ht2] at hstep; cases hstep
                              | ok out2 =>
                                rw [ht2] at hstep; dsimp only at hstep
                                injection hstep with hstep
                                subst hstep
                                have hcfgInv := hinv.1 p.ammConfig cfg hc
                                have hpoolInv := hinv.2 pk p hp
                                have ⟨hkC, hnewInGe, _, hnewOutPos, haccOn, haccOff⟩ :=
                                  curveSwapBaseOutput_sound hcfgInv.2.2.2.1 hres
                                have ht1' := liftTokenResult_eq_ok ht1
                                have ht2' := liftTokenResult_eq_ok ht2
                                have ⟨htv0, htv1, _, _, _, _, _, _, _, _, _⟩ := updateFees_fields hupd
                                have hresInPos : res.inputAmount > 0 := by
                                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hresBounds
                                  omega
                                have hresOutEq : res.outputAmount = amtOutRec + outFee := by
                                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hresBounds
                                  exact Decidable.not_not.mp hresBounds.1.1.1.2
                                have hfeeExact := getTransferInverseFee_exact_delivery hresInPos hinInv
                                have hactInEq : res.inputAmount =
                                    (res.inputAmount + inFee) - getTransferFee mIn (res.inputAmount + inFee) := by
                                  rw [hfeeExact]; omega
                                have ⟨_, vIn', vOut', hvIn', hvOut', hkDir⟩ := swapped_pool_inv_and_k
                                  hpoolInv hvIn hvOut hmIn hmOut hvOutU64 hdisjIn hdisjOut hparams hupd
                                  hactInEq rfl hresOutEq hkC hnewInGe (fun _ => hnewOutPos) haccOn haccOff ht1' ht2'
                                rcases getSwapParams_ok_cases hparams with
                                    ⟨hi0, ho1, hdir, htin, htout, _⟩ | ⟨hi1, ho0, hdir, htin, htout, _⟩
                                · subst hi0; subst ho1; subst hdir; subst htin; subst htout
                                  exact ⟨p', vIn, vOut, vIn', vOut', by simp, hvIn, hvOut,
                                    by rw [htv0]; exact hvIn', by rw [htv1]; exact hvOut', hkDir⟩
                                · subst hi1; subst ho0; subst hdir; subst htin; subst htout
                                  refine ⟨p', vOut, vIn, vOut', vIn', by simp, hvOut, hvIn,
                                    by rw [htv0]; exact hvOut', by rw [htv1]; exact hvIn', ?_⟩
                                  rw [Nat.mul_comm (vOut'.amount - p'.totalFees0),
                                      Nat.mul_comm (vOut.amount - p.totalFees0)]
                                  exact hkDir
            · rw [ite_eq_right hvOutU64] at hstep; cases hstep
        · rw [ite_eq_right hvInU64] at hstep; cases hstep

end Solana.Protocols.RaydiumCpmm.SubB
