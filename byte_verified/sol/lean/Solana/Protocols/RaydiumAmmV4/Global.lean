/-
  Solana/Protocols/RaydiumAmmV4/Global.lean — Formal Verification of Raydium AMM v4

  Target Program: `675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8` (v0.3.1, Native Rust + Legacy SPL Token)
  Source Tree:    `/home/pgi/trading/audits/raydium-amm/program/src/`

  1:1 verbatim translation & formal verification of:
    - `math.rs`: `Calculator::swap_token_amount_base_in`, `swap_token_amount_base_out`,
      `calc_total_without_take_pnl_no_orderbook`, `normalize_decimal_v2`, `restore_decimal`,
      `InvariantToken`, `InvariantPool`, `CheckedCeilDiv`
    - `state.rs`: `AmmStatus`, `Fees`, `Fees::validate`, `StateData`, `AmmInfo`, `TargetOrders`, `AmmConfig`
    - `processor.rs`: `calc_take_pnl`, `process_swap_base_in` / `v2`, `process_swap_base_out` / `v2`,
      `process_deposit`, `process_withdraw`, `process_withdrawpnl`, `process_set_params`

  Verified Properties (SPO-1..SPO-7):
    1. `swap_base_in_k_monotonic` & `swap_base_out_k_monotonic`: Constant-product `x' * y' ≥ x * y`
       for both `Coin2PC` and `PC2Coin`, including fee ceiling-division and output floor-division.
    2. `deposit_preserves_backing` & `withdraw_preserves_backing`: Both `coin/LP` and `pc/LP`
       backing ratios are monotonically non-decreasing; `deposit_withdraw_roundtrip_no_extraction`
       proves zero value extraction on round-trip deposit→withdraw.
    3. `pnl_solvency`: `coinVault.amount > needTakePnlCoin ∧ pcVault.amount > needTakePnlPc`
       (active reserves strictly positive, `vault ≥ need_take_pnl`) across ALL instructions.
    4. `lp_conservation`: `amm.lpAmount ≥ lpMint.supply ∧ amm.lpAmount > 0` (locked dead liquidity).
    5. `legacy_spl_token_binding`: Every instruction enforces `token_program == spl_token::id()`;
       all vaults & mints are Legacy `Tokenkeg` (`programKind = .splToken`), immune to Token-2022
       transfer fees, hooks, and permanent delegates.
    6. `raydium_amm_v4_global_inductive_invariant`: Wrapper-free `Solana.Runtime.inductive_invariant`
       across arbitrary interleaving of all 6 active instructions.

  Concrete Lean 4 Counterexamples (Real Edge Cases in Rust Source):
    1. `counterexample_calc_take_pnl_decimal_mismatch_underflow` (`processor.rs:190-191, 213`):
       `calc_take_pnl`'s local guard checks `pool_pc * pool_coin >= restore(calc_pnl_x) * restore(calc_pnl_y)`
       instead of normalized `x1 * y1 >= calc_pnl_x * calc_pnl_y`. When `pc_decimals ≠ coin_decimals`,
       floor truncation in `restore_decimal` lets the guard pass while `x2 > x1`, causing
       `x1.checked_sub(x2).unwrap()` at line 213 to panic!
    2. `counterexample_withdrawpnl_self_transfer_fee_forfeiture` (`processor.rs:1444-1456, 1509-1529`):
       Unlike `deposit`, `withdraw`, and `swap`, `process_withdrawpnl` omits `user_pnl_coin != amm.coin_vault`
       and `user_pnl_pc != amm.pc_vault`. Passing a vault as its own destination executes an SPL Token
       self-transfer no-op while clearing `need_take_pnl := 0`, forfeiting accrued protocol fees to LPs.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.RaydiumAmmV4

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk

/-! ### 1. Constants & Arithmetic Helpers (`math.rs`, `state.rs`) -/

def U64_MAX : Nat := 18446744073709551615
def TEN_THOUSAND : Nat := 10000

/-- `math.rs:18-25`: `SwapDirection`. -/
inductive SwapDirection where
  | pc2Coin   -- Input pc, output coin
  | coin2Pc   -- Input coin, output pc
  deriving DecidableEq, Repr, Inhabited

/-- `math.rs:31-36`: `RoundDirection`. -/
inductive RoundDirection where
  | floor
  | ceiling
  deriving DecidableEq, Repr, Inhabited

/-- `math.rs:485-505`: `CheckedCeilDiv::checked_ceil_div`. -/
def checkedCeilDiv (num denom : Nat) : RuntimeResult Nat :=
  if denom = 0 then
    .error (.ProgramError 100) -- CheckedDivOverflow
  else
    let q := num / denom
    let r := num % denom
    .ok (if r ≠ 0 then q + 1 else q)

/-- `math.rs:106-116`: `Calculator::normalize_decimal_v2`. -/
def normalizeDecimalV2 (val nativeDecimal sysDecimalValue : Nat) : Nat :=
  (val * sysDecimalValue) / (10 ^ nativeDecimal)

/-- `math.rs:96-104`: `Calculator::restore_decimal`. -/
def restoreDecimal (val nativeDecimal sysDecimalValue : Nat) : Nat :=
  if sysDecimalValue = 0 then 0
  else (val * (10 ^ nativeDecimal)) / sysDecimalValue

/-- `math.rs:50-60`: `Calculator::calc_x_power`. -/
def calcXPower (lastX lastY curX curY : Nat) : RuntimeResult Nat :=
  if curY = 0 then .error (.ProgramError 101)
  else .ok ((lastX * lastY * curX) / curY)

/-- `math.rs:289-325`: `Calculator::swap_token_amount_base_in`. -/
def swapTokenAmountBaseIn (amountIn totalPc totalCoin : Nat) (dir : SwapDirection) : RuntimeResult Nat :=
  match dir with
  | .coin2Pc =>
      let denom := totalCoin + amountIn
      if denom = 0 then .error (.ProgramError 102)
      else .ok ((totalPc * amountIn) / denom)
  | .pc2Coin =>
      let denom := totalPc + amountIn
      if denom = 0 then .error (.ProgramError 102)
      else .ok ((totalCoin * amountIn) / denom)

/-- `math.rs:327-367`: `Calculator::swap_token_amount_base_out`. -/
def swapTokenAmountBaseOut (amountOut totalPc totalCoin : Nat) (dir : SwapDirection) : RuntimeResult Nat :=
  match dir with
  | .coin2Pc =>
      if totalPc ≤ amountOut then .error (.ProgramError 103)
      else checkedCeilDiv (totalCoin * amountOut) (totalPc - amountOut)
  | .pc2Coin =>
      if totalCoin ≤ amountOut then .error (.ProgramError 103)
      else checkedCeilDiv (totalPc * amountOut) (totalCoin - amountOut)

/-- `math.rs:380-400`: `InvariantToken::exchange_coin_to_pc`. -/
def exchangeCoinToPc (poolCoin poolPc tokenCoin : Nat) (round : RoundDirection) : RuntimeResult Nat := do
  if poolCoin = 0 then .error (.ProgramError 104)
  else
    let res ← match round with
      | .floor => .ok ((tokenCoin * poolPc) / poolCoin)
      | .ceiling => checkedCeilDiv (tokenCoin * poolPc) poolCoin
    if res ≤ U64_MAX then .ok res else .error (.ProgramError 105)

/-- `math.rs:403-423`: `InvariantToken::exchange_pc_to_coin`. -/
def exchangePcToCoin (poolCoin poolPc tokenPc : Nat) (round : RoundDirection) : RuntimeResult Nat := do
  if poolPc = 0 then .error (.ProgramError 104)
  else
    let res ← match round with
      | .floor => .ok ((tokenPc * poolCoin) / poolPc)
      | .ceiling => checkedCeilDiv (tokenPc * poolCoin) poolPc
    if res ≤ U64_MAX then .ok res else .error (.ProgramError 105)

/-- `math.rs:435-455`: `InvariantPool::exchange_pool_to_token`. -/
def exchangePoolToToken (tokenInput tokenTotal tokenTotalAmount : Nat) (round : RoundDirection) : RuntimeResult Nat := do
  if tokenTotal = 0 then .error (.ProgramError 104)
  else
    let res ← match round with
      | .floor => .ok ((tokenTotalAmount * tokenInput) / tokenTotal)
      | .ceiling => checkedCeilDiv (tokenTotalAmount * tokenInput) tokenTotal
    if res ≤ U64_MAX then .ok res else .error (.ProgramError 105)

/-- `math.rs:457-477`: `InvariantPool::exchange_token_to_pool`. -/
def exchangeTokenToPool (tokenInput tokenTotal poolTotalAmount : Nat) (round : RoundDirection) : RuntimeResult Nat := do
  if tokenTotal = 0 then .error (.ProgramError 104)
  else
    let res ← match round with
      | .floor => .ok ((poolTotalAmount * tokenInput) / tokenTotal)
      | .ceiling => checkedCeilDiv (poolTotalAmount * tokenInput) tokenTotal
    if res ≤ U64_MAX then .ok res else .error (.ProgramError 105)

/-! ### 2. State Definitions (`state.rs`) -/

/-- `state.rs:221-235`: `AmmStatus`. -/
inductive AmmStatus where
  | uninitialized  -- 0
  | initialized    -- 1
  | disabled       -- 2
  | withdrawOnly   -- 3
  | liquidityOnly  -- 4
  | orderBookOnly  -- 5
  | swapOnly       -- 6
  | waitingTrade   -- 7
  deriving DecidableEq, Repr, Inhabited

namespace AmmStatus

/-- `state.rs:270-281`: `deposit_permission`. -/
def depositPermission : AmmStatus → Bool
  | .uninitialized => false
  | .initialized   => true
  | .disabled      => false
  | .withdrawOnly  => false
  | .liquidityOnly => true
  | .orderBookOnly => true
  | .swapOnly      => true
  | .waitingTrade  => true

/-- `state.rs:283-294`: `withdraw_permission`. -/
def withdrawPermission : AmmStatus → Bool
  | .uninitialized => false
  | .initialized   => true
  | .disabled      => false
  | .withdrawOnly  => true
  | .liquidityOnly => true
  | .orderBookOnly => true
  | .swapOnly      => true
  | .waitingTrade  => true

/-- `state.rs:296-307`: `swap_permission`. -/
def swapPermission : AmmStatus → Bool
  | .uninitialized => false
  | .initialized   => true
  | .disabled      => false
  | .withdrawOnly  => false
  | .liquidityOnly => false
  | .orderBookOnly => false
  | .swapOnly      => true
  | .waitingTrade  => true

/-- `state.rs:263-268`: `valid_status`. -/
def validStatus : AmmStatus → Bool
  | .uninitialized => false
  | _ => true

end AmmStatus

/-- `state.rs:430-451`: `Fees`. -/
structure Fees where
  minSeparateNumerator   : Nat
  minSeparateDenominator : Nat
  tradeFeeNumerator      : Nat
  tradeFeeDenominator    : Nat
  pnlNumerator           : Nat
  pnlDenominator         : Nat
  swapFeeNumerator       : Nat
  swapFeeDenominator     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `state.rs:420-426, 455-461`: `Fees::validate`. -/
def Fees.isValid (f : Fees) : Bool :=
  f.minSeparateDenominator > 0 && f.minSeparateNumerator < f.minSeparateDenominator &&
  f.tradeFeeDenominator > 0    && f.tradeFeeNumerator < f.tradeFeeDenominator &&
  f.pnlDenominator > 0         && f.pnlNumerator < f.pnlDenominator &&
  f.swapFeeDenominator > 0     && f.swapFeeNumerator < f.swapFeeDenominator

/-- `state.rs:540-578`: `StateData` (active fields). -/
structure StateData where
  needTakePnlCoin : Nat
  needTakePnlPc   : Nat
  poolOpenTime    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `state.rs:603-674`: `AmmInfo`. -/
structure AmmInfo where
  status          : AmmStatus
  nonce           : Nat
  coinDecimals    : Nat
  pcDecimals      : Nat
  sysDecimalValue : Nat
  fees            : Fees
  stateData       : StateData
  coinVault       : Pubkey
  pcVault         : Pubkey
  coinVaultMint   : Pubkey
  pcVaultMint     : Pubkey
  lpMint          : Pubkey
  targetOrders    : Pubkey
  ammOwner        : Pubkey
  lpAmount        : Nat
  recentEpoch     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `state.rs:82-112`: `TargetOrders` (active PnL tracking fields). -/
structure TargetOrders where
  owner    : Pubkey
  calcPnlX : Nat
  calcPnlY : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `state.rs:780-791`: `AmmConfig`. -/
structure AmmConfig where
  pnlOwner      : Pubkey
  cancelOwner   : Pubkey
  createPoolFee : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Full Raydium AMM v4 on-chain world state (pool + config + target + SPL Token ledger). -/
structure RaydiumWorld where
  ammPk        : Pubkey
  ammAuthority : Pubkey
  amm          : AmmInfo
  target       : TargetOrders
  config       : AmmConfig
  tokens       : TokenState

/-! ### 3. Exact `calc_take_pnl` (`processor.rs:167-281`) & `calc_total_without_take_pnl` (`math.rs:238-250`) -/

/-- `math.rs:238-250`: `Calculator::calc_total_without_take_pnl_no_orderbook`. -/
def calcTotalWithoutTakePnl (pcAmount coinAmount : Nat) (amm : AmmInfo) : RuntimeResult (Nat × Nat) :=
  if pcAmount < amm.stateData.needTakePnlPc then
    .error (.ProgramError 200) -- CheckedSubOverflow
  else if coinAmount < amm.stateData.needTakePnlCoin then
    .error (.ProgramError 200) -- CheckedSubOverflow
  else
    .ok (pcAmount - amm.stateData.needTakePnlPc, coinAmount - amm.stateData.needTakePnlCoin)

/-- Outcome of `calc_take_pnl` (`processor.rs:167-281`). -/
structure CalcPnlOutcome where
  deltaX        : Nat
  deltaY        : Nat
  pcPnlAmount   : Nat
  coinPnlAmount : Nat
  newTotalPc    : Nat
  newTotalCoin  : Nat
  newNeedPc     : Nat
  newNeedCoin   : Nat
  deriving DecidableEq, Repr

/--
  1:1 verbatim translation of `Processor::calc_take_pnl` (`processor.rs:167-281`).
  NOTE: Preserves the EXACT line 190-191 guard (`pool_pc * pool_coin >= calc_pc * calc_coin`)
  AND the exact `x1.checked_sub(x2)` check at line 213 (returning `ProgramError 203` on underflow/panic).
-/
def calcTakePnl (target : TargetOrders) (amm : AmmInfo)
    (totalPc totalCoin x1 y1 : Nat) : RuntimeResult CalcPnlOutcome :=
  let calcPcAmount   := restoreDecimal target.calcPnlX amm.pcDecimals amm.sysDecimalValue
  let calcCoinAmount := restoreDecimal target.calcPnlY amm.coinDecimals amm.sysDecimalValue
  -- processor.rs:190-191
  if totalPc * totalCoin < calcPcAmount * calcCoinAmount then
    .error (.ProgramError 201) -- CalcPnlError
  else if y1 = 0 || x1 = 0 || amm.fees.pnlDenominator = 0 then
    .error (.ProgramError 202) -- DivByZero panic
  else
    let x2Power := (target.calcPnlX * target.calcPnlY * x1) / y1
    let x2 := Nat.sqrt x2Power
    let y2 := (x2 * y1) / x1
    -- processor.rs:213-214: `x1.checked_sub(x2).unwrap()` / `y1.checked_sub(y2).unwrap()`
    if x1 < x2 || y1 < y2 then
      .error (.ProgramError 203) -- PANIC: checked_sub underflow!
    else
      let diffX := x1 - x2
      let diffY := y1 - y2
      let deltaX := (diffX * amm.fees.pnlNumerator) / amm.fees.pnlDenominator
      let deltaY := (diffY * amm.fees.pnlNumerator) / amm.fees.pnlDenominator
      let diffPcPnl   := restoreDecimal diffX amm.pcDecimals amm.sysDecimalValue
      let diffCoinPnl := restoreDecimal diffY amm.coinDecimals amm.sysDecimalValue
      let pcPnlAmount   := (diffPcPnl * amm.fees.pnlNumerator) / amm.fees.pnlDenominator
      let coinPnlAmount := (diffCoinPnl * amm.fees.pnlNumerator) / amm.fees.pnlDenominator
      if pcPnlAmount > U64_MAX || coinPnlAmount > U64_MAX then
        .error (.ProgramError 204) -- as_u64 panic
      else if pcPnlAmount ≠ 0 && coinPnlAmount ≠ 0 then
        if amm.stateData.needTakePnlPc + pcPnlAmount > U64_MAX ||
           amm.stateData.needTakePnlCoin + coinPnlAmount > U64_MAX ||
           totalPc < pcPnlAmount || totalCoin < coinPnlAmount then
          .error (.ProgramError 205)
        else
          .ok {
            deltaX        := deltaX
            deltaY        := deltaY
            pcPnlAmount   := pcPnlAmount
            coinPnlAmount := coinPnlAmount
            newTotalPc    := totalPc - pcPnlAmount
            newTotalCoin  := totalCoin - coinPnlAmount
            newNeedPc     := amm.stateData.needTakePnlPc + pcPnlAmount
            newNeedCoin   := amm.stateData.needTakePnlCoin + coinPnlAmount
          }
      else
        .ok {
          deltaX        := 0
          deltaY        := 0
          pcPnlAmount   := 0
          coinPnlAmount := 0
          newTotalPc    := totalPc
          newTotalCoin  := totalCoin
          newNeedPc     := amm.stateData.needTakePnlPc
          newNeedCoin   := amm.stateData.needTakePnlCoin
        }

/-! ### 4. Token CPI Lift Helpers (`invokers.rs`) -/

def liftTokenResult {α : Type} : TokenResult α → RuntimeResult α
  | .ok v    => .ok v
  | .error _ => .error (.ProgramError 300)

/-- `Invokers::token_transfer` / `token_transfer_with_authority` (`invokers.rs:148-195`).
    Always invokes Legacy `spl_token::id()` (`TokenProgramKind.splToken`). -/
def cpiLegacyTransfer (st : TokenState) (srcPk dstPk authPk : Pubkey)
    (isSig : Bool) (amount : Nat) : RuntimeResult TokenState := do
  match st.accounts srcPk with
  | none => .error (.ProgramError 301)
  | some src =>
    match st.mints src.mint with
    | none => .error (.ProgramError 302)
    | some mint =>
      let out ← liftTokenResult
        (transferChecked st .splToken srcPk src.mint dstPk authPk isSig amount mint.decimals)
      .ok out.newState

/-- `Invokers::token_mint_to` (`invokers.rs:120-145`). Legacy `spl_token` only. -/
def cpiLegacyMintTo (st : TokenState) (mintPk dstPk authPk : Pubkey)
    (isSig : Bool) (amount : Nat) : RuntimeResult TokenState := do
  match st.mints mintPk, st.accounts dstPk with
  | some mint, some dst =>
      if !isSig then .error (.ProgramError 303)
      else if mint.programKind ≠ .splToken || dst.programKind ≠ .splToken then .error (.ProgramError 304)
      else if !mint.isInitialized || dst.state ≠ .initialized then .error (.ProgramError 305)
      else if dst.mint ≠ mintPk then .error (.ProgramError 306)
      else if mint.mintAuthority ≠ some authPk then .error (.ProgramError 307)
      else if mint.supply + amount > U64_MAX || dst.amount + amount > U64_MAX then .error (.ProgramError 308)
      else
        let st1 := st.setMint mintPk { mint with supply := mint.supply + amount }
        .ok (st1.setAccount dstPk { dst with amount := dst.amount + amount })
  | _, _ => .error (.ProgramError 309)

/-- `Invokers::token_burn` (`invokers.rs:42-63`). Legacy `spl_token` only. -/
def cpiLegacyBurn (st : TokenState) (burnPk mintPk ownerPk : Pubkey)
    (isSig : Bool) (amount : Nat) : RuntimeResult TokenState := do
  match st.mints mintPk, st.accounts burnPk with
  | some mint, some acc =>
      if !isSig then .error (.ProgramError 310)
      else if mint.programKind ≠ .splToken || acc.programKind ≠ .splToken then .error (.ProgramError 311)
      else if !mint.isInitialized || acc.state ≠ .initialized then .error (.ProgramError 312)
      else if acc.mint ≠ mintPk then .error (.ProgramError 313)
      else if acc.owner ≠ ownerPk then .error (.ProgramError 314)
      else if acc.amount < amount || mint.supply < amount then .error (.ProgramError 315)
      else
        let st1 := st.setAccount burnPk { acc with amount := acc.amount - amount }
        .ok (st1.setMint mintPk { mint with supply := mint.supply - amount })
  | _, _ => .error (.ProgramError 316)

/-! ### 5. Instruction State Transitions (`processor.rs`) -/

/-- Helper: `processor.rs:1927-1938` status check & `WaitingTrade -> SwapOnly` transition. -/
def resolveSwapStatus (status : AmmStatus) (poolOpenTime clockTimestamp : Nat) : RuntimeResult AmmStatus :=
  if !status.swapPermission then .error (.ProgramError 10)
  else if status = .waitingTrade then
    if clockTimestamp < poolOpenTime then .error (.ProgramError 10)
    else .ok .swapOnly
  else .ok status

/-- Helper: `processor.rs:1947-1956` swap direction resolution. -/
def resolveSwapDir (userSrcMint userDstMint coinMint pcMint : Pubkey) : RuntimeResult SwapDirection :=
  if userSrcMint = coinMint && userDstMint = pcMint then .ok .coin2Pc
  else if userSrcMint = pcMint && userDstMint = coinMint then .ok .pc2Coin
  else .error (.ProgramError 11)

/-- Helper: `processor.rs:1200-1303` deposit amount & LP minting calculation. -/
def calcDepositAmounts (totalCoin totalPc lpAmount maxCoinAmount maxPcAmount baseSide : Nat)
    (otherAmountMin : Option Nat) : RuntimeResult (Nat × Nat × Nat) := do
  if baseSide = 0 then do
    let dPc ← exchangeCoinToPc totalCoin totalPc maxCoinAmount .ceiling
    let dCoin := maxCoinAmount
    if dPc > maxPcAmount then .error (.ProgramError 15)
    match otherAmountMin with
    | some m => if dPc < m then .error (.ProgramError 15) else pure ()
    | none => pure ()
    let mLp ← exchangeTokenToPool dCoin totalCoin lpAmount .floor
    .ok (dCoin, dPc, mLp)
  else do
    let dCoin ← exchangePcToCoin totalCoin totalPc maxPcAmount .ceiling
    let dPc := maxPcAmount
    if dCoin > maxCoinAmount then .error (.ProgramError 15)
    match otherAmountMin with
    | some m => if dCoin < m then .error (.ProgramError 15) else pure ()
    | none => pure ()
    let mLp ← exchangeTokenToPool dPc totalPc lpAmount .floor
    .ok (dCoin, dPc, mLp)

/-- Helper: `processor.rs:1738-1749` conditional `calc_take_pnl` in `process_withdraw`. -/
def resolveWithdrawPnl (w : RaydiumWorld) (totalPc0 totalCoin0 x1 y1 : Nat) :
    RuntimeResult (Nat × Nat × Nat × Nat × Nat × Nat) := do
  if w.amm.status ≠ .withdrawOnly then do
    let pnl ← calcTakePnl w.target w.amm totalPc0 totalCoin0 x1 y1
    .ok (pnl.deltaX, pnl.deltaY, pnl.newTotalPc, pnl.newTotalCoin, pnl.newNeedPc, pnl.newNeedCoin)
  else
    .ok (0, 0, totalPc0, totalCoin0, w.amm.stateData.needTakePnlPc, w.amm.stateData.needTakePnlCoin)

/--
  1:1 translation of `process_swap_base_in` (`processor.rs:1843-2051`) and
  `process_swap_base_in_v2` (`processor.rs:2266-2453`).
-/
def stepSwapBaseIn (w : RaydiumWorld)
    (tokenProgramPk authorityPk coinVaultPk pcVaultPk userSrcPk userDstPk userOwnerPk : Pubkey)
    (userOwnerIsSigner : Bool) (clockTimestamp clockEpoch : Nat)
    (amountIn minimumAmountOut : Nat) : RuntimeResult RaydiumWorld := do
  -- AmmInfo::load_mut_checked (`state.rs:692`)
  if w.amm.status = .uninitialized then .error (.ProgramError 1)
  -- processor.rs:1868
  if w.amm.pcVaultMint = w.amm.coinVaultMint then .error (.ProgramError 2)
  -- processor.rs:1882
  if !userOwnerIsSigner then .error (.ProgramError 3)
  -- processor.rs:1885: strict Legacy spl_token::id() binding
  if tokenProgramPk ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 4)
  -- processor.rs:1892
  if authorityPk ≠ w.ammAuthority then .error (.ProgramError 5)
  -- processor.rs:1897-1908
  if coinVaultPk ≠ w.amm.coinVault then .error (.ProgramError 6)
  if pcVaultPk ≠ w.amm.pcVault then .error (.ProgramError 7)
  -- processor.rs:1910-1917: duplicate vault rejection
  if userSrcPk = w.amm.pcVault || userSrcPk = w.amm.coinVault then .error (.ProgramError 8)
  if userDstPk = w.amm.pcVault || userDstPk = w.amm.coinVault then .error (.ProgramError 8)
  -- processor.rs:1919-1925: unpack token accounts (owned by spl_token)
  let coinVault ← match w.tokens.accounts coinVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let pcVault ← match w.tokens.accounts pcVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userSrc ← match w.tokens.accounts userSrcPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userDst ← match w.tokens.accounts userDstPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  -- processor.rs:1927-1938: status & WaitingTrade -> SwapOnly transition
  let newStatus ← resolveSwapStatus w.amm.status w.amm.stateData.poolOpenTime clockTimestamp
  -- processor.rs:1940-1945
  let (totalPc, totalCoin) ← calcTotalWithoutTakePnl pcVault.amount coinVault.amount w.amm
  -- processor.rs:1947-1956: direction
  let dir ← resolveSwapDir userSrc.mint userDst.mint coinVault.mint pcVault.mint
  -- processor.rs:1957
  if userSrc.amount < amountIn then .error (.ProgramError 12)
  -- processor.rs:1970-1982
  let swapFee ← checkedCeilDiv (amountIn * w.amm.fees.swapFeeNumerator) w.amm.fees.swapFeeDenominator
  if amountIn < swapFee then .error (.ProgramError 13)
  let swapInAfterFee := amountIn - swapFee
  let swapAmountOut ← swapTokenAmountBaseIn swapInAfterFee totalPc totalCoin dir
  if swapAmountOut > U64_MAX then .error (.ProgramError 14)
  -- processor.rs:1993-1998
  if swapAmountOut < minimumAmountOut then .error (.ProgramError 15)
  if swapAmountOut = 0 || amountIn = 0 then .error (.ProgramError 16)
  -- processor.rs:2000-2047
  let tokens' ← match dir with
    | .coin2Pc => do
        if swapAmountOut ≥ totalPc then .error (.ProgramError 17)
        let t1 ← cpiLegacyTransfer w.tokens userSrcPk coinVaultPk userOwnerPk true amountIn
        cpiLegacyTransfer t1 pcVaultPk userDstPk authorityPk true swapAmountOut
    | .pc2Coin => do
        if swapAmountOut ≥ totalCoin then .error (.ProgramError 17)
        let t1 ← cpiLegacyTransfer w.tokens userSrcPk pcVaultPk userOwnerPk true amountIn
        cpiLegacyTransfer t1 coinVaultPk userDstPk authorityPk true swapAmountOut
  .ok { w with
    amm := { w.amm with status := newStatus, recentEpoch := clockEpoch }
    tokens := tokens'
  }

/--
  1:1 translation of `process_swap_base_out` (`processor.rs:2053-2264`) and
  `process_swap_base_out_v2` (`processor.rs:2455-2642`).
-/
def stepSwapBaseOut (w : RaydiumWorld)
    (tokenProgramPk authorityPk coinVaultPk pcVaultPk userSrcPk userDstPk userOwnerPk : Pubkey)
    (userOwnerIsSigner : Bool) (clockTimestamp clockEpoch : Nat)
    (maxAmountIn amountOut : Nat) : RuntimeResult RaydiumWorld := do
  if w.amm.status = .uninitialized then .error (.ProgramError 1)
  if w.amm.pcVaultMint = w.amm.coinVaultMint then .error (.ProgramError 2)
  if !userOwnerIsSigner then .error (.ProgramError 3)
  if tokenProgramPk ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 4)
  if authorityPk ≠ w.ammAuthority then .error (.ProgramError 5)
  if coinVaultPk ≠ w.amm.coinVault then .error (.ProgramError 6)
  if pcVaultPk ≠ w.amm.pcVault then .error (.ProgramError 7)
  if userSrcPk = w.amm.pcVault || userSrcPk = w.amm.coinVault then .error (.ProgramError 8)
  if userDstPk = w.amm.pcVault || userDstPk = w.amm.coinVault then .error (.ProgramError 8)
  let coinVault ← match w.tokens.accounts coinVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let pcVault ← match w.tokens.accounts pcVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userSrc ← match w.tokens.accounts userSrcPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userDst ← match w.tokens.accounts userDstPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let newStatus ← resolveSwapStatus w.amm.status w.amm.stateData.poolOpenTime clockTimestamp
  let (totalPc, totalCoin) ← calcTotalWithoutTakePnl pcVault.amount coinVault.amount w.amm
  let dir ← resolveSwapDir userSrc.mint userDst.mint coinVault.mint pcVault.mint
  -- processor.rs:2172-2191
  let swapInBeforeFee ← swapTokenAmountBaseOut amountOut totalPc totalCoin dir
  if w.amm.fees.swapFeeDenominator ≤ w.amm.fees.swapFeeNumerator then .error (.ProgramError 13)
  let swapInAfterFee ← checkedCeilDiv
    (swapInBeforeFee * w.amm.fees.swapFeeDenominator)
    (w.amm.fees.swapFeeDenominator - w.amm.fees.swapFeeNumerator)
  if swapInAfterFee > U64_MAX then .error (.ProgramError 14)
  -- processor.rs:2202-2210
  if userSrc.amount < swapInAfterFee then .error (.ProgramError 12)
  if maxAmountIn < swapInAfterFee then .error (.ProgramError 15)
  if swapInAfterFee = 0 || amountOut = 0 then .error (.ProgramError 16)
  -- processor.rs:2212-2260
  let tokens' ← match dir with
    | .coin2Pc => do
        if amountOut ≥ totalPc then .error (.ProgramError 17)
        let t1 ← cpiLegacyTransfer w.tokens userSrcPk coinVaultPk userOwnerPk true swapInAfterFee
        cpiLegacyTransfer t1 pcVaultPk userDstPk authorityPk true amountOut
    | .pc2Coin => do
        if amountOut ≥ totalCoin then .error (.ProgramError 17)
        let t1 ← cpiLegacyTransfer w.tokens userSrcPk pcVaultPk userOwnerPk true swapInAfterFee
        cpiLegacyTransfer t1 coinVaultPk userDstPk authorityPk true amountOut
  .ok { w with
    amm := { w.amm with status := newStatus, recentEpoch := clockEpoch }
    tokens := tokens'
  }

/--
  1:1 translation of `process_deposit` (`processor.rs:989-1374`).
-/
def stepDeposit (w : RaydiumWorld)
    (tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk : Pubkey)
    (userCoinPk userPcPk userLpPk userOwnerPk : Pubkey)
    (userOwnerIsSigner : Bool) (clockEpoch : Nat)
    (maxCoinAmount maxPcAmount baseSide : Nat) (otherAmountMin : Option Nat) :
    RuntimeResult RaydiumWorld := do
  if w.amm.status = .uninitialized then .error (.ProgramError 1)
  if w.amm.pcVaultMint = w.amm.coinVaultMint then .error (.ProgramError 2)
  if maxCoinAmount = 0 || maxPcAmount = 0 then .error (.ProgramError 16)
  if !userOwnerIsSigner then .error (.ProgramError 3)
  if !w.amm.status.depositPermission then .error (.ProgramError 10)
  if authorityPk ≠ w.ammAuthority then .error (.ProgramError 5)
  if tokenProgramPk ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 4)
  -- processor.rs:1117-1125
  if coinVaultPk ≠ w.amm.coinVault || userCoinPk = w.amm.coinVault then .error (.ProgramError 6)
  if pcVaultPk ≠ w.amm.pcVault || userPcPk = w.amm.pcVault then .error (.ProgramError 7)
  if lpMintPk ≠ w.amm.lpMint then .error (.ProgramError 18)
  if targetPk ≠ w.amm.targetOrders || w.target.owner ≠ w.ammPk then .error (.ProgramError 19)
  let coinVault ← match w.tokens.accounts coinVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let pcVault ← match w.tokens.accounts pcVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userCoin ← match w.tokens.accounts userCoinPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userPc ← match w.tokens.accounts userPcPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let (totalPc0, totalCoin0) ← calcTotalWithoutTakePnl pcVault.amount coinVault.amount w.amm
  let x1 := normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue
  let y1 := normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue
  let pnl ← calcTakePnl w.target w.amm totalPc0 totalCoin0 x1 y1
  let totalPc := pnl.newTotalPc
  let totalCoin := pnl.newTotalCoin
  -- processor.rs:1180
  if w.amm.lpAmount = 0 then .error (.ProgramError 20)
  -- processor.rs:1200-1303
  let (deductCoin, deductPc, mintLp) ←
    calcDepositAmounts totalCoin totalPc w.amm.lpAmount maxCoinAmount maxPcAmount baseSide otherAmountMin
  -- processor.rs:1319-1325
  if deductCoin > userCoin.amount || deductPc > userPc.amount then .error (.ProgramError 12)
  if mintLp = 0 || deductCoin = 0 || deductPc = 0 then .error (.ProgramError 16)
  if w.amm.lpAmount + mintLp > U64_MAX then .error (.ProgramError 21)
  -- processor.rs:1327-1349
  let t1 ← cpiLegacyTransfer w.tokens userCoinPk coinVaultPk userOwnerPk true deductCoin
  let t2 ← cpiLegacyTransfer t1 userPcPk pcVaultPk userOwnerPk true deductPc
  let t3 ← cpiLegacyMintTo t2 lpMintPk userLpPk authorityPk true mintLp
  let newCalcX := x1 + normalizeDecimalV2 deductPc w.amm.pcDecimals w.amm.sysDecimalValue - pnl.deltaX
  let newCalcY := y1 + normalizeDecimalV2 deductCoin w.amm.coinDecimals w.amm.sysDecimalValue - pnl.deltaY
  .ok { w with
    amm := { w.amm with
      stateData := { w.amm.stateData with
        needTakePnlPc := pnl.newNeedPc
        needTakePnlCoin := pnl.newNeedCoin
      }
      lpAmount := w.amm.lpAmount + mintLp
      recentEpoch := clockEpoch
    }
    target := { w.target with calcPnlX := newCalcX, calcPnlY := newCalcY }
    tokens := t3
  }

/--
  1:1 translation of `process_withdraw` (`processor.rs:1543-1841`).
-/
def stepWithdraw (w : RaydiumWorld)
    (tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk : Pubkey)
    (userLpPk userCoinPk userPcPk userOwnerPk : Pubkey)
    (userOwnerIsSigner : Bool) (clockEpoch : Nat)
    (withdrawAmount : Nat) (minCoinAmount minPcAmount : Option Nat) :
    RuntimeResult RaydiumWorld := do
  if !userOwnerIsSigner then .error (.ProgramError 3)
  if w.amm.status = .uninitialized then .error (.ProgramError 1)
  if targetPk ≠ w.amm.targetOrders || w.target.owner ≠ w.ammPk then .error (.ProgramError 19)
  if !w.amm.status.withdrawPermission then .error (.ProgramError 10)
  if authorityPk ≠ w.ammAuthority then .error (.ProgramError 5)
  if tokenProgramPk ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 4)
  -- processor.rs:1668-1675
  if coinVaultPk ≠ w.amm.coinVault || userCoinPk = w.amm.coinVault then .error (.ProgramError 6)
  if pcVaultPk ≠ w.amm.pcVault || userPcPk = w.amm.pcVault then .error (.ProgramError 7)
  if lpMintPk ≠ w.amm.lpMint then .error (.ProgramError 18)
  let coinVault ← match w.tokens.accounts coinVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let pcVault ← match w.tokens.accounts pcVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userCoin ← match w.tokens.accounts userCoinPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userPc ← match w.tokens.accounts userPcPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  -- processor.rs:1696-1702
  if userCoin.mint ≠ coinVault.mint || w.amm.coinVaultMint ≠ userCoin.mint then .error (.ProgramError 11)
  if userPc.mint ≠ pcVault.mint || w.amm.pcVaultMint ≠ userPc.mint then .error (.ProgramError 11)
  let lpMint ← match w.tokens.mints lpMintPk with
    | some m => if m.programKind = .splToken then .ok m else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userLp ← match w.tokens.accounts userLpPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  -- processor.rs:1707-1718
  if userLp.owner ≠ userOwnerPk then .error (.ProgramError 3)
  if userLp.mint ≠ lpMintPk then .error (.ProgramError 18)
  if withdrawAmount > userLp.amount then .error (.ProgramError 12)
  if withdrawAmount > lpMint.supply || withdrawAmount ≥ w.amm.lpAmount then .error (.ProgramError 20)
  let (totalPc0, totalCoin0) ← calcTotalWithoutTakePnl pcVault.amount coinVault.amount w.amm
  let x1 := normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue
  let y1 := normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue
  -- processor.rs:1738-1749
  let (deltaX, deltaY, totalPc, totalCoin, needPc', needCoin') ←
    resolveWithdrawPnl w totalPc0 totalCoin0 x1 y1
  -- processor.rs:1752-1761
  let coinAmount ← exchangePoolToToken withdrawAmount w.amm.lpAmount totalCoin .floor
  let pcAmount ← exchangePoolToToken withdrawAmount w.amm.lpAmount totalPc .floor
  if withdrawAmount = 0 || coinAmount = 0 || pcAmount = 0 then .error (.ProgramError 16)
  -- processor.rs:1779-1816
  if !(coinAmount < coinVault.amount && pcAmount < pcVault.amount) then .error (.ProgramError 22)
  match minCoinAmount, minPcAmount with
  | some mc, some mp =>
      if mc > coinAmount || mp > pcAmount then .error (.ProgramError 15) else pure ()
  | _, _ => pure ()
  let t1 ← cpiLegacyTransfer w.tokens coinVaultPk userCoinPk authorityPk true coinAmount
  let t2 ← cpiLegacyTransfer t1 pcVaultPk userPcPk authorityPk true pcAmount
  let t3 ← cpiLegacyBurn t2 userLpPk lpMintPk userOwnerPk true withdrawAmount
  let normPc := normalizeDecimalV2 pcAmount w.amm.pcDecimals w.amm.sysDecimalValue
  let normCoin := normalizeDecimalV2 coinAmount w.amm.coinDecimals w.amm.sysDecimalValue
  if x1 < normPc + deltaX || y1 < normCoin + deltaY then .error (.ProgramError 23)
  .ok { w with
    amm := { w.amm with
      stateData := { w.amm.stateData with
        needTakePnlPc := needPc'
        needTakePnlCoin := needCoin'
      }
      lpAmount := w.amm.lpAmount - withdrawAmount
      recentEpoch := clockEpoch
    }
    target := { w.target with
      calcPnlX := x1 - normPc - deltaX
      calcPnlY := y1 - normCoin - deltaY
    }
    tokens := t3
  }

/--
  1:1 translation of `process_withdrawpnl` (`processor.rs:1376-1540`).
  NOTE: Faithfully omits `userPnlCoinPk ≠ w.amm.coinVault` and `userPnlPcPk ≠ w.amm.pcVault`
  (matching Rust lines 1444-1456 verbatim!).
-/
def stepWithdrawPnl (w : RaydiumWorld)
    (tokenProgramPk authorityPk coinVaultPk pcVaultPk targetPk : Pubkey)
    (userPnlCoinPk userPnlPcPk pnlOwnerPk : Pubkey)
    (pnlOwnerIsSigner : Bool) (clockEpoch : Nat) :
    RuntimeResult RaydiumWorld := do
  if w.amm.status = .uninitialized then .error (.ProgramError 1)
  if authorityPk ≠ w.ammAuthority then .error (.ProgramError 5)
  if !pnlOwnerIsSigner || (pnlOwnerPk ≠ w.amm.ammOwner && pnlOwnerPk ≠ w.config.pnlOwner) then
    .error (.ProgramError 3)
  if coinVaultPk ≠ w.amm.coinVault then .error (.ProgramError 6)
  if pcVaultPk ≠ w.amm.pcVault then .error (.ProgramError 7)
  if tokenProgramPk ≠ SPL_TOKEN_PROGRAM_ID then .error (.ProgramError 4)
  if targetPk ≠ w.amm.targetOrders || w.target.owner ≠ w.ammPk then .error (.ProgramError 19)
  let coinVault ← match w.tokens.accounts coinVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let pcVault ← match w.tokens.accounts pcVaultPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userPnlCoin ← match w.tokens.accounts userPnlCoinPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  let userPnlPc ← match w.tokens.accounts userPnlPcPk with
    | some a => if a.programKind = .splToken then .ok a else .error (.ProgramError 4)
    | none => .error (.ProgramError 9)
  if coinVault.mint ≠ w.amm.coinVaultMint || userPnlCoin.mint ≠ w.amm.coinVaultMint then
    .error (.ProgramError 11)
  if pcVault.mint ≠ w.amm.pcVaultMint || userPnlPc.mint ≠ w.amm.pcVaultMint then
    .error (.ProgramError 11)
  let (totalPc0, totalCoin0) ← calcTotalWithoutTakePnl pcVault.amount coinVault.amount w.amm
  let x1 := normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue
  let y1 := normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue
  let pnl ← calcTakePnl w.target w.amm totalPc0 totalCoin0 x1 y1
  -- processor.rs:1505-1536
  if !(pnl.newNeedCoin ≤ coinVault.amount && pnl.newNeedPc ≤ pcVault.amount) then
    .error (.ProgramError 22)
  let t1 ← cpiLegacyTransfer w.tokens coinVaultPk userPnlCoinPk authorityPk true pnl.newNeedCoin
  let t2 ← cpiLegacyTransfer t1 pcVaultPk userPnlPcPk authorityPk true pnl.newNeedPc
  if x1 < pnl.deltaX || y1 < pnl.deltaY then .error (.ProgramError 23)
  .ok { w with
    amm := { w.amm with
      stateData := { w.amm.stateData with
        needTakePnlCoin := 0
        needTakePnlPc := 0
      }
      recentEpoch := clockEpoch
    }
    target := { w.target with
      calcPnlX := x1 - pnl.deltaX
      calcPnlY := y1 - pnl.deltaY
    }
    tokens := t2
  }

/-- `processor.rs:2644-2708`: `SetParams` parameter variants. -/
inductive SetParamAction where
  | setStatus (status : AmmStatus)
  | setFees (fees : Fees)
  | setOpenTime (openTime : Nat)
  deriving DecidableEq, Repr

/-- 1:1 translation of `process_set_params` (`processor.rs:2644-2708`). -/
def stepSetParams (w : RaydiumWorld) (adminPk : Pubkey) (adminIsSigner : Bool)
    (clockEpoch : Nat) (param : SetParamAction) : RuntimeResult RaydiumWorld := do
  if w.amm.status = .uninitialized then .error (.ProgramError 1)
  if !adminIsSigner || adminPk ≠ w.amm.ammOwner then .error (.ProgramError 3)
  match param with
  | .setStatus st =>
      if !st.validStatus then .error (.ProgramError 16)
      else .ok { w with amm := { w.amm with status := st, recentEpoch := clockEpoch } }
  | .setFees f =>
      if !f.isValid then .error (.ProgramError 24)
      else .ok { w with amm := { w.amm with fees := f, recentEpoch := clockEpoch } }
  | .setOpenTime t =>
      .ok { w with
        amm := { w.amm with
          stateData := { w.amm.stateData with poolOpenTime := t }
          recentEpoch := clockEpoch
        }
      }

/-! ### 6. Core Mathematical Proofs (Constant-Product `k' ≥ k`, Rounding & Zero-Extraction) -/

/-- Helper: `checkedCeilDiv num denom = .ok q → denom > 0 ∧ num ≤ q * denom`. -/
theorem checkedCeilDiv_spec {num denom q : Nat}
    (h : checkedCeilDiv num denom = .ok q) :
    denom > 0 ∧ num ≤ q * denom := by
  unfold checkedCeilDiv at h
  split at h
  · cases h
  · rename_i hne
    have hpos : denom > 0 := Nat.pos_of_ne_zero hne
    injection h with hq
    subst hq
    refine ⟨hpos, ?_⟩
    have hdm := Nat.div_add_mod num denom
    by_cases hrem : num % denom = 0
    · simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [Nat.mul_comm]; omega
    · simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte]
      have hlt : num % denom < denom := Nat.mod_lt num hpos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega

/-- Helper: `checkedCeilDiv` upper bound: `q * denom < num + denom`. -/
theorem checkedCeilDiv_lt {num denom q : Nat}
    (h : checkedCeilDiv num denom = .ok q) :
    q * denom < num + denom := by
  unfold checkedCeilDiv at h
  split at h
  · cases h
  · rename_i hne
    have hpos : denom > 0 := Nat.pos_of_ne_zero hne
    injection h with hq
    subst hq
    have hdm := Nat.div_add_mod num denom
    by_cases hrem : num % denom = 0
    · simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [Nat.mul_comm]; omega
    · simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega

/--
  **Theorem 1 (`swap_base_in_k_monotonic`)**:
  For ANY `x, y, amountIn, swapFee` with `swapFee ≤ amountIn`, `x + (amountIn - swapFee) > 0`,
  and `amountOut = floor(y * (amountIn - swapFee) / (x + amountIn - swapFee)) ≤ y`:
    `(x + amountIn) * (y - amountOut) ≥ x * y`.
  Proves constant-product `k' ≥ k` for BOTH `Coin2PC` and `PC2Coin` in `process_swap_base_in` / `v2`.
-/
theorem swap_base_in_k_monotonic (x y amountIn swapFee : Nat)
    (_hFee : swapFee ≤ amountIn)
    (hDen : x + (amountIn - swapFee) > 0) :
    let dx := amountIn - swapFee
    let out := (y * dx) / (x + dx)
    out ≤ y ∧ (x + amountIn) * (y - out) ≥ x * y := by
  intro dx out
  have hmul : out * (x + dx) ≤ y * dx := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (y * dx) (x + dx)
  have houtLe : out ≤ y := by
    have h1 : y * dx ≤ y * (x + dx) := Nat.mul_le_mul_left y (Nat.le_add_left dx x)
    have h2 : out * (x + dx) ≤ y * (x + dx) := Nat.le_trans hmul h1
    exact Nat.le_of_mul_le_mul_right h2 hDen
  refine ⟨houtLe, ?_⟩
  have hstep1 : (x + dx) * (y - out) ≥ x * y := by
    have hsub : (x + dx) * (y - out) + (x + dx) * out = (x + dx) * y := by
      rw [← Nat.mul_add, Nat.sub_add_cancel houtLe]
    have hexp : (x + dx) * y = x * y + y * dx := by
      rw [Nat.add_mul, Nat.mul_comm dx y]
    have hmul' : (x + dx) * out ≤ y * dx := by rw [Nat.mul_comm]; exact hmul
    omega
  have hxLe : x + dx ≤ x + amountIn := Nat.add_le_add_left (Nat.sub_le amountIn swapFee) x
  exact Nat.le_trans hstep1 (Nat.mul_le_mul_right (y - out) hxLe)

/--
  **Theorem 2 (`swap_base_out_k_monotonic`)**:
  For ANY `x, y, amountOut` with `amountOut < y`, `dx = ceil(x * amountOut / (y - amountOut))`,
  and `amountIn = ceil(dx * feeDen / (feeDen - feeNum))` (with `feeNum < feeDen`):
    `amountIn ≥ dx` and `(x + amountIn) * (y - amountOut) ≥ x * y`.
  Proves constant-product `k' ≥ k` for BOTH `Coin2PC` and `PC2Coin` in `process_swap_base_out` / `v2`.
-/
theorem swap_base_out_k_monotonic (x y amountOut dx amountIn feeNum feeDen : Nat)
    (hOut : amountOut < y)
    (_hFee : feeNum < feeDen)
    (hDx  : checkedCeilDiv (x * amountOut) (y - amountOut) = .ok dx)
    (hIn  : checkedCeilDiv (dx * feeDen) (feeDen - feeNum) = .ok amountIn) :
    amountIn ≥ dx ∧ (x + amountIn) * (y - amountOut) ≥ x * y := by
  have ⟨_, hDxGe⟩ := checkedCeilDiv_spec hDx
  have ⟨hDenPos, hInGe⟩ := checkedCeilDiv_spec hIn
  have hInGeDx : amountIn ≥ dx := by
    have h1 : dx * (feeDen - feeNum) ≤ dx * feeDen :=
      Nat.mul_le_mul_left dx (Nat.sub_le feeDen feeNum)
    have h2 : dx * (feeDen - feeNum) ≤ amountIn * (feeDen - feeNum) := Nat.le_trans h1 hInGe
    exact Nat.le_of_mul_le_mul_right h2 hDenPos
  refine ⟨hInGeDx, ?_⟩
  have hstep1 : (x + dx) * (y - amountOut) ≥ x * y := by
    have h1 : (x + dx) * (y - amountOut) = x * (y - amountOut) + dx * (y - amountOut) :=
      Nat.add_mul x dx (y - amountOut)
    have h2 : x * (y - amountOut) + x * amountOut = x * y := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hOut)]
    omega
  have hxLe : x + dx ≤ x + amountIn := Nat.add_le_add_left hInGeDx x
  exact Nat.le_trans hstep1 (Nat.mul_le_mul_right (y - amountOut) hxLe)

/--
  **Theorem 3 (`deposit_preserves_backing`)**:
  In `process_deposit` (both `base_side == 0` and `base_side != 0`), ceiling-rounding the
  paired deposit token and floor-rounding `mint_lp` guarantees that BOTH `coin/LP` and `pc/LP`
  backing ratios are monotonically non-decreasing:
    `(totalCoin + deductCoin) * lp ≥ totalCoin * (lp + mintLp)`
    `(totalPc + deductPc) * lp ≥ totalPc * (lp + mintLp)`.
-/
theorem deposit_preserves_backing_base_coin (totalCoin totalPc lp deductCoin deductPc mintLp : Nat)
    (hCoinPos : totalCoin > 0)
    (hPcCeil  : checkedCeilDiv (deductCoin * totalPc) totalCoin = .ok deductPc)
    (hMintLp  : mintLp = (lp * deductCoin) / totalCoin) :
    (totalCoin + deductCoin) * lp ≥ totalCoin * (lp + mintLp) ∧
    (totalPc + deductPc) * lp ≥ totalPc * (lp + mintLp) := by
  have ⟨_, hPcGe⟩ := checkedCeilDiv_spec hPcCeil
  have hLpLe : mintLp * totalCoin ≤ lp * deductCoin := by
    rw [hMintLp, Nat.mul_comm]
    exact Nat.mul_div_le (lp * deductCoin) totalCoin
  constructor
  · have h1 : (totalCoin + deductCoin) * lp = totalCoin * lp + deductCoin * lp := Nat.add_mul _ _ _
    have h2 : totalCoin * (lp + mintLp) = totalCoin * lp + totalCoin * mintLp := Nat.mul_add _ _ _
    rw [h1, h2, Nat.mul_comm deductCoin lp, Nat.mul_comm totalCoin mintLp]
    exact Nat.add_le_add_left hLpLe _
  · have h1 : (totalPc + deductPc) * lp = totalPc * lp + deductPc * lp := Nat.add_mul _ _ _
    have h2 : totalPc * (lp + mintLp) = totalPc * lp + totalPc * mintLp := Nat.mul_add _ _ _
    rw [h1, h2]
    apply Nat.add_le_add_left
    -- Need: totalPc * mintLp ≤ deductPc * lp
    have hA : (totalPc * mintLp) * totalCoin ≤ (deductPc * lp) * totalCoin := by
      calc (totalPc * mintLp) * totalCoin
          = totalPc * (mintLp * totalCoin) := by rw [Nat.mul_assoc]
        _ ≤ totalPc * (lp * deductCoin) := Nat.mul_le_mul_left totalPc hLpLe
        _ = lp * (deductCoin * totalPc) := by rw [Nat.mul_left_comm, Nat.mul_comm totalPc deductCoin]
        _ ≤ lp * (deductPc * totalCoin) := Nat.mul_le_mul_left lp hPcGe
        _ = (deductPc * lp) * totalCoin := by rw [← Nat.mul_assoc, Nat.mul_comm lp deductPc]
    exact Nat.le_of_mul_le_mul_right hA hCoinPos

/--
  **Theorem 4 (`withdraw_preserves_backing`)**:
  In `process_withdraw`, floor-rounding both `coin_amount` and `pc_amount` guarantees
  that BOTH `coin/LP` and `pc/LP` backing ratios are monotonically non-decreasing:
    `(totalCoin - coinOut) * lp ≥ totalCoin * (lp - burnLp)`
    `(totalPc - pcOut) * lp ≥ totalPc * (lp - burnLp)`.
-/
theorem withdraw_preserves_backing (totalCoin totalPc lp burnLp : Nat)
    (hBurnLt : burnLp < lp) :
    let coinOut := (totalCoin * burnLp) / lp
    let pcOut := (totalPc * burnLp) / lp
    coinOut ≤ totalCoin ∧ pcOut ≤ totalPc ∧
    (totalCoin - coinOut) * lp ≥ totalCoin * (lp - burnLp) ∧
    (totalPc - pcOut) * lp ≥ totalPc * (lp - burnLp) := by
  intro coinOut pcOut
  have hLpPos : lp > 0 := by omega
  have hC : coinOut * lp ≤ totalCoin * burnLp := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le (totalCoin * burnLp) lp
  have hP : pcOut * lp ≤ totalPc * burnLp := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le (totalPc * burnLp) lp
  have hCLe : coinOut ≤ totalCoin := by
    have := Nat.le_trans hC (Nat.mul_le_mul_left totalCoin (Nat.le_of_lt hBurnLt))
    exact Nat.le_of_mul_le_mul_right this hLpPos
  have hPLe : pcOut ≤ totalPc := by
    have := Nat.le_trans hP (Nat.mul_le_mul_left totalPc (Nat.le_of_lt hBurnLt))
    exact Nat.le_of_mul_le_mul_right this hLpPos
  refine ⟨hCLe, hPLe, ?_, ?_⟩
  · have h1 : (totalCoin - coinOut) * lp + coinOut * lp = totalCoin * lp := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hCLe]
    have h2 : totalCoin * (lp - burnLp) + totalCoin * burnLp = totalCoin * lp := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hBurnLt)]
    omega
  · have h1 : (totalPc - pcOut) * lp + pcOut * lp = totalPc * lp := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hPLe]
    have h2 : totalPc * (lp - burnLp) + totalPc * burnLp = totalPc * lp := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hBurnLt)]
    omega

/--
  **Theorem 5 (`deposit_withdraw_roundtrip_no_extraction`)**:
  Depositing `(deductCoin, deductPc)` to mint `mintLp` and immediately burning `mintLp`
  always yields `coinOut ≤ deductCoin` and `pcOut ≤ deductPc` (zero value extraction!).
-/
theorem deposit_withdraw_roundtrip_no_extraction
    (totalCoin totalPc lp deductCoin deductPc mintLp : Nat)
    (hCoinPos : totalCoin > 0)
    (hLpPos   : lp > 0)
    (hPcCeil  : checkedCeilDiv (deductCoin * totalPc) totalCoin = .ok deductPc)
    (hMintLp  : mintLp = (lp * deductCoin) / totalCoin) :
    let coinOut := ((totalCoin + deductCoin) * mintLp) / (lp + mintLp)
    let pcOut   := ((totalPc + deductPc) * mintLp) / (lp + mintLp)
    coinOut ≤ deductCoin ∧ pcOut ≤ deductPc := by
  intro coinOut pcOut
  have ⟨hB1, hB2⟩ := deposit_preserves_backing_base_coin totalCoin totalPc lp deductCoin deductPc mintLp
    hCoinPos hPcCeil hMintLp
  have hDenPos : lp + mintLp > 0 := by omega
  have hCoinMul : (totalCoin + deductCoin) * mintLp ≤ deductCoin * (lp + mintLp) := by
    have h1 : totalCoin * mintLp ≤ deductCoin * lp := by
      have : mintLp * totalCoin ≤ lp * deductCoin := by
        rw [hMintLp, Nat.mul_comm]; exact Nat.mul_div_le (lp * deductCoin) totalCoin
      rw [Nat.mul_comm totalCoin mintLp, Nat.mul_comm deductCoin lp]; exact this
    rw [Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add_right h1 (deductCoin * mintLp)
  have hPcMul : (totalPc + deductPc) * mintLp ≤ deductPc * (lp + mintLp) := by
    have h1 : totalPc * mintLp ≤ deductPc * lp := by
      have hA : (totalPc * lp) + totalPc * mintLp ≤ (totalPc * lp) + deductPc * lp := by
        rw [← Nat.mul_add, ← Nat.add_mul]; exact hB2
      omega
    rw [Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add_right h1 (deductPc * mintLp)
  constructor
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (lp + mintLp) deductCoin]; exact hCoinMul)
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (lp + mintLp) deductPc]; exact hPcMul)

/-! ### 7. Global Invariant & Inductive Preservation (`SPO-1..SPO-7`) -/

/--
  **Global Protocol Invariant (`GlobalInv w`)** for Raydium AMM v4:
    1. Pool initialized (`amm.status ≠ .uninitialized`)
    2. Distinct vaults & distinct mints (`coinVault ≠ pcVault`, `coinVaultMint ≠ pcVaultMint`)
    3. Valid fee fractions (`amm.fees.isValid = true`)
    4. Vaults exist, are Legacy `Tokenkeg` (`programKind = .splToken`), initialized,
       owned by `ammAuthority`, with matching mints
    5. Mints (`coinMint`, `pcMint`, `lpMint`) exist, are Legacy `Tokenkeg` (`programKind = .splToken`),
       initialized, and `lpMint.freezeAuthority = none`, `lpMint.mintAuthority = some ammAuthority`
    6. **PnL Solvency & Active Liquidity**:
       `coinVault.amount > amm.stateData.needTakePnlCoin ∧ pcVault.amount > amm.stateData.needTakePnlPc`
    7. **LP Supply Conservation & Dead Shares**:
       `amm.lpAmount ≥ lpMint.supply ∧ amm.lpAmount > 0`
-/
def GlobalInv (w : RaydiumWorld) : Prop :=
  w.amm.status ≠ .uninitialized ∧
  w.amm.coinVault ≠ w.amm.pcVault ∧
  w.amm.coinVaultMint ≠ w.amm.pcVaultMint ∧
  w.amm.lpMint ≠ w.amm.coinVaultMint ∧
  w.amm.lpMint ≠ w.amm.pcVaultMint ∧
  w.amm.fees.isValid = true ∧
  (∃ cv pv cm pm lm,
    w.tokens.accounts w.amm.coinVault = some cv ∧
    w.tokens.accounts w.amm.pcVault = some pv ∧
    w.tokens.mints w.amm.coinVaultMint = some cm ∧
    w.tokens.mints w.amm.pcVaultMint = some pm ∧
    w.tokens.mints w.amm.lpMint = some lm ∧
    cv.programKind = .splToken ∧ pv.programKind = .splToken ∧
    cv.state = .initialized ∧ pv.state = .initialized ∧
    cv.owner = w.ammAuthority ∧ pv.owner = w.ammAuthority ∧
    cv.mint = w.amm.coinVaultMint ∧ pv.mint = w.amm.pcVaultMint ∧
    cm.programKind = .splToken ∧ pm.programKind = .splToken ∧ lm.programKind = .splToken ∧
    cm.isInitialized = true ∧ pm.isInitialized = true ∧ lm.isInitialized = true ∧
    lm.freezeAuthority = none ∧ lm.mintAuthority = some w.ammAuthority ∧
    cv.amount > w.amm.stateData.needTakePnlCoin ∧
    pv.amount > w.amm.stateData.needTakePnlPc ∧
    w.amm.lpAmount ≥ lm.supply ∧
    w.amm.lpAmount > 0)

/-- Helper: `cpiLegacyTransfer` exact balance updates, field preservation, & frame condition. -/
theorem cpiLegacyTransfer_spec {st st' : TokenState} {srcPk dstPk authPk : Pubkey}
    {isSig : Bool} {amount : Nat}
    (h : cpiLegacyTransfer st srcPk dstPk authPk isSig amount = .ok st') :
    st'.mints = st.mints ∧
    (∀ pk, pk ≠ srcPk → pk ≠ dstPk → st'.accounts pk = st.accounts pk) ∧
    (∃ src dst, st.accounts srcPk = some src ∧ st.accounts dstPk = some dst ∧
      src.mint = dst.mint ∧
      src.amount ≥ amount ∧
      (srcPk ≠ dstPk →
        ∃ src', st'.accounts srcPk = some src' ∧
          src'.programKind = src.programKind ∧ src'.mint = src.mint ∧
          src'.owner = src.owner ∧ src'.state = src.state ∧
          src'.amount = src.amount - amount ∧
        st'.accounts dstPk = some { dst with amount := dst.amount + amount }) ∧
      (srcPk = dstPk →
        ∃ src', st'.accounts srcPk = some src' ∧
          src'.programKind = src.programKind ∧ src'.mint = src.mint ∧
          src'.owner = src.owner ∧ src'.state = src.state ∧
          src'.amount = src.amount)) := by
  unfold cpiLegacyTransfer at h
  cases hsrc : st.accounts srcPk with
  | none => simp [hsrc] at h
  | some src =>
    simp only [hsrc] at h
    cases hmint : st.mints src.mint with
    | none => simp [hmint] at h
    | some mint =>
      simp only [hmint] at h
      dsimp only [bind, Except.bind, pure, Except.pure] at h
      cases htc : transferChecked st .splToken srcPk src.mint dstPk authPk isSig amount mint.decimals with
      | error e => simp [htc, liftTokenResult] at h
      | ok out =>
        simp only [htc, liftTokenResult] at h
        injection h with hst'
        subst hst'
        unfold transferChecked at htc
        simp only [hmint, hsrc] at htc
        cases hdst : st.accounts dstPk with
        | none => simp [hdst] at htc
        | some dst =>
          simp only [hdst] at htc
          split at htc; · cases htc
          split at htc; · cases htc
          split at htc; · cases htc
          split at htc; · cases htc
          split at htc; · cases htc
          split at htc; · cases htc
          split at htc; · cases htc
          rename_i _ _ hMintOk _ _ _ hAmtNotLt
          have hMintEq : src.mint = dst.mint := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Classical.not_not] at hMintOk
            exact hMintOk.2.symm
          have hAmtGe : src.amount ≥ amount := Nat.le_of_not_lt hAmtNotLt
          cases hauth : authorizeDebit mint src authPk isSig amount with
          | error e => simp [hauth] at htc
          | ok newDel =>
            simp only [hauth] at htc
            by_cases hEq : srcPk = dstPk
            · subst hEq
              simp only [↓reduceIte] at htc
              injection htc with hout; subst hout
              refine ⟨rfl, ?_, src, dst, rfl, rfl, hMintEq, hAmtGe, ?_, ?_⟩
              · intro pk h1 _; simp [TokenState.setAccount, h1]
              · intro hne; exact absurd rfl hne
              · intro _
                cases newDel with
                | none =>
                  exact ⟨{ src with amount := src.amount - 0, withheldFees := src.withheldFees + 0 },
                    by simp [TokenState.setAccount], rfl, rfl, rfl, rfl, by simp⟩
                | some d =>
                  exact ⟨{ src with amount := src.amount - 0, withheldFees := src.withheldFees + 0, delegatedAmount := d },
                    by simp [TokenState.setAccount], rfl, rfl, rfl, rfl, by simp⟩
            · simp only [hEq, ↓reduceIte] at htc
              split at htc; · cases htc
              injection htc with hout; subst hout
              refine ⟨rfl, ?_, src, dst, rfl, rfl, hMintEq, hAmtGe, ?_, ?_⟩
              · intro pk h1 h2; simp [TokenState.setAccount, h1, h2]
              · intro _
                cases newDel with
                | none =>
                  exact ⟨{ src with amount := src.amount - amount },
                    by simp [TokenState.setAccount, hEq], rfl, rfl, rfl, rfl, rfl,
                    by simp [TokenState.setAccount]⟩
                | some d =>
                  exact ⟨{ src with amount := src.amount - amount, delegatedAmount := d },
                    by simp [TokenState.setAccount, hEq], rfl, rfl, rfl, rfl, rfl,
                    by simp [TokenState.setAccount]⟩
              · intro heq; exact absurd heq hEq

/-- Helper: `cpiLegacyMintTo` exact updates & frame preservation. -/
theorem cpiLegacyMintTo_spec {st st' : TokenState} {mintPk dstPk authPk : Pubkey}
    {isSig : Bool} {amount : Nat}
    (h : cpiLegacyMintTo st mintPk dstPk authPk isSig amount = .ok st') :
    (∀ pk, pk ≠ mintPk → st'.mints pk = st.mints pk) ∧
    (∀ pk, pk ≠ dstPk → st'.accounts pk = st.accounts pk) ∧
    (∃ mint dst, st.mints mintPk = some mint ∧ st.accounts dstPk = some dst ∧
      dst.mint = mintPk ∧
      st'.mints mintPk = some { mint with supply := mint.supply + amount } ∧
      st'.accounts dstPk = some { dst with amount := dst.amount + amount }) := by
  unfold cpiLegacyMintTo at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hd : st.accounts dstPk with
    | none => simp [hm, hd] at h
    | some dst =>
      simp only [hm, hd] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hDstMint _ _
      have hdm : dst.mint = mintPk := Classical.byContradiction hDstMint
      injection h with hst'; subst hst'
      refine ⟨?_, ?_, mint, dst, rfl, rfl, hdm, ?_, ?_⟩
      · intro pk hne; simp [TokenState.setAccount, TokenState.setMint, hne]
      · intro pk hne; simp [TokenState.setAccount, TokenState.setMint, hne]
      · simp [TokenState.setAccount, TokenState.setMint]
      · simp [TokenState.setAccount, TokenState.setMint]

/-- Helper: `cpiLegacyBurn` exact updates & frame preservation. -/
theorem cpiLegacyBurn_spec {st st' : TokenState} {burnPk mintPk ownerPk : Pubkey}
    {isSig : Bool} {amount : Nat}
    (h : cpiLegacyBurn st burnPk mintPk ownerPk isSig amount = .ok st') :
    (∀ pk, pk ≠ mintPk → st'.mints pk = st.mints pk) ∧
    (∀ pk, pk ≠ burnPk → st'.accounts pk = st.accounts pk) ∧
    (∃ mint acc, st.mints mintPk = some mint ∧ st.accounts burnPk = some acc ∧
      acc.mint = mintPk ∧ acc.amount ≥ amount ∧ mint.supply ≥ amount ∧
      st'.mints mintPk = some { mint with supply := mint.supply - amount } ∧
      st'.accounts burnPk = some { acc with amount := acc.amount - amount }) := by
  unfold cpiLegacyBurn at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases ha : st.accounts burnPk with
    | none => simp [hm, ha] at h
    | some acc =>
      simp only [hm, ha] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hAccMint _ hNotLt
      have ham : acc.mint = mintPk := Classical.byContradiction hAccMint
      have hge : acc.amount ≥ amount ∧ mint.supply ≥ amount := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotLt
        exact hNotLt
      injection h with hst'; subst hst'
      refine ⟨?_, ?_, mint, acc, rfl, rfl, ham, hge.1, hge.2, ?_, ?_⟩
      · intro pk hne; simp [TokenState.setAccount, TokenState.setMint, hne]
      · intro pk hne; simp [TokenState.setAccount, TokenState.setMint, hne]
      · simp [TokenState.setAccount, TokenState.setMint]
      · simp [TokenState.setAccount, TokenState.setMint]

/-- Helper: `restoreDecimal (normalizeDecimalV2 v dec sysDec) dec sysDec ≤ v`. -/
theorem restore_normalize_le (v dec sysDec : Nat) :
    restoreDecimal (normalizeDecimalV2 v dec sysDec) dec sysDec ≤ v := by
  unfold restoreDecimal normalizeDecimalV2
  split
  · exact Nat.zero_le v
  · have h1 : (v * sysDec / 10 ^ dec) * 10 ^ dec ≤ v * sysDec := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (v * sysDec) (10 ^ dec)
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm sysDec v]; exact h1)

/-- Helper: `restoreDecimal` is monotone in `val`. -/
theorem restoreDecimal_mono {a b dec sysDec : Nat} (h : a ≤ b) :
    restoreDecimal a dec sysDec ≤ restoreDecimal b dec sysDec := by
  unfold restoreDecimal
  split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Helper: if `num < den` and `a ≤ bound` with `bound > 0`, then `(a * num) / den < bound`. -/
theorem mul_div_lt_of_lt {a num den bound : Nat} (hLt : num < den) (hLe : a ≤ bound) (hPos : bound > 0) :
    (a * num) / den < bound := by
  by_cases ha : a = 0
  · simp [ha, hPos]
  · have hDenPos : den > 0 := by omega
    have h1 : a * num < a * den := Nat.mul_lt_mul_of_pos_left hLt (Nat.pos_of_ne_zero ha)
    have h2 : (a * num) / den < a := (Nat.div_lt_iff_lt_mul hDenPos).mpr h1
    omega

/-- Helper: `calcTakePnl` preserves `newTotal + newNeed = total + need` and `newTotal > 0`
    when `total > 0`, `pnlNum < pnlDen`, and `x1, y1` are normalized from `totalPc, totalCoin`. -/
theorem calcTakePnl_solvency {target : TargetOrders} {amm : AmmInfo}
    {totalPc totalCoin : Nat} {pnl : CalcPnlOutcome}
    (hValid : amm.fees.isValid = true)
    (hPcPos : totalPc > 0) (hCoinPos : totalCoin > 0)
    (hOk : calcTakePnl target amm totalPc totalCoin
             (normalizeDecimalV2 totalPc amm.pcDecimals amm.sysDecimalValue)
             (normalizeDecimalV2 totalCoin amm.coinDecimals amm.sysDecimalValue) = .ok pnl) :
    pnl.newTotalPc + pnl.newNeedPc = totalPc + amm.stateData.needTakePnlPc ∧
    pnl.newTotalCoin + pnl.newNeedCoin = totalCoin + amm.stateData.needTakePnlCoin ∧
    pnl.newTotalPc > 0 ∧ pnl.newTotalCoin > 0 := by
  have hPnlLt : amm.fees.pnlNumerator < amm.fees.pnlDenominator := by
    unfold Fees.isValid at hValid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
    exact hValid.1.1.2
  unfold calcTakePnl at hOk
  dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk
  · split at hOk; · cases hOk
    injection hOk with hpnl; subst hpnl
    dsimp only
    have hDiffPcLe : restoreDecimal (normalizeDecimalV2 totalPc amm.pcDecimals amm.sysDecimalValue -
        Nat.sqrt ((target.calcPnlX * target.calcPnlY *
          normalizeDecimalV2 totalPc amm.pcDecimals amm.sysDecimalValue) /
          normalizeDecimalV2 totalCoin amm.coinDecimals amm.sysDecimalValue))
        amm.pcDecimals amm.sysDecimalValue ≤ totalPc :=
      Nat.le_trans (restoreDecimal_mono (Nat.sub_le _ _)) (restore_normalize_le _ _ _)
    have hDiffCoinLe : restoreDecimal (normalizeDecimalV2 totalCoin amm.coinDecimals amm.sysDecimalValue -
        (Nat.sqrt ((target.calcPnlX * target.calcPnlY *
          normalizeDecimalV2 totalPc amm.pcDecimals amm.sysDecimalValue) /
          normalizeDecimalV2 totalCoin amm.coinDecimals amm.sysDecimalValue) *
          normalizeDecimalV2 totalCoin amm.coinDecimals amm.sysDecimalValue) /
          normalizeDecimalV2 totalPc amm.pcDecimals amm.sysDecimalValue)
        amm.coinDecimals amm.sysDecimalValue ≤ totalCoin :=
      Nat.le_trans (restoreDecimal_mono (Nat.sub_le _ _)) (restore_normalize_le _ _ _)
    have hPcLt := mul_div_lt_of_lt hPnlLt hDiffPcLe hPcPos
    have hCoinLt := mul_div_lt_of_lt hPnlLt hDiffCoinLe hCoinPos
    refine ⟨by omega, by omega, by omega, by omega⟩
  · injection hOk with hpnl; subst hpnl
    exact ⟨rfl, rfl, hPcPos, hCoinPos⟩

/-- Helper tactic lemma for `if c then .error e else k = .ok r`. -/
theorem ite_err_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {r : α}
    (h : (if c then Except.error e else k) = Except.ok r) :
    ¬c ∧ k = Except.ok r := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

/-- Helper: `stepSwapBaseIn` preserves `GlobalInv`. -/
theorem stepSwapBaseIn_preserves_inv {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk coinVaultPk pcVaultPk userSrcPk userDstPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockTimestamp clockEpoch amountIn minimumAmountOut : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepSwapBaseIn w tokenProgramPk authorityPk coinVaultPk pcVaultPk
              userSrcPk userDstPk userOwnerPk userOwnerIsSigner clockTimestamp clockEpoch
              amountIn minimumAmountOut = .ok w') :
    GlobalInv w' := by
  rcases hInv with ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm,
    hcv, hpv, hcm, hpm, hlm, hcvK, hpvK, hcvS, hpvS, hcvO, hpvO, hcvM, hpvM,
    hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA, hPnlC, hPnlP, hLpGe, hLpPos⟩
  unfold stepSwapBaseIn at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨hSrcNeV, hOk⟩ := ite_err_ok hOk
  obtain ⟨hDstNeV, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction hCvPk
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction hPvPk
  have hSrcNeP : userSrcPk ≠ w.amm.pcVault := by
    intro heq; apply hSrcNeV; simp [heq]
  have hSrcNeC : userSrcPk ≠ w.amm.coinVault := by
    intro heq; apply hSrcNeV; simp [heq]
  have hDstNeP : userDstPk ≠ w.amm.pcVault := by
    intro heq; apply hDstNeV; simp [heq]
  have hDstNeC : userDstPk ≠ w.amm.coinVault := by
    intro heq; apply hDstNeV; simp [heq]
  rw [hCvEq, hPvEq, hcv, hpv] at hOk
  simp only [hcvK, hpvK, ↓reduceIte] at hOk
  cases hus : w.tokens.accounts userSrcPk with
  | none => rw [hus] at hOk; cases hOk
  | some us =>
    rw [hus] at hOk
    by_cases husK : us.programKind = .splToken
    · simp only [husK, ↓reduceIte] at hOk
      cases hud : w.tokens.accounts userDstPk with
      | none => rw [hud] at hOk; cases hOk
      | some ud =>
        rw [hud] at hOk
        by_cases hudK : ud.programKind = .splToken
        · simp only [hudK, ↓reduceIte] at hOk
          cases hNewSt : resolveSwapStatus w.amm.status w.amm.stateData.poolOpenTime clockTimestamp with
          | error e => rw [hNewSt] at hOk; cases hOk
          | ok newStatus =>
            rw [hNewSt] at hOk; dsimp only at hOk
            have hNewStatNe : newStatus ≠ .uninitialized := by
              unfold resolveSwapStatus at hNewSt
              split at hNewSt; · cases hNewSt
              split at hNewSt
              · split at hNewSt; · cases hNewSt
                injection hNewSt with hs; subst hs; decide
              · injection hNewSt with hs; subst hs; exact hStat
            cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
            | error e => rw [hTot] at hOk; cases hOk
            | ok tot =>
              rcases tot with ⟨totalPc, totalCoin⟩
              rw [hTot] at hOk; dsimp only at hOk
              have hTotEq : totalPc = pv.amount - w.amm.stateData.needTakePnlPc ∧
                  totalCoin = cv.amount - w.amm.stateData.needTakePnlCoin := by
                unfold calcTotalWithoutTakePnl at hTot
                split at hTot; · cases hTot
                split at hTot; · cases hTot
                injection hTot with h1; injection h1 with h1a h1b; exact ⟨h1a.symm, h1b.symm⟩
              obtain ⟨hTP, hTC⟩ := hTotEq
              cases hDir : resolveSwapDir us.mint ud.mint cv.mint pv.mint with
              | error e => rw [hDir] at hOk; cases hOk
              | ok dir =>
                rw [hDir] at hOk; dsimp only at hOk
                obtain ⟨_, hOk⟩ := ite_err_ok hOk
                cases hFee : checkedCeilDiv (amountIn * w.amm.fees.swapFeeNumerator) w.amm.fees.swapFeeDenominator with
                | error e => rw [hFee] at hOk; cases hOk
                | ok swapFee =>
                  rw [hFee] at hOk; dsimp only at hOk
                  obtain ⟨_, hOk⟩ := ite_err_ok hOk
                  cases hOut : swapTokenAmountBaseIn (amountIn - swapFee) totalPc totalCoin dir with
                  | error e => rw [hOut] at hOk; cases hOk
                  | ok swapAmountOut =>
                    rw [hOut] at hOk; dsimp only at hOk
                    obtain ⟨_, hOk⟩ := ite_err_ok hOk
                    obtain ⟨_, hOk⟩ := ite_err_ok hOk
                    obtain ⟨_, hOk⟩ := ite_err_ok hOk
                    cases dir with
                    | coin2Pc =>
                      dsimp only at hOk
                      obtain ⟨hOutLtPc, hOk⟩ := ite_err_ok hOk
                      have hOutLtPc' : swapAmountOut < totalPc := Nat.lt_of_not_ge hOutLtPc
                      cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.coinVault userOwnerPk true amountIn with
                      | error e => rw [ht1] at hOk; cases hOk
                      | ok t1 =>
                        rw [ht1] at hOk; dsimp only at hOk
                        cases ht2 : cpiLegacyTransfer t1 w.amm.pcVault userDstPk authorityPk true swapAmountOut with
                        | error e => rw [ht2] at hOk; cases hOk
                        | ok t2 =>
                          rw [ht2] at hOk; dsimp only at hOk
                          injection hOk with hw'; subst hw'
                          obtain ⟨hm1, hf1, _, dst1, _, hdst1, _, _, hne1, _⟩ := cpiLegacyTransfer_spec ht1
                          obtain ⟨hm2, hf2, src2, _, hsrc2, _, _, _, hne2, _⟩ := cpiLegacyTransfer_spec ht2
                          rw [hcv] at hdst1; injection hdst1 with hd1; subst hd1
                          obtain ⟨_, _, _, _, _, _, _, ht1Cv⟩ := hne1 hSrcNeC
                          have ht1Pv : t1.accounts w.amm.pcVault = some pv := by
                            rw [hf1 w.amm.pcVault hSrcNeP.symm hVNe.symm, hpv]
                          rw [ht1Pv] at hsrc2; injection hsrc2 with hs2; subst hs2
                          obtain ⟨pv', ht2Pv, hpv'K, hpv'M, hpv'O, hpv'S, hpv'A, _⟩ := hne2 hDstNeP.symm
                          have ht2Cv : t2.accounts w.amm.coinVault = some { cv with amount := cv.amount + amountIn } := by
                            rw [hf2 w.amm.coinVault hVNe hDstNeC.symm, ht1Cv]
                          refine ⟨hNewStatNe, hVNe, hMNe, hLpNeC, hLpNeP, hFees,
                            { cv with amount := cv.amount + amountIn }, pv', cm, pm, lm,
                            ht2Cv, ht2Pv, by rw [hm2, hm1, hcm], by rw [hm2, hm1, hpm], by rw [hm2, hm1, hlm],
                            hcvK, by rw [hpv'K, hpvK], hcvS, by rw [hpv'S, hpvS],
                            hcvO, by rw [hpv'O, hpvO], hcvM, by rw [hpv'M, hpvM],
                            hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA,
                            by dsimp only; omega, by dsimp only; rw [hpv'A]; omega, hLpGe, hLpPos⟩
                    | pc2Coin =>
                      dsimp only at hOk
                      obtain ⟨hOutLtCoin, hOk⟩ := ite_err_ok hOk
                      have hOutLtCoin' : swapAmountOut < totalCoin := Nat.lt_of_not_ge hOutLtCoin
                      cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.pcVault userOwnerPk true amountIn with
                      | error e => rw [ht1] at hOk; cases hOk
                      | ok t1 =>
                        rw [ht1] at hOk; dsimp only at hOk
                        cases ht2 : cpiLegacyTransfer t1 w.amm.coinVault userDstPk authorityPk true swapAmountOut with
                        | error e => rw [ht2] at hOk; cases hOk
                        | ok t2 =>
                          rw [ht2] at hOk; dsimp only at hOk
                          injection hOk with hw'; subst hw'
                          obtain ⟨hm1, hf1, _, dst1, _, hdst1, _, _, hne1, _⟩ := cpiLegacyTransfer_spec ht1
                          obtain ⟨hm2, hf2, src2, _, hsrc2, _, _, _, hne2, _⟩ := cpiLegacyTransfer_spec ht2
                          rw [hpv] at hdst1; injection hdst1 with hd1; subst hd1
                          obtain ⟨_, _, _, _, _, _, _, ht1Pv⟩ := hne1 hSrcNeP
                          have ht1Cv : t1.accounts w.amm.coinVault = some cv := by
                            rw [hf1 w.amm.coinVault hSrcNeC.symm hVNe, hcv]
                          rw [ht1Cv] at hsrc2; injection hsrc2 with hs2; subst hs2
                          obtain ⟨cv', ht2Cv, hcv'K, hcv'M, hcv'O, hcv'S, hcv'A, _⟩ := hne2 hDstNeC.symm
                          have ht2Pv : t2.accounts w.amm.pcVault = some { pv with amount := pv.amount + amountIn } := by
                            rw [hf2 w.amm.pcVault hVNe.symm hDstNeP.symm, ht1Pv]
                          refine ⟨hNewStatNe, hVNe, hMNe, hLpNeC, hLpNeP, hFees,
                            cv', { pv with amount := pv.amount + amountIn }, cm, pm, lm,
                            ht2Cv, ht2Pv, by rw [hm2, hm1, hcm], by rw [hm2, hm1, hpm], by rw [hm2, hm1, hlm],
                            by rw [hcv'K, hcvK], hpvK, by rw [hcv'S, hcvS], hpvS,
                            by rw [hcv'O, hcvO], hpvO, by rw [hcv'M, hcvM], hpvM,
                            hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA,
                            by dsimp only; rw [hcv'A]; omega, by dsimp only; omega, hLpGe, hLpPos⟩
        · simp only [hudK, ↓reduceIte] at hOk; cases hOk
    · simp only [husK, ↓reduceIte] at hOk; cases hOk

/-- Helper: `stepSwapBaseOut` preserves `GlobalInv`. -/
theorem stepSwapBaseOut_preserves_inv {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk coinVaultPk pcVaultPk userSrcPk userDstPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockTimestamp clockEpoch maxAmountIn amountOut : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepSwapBaseOut w tokenProgramPk authorityPk coinVaultPk pcVaultPk
              userSrcPk userDstPk userOwnerPk userOwnerIsSigner clockTimestamp clockEpoch
              maxAmountIn amountOut = .ok w') :
    GlobalInv w' := by
  rcases hInv with ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm,
    hcv, hpv, hcm, hpm, hlm, hcvK, hpvK, hcvS, hpvS, hcvO, hpvO, hcvM, hpvM,
    hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA, hPnlC, hPnlP, hLpGe, hLpPos⟩
  unfold stepSwapBaseOut at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨hSrcNeV, hOk⟩ := ite_err_ok hOk
  obtain ⟨hDstNeV, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction hCvPk
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction hPvPk
  have hSrcNeP : userSrcPk ≠ w.amm.pcVault := by intro heq; apply hSrcNeV; simp [heq]
  have hSrcNeC : userSrcPk ≠ w.amm.coinVault := by intro heq; apply hSrcNeV; simp [heq]
  have hDstNeP : userDstPk ≠ w.amm.pcVault := by intro heq; apply hDstNeV; simp [heq]
  have hDstNeC : userDstPk ≠ w.amm.coinVault := by intro heq; apply hDstNeV; simp [heq]
  rw [hCvEq, hPvEq, hcv, hpv] at hOk
  simp only [hcvK, hpvK, ↓reduceIte] at hOk
  cases hus : w.tokens.accounts userSrcPk with
  | none => rw [hus] at hOk; cases hOk
  | some us =>
    rw [hus] at hOk
    by_cases husK : us.programKind = .splToken
    · simp only [husK, ↓reduceIte] at hOk
      cases hud : w.tokens.accounts userDstPk with
      | none => rw [hud] at hOk; cases hOk
      | some ud =>
        rw [hud] at hOk
        by_cases hudK : ud.programKind = .splToken
        · simp only [hudK, ↓reduceIte] at hOk
          cases hNewSt : resolveSwapStatus w.amm.status w.amm.stateData.poolOpenTime clockTimestamp with
          | error e => rw [hNewSt] at hOk; cases hOk
          | ok newStatus =>
            rw [hNewSt] at hOk; dsimp only at hOk
            have hNewStatNe : newStatus ≠ .uninitialized := by
              unfold resolveSwapStatus at hNewSt
              split at hNewSt; · cases hNewSt
              split at hNewSt
              · split at hNewSt; · cases hNewSt
                injection hNewSt with hs; subst hs; decide
              · injection hNewSt with hs; subst hs; exact hStat
            cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
            | error e => rw [hTot] at hOk; cases hOk
            | ok tot =>
              rcases tot with ⟨totalPc, totalCoin⟩
              rw [hTot] at hOk; dsimp only at hOk
              have hTotEq : totalPc = pv.amount - w.amm.stateData.needTakePnlPc ∧
                  totalCoin = cv.amount - w.amm.stateData.needTakePnlCoin := by
                unfold calcTotalWithoutTakePnl at hTot
                split at hTot; · cases hTot
                split at hTot; · cases hTot
                injection hTot with h1; injection h1 with h1a h1b; exact ⟨h1a.symm, h1b.symm⟩
              obtain ⟨hTP, hTC⟩ := hTotEq
              cases hDir : resolveSwapDir us.mint ud.mint cv.mint pv.mint with
              | error e => rw [hDir] at hOk; cases hOk
              | ok dir =>
                rw [hDir] at hOk; dsimp only at hOk
                cases hInBef : swapTokenAmountBaseOut amountOut totalPc totalCoin dir with
                | error e => rw [hInBef] at hOk; cases hOk
                | ok swapInBef =>
                  rw [hInBef] at hOk; dsimp only at hOk
                  obtain ⟨_, hOk⟩ := ite_err_ok hOk
                  cases hInAft : checkedCeilDiv (swapInBef * w.amm.fees.swapFeeDenominator)
                      (w.amm.fees.swapFeeDenominator - w.amm.fees.swapFeeNumerator) with
                  | error e => rw [hInAft] at hOk; cases hOk
                  | ok swapInAft =>
                    rw [hInAft] at hOk; dsimp only at hOk
                    obtain ⟨_, hOk⟩ := ite_err_ok hOk
                    obtain ⟨_, hOk⟩ := ite_err_ok hOk
                    obtain ⟨_, hOk⟩ := ite_err_ok hOk
                    obtain ⟨_, hOk⟩ := ite_err_ok hOk
                    cases dir with
                    | coin2Pc =>
                      dsimp only at hOk
                      obtain ⟨hOutLtPc, hOk⟩ := ite_err_ok hOk
                      have hOutLtPc' : amountOut < totalPc := Nat.lt_of_not_ge hOutLtPc
                      cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.coinVault userOwnerPk true swapInAft with
                      | error e => rw [ht1] at hOk; cases hOk
                      | ok t1 =>
                        rw [ht1] at hOk; dsimp only at hOk
                        cases ht2 : cpiLegacyTransfer t1 w.amm.pcVault userDstPk authorityPk true amountOut with
                        | error e => rw [ht2] at hOk; cases hOk
                        | ok t2 =>
                          rw [ht2] at hOk; dsimp only at hOk
                          injection hOk with hw'; subst hw'
                          obtain ⟨hm1, hf1, _, dst1, _, hdst1, _, _, hne1, _⟩ := cpiLegacyTransfer_spec ht1
                          obtain ⟨hm2, hf2, src2, _, hsrc2, _, _, _, hne2, _⟩ := cpiLegacyTransfer_spec ht2
                          rw [hcv] at hdst1; injection hdst1 with hd1; subst hd1
                          obtain ⟨_, _, _, _, _, _, _, ht1Cv⟩ := hne1 hSrcNeC
                          have ht1Pv : t1.accounts w.amm.pcVault = some pv := by
                            rw [hf1 w.amm.pcVault hSrcNeP.symm hVNe.symm, hpv]
                          rw [ht1Pv] at hsrc2; injection hsrc2 with hs2; subst hs2
                          obtain ⟨pv', ht2Pv, hpv'K, hpv'M, hpv'O, hpv'S, hpv'A, _⟩ := hne2 hDstNeP.symm
                          have ht2Cv : t2.accounts w.amm.coinVault = some { cv with amount := cv.amount + swapInAft } := by
                            rw [hf2 w.amm.coinVault hVNe hDstNeC.symm, ht1Cv]
                          refine ⟨hNewStatNe, hVNe, hMNe, hLpNeC, hLpNeP, hFees,
                            { cv with amount := cv.amount + swapInAft }, pv', cm, pm, lm,
                            ht2Cv, ht2Pv, by rw [hm2, hm1, hcm], by rw [hm2, hm1, hpm], by rw [hm2, hm1, hlm],
                            hcvK, by rw [hpv'K, hpvK], hcvS, by rw [hpv'S, hpvS],
                            hcvO, by rw [hpv'O, hpvO], hcvM, by rw [hpv'M, hpvM],
                            hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA,
                            by dsimp only; omega, by dsimp only; rw [hpv'A]; omega, hLpGe, hLpPos⟩
                    | pc2Coin =>
                      dsimp only at hOk
                      obtain ⟨hOutLtCoin, hOk⟩ := ite_err_ok hOk
                      have hOutLtCoin' : amountOut < totalCoin := Nat.lt_of_not_ge hOutLtCoin
                      cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.pcVault userOwnerPk true swapInAft with
                      | error e => rw [ht1] at hOk; cases hOk
                      | ok t1 =>
                        rw [ht1] at hOk; dsimp only at hOk
                        cases ht2 : cpiLegacyTransfer t1 w.amm.coinVault userDstPk authorityPk true amountOut with
                        | error e => rw [ht2] at hOk; cases hOk
                        | ok t2 =>
                          rw [ht2] at hOk; dsimp only at hOk
                          injection hOk with hw'; subst hw'
                          obtain ⟨hm1, hf1, _, dst1, _, hdst1, _, _, hne1, _⟩ := cpiLegacyTransfer_spec ht1
                          obtain ⟨hm2, hf2, src2, _, hsrc2, _, _, _, hne2, _⟩ := cpiLegacyTransfer_spec ht2
                          rw [hpv] at hdst1; injection hdst1 with hd1; subst hd1
                          obtain ⟨_, _, _, _, _, _, _, ht1Pv⟩ := hne1 hSrcNeP
                          have ht1Cv : t1.accounts w.amm.coinVault = some cv := by
                            rw [hf1 w.amm.coinVault hSrcNeC.symm hVNe, hcv]
                          rw [ht1Cv] at hsrc2; injection hsrc2 with hs2; subst hs2
                          obtain ⟨cv', ht2Cv, hcv'K, hcv'M, hcv'O, hcv'S, hcv'A, _⟩ := hne2 hDstNeC.symm
                          have ht2Pv : t2.accounts w.amm.pcVault = some { pv with amount := pv.amount + swapInAft } := by
                            rw [hf2 w.amm.pcVault hVNe.symm hDstNeP.symm, ht1Pv]
                          refine ⟨hNewStatNe, hVNe, hMNe, hLpNeC, hLpNeP, hFees,
                            cv', { pv with amount := pv.amount + swapInAft }, cm, pm, lm,
                            ht2Cv, ht2Pv, by rw [hm2, hm1, hcm], by rw [hm2, hm1, hpm], by rw [hm2, hm1, hlm],
                            by rw [hcv'K, hcvK], hpvK, by rw [hcv'S, hcvS], hpvS,
                            by rw [hcv'O, hcvO], hpvO, by rw [hcv'M, hcvM], hpvM,
                            hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA,
                            by dsimp only; rw [hcv'A]; omega, by dsimp only; omega, hLpGe, hLpPos⟩
        · simp only [hudK, ↓reduceIte] at hOk; cases hOk
    · simp only [husK, ↓reduceIte] at hOk; cases hOk

/-- Helper: `stepDeposit` preserves `GlobalInv`. -/
theorem stepDeposit_preserves_inv {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk : Pubkey}
    {userCoinPk userPcPk userLpPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockEpoch maxCoinAmount maxPcAmount baseSide : Nat}
    {otherAmountMin : Option Nat}
    (hInv : GlobalInv w)
    (hOk  : stepDeposit w tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk
              userCoinPk userPcPk userLpPk userOwnerPk userOwnerIsSigner clockEpoch
              maxCoinAmount maxPcAmount baseSide otherAmountMin = .ok w') :
    GlobalInv w' := by
  rcases hInv with ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm,
    hcv, hpv, hcm, hpm, hlm, hcvK, hpvK, hcvS, hpvS, hcvO, hpvO, hcvM, hpvM,
    hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA, hPnlC, hPnlP, hLpGe, hLpPos⟩
  unfold stepDeposit at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hLpPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction (fun hne => hCvGuard (by simp [hne]))
  have hUcNeCv : userCoinPk ≠ w.amm.coinVault := by
    intro heq; apply hCvGuard; simp [heq]
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction (fun hne => hPvGuard (by simp [hne]))
  have hUpNePv : userPcPk ≠ w.amm.pcVault := by
    intro heq; apply hPvGuard; simp [heq]
  have hLpEq : lpMintPk = w.amm.lpMint := Classical.byContradiction hLpPk
  rw [hCvEq, hPvEq, hLpEq, hcv, hpv] at hOk
  simp only [hcvK, hpvK, ↓reduceIte] at hOk
  cases huc : w.tokens.accounts userCoinPk with
  | none => rw [huc] at hOk; cases hOk
  | some uc =>
    rw [huc] at hOk
    by_cases hucK : uc.programKind = .splToken
    · simp only [hucK, ↓reduceIte] at hOk
      cases hup : w.tokens.accounts userPcPk with
      | none => rw [hup] at hOk; cases hOk
      | some up =>
        rw [hup] at hOk
        by_cases hupK : up.programKind = .splToken
        · simp only [hupK, ↓reduceIte] at hOk
          cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
          | error e => rw [hTot] at hOk; cases hOk
          | ok tot =>
            rcases tot with ⟨totalPc0, totalCoin0⟩
            rw [hTot] at hOk; dsimp only at hOk
            have hTotEq : totalPc0 = pv.amount - w.amm.stateData.needTakePnlPc ∧
                totalCoin0 = cv.amount - w.amm.stateData.needTakePnlCoin := by
              unfold calcTotalWithoutTakePnl at hTot
              split at hTot; · cases hTot
              split at hTot; · cases hTot
              injection hTot with h1; injection h1 with h1a h1b; exact ⟨h1a.symm, h1b.symm⟩
            obtain ⟨hTP0, hTC0⟩ := hTotEq
            cases hPnl : calcTakePnl w.target w.amm totalPc0 totalCoin0
                (normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue)
                (normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue) with
            | error e => rw [hPnl] at hOk; cases hOk
            | ok pnl =>
              rw [hPnl] at hOk; dsimp only at hOk
              have ⟨hSolvPc, hSolvCoin, hNewPcPos, hNewCoinPos⟩ :=
                calcTakePnl_solvency hFees (by omega) (by omega) hPnl
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              cases hCalc : calcDepositAmounts pnl.newTotalCoin pnl.newTotalPc w.amm.lpAmount
                  maxCoinAmount maxPcAmount baseSide otherAmountMin with
              | error e => rw [hCalc] at hOk; cases hOk
              | ok res =>
                rcases res with ⟨deductCoin, deductPc, mintLp⟩
                rw [hCalc] at hOk; dsimp only at hOk
                obtain ⟨_, hOk⟩ := ite_err_ok hOk
                obtain ⟨_, hOk⟩ := ite_err_ok hOk
                obtain ⟨_, hOk⟩ := ite_err_ok hOk
                cases ht1 : cpiLegacyTransfer w.tokens userCoinPk w.amm.coinVault userOwnerPk true deductCoin with
                | error e => rw [ht1] at hOk; cases hOk
                | ok t1 =>
                  rw [ht1] at hOk; dsimp only at hOk
                  cases ht2 : cpiLegacyTransfer t1 userPcPk w.amm.pcVault userOwnerPk true deductPc with
                  | error e => rw [ht2] at hOk; cases hOk
                  | ok t2 =>
                    rw [ht2] at hOk; dsimp only at hOk
                    cases ht3 : cpiLegacyMintTo t2 w.amm.lpMint userLpPk authorityPk true mintLp with
                    | error e => rw [ht3] at hOk; cases hOk
                    | ok t3 =>
                      rw [ht3] at hOk; dsimp only at hOk
                      injection hOk with hw'; subst hw'
                      obtain ⟨hm1, hf1, src1, dst1, hsrc1, hdst1, hmint1, _, hne1, _⟩ := cpiLegacyTransfer_spec ht1
                      obtain ⟨hm2, hf2, src2, dst2, hsrc2, hdst2, hmint2, _, hne2, _⟩ := cpiLegacyTransfer_spec ht2
                      obtain ⟨hm3, hf3, mint3, dst3, hmint3, hdst3, hdst3M, hlm3, _⟩ := cpiLegacyMintTo_spec ht3
                      rw [hcv] at hdst1; injection hdst1 with hd1; subst hd1
                      obtain ⟨_, _, _, _, _, _, _, ht1Cv⟩ := hne1 hUcNeCv
                      have hUcNePv : userCoinPk ≠ w.amm.pcVault := by
                        intro heq; rw [heq, hpv] at hsrc1; injection hsrc1 with h; subst h
                        exact hMNe (hcvM.symm.trans (hmint1.symm.trans hpvM))
                      have ht1Pv : t1.accounts w.amm.pcVault = some pv := by
                        rw [hf1 w.amm.pcVault hUcNePv.symm hVNe.symm, hpv]
                      rw [ht1Pv] at hdst2; injection hdst2 with hd2; subst hd2
                      have hUpNeCv : userPcPk ≠ w.amm.coinVault := by
                        intro heq; rw [heq, ht1Cv] at hsrc2; injection hsrc2 with h; subst h
                        exact hMNe (hcvM.symm.trans (hmint2.trans hpvM))
                      obtain ⟨_, _, _, _, _, _, _, ht2Pv⟩ := hne2 hUpNePv
                      have ht2Cv : t2.accounts w.amm.coinVault = some { cv with amount := cv.amount + deductCoin } := by
                        rw [hf2 w.amm.coinVault hUpNeCv.symm hVNe, ht1Cv]
                      have hUlNeCv : userLpPk ≠ w.amm.coinVault := by
                        intro heq; rw [heq, ht2Cv] at hdst3; injection hdst3 with h; subst h
                        exact hLpNeC (hdst3M.symm.trans hcvM)
                      have hUlNePv : userLpPk ≠ w.amm.pcVault := by
                        intro heq; rw [heq, ht2Pv] at hdst3; injection hdst3 with h; subst h
                        exact hLpNeP (hdst3M.symm.trans hpvM)
                      have ht3Cv : t3.accounts w.amm.coinVault = some { cv with amount := cv.amount + deductCoin } := by
                        rw [hf3 w.amm.coinVault hUlNeCv.symm, ht2Cv]
                      have ht3Pv : t3.accounts w.amm.pcVault = some { pv with amount := pv.amount + deductPc } := by
                        rw [hf3 w.amm.pcVault hUlNePv.symm, ht2Pv]
                      rw [hm2, hm1, hlm] at hmint3; injection hmint3 with hm3eq; subst hm3eq
                      refine ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees,
                        { cv with amount := cv.amount + deductCoin },
                        { pv with amount := pv.amount + deductPc },
                        cm, pm, { lm with supply := lm.supply + mintLp },
                        ht3Cv, ht3Pv,
                        by rw [hm3 _ hLpNeC.symm, hm2, hm1, hcm],
                        by rw [hm3 _ hLpNeP.symm, hm2, hm1, hpm],
                        hlm3,
                        hcvK, hpvK, hcvS, hpvS, hcvO, hpvO, hcvM, hpvM,
                        hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA,
                        by dsimp only; omega, by dsimp only; omega,
                        by dsimp only; omega, by dsimp only; omega⟩
        · simp only [hupK, ↓reduceIte] at hOk; cases hOk
    · simp only [hucK, ↓reduceIte] at hOk; cases hOk

/-- Helper: `stepWithdraw` preserves `GlobalInv`. -/
theorem stepWithdraw_preserves_inv {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk : Pubkey}
    {userLpPk userCoinPk userPcPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockEpoch withdrawAmount : Nat}
    {minCoinAmount minPcAmount : Option Nat}
    (hInv : GlobalInv w)
    (hOk  : stepWithdraw w tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk
              userLpPk userCoinPk userPcPk userOwnerPk userOwnerIsSigner clockEpoch
              withdrawAmount minCoinAmount minPcAmount = .ok w') :
    GlobalInv w' := by
  rcases hInv with ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm,
    hcv, hpv, hcm, hpm, hlm, hcvK, hpvK, hcvS, hpvS, hcvO, hpvO, hcvM, hpvM,
    hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA, hPnlC, hPnlP, hLpGe, hLpPos⟩
  unfold stepWithdraw at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hLpPk, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction (fun hne => hCvGuard (by simp [hne]))
  have hUcNeCv : userCoinPk ≠ w.amm.coinVault := by intro heq; apply hCvGuard; simp [heq]
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction (fun hne => hPvGuard (by simp [hne]))
  have hUpNePv : userPcPk ≠ w.amm.pcVault := by intro heq; apply hPvGuard; simp [heq]
  have hLpEq : lpMintPk = w.amm.lpMint := Classical.byContradiction hLpPk
  rw [hCvEq, hPvEq, hLpEq, hcv, hpv] at hOk
  simp only [hcvK, hpvK, ↓reduceIte] at hOk
  cases huc : w.tokens.accounts userCoinPk with
  | none => rw [huc] at hOk; cases hOk
  | some uc =>
    rw [huc] at hOk
    by_cases hucK : uc.programKind = .splToken
    · simp only [hucK, ↓reduceIte] at hOk
      cases hup : w.tokens.accounts userPcPk with
      | none => rw [hup] at hOk; cases hOk
      | some up =>
        rw [hup] at hOk
        by_cases hupK : up.programKind = .splToken
        · simp only [hupK, ↓reduceIte] at hOk
          obtain ⟨hUcMint, hOk⟩ := ite_err_ok hOk
          obtain ⟨hUpMint, hOk⟩ := ite_err_ok hOk
          have hUcM : uc.mint = w.amm.coinVaultMint :=
            Classical.byContradiction (fun hne => hUcMint (by simp [hne, hcvM]))
          have hUpM : up.mint = w.amm.pcVaultMint :=
            Classical.byContradiction (fun hne => hUpMint (by simp [hne, hpvM]))
          have hUcNePv : userCoinPk ≠ w.amm.pcVault := by
            intro heq; rw [heq, hpv] at huc; injection huc with h; subst h; exact hMNe (hUcM.symm.trans hpvM)
          have hUpNeCv : userPcPk ≠ w.amm.coinVault := by
            intro heq; rw [heq, hcv] at hup; injection hup with h; subst h; exact hMNe (hcvM.symm.trans hUpM)
          rw [hlm] at hOk; simp only [hlmK, ↓reduceIte] at hOk
          cases hul : w.tokens.accounts userLpPk with
          | none => rw [hul] at hOk; cases hOk
          | some ul =>
            rw [hul] at hOk
            by_cases hulK : ul.programKind = .splToken
            · simp only [hulK, ↓reduceIte] at hOk
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              obtain ⟨hUlMint, hOk⟩ := ite_err_ok hOk
              have hUlM : ul.mint = w.amm.lpMint := Classical.byContradiction hUlMint
              have hUlNeCv : userLpPk ≠ w.amm.coinVault := by
                intro heq; rw [heq, hcv] at hul; injection hul with h; subst h; exact hLpNeC (hUlM.symm.trans hcvM)
              have hUlNePv : userLpPk ≠ w.amm.pcVault := by
                intro heq; rw [heq, hpv] at hul; injection hul with h; subst h; exact hLpNeP (hUlM.symm.trans hpvM)
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              obtain ⟨hWdBounds, hOk⟩ := ite_err_ok hOk
              have hWdLtLp : withdrawAmount < w.amm.lpAmount := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at hWdBounds
                exact hWdBounds.2
              cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
              | error e => rw [hTot] at hOk; cases hOk
              | ok tot =>
                rcases tot with ⟨totalPc0, totalCoin0⟩
                rw [hTot] at hOk; dsimp only at hOk
                have hTotEq : totalPc0 = pv.amount - w.amm.stateData.needTakePnlPc ∧
                    totalCoin0 = cv.amount - w.amm.stateData.needTakePnlCoin := by
                  unfold calcTotalWithoutTakePnl at hTot
                  split at hTot; · cases hTot
                  split at hTot; · cases hTot
                  injection hTot with h1; injection h1 with h1a h1b; exact ⟨h1a.symm, h1b.symm⟩
                cases hPnlRes : resolveWithdrawPnl w totalPc0 totalCoin0
                    (normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue)
                    (normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue) with
                | error e => rw [hPnlRes] at hOk; cases hOk
                | ok pnlTuple =>
                  rcases pnlTuple with ⟨deltaX, deltaY, totalPc, totalCoin, needPc', needCoin'⟩
                  rw [hPnlRes] at hOk; dsimp only at hOk
                  have hSolv : totalPc + needPc' = pv.amount ∧ totalCoin + needCoin' = cv.amount ∧
                      totalPc > 0 ∧ totalCoin > 0 := by
                    unfold resolveWithdrawPnl at hPnlRes
                    dsimp only [bind, Except.bind, pure, Except.pure] at hPnlRes
                    split at hPnlRes
                    · cases hp : calcTakePnl w.target w.amm totalPc0 totalCoin0
                          (normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue)
                          (normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue) with
                      | error e => simp [hp] at hPnlRes
                      | ok pnl =>
                        simp only [hp, Except.ok.injEq, Prod.mk.injEq] at hPnlRes
                        rcases hPnlRes with ⟨_, _, h3, h4, h5, h6⟩
                        subst h3; subst h4; subst h5; subst h6
                        have ⟨hs1, hs2, hs3, hs4⟩ := calcTakePnl_solvency hFees (by omega) (by omega) hp
                        exact ⟨by omega, by omega, hs3, hs4⟩
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at hPnlRes
                      rcases hPnlRes with ⟨_, _, h3, h4, h5, h6⟩
                      subst h3; subst h4; subst h5; subst h6
                      exact ⟨by omega, by omega, by omega, by omega⟩
                  cases hCOut : exchangePoolToToken withdrawAmount w.amm.lpAmount totalCoin .floor with
                  | error e => rw [hCOut] at hOk; cases hOk
                  | ok coinAmount =>
                    rw [hCOut] at hOk; dsimp only at hOk
                    cases hPOut : exchangePoolToToken withdrawAmount w.amm.lpAmount totalPc .floor with
                    | error e => rw [hPOut] at hOk; cases hOk
                    | ok pcAmount =>
                      rw [hPOut] at hOk; dsimp only at hOk
                      have hCoinLt : coinAmount < totalCoin := by
                        unfold exchangePoolToToken at hCOut
                        split at hCOut; · cases hCOut
                        dsimp only [bind, Except.bind] at hCOut
                        split at hCOut
                        · injection hCOut with hc; subst hc
                          have h1 : totalCoin * withdrawAmount < totalCoin * w.amm.lpAmount :=
                            Nat.mul_lt_mul_of_pos_left hWdLtLp hSolv.2.2.2
                          exact (Nat.div_lt_iff_lt_mul hLpPos).mpr h1
                        · cases hCOut
                      have hPcLt : pcAmount < totalPc := by
                        unfold exchangePoolToToken at hPOut
                        split at hPOut; · cases hPOut
                        dsimp only [bind, Except.bind] at hPOut
                        split at hPOut
                        · injection hPOut with hp; subst hp
                          have h1 : totalPc * withdrawAmount < totalPc * w.amm.lpAmount :=
                            Nat.mul_lt_mul_of_pos_left hWdLtLp hSolv.2.2.1
                          exact (Nat.div_lt_iff_lt_mul hLpPos).mpr h1
                        · cases hPOut
                      obtain ⟨_, hOk⟩ := ite_err_ok hOk
                      obtain ⟨_, hOk⟩ := ite_err_ok hOk
                      have hOkAfterSlip :
                          (do
                            let t1 ← cpiLegacyTransfer w.tokens w.amm.coinVault userCoinPk authorityPk true coinAmount
                            let t2 ← cpiLegacyTransfer t1 w.amm.pcVault userPcPk authorityPk true pcAmount
                            let t3 ← cpiLegacyBurn t2 userLpPk w.amm.lpMint userOwnerPk true withdrawAmount
                            if normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue <
                                normalizeDecimalV2 pcAmount w.amm.pcDecimals w.amm.sysDecimalValue + deltaX ||
                               normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue <
                                normalizeDecimalV2 coinAmount w.amm.coinDecimals w.amm.sysDecimalValue + deltaY then
                              .error (.ProgramError 23)
                            else
                              .ok { w with
                                amm := { w.amm with
                                  stateData := { w.amm.stateData with needTakePnlPc := needPc', needTakePnlCoin := needCoin' }
                                  lpAmount := w.amm.lpAmount - withdrawAmount
                                  recentEpoch := clockEpoch }
                                target := { w.target with
                                  calcPnlX := normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue -
                                    normalizeDecimalV2 pcAmount w.amm.pcDecimals w.amm.sysDecimalValue - deltaX
                                  calcPnlY := normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue -
                                    normalizeDecimalV2 coinAmount w.amm.coinDecimals w.amm.sysDecimalValue - deltaY }
                                tokens := t3 }) = .ok w' := by
                        cases minCoinAmount <;> cases minPcAmount
                        · exact hOk
                        · exact hOk
                        · exact hOk
                        · dsimp only at hOk
                          obtain ⟨_, hOk⟩ := ite_err_ok hOk
                          exact hOk
                      dsimp only [bind, Except.bind, pure, Except.pure] at hOkAfterSlip
                      cases ht1 : cpiLegacyTransfer w.tokens w.amm.coinVault userCoinPk authorityPk true coinAmount with
                      | error e => rw [ht1] at hOkAfterSlip; cases hOkAfterSlip
                      | ok t1 =>
                        rw [ht1] at hOkAfterSlip; dsimp only at hOkAfterSlip
                        cases ht2 : cpiLegacyTransfer t1 w.amm.pcVault userPcPk authorityPk true pcAmount with
                        | error e => rw [ht2] at hOkAfterSlip; cases hOkAfterSlip
                        | ok t2 =>
                          rw [ht2] at hOkAfterSlip; dsimp only at hOkAfterSlip
                          cases ht3 : cpiLegacyBurn t2 userLpPk w.amm.lpMint userOwnerPk true withdrawAmount with
                          | error e => rw [ht3] at hOkAfterSlip; cases hOkAfterSlip
                          | ok t3 =>
                            rw [ht3] at hOkAfterSlip; dsimp only at hOkAfterSlip
                            obtain ⟨_, hOkAfterSlip⟩ := ite_err_ok hOkAfterSlip
                            injection hOkAfterSlip with hw'; subst hw'
                            obtain ⟨hm1, hf1, src1, _, hsrc1, _, _, _, hne1, _⟩ := cpiLegacyTransfer_spec ht1
                            obtain ⟨hm2, hf2, src2, _, hsrc2, _, _, _, hne2, _⟩ := cpiLegacyTransfer_spec ht2
                            obtain ⟨hm3, hf3, mint3, _, hmint3, _, _, _, _, hlm3, _⟩ := cpiLegacyBurn_spec ht3
                            rw [hcv] at hsrc1; injection hsrc1 with hs1; subst hs1
                            obtain ⟨cv', ht1Cv, hcv'K, hcv'M, hcv'O, hcv'S, hcv'A, _⟩ := hne1 hUcNeCv.symm
                            have ht1Pv : t1.accounts w.amm.pcVault = some pv := by
                              rw [hf1 w.amm.pcVault hVNe.symm hUcNePv.symm, hpv]
                            rw [ht1Pv] at hsrc2; injection hsrc2 with hs2; subst hs2
                            obtain ⟨pv', ht2Pv, hpv'K, hpv'M, hpv'O, hpv'S, hpv'A, _⟩ := hne2 hUpNePv.symm
                            have ht2Cv : t2.accounts w.amm.coinVault = some cv' := by
                              rw [hf2 w.amm.coinVault hVNe hUpNeCv.symm, ht1Cv]
                            have ht3Cv : t3.accounts w.amm.coinVault = some cv' := by
                              rw [hf3 w.amm.coinVault hUlNeCv.symm, ht2Cv]
                            have ht3Pv : t3.accounts w.amm.pcVault = some pv' := by
                              rw [hf3 w.amm.pcVault hUlNePv.symm, ht2Pv]
                            rw [hm2, hm1, hlm] at hmint3; injection hmint3 with hm3eq; subst hm3eq
                            refine ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees,
                              cv', pv', cm, pm, { lm with supply := lm.supply - withdrawAmount },
                              ht3Cv, ht3Pv,
                              by rw [hm3 _ hLpNeC.symm, hm2, hm1, hcm],
                              by rw [hm3 _ hLpNeP.symm, hm2, hm1, hpm],
                              hlm3,
                              by rw [hcv'K, hcvK], by rw [hpv'K, hpvK],
                              by rw [hcv'S, hcvS], by rw [hpv'S, hpvS],
                              by rw [hcv'O, hcvO], by rw [hpv'O, hpvO],
                              by rw [hcv'M, hcvM], by rw [hpv'M, hpvM],
                              hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA,
                              by dsimp only; rw [hcv'A]; omega,
                              by dsimp only; rw [hpv'A]; omega,
                              by dsimp only; omega, by dsimp only; omega⟩
            · simp only [hulK, ↓reduceIte] at hOk; cases hOk
        · simp only [hupK, ↓reduceIte] at hOk; cases hOk
    · simp only [hucK, ↓reduceIte] at hOk; cases hOk

/-- Helper: `stepWithdrawPnl` preserves `GlobalInv` (even in the self-transfer case!). -/
theorem stepWithdrawPnl_preserves_inv {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk coinVaultPk pcVaultPk targetPk : Pubkey}
    {userPnlCoinPk userPnlPcPk pnlOwnerPk : Pubkey}
    {pnlOwnerIsSigner : Bool} {clockEpoch : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepWithdrawPnl w tokenProgramPk authorityPk coinVaultPk pcVaultPk targetPk
              userPnlCoinPk userPnlPcPk pnlOwnerPk pnlOwnerIsSigner clockEpoch = .ok w') :
    GlobalInv w' := by
  rcases hInv with ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm,
    hcv, hpv, hcm, hpm, hlm, hcvK, hpvK, hcvS, hpvS, hcvO, hpvO, hcvM, hpvM,
    hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA, hPnlC, hPnlP, hLpGe, hLpPos⟩
  unfold stepWithdrawPnl at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction hCvPk
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction hPvPk
  rw [hCvEq, hPvEq, hcv, hpv] at hOk
  simp only [hcvK, hpvK, ↓reduceIte] at hOk
  cases huc : w.tokens.accounts userPnlCoinPk with
  | none => rw [huc] at hOk; cases hOk
  | some uc =>
    rw [huc] at hOk
    by_cases hucK : uc.programKind = .splToken
    · simp only [hucK, ↓reduceIte] at hOk
      cases hup : w.tokens.accounts userPnlPcPk with
      | none => rw [hup] at hOk; cases hOk
      | some up =>
        rw [hup] at hOk
        by_cases hupK : up.programKind = .splToken
        · simp only [hupK, ↓reduceIte] at hOk
          obtain ⟨hUcMint, hOk⟩ := ite_err_ok hOk
          obtain ⟨hUpMint, hOk⟩ := ite_err_ok hOk
          have hUcM : uc.mint = w.amm.coinVaultMint :=
            Classical.byContradiction (fun hne => hUcMint (by simp [hne, hcvM]))
          have hUpM : up.mint = w.amm.pcVaultMint :=
            Classical.byContradiction (fun hne => hUpMint (by simp [hne, hpvM]))
          have hUcNePv : userPnlCoinPk ≠ w.amm.pcVault := by
            intro heq; rw [heq, hpv] at huc; injection huc with h; subst h; exact hMNe (hUcM.symm.trans hpvM)
          have hUpNeCv : userPnlPcPk ≠ w.amm.coinVault := by
            intro heq; rw [heq, hcv] at hup; injection hup with h; subst h; exact hMNe (hcvM.symm.trans hUpM)
          cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
          | error e => rw [hTot] at hOk; cases hOk
          | ok tot =>
            rcases tot with ⟨totalPc0, totalCoin0⟩
            rw [hTot] at hOk; dsimp only at hOk
            have hTotEq : totalPc0 = pv.amount - w.amm.stateData.needTakePnlPc ∧
                totalCoin0 = cv.amount - w.amm.stateData.needTakePnlCoin := by
              unfold calcTotalWithoutTakePnl at hTot
              split at hTot; · cases hTot
              split at hTot; · cases hTot
              injection hTot with h1; injection h1 with h1a h1b; exact ⟨h1a.symm, h1b.symm⟩
            obtain ⟨hTP0, hTC0⟩ := hTotEq
            cases hPnl : calcTakePnl w.target w.amm totalPc0 totalCoin0
                (normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue)
                (normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue) with
            | error e => rw [hPnl] at hOk; cases hOk
            | ok pnl =>
              rw [hPnl] at hOk; dsimp only at hOk
              have ⟨hSolvPc, hSolvCoin, hNewPcPos, hNewCoinPos⟩ :=
                calcTakePnl_solvency hFees (by omega) (by omega) hPnl
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              cases ht1 : cpiLegacyTransfer w.tokens w.amm.coinVault userPnlCoinPk authorityPk true pnl.newNeedCoin with
              | error e => rw [ht1] at hOk; cases hOk
              | ok t1 =>
                rw [ht1] at hOk; dsimp only at hOk
                cases ht2 : cpiLegacyTransfer t1 w.amm.pcVault userPnlPcPk authorityPk true pnl.newNeedPc with
                | error e => rw [ht2] at hOk; cases hOk
                | ok t2 =>
                  rw [ht2] at hOk; dsimp only at hOk
                  obtain ⟨_, hOk⟩ := ite_err_ok hOk
                  injection hOk with hw'; subst hw'
                  obtain ⟨hm1, hf1, src1, _, hsrc1, _, _, _, hne1, heq1⟩ := cpiLegacyTransfer_spec ht1
                  obtain ⟨hm2, hf2, src2, _, hsrc2, _, _, _, hne2, heq2⟩ := cpiLegacyTransfer_spec ht2
                  rw [hcv] at hsrc1; injection hsrc1 with hs1; subst hs1
                  have hcv1 : ∃ cv', t1.accounts w.amm.coinVault = some cv' ∧
                      cv'.programKind = .splToken ∧ cv'.mint = w.amm.coinVaultMint ∧
                      cv'.owner = w.ammAuthority ∧ cv'.state = .initialized ∧ cv'.amount > 0 := by
                    by_cases hSelf : w.amm.coinVault = userPnlCoinPk
                    · obtain ⟨cv', hA, hK, hM, hO, hS, hAmt⟩ := heq1 hSelf
                      exact ⟨cv', hA, by rw [hK, hcvK], by rw [hM, hcvM], by rw [hO, hcvO], by rw [hS, hcvS], by omega⟩
                    · obtain ⟨cv', hA, hK, hM, hO, hS, hAmt, _⟩ := hne1 hSelf
                      exact ⟨cv', hA, by rw [hK, hcvK], by rw [hM, hcvM], by rw [hO, hcvO], by rw [hS, hcvS], by omega⟩
                  rcases hcv1 with ⟨cv', ht1Cv, hcv'K, hcv'M, hcv'O, hcv'S, hcv'Pos⟩
                  have ht1Pv : t1.accounts w.amm.pcVault = some pv := by
                    rw [hf1 w.amm.pcVault hVNe.symm hUcNePv.symm, hpv]
                  rw [ht1Pv] at hsrc2; injection hsrc2 with hs2; subst hs2
                  have hpv2 : ∃ pv', t2.accounts w.amm.pcVault = some pv' ∧
                      pv'.programKind = .splToken ∧ pv'.mint = w.amm.pcVaultMint ∧
                      pv'.owner = w.ammAuthority ∧ pv'.state = .initialized ∧ pv'.amount > 0 := by
                    by_cases hSelf : w.amm.pcVault = userPnlPcPk
                    · obtain ⟨pv', hA, hK, hM, hO, hS, hAmt⟩ := heq2 hSelf
                      exact ⟨pv', hA, by rw [hK, hpvK], by rw [hM, hpvM], by rw [hO, hpvO], by rw [hS, hpvS], by omega⟩
                    · obtain ⟨pv', hA, hK, hM, hO, hS, hAmt, _⟩ := hne2 hSelf
                      exact ⟨pv', hA, by rw [hK, hpvK], by rw [hM, hpvM], by rw [hO, hpvO], by rw [hS, hpvS], by omega⟩
                  rcases hpv2 with ⟨pv', ht2Pv, hpv'K, hpv'M, hpv'O, hpv'S, hpv'Pos⟩
                  have ht2Cv : t2.accounts w.amm.coinVault = some cv' := by
                    rw [hf2 w.amm.coinVault hVNe hUpNeCv.symm, ht1Cv]
                  refine ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees,
                    cv', pv', cm, pm, lm,
                    ht2Cv, ht2Pv,
                    by rw [hm2, hm1, hcm], by rw [hm2, hm1, hpm], by rw [hm2, hm1, hlm],
                    hcv'K, hpv'K, hcv'S, hpv'S, hcv'O, hpv'O, hcv'M, hpv'M,
                    hcmK, hpmK, hlmK, hcmI, hpmI, hlmI, hlmF, hlmA,
                    hcv'Pos, hpv'Pos, hLpGe, hLpPos⟩
        · simp only [hupK, ↓reduceIte] at hOk; cases hOk
    · simp only [hucK, ↓reduceIte] at hOk; cases hOk

/-- Helper: `stepSetParams` preserves `GlobalInv`. -/
theorem stepSetParams_preserves_inv {w w' : RaydiumWorld}
    {adminPk : Pubkey} {adminIsSigner : Bool} {clockEpoch : Nat} {param : SetParamAction}
    (hInv : GlobalInv w)
    (hOk  : stepSetParams w adminPk adminIsSigner clockEpoch param = .ok w') :
    GlobalInv w' := by
  rcases hInv with ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm, rest⟩
  unfold stepSetParams at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases param with
  | setStatus st =>
    dsimp only at hOk
    obtain ⟨hVal, hOk⟩ := ite_err_ok hOk
    injection hOk with hw'; subst hw'
    have hStNe : st ≠ .uninitialized := by
      intro heq; subst heq; exact hVal rfl
    exact ⟨hStNe, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm, rest⟩
  | setFees f =>
    dsimp only at hOk
    obtain ⟨hVal, hOk⟩ := ite_err_ok hOk
    injection hOk with hw'; subst hw'
    have hFVal : f.isValid = true := by
      cases hf : f.isValid
      · exfalso; apply hVal; simp [hf]
      · rfl
    exact ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFVal, cv, pv, cm, pm, lm, rest⟩
  | setOpenTime t =>
    dsimp only at hOk
    injection hOk with hw'; subst hw'
    exact ⟨hStat, hVNe, hMNe, hLpNeC, hLpNeP, hFees, cv, pv, cm, pm, lm, rest⟩

/-! ### 8. Wrapper-Free Global Inductive Composition (`Solana.Runtime.inductive_invariant`) -/

inductive RaydiumAction where
  | swapBaseIn (tokenProg auth cv pv uSrc uDst uOwn : Pubkey)
      (isSig : Bool) (ts epoch amtIn minOut : Nat)
  | swapBaseOut (tokenProg auth cv pv uSrc uDst uOwn : Pubkey)
      (isSig : Bool) (ts epoch maxIn amtOut : Nat)
  | deposit (tokenProg auth lpM cv pv tgt uC uP uL uOwn : Pubkey)
      (isSig : Bool) (epoch maxC maxP baseSide : Nat) (otherMin : Option Nat)
  | withdraw (tokenProg auth lpM cv pv tgt uL uC uP uOwn : Pubkey)
      (isSig : Bool) (epoch amt : Nat) (minC minP : Option Nat)
  | withdrawPnl (tokenProg auth cv pv tgt uC uP pnlOwn : Pubkey)
      (isSig : Bool) (epoch : Nat)
  | setParams (admin : Pubkey) (isSig : Bool) (epoch : Nat) (param : SetParamAction)

def stepRaydium (w : RaydiumWorld) (act : RaydiumAction) : RuntimeResult RaydiumWorld :=
  match act with
  | .swapBaseIn tp a cv pv us ud uo sig ts ep ai mo =>
      stepSwapBaseIn w tp a cv pv us ud uo sig ts ep ai mo
  | .swapBaseOut tp a cv pv us ud uo sig ts ep mi ao =>
      stepSwapBaseOut w tp a cv pv us ud uo sig ts ep mi ao
  | .deposit tp a lm cv pv tg uc up ul uo sig ep mc mp bs om =>
      stepDeposit w tp a lm cv pv tg uc up ul uo sig ep mc mp bs om
  | .withdraw tp a lm cv pv tg ul uc up uo sig ep amt mc mp =>
      stepWithdraw w tp a lm cv pv tg ul uc up uo sig ep amt mc mp
  | .withdrawPnl tp a cv pv tg uc up po sig ep =>
      stepWithdrawPnl w tp a cv pv tg uc up po sig ep
  | .setParams adm sig ep p =>
      stepSetParams w adm sig ep p

/-- Raydium AMM v4 as a `SolanaSystem` over all 6 active instructions. -/
def raydiumSystem : SolanaSystem RaydiumWorld RaydiumAction where
  init := GlobalInv
  step := stepRaydium

/--
  **Main Global Theorem (`raydium_amm_v4_global_inductive_invariant`)**:
  For ANY reachable state under arbitrary finite interleaving of all 6 Raydium AMM v4
  instructions (`swap_base_in`, `swap_base_out`, `deposit`, `withdraw`, `withdraw_pnl`,
  `set_params`), `GlobalInv` (including PnL solvency `vault > need_take_pnl`,
  LP conservation, and Legacy SPL Token binding) is inductively preserved!
-/
theorem raydium_amm_v4_global_inductive_invariant
    (w : RaydiumWorld) (hReach : Reachable raydiumSystem w) :
    GlobalInv w := by
  refine inductive_invariant raydiumSystem GlobalInv (fun _ h => h) ?_ w hReach
  intro s act s' hInv hStep
  cases act with
  | swapBaseIn tp a cv pv us ud uo sig ts ep ai mo =>
      exact stepSwapBaseIn_preserves_inv hInv hStep
  | swapBaseOut tp a cv pv us ud uo sig ts ep mi ao =>
      exact stepSwapBaseOut_preserves_inv hInv hStep
  | deposit tp a lm cv pv tg uc up ul uo sig ep mc mp bs om =>
      exact stepDeposit_preserves_inv hInv hStep
  | withdraw tp a lm cv pv tg ul uc up uo sig ep amt mc mp =>
      exact stepWithdraw_preserves_inv hInv hStep
  | withdrawPnl tp a cv pv tg uc up po sig ep =>
      exact stepWithdrawPnl_preserves_inv hInv hStep
  | setParams adm sig ep p =>
      exact stepSetParams_preserves_inv hInv hStep

/-! ### 9. Concrete Lean 4 Counterexamples (Real Edge Cases in Rust Source) -/

/-- Helper: exact `Nat.sqrt` value characterization. -/
theorem nat_sqrt_eq {n k : Nat} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hA : k ≤ Nat.sqrt n := by
    by_cases h : k ≤ Nat.sqrt n
    · exact h
    · exfalso
      have hgt : Nat.sqrt n + 1 ≤ k := by omega
      have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ k * k := Nat.mul_le_mul hgt hgt
      omega
  have hB : Nat.sqrt n ≤ k := by
    by_cases h : Nat.sqrt n ≤ k
    · exact h
    · exfalso
      have hgt : k + 1 ≤ Nat.sqrt n := by omega
      have hmul : (k + 1) * (k + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hgt hgt
      omega
  omega

/--
  **Counterexample 1 (`processor.rs:190-191, 213`)**:
  `calc_take_pnl`'s local guard at lines 190-191 checks:
    `pool_pc_amount * pool_coin_amount >= restore_decimal(calc_pnl_x) * restore_decimal(calc_pnl_y)`
  instead of normalized `x1 * y1 >= calc_pnl_x * calc_pnl_y`.
  When `pc_decimals = 6`, `coin_decimals = 9` (`sys_decimal_value = 10^9`, so `scale_pc = 1000`),
  `pool_pc = 1`, `pool_coin = 1` (`x1 = 1000, y1 = 1`), and `calc_pnl_x = 1999`, `calc_pnl_y = 1`:
    - `restore_decimal(1999, 6, 10^9) = 1`, so line 190 guard `1 * 1 >= 1 * 1` PASSES!
    - Line 199: `x2_power = 1999 * 1 * 1000 / 1 = 1999000`
    - Line 206: `x2 = integer_sqrt(1999000) = 1413 > 1000 = x1`
    - Line 213: `x1.checked_sub(x2).unwrap()` PANICS (`ProgramError 203`)!
-/
theorem counterexample_calc_take_pnl_decimal_mismatch_underflow :
    ∃ (target : TargetOrders) (amm : AmmInfo) (totalPc totalCoin : Nat),
      amm.pcDecimals = 6 ∧
      amm.coinDecimals = 9 ∧
      amm.sysDecimalValue = 1000000000 ∧
      totalPc * totalCoin ≥
        restoreDecimal target.calcPnlX amm.pcDecimals amm.sysDecimalValue *
        restoreDecimal target.calcPnlY amm.coinDecimals amm.sysDecimalValue ∧
      calcTakePnl target amm totalPc totalCoin
        (normalizeDecimalV2 totalPc amm.pcDecimals amm.sysDecimalValue)
        (normalizeDecimalV2 totalCoin amm.coinDecimals amm.sysDecimalValue) =
        .error (.ProgramError 203) := by
  have hsq : Nat.sqrt 1999000 = 1413 := nat_sqrt_eq (by omega) (by omega)
  have h10_6 : (10 : Nat) ^ 6 = 1000000 := by simp [Nat.pow_succ]
  have h10_9 : (10 : Nat) ^ 9 = 1000000000 := by simp [Nat.pow_succ]
  have hR1 : restoreDecimal 1999 6 1000000000 = 1 := by
    unfold restoreDecimal; rw [h10_6]; split <;> omega
  have hR2 : restoreDecimal 1 9 1000000000 = 1 := by
    unfold restoreDecimal; rw [h10_9]; split <;> omega
  have hN1 : normalizeDecimalV2 1 6 1000000000 = 1000 := by
    unfold normalizeDecimalV2; rw [h10_6]
  have hN2 : normalizeDecimalV2 1 9 1000000000 = 1 := by
    unfold normalizeDecimalV2; rw [h10_9]
  refine ⟨
    { owner := 1, calcPnlX := 1999, calcPnlY := 1 },
    { status := .swapOnly, nonce := 254, coinDecimals := 9, pcDecimals := 6,
      sysDecimalValue := 1000000000,
      fees := { minSeparateNumerator := 5, minSeparateDenominator := 10000,
                tradeFeeNumerator := 25, tradeFeeDenominator := 10000,
                pnlNumerator := 12, pnlDenominator := 100,
                swapFeeNumerator := 25, swapFeeDenominator := 10000 },
      stateData := { needTakePnlCoin := 0, needTakePnlPc := 0, poolOpenTime := 0 },
      coinVault := 10, pcVault := 11, coinVaultMint := 20, pcVaultMint := 21,
      lpMint := 22, targetOrders := 30, ammOwner := 40, lpAmount := 1000, recentEpoch := 0 },
    1, 1, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only; rw [hR1, hR2]; omega
  · dsimp only; rw [hN1, hN2]; unfold calcTakePnl; dsimp only; rw [hR1, hR2]
    have hpow : 1999 * 1 * 1000 / 1 = 1999000 := by omega
    rw [hpow, hsq]
    simp only [Nat.mul_one, Nat.lt_irrefl, ↓reduceIte, show 1000 < 1413 by omega, decide_true, Bool.true_or]
    rfl

/--
  **Counterexample 2 (`processor.rs:1444-1456, 1509-1529`)**:
  Unlike `process_deposit` (lines 1117-1125), `process_withdraw` (lines 1668-1675), and
  `process_swap_base_in/out` (lines 1910-1917), `process_withdrawpnl` does NOT check
  `user_pnl_coin != amm.coin_vault` or `user_pnl_pc != amm.pc_vault`.
  If the privileged `pnl_owner` passes `user_pnl_coin = amm.coin_vault` and
  `user_pnl_pc = amm.pc_vault`, `stepWithdrawPnl` SUCCEEDS via SPL Token self-transfer no-op
  while clearing `need_take_pnl_coin` (100 → 0) and `need_take_pnl_pc` (100 → 0) without
  moving a single token out of the vaults (permanently forfeiting accrued protocol fees to LPs).
-/
theorem counterexample_withdrawpnl_self_transfer_fee_forfeiture :
    ∃ (w w' : RaydiumWorld),
      GlobalInv w ∧
      w.amm.stateData.needTakePnlCoin = 100 ∧
      w.amm.stateData.needTakePnlPc = 100 ∧
      stepWithdrawPnl w SPL_TOKEN_PROGRAM_ID w.ammAuthority
        w.amm.coinVault w.amm.pcVault w.amm.targetOrders
        w.amm.coinVault w.amm.pcVault w.config.pnlOwner true 1 = .ok w' ∧
      w'.amm.stateData.needTakePnlCoin = 0 ∧
      w'.amm.stateData.needTakePnlPc = 0 ∧
      (w'.tokens.accounts w.amm.coinVault).map (·.amount) =
        (w.tokens.accounts w.amm.coinVault).map (·.amount) ∧
      (w'.tokens.accounts w.amm.pcVault).map (·.amount) =
        (w.tokens.accounts w.amm.pcVault).map (·.amount) := by
  let coinMint : Mint := {
    programKind := .splToken, mintAuthority := some 99, freezeAuthority := none,
    supply := 1000000, decimals := 6, isInitialized := true }
  let pcMint : Mint := {
    programKind := .splToken, mintAuthority := some 99, freezeAuthority := none,
    supply := 1000000, decimals := 6, isInitialized := true }
  let lpMint : Mint := {
    programKind := .splToken, mintAuthority := some 2, freezeAuthority := none,
    supply := 900, decimals := 6, isInitialized := true }
  let coinVaultAcc : TokenAccount := {
    programKind := .splToken, mint := 20, owner := 2, amount := 1100, state := .initialized }
  let pcVaultAcc : TokenAccount := {
    programKind := .splToken, mint := 21, owner := 2, amount := 1100, state := .initialized }
  let tokSt : TokenState := {
    codeDigest := 0, features := FeatureSet.v2,
    mints := fun k => if k = 20 then some coinMint else if k = 21 then some pcMint else if k = 22 then some lpMint else none,
    accounts := fun k => if k = 10 then some coinVaultAcc else if k = 11 then some pcVaultAcc else none }
  let w : RaydiumWorld := {
    ammPk := 1, ammAuthority := 2,
    amm := {
      status := .swapOnly, nonce := 254, coinDecimals := 0, pcDecimals := 0,
      sysDecimalValue := 1,
      fees := { minSeparateNumerator := 5, minSeparateDenominator := 10000,
                tradeFeeNumerator := 25, tradeFeeDenominator := 10000,
                pnlNumerator := 12, pnlDenominator := 100,
                swapFeeNumerator := 25, swapFeeDenominator := 10000 },
      stateData := { needTakePnlCoin := 100, needTakePnlPc := 100, poolOpenTime := 0 },
      coinVault := 10, pcVault := 11, coinVaultMint := 20, pcVaultMint := 21,
      lpMint := 22, targetOrders := 30, ammOwner := 40, lpAmount := 1000, recentEpoch := 0 },
    target := { owner := 1, calcPnlX := 1000, calcPnlY := 1000 },
    config := { pnlOwner := 41, cancelOwner := 42, createPoolFee := 0 },
    tokens := tokSt }
  let w' : RaydiumWorld := { w with
    amm := { w.amm with
      stateData := { w.amm.stateData with needTakePnlCoin := 0, needTakePnlPc := 0 }
      recentEpoch := 1 }
    tokens := (tokSt.setAccount 10 coinVaultAcc).setAccount 11 pcVaultAcc }
  have hsq : Nat.sqrt 1000000 = 1000 := nat_sqrt_eq (by omega) (by omega)
  have hpow : 1000 * 1000 * 1000 / 1000 = 1000000 := by omega
  have hPnl : calcTakePnl w.target w.amm 1000 1000 1000 1000 =
      .ok { deltaX := 0, deltaY := 0, pcPnlAmount := 0, coinPnlAmount := 0,
            newTotalPc := 1000, newTotalCoin := 1000, newNeedPc := 100, newNeedCoin := 100 } := by
    unfold calcTakePnl restoreDecimal
    dsimp only [w]
    rw [hpow, hsq]
    simp
  have hOk : stepWithdrawPnl w SPL_TOKEN_PROGRAM_ID w.ammAuthority
      w.amm.coinVault w.amm.pcVault w.amm.targetOrders
      w.amm.coinVault w.amm.pcVault w.config.pnlOwner true 1 = .ok w' := by
    unfold stepWithdrawPnl
    dsimp only [bind, Except.bind]
    have hTot : calcTotalWithoutTakePnl pcVaultAcc.amount coinVaultAcc.amount w.amm = .ok (1000, 1000) := by
      unfold calcTotalWithoutTakePnl; dsimp only [w, pcVaultAcc, coinVaultAcc]
      simp only [show ¬(1100 < 100) by omega, ↓reduceIte, show 1100 - 100 = 1000 by omega]
    have hNorm : normalizeDecimalV2 1000 w.amm.pcDecimals w.amm.sysDecimalValue = 1000 ∧
        normalizeDecimalV2 1000 w.amm.coinDecimals w.amm.sysDecimalValue = 1000 := by
      simp [normalizeDecimalV2, w]
    have hT1 : cpiLegacyTransfer tokSt 10 10 2 true 100 = .ok (tokSt.setAccount 10 coinVaultAcc) := by
      simp [cpiLegacyTransfer, tokSt, coinVaultAcc, coinMint, transferChecked, authorizeDebit,
        liftTokenResult, TokenState.setAccount, bind, Except.bind]
    have hT2 : cpiLegacyTransfer (tokSt.setAccount 10 coinVaultAcc) 11 11 2 true 100 =
        .ok ((tokSt.setAccount 10 coinVaultAcc).setAccount 11 pcVaultAcc) := by
      simp [cpiLegacyTransfer, tokSt, coinVaultAcc, pcVaultAcc, pcMint, transferChecked, authorizeDebit,
        liftTokenResult, TokenState.setAccount, bind, Except.bind]
    change (if w.amm.status = .uninitialized then _ else _) = Except.ok w'
    simp only [show w.amm.status ≠ .uninitialized by decide,
      show ¬(w.ammAuthority ≠ w.ammAuthority) by decide,
      show ¬(!true || (w.config.pnlOwner ≠ w.amm.ammOwner && w.config.pnlOwner ≠ w.config.pnlOwner)) = true by decide,
      show ¬(w.amm.coinVault ≠ w.amm.coinVault) by decide,
      show ¬(w.amm.pcVault ≠ w.amm.pcVault) by decide,
      show ¬(SPL_TOKEN_PROGRAM_ID ≠ SPL_TOKEN_PROGRAM_ID) by decide,
      show ¬(w.amm.targetOrders ≠ w.amm.targetOrders || w.target.owner ≠ w.ammPk) = true by decide,
      ↓reduceIte]
    have hAcc10 : w.tokens.accounts w.amm.coinVault = some coinVaultAcc := rfl
    have hAcc11 : w.tokens.accounts w.amm.pcVault = some pcVaultAcc := rfl
    rw [hAcc10, hAcc11]
    simp only [show coinVaultAcc.programKind = .splToken from rfl,
      show pcVaultAcc.programKind = .splToken from rfl,
      show ¬(coinVaultAcc.mint ≠ w.amm.coinVaultMint || coinVaultAcc.mint ≠ w.amm.coinVaultMint) = true by decide,
      show ¬(pcVaultAcc.mint ≠ w.amm.pcVaultMint || pcVaultAcc.mint ≠ w.amm.pcVaultMint) = true by decide,
      ↓reduceIte, hTot, hNorm.1, hNorm.2, hPnl]
    simp only [show ¬(!(100 ≤ coinVaultAcc.amount && 100 ≤ pcVaultAcc.amount)) = true by
        dsimp only [coinVaultAcc, pcVaultAcc]; decide]
    change (match cpiLegacyTransfer tokSt 10 10 2 true 100 with | .error e => Except.error e | .ok t1 => _) = Except.ok w'
    rw [hT1]
    change (match cpiLegacyTransfer (tokSt.setAccount 10 coinVaultAcc) 11 11 2 true 100 with | .error e => Except.error e | .ok t2 => _) = Except.ok w'
    rw [hT2]
    rfl
  refine ⟨w, w', ?_, rfl, rfl, hOk, rfl, rfl, rfl, rfl⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by unfold Fees.isValid; dsimp only [w]; simp,
    coinVaultAcc, pcVaultAcc, coinMint, pcMint, lpMint,
    rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only [w, coinVaultAcc]; omega,
    by dsimp only [w, pcVaultAcc]; omega,
    by dsimp only [w, lpMint]; omega,
    by dsimp only [w]; omega⟩

end Solana.Protocols.RaydiumAmmV4
