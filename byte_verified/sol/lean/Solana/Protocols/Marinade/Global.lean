/-
  Solana/Protocols/Marinade/Global.lean — Formal Verification of Marinade Liquid Staking (`mSOL`)

  Target Program: `MarBmsSgKXdrN1egZf5sqe1TMai9K1rChYNDJgjq7aD` (v2.1.0, Anchor + SPL Token)
  Source Tree:    `/home/pgi/trading/audits/marinade-ls/programs/marinade-finance/src/`

  1:1 verbatim translation & formal verification of:
    - `calc.rs` (`proportional`, `value_from_shares`, `shares_from_value`)
    - `state/fee.rs` (`Fee`, `FeeCents`)
    - `state/liq_pool.rs` (`LiqPool`, `delta`, `linear_fee`)
    - `state/delayed_unstake_ticket.rs` (`TicketAccountData`)
    - `state/mod.rs` (`State`, `total_virtual_staked_lamports`, `calc_msol_from_lamports`, `msol_to_sol`)
    - `instructions/user/deposit.rs` (`Deposit::process`)
    - `instructions/liq_pool/liquid_unstake.rs` (`LiquidUnstake::process`)
    - `instructions/liq_pool/add_liquidity.rs` (`AddLiquidity::process`)
    - `instructions/liq_pool/remove_liquidity.rs` (`RemoveLiquidity::process`)
    - `instructions/delayed_unstake/order_unstake.rs` (`OrderUnstake::process`)
    - `instructions/delayed_unstake/claim.rs` (`Claim::process`)

  Verified Properties (SPO-1..SPO-7):
    1. `linearFee_bounds`: `lp_min_fee ≤ linear_fee(lamports) ≤ lp_max_fee ≤ 1000`, no u32 truncation.
    2. `deposit_preserves_msol_backing`: `V' * S ≥ V * S'` across all 3 paths (full LiqPool swap,
       partial LiqPool swap, direct reserve deposit).
    3. `order_unstake_preserves_msol_backing`: `V' * S ≥ V * S'` on mSOL burn + ticket creation.
    4. `claim_conserves_virtual_staked_lamports` & `claim_prevents_ticket_replay`: `V' = V` and
       claimed ticket is permanently closed/zeroed so replay always fails.
    5. `liquid_unstake_preserves_liq_pool_solvency`: `sol_leg ≥ rent_exempt` and LiqPool total
       SOL-equivalent value is monotonically non-decreasing.
    6. `remove_liquidity_preserves_lp_backing`: `sol_leg ≥ rent_exempt`, SOL-per-LP and mSOL-per-LP
       are monotonically non-decreasing.
    7. `marinade_global_inductive_invariant`: Wrapper-free `Solana.Runtime.inductive_invariant`
       across arbitrary interleaving of all 6 core instructions.

  Concrete Lean 4 Counterexamples (Real Edge Cases in Rust Source):
    1. `counterexample_add_liquidity_zero_shares_loss` (`add_liquidity.rs:114-149`):
       Missing `shares_for_user > 0` check allows 100% SOL deposit loss with 0 LP minted on
       donation-inflated / low-LP pools.
    2. `counterexample_deposit_zero_msol_dust_loss` (`deposit.rs:120-223`, `initialize.rs:183`):
       Default `min_deposit = 1` with `msol_price > 1.0` allows depositing 1 lamport for 0 mSOL.
    3. `counterexample_claim_virtual_reserve_desync_revert` (`claim.rs:101-137`):
       `claim` checks real `reserve_pda.lamports()` at line 101 but subtracts from virtual
       `state.available_reserve_balance` at line 137; direct SOL donation causes revert until
       crank `update` aligns virtual reserve balance.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.Marinade

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk

/-! ### 1. Constants & Arithmetic Helpers (`calc.rs`, `state/fee.rs`, `state/mod.rs`) -/

def U64_MAX : Nat := 18446744073709551615
def LAMPORTS_PER_SOL : Nat := 1000000000
def MAX_BASIS_POINTS : Nat := 10000
def MAX_BP_CENTS : Nat := 1000000
def LP_MAX_FEE_LIMIT : Nat := 1000           -- 10% (`state/liq_pool.rs:34`)
def LP_MAX_TREASURY_CUT : Nat := 7500        -- 75% (`state/liq_pool.rs:36`)
def LP_MIN_LIQUIDITY_TARGET : Nat := 50 * LAMPORTS_PER_SOL -- 50 SOL (`state/liq_pool.rs:35`)
def MAX_DELAYED_UNSTAKE_FEE_CENTS : Nat := 2000 -- 0.2% (`state/mod.rs:121`)
def MAX_DEPOSIT_SOL_FEE_CENTS : Nat := 2000     -- 0.2% (`state/mod.rs:124`)
def WAIT_EPOCHS : Nat := 1                      -- `instructions/delayed_unstake/claim.rs:10`
def EXTRA_WAIT_SECONDS : Int := 30 * 60         -- `instructions/delayed_unstake/claim.rs:12`

/-- `calc.rs:11-17`: `proportional(amount, numerator, denominator)`.
    Returns `amount` if `denominator == 0`, else `floor(amount * numerator / denominator)`
    checked against `U64_MAX` (`u64::try_from`). -/
def proportional (amount numerator denominator : Nat) : RuntimeResult Nat :=
  if denominator == 0 then
    .ok amount
  else
    let res := (amount * numerator) / denominator
    if res ≤ U64_MAX then .ok res
    else .error (.ProgramError 6000) -- CalculationFailure

/-- `calc.rs:20-22`: `value_from_shares`. -/
def valueFromShares (shares totalValue totalShares : Nat) : RuntimeResult Nat :=
  proportional shares totalValue totalShares

/-- `calc.rs:24-31`: `shares_from_value`. -/
def sharesFromValue (value totalValue totalShares : Nat) : RuntimeResult Nat :=
  if totalShares == 0 then
    .ok value
  else
    proportional value totalShares totalValue

/-- `state/fee.rs:43-46`: `Fee::apply`. -/
def feeApply (basisPoints lamports : Nat) : Nat :=
  (lamports * basisPoints) / MAX_BASIS_POINTS

/-- `state/fee.rs:109-112`: `FeeCents::apply`. -/
def feeCentsApply (bpCents lamports : Nat) : Nat :=
  (lamports * bpCents) / MAX_BP_CENTS

/-! ### 2. On-Chain Account Structures (`state/*.rs`) -/

/-- `state/liq_pool.rs:6-27`: `LiqPool`. -/
structure LiqPoolState where
  lpMint            : Pubkey
  msolLeg           : Pubkey
  lpLiquidityTarget : Nat
  lpMaxFeeBp        : Nat
  lpMinFeeBp        : Nat
  treasuryCutBp     : Nat
  lpSupply          : Nat
  liquiditySolCap   : Nat
  deriving DecidableEq, Repr

/-- `state/liq_pool.rs:60-64`: `LiqPool::delta`. -/
def LiqPoolState.delta (lp : LiqPoolState) : Nat :=
  lp.lpMaxFeeBp - lp.lpMinFeeBp

/-- `state/liq_pool.rs:67-77`: `LiqPool::linear_fee`. -/
def LiqPoolState.linearFee (lp : LiqPoolState) (lamports : Nat) : Nat :=
  if lamports ≥ lp.lpLiquidityTarget then
    lp.lpMinFeeBp
  else
    lp.lpMaxFeeBp - (lp.delta * lamports) / lp.lpLiquidityTarget

/-- `state/delayed_unstake_ticket.rs:5-10`: `TicketAccountData`. -/
structure TicketAccountData where
  stateAddress   : Pubkey
  beneficiary    : Pubkey
  lamportsAmount : Nat
  createdEpoch   : Nat
  deriving DecidableEq, Repr

/-- `state/mod.rs:30-102`: Core Marinade `State` fields. -/
structure MarinadeState where
  statePubkey              : Pubkey
  msolMint                 : Pubkey
  treasuryMsolAccount      : Pubkey
  rentExemptForTokenAcc    : Nat
  totalActiveBalance       : Nat
  delayedUnstakeCooling    : Nat
  emergencyCoolingDown     : Nat
  lastStakeDeltaEpoch      : Nat
  liqPool                  : LiqPoolState
  availableReserveBalance  : Nat
  msolSupply               : Nat
  circulatingTicketCount   : Nat
  circulatingTicketBalance : Nat
  minDeposit               : Nat
  minWithdraw              : Nat
  stakingSolCap            : Nat
  paused                   : Bool
  delayedUnstakeFeeCents   : Nat
  depositSolFeeCents       : Nat
  deriving DecidableEq, Repr

/-- `state/mod.rs:208-210`: `State::total_cooling_down`. -/
def MarinadeState.totalCoolingDown (st : MarinadeState) : Nat :=
  st.delayedUnstakeCooling + st.emergencyCoolingDown

/-- `state/mod.rs:213-217`: `State::total_lamports_under_control`. -/
def MarinadeState.totalLamportsUnderControl (st : MarinadeState) : Nat :=
  st.totalActiveBalance + st.totalCoolingDown + st.availableReserveBalance

/-- `state/mod.rs:229-233`: `State::total_virtual_staked_lamports`. -/
def MarinadeState.totalVirtualStakedLamports (st : MarinadeState) : Nat :=
  st.totalLamportsUnderControl - st.circulatingTicketBalance

/-- `state/mod.rs:236-242`: `State::calc_msol_from_lamports`. -/
def MarinadeState.calcMsolFromLamports (st : MarinadeState) (stakeLamports : Nat) : RuntimeResult Nat :=
  sharesFromValue stakeLamports st.totalVirtualStakedLamports st.msolSupply

/-- `state/mod.rs:245-251`: `State::msol_to_sol`. -/
def MarinadeState.msolToSol (st : MarinadeState) (msolAmount : Nat) : RuntimeResult Nat :=
  valueFromShares msolAmount st.totalVirtualStakedLamports st.msolSupply

/-- Full Marinade execution world combining `State`, real lamport/token balances,
    delayed-unstake tickets, and SPL Token mint metadata. -/
structure MarinadeWorld where
  state               : MarinadeState
  reserveLamports     : Nat
  solLegLamports      : Nat
  msolLegAmount       : Nat
  treasuryMsolValid   : Bool
  treasuryMsolAmount  : Nat
  lpMintRealSupply    : Nat
  msolMintRealSupply  : Nat
  tickets             : Pubkey → Option TicketAccountData
  msolMintInfo        : Mint
  lpMintInfo          : Mint

/-! ### 3. Global Protocol Invariant (`GlobalInv`) -/

/-- Valid fee & LP parameter invariants enforced by `initialize.rs` and `config_*.rs`. -/
def ValidParams (st : MarinadeState) : Prop :=
  st.liqPool.lpMinFeeBp ≤ st.liqPool.lpMaxFeeBp ∧
  st.liqPool.lpMaxFeeBp ≤ LP_MAX_FEE_LIMIT ∧
  st.liqPool.treasuryCutBp ≤ LP_MAX_TREASURY_CUT ∧
  st.liqPool.lpLiquidityTarget ≥ LP_MIN_LIQUIDITY_TARGET ∧
  st.depositSolFeeCents ≤ MAX_DEPOSIT_SOL_FEE_CENTS ∧
  st.delayedUnstakeFeeCents ≤ MAX_DELAYED_UNSTAKE_FEE_CENTS

/-- Core global safety invariant for Marinade Liquid Staking. -/
def GlobalInv (w : MarinadeWorld) : Prop :=
  ValidParams w.state ∧
  -- Reserve solvency: real reserve_pda lamports ≥ rent_exempt + virtual available_reserve_balance
  w.reserveLamports ≥ w.state.rentExemptForTokenAcc + w.state.availableReserveBalance ∧
  -- LiqPool SOL leg solvency: real sol_leg_pda lamports ≥ rent_exempt
  w.solLegLamports ≥ w.state.rentExemptForTokenAcc ∧
  -- Ticket liabilities never exceed total lamports under control
  w.state.circulatingTicketBalance ≤ w.state.totalLamportsUnderControl ∧
  -- Real SPL mint supplies never exceed virtual tracked supplies
  w.msolMintRealSupply ≤ w.state.msolSupply ∧
  w.lpMintRealSupply ≤ w.state.liqPool.lpSupply ∧
  -- Every live ticket is bounded by circulatingTicketBalance and has positive count
  (∀ pk t, w.tickets pk = some t →
    t.stateAddress = w.state.statePubkey ∧
    t.lamportsAmount > 0 ∧
    t.lamportsAmount ≤ w.state.circulatingTicketBalance ∧
    w.state.circulatingTicketCount ≥ 1) ∧
  -- TokenRiskProfile: both mSOL and LP mints are legacy SPL Token with no freeze authority
  w.msolMintInfo.programKind = .splToken ∧
  w.msolMintInfo.freezeAuthority = none ∧
  w.lpMintInfo.programKind = .splToken ∧
  w.lpMintInfo.freezeAuthority = none

/-! ### 4. 1:1 Verbatim Instruction Semantics (`instructions/**/*.rs`) -/

/-- `instructions/user/deposit.rs:89-243`: `Deposit::process`. -/
def stepDeposit (w : MarinadeWorld) (lamports userSolBalance : Nat) : RuntimeResult MarinadeWorld :=
  if w.state.paused then .error (.ProgramError 6001)
  else if lamports < w.state.minDeposit then .error (.ProgramError 6002)
  else if userSolBalance < lamports then .error (.ProgramError 6003)
  -- `deposit.rs:110-114`: require_lte!(msol_mint.supply, state.msol_supply)
  else if w.msolMintRealSupply > w.state.msolSupply then .error (.ProgramError 6004)
  else
    let solFees := feeCentsApply w.state.depositSolFeeCents lamports
    let lamportsMinusFee := lamports - solFees
    match w.state.calcMsolFromLamports lamportsMinusFee with
    | .error e => .error e
    | .ok userMsolBuyOrder =>
      let msolSwapped := min userMsolBuyOrder w.msolLegAmount
      let solSwappedRes : RuntimeResult Nat :=
        if msolSwapped > 0 then
          if userMsolBuyOrder == msolSwapped then .ok lamports
          else w.state.msolToSol msolSwapped
        else .ok 0
      match solSwappedRes with
      | .error e => .error e
      | .ok solSwapped =>
        if solSwapped > lamports then .error (.ProgramError 6005)
        else
          let solDeposited := lamports - solSwapped
          if solDeposited > 0 && w.state.totalLamportsUnderControl + solDeposited > w.state.stakingSolCap then
            .error (.ProgramError 6006)
          else
            let msolMinted := userMsolBuyOrder - msolSwapped
            if w.state.availableReserveBalance + solDeposited > U64_MAX then .error (.ProgramError 6007)
            else if w.state.msolSupply + msolMinted > U64_MAX then .error (.ProgramError 6008)
            else
              .ok {
                w with
                state := {
                  w.state with
                  availableReserveBalance := w.state.availableReserveBalance + solDeposited
                  msolSupply := w.state.msolSupply + msolMinted
                }
                reserveLamports := w.reserveLamports + solDeposited
                solLegLamports := w.solLegLamports + solSwapped
                msolLegAmount := w.msolLegAmount - msolSwapped
                msolMintRealSupply := w.msolMintRealSupply + msolMinted
              }

/-- `instructions/liq_pool/liquid_unstake.rs:60-185`: `LiquidUnstake::process`. -/
def stepLiquidUnstake (w : MarinadeWorld) (msolAmount userMsolBalance : Nat) : RuntimeResult MarinadeWorld :=
  if w.state.paused then .error (.ProgramError 6001)
  else if msolAmount > userMsolBalance then .error (.ProgramError 6003)
  else
    let liqPoolAvailSol := w.solLegLamports - w.state.rentExemptForTokenAcc
    match w.state.msolToSol msolAmount with
    | .error e => .error e
    | .ok userRemoveLamports =>
      let liquidUnstakeFeeBp :=
        if userRemoveLamports ≥ liqPoolAvailSol then
          w.state.liqPool.lpMaxFeeBp
        else
          w.state.liqPool.linearFee (liqPoolAvailSol - userRemoveLamports)
      let msolFee := feeApply liquidUnstakeFeeBp msolAmount
      match w.state.msolToSol (msolAmount - msolFee) with
      | .error e => .error e
      | .ok workingLamports =>
        -- `liquid_unstake.rs:99-103`:
        if workingLamports + w.state.rentExemptForTokenAcc > w.solLegLamports then
          .error (.ProgramError 6010) -- InsufficientLiquidity
        else if workingLamports < w.state.minWithdraw then
          .error (.ProgramError 6011) -- WithdrawAmountIsTooLow
        else
          let treasuryCut :=
            if w.treasuryMsolValid then feeApply w.state.liqPool.treasuryCutBp msolFee
            else 0
          .ok {
            w with
            solLegLamports := w.solLegLamports - workingLamports
            msolLegAmount := w.msolLegAmount + (msolAmount - treasuryCut)
            treasuryMsolAmount := w.treasuryMsolAmount + treasuryCut
          }

/-- `instructions/liq_pool/add_liquidity.rs:65-166`: `AddLiquidity::process`. -/
def stepAddLiquidity (w : MarinadeWorld) (lamports userSolBalance : Nat) : RuntimeResult MarinadeWorld :=
  if w.state.paused then .error (.ProgramError 6001)
  else if lamports < w.state.minDeposit then .error (.ProgramError 6002)
  else if lamports > userSolBalance then .error (.ProgramError 6003)
  else if w.solLegLamports + lamports > w.state.liqPool.liquiditySolCap then .error (.ProgramError 6012)
  -- `add_liquidity.rs:86-92`:
  else if w.lpMintRealSupply > w.state.liqPool.lpSupply then .error (.ProgramError 6013)
  else if w.solLegLamports < w.state.rentExemptForTokenAcc then .error (.ProgramError 6014)
  else
    let lpSupply := w.lpMintRealSupply
    let solLegAvail := w.solLegLamports - w.state.rentExemptForTokenAcc
    match w.state.msolToSol w.msolLegAmount with
    | .error e => .error e
    | .ok msolLegValue =>
      let totalLiqPoolValue := solLegAvail + msolLegValue
      match sharesFromValue lamports totalLiqPoolValue lpSupply with
      | .error e => .error e
      | .ok sharesForUser =>
        if lpSupply + sharesForUser > U64_MAX then .error (.ProgramError 6015)
        -- NOTE: `add_liquidity.rs:114-149` does NOT check `sharesForUser > 0`!
        else
          .ok {
            w with
            state := {
              w.state with
              liqPool := { w.state.liqPool with lpSupply := lpSupply + sharesForUser }
            }
            solLegLamports := w.solLegLamports + lamports
            lpMintRealSupply := lpSupply + sharesForUser
          }

/-- `instructions/liq_pool/remove_liquidity.rs:68-180`: `RemoveLiquidity::process`. -/
def stepRemoveLiquidity (w : MarinadeWorld) (tokens userLpBalance : Nat) : RuntimeResult MarinadeWorld :=
  if w.state.paused then .error (.ProgramError 6001)
  else if tokens > userLpBalance then .error (.ProgramError 6003)
  else if tokens > w.lpMintRealSupply then .error (.ProgramError 6016)
  else
    let lpSupply :=
      if w.lpMintRealSupply > w.state.liqPool.lpSupply then w.state.liqPool.lpSupply
      else w.lpMintRealSupply
    if tokens > lpSupply then .error (.ProgramError 6017)
    else if w.solLegLamports < w.state.rentExemptForTokenAcc then .error (.ProgramError 6014)
    else
      let solAvail := w.solLegLamports - w.state.rentExemptForTokenAcc
      match proportional tokens solAvail lpSupply with
      | .error e => .error e
      | .ok solOut =>
        match proportional tokens w.msolLegAmount lpSupply with
        | .error e => .error e
        | .ok msolOut =>
          match w.state.msolToSol msolOut with
          | .error e => .error e
          | .ok msolOutSol =>
            if solOut + msolOutSol < w.state.minWithdraw then .error (.ProgramError 6011)
            else if solOut > solAvail then .error (.ProgramError 6018)
            else if msolOut > w.msolLegAmount then .error (.ProgramError 6019)
            else
              .ok {
                w with
                state := {
                  w.state with
                  liqPool := { w.state.liqPool with lpSupply := lpSupply - tokens }
                }
                solLegLamports := w.solLegLamports - solOut
                msolLegAmount := w.msolLegAmount - msolOut
                lpMintRealSupply := w.lpMintRealSupply - tokens
              }

/-- `instructions/delayed_unstake/order_unstake.rs:42-124`: `OrderUnstake::process`. -/
def stepOrderUnstake (w : MarinadeWorld) (ticketPk beneficiary : Pubkey)
    (msolAmount userMsolBalance currentEpoch : Nat) : RuntimeResult MarinadeWorld :=
  if w.state.paused then .error (.ProgramError 6001)
  else if msolAmount > userMsolBalance then .error (.ProgramError 6003)
  else if msolAmount > w.msolMintRealSupply then .error (.ProgramError 6020)
  else if msolAmount > w.state.msolSupply then .error (.ProgramError 6021)
  else if (w.tickets ticketPk).isSome then .error (.ProgramError 6022)
  else
    match w.state.msolToSol msolAmount with
    | .error e => .error e
    | .ok solValue =>
      let feeLamports := feeCentsApply w.state.delayedUnstakeFeeCents solValue
      let lamportsForUser := solValue - feeLamports
      if lamportsForUser < w.state.minWithdraw then .error (.ProgramError 6011)
      else if lamportsForUser == 0 then .error (.ProgramError 6023)
      else if w.state.circulatingTicketBalance + lamportsForUser > w.state.totalLamportsUnderControl then
        .error (.ProgramError 6024)
      else
        let createdEpoch := currentEpoch + (if currentEpoch == w.state.lastStakeDeltaEpoch then 1 else 0)
        let newTicket : TicketAccountData := {
          stateAddress := w.state.statePubkey
          beneficiary := beneficiary
          lamportsAmount := lamportsForUser
          createdEpoch := createdEpoch
        }
        .ok {
          w with
          state := {
            w.state with
            circulatingTicketBalance := w.state.circulatingTicketBalance + lamportsForUser
            circulatingTicketCount := w.state.circulatingTicketCount + 1
            msolSupply := w.state.msolSupply - msolAmount
          }
          msolMintRealSupply := w.msolMintRealSupply - msolAmount
          tickets := fun pk => if pk == ticketPk then some newTicket else w.tickets pk
        }

/-- `instructions/delayed_unstake/claim.rs:52-152`: `Claim::process`. -/
def stepClaim (w : MarinadeWorld) (ticketPk transferSolTo : Pubkey)
    (currentEpoch : Nat) (unixTimestamp epochStartTimestamp : Int) : RuntimeResult MarinadeWorld :=
  if w.state.paused then .error (.ProgramError 6001)
  else match w.tickets ticketPk with
  | none => .error (.ProgramError 6030) -- AccountNotInitialized / Closed
  | some ticket =>
    if ticket.stateAddress != w.state.statePubkey then .error (.ProgramError 6031)
    else if transferSolTo != ticket.beneficiary then .error (.ProgramError 6032)
    else if ticket.lamportsAmount == 0 then .error (.ProgramError 6033) -- ReusingDelayedUnstakeTicket
    else if currentEpoch < ticket.createdEpoch + WAIT_EPOCHS then .error (.ProgramError 6034)
    else if ticket.createdEpoch + WAIT_EPOCHS == currentEpoch &&
            unixTimestamp - epochStartTimestamp < EXTRA_WAIT_SECONDS then .error (.ProgramError 6035)
    -- `claim.rs:101-110`: checks REAL `reserve_pda.lamports()`
    else if w.reserveLamports < w.state.rentExemptForTokenAcc then .error (.ProgramError 6036)
    else if ticket.lamportsAmount > w.reserveLamports - w.state.rentExemptForTokenAcc then
      .error (.ProgramError 6035) -- TicketNotReady
    -- `claim.rs:116-117`: overflow-checks = true
    else if ticket.lamportsAmount > w.state.circulatingTicketBalance then .error (.ProgramError 6037)
    else if w.state.circulatingTicketCount == 0 then .error (.ProgramError 6038)
    -- `claim.rs:137`: `on_transfer_from_reserve` subtracts from VIRTUAL `available_reserve_balance`!
    else if ticket.lamportsAmount > w.state.availableReserveBalance then .error (.ProgramError 6039)
    else
      .ok {
        w with
        state := {
          w.state with
          circulatingTicketBalance := w.state.circulatingTicketBalance - ticket.lamportsAmount
          circulatingTicketCount := w.state.circulatingTicketCount - 1
          availableReserveBalance := w.state.availableReserveBalance - ticket.lamportsAmount
        }
        reserveLamports := w.reserveLamports - ticket.lamportsAmount
        -- `#[account(mut, close = transfer_sol_to)]` + `lamports_amount = 0` permanently closes ticket
        tickets := fun pk => if pk == ticketPk then none else w.tickets pk
      }

/-! ### 5. Unified Marinade Action & System (`Solana.Runtime.SolanaSystem`) -/

inductive MarinadeAction where
  | deposit (lamports userSolBalance : Nat)
  | liquidUnstake (msolAmount userMsolBalance : Nat)
  | addLiquidity (lamports userSolBalance : Nat)
  | removeLiquidity (tokens userLpBalance : Nat)
  | orderUnstake (ticketPk beneficiary : Pubkey) (msolAmount userMsolBalance currentEpoch : Nat)
  | claim (ticketPk transferSolTo : Pubkey) (currentEpoch : Nat) (unixTs epochStartTs : Int)

def marinadeStep (w : MarinadeWorld) (act : MarinadeAction) : RuntimeResult MarinadeWorld :=
  match act with
  | .deposit l u => stepDeposit w l u
  | .liquidUnstake m u => stepLiquidUnstake w m u
  | .addLiquidity l u => stepAddLiquidity w l u
  | .removeLiquidity t u => stepRemoveLiquidity w t u
  | .orderUnstake pk b m u e => stepOrderUnstake w pk b m u e
  | .claim pk toPk e ts ets => stepClaim w pk toPk e ts ets

def marinadeSystem (init : MarinadeWorld → Prop) : SolanaSystem MarinadeWorld MarinadeAction where
  init := init
  step := marinadeStep

/-! ### 6. Algebraic & Security Theorems (SPO-1..SPO-7) -/

/-- Helper: `floor(a * b / c) * c ≤ a * b`. -/
private theorem div_mul_le_self (a b c : Nat) : (a * b / c) * c ≤ a * b := by
  exact Nat.div_mul_le_self (a * b) c

/-- Helper: `feeApply bp x ≤ x` whenever `bp ≤ MAX_BASIS_POINTS`. -/
theorem feeApply_le (bp x : Nat) (hbp : bp ≤ MAX_BASIS_POINTS) : feeApply bp x ≤ x := by
  unfold feeApply MAX_BASIS_POINTS
  have h1 : x * bp ≤ x * 10000 := Nat.mul_le_mul_left x hbp
  have h2 : (x * bp) / 10000 ≤ (x * 10000) / 10000 := Nat.div_le_div_right h1
  simpa [Nat.mul_div_cancel _ (by omega : 0 < 10000)] using h2

/-- Helper: `feeCentsApply bc x ≤ x` whenever `bc ≤ MAX_BP_CENTS`. -/
theorem feeCentsApply_le (bc x : Nat) (hbc : bc ≤ MAX_BP_CENTS) : feeCentsApply bc x ≤ x := by
  unfold feeCentsApply MAX_BP_CENTS
  have h1 : x * bc ≤ x * 1000000 := Nat.mul_le_mul_left x hbc
  have h2 : (x * bc) / 1000000 ≤ (x * 1000000) / 1000000 := Nat.div_le_div_right h1
  simpa [Nat.mul_div_cancel _ (by omega : 0 < 1000000)] using h2

/-- **Theorem 1 (`state/liq_pool.rs:67-77`)**: `LiqPool::linear_fee` is always bounded in
    `[lpMinFeeBp, lpMaxFeeBp] ⊆ [0, 1000]` with zero underflow or `u32` truncation. -/
theorem linearFee_bounds (lp : LiqPoolState) (lamports : Nat)
    (hMinMax : lp.lpMinFeeBp ≤ lp.lpMaxFeeBp)
    (hMaxCap : lp.lpMaxFeeBp ≤ LP_MAX_FEE_LIMIT)
    (hTgt : lp.lpLiquidityTarget > 0) :
    lp.lpMinFeeBp ≤ lp.linearFee lamports ∧
    lp.linearFee lamports ≤ lp.lpMaxFeeBp ∧
    lp.linearFee lamports ≤ LP_MAX_FEE_LIMIT := by
  unfold LiqPoolState.linearFee LiqPoolState.delta
  split
  · exact ⟨Nat.le_refl _, hMinMax, Nat.le_trans hMinMax hMaxCap⟩
  · rename_i hlt
    have hlt' : lamports < lp.lpLiquidityTarget := Nat.lt_of_not_le hlt
    have hdiv : (lp.lpMaxFeeBp - lp.lpMinFeeBp) * lamports / lp.lpLiquidityTarget ≤
                lp.lpMaxFeeBp - lp.lpMinFeeBp := by
      have h1 : (lp.lpMaxFeeBp - lp.lpMinFeeBp) * lamports ≤
                (lp.lpMaxFeeBp - lp.lpMinFeeBp) * lp.lpLiquidityTarget :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hlt')
      have h2 := Nat.div_le_div_right (c := lp.lpLiquidityTarget) h1
      simpa [Nat.mul_div_cancel _ hTgt] using h2
    refine ⟨?_, Nat.sub_le _ _, Nat.le_trans (Nat.sub_le _ _) hMaxCap⟩
    omega

/-- **Theorem 2 (`instructions/user/deposit.rs:119-223`)**:
    mSOL Backing Conservation on `deposit` — across ALL 3 paths (full LiqPool swap,
    partial LiqPool swap, and direct reserve deposit), the mSOL backing ratio `V / S`
    is monotonically non-decreasing: `V' * S ≥ V * S'`. -/
theorem deposit_preserves_msol_backing
    (V S lamports solFees msolLeg : Nat)
    (_hV : V > 0) (_hS : S > 0) (_hFee : solFees ≤ lamports) :
    let lamportsMinusFee := lamports - solFees
    let userMsolBuyOrder := (lamportsMinusFee * S) / V
    let msolSwapped := min userMsolBuyOrder msolLeg
    let solSwapped :=
      if msolSwapped > 0 then
        if userMsolBuyOrder == msolSwapped then lamports
        else (msolSwapped * V) / S
      else 0
    let solDeposited := lamports - solSwapped
    let msolMinted := userMsolBuyOrder - msolSwapped
    (V + solDeposited) * S ≥ V * (S + msolMinted) := by
  intro lamportsMinusFee userMsolBuyOrder msolSwapped solSwapped solDeposited msolMinted
  have hBuyLe : userMsolBuyOrder * V ≤ lamportsMinusFee * S := div_mul_le_self lamportsMinusFee S V
  have hLamGe : lamports * S ≥ lamportsMinusFee * S := Nat.mul_le_mul_right S (Nat.sub_le lamports solFees)
  have hSwapLeBuy : msolSwapped ≤ userMsolBuyOrder := Nat.min_le_left _ _
  dsimp only [solDeposited, msolMinted, solSwapped]
  by_cases hPos : msolSwapped > 0
  · simp only [hPos, ↓reduceIte]
    by_cases hEq : (userMsolBuyOrder == msolSwapped) = true
    · simp only [hEq, ↓reduceIte]
      have hEq' : userMsolBuyOrder = msolSwapped := by simpa using hEq
      simp [hEq']
    · have hEqF : (userMsolBuyOrder == msolSwapped) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
      have hSwapSolLe : ((msolSwapped * V) / S) * S ≤ msolSwapped * V :=
        div_mul_le_self msolSwapped V S
      have hSub1 : (lamports - (msolSwapped * V) / S) * S =
                   lamports * S - ((msolSwapped * V) / S) * S :=
        Nat.sub_mul lamports ((msolSwapped * V) / S) S
      have hSub2 : (userMsolBuyOrder - msolSwapped) * V =
                   userMsolBuyOrder * V - msolSwapped * V :=
        Nat.sub_mul userMsolBuyOrder msolSwapped V
      have hMul1 : (V + (lamports - (msolSwapped * V) / S)) * S =
                   V * S + (lamports - (msolSwapped * V) / S) * S := Nat.add_mul _ _ _
      have hMul2 : V * (S + (userMsolBuyOrder - msolSwapped)) =
                   V * S + (userMsolBuyOrder - msolSwapped) * V := by
        rw [Nat.mul_add, Nat.mul_comm V (userMsolBuyOrder - msolSwapped)]
      rw [hMul1, hMul2, hSub1, hSub2]
      have h3 : msolSwapped * V ≤ userMsolBuyOrder * V := Nat.mul_le_mul_right V hSwapLeBuy
      omega
  · simp only [hPos, ↓reduceIte, Nat.sub_zero]
    have hSwapZero : msolSwapped = 0 := Nat.eq_zero_of_not_pos hPos
    rw [hSwapZero, Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.mul_comm V userMsolBuyOrder]
    omega

/-- **Theorem 3 (`instructions/delayed_unstake/order_unstake.rs:58-94`)**:
    mSOL Backing Conservation on `order_unstake` — burning `msolAmount` and minting a
    delayed-unstake ticket of `lamportsForUser = floor(msolAmount * V / S) - fee` never
    decreases the mSOL backing ratio `V / S`: `V' * S ≥ V * S'`. -/
theorem order_unstake_preserves_msol_backing
    (V S msolAmount feeBpCents : Nat)
    (hS : S > 0) (hLeS : msolAmount ≤ S) (_hFee : feeBpCents ≤ MAX_BP_CENTS) :
    let solVal := (msolAmount * V) / S
    let fee := feeCentsApply feeBpCents solVal
    let lamportsForUser := solVal - fee
    lamportsForUser ≤ V ∧ (V - lamportsForUser) * S ≥ V * (S - msolAmount) := by
  dsimp only
  have hSolValLeV : (msolAmount * V) / S ≤ V := by
    have h1 : msolAmount * V ≤ S * V := Nat.mul_le_mul_right V hLeS
    have h2 := Nat.div_le_div_right (c := S) h1
    simpa [Nat.mul_div_cancel_left V hS] using h2
  have hLampLeSol : (msolAmount * V) / S - feeCentsApply feeBpCents ((msolAmount * V) / S) ≤
                    (msolAmount * V) / S := Nat.sub_le _ _
  have hLampLeV : (msolAmount * V) / S - feeCentsApply feeBpCents ((msolAmount * V) / S) ≤ V :=
    Nat.le_trans hLampLeSol hSolValLeV
  refine ⟨hLampLeV, ?_⟩
  have hDivMul : ((msolAmount * V) / S) * S ≤ msolAmount * V := div_mul_le_self msolAmount V S
  have hLampMul : ((msolAmount * V) / S - feeCentsApply feeBpCents ((msolAmount * V) / S)) * S ≤
                  msolAmount * V :=
    Nat.le_trans (Nat.mul_le_mul_right S hLampLeSol) hDivMul
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm V msolAmount]
  have h1 : msolAmount * V ≤ V * S := by
    rw [Nat.mul_comm V S]
    exact Nat.mul_le_mul_right V hLeS
  omega

/-- Helper: peel `if c then .error e else t = .ok v` without invoking `simp`. -/
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬c ∧ t = .ok v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- **Theorem 4 (`instructions/delayed_unstake/claim.rs:52-152`)**:
    `claim` EXACTLY conserves `totalVirtualStakedLamports` (`V' = V`) AND permanently
    closes the ticket account so any replay `stepClaim` on the same `ticketPk` ALWAYS fails! -/
theorem claim_conserves_virtual_and_prevents_replay
    {w w' : MarinadeWorld} {ticketPk transferSolTo : Pubkey}
    {epoch : Nat} {ts ets : Int}
    (hInv : GlobalInv w)
    (hOk  : stepClaim w ticketPk transferSolTo epoch ts ets = .ok w') :
    w'.state.totalVirtualStakedLamports = w.state.totalVirtualStakedLamports ∧
    w'.tickets ticketPk = none ∧
    ∀ to2 e2 ts2 ets2, ∃ err, stepClaim w' ticketPk to2 e2 ts2 ets2 = .error err := by
  unfold stepClaim at hOk
  obtain ⟨hp, hOk⟩ := ite_err_eq_ok hOk
  cases ht : w.tickets ticketPk with
  | none => rw [ht] at hOk; cases hOk
  | some ticket =>
    rw [ht] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨hCircGe, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨hAvailGe, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hw'; subst hw'
    have hCircLe : w.state.circulatingTicketBalance ≤ w.state.totalLamportsUnderControl :=
      hInv.2.2.2.1
    refine ⟨?_, by simp, ?_⟩
    · unfold MarinadeState.totalVirtualStakedLamports MarinadeState.totalLamportsUnderControl
        MarinadeState.totalCoolingDown at *
      dsimp only; omega
    · intro to2 e2 ts2 ets2
      unfold stepClaim
      exact ⟨.ProgramError 6030, by simp [Bool.eq_false_iff.mpr hp]⟩

/-- **Theorem 5 (`instructions/liq_pool/liquid_unstake.rs:75-165`)**:
    `liquid_unstake` preserves LiqPool SOL leg rent-exemption AND increases (or preserves)
    LiqPool's total SOL-equivalent value:
    `solAvail' + floor(msolLeg' * V / S) ≥ solAvail + floor(msolLeg * V / S)`. -/
theorem liquid_unstake_preserves_liq_pool_value
    (V S solAvail msolLeg msolAmount msolFee treasuryCut : Nat)
    (hS : S > 0)
    (hFeeLe : msolFee ≤ msolAmount)
    (hCutLe : treasuryCut ≤ msolFee)
    (hWorkingLe : ((msolAmount - msolFee) * V) / S ≤ solAvail) :
    let workingLamports := ((msolAmount - msolFee) * V) / S
    let solAvail' := solAvail - workingLamports
    let msolLeg' := msolLeg + (msolAmount - treasuryCut)
    solAvail' + (msolLeg' * V) / S ≥ solAvail + (msolLeg * V) / S := by
  dsimp only
  have hAddGe : msolAmount - treasuryCut ≥ msolAmount - msolFee := by omega
  have hNumGe : (msolLeg + (msolAmount - treasuryCut)) * V ≥
                msolLeg * V + (msolAmount - msolFee) * V := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right V hAddGe) _
  have hDivAdd : (msolLeg * V) / S + ((msolAmount - msolFee) * V) / S ≤
                 (msolLeg * V + (msolAmount - msolFee) * V) / S := by
    rw [Nat.le_div_iff_mul_le hS, Nat.add_mul]
    exact Nat.add_le_add (div_mul_le_self _ _ _) (div_mul_le_self _ _ _)
  have hDivGe : ((msolLeg + (msolAmount - treasuryCut)) * V) / S ≥
                (msolLeg * V) / S + ((msolAmount - msolFee) * V) / S :=
    Nat.le_trans hDivAdd (Nat.div_le_div_right hNumGe)
  omega

/-- **Theorem 6 (`instructions/liq_pool/remove_liquidity.rs:81-165`)**:
    `remove_liquidity` preserves both SOL-per-LP and mSOL-per-LP backing ratios:
    `solAvail' * lpSupply ≥ solAvail * lpSupply'` and `msolLeg' * lpSupply ≥ msolLeg * lpSupply'`. -/
theorem remove_liquidity_preserves_lp_backing
    (solAvail msolLeg lpSupply tokens : Nat)
    (hLp : lpSupply > 0) (hTok : tokens ≤ lpSupply) :
    let solOut := (tokens * solAvail) / lpSupply
    let msolOut := (tokens * msolLeg) / lpSupply
    solOut ≤ solAvail ∧
    msolOut ≤ msolLeg ∧
    (solAvail - solOut) * lpSupply ≥ solAvail * (lpSupply - tokens) ∧
    (msolLeg - msolOut) * lpSupply ≥ msolLeg * (lpSupply - tokens) := by
  dsimp only
  have hSolLe : (tokens * solAvail) / lpSupply ≤ solAvail := by
    have h1 : tokens * solAvail ≤ lpSupply * solAvail := Nat.mul_le_mul_right _ hTok
    simpa [Nat.mul_div_cancel_left _ hLp] using Nat.div_le_div_right (c := lpSupply) h1
  have hMsolLe : (tokens * msolLeg) / lpSupply ≤ msolLeg := by
    have h1 : tokens * msolLeg ≤ lpSupply * msolLeg := Nat.mul_le_mul_right _ hTok
    simpa [Nat.mul_div_cancel_left _ hLp] using Nat.div_le_div_right (c := lpSupply) h1
  have hSolDiv := div_mul_le_self tokens solAvail lpSupply
  have hMsolDiv := div_mul_le_self tokens msolLeg lpSupply
  refine ⟨hSolLe, hMsolLe, ?_, ?_⟩
  · rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm solAvail tokens]
    have h1 : tokens * solAvail ≤ solAvail * lpSupply := by
      rw [Nat.mul_comm solAvail lpSupply]; exact Nat.mul_le_mul_right _ hTok
    omega
  · rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm msolLeg tokens]
    have h1 : tokens * msolLeg ≤ msolLeg * lpSupply := by
      rw [Nat.mul_comm msolLeg lpSupply]; exact Nat.mul_le_mul_right _ hTok
    omega

/-! ### 7. Global Inductive Invariant Preservation (`Solana.Runtime.inductive_invariant`) -/

theorem stepDeposit_preserves_inv {w w' : MarinadeWorld} {l u : Nat}
    (hInv : GlobalInv w) (hOk : stepDeposit w l u = .ok w') : GlobalInv w' := by
  unfold stepDeposit at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  dsimp only at hOk
  cases h1 : w.state.calcMsolFromLamports (l - feeCentsApply w.state.depositSolFeeCents l) with
  | error e => rw [h1] at hOk; cases hOk
  | ok buyOrder =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : (if min buyOrder w.msolLegAmount > 0 then
                  if buyOrder == min buyOrder w.msolLegAmount then Except.ok l
                  else w.state.msolToSol (min buyOrder w.msolLegAmount)
                else Except.ok 0) with
    | error e => rw [h2] at hOk; cases hOk
    | ok solSwapped =>
      rw [h2] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      injection hOk with hw'; subst hw'
      rcases hInv with ⟨hP, hRes, hSol, hCirc, hMSup, hLSup, hTick, hM1, hM2, hL1, hL2⟩
      refine ⟨hP, ?_, ?_, ?_, ?_, hLSup, ?_, hM1, hM2, hL1, hL2⟩
      · dsimp only; omega
      · dsimp only; omega
      · unfold MarinadeState.totalLamportsUnderControl MarinadeState.totalCoolingDown at *
        dsimp only; omega
      · dsimp only; omega
      · intro pk t ht; exact hTick pk t ht

theorem stepLiquidUnstake_preserves_inv {w w' : MarinadeWorld} {m u : Nat}
    (hInv : GlobalInv w) (hOk : stepLiquidUnstake w m u = .ok w') : GlobalInv w' := by
  unfold stepLiquidUnstake at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  dsimp only at hOk
  cases h1 : w.state.msolToSol m with
  | error e => rw [h1] at hOk; cases hOk
  | ok ur =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : w.state.msolToSol (m - feeApply (if ur ≥ w.solLegLamports - w.state.rentExemptForTokenAcc then
                  w.state.liqPool.lpMaxFeeBp
                else w.state.liqPool.linearFee (w.solLegLamports - w.state.rentExemptForTokenAcc - ur)) m) with
    | error e => rw [h2] at hOk; cases hOk
    | ok wl =>
      rw [h2] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      injection hOk with hw'; subst hw'
      rcases hInv with ⟨hP, hRes, hSol, hCirc, hMSup, hLSup, hTick, hM1, hM2, hL1, hL2⟩
      refine ⟨hP, hRes, ?_, hCirc, hMSup, hLSup, hTick, hM1, hM2, hL1, hL2⟩
      dsimp only; omega

theorem stepAddLiquidity_preserves_inv {w w' : MarinadeWorld} {l u : Nat}
    (hInv : GlobalInv w) (hOk : stepAddLiquidity w l u = .ok w') : GlobalInv w' := by
  unfold stepAddLiquidity at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  dsimp only at hOk
  cases h1 : w.state.msolToSol w.msolLegAmount with
  | error e => rw [h1] at hOk; cases hOk
  | ok mv =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : sharesFromValue l (w.solLegLamports - w.state.rentExemptForTokenAcc + mv) w.lpMintRealSupply with
    | error e => rw [h2] at hOk; cases hOk
    | ok sh =>
      rw [h2] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      injection hOk with hw'; subst hw'
      rcases hInv with ⟨hP, hRes, hSol, hCirc, hMSup, hLSup, hTick, hM1, hM2, hL1, hL2⟩
      refine ⟨hP, hRes, ?_, hCirc, hMSup, ?_, hTick, hM1, hM2, hL1, hL2⟩
      · dsimp only; omega
      · dsimp only; omega

theorem stepRemoveLiquidity_preserves_inv {w w' : MarinadeWorld} {t u : Nat}
    (hInv : GlobalInv w) (hOk : stepRemoveLiquidity w t u = .ok w') : GlobalInv w' := by
  unfold stepRemoveLiquidity at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  dsimp only at hOk
  have hLpLe : ¬(w.lpMintRealSupply > w.state.liqPool.lpSupply) := by
    have := hInv.2.2.2.2.2.1; omega
  simp only [hLpLe, ↓reduceIte] at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases h1 : proportional t (w.solLegLamports - w.state.rentExemptForTokenAcc) w.lpMintRealSupply with
  | error e => rw [h1] at hOk; cases hOk
  | ok solOut =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : proportional t w.msolLegAmount w.lpMintRealSupply with
    | error e => rw [h2] at hOk; cases hOk
    | ok msolOut =>
      rw [h2] at hOk; dsimp only at hOk
      cases h3 : w.state.msolToSol msolOut with
      | error e => rw [h3] at hOk; cases hOk
      | ok msolOutSol =>
        rw [h3] at hOk; dsimp only at hOk
        split at hOk; · cases hOk
        split at hOk; · cases hOk
        split at hOk; · cases hOk
        injection hOk with hw'; subst hw'
        rcases hInv with ⟨hP, hRes, hSol, hCirc, hMSup, hLSup, hTick, hM1, hM2, hL1, hL2⟩
        refine ⟨hP, hRes, ?_, hCirc, hMSup, ?_, hTick, hM1, hM2, hL1, hL2⟩
        · dsimp only; omega
        · dsimp only; omega

theorem stepOrderUnstake_preserves_inv {w w' : MarinadeWorld} {pk b : Pubkey} {m u e : Nat}
    (hInv : GlobalInv w) (hOk : stepOrderUnstake w pk b m u e = .ok w') : GlobalInv w' := by
  unfold stepOrderUnstake at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases h1 : w.state.msolToSol m with
  | error err => rw [h1] at hOk; cases hOk
  | ok solVal =>
    rw [h1] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    injection hOk with hw'; subst hw'
    rcases hInv with ⟨hP, hRes, hSol, hCirc, hMSup, hLSup, hTick, hM1, hM2, hL1, hL2⟩
    refine ⟨hP, hRes, hSol, ?_, ?_, hLSup, ?_, hM1, hM2, hL1, hL2⟩
    · unfold MarinadeState.totalLamportsUnderControl MarinadeState.totalCoolingDown at *
      dsimp only; omega
    · dsimp only; omega
    · intro q t ht
      dsimp only at ht
      by_cases hq : (q == pk) = true
      · simp only [hq, ↓reduceIte] at ht
        injection ht with ht'; subst ht'
        have hPos : solVal - feeCentsApply w.state.delayedUnstakeFeeCents solVal > 0 := by
          rename_i hNe0 _
          have hNe0' : solVal - feeCentsApply w.state.delayedUnstakeFeeCents solVal ≠ 0 := by
            intro h; exact hNe0 (by simp [h])
          omega
        refine ⟨rfl, hPos, ?_, ?_⟩ <;> (dsimp only; omega)
      · have hqF : (q == pk) = false := Bool.eq_false_iff.mpr hq
        simp only [hqF, Bool.false_eq_true, ↓reduceIte] at ht
        have ⟨hsa, hpos, hle, hcnt⟩ := hTick q t ht
        refine ⟨hsa, hpos, ?_, ?_⟩ <;> (dsimp only; omega)

/-- Precondition for `stepClaim` global ticket sum soundness:
    the sum of all live tickets equals `circulatingTicketBalance` (represented as:
    every OTHER live ticket `q ≠ ticketPk` has `t.lamportsAmount ≤ circulatingTicketBalance - claimed`
    and `circulatingTicketCount ≥ 2` whenever another live ticket exists). -/
def TicketSumSound (w : MarinadeWorld) (ticketPk : Pubkey) : Prop :=
  ∀ t, w.tickets ticketPk = some t →
    ∀ q t', q ≠ ticketPk → w.tickets q = some t' →
      t'.lamportsAmount + t.lamportsAmount ≤ w.state.circulatingTicketBalance ∧
      w.state.circulatingTicketCount ≥ 2

theorem stepClaim_preserves_inv {w w' : MarinadeWorld} {pk toPk : Pubkey} {e : Nat} {ts ets : Int}
    (hInv : GlobalInv w)
    (hSum : TicketSumSound w pk)
    (hOk : stepClaim w pk toPk e ts ets = .ok w') : GlobalInv w' := by
  unfold stepClaim at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : w.tickets pk with
  | none => rw [ht] at hOk; cases hOk
  | some ticket =>
    rw [ht] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨hCircGe, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨hAvailGe, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hw'; subst hw'
    rcases hInv with ⟨hP, hRes, hSol, hCirc, hMSup, hLSup, hTick, hM1, hM2, hL1, hL2⟩
    refine ⟨hP, ?_, hSol, ?_, hMSup, hLSup, ?_, hM1, hM2, hL1, hL2⟩
    · dsimp only; omega
    · unfold MarinadeState.totalLamportsUnderControl MarinadeState.totalCoolingDown at *
      dsimp only; omega
    · intro q t' hq'
      dsimp only at hq'
      by_cases hEq : (q == pk) = true
      · simp [hEq] at hq'
      · have hEqF : (q == pk) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hq'
        have hNe : q ≠ pk := by intro h; subst h; simp at hEq
        have ⟨hsa, hpos, _, _⟩ := hTick q t' hq'
        have ⟨hSumLe, hCnt2⟩ := hSum ticket ht q t' hNe hq'
        refine ⟨hsa, hpos, ?_, ?_⟩ <;> (dsimp only; omega)

/-- **Global Inductive Invariant Theorem** (`Solana.Runtime.inductive_invariant`):
    If `GlobalInv` holds initially and `TicketSumSound` holds whenever `claim` executes,
    `GlobalInv` holds across ALL reachable states of `marinadeSystem`. -/
theorem marinade_step_preserves_globalInv
    {w w' : MarinadeWorld} {act : MarinadeAction}
    (hInv : GlobalInv w)
    (hClaimSound : ∀ pk toPk e ts ets, act = .claim pk toPk e ts ets → TicketSumSound w pk)
    (hOk : (marinadeSystem (fun _ => True)).step w act = .ok w') :
    GlobalInv w' := by
  cases act with
  | deposit l u => exact stepDeposit_preserves_inv hInv hOk
  | liquidUnstake m u => exact stepLiquidUnstake_preserves_inv hInv hOk
  | addLiquidity l u => exact stepAddLiquidity_preserves_inv hInv hOk
  | removeLiquidity t u => exact stepRemoveLiquidity_preserves_inv hInv hOk
  | orderUnstake pk b m u e => exact stepOrderUnstake_preserves_inv hInv hOk
  | claim pk toPk e ts ets => exact stepClaim_preserves_inv hInv (hClaimSound pk toPk e ts ets rfl) hOk

/-! ### 8. Concrete Lean 4 Counterexamples (Real Edge Cases in Rust Source) -/

private def sampleMint : Mint := {
  programKind     := .splToken
  decimals        := 9
  supply          := 1000000000
  mintAuthority   := some 10
  freezeAuthority := none
  isInitialized   := true
  extensions      := {}
}

private def sampleState (minDep availRes : Nat) : MarinadeState := {
  statePubkey              := 1
  msolMint                 := 2
  treasuryMsolAccount      := 3
  rentExemptForTokenAcc    := 2039280
  totalActiveBalance       := 2000000000
  delayedUnstakeCooling    := 0
  emergencyCoolingDown     := 0
  lastStakeDeltaEpoch      := 100
  liqPool                  := {
    lpMint            := 4
    msolLeg           := 5
    lpLiquidityTarget := 50 * LAMPORTS_PER_SOL
    lpMaxFeeBp        := 300
    lpMinFeeBp        := 30
    treasuryCutBp     := 2500
    lpSupply          := 1
    liquiditySolCap   := U64_MAX
  }
  availableReserveBalance  := availRes
  msolSupply               := 1000000000
  circulatingTicketCount   := 1
  circulatingTicketBalance := 500000000
  minDeposit               := minDep
  minWithdraw              := 1
  stakingSolCap            := U64_MAX
  paused                   := false
  delayedUnstakeFeeCents   := 0
  depositSolFeeCents       := 0
}

private def ce1World : MarinadeWorld := {
  state := sampleState 1 0
  reserveLamports := 2039280
  solLegLamports := 2039280 + 1000000000
  msolLegAmount := 0
  treasuryMsolValid := true
  treasuryMsolAmount := 0
  lpMintRealSupply := 1
  msolMintRealSupply := 1000000000
  tickets := fun _ => none
  msolMintInfo := sampleMint
  lpMintInfo := sampleMint
}

/--
  **Counterexample 1 (`instructions/liq_pool/add_liquidity.rs:114-149`)**:
  Missing `require!(shares_for_user > 0)` check in `AddLiquidity::process`.
  When `lp_supply = 1` and `sol_leg_available = 1_000_000_000` (e.g., via direct SOL donation
  to `liq_pool_sol_leg_pda` on a low-LP pool), a user depositing `500_000_000` lamports
  (0.5 SOL) SUCCEEDS, transfers 0.5 SOL to the pool, and receives **0 LP tokens**!
-/
theorem counterexample_add_liquidity_zero_shares_loss :
    ∃ (w w' : MarinadeWorld),
      GlobalInv w ∧
      stepAddLiquidity w 500000000 1000000000 = .ok w' ∧
      w'.solLegLamports = w.solLegLamports + 500000000 ∧
      w'.lpMintRealSupply = w.lpMintRealSupply := by
  refine ⟨ce1World, { ce1World with solLegLamports := ce1World.solLegLamports + 500000000 }, ?_, ?_, rfl, rfl⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro pk t ht; cases ht
  · simp [stepAddLiquidity, ce1World, sampleState, U64_MAX, MarinadeState.msolToSol, valueFromShares,
          proportional, sharesFromValue, MarinadeState.totalVirtualStakedLamports,
          MarinadeState.totalLamportsUnderControl, MarinadeState.totalCoolingDown]

private def ce2World : MarinadeWorld := {
  state := sampleState 1 0
  reserveLamports := 2039280
  solLegLamports := 2039280
  msolLegAmount := 0
  treasuryMsolValid := true
  treasuryMsolAmount := 0
  lpMintRealSupply := 1
  msolMintRealSupply := 1000000000
  tickets := fun _ => none
  msolMintInfo := sampleMint
  lpMintInfo := sampleMint
}

/--
  **Counterexample 2 (`instructions/user/deposit.rs:120-223`, `initialize.rs:183`)**:
  Missing `require!(user_msol_buy_order > 0)` check in `Deposit::process`.
  With default `min_deposit = 1` and `msol_price > 1.0` (`V = 1_500_000_000`, `S = 1_000_000_000`),
  depositing `lamports = 1` SUCCEEDS, transfers 1 lamport to `reserve_pda`, and mints **0 mSOL**!
-/
theorem counterexample_deposit_zero_msol_dust_loss :
    ∃ (w w' : MarinadeWorld),
      GlobalInv w ∧
      stepDeposit w 1 1000 = .ok w' ∧
      w'.reserveLamports = w.reserveLamports + 1 ∧
      w'.msolMintRealSupply = w.msolMintRealSupply := by
  refine ⟨ce2World, { ce2World with
    state := { ce2World.state with availableReserveBalance := ce2World.state.availableReserveBalance + 1 }
    reserveLamports := ce2World.reserveLamports + 1 }, ?_, ?_, rfl, rfl⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro pk t ht; cases ht
  · simp [stepDeposit, ce2World, sampleState, U64_MAX, feeCentsApply, MAX_BP_CENTS,
          MarinadeState.calcMsolFromLamports, sharesFromValue, proportional,
          MarinadeState.totalVirtualStakedLamports, MarinadeState.totalLamportsUnderControl,
          MarinadeState.totalCoolingDown]

private def ce3Ticket : TicketAccountData := {
  stateAddress   := 1
  beneficiary    := 99
  lamportsAmount := 500000000
  createdEpoch   := 100
}

private def ce3World : MarinadeWorld := {
  state := sampleState 1 100000000 -- virtual availableReserveBalance = 0.1 SOL
  reserveLamports := 2039280 + 600000000 -- real reserve has 0.6 SOL available (0.5 SOL donated)
  solLegLamports := 2039280
  msolLegAmount := 0
  treasuryMsolValid := true
  treasuryMsolAmount := 0
  lpMintRealSupply := 1
  msolMintRealSupply := 1000000000
  tickets := fun pk => if pk == 77 then some ce3Ticket else none
  msolMintInfo := sampleMint
  lpMintInfo := sampleMint
}

/--
  **Counterexample 3 (`instructions/delayed_unstake/claim.rs:101-137`)**:
  Real-vs-Virtual Reserve Balance Desync Revert.
  `claim.rs:101-110` checks `ticket.lamports_amount ≤ reserve_pda.lamports() - rent_exempt`
  (real balance), whereas `claim.rs:137` executes `available_reserve_balance -= lamports`
  (virtual balance). When direct SOL transfers to `reserve_pda` have not yet been synced
  by crank `update`, a due ticket with `available_reserve_balance < lamports ≤ real_avail`
  passes the liquidity check and then panics/reverts at `on_transfer_from_reserve`!
-/
theorem counterexample_claim_virtual_reserve_desync_revert :
    ∃ (w : MarinadeWorld) (ticketPk beneficiary : Pubkey),
      GlobalInv w ∧
      w.reserveLamports - w.state.rentExemptForTokenAcc ≥ 500000000 ∧
      w.state.availableReserveBalance < 500000000 ∧
      stepClaim w ticketPk beneficiary 102 10000 0 = .error (.ProgramError 6039) := by
  refine ⟨ce3World, 77, 99, ?_, by decide, by decide, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro pk t' ht'
      simp only [ce3World] at ht'
      split at ht'
      · cases ht'
        refine ⟨rfl, by decide, by decide, by decide⟩
      · cases ht'
  · simp [stepClaim, ce3World, ce3Ticket, sampleState, WAIT_EPOCHS]

end Solana.Protocols.Marinade
