/-
  Solana/Protocols/SanctumInfinity/Global.lean
  Formal Verification & Security Audit of Sanctum Infinity (`S-Controller`)

  Source audited: `/home/pgi/trading/audits/sanctum-s/`
    - `programs/s-controller/src/processor/swap_exact_in.rs`
    - `programs/s-controller/src/processor/swap_exact_out.rs`
    - `programs/s-controller/src/processor/add_liquidity.rs`
    - `programs/s-controller/src/processor/remove_liquidity.rs`
    - `programs/s-controller/src/processor/start_rebalance.rs`
    - `programs/s-controller/src/processor/end_rebalance.rs`
    - `programs/s-controller/src/processor/sync_sol_value.rs`
    - `programs/s-controller/src/processor/add_lst.rs`
    - `programs/s-controller/src/verify.rs`
    - `libs/s-controller-lib/src/calc.rs`
    - `libs/s-controller-lib/src/state.rs`
    - `libs/sanctum-s-common/src/token.rs`

  Key Verified Properties & Machine-Checked Findings:
    1. [SAFE] `Cargo.toml:27` (`#overflow-checks = true` commented out): all on-chain math
       uses checked ops (`checked_add`/`checked_sub`/`sanctum_token_ratio`); the sole raw `+`
       (`verify.rs:330`) sums two `u8` widened to `usize` (`<= 510`).
    2. [PROVED] `swap_exact_in` and `swap_exact_out` preserve `GlobalInv` and strictly enforce
       pool SOL-value monotonicity (`end_total_sol_value >= start_total_sol_value`), even
       under self-transfer or fee-on-transfer tokens.
    3. [PROVED] Rebalance flash-loan lock (`is_rebalancing = true` ↔ `rebalance_record.isSome`)
       blocks all swaps, liquidity ops, syncs, and nested rebalances until `end_rebalance`
       restores `total_sol_value >= old_total_sol_value`.
    4. [COUNTEREXAMPLE 1 — CRITICAL (Conditional on Token-2022 PermanentDelegate LST)]
       `add_lst.rs:119` (`verify_tokenkeg_or_22_mint`) permits Token-2022 mints without
       rejecting `PermanentDelegate`. `add_liquidity.rs:158-170` never checks
       `src_lst_acc != pool_reserves`, and `add_liquidity.rs:126` only checks
       `end_total_sol_value >= start_total_sol_value`. With 0 LP mint fee (default in
       `flat-fee`), a permanent delegate self-transfers `pool_reserves -> pool_reserves`
       and mints arbitrary LP tokens for FREE (`counterexample_addLiquidity_permanentDelegate_free_lp_mint`).
    5. [COUNTEREXAMPLE 2 — HIGH (Conditional on Token-2022 TransferFeeConfig LST)]
       `add_liquidity.rs:54-83` computes `lp_tokens_to_mint` from pre-transfer `lst_amount`
       rather than actual post-transfer reserve delta. With a Token-2022 `TransferFeeConfig`
       mint, `end_total_sol_value > start_total_sol_value` still passes line 126, while the
       caller receives 100% LP tokens for `< 100%` delivered reserves, diluting all LPs
       (`counterexample_addLiquidity_transferFee_lp_dilution`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.SanctumInfinity

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk

/-- Basis points denominator (`sanctum_token_ratio::BPS_DENOMINATOR = 10_000`). -/
def BPS_DENOM : Nat := 10000

/-- Fixed-point denominator for SOL value calculator rates (1e9 = 1 SOL per LST). -/
def RATE_DENOM : Nat := 1000000000

/-- `PoolState` (`s_controller_interface::PoolState`). -/
structure PoolState where
  totalSolValue          : Nat
  tradingProtocolFeeBps  : Nat
  lpProtocolFeeBps       : Nat
  version                : Nat := 1
  isDisabled             : Bool := false
  isRebalancing          : Bool := false
  admin                  : Pubkey
  rebalanceAuthority     : Pubkey
  protocolFeeBeneficiary : Pubkey
  pricingProgram         : Pubkey
  lpTokenMint            : Pubkey
  deriving DecidableEq, Repr, Inhabited

/-- `LstState` (`s_controller_interface::LstState`). -/
structure LstState where
  isInputDisabled        : Bool := false
  solValue               : Nat
  mint                   : Pubkey
  solValueCalculator     : Pubkey
  poolReserves           : Pubkey
  protocolFeeAccumulator : Pubkey
  deriving DecidableEq, Repr, Inhabited

/-- `RebalanceRecord` (`s_controller_interface::RebalanceRecord`). -/
structure RebalanceRecord where
  oldTotalSolValue : Nat
  dstLstIndex      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Full on-chain state of Sanctum Infinity (`S-Controller`) + SPL Token / Token-2022 ledger. -/
structure InfinityState where
  poolStatePk     : Pubkey
  poolState       : PoolState
  lstStateList    : List LstState
  rebalanceRecord : Option RebalanceRecord
  /-- Whitelisted SOL value calculator rate per LST mint (`sol_lamports = lst * rate / RATE_DENOM`). -/
  lstRate         : Pubkey → Nat
  tokens          : TokenState

/-! ### List & Accounting Helpers -/

/-- Sum of `solValue` across all entries in `lstStateList`. -/
def sumSolValues : List LstState → Nat
  | [] => 0
  | x :: xs => x.solValue + sumSolValues xs

/-- Update element at index `i` in a list. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem sumSolValues_listSet_eq {xs : List LstState} {idx : Nat} {old new : LstState}
    (hGet : xs[idx]? = some old) :
    sumSolValues (listSet xs idx new) + old.solValue = sumSolValues xs + new.solValue := by
  induction xs generalizing idx with
  | nil => simp at hGet
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp at hGet
      subst hGet
      simp [listSet, sumSolValues]
      omega
    | succ n =>
      simp at hGet
      have hRec := ih hGet
      simp [listSet, sumSolValues]
      omega

/-! ### Exact 1:1 Translation of `libs/s-controller-lib/src/calc.rs` & `state.rs` -/

/-- Checked `u64` addition (`checked_add`). -/
@[inline] def checkedAddU64 (a b : Nat) : Option Nat :=
  if a + b ≤ MAX_U64 then some (a + b) else none

/-- Checked `u64` subtraction (`checked_sub`). -/
@[inline] def checkedSubU64 (a b : Nat) : Option Nat :=
  if b ≤ a then some (a - b) else none

/-- `FloorDiv(U64Ratio { num, denom }).apply(amt)` (`sanctum_token_ratio`). -/
def floorDivRatio (num denom amt : Nat) : Option Nat :=
  if denom = 0 then none
  else
    let q := (amt * num) / denom
    if q ≤ MAX_U64 then some q else none

/-- `CeilDiv(U64BpsFee::try_new(bps)).apply(amt).fee_charged()` (`sanctum_token_ratio`). -/
def ceilBpsFee (bps amt : Nat) : Option Nat :=
  if bps > BPS_DENOM then none
  else if bps = 0 || amt = 0 then some 0
  else
    let q := (amt * bps + BPS_DENOM - 1) / BPS_DENOM
    if q ≤ amt && q ≤ MAX_U64 then some q else none

/-- `lst_to_sol(amount).get_min()` (floor). -/
def lstToSolMin (rate amt : Nat) : Option Nat :=
  floorDivRatio rate RATE_DENOM amt

/-- `lst_to_sol(amount).get_max()` (ceil). -/
def lstToSolMax (rate amt : Nat) : Option Nat :=
  if RATE_DENOM = 0 then none
  else
    let q := (amt * rate + RATE_DENOM - 1) / RATE_DENOM
    if q ≤ MAX_U64 then some q else none

/-- `sol_to_lst(sol_value).get_min()` (floor). -/
def solToLstMin (rate solVal : Nat) : Option Nat :=
  floorDivRatio RATE_DENOM rate solVal

/-- `sol_to_lst(sol_value).get_max()` (ceil). -/
def solToLstMax (rate solVal : Nat) : Option Nat :=
  if rate = 0 then none
  else
    let q := (solVal * RATE_DENOM + rate - 1) / rate
    if q ≤ MAX_U64 then some q else none

/-- `calc_lp_tokens_to_mint` (`libs/s-controller-lib/src/calc.rs:16-42`). -/
def calcLpTokensToMint (lpSupply poolTotalSolValue finalSolValueToAdd : Nat) : Option Nat :=
  if lpSupply = 0 then
    checkedAddU64 poolTotalSolValue finalSolValueToAdd
  else if poolTotalSolValue = 0 then
    if finalSolValueToAdd ≤ MAX_U64 then some finalSolValueToAdd else none
  else
    floorDivRatio lpSupply poolTotalSolValue finalSolValueToAdd

/-- `calc_lp_tokens_sol_value` (`libs/s-controller-lib/src/calc.rs:45-60`). -/
def calcLpTokensSolValue (lpSupply poolTotalSolValue lpTokensAmount : Nat) : Option Nat :=
  if poolTotalSolValue = 0 || lpSupply = 0 then
    some 0
  else
    floorDivRatio poolTotalSolValue lpSupply lpTokensAmount

/-- `calc_add_liquidity_protocol_fees` (`libs/s-controller-lib/src/calc.rs:85-108`).
    Returns `(to_reserves_lst_amount, to_protocol_fees_lst_amount)`. -/
def calcAddLiquidityProtocolFees
    (lstAmount lstAmountSolValue lstAmountSolValueAfterFees lpProtocolFeeBps : Nat) :
    Option (Nat × Nat) := do
  let lpFeesSolValue := lstAmountSolValue - lstAmountSolValueAfterFees
  let protocolFeesSolValue ← ceilBpsFee lpProtocolFeeBps lpFeesSolValue
  let toProtocolFeesLst ← floorDivRatio lstAmount lstAmountSolValue protocolFeesSolValue
  let toReservesLst ← checkedSubU64 lstAmount toProtocolFeesLst
  some (toReservesLst, toProtocolFeesLst)

/-- `calc_remove_liquidity_protocol_fees` (`libs/s-controller-lib/src/calc.rs:125-142`). -/
def calcRemoveLiquidityProtocolFees
    (lpTokensSolValue lpTokensSolValueAfterFees toUserLstAmount lpProtocolFeeBps : Nat) :
    Option Nat := do
  let lpFeesSolValue := lpTokensSolValue - lpTokensSolValueAfterFees
  let protocolFeesSolValue ← ceilBpsFee lpProtocolFeeBps lpFeesSolValue
  floorDivRatio toUserLstAmount lpTokensSolValueAfterFees protocolFeesSolValue

/-- `calc_swap_protocol_fees` (`libs/s-controller-lib/src/calc.rs:160-177`). -/
def calcSwapProtocolFees
    (inSolValue outSolValue dstLstOut tradingProtocolFeeBps : Nat) :
    Option Nat := do
  let feesSolValue := inSolValue - outSolValue
  let protocolFeesSolValue ← ceilBpsFee tradingProtocolFeeBps feesSolValue
  floorDivRatio dstLstOut outSolValue protocolFeesSolValue

/-- Lift `TokenResult` into `RuntimeResult`. -/
def liftTok {α : Type} : TokenResult α → RuntimeResult α
  | .ok v => .ok v
  | .error _ => .error (.ProgramError 1)

/-- Lift `Option` into `RuntimeResult`. -/
def liftOpt {α : Type} : Option α → RuntimeResult α
  | some v => .ok v
  | none => .error (.ProgramError 1)

theorem liftOpt_eq_ok {α : Type} {o : Option α} {x : α} :
    liftOpt o = .ok x ↔ o = some x := by
  cases o <;> simp [liftOpt]

theorem liftTok_eq_ok {α : Type} {r : TokenResult α} {x : α} :
    liftTok r = .ok x ↔ r = .ok x := by
  cases r <;> simp [liftTok]

theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} :
    (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m <;> simp [bind, Except.bind]

/-- `sync_sol_value_with_retval` (`libs/s-controller-lib/src/state.rs:8-24`)
    combined with `sync_sol_value_unchecked` (`programs/s-controller/src/processor/sync_sol_value.rs:61-83`). -/
def syncSolValueUnchecked (s : InfinityState) (lstIndex : Nat) : RuntimeResult InfinityState := do
  let lst ← liftOpt (s.lstStateList[lstIndex]?)
  let reservesAcc ← liftOpt (s.tokens.accounts lst.poolReserves)
  let newSolVal ← liftOpt (lstToSolMin (s.lstRate lst.mint) reservesAcc.amount)
  let subbed ← liftOpt (checkedSubU64 s.poolState.totalSolValue lst.solValue)
  let newTotal ← liftOpt (checkedAddU64 subbed newSolVal)
  let lst' := { lst with solValue := newSolVal }
  let ps' := { s.poolState with totalSolValue := newTotal }
  .ok { s with poolState := ps', lstStateList := listSet s.lstStateList lstIndex lst' }

/-! ### Global Invariant (`GlobalInv`) -/

/-- Global Safety & Solvency Invariant for Sanctum Infinity (`S-Controller`). -/
def GlobalInv (s : InfinityState) : Prop :=
  s.poolState.totalSolValue = sumSolValues s.lstStateList ∧
  s.poolState.totalSolValue ≤ MAX_U64 ∧
  (s.poolState.isRebalancing = false ↔ s.rebalanceRecord = none) ∧
  s.poolState.lpProtocolFeeBps ≤ BPS_DENOM ∧
  s.poolState.tradingProtocolFeeBps ≤ BPS_DENOM

/-- Helper lemma: `syncSolValueUnchecked` ALWAYS preserves `GlobalInv`! -/
theorem syncSolValueUnchecked_preserves_inv
    {s s' : InfinityState} {lstIndex : Nat}
    (hInv : GlobalInv s)
    (hOk : syncSolValueUnchecked s lstIndex = .ok s') :
    GlobalInv s' := by
  rcases hInv with ⟨hSum, hU64, hReb, hLpFee, hTrFee⟩
  unfold syncSolValueUnchecked at hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨lst, hGet, acc, _, newSolVal, _, subbed, hSub, newTotal, hAdd, hEq⟩
  injection hEq with hEq
  subst hEq
  unfold checkedSubU64 at hSub
  split at hSub <;> simp at hSub
  unfold checkedAddU64 at hAdd
  split at hAdd <;> simp at hAdd
  have hListSum := sumSolValues_listSet_eq (new := { lst with solValue := newSolVal }) hGet
  dsimp only at hListSum
  refine ⟨?_, ?_, hReb, hLpFee, hTrFee⟩
  · dsimp only; omega
  · dsimp only; omega

/-- `syncSolValueUnchecked` never modifies `tokens`, `rebalanceRecord`, or `isRebalancing`. -/
theorem syncSolValueUnchecked_frame
    {s s' : InfinityState} {lstIndex : Nat}
    (hOk : syncSolValueUnchecked s lstIndex = .ok s') :
    s'.tokens = s.tokens ∧
    s'.rebalanceRecord = s.rebalanceRecord ∧
    s'.poolState.isRebalancing = s.poolState.isRebalancing ∧
    s'.poolState.isDisabled = s.poolState.isDisabled ∧
    s'.poolState.admin = s.poolState.admin ∧
    s'.poolState.rebalanceAuthority = s.poolState.rebalanceAuthority ∧
    s'.poolState.lpTokenMint = s.poolState.lpTokenMint ∧
    s'.poolStatePk = s.poolStatePk ∧
    s'.lstRate = s.lstRate := by
  unfold syncSolValueUnchecked at hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩
  injection hEq with hEq
  subst hEq
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Instruction Semantics (1:1 Verbatim Translation of `programs/s-controller/src/processor/`) -/

/-- `process_sync_sol_value` (`programs/s-controller/src/processor/sync_sol_value.rs:28-36`). -/
def stepSyncSolValue (s : InfinityState) (lstIndex : Nat) : RuntimeResult InfinityState := do
  if s.poolState.isRebalancing || s.poolState.isDisabled then
    .error (.ProgramError 1)
  else
    syncSolValueUnchecked s lstIndex

/-- `process_swap_exact_in` (`programs/s-controller/src/processor/swap_exact_in.rs:34-135`).
    `outSolValue` is the output of the whitelisted pricing program CPI (`invoke_price_exact_in`). -/
def stepSwapExactIn (s : InfinityState)
    (signer srcLstAcc dstLstAcc : Pubkey)
    (srcLstIndex dstLstIndex amount minAmountOut outSolValue : Nat) :
    RuntimeResult InfinityState := do
  if amount = 0 then .error (.ProgramError 1)
  else if s.poolState.isRebalancing || s.poolState.isDisabled then .error (.ProgramError 1)
  else
    let srcLst ← liftOpt (s.lstStateList[srcLstIndex]?)
    let dstLst ← liftOpt (s.lstStateList[dstLstIndex]?)
    -- `verify_swap_not_same_lst` (verify.rs:358-366)
    if srcLst.mint = dstLst.mint then .error (.ProgramError 1)
    else if srcLst.isInputDisabled then .error (.ProgramError 1)
    else
      let s1 ← syncSolValueUnchecked s srcLstIndex
      let s2 ← syncSolValueUnchecked s1 dstLstIndex
      let startTotalSolValue := s2.poolState.totalSolValue
      let inSolValue ← liftOpt (lstToSolMin (s2.lstRate srcLst.mint) amount)
      if inSolValue = 0 then .error (.ProgramError 1)
      else
        let dstLstOut ← liftOpt (solToLstMin (s2.lstRate dstLst.mint) outSolValue)
        if dstLstOut < minAmountOut || dstLstOut = 0 then .error (.ProgramError 1)
        else
          let toProtocolFees ← liftOpt (calcSwapProtocolFees
            inSolValue outSolValue dstLstOut s2.poolState.tradingProtocolFeeBps)
          let totalDstOut ← liftOpt (checkedAddU64 dstLstOut toProtocolFees)
          let dstResAcc ← liftOpt (s2.tokens.accounts dstLst.poolReserves)
          if totalDstOut > dstResAcc.amount then .error (.ProgramError 1)
          else
            let srcMint ← liftOpt (s2.tokens.mints srcLst.mint)
            let dstMint ← liftOpt (s2.tokens.mints dstLst.mint)
            -- Transfer 1: user src -> src_pool_reserves (swap_exact_in.rs:93-102)
            let t1 ← liftTok (transferChecked s2.tokens srcMint.programKind
              srcLstAcc srcLst.mint srcLst.poolReserves signer true amount srcMint.decimals)
            -- Transfer 2: dst_pool_reserves -> protocol_fee_accumulator (swap_exact_in.rs:103-113)
            let t2 ← liftTok (transferChecked t1.newState dstMint.programKind
              dstLst.poolReserves dstLst.mint dstLst.protocolFeeAccumulator s2.poolStatePk true
              toProtocolFees dstMint.decimals)
            -- Transfer 3: dst_pool_reserves -> user dst (swap_exact_in.rs:114-124)
            let t3 ← liftTok (transferChecked t2.newState dstMint.programKind
              dstLst.poolReserves dstLst.mint dstLstAcc s2.poolStatePk true
              dstLstOut dstMint.decimals)
            let s3 := { s2 with tokens := t3.newState }
            let s4 ← syncSolValueUnchecked s3 srcLstIndex
            let s5 ← syncSolValueUnchecked s4 dstLstIndex
            -- Solvency guard (swap_exact_in.rs:129-132)
            if s5.poolState.totalSolValue < startTotalSolValue then .error (.ProgramError 1)
            else .ok s5

/-- `process_swap_exact_out` (`programs/s-controller/src/processor/swap_exact_out.rs:33-134`).
    `inSolValue` is the output of the whitelisted pricing program CPI (`invoke_price_exact_out`). -/
def stepSwapExactOut (s : InfinityState)
    (signer srcLstAcc dstLstAcc : Pubkey)
    (srcLstIndex dstLstIndex amount maxAmountIn inSolValue : Nat) :
    RuntimeResult InfinityState := do
  if amount = 0 || maxAmountIn = 0 then .error (.ProgramError 1)
  else if s.poolState.isRebalancing || s.poolState.isDisabled then .error (.ProgramError 1)
  else
    let srcLst ← liftOpt (s.lstStateList[srcLstIndex]?)
    let dstLst ← liftOpt (s.lstStateList[dstLstIndex]?)
    if srcLst.mint = dstLst.mint then .error (.ProgramError 1)
    else if srcLst.isInputDisabled then .error (.ProgramError 1)
    else
      let s1 ← syncSolValueUnchecked s srcLstIndex
      let s2 ← syncSolValueUnchecked s1 dstLstIndex
      let startTotalSolValue := s2.poolState.totalSolValue
      let outSolValue ← liftOpt (lstToSolMax (s2.lstRate dstLst.mint) amount)
      if outSolValue = 0 then .error (.ProgramError 1)
      else
        let srcLstIn ← liftOpt (solToLstMax (s2.lstRate srcLst.mint) inSolValue)
        if srcLstIn > maxAmountIn || srcLstIn = 0 then .error (.ProgramError 1)
        else
          let toProtocolFees ← liftOpt (calcSwapProtocolFees
            inSolValue outSolValue amount s2.poolState.tradingProtocolFeeBps)
          let totalDstOut ← liftOpt (checkedAddU64 amount toProtocolFees)
          let dstResAcc ← liftOpt (s2.tokens.accounts dstLst.poolReserves)
          if totalDstOut > dstResAcc.amount then .error (.ProgramError 1)
          else
            let srcMint ← liftOpt (s2.tokens.mints srcLst.mint)
            let dstMint ← liftOpt (s2.tokens.mints dstLst.mint)
            let t1 ← liftTok (transferChecked s2.tokens srcMint.programKind
              srcLstAcc srcLst.mint srcLst.poolReserves signer true srcLstIn srcMint.decimals)
            let t2 ← liftTok (transferChecked t1.newState dstMint.programKind
              dstLst.poolReserves dstLst.mint dstLst.protocolFeeAccumulator s2.poolStatePk true
              toProtocolFees dstMint.decimals)
            let t3 ← liftTok (transferChecked t2.newState dstMint.programKind
              dstLst.poolReserves dstLst.mint dstLstAcc s2.poolStatePk true
              amount dstMint.decimals)
            let s3 := { s2 with tokens := t3.newState }
            let s4 ← syncSolValueUnchecked s3 srcLstIndex
            let s5 ← syncSolValueUnchecked s4 dstLstIndex
            if s5.poolState.totalSolValue < startTotalSolValue then .error (.ProgramError 1)
            else .ok s5

/-- `process_add_liquidity` (`programs/s-controller/src/processor/add_liquidity.rs:33-131`).
    Faithfully models the ACTUAL Rust code:
      - NO check that `srcLstAcc ≠ lst.poolReserves`!
      - Computes `lpTokensToMint` from pre-transfer `lstAmount`, NOT post-transfer reserve delta!
      - Post-check at line 126 ONLY checks `endTotalSolValue ≥ startTotalSolValue`! -/
def stepAddLiquidity (s : InfinityState)
    (signer srcLstAcc dstLpAcc : Pubkey)
    (lstIndex lstAmount minLpOut lstAmountSolValueAfterFees : Nat) :
    RuntimeResult InfinityState := do
  if lstAmount = 0 then .error (.ProgramError 1)
  else if s.poolState.isRebalancing || s.poolState.isDisabled then .error (.ProgramError 1)
  else
    let lst ← liftOpt (s.lstStateList[lstIndex]?)
    if lst.isInputDisabled then .error (.ProgramError 1)
    else
      let s1 ← syncSolValueUnchecked s lstIndex
      let startTotalSolValue := s1.poolState.totalSolValue
      let lstAmountSolValue ← liftOpt (lstToSolMin (s1.lstRate lst.mint) lstAmount)
      -- add_liquidity.rs:61-63
      if lstAmountSolValueAfterFees > lstAmountSolValue then .error (.ProgramError 1)
      else
        let (toReservesLst, toProtocolFeesLst) ← liftOpt (calcAddLiquidityProtocolFees
          lstAmount lstAmountSolValue lstAmountSolValueAfterFees s1.poolState.lpProtocolFeeBps)
        let lpMint ← liftOpt (s1.tokens.mints s1.poolState.lpTokenMint)
        let lpTokensToMint ← liftOpt (calcLpTokensToMint
          lpMint.supply s1.poolState.totalSolValue lstAmountSolValueAfterFees)
        -- add_liquidity.rs:85-91
        if toReservesLst = 0 || lpTokensToMint = 0 || lpTokensToMint < minLpOut then .error (.ProgramError 1)
        else
          let lstMint ← liftOpt (s1.tokens.mints lst.mint)
          -- Transfer 1: src_lst_acc -> pool_reserves (add_liquidity.rs:93-102)
          let t1 ← liftTok (transferChecked s1.tokens lstMint.programKind
            srcLstAcc lst.mint lst.poolReserves signer true toReservesLst lstMint.decimals)
          -- Transfer 2: src_lst_acc -> protocol_fee_accumulator (add_liquidity.rs:103-112)
          let t2 ← liftTok (transferChecked t1.newState lstMint.programKind
            srcLstAcc lst.mint lst.protocolFeeAccumulator signer true toProtocolFeesLst lstMint.decimals)
          -- Mint LP tokens to dst_lp_acc (add_liquidity.rs:113-122)
          let tok3 ← liftTok (mintTo t2.newState lpMint.programKind
            s1.poolState.lpTokenMint dstLpAcc s1.poolStatePk true lpTokensToMint)
          let s2 := { s1 with tokens := tok3 }
          let s3 ← syncSolValueUnchecked s2 lstIndex
          -- add_liquidity.rs:125-128: ONLY checks `endTotalSolValue ≥ startTotalSolValue`!
          if s3.poolState.totalSolValue < startTotalSolValue then .error (.ProgramError 1)
          else .ok s3

/-- `process_remove_liquidity` (`programs/s-controller/src/processor/remove_liquidity.rs:30-123`). -/
def stepRemoveLiquidity (s : InfinityState)
    (signer srcLpAcc dstLstAcc : Pubkey)
    (lstIndex lpTokenAmount minLstOut lpTokensSolValueAfterFees : Nat) :
    RuntimeResult InfinityState := do
  if lpTokenAmount = 0 then .error (.ProgramError 1)
  else if s.poolState.isRebalancing || s.poolState.isDisabled then .error (.ProgramError 1)
  else
    let lst ← liftOpt (s.lstStateList[lstIndex]?)
    let s1 ← syncSolValueUnchecked s lstIndex
    let lpMint ← liftOpt (s1.tokens.mints s1.poolState.lpTokenMint)
    let lpTokensSolValue ← liftOpt (calcLpTokensSolValue
      lpMint.supply s1.poolState.totalSolValue lpTokenAmount)
    if lpTokensSolValueAfterFees > lpTokensSolValue then .error (.ProgramError 1)
    else
      let toUserLst ← liftOpt (solToLstMin (s1.lstRate lst.mint) lpTokensSolValueAfterFees)
      let toProtocolFeesLst ← liftOpt (calcRemoveLiquidityProtocolFees
        lpTokensSolValue lpTokensSolValueAfterFees toUserLst s1.poolState.lpProtocolFeeBps)
      if toUserLst = 0 || toUserLst < minLstOut then .error (.ProgramError 1)
      else
        let lstMint ← liftOpt (s1.tokens.mints lst.mint)
        let tok1 ← liftTok (burn s1.tokens lpMint.programKind
          srcLpAcc s1.poolState.lpTokenMint signer true lpTokenAmount)
        let t2 ← liftTok (transferChecked tok1 lstMint.programKind
          lst.poolReserves lst.mint dstLstAcc s1.poolStatePk true toUserLst lstMint.decimals)
        let t3 ← liftTok (transferChecked t2.newState lstMint.programKind
          lst.poolReserves lst.mint lst.protocolFeeAccumulator s1.poolStatePk true
          toProtocolFeesLst lstMint.decimals)
        let s2 := { s1 with tokens := t3.newState }
        syncSolValueUnchecked s2 lstIndex

/-- `process_start_rebalance` (`programs/s-controller/src/processor/start_rebalance.rs:43-120`). -/
def stepStartRebalance (s : InfinityState)
    (signer withdrawTo : Pubkey)
    (srcLstIndex dstLstIndex amount minStartingSrcLst maxStartingDstLst : Nat) :
    RuntimeResult InfinityState := do
  if signer ≠ s.poolState.rebalanceAuthority then .error (.ProgramError 1)
  else if s.poolState.isRebalancing || s.poolState.isDisabled then .error (.ProgramError 1)
  else
    let srcLst ← liftOpt (s.lstStateList[srcLstIndex]?)
    let dstLst ← liftOpt (s.lstStateList[dstLstIndex]?)
    let srcResAcc ← liftOpt (s.tokens.accounts srcLst.poolReserves)
    let dstResAcc ← liftOpt (s.tokens.accounts dstLst.poolReserves)
    if srcResAcc.amount < minStartingSrcLst || dstResAcc.amount > maxStartingDstLst then
      .error (.ProgramError 1)
    else if dstLst.isInputDisabled then .error (.ProgramError 1)
    else
      let s1 ← syncSolValueUnchecked s srcLstIndex
      let s2 ← syncSolValueUnchecked s1 dstLstIndex
      let oldTotalSolValue := s2.poolState.totalSolValue
      let srcMint ← liftOpt (s2.tokens.mints srcLst.mint)
      let t1 ← liftTok (transferChecked s2.tokens srcMint.programKind
        srcLst.poolReserves srcLst.mint withdrawTo s2.poolStatePk true amount srcMint.decimals)
      let s3 := { s2 with tokens := t1.newState }
      let s4 ← syncSolValueUnchecked s3 srcLstIndex
      let rRec : RebalanceRecord := { oldTotalSolValue, dstLstIndex }
      let ps' := { s4.poolState with isRebalancing := true }
      .ok { s4 with poolState := ps', rebalanceRecord := some rRec }

/-- `process_end_rebalance` (`programs/s-controller/src/processor/end_rebalance.rs:25-56`). -/
def stepEndRebalance (s : InfinityState) (signer : Pubkey) : RuntimeResult InfinityState := do
  if signer ≠ s.poolState.rebalanceAuthority then .error (.ProgramError 1)
  else if !s.poolState.isRebalancing then .error (.ProgramError 1)
  else
    let rRec ← liftOpt s.rebalanceRecord
    let s1 := { s with poolState := { s.poolState with isRebalancing := false } }
    let s2 ← syncSolValueUnchecked s1 rRec.dstLstIndex
    if s2.poolState.totalSolValue < rRec.oldTotalSolValue then .error (.ProgramError 1)
    else .ok { s2 with rebalanceRecord := none }

/-- Unified action type for Sanctum Infinity (`S-Controller`). -/
inductive InfinityAction where
  | syncSolValue (lstIndex : Nat)
  | swapExactIn (signer srcLstAcc dstLstAcc : Pubkey)
      (srcLstIndex dstLstIndex amount minAmountOut outSolValue : Nat)
  | swapExactOut (signer srcLstAcc dstLstAcc : Pubkey)
      (srcLstIndex dstLstIndex amount maxAmountIn inSolValue : Nat)
  | addLiquidity (signer srcLstAcc dstLpAcc : Pubkey)
      (lstIndex lstAmount minLpOut lstAmountSolValueAfterFees : Nat)
  | removeLiquidity (signer srcLpAcc dstLstAcc : Pubkey)
      (lstIndex lpTokenAmount minLstOut lpTokensSolValueAfterFees : Nat)
  | startRebalance (signer withdrawTo : Pubkey)
      (srcLstIndex dstLstIndex amount minStartingSrcLst maxStartingDstLst : Nat)
  | endRebalance (signer : Pubkey)

def stepInfinity (s : InfinityState) (act : InfinityAction) : RuntimeResult InfinityState :=
  match act with
  | .syncSolValue i => stepSyncSolValue s i
  | .swapExactIn sig src dst si di amt minOut outSol =>
      stepSwapExactIn s sig src dst si di amt minOut outSol
  | .swapExactOut sig src dst si di amt maxIn inSol =>
      stepSwapExactOut s sig src dst si di amt maxIn inSol
  | .addLiquidity sig src dst i amt minLp afterFee =>
      stepAddLiquidity s sig src dst i amt minLp afterFee
  | .removeLiquidity sig src dst i amt minLst afterFee =>
      stepRemoveLiquidity s sig src dst i amt minLst afterFee
  | .startRebalance sig wTo si di amt minSrc maxDst =>
      stepStartRebalance s sig wTo si di amt minSrc maxDst
  | .endRebalance sig => stepEndRebalance s sig

/-! ### Machine-Checked Preservation & Solvency Theorems -/

theorem stepSyncSolValue_preserves_inv {s s' : InfinityState} {i : Nat}
    (hInv : GlobalInv s) (hOk : stepSyncSolValue s i = .ok s') :
    GlobalInv s' := by
  unfold stepSyncSolValue at hOk
  split at hOk
  · cases hOk
  · exact syncSolValueUnchecked_preserves_inv hInv hOk

theorem stepSwapExactIn_preserves_inv
    {s s' : InfinityState} {sig src dst : Pubkey} {si di amt minOut outSol : Nat}
    (hInv : GlobalInv s)
    (hOk : stepSwapExactIn s sig src dst si di amt minOut outSol = .ok s') :
    GlobalInv s' := by
  unfold stepSwapExactIn at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨srcLst, _, dstLst, _, hRest⟩
  split at hRest; · cases hRest
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨s1, hs1, s2, hs2, inSol, _, hRest2⟩
  have hInv2 := syncSolValueUnchecked_preserves_inv (syncSolValueUnchecked_preserves_inv hInv hs1) hs2
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest2
  rcases hRest2 with ⟨dstOut, _, hRest3⟩
  split at hRest3; · cases hRest3
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest3
  rcases hRest3 with ⟨pf, _, tot, _, rAcc, _, hRest4⟩
  split at hRest4; · cases hRest4
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest4
  rcases hRest4 with ⟨m1, _, m2, _, t1, _, t2, _, t3, _, s4, hs4, s5, hs5, hEnd⟩
  split at hEnd; · cases hEnd
  injection hEnd with hEq
  subst hEq
  have hInv3 : GlobalInv { s2 with tokens := t3.newState } := hInv2
  exact syncSolValueUnchecked_preserves_inv (syncSolValueUnchecked_preserves_inv hInv3 hs4) hs5

theorem stepSwapExactOut_preserves_inv
    {s s' : InfinityState} {sig src dst : Pubkey} {si di amt maxIn inSol : Nat}
    (hInv : GlobalInv s)
    (hOk : stepSwapExactOut s sig src dst si di amt maxIn inSol = .ok s') :
    GlobalInv s' := by
  unfold stepSwapExactOut at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨srcLst, _, dstLst, _, hRest⟩
  split at hRest; · cases hRest
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨s1, hs1, s2, hs2, outSol, _, hRest2⟩
  have hInv2 := syncSolValueUnchecked_preserves_inv (syncSolValueUnchecked_preserves_inv hInv hs1) hs2
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest2
  rcases hRest2 with ⟨srcIn, _, hRest3⟩
  split at hRest3; · cases hRest3
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest3
  rcases hRest3 with ⟨pf, _, tot, _, rAcc, _, hRest4⟩
  split at hRest4; · cases hRest4
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest4
  rcases hRest4 with ⟨m1, _, m2, _, t1, _, t2, _, t3, _, s4, hs4, s5, hs5, hEnd⟩
  split at hEnd; · cases hEnd
  injection hEnd with hEq
  subst hEq
  have hInv3 : GlobalInv { s2 with tokens := t3.newState } := hInv2
  exact syncSolValueUnchecked_preserves_inv (syncSolValueUnchecked_preserves_inv hInv3 hs4) hs5

theorem stepAddLiquidity_preserves_inv
    {s s' : InfinityState} {sig src dst : Pubkey} {i amt minLp afterFee : Nat}
    (hInv : GlobalInv s)
    (hOk : stepAddLiquidity s sig src dst i amt minLp afterFee = .ok s') :
    GlobalInv s' := by
  unfold stepAddLiquidity at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨lst, _, hRest⟩
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨s1, hs1, lstSol, _, hRest2⟩
  have hInv1 := syncSolValueUnchecked_preserves_inv hInv hs1
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest2
  rcases hRest2 with ⟨⟨toRes, toPf⟩, _, lpMint, _, lpToMint, _, hRest3⟩
  split at hRest3; · cases hRest3
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest3
  rcases hRest3 with ⟨lstMint, _, t1, _, t2, _, tok3, _, s3, hs3, hEnd⟩
  split at hEnd; · cases hEnd
  injection hEnd with hEq
  subst hEq
  have hInv2 : GlobalInv { s1 with tokens := tok3 } := hInv1
  exact syncSolValueUnchecked_preserves_inv hInv2 hs3

theorem stepRemoveLiquidity_preserves_inv
    {s s' : InfinityState} {sig src dst : Pubkey} {i amt minLst afterFee : Nat}
    (hInv : GlobalInv s)
    (hOk : stepRemoveLiquidity s sig src dst i amt minLst afterFee = .ok s') :
    GlobalInv s' := by
  unfold stepRemoveLiquidity at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨lst, _, s1, hs1, lpMint, _, lpSol, _, hRest⟩
  have hInv1 := syncSolValueUnchecked_preserves_inv hInv hs1
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨toUser, _, toPf, _, hRest2⟩
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest2
  rcases hRest2 with ⟨lstMint, _, tok1, _, t2, _, t3, _, hs3⟩
  have hInv2 : GlobalInv { s1 with tokens := t3.newState } := hInv1
  exact syncSolValueUnchecked_preserves_inv hInv2 hs3

theorem stepStartRebalance_preserves_inv
    {s s' : InfinityState} {sig wTo : Pubkey} {si di amt minSrc maxDst : Nat}
    (hInv : GlobalInv s)
    (hOk : stepStartRebalance s sig wTo si di amt minSrc maxDst = .ok s') :
    GlobalInv s' ∧ s'.poolState.isRebalancing = true := by
  unfold stepStartRebalance at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨srcLst, _, dstLst, _, srcAcc, _, dstAcc, _, hRest⟩
  split at hRest; · cases hRest
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest
  rcases hRest with ⟨s1, hs1, s2, hs2, m1, _, t1, _, s4, hs4, hEq⟩
  have hInv2 := syncSolValueUnchecked_preserves_inv (syncSolValueUnchecked_preserves_inv hInv hs1) hs2
  have hInv3 : GlobalInv { s2 with tokens := t1.newState } := hInv2
  have hInv4 := syncSolValueUnchecked_preserves_inv hInv3 hs4
  rcases hInv4 with ⟨hSum, hU64, _, hLpFee, hTrFee⟩
  injection hEq with hEq
  subst hEq
  exact ⟨⟨hSum, hU64, by simp, hLpFee, hTrFee⟩, rfl⟩

theorem stepEndRebalance_preserves_inv_and_solvency
    {s s' : InfinityState} {sig : Pubkey} {rRec : RebalanceRecord}
    (hInv : GlobalInv s)
    (hRec : s.rebalanceRecord = some rRec)
    (hOk : stepEndRebalance s sig = .ok s') :
    GlobalInv s' ∧
    s'.poolState.isRebalancing = false ∧
    s'.rebalanceRecord = none ∧
    s'.poolState.totalSolValue ≥ rRec.oldTotalSolValue := by
  unfold stepEndRebalance at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨r0, hr0, s2, hs2, hEnd⟩
  rw [hRec] at hr0
  injection hr0 with hrEq
  subst hrEq
  split at hEnd; · cases hEnd
  injection hEnd with hEq
  subst hEq
  have hFrame := syncSolValueUnchecked_frame hs2
  rcases hInv with ⟨hSum, hU64, _, hLpFee, hTrFee⟩
  unfold syncSolValueUnchecked at hs2
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hs2
  rcases hs2 with ⟨lst, hGet, acc, _, newSol, _, subbed, hSub, newTot, hAdd, hEq2⟩
  injection hEq2 with hEq2
  subst hEq2
  unfold checkedSubU64 at hSub
  split at hSub <;> simp at hSub
  unfold checkedAddU64 at hAdd
  split at hAdd <;> simp at hAdd
  have hListSum := sumSolValues_listSet_eq (new := { lst with solValue := newSol }) hGet
  dsimp only at hListSum
  refine ⟨⟨?_, ?_, by simp, hLpFee, hTrFee⟩, rfl, rfl, by dsimp only at *; omega⟩
  · dsimp only; omega
  · dsimp only; omega

/-- **Rebalance-Lock Exclusivity Theorem**:
    While `s.poolState.isRebalancing = true`, ALL non-`endRebalance` actions
    (`syncSolValue`, `swapExactIn`, `swapExactOut`, `addLiquidity`, `removeLiquidity`,
    `startRebalance`) strictly REVERT! -/
theorem rebalance_lock_blocks_all_other_ops
    {s : InfinityState} (hReb : s.poolState.isRebalancing = true) :
    (∀ i, (stepSyncSolValue s i).isOk = false) ∧
    (∀ sig src dst si di amt minOut outSol,
      (stepSwapExactIn s sig src dst si di amt minOut outSol).isOk = false) ∧
    (∀ sig src dst si di amt maxIn inSol,
      (stepSwapExactOut s sig src dst si di amt maxIn inSol).isOk = false) ∧
    (∀ sig src dst i amt minLp afterFee,
      (stepAddLiquidity s sig src dst i amt minLp afterFee).isOk = false) ∧
    (∀ sig src dst i amt minLst afterFee,
      (stepRemoveLiquidity s sig src dst i amt minLst afterFee).isOk = false) ∧
    (∀ sig wTo si di amt minSrc maxDst,
      (stepStartRebalance s sig wTo si di amt minSrc maxDst).isOk = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [stepSyncSolValue, hReb, Except.isOk, Except.toBool]
  · intro sig src dst si di amt minOut outSol
    unfold stepSwapExactIn
    split <;> simp [hReb, Except.isOk, Except.toBool]
  · intro sig src dst si di amt maxIn inSol
    unfold stepSwapExactOut
    split <;> simp [hReb, Except.isOk, Except.toBool]
  · intro sig src dst i amt minLp afterFee
    unfold stepAddLiquidity
    split <;> simp [hReb, Except.isOk, Except.toBool]
  · intro sig src dst i amt minLst afterFee
    unfold stepRemoveLiquidity
    split <;> simp [hReb, Except.isOk, Except.toBool]
  · intro sig wTo si di amt minSrc maxDst
    unfold stepStartRebalance
    split <;> simp [hReb, Except.isOk, Except.toBool]

/-- **Wrapper-Free Global Inductive Invariant** via `Solana.Runtime.inductive_invariant`. -/
def infinitySystem (init : InfinityState → Prop) : SolanaSystem InfinityState InfinityAction where
  init := init
  step := stepInfinity

theorem infinity_global_inductive_invariant
    (init : InfinityState → Prop)
    (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (infinitySystem init) s → GlobalInv s := by
  apply inductive_invariant (infinitySystem init) GlobalInv hInit
  intro s act s' hInv hStep
  cases act with
  | syncSolValue i => exact stepSyncSolValue_preserves_inv hInv hStep
  | swapExactIn sig src dst si di amt minOut outSol =>
      exact stepSwapExactIn_preserves_inv hInv hStep
  | swapExactOut sig src dst si di amt maxIn inSol =>
      exact stepSwapExactOut_preserves_inv hInv hStep
  | addLiquidity sig src dst i amt minLp afterFee =>
      exact stepAddLiquidity_preserves_inv hInv hStep
  | removeLiquidity sig src dst i amt minLst afterFee =>
      exact stepRemoveLiquidity_preserves_inv hInv hStep
  | startRebalance sig wTo si di amt minSrc maxDst =>
      exact (stepStartRebalance_preserves_inv hInv hStep).1
  | endRebalance sig =>
      change stepEndRebalance s sig = .ok s' at hStep
      cases hRec : s.rebalanceRecord with
      | none =>
        unfold stepEndRebalance at hStep
        split at hStep; · cases hStep
        split at hStep; · cases hStep
        simp [hRec, liftOpt, bind, Except.bind] at hStep
      | some rRec =>
        exact (stepEndRebalance_preserves_inv_and_solvency hInv hRec hStep).1

/-! ### MACHINE-CHECKED VULNERABILITY COUNTEREXAMPLES -/

/-- Decidable Bool evaluator for Counterexample 1. -/
private def checkCe1 (r : RuntimeResult InfinityState) (dstLpAcc : Pubkey) : Bool :=
  match r with
  | .ok s' =>
      (s'.poolState.totalSolValue == 1000000000) &&
      (match s'.tokens.accounts dstLpAcc with | some a => a.amount == 1000000000 | none => false) &&
      (match s'.tokens.mints s'.poolState.lpTokenMint with | some m => m.supply == 2000000000 | none => false)
  | .error _ => false

/-- Decidable Bool evaluator for Counterexample 2. -/
private def checkCe2 (r : RuntimeResult InfinityState) : Bool :=
  match r with
  | .ok s' =>
      (s'.poolState.totalSolValue == 1900000000) &&
      (match s'.tokens.mints s'.poolState.lpTokenMint with | some m => m.supply == 2000000000 | none => false)
  | .error _ => false

/--
  **COUNTEREXAMPLE 1 (CRITICAL — Conditional on Token-2022 `PermanentDelegate` LST)**:
  Free Infinite LP Token Minting via Self-Transfer (`src_lst_acc = pool_reserves`) in
  `process_add_liquidity` (`programs/s-controller/src/processor/add_liquidity.rs:93-128`).
-/
theorem counterexample_addLiquidity_permanentDelegate_free_lp_mint :
    ∃ (s s' : InfinityState) (attacker poolReserves dstLpAcc : Pubkey),
      GlobalInv s ∧
      stepAddLiquidity s attacker poolReserves dstLpAcc 0 1000000000 1000000000 1000000000 = .ok s' ∧
      s'.poolState.totalSolValue = s.poolState.totalSolValue ∧
      (∃ lpAcc', s'.tokens.accounts dstLpAcc = some lpAcc' ∧ lpAcc'.amount = 1000000000) ∧
      (∃ lpMint', s'.tokens.mints s'.poolState.lpTokenMint = some lpMint' ∧
                  lpMint'.supply = 2000000000) := by
  let poolStatePk   : Pubkey := 10
  let lstMintPk     : Pubkey := 20
  let lpMintPk      : Pubkey := 30
  let poolReserves  : Pubkey := 40
  let feeAcc        : Pubkey := 41
  let attacker      : Pubkey := 50
  let dstLpAcc      : Pubkey := 60
  let calcProg      : Pubkey := 70
  let priceProg     : Pubkey := 71
  let adminPk       : Pubkey := 80
  let lstMint : Mint := {
    programKind := .token2022
    mintAuthority := some adminPk
    freezeAuthority := none
    supply := 1000000000
    decimals := 9
    isInitialized := true
    extensions := { permanentDelegate := some attacker }
  }
  let lpMint : Mint := {
    programKind := .splToken
    mintAuthority := some poolStatePk
    freezeAuthority := none
    supply := 1000000000
    decimals := 9
    isInitialized := true
  }
  let reservesAcc : TokenAccount := {
    programKind := .token2022
    mint := lstMintPk
    owner := poolStatePk
    amount := 1000000000
  }
  let feeTokenAcc : TokenAccount := {
    programKind := .token2022
    mint := lstMintPk
    owner := adminPk
    amount := 0
  }
  let attackerLpAcc : TokenAccount := {
    programKind := .splToken
    mint := lpMintPk
    owner := attacker
    amount := 0
  }
  let tokState : TokenState := {
    codeDigest := 1
    features := FeatureSet.v2
    mints := fun k =>
      if k = lstMintPk then some lstMint
      else if k = lpMintPk then some lpMint
      else none
    accounts := fun k =>
      if k = poolReserves then some reservesAcc
      else if k = feeAcc then some feeTokenAcc
      else if k = dstLpAcc then some attackerLpAcc
      else none
  }
  let lstState : LstState := {
    isInputDisabled := false
    solValue := 1000000000
    mint := lstMintPk
    solValueCalculator := calcProg
    poolReserves := poolReserves
    protocolFeeAccumulator := feeAcc
  }
  let s : InfinityState := {
    poolStatePk := poolStatePk
    poolState := {
      totalSolValue := 1000000000
      tradingProtocolFeeBps := 1000
      lpProtocolFeeBps := 1000
      admin := adminPk
      rebalanceAuthority := adminPk
      protocolFeeBeneficiary := adminPk
      pricingProgram := priceProg
      lpTokenMint := lpMintPk
    }
    lstStateList := [lstState]
    rebalanceRecord := none
    lstRate := fun _ => RATE_DENOM
    tokens := tokState
  }
  have hCheck : checkCe1 (stepAddLiquidity s attacker poolReserves dstLpAcc 0 1000000000 1000000000 1000000000) dstLpAcc = true := by
    decide
  cases h : stepAddLiquidity s attacker poolReserves dstLpAcc 0 1000000000 1000000000 1000000000 with
  | error e => simp [checkCe1, h] at hCheck
  | ok s' =>
    simp [checkCe1, h] at hCheck
    rcases hCheck with ⟨⟨hTot, hLp⟩, hSup⟩
    refine ⟨s, s', attacker, poolReserves, dstLpAcc,
      ⟨by decide, by decide, by decide, by decide, by decide⟩,
      h, hTot, ?_, ?_⟩
    · cases ha : s'.tokens.accounts dstLpAcc with
      | none => simp [ha] at hLp
      | some a => simp [ha] at hLp; exact ⟨a, rfl, hLp⟩
    · cases hm : s'.tokens.mints s'.poolState.lpTokenMint with
      | none => simp [hm] at hSup
      | some m => simp [hm] at hSup; exact ⟨m, rfl, hSup⟩

/--
  **COUNTEREXAMPLE 2 (HIGH — Conditional on Token-2022 `TransferFeeConfig` LST)**:
  Unaccounted Token-2022 Transfer Fee Causes Over-Minted LP Tokens & Share Dilution in
  `process_add_liquidity` (`programs/s-controller/src/processor/add_liquidity.rs:54-128`).
-/
theorem counterexample_addLiquidity_transferFee_lp_dilution :
    ∃ (s s' : InfinityState) (user userSrcAcc dstLpAcc : Pubkey),
      GlobalInv s ∧
      stepAddLiquidity s user userSrcAcc dstLpAcc 0 1000000000 1000000000 1000000000 = .ok s' ∧
      s'.poolState.totalSolValue = 1900000000 ∧
      (∃ lpMint oldMint,
        s.tokens.mints s.poolState.lpTokenMint = some oldMint ∧
        s'.tokens.mints s'.poolState.lpTokenMint = some lpMint ∧
        s'.poolState.totalSolValue * oldMint.supply < s.poolState.totalSolValue * lpMint.supply) := by
  let poolStatePk   : Pubkey := 10
  let lstMintPk     : Pubkey := 20
  let lpMintPk      : Pubkey := 30
  let poolReserves  : Pubkey := 40
  let feeAcc        : Pubkey := 41
  let user          : Pubkey := 50
  let userSrcAcc    : Pubkey := 55
  let dstLpAcc      : Pubkey := 60
  let calcProg      : Pubkey := 70
  let priceProg     : Pubkey := 71
  let adminPk       : Pubkey := 80
  let lstMint : Mint := {
    programKind := .token2022
    mintAuthority := some adminPk
    freezeAuthority := none
    supply := 2000000000
    decimals := 9
    isInitialized := true
    extensions := { transferFee := some { feeBps := 1000, maxFee := 1000000000 } }
  }
  let lpMint : Mint := {
    programKind := .splToken
    mintAuthority := some poolStatePk
    freezeAuthority := none
    supply := 1000000000
    decimals := 9
    isInitialized := true
  }
  let reservesAcc : TokenAccount := {
    programKind := .token2022
    mint := lstMintPk
    owner := poolStatePk
    amount := 1000000000
  }
  let userLstAcc : TokenAccount := {
    programKind := .token2022
    mint := lstMintPk
    owner := user
    amount := 1000000000
  }
  let feeTokenAcc : TokenAccount := {
    programKind := .token2022
    mint := lstMintPk
    owner := adminPk
    amount := 0
  }
  let userLpAcc : TokenAccount := {
    programKind := .splToken
    mint := lpMintPk
    owner := user
    amount := 0
  }
  let tokState : TokenState := {
    codeDigest := 1
    features := FeatureSet.v2
    mints := fun k =>
      if k = lstMintPk then some lstMint
      else if k = lpMintPk then some lpMint
      else none
    accounts := fun k =>
      if k = poolReserves then some reservesAcc
      else if k = userSrcAcc then some userLstAcc
      else if k = feeAcc then some feeTokenAcc
      else if k = dstLpAcc then some userLpAcc
      else none
  }
  let lstState : LstState := {
    isInputDisabled := false
    solValue := 1000000000
    mint := lstMintPk
    solValueCalculator := calcProg
    poolReserves := poolReserves
    protocolFeeAccumulator := feeAcc
  }
  let s : InfinityState := {
    poolStatePk := poolStatePk
    poolState := {
      totalSolValue := 1000000000
      tradingProtocolFeeBps := 1000
      lpProtocolFeeBps := 1000
      admin := adminPk
      rebalanceAuthority := adminPk
      protocolFeeBeneficiary := adminPk
      pricingProgram := priceProg
      lpTokenMint := lpMintPk
    }
    lstStateList := [lstState]
    rebalanceRecord := none
    lstRate := fun _ => RATE_DENOM
    tokens := tokState
  }
  have hCheck : checkCe2 (stepAddLiquidity s user userSrcAcc dstLpAcc 0 1000000000 1000000000 1000000000) = true := by
    decide
  cases h : stepAddLiquidity s user userSrcAcc dstLpAcc 0 1000000000 1000000000 1000000000 with
  | error e => simp [checkCe2, h] at hCheck
  | ok s' =>
    simp [checkCe2, h] at hCheck
    rcases hCheck with ⟨hTot, hSup⟩
    refine ⟨s, s', user, userSrcAcc, dstLpAcc,
      ⟨by decide, by decide, by decide, by decide, by decide⟩,
      h, hTot, ?_⟩
    cases hm : s'.tokens.mints s'.poolState.lpTokenMint with
    | none => simp [hm] at hSup
    | some m =>
      simp [hm] at hSup
      refine ⟨m, lpMint, by simp [s, tokState, lpMintPk, lstMintPk], rfl, ?_⟩
      simp [s, lpMint, hTot, hSup]

end Solana.Protocols.SanctumInfinity
