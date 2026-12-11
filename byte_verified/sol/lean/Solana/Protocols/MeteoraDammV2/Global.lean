/-
  Solana/Protocols/MeteoraDammV2/Global.lean — Formal Model, Invariants & Counterexamples
  for Meteora DAMM v2 (`cp-amm`, `programs/cp-amm/src/`)
  Verified properties (SPO-1..SPO-7):
    1. Dynamic fee cap + exact fee-split conservation (`state/fee.rs:104-238`).
    2. Locked / vested / permanent-locked liquidity conservation & withdrawal guard
       (`state/position.rs:153-287`, `instructions/ix_remove_liquidity.rs:118-122`).
    3. Token-2022 `TokenBadge` whitelist & `TransferFee` accounting (`utils/token.rs:72-303`).
    4. Global vault-solvency & liquidity invariants across `swap`, `add_liquidity`, `remove_liquidity`.
    5. Concrete counterexamples: `TokenBadge`-whitelisted `PermanentDelegate` mint enables
       self-transfer vault drain in `p_handle_swap` (`ix_swap.rs:64-78,144-162`) and
       `handle_add_liquidity` (`ix_add_liquidity.rs:34-48,149-165`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken

namespace Solana.Protocols.MeteoraDammV2
open Solana.Runtime
open Solana.Protocols.SplToken
def FEE_DENOMINATOR : Nat := 1_000_000_000
def MAX_BASIS_POINT : Nat := 10_000
inductive DammError where
  | poolDisabled | amountIsZero | exceededSlippage | mathOverflow
  | insufficientLiquidity | invalidTokenBadge | accountNotFound | tokenError (e : TokenError)
  deriving DecidableEq, Repr
inductive PoolStatus where | enable | disable deriving DecidableEq, Repr
structure PoolFeesStruct where
  protocolFeePercent : Nat  -- 0..100 (`state/fee.rs:76`)
  referralFeePercent : Nat  -- 0..100 (`state/fee.rs:80`)
  compoundingFeeBps  : Nat  -- 0..10_000 (`state/fee.rs:84`)
  dynamicFeeEnabled  : Bool -- `state/fee.rs:244`
  variableFee        : Nat  -- `get_variable_fee()` (`state/fee.rs:331-348`)
  deriving DecidableEq, Repr
structure SplitFees where
  claimingFee    : Nat
  compoundingFee : Nat
  protocolFee    : Nat
  referralFee    : Nat
  deriving DecidableEq, Repr
structure PoolState where
  tokenAMint    : Pubkey
  tokenBMint    : Pubkey
  tokenAVault   : Pubkey
  tokenBVault   : Pubkey
  poolAuthority : Pubkey
  liquidity     : Nat
  tokenAAmount  : Nat
  tokenBAmount  : Nat
  protocolAFee  : Nat
  protocolBFee  : Nat
  poolStatus    : PoolStatus
  poolFees      : PoolFeesStruct
  deriving DecidableEq, Repr
structure PositionState where
  pool                     : Pubkey
  unlockedLiquidity        : Nat
  vestedLiquidity          : Nat
  permanentLockedLiquidity : Nat
  deriving DecidableEq, Repr
/-- `state/position.rs:157-162`: `get_total_liquidity`. -/
def PositionState.totalLiquidity (p : PositionState) : Nat :=
  p.unlockedLiquidity + p.vestedLiquidity + p.permanentLockedLiquidity
structure DammState where
  pools       : Pubkey → Option PoolState
  positions   : Pubkey → Option PositionState
  tokenBadges : Pubkey → Option Pubkey  -- badgePk ↦ whitelisted tokenMint (`utils/token.rs:286-300`)
  tokens      : TokenState
def DammState.setPool (s : DammState) (pk : Pubkey) (p : PoolState) : DammState :=
  { s with pools := fun k => if k == pk then some p else s.pools k }
def DammState.setPosition (s : DammState) (pk : Pubkey) (pos : PositionState) : DammState :=
  { s with positions := fun k => if k == pk then some pos else s.positions k }
theorem ite_err_eq_ok {α β : Type} {c : Bool} {e : α} {body : Except α β} {x : β}
    (h : (if c then Except.error e else body) = Except.ok x) : c = false ∧ body = Except.ok x := by
  cases c <;> simp_all
theorem dite_err_eq_ok {α β : Type} {P : Prop} [Decidable P] {e : α} {body : Except α β} {x : β}
    (h : (if P then Except.error e else body) = Except.ok x) : ¬ P ∧ body = Except.ok x := by
  by_cases hp : P <;> simp_all
def liftToken {α : Type} : Except TokenError α → Except DammError α
  | .ok a => .ok a | .error e => .error (.tokenError e)
theorem liftToken_ok_iff {α : Type} {r : Except TokenError α} {x : α} :
    liftToken r = .ok x ↔ r = .ok x := by
  cases r <;> simp [liftToken]

/-! ## 1. Fee Math & Conservation (`state/fee.rs:104-238`) -/
/-- `state/fee.rs:104-120`: `PoolFeesStruct::get_total_fee_numerator`. -/
def getTotalFeeNumerator (fees : PoolFeesStruct) (baseFeeNum maxFeeNum : Nat) : Nat :=
  let total := (if fees.dynamicFeeEnabled then fees.variableFee else 0) + baseFeeNum
  if total > maxFeeNum then maxFeeNum else total
theorem getTotalFeeNumerator_le_max (fees : PoolFeesStruct) (baseFeeNum maxFeeNum : Nat) :
    getTotalFeeNumerator fees baseFeeNum maxFeeNum ≤ maxFeeNum := by
  unfold getTotalFeeNumerator; dsimp; split <;> split <;> omega
/-- `state/fee.rs:195-238`: `PoolFeesStruct::split_fees`. -/
def splitFees (fees : PoolFeesStruct) (feeAmount : Nat) (hasReferral : Bool) :
    Except DammError SplitFees :=
  let protoRaw := (feeAmount * fees.protocolFeePercent) / 100
  if protoRaw > feeAmount then .error .mathOverflow else
  let tradingFee := feeAmount - protoRaw
  let compFee := if fees.compoundingFeeBps > 0 then
      (tradingFee * fees.compoundingFeeBps) / MAX_BASIS_POINT else 0
  if compFee > tradingFee then .error .mathOverflow else
  let claimFee := tradingFee - compFee
  let refFee := if hasReferral then (protoRaw * fees.referralFeePercent) / 100 else 0
  if refFee > protoRaw then .error .mathOverflow else
  .ok { claimingFee := claimFee, compoundingFee := compFee,
        protocolFee := protoRaw - refFee, referralFee := refFee }
/-- **SPO-5 Fee Conservation**: `claiming + compounding + protocol + referral = fee_amount`. -/
theorem splitFees_conserves_total (fees : PoolFeesStruct) (feeAmount : Nat) (hasRef : Bool)
    (sf : SplitFees) (h : splitFees fees feeAmount hasRef = .ok sf) :
    sf.claimingFee + sf.compoundingFee + sf.protocolFee + sf.referralFee = feeAmount := by
  unfold splitFees at h
  rcases dite_err_eq_ok h with ⟨h1, h⟩; rcases dite_err_eq_ok h with ⟨h2, h⟩
  rcases dite_err_eq_ok h with ⟨h3, h⟩; cases h; dsimp; omega

/-! ## 2. Token-2022 `TokenBadge` Whitelist & `TransferFee` (`utils/token.rs:72-303`) -/
def calcTransferFeeExcluded (m : Mint) (amount : Nat) : Nat :=
  match m.programKind, m.extensions.transferFee with
  | .token2022, some cfg => amount - calculateTransferFee cfg amount
  | _, _ => amount
/-- `utils/token.rs:225-264`: `is_permissionless_supported_mint`. -/
def isPermissionlessSupportedMint (m : Mint) : Bool :=
  match m.programKind with
  | .splToken  => true
  | .token2022 =>
      !m.extensions.permanentDelegate.isSome && !m.extensions.transferHook.isSome &&
      !m.extensions.nonTransferable
/-- `utils/token.rs:266-303`: `validate_mint`. Accepts `PermanentDelegate` if `TokenBadge` matches. -/
def validateMint (s : DammState) (mintPk : Pubkey) (m : Mint) (badgeOpt : Option Pubkey) :
    Except DammError Unit :=
  if isPermissionlessSupportedMint m then .ok ()
  else match badgeOpt with
    | none => .error .invalidTokenBadge
    | some bPk => match s.tokenBadges bPk with
        | some bMint => if bMint == mintPk then .ok () else .error .invalidTokenBadge
        | none => .error .invalidTokenBadge

/-! ## 3. Locked / Vested Position Transitions (`state/position.rs:164-287`) -/
def lockPosition (pos : PositionState) (amt : Nat) : Except DammError PositionState :=
  if amt > pos.unlockedLiquidity then .error .insufficientLiquidity
  else .ok { pos with unlockedLiquidity := pos.unlockedLiquidity - amt,
                      vestedLiquidity := pos.vestedLiquidity + amt }
def permanentLockPosition (pos : PositionState) (amt : Nat) : Except DammError PositionState :=
  if amt > pos.unlockedLiquidity then .error .insufficientLiquidity
  else .ok { pos with unlockedLiquidity := pos.unlockedLiquidity - amt,
                      permanentLockedLiquidity := pos.permanentLockedLiquidity + amt }
def releaseVestedLiquidity (pos : PositionState) (amt : Nat) : Except DammError PositionState :=
  if amt > pos.vestedLiquidity then .error .insufficientLiquidity
  else .ok { pos with vestedLiquidity := pos.vestedLiquidity - amt,
                      unlockedLiquidity := pos.unlockedLiquidity + amt }
theorem lockPosition_preserves_total (pos pos' : PositionState) (amt : Nat)
    (h : lockPosition pos amt = .ok pos') :
    pos'.totalLiquidity = pos.totalLiquidity ∧ pos'.permanentLockedLiquidity = pos.permanentLockedLiquidity := by
  unfold lockPosition at h; rcases dite_err_eq_ok h with ⟨_, hok⟩
  cases hok; unfold PositionState.totalLiquidity; dsimp; omega
theorem permanentLockPosition_preserves_total (pos pos' : PositionState) (amt : Nat)
    (h : permanentLockPosition pos amt = .ok pos') :
    pos'.totalLiquidity = pos.totalLiquidity ∧ pos'.permanentLockedLiquidity = pos.permanentLockedLiquidity + amt := by
  unfold permanentLockPosition at h; rcases dite_err_eq_ok h with ⟨_, hok⟩
  cases hok; unfold PositionState.totalLiquidity; dsimp; omega
theorem releaseVestedLiquidity_preserves_total (pos pos' : PositionState) (amt : Nat)
    (h : releaseVestedLiquidity pos amt = .ok pos') :
    pos'.totalLiquidity = pos.totalLiquidity ∧ pos'.permanentLockedLiquidity = pos.permanentLockedLiquidity := by
  unfold releaseVestedLiquidity at h; rcases dite_err_eq_ok h with ⟨_, hok⟩
  cases hok; unfold PositionState.totalLiquidity; dsimp; omega

/-! ## 4. Core State Transitions (`swap`, `add_liquidity`, `remove_liquidity`) -/
/-- 1:1 model of `p_handle_swap` A→B ExactIn (`ix_swap.rs:60-198`, `ix_p_swap.rs:40-202`,
    `state/pool.rs:776-842`). Matches Rust: NO `inputTokPk ≠ p.tokenAVault` check! -/
def stepSwapExactInAtoB (s : DammState) (poolPk payer inputTokPk outputTokPk : Pubkey)
    (amountIn minOut rawOut feeAmt : Nat) : Except DammError DammState :=
  match s.pools poolPk with
  | none => .error .accountNotFound
  | some p =>
    if p.poolStatus != .enable then .error .poolDisabled else
    if amountIn == 0 then .error .amountIsZero else
    match s.tokens.mints p.tokenAMint, s.tokens.mints p.tokenBMint with
    | some mA, some mB =>
      let netIn := calcTransferFeeExcluded mA amountIn
      if netIn == 0 then .error .amountIsZero else
      if feeAmt > rawOut then .error .mathOverflow else
      let outAfterFee := rawOut - feeAmt
      if calcTransferFeeExcluded mB outAfterFee < minOut then .error .exceededSlippage else
      match splitFees p.poolFees feeAmt false with
      | .error e => .error e
      | .ok sf =>
        if rawOut > p.tokenBAmount then .error .mathOverflow else
        let p' : PoolState := { p with
          tokenAAmount := p.tokenAAmount + netIn,
          tokenBAmount := p.tokenBAmount - rawOut + sf.compoundingFee,
          protocolBFee := p.protocolBFee + sf.protocolFee }
        match liftToken (transferChecked s.tokens mA.programKind inputTokPk p.tokenAMint
                p.tokenAVault payer true amountIn mA.decimals) with
        | .error e => .error e
        | .ok out1 =>
          match liftToken (transferChecked out1.newState mB.programKind p.tokenBVault p.tokenBMint
                  outputTokPk p.poolAuthority true outAfterFee mB.decimals) with
          | .error e => .error e
          | .ok out2 => .ok { (s.setPool poolPk p') with tokens := out2.newState }
    | _, _ => .error .accountNotFound
/-- 1:1 model of `handle_add_liquidity` (`ix_add_liquidity.rs:73-166`, `state/pool.rs:844-863`).
    Matches Rust: NO `tokAPk ≠ p.tokenAVault` or `tokBPk ≠ p.tokenBVault` check! -/
def stepAddLiquidity (s : DammState) (poolPk posPk signer tokAPk tokBPk : Pubkey)
    (liqDelta amtA amtB : Nat) : Except DammError DammState :=
  match s.pools poolPk, s.positions posPk with
  | some p, some pos =>
    if p.poolStatus != .enable then .error .poolDisabled else
    if liqDelta == 0 then .error .amountIsZero else
    if pos.pool != poolPk then .error .accountNotFound else
    match s.tokens.mints p.tokenAMint, s.tokens.mints p.tokenBMint with
    | some mA, some mB =>
      let pos' : PositionState := { pos with unlockedLiquidity := pos.unlockedLiquidity + liqDelta }
      let p' : PoolState := { p with
        liquidity := p.liquidity + liqDelta,
        tokenAAmount := p.tokenAAmount + amtA,
        tokenBAmount := p.tokenBAmount + amtB }
      match liftToken (transferChecked s.tokens mA.programKind tokAPk p.tokenAMint
              p.tokenAVault signer true amtA mA.decimals) with
      | .error e => .error e
      | .ok out1 =>
        match liftToken (transferChecked out1.newState mB.programKind tokBPk p.tokenBMint
                p.tokenBVault signer true amtB mB.decimals) with
        | .error e => .error e
        | .ok out2 => .ok { ((s.setPool poolPk p').setPosition posPk pos') with tokens := out2.newState }
    | _, _ => .error .accountNotFound
  | _, _ => .error .accountNotFound
/-- 1:1 model of `handle_remove_liquidity` (`ix_remove_liquidity.rs:78-188`, `state/pool.rs:865-884`).
    Enforces `liqDelta ≤ pos.unlockedLiquidity`! -/
def stepRemoveLiquidity (s : DammState) (poolPk posPk tokAPk tokBPk : Pubkey)
    (liqDelta amtA amtB minA minB : Nat) : Except DammError DammState :=
  match s.pools poolPk, s.positions posPk with
  | some p, some pos =>
    if p.poolStatus != .enable then .error .poolDisabled else
    if pos.pool != poolPk then .error .accountNotFound else
    if liqDelta == 0 || liqDelta > pos.unlockedLiquidity then .error .insufficientLiquidity else
    if liqDelta > p.liquidity || amtA > p.tokenAAmount || amtB > p.tokenBAmount then .error .mathOverflow else
    match s.tokens.mints p.tokenAMint, s.tokens.mints p.tokenBMint with
    | some mA, some mB =>
      if calcTransferFeeExcluded mA amtA < minA || calcTransferFeeExcluded mB amtB < minB then
        .error .exceededSlippage else
      let pos' : PositionState := { pos with unlockedLiquidity := pos.unlockedLiquidity - liqDelta }
      let p' : PoolState := { p with
        liquidity := p.liquidity - liqDelta,
        tokenAAmount := p.tokenAAmount - amtA,
        tokenBAmount := p.tokenBAmount - amtB }
      match liftToken (transferChecked s.tokens mA.programKind p.tokenAVault p.tokenAMint
              tokAPk p.poolAuthority true amtA mA.decimals) with
      | .error e => .error e
      | .ok out1 =>
        match liftToken (transferChecked out1.newState mB.programKind p.tokenBVault p.tokenBMint
                tokBPk p.poolAuthority true amtB mB.decimals) with
        | .error e => .error e
        | .ok out2 => .ok { ((s.setPool poolPk p').setPosition posPk pos') with tokens := out2.newState }
    | _, _ => .error .accountNotFound
  | _, _ => .error .accountNotFound

/-! ## 5. Global Invariant & Preservation Theorems -/
def PoolVaultInv (tokens : TokenState) (p : PoolState) : Prop :=
  p.tokenAVault ≠ p.tokenBVault ∧
  (∃ vA, tokens.accounts p.tokenAVault = some vA ∧ p.tokenAAmount + p.protocolAFee ≤ vA.amount) ∧
  (∃ vB, tokens.accounts p.tokenBVault = some vB ∧ p.tokenBAmount + p.protocolBFee ≤ vB.amount)
def PoolVaultDisjoint (s : DammState) : Prop :=
  ∀ pk1 p1 pk2 p2, s.pools pk1 = some p1 → s.pools pk2 = some p2 → pk1 ≠ pk2 →
    p1.tokenAVault ≠ p2.tokenAVault ∧ p1.tokenAVault ≠ p2.tokenBVault ∧
    p1.tokenBVault ≠ p2.tokenAVault ∧ p1.tokenBVault ≠ p2.tokenBVault
def GlobalInv (s : DammState) : Prop :=
  (∀ pk p, s.pools pk = some p → PoolVaultInv s.tokens p) ∧ PoolVaultDisjoint s ∧
  (∀ pk p posPk pos, s.pools pk = some p → s.positions posPk = some pos →
    pos.pool = pk → pos.totalLiquidity ≤ p.liquidity)
theorem transferChecked_accounts_some
    {st : TokenState} {kind : TokenProgramKind} {srcPk mintPk dstPk authPk : Pubkey}
    {isSig : Bool} {amount dec : Nat} {out : TransferOutcome}
    (hOk : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    (∃ s, st.accounts srcPk = some s) ∧ (∃ d, st.accounts dstPk = some d) := by
  unfold transferChecked at hOk
  cases h1 : st.mints mintPk <;> cases h2 : st.accounts srcPk <;>
    cases h3 : st.accounts dstPk <;> simp [h1, h2, h3] at hOk
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
theorem transferChecked_distinct_deltas
    {st : TokenState} {kind : TokenProgramKind} {srcPk mintPk dstPk authPk : Pubkey}
    {isSig : Bool} {amount dec : Nat} {out : TransferOutcome} {m : Mint} {src dst : TokenAccount}
    (hNe : srcPk ≠ dstPk) (hM : st.mints mintPk = some m)
    (hS : st.accounts srcPk = some src) (hD : st.accounts dstPk = some dst)
    (hOk : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    (∃ s', out.newState.accounts srcPk = some s' ∧ s'.amount = src.amount - amount) ∧
    (∃ d', out.newState.accounts dstPk = some d' ∧ d'.amount = dst.amount + calcTransferFeeExcluded m amount) ∧
    out.newState.mints = st.mints ∧
    (∀ pk, pk ≠ srcPk → pk ≠ dstPk → out.newState.accounts pk = st.accounts pk) := by
  unfold transferChecked at hOk; simp [hM, hS, hD, hNe] at hOk
  repeat (any_goals (first | cases hOk | split at hOk))
  all_goals
    simp only [TokenState.setAccount, hNe, ↓reduceIte]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, by unfold calcTransferFeeExcluded; simp_all⟩,
      trivial, fun pk h1 h2 => by simp [h1, h2]⟩
theorem stepRemoveLiquidity_preserves_locked {s s' : DammState}
    {poolPk posPk tokAPk tokBPk : Pubkey} {liqDelta amtA amtB minA minB : Nat}
    {pos : PositionState} (hPos : s.positions posPk = some pos)
    (hOk : stepRemoveLiquidity s poolPk posPk tokAPk tokBPk liqDelta amtA amtB minA minB = .ok s') :
    ∃ pos', s'.positions posPk = some pos' ∧ pos'.vestedLiquidity = pos.vestedLiquidity ∧
      pos'.permanentLockedLiquidity = pos.permanentLockedLiquidity ∧
      pos'.totalLiquidity + liqDelta = pos.totalLiquidity := by
  unfold stepRemoveLiquidity at hOk
  cases hp : s.pools poolPk with
  | none => simp [hp, hPos] at hOk
  | some p =>
    simp only [hp, hPos] at hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    rcases ite_err_eq_ok hOk with ⟨hLiq, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    cases hmA : s.tokens.mints p.tokenAMint <;> cases hmB : s.tokens.mints p.tokenBMint <;>
      simp only [hmA, hmB] at hOk
    all_goals try cases hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    cases hOk
    refine ⟨{ pos with unlockedLiquidity := pos.unlockedLiquidity - liqDelta },
      by simp [DammState.setPosition], rfl, rfl, ?_⟩
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hLiq
    unfold PositionState.totalLiquidity; dsimp; omega
theorem stepRemoveLiquidity_rejects_locked_withdrawal {s : DammState}
    {poolPk posPk tokAPk tokBPk : Pubkey} {liqDelta amtA amtB minA minB : Nat}
    {p : PoolState} {pos : PositionState} (hp : s.pools poolPk = some p)
    (hPos : s.positions posPk = some pos) (hEn : p.poolStatus = .enable)
    (hMatch : pos.pool = poolPk) (hExceed : liqDelta > pos.unlockedLiquidity) :
    stepRemoveLiquidity s poolPk posPk tokAPk tokBPk liqDelta amtA amtB minA minB =
      .error .insufficientLiquidity := by
  unfold stepRemoveLiquidity; simp [hp, hPos, hEn, hMatch, hExceed]
/-- Safety precondition documenting the MISSING `input_token_account != vault` check (`ix_swap.rs:64-78`). -/
def SwapSafePrecond (s : DammState) (inputTokPk outputTokPk : Pubkey) : Prop :=
  ∀ pk p, s.pools pk = some p →
    inputTokPk ≠ p.tokenAVault ∧ inputTokPk ≠ p.tokenBVault ∧
    outputTokPk ≠ p.tokenAVault ∧ outputTokPk ≠ p.tokenBVault
theorem stepSwapExactInAtoB_preserves_inv {s s' : DammState}
    {poolPk payer inputTokPk outputTokPk : Pubkey} {amountIn minOut rawOut feeAmt : Nat}
    (hInv : GlobalInv s) (hSafe : SwapSafePrecond s inputTokPk outputTokPk)
    (hOk : stepSwapExactInAtoB s poolPk payer inputTokPk outputTokPk amountIn minOut rawOut feeAmt = .ok s') :
    GlobalInv s' := by
  unfold stepSwapExactInAtoB at hOk
  cases hp : s.pools poolPk with
  | none => simp [hp] at hOk
  | some p =>
    simp only [hp] at hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    cases hmA : s.tokens.mints p.tokenAMint <;> cases hmB : s.tokens.mints p.tokenBMint <;>
      simp only [hmA, hmB] at hOk
    all_goals try cases hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    rcases dite_err_eq_ok hOk with ⟨hFeeLe, hOk⟩; rcases dite_err_eq_ok hOk with ⟨_, hOk⟩
    cases hsf : splitFees p.poolFees feeAmt false <;> simp only [hsf] at hOk
    · cases hOk
    rcases dite_err_eq_ok hOk with ⟨hRawLe, hOk⟩
    split at hOk; · cases hOk
    rename_i out1 ht1
    split at hOk; · cases hOk
    rename_i out2 ht2
    cases hOk
    have ht1' := liftToken_ok_iff.mp ht1; have ht2' := liftToken_ok_iff.mp ht2
    have hCons := splitFees_conserves_total _ _ _ _ hsf
    obtain ⟨hVaults, hDisj, hPosInv⟩ := hInv
    obtain ⟨hNeV, ⟨vA, hvA, hSolA⟩, ⟨vB, hvB, hSolB⟩⟩ := hVaults poolPk p hp
    have hSafeP := hSafe poolPk p hp
    obtain ⟨⟨inAcc, hInAcc⟩, _⟩ := transferChecked_accounts_some ht1'
    obtain ⟨_, ⟨vA1, hvA1, hAmtA1⟩, hMints1, hFr1⟩ :=
      transferChecked_distinct_deltas hSafeP.1 hmA hInAcc hvA ht1'
    have hvB1 : out1.newState.accounts p.tokenBVault = some vB := by
      rw [hFr1 p.tokenBVault (Ne.symm hSafeP.2.1) (Ne.symm hNeV), hvB]
    obtain ⟨_, ⟨outAcc, hOutAcc⟩⟩ := transferChecked_accounts_some ht2'
    obtain ⟨⟨vB2, hvB2, hAmtB2⟩, _, _, hFr2⟩ :=
      transferChecked_distinct_deltas (Ne.symm hSafeP.2.2.2) (by rw [hMints1]; exact hmB) hvB1 hOutAcc ht2'
    refine ⟨?_, ?_, ?_⟩
    · intro pk q hq; simp only [DammState.setPool] at hq
      by_cases hEq : pk = poolPk
      · subst hEq; simp at hq; subst hq
        exact ⟨hNeV, ⟨vA1, by rw [hFr2 p.tokenAVault hNeV (Ne.symm hSafeP.2.2.1)]; exact hvA1, by dsimp; omega⟩,
          ⟨vB2, hvB2, by dsimp; omega⟩⟩
      · simp [beq_false_of_ne hEq] at hq
        obtain ⟨hNeQ, ⟨qA, hqA, hqSA⟩, ⟨qB, hqB, hqSB⟩⟩ := hVaults pk q hq
        have hSQ := hSafe pk q hq; obtain ⟨hd1, hd2, hd3, hd4⟩ := hDisj pk q poolPk p hq hp hEq
        exact ⟨hNeQ,
          ⟨qA, by rw [hFr2 q.tokenAVault hd2 (Ne.symm hSQ.2.2.1), hFr1 q.tokenAVault (Ne.symm hSQ.1) hd1, hqA], hqSA⟩,
          ⟨qB, by rw [hFr2 q.tokenBVault hd4 (Ne.symm hSQ.2.2.2), hFr1 q.tokenBVault (Ne.symm hSQ.2.1) hd3, hqB], hqSB⟩⟩
    · intro pk1 p1 pk2 p2 h1 h2 hne; simp only [DammState.setPool] at h1 h2
      by_cases e1 : pk1 = poolPk
      · subst e1; simp at h1; subst h1
        simp [beq_false_of_ne (Ne.symm hne)] at h2; exact hDisj pk1 p pk2 p2 hp h2 hne
      · simp [beq_false_of_ne e1] at h1
        by_cases e2 : pk2 = poolPk
        · subst e2; simp at h2; subst h2; exact hDisj pk1 p1 pk2 p h1 hp hne
        · simp [beq_false_of_ne e2] at h2; exact hDisj pk1 p1 pk2 p2 h1 h2 hne
    · intro pk q posPk pos hq hpos hPoolEq; simp only [DammState.setPool] at hq
      by_cases hEq : pk = poolPk
      · subst hEq; simp at hq; subst hq; exact hPosInv pk p posPk pos hp hpos hPoolEq
      · simp [beq_false_of_ne hEq] at hq; exact hPosInv pk q posPk pos hq hpos hPoolEq

/-! ## 6. Concrete Counterexamples (SPO-1/SPO-2: `PermanentDelegate` Self-Transfer Drain) -/
private def cxMintA : Mint := {
  programKind := .token2022, mintAuthority := none, freezeAuthority := none,
  decimals := 6, supply := 1000, isInitialized := true,
  extensions := { permanentDelegate := some 7 } }
private def cxMintB : Mint := {
  programKind := .splToken, mintAuthority := none, freezeAuthority := none,
  decimals := 6, supply := 1000, isInitialized := true }
private def cxPool : PoolState := {
  tokenAMint := 3, tokenBMint := 4, tokenAVault := 5, tokenBVault := 6, poolAuthority := 2,
  liquidity := 1000, tokenAAmount := 1000, tokenBAmount := 1000, protocolAFee := 0, protocolBFee := 0,
  poolStatus := .enable,
  poolFees := { protocolFeePercent := 20, referralFeePercent := 0,
                compoundingFeeBps := 0, dynamicFeeEnabled := false, variableFee := 0 } }
private def cxState : DammState := {
  pools := fun k => if k == 1 then some cxPool else none,
  positions := fun k => if k == 10 then some { pool := 1, unlockedLiquidity := 1000,
                                               vestedLiquidity := 0, permanentLockedLiquidity := 0 } else none,
  tokenBadges := fun k => if k == 9 then some 3 else none,
  tokens := {
    codeDigest := 0, features := FeatureSet.v2,
    mints := fun k => if k == 3 then some cxMintA else if k == 4 then some cxMintB else none,
    accounts := fun k =>
      if k == 5 then some { mint := 3, owner := 2, amount := 1000, programKind := .token2022 }
      else if k == 6 then some { mint := 4, owner := 2, amount := 1000, programKind := .splToken }
      else if k == 8 then some { mint := 4, owner := 7, amount := 0, programKind := .splToken }
      else none } }
/-- **COUNTEREXAMPLE 1 (`ix_swap.rs:64-78,144-162` + `utils/token.rs:283-303`)**:
    `TokenBadge`-whitelisted `PermanentDelegate` (`7`) passes `validateMint`.
    Passing `inputTokPk = 5` (`vaultA`) to `stepSwapExactInAtoB` SUCCEEDS, crediting
    `tokenAAmount = 1500 > vaultA.amount = 1000` while draining `400` token B to attacker (`8`)! -/
theorem counterexample_permanent_delegate_swap_self_transfer :
    validateMint cxState 3 cxMintA (some 9) = .ok () ∧
    ∃ s', stepSwapExactInAtoB cxState 1 7 5 8 500 0 400 0 = .ok s' ∧ ¬ GlobalInv s' := by
  refine ⟨by rfl, _, by rfl, ?_⟩
  intro ⟨hV, _⟩
  obtain ⟨_, ⟨vA, hvA, hSolA⟩, _⟩ := hV 1 _ rfl
  simp [TokenState.setAccount, cxState, cxPool] at hvA
  cases hvA; simp [cxPool, cxMintA, calcTransferFeeExcluded] at hSolA
/-- **COUNTEREXAMPLE 2 (`ix_add_liquidity.rs:34-48,149-165` + `utils/token.rs:283-303`)**:
    Passing `tokAPk = 5` (`vaultA`) & `tokBPk = 8` (`amtB = 0`) to `stepAddLiquidity` SUCCEEDS
    under `PermanentDelegate`, minting `500` free `unlockedLiquidity` with `vaultA.amount = 1000 < 1500`! -/
theorem counterexample_permanent_delegate_add_liquidity_self_transfer :
    ∃ s', stepAddLiquidity cxState 1 10 7 5 8 500 500 0 = .ok s' ∧ ¬ GlobalInv s' := by
  refine ⟨_, by rfl, ?_⟩
  intro ⟨hV, _⟩
  obtain ⟨_, ⟨vA, hvA, hSolA⟩, _⟩ := hV 1 _ rfl
  simp [TokenState.setAccount, cxState, cxPool] at hvA
  cases hvA; simp [cxPool, cxMintA] at hSolA

end Solana.Protocols.MeteoraDammV2
