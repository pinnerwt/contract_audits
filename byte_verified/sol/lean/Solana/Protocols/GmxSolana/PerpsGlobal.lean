/-
  Solana/Protocols/GmxSolana/PerpsGlobal.lean — GMX Solana (`GMTrade`) Perps Model, Invariants & Counterexamples.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
namespace Solana.Protocols.GmxSolana.Perps
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
def MARKET_DECIMALS : Nat := 20
def MARKET_UNIT : Nat := 10 ^ 20
def FUNDING_ADJUSTMENT : Nat := 10 ^ 20
inductive GmxError where
  | accountNotFound | invalidOrderState | invalidPosition | invalidPrices
  | unauthorized | unsettledBuilderFee | insufficientCollateral
  | insufficientFundsToPayForCosts | mathOverflow | vaultInvariant | tokenError | notLiquidatable
  deriving DecidableEq, Repr, Inhabited
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {k : Except α β} {v : β}
    (h : (if c then Except.error e else k) = Except.ok v) : ¬ c ∧ k = Except.ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem ite_ok_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {k : Except α β} {v : β}
    (h : (if c then k else Except.error e) = Except.ok v) : c ∧ k = Except.ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
/-- Combined postcondition + frame lemma for `transferChecked` when `srcPk ≠ dstPk`. -/
theorem transferChecked_props {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool} {amt dec : Nat} {out : TransferOutcome}
    (hNe : srcPk ≠ dstPk)
    (hOk : transferChecked st kind srcPk mintPk dstPk authPk isSig amt dec = .ok out) :
    out.newState.mints = st.mints ∧
    (∀ pk, pk ≠ srcPk → pk ≠ dstPk → out.newState.accounts pk = st.accounts pk) ∧
    (∃ dst dst', st.accounts dstPk = some dst ∧ out.newState.accounts dstPk = some dst' ∧
      dst'.amount = dst.amount + out.amountDelivered ∧ dst'.mint = dst.mint ∧ dst'.owner = dst.owner) ∧
    (∀ src src', st.accounts srcPk = some src → out.newState.accounts srcPk = some src' →
      src'.mint = src.mint ∧ src'.owner = src.owner) := by
  unfold transferChecked at hOk
  cases hm : st.mints mintPk <;> simp [hm] at hOk
  cases hs : st.accounts srcPk <;> simp [hs] at hOk
  cases hd : st.accounts dstPk <;> simp [hd] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_ok_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ha : authorizeDebit _ _ authPk isSig amt with
  | error _ => rw [ha] at hOk; cases hOk
  | ok _ =>
    rw [ha] at hOk; dsimp only at hOk; simp only [hNe, ↓reduceIte] at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    refine ⟨rfl, fun pk h1 h2 => by simp [TokenState.setAccount, h1, h2], ?_, ?_⟩
    · simp only [TokenState.setAccount, ↓reduceIte]; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
    · intro src src' h1 h2; cases h1; simp [TokenState.setAccount, hNe] at h2; cases h2; exact ⟨rfl, rfl⟩
/-! ### Core Math Helpers & 1:1 `CollateralProcessor` (`crates/model/src/`) -/
def ceilDiv (a b : Nat) : Nat := if b == 0 then 0 else (a + b - 1) / b
structure Price where
  min : Nat
  max : Nat
  deriving DecidableEq, Repr, Inhabited
def Price.isValid (p : Price) : Bool := p.min > 0 && p.max > 0 && p.min ≤ p.max
def Price.pick (p : Price) (maximize : Bool) : Nat := if maximize then p.max else p.min
def Price.pickForPnl (p : Price) (isLong maximize : Bool) : Nat :=
  if isLong != maximize then p.min else p.max
def increaseSizeDeltaInTokens (isLong : Bool) (sizeDeltaUsd : Nat) (indexPrice : Price) : Nat :=
  if isLong then sizeDeltaUsd / indexPrice.pick true else ceilDiv sizeDeltaUsd (indexPrice.pick false)
def unpackFundingDelta (latest posFactor sizeUsd denom : Nat) (roundUp : Bool) : Nat :=
  let diff := latest - posFactor
  if roundUp then ceilDiv (sizeUsd * diff) denom else (sizeUsd * diff) / denom
structure CollProcState where
  outputAmount : Nat
  secondaryOutputAmount : Nat
  remainingCollateral : Nat
  outputPriceMin : Nat
  pnlPriceMin : Nat
  deriving DecidableEq, Repr, Inhabited
structure CostPayOutcome where
  newState : CollProcState
  paidInCollateral : Nat
  paidInSecondary : Nat
  remainingCostUsd : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Verbatim 1:1 `State::do_pay_for_cost` (`collateral_processor.rs:89-214`).
    BUG (lines 171-175, 209): floor division `(remOut2 * outputPriceMin) / pnlPriceMin`
    instead of ceiling division, then `remainingCostUsd := remSec1 * pnlPriceMin`. -/
def doPayForCost (st : CollProcState) (costUsd : Nat) : CostPayOutcome :=
  if costUsd == 0 then ⟨st, 0, 0, 0⟩
  else
    let remOut0 := ceilDiv costUsd st.outputPriceMin
    let (paid1, out1, remOut1) := if st.outputAmount > remOut0 then (remOut0, st.outputAmount - remOut0, 0) else (st.outputAmount, 0, remOut0 - st.outputAmount)
    if remOut1 == 0 then ⟨{ st with outputAmount := out1 }, paid1, 0, 0⟩
    else
      let (paid2, coll2, remOut2) := if st.remainingCollateral > remOut1 then (paid1 + remOut1, st.remainingCollateral - remOut1, 0) else (paid1 + st.remainingCollateral, 0, remOut1 - st.remainingCollateral)
      if remOut2 == 0 then ⟨{ st with outputAmount := out1, remainingCollateral := coll2 }, paid2, 0, 0⟩
      else
        let remSec0 := (remOut2 * st.outputPriceMin) / st.pnlPriceMin
        let (paidSec, sec3, remSec1) := if st.secondaryOutputAmount > remSec0 then (remSec0, st.secondaryOutputAmount - remSec0, 0) else (st.secondaryOutputAmount, 0, remSec0 - st.secondaryOutputAmount)
        ⟨{ st with outputAmount := out1, remainingCollateral := coll2, secondaryOutputAmount := sec3 }, paid2, paidSec, remSec1 * st.pnlPriceMin⟩
structure FeePayResult where
  poolCreditCollateral : Nat
  receiverCreditCollateral : Nat
  poolCreditSecondary : Nat
  feesCleared : Bool
  insolvent : Bool
  collateralDeducted : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Verbatim 1:1 `Context::pay_for_fees_excluding_funding` (`collateral_processor.rs:520-571`).
    BUG (line 538): checks `remainingCostUsd == 0 && paidInSecondary == 0` instead of `paidInCollateral == costAmount`. -/
def payForFeesExcludingFunding (st : CollProcState) (feeForPool feeForReceiver : Nat) : FeePayResult :=
  let res := doPayForCost st ((feeForPool + feeForReceiver) * st.outputPriceMin)
  let insolvent := res.remainingCostUsd != 0
  if res.remainingCostUsd == 0 && res.paidInSecondary == 0 then ⟨feeForPool, feeForReceiver, 0, false, insolvent, res.paidInCollateral⟩
  else ⟨res.paidInCollateral, 0, res.paidInSecondary, true, insolvent, res.paidInCollateral⟩
/-- Verbatim 1:1 `validate_market_balance_for_the_given_token` (`states/market/utils.rs:65-97`). -/
def validateMarketBalanceSplit (balance poolAmt claimableFee swapImpact collateralSum : Nat) : Bool :=
  balance ≥ poolAmt + claimableFee + swapImpact && balance ≥ collateralSum
/-! ### CONCRETE COUNTEREXAMPLES (`collateral_processor.rs:171-175, 538-547`) -/
/-- **COUNTEREXAMPLE 1 (`SPO-4`: Floor Truncation in `do_pay_for_cost`)** (`collateral_processor.rs:171-175, 209`). -/
theorem counterexample_do_pay_for_cost_floor_truncation :
    let res := doPayForCost ⟨0, 0, 100, 10^14, 10^17⟩ (500 * 10^14)
    res.paidInCollateral = 100 ∧ res.paidInCollateral < 500 ∧
    res.paidInSecondary = 0 ∧ res.remainingCostUsd = 0 := by decide
/-- **COUNTEREXAMPLE 2 (`SPO-4` / `SPO-6`: Unbacked Fee Inflation & Liquidation DoS)** (`collateral_processor.rs:538-547`). -/
theorem counterexample_unbacked_fee_inflation :
    let res := payForFeesExcludingFunding ⟨0, 0, 100, 10^14, 10^17⟩ 300 200
    res.poolCreditCollateral + res.receiverCreditCollateral = 500 ∧
    res.collateralDeducted = 100 ∧ res.feesCleared = false ∧ res.insolvent = false ∧
    validateMarketBalanceSplit (10000 + 1100) (10000 + 300) 200 0 1000 = true ∧
    (10000 + 1100 < (10000 + 300) + 200 + 1000) ∧
    validateMarketBalanceSplit (10000 + 100) (10000 + 300) 200 0 0 = false := by decide
/-! ### Proved Soundness Properties of Core Perps Math -/
theorem increase_rounding_favors_pool (sizeDeltaUsd : Nat) (p : Price) (hp : p.isValid = true) :
    increaseSizeDeltaInTokens true sizeDeltaUsd p * p.max ≤ sizeDeltaUsd ∧
    sizeDeltaUsd ≤ increaseSizeDeltaInTokens false sizeDeltaUsd p * p.min := by
  simp [Price.isValid] at hp; obtain ⟨⟨hMinPos, _⟩, _⟩ := hp
  constructor
  · simp [increaseSizeDeltaInTokens, Price.pick]; exact Nat.div_mul_le_self sizeDeltaUsd p.max
  · simp [increaseSizeDeltaInTokens, Price.pick, ceilDiv, Nat.ne_of_gt hMinPos]
    have hdm := Nat.div_add_mod (sizeDeltaUsd + p.min - 1) p.min
    have hmod := Nat.mod_lt (sizeDeltaUsd + p.min - 1) hMinPos
    rw [Nat.mul_comm] at hdm; omega
theorem funding_rounding_sound (latest posFactor sizeUsd denom : Nat) (hd : denom > 0) :
    unpackFundingDelta latest posFactor sizeUsd denom false ≤
    unpackFundingDelta latest posFactor sizeUsd denom true := by
  simp only [unpackFundingDelta, ↓reduceIte, Bool.false_eq_true, ceilDiv, beq_iff_eq, Nat.ne_of_gt hd]
  apply Nat.div_le_div_right; omega
theorem pnl_price_unfavorable_for_trader (p : Price) (hp : p.isValid = true) :
    p.pickForPnl true false = p.min ∧ p.pickForPnl false false = p.max ∧ p.min ≤ p.max := by
  simp [Price.isValid] at hp; exact ⟨rfl, rfl, hp.2⟩
/-! ### Protocol State Model & Inductive Solvency Invariant -/
inductive ActionState where | pending | completed | cancelled deriving DecidableEq, Repr, Inhabited
structure MarketState where
  collateralMint : Pubkey
  vault : Pubkey
  poolAmount : Nat
  claimableFeePool : Nat
  collateralSum : Nat
  openInterestUsd : Nat
  openInterestTokens : Nat
  cumBorrowingFactor : Nat
  fundingFeePerSize : Nat
  deriving DecidableEq, Repr, Inhabited
structure PositionState where
  owner : Pubkey
  marketIdx : Nat
  isLong : Bool
  sizeInUsd : Nat
  sizeInTokens : Nat
  collateralAmount : Nat
  borrowingFactor : Nat
  fundingFeePerSize : Nat
  deriving DecidableEq, Repr, Inhabited
structure OrderState where
  owner : Pubkey
  marketIdx : Nat
  escrow : Pubkey
  state : ActionState
  collateralDelta : Nat
  sizeDeltaUsd : Nat
  builderFeeAmount : Nat
  deriving DecidableEq, Repr, Inhabited
structure PerpsState where
  storeAuth : Pubkey
  orderKeeper : Pubkey
  markets : Nat → Option MarketState
  positions : Nat → Option PositionState
  orders : Nat → Option OrderState
  tokens : TokenState
def PerpsState.setMarket (s : PerpsState) (idx : Nat) (m : MarketState) : PerpsState :=
  { s with markets := fun j => if j == idx then some m else s.markets j }
def PerpsState.setPosition (s : PerpsState) (idx : Nat) (p : PositionState) : PerpsState :=
  { s with positions := fun j => if j == idx then some p else s.positions j }
def PerpsState.setOrder (s : PerpsState) (idx : Nat) (o : OrderState) : PerpsState :=
  { s with orders := fun j => if j == idx then some o else s.orders j }
def MarketInv (s : PerpsState) (m : MarketState) : Prop :=
  (∃ mint, s.tokens.mints m.collateralMint = some mint ∧ mint.programKind = .splToken) ∧
  (∃ v, s.tokens.accounts m.vault = some v ∧ v.mint = m.collateralMint ∧
        v.owner = s.storeAuth ∧ v.amount ≥ m.poolAmount + m.claimableFeePool + m.collateralSum)
def OrderInv (s : PerpsState) (o : OrderState) : Prop :=
  ∃ e, s.tokens.accounts o.escrow = some e ∧ e.amount ≥ o.builderFeeAmount
def PositionInv (s : PerpsState) (p : PositionState) : Prop :=
  (p.sizeInUsd = 0 ↔ p.sizeInTokens = 0) ∧
  ∀ m, s.markets p.marketIdx = some m →
    p.borrowingFactor ≤ m.cumBorrowingFactor ∧ p.fundingFeePerSize ≤ m.fundingFeePerSize
def GlobalInv (s : PerpsState) : Prop :=
  (∀ idx m, s.markets idx = some m → MarketInv s m) ∧
  (∀ idx o, s.orders idx = some o → OrderInv s o) ∧
  (∀ idx p, s.positions idx = some p → PositionInv s p)
def DisjointAccounts (s : PerpsState) (skipMkt skipOrd : Option Nat) (pk : Pubkey) : Prop :=
  (∀ j m, skipMkt ≠ some j → s.markets j = some m → m.vault ≠ pk) ∧
  (∀ j o, skipOrd ≠ some j → s.orders j = some o → o.escrow ≠ pk)
/-! ### Four Core Protocol Transitions -/
def stepCreateOrder (s : PerpsState) (mktIdx ordIdx : Nat)
    (ownerPk srcPk escrowPk : Pubkey) (collDelta sizeDelta : Nat) : Except GmxError PerpsState :=
  match s.markets mktIdx with
  | none => .error .accountNotFound
  | some m =>
    if (s.orders ordIdx).isSome then .error .invalidOrderState
    else if srcPk = escrowPk then .error .tokenError
    else match s.tokens.mints m.collateralMint with
    | none => .error .accountNotFound
    | some mint =>
      if mint.programKind ≠ .splToken then .error .tokenError
      else match transferChecked s.tokens .splToken srcPk m.collateralMint escrowPk ownerPk true collDelta mint.decimals with
      | .error _ => .error .tokenError
      | .ok out => .ok ({ (s.setOrder ordIdx ⟨ownerPk, mktIdx, escrowPk, .pending, collDelta, sizeDelta, 0⟩) with tokens := out.newState })
def stepIncreasePosition (s : PerpsState) (ordIdx posIdx : Nat) (caller : Pubkey)
    (indexPrice : Price) (feePool feeRecv : Nat) : Except GmxError PerpsState :=
  if caller ≠ s.orderKeeper then .error .unauthorized
  else if !indexPrice.isValid then .error .invalidPrices
  else match s.orders ordIdx, s.positions posIdx with
  | some o, some p =>
    if o.state ≠ .pending then .error .invalidOrderState
    else if p.marketIdx ≠ o.marketIdx ∨ p.owner ≠ o.owner then .error .invalidPosition
    else match s.markets o.marketIdx with
    | none => .error .accountNotFound
    | some m =>
      if o.escrow = m.vault then .error .tokenError
      else match s.tokens.mints m.collateralMint with
      | none => .error .accountNotFound
      | some mint =>
        if mint.programKind ≠ .splToken then .error .tokenError
        else if o.collateralDelta < feePool + feeRecv then .error .insufficientCollateral
        else if o.sizeDeltaUsd = 0 then .error .invalidPosition
        else let sizeDeltaTok := increaseSizeDeltaInTokens p.isLong o.sizeDeltaUsd indexPrice
          if sizeDeltaTok = 0 then .error .invalidPosition
          else match transferChecked s.tokens .splToken o.escrow m.collateralMint m.vault o.escrow true o.collateralDelta mint.decimals with
          | .error _ => .error .tokenError
          | .ok out =>
            if out.amountDelivered ≠ o.collateralDelta then .error .tokenError
            else match out.newState.accounts o.escrow with
            | none => .error .accountNotFound
            | some e' =>
              if e'.amount < o.builderFeeAmount then .error .vaultInvariant
              else let netColl := o.collateralDelta - (feePool + feeRecv)
                let m' := { m with poolAmount := m.poolAmount + feePool, claimableFeePool := m.claimableFeePool + feeRecv, collateralSum := m.collateralSum + netColl, openInterestUsd := m.openInterestUsd + o.sizeDeltaUsd, openInterestTokens := m.openInterestTokens + sizeDeltaTok }
                let p' := { p with sizeInUsd := p.sizeInUsd + o.sizeDeltaUsd, sizeInTokens := p.sizeInTokens + sizeDeltaTok, collateralAmount := p.collateralAmount + netColl, borrowingFactor := m.cumBorrowingFactor, fundingFeePerSize := m.fundingFeePerSize }
                .ok ({ ((s.setMarket o.marketIdx m').setPosition posIdx p').setOrder ordIdx { o with state := .completed } with tokens := out.newState })
  | _, _ => .error .accountNotFound
def stepDecreasePosition (s : PerpsState) (ordIdx posIdx : Nat) (caller : Pubkey)
    (feePool feeRecv payoutToEscrow : Nat) : Except GmxError PerpsState :=
  if caller ≠ s.orderKeeper then .error .unauthorized
  else match s.orders ordIdx, s.positions posIdx with
  | some o, some p =>
    if o.state ≠ .pending then .error .invalidOrderState
    else if p.marketIdx ≠ o.marketIdx ∨ p.owner ≠ o.owner then .error .invalidPosition
    else if o.sizeDeltaUsd ≠ p.sizeInUsd ∨ p.sizeInUsd = 0 then .error .invalidPosition
    else match s.markets o.marketIdx with
    | none => .error .accountNotFound
    | some m =>
      if m.vault = o.escrow then .error .tokenError
      else if p.collateralAmount < feePool + feeRecv + payoutToEscrow then .error .insufficientCollateral
      else if m.collateralSum < p.collateralAmount then .error .vaultInvariant
      else match s.tokens.mints m.collateralMint with
      | none => .error .accountNotFound
      | some mint =>
        if mint.programKind ≠ .splToken then .error .tokenError
        else match transferChecked s.tokens .splToken m.vault m.collateralMint o.escrow s.storeAuth true payoutToEscrow mint.decimals with
        | .error _ => .error .tokenError
        | .ok out =>
          if out.amountDelivered ≠ payoutToEscrow then .error .tokenError
          else match out.newState.accounts m.vault with
          | none => .error .accountNotFound
          | some v' =>
            let m' := { m with poolAmount := m.poolAmount + feePool, claimableFeePool := m.claimableFeePool + feeRecv, collateralSum := m.collateralSum - p.collateralAmount, openInterestUsd := m.openInterestUsd - p.sizeInUsd, openInterestTokens := m.openInterestTokens - p.sizeInTokens }
            if v'.amount < m'.poolAmount + m'.claimableFeePool + m'.collateralSum then .error .vaultInvariant
            else let p' := { p with sizeInUsd := 0, sizeInTokens := 0, collateralAmount := 0, borrowingFactor := m.cumBorrowingFactor, fundingFeePerSize := m.fundingFeePerSize }
              .ok ({ ((s.setMarket o.marketIdx m').setPosition posIdx p').setOrder ordIdx { o with state := .completed } with tokens := out.newState })
  | _, _ => .error .accountNotFound
def stepCloseOrder (s : PerpsState) (ordIdx : Nat) (caller dstPk mintPk : Pubkey) : Except GmxError PerpsState :=
  match s.orders ordIdx with
  | none => .error .accountNotFound
  | some o =>
    if o.builderFeeAmount ≠ 0 then .error .unsettledBuilderFee
    else if caller ≠ o.owner ∧ (caller ≠ s.orderKeeper ∨ o.state = .pending) then .error .unauthorized
    else if o.escrow = dstPk then .error .tokenError
    else match s.tokens.accounts o.escrow, s.tokens.mints mintPk with
    | some e, some mint =>
      if mint.programKind ≠ .splToken then .error .tokenError
      else match transferChecked s.tokens .splToken o.escrow mintPk dstPk o.escrow true e.amount mint.decimals with
      | .error _ => .error .tokenError
      | .ok out => .ok ({ s with orders := fun j => if j == ordIdx then none else s.orders j, tokens := out.newState })
    | _, _ => .error .accountNotFound
/-! ### Security & Solvency Preservation Theorems -/
theorem order_no_replay {s : PerpsState} {ordIdx posIdx : Nat} {caller : Pubkey} {p : Price} {fp fr pay : Nat} {o : OrderState}
    (hOrd : s.orders ordIdx = some o) (hDone : o.state ≠ .pending) :
    (∀ s', stepIncreasePosition s ordIdx posIdx caller p fp fr ≠ .ok s') ∧
    (∀ s', stepDecreasePosition s ordIdx posIdx caller fp fr pay ≠ .ok s') := by
  constructor <;> intro s' hOk
  · unfold stepIncreasePosition at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; rw [hOrd] at hOk
    cases hp : s.positions posIdx <;> simp [hp, hDone] at hOk
  · unfold stepDecreasePosition at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; rw [hOrd] at hOk
    cases hp : s.positions posIdx <;> simp [hp, hDone] at hOk
theorem close_order_requires_settled_builder_fee {s : PerpsState} {ordIdx : Nat} {caller dstPk mintPk : Pubkey} {o : OrderState}
    (hOrd : s.orders ordIdx = some o) (hFee : o.builderFeeAmount ≠ 0) :
    stepCloseOrder s ordIdx caller dstPk mintPk = .error .unsettledBuilderFee := by
  simp [stepCloseOrder, hOrd, hFee]
theorem stepCreateOrder_preserves_inv {s s' : PerpsState} {mktIdx ordIdx : Nat} {ownerPk srcPk escrowPk : Pubkey} {collDelta sizeDelta : Nat}
    (hInv : GlobalInv s) (hDisjSrc : DisjointAccounts s none (some ordIdx) srcPk) (hDisjEsc : DisjointAccounts s none (some ordIdx) escrowPk)
    (hOk : stepCreateOrder s mktIdx ordIdx ownerPk srcPk escrowPk collDelta sizeDelta = .ok s') : GlobalInv s' := by
  unfold stepCreateOrder at hOk
  cases hm : s.markets mktIdx with | none => rw [hm] at hOk; cases hOk | some m =>
  rw [hm] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk
  cases hmint : s.tokens.mints m.collateralMint with | none => rw [hmint] at hOk; cases hOk | some mint =>
  rw [hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken srcPk m.collateralMint escrowPk ownerPk true collDelta mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk | ok out =>
  rw [ht] at hOk; dsimp only at hOk; cases hOk
  obtain ⟨hMints, hFrame, ⟨_, e', _, he', _, _, _⟩, _⟩ := transferChecked_props hNe ht
  refine ⟨?_, ?_, fun j pj hpj => hInv.2.2 j pj hpj⟩
  · intro j mj hmj; obtain ⟨hMI, v, hv, hvm, hvo, hva⟩ := hInv.1 j mj hmj
    have hFr := hFrame mj.vault (hDisjSrc.1 j mj (by simp) hmj) (hDisjEsc.1 j mj (by simp) hmj)
    exact ⟨by simpa [hMints] using hMI, v, by simpa [hFr] using hv, hvm, hvo, hva⟩
  · intro j oj hoj; simp only [PerpsState.setOrder] at hoj
    by_cases hj : j = ordIdx
    · cases hj; simp at hoj; subst hoj; exact ⟨e', he', Nat.zero_le _⟩
    · simp [hj] at hoj; obtain ⟨e, he, hge⟩ := hInv.2.1 j oj hoj
      have hFr := hFrame oj.escrow (hDisjSrc.2 j oj (fun h => hj (Option.some.inj h).symm) hoj) (hDisjEsc.2 j oj (fun h => hj (Option.some.inj h).symm) hoj)
      exact ⟨e, by simpa [hFr] using he, hge⟩
theorem stepIncreasePosition_preserves_inv {s s' : PerpsState} {ordIdx posIdx : Nat} {caller : Pubkey} {indexPrice : Price} {feePool feeRecv : Nat}
    (hInv : GlobalInv s) (hDisj : ∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
      DisjointAccounts s (some o.marketIdx) (some ordIdx) o.escrow ∧ DisjointAccounts s (some o.marketIdx) (some ordIdx) m.vault)
    (hOk : stepIncreasePosition s ordIdx posIdx caller indexPrice feePool feeRecv = .ok s') : GlobalInv s' := by
  unfold stepIncreasePosition at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ho : s.orders ordIdx with | none => rw [ho] at hOk; cases hOk | some o =>
  cases hp : s.positions posIdx with | none => rw [ho, hp] at hOk; cases hOk | some p =>
  rw [ho, hp] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPM, hOk⟩ := ite_err_eq_ok hOk
  have hPmkt : p.marketIdx = o.marketIdx := Classical.byContradiction fun h => hPM (Or.inl h)
  cases hm : s.markets o.marketIdx with | none => rw [hm] at hOk; cases hOk | some m =>
  rw [hm] at hOk; dsimp only at hOk; obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk
  cases hmint : s.tokens.mints m.collateralMint with | none => rw [hmint] at hOk; cases hOk | some mint =>
  rw [hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hCG, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hSN, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hTN, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken o.escrow m.collateralMint m.vault o.escrow true o.collateralDelta mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk | ok out =>
  rw [ht] at hOk; dsimp only at hOk; obtain ⟨hDeliv, hOk⟩ := ite_err_eq_ok hOk
  cases he' : out.newState.accounts o.escrow with | none => rw [he'] at hOk; cases hOk | some e' =>
  rw [he'] at hOk; dsimp only at hOk; obtain ⟨hEG, hOk⟩ := ite_err_eq_ok hOk; cases hOk
  obtain ⟨hDE, hDV⟩ := hDisj o m ho hm; obtain ⟨hMints, hFrame, ⟨v0, v', hv0, hv', hvAmt, hvM, hvO⟩, _⟩ := transferChecked_props hNe ht
  refine ⟨?_, ?_, ?_⟩
  · intro j mj hmj; simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hmj
    by_cases hj : j = o.marketIdx
    · cases hj; simp at hmj; subst hmj; obtain ⟨hMI, v, hv, hvm, hvo, hva⟩ := hInv.1 o.marketIdx m hm; rw [hv] at hv0; cases hv0
      exact ⟨by simpa [hMints] using hMI, v', hv', by simpa [hvM] using hvm, by simpa [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hvO] using hvo, by dsimp only; omega⟩
    · simp [hj] at hmj; obtain ⟨hMI, v, hv, hvm, hvo, hva⟩ := hInv.1 j mj hmj
      have hFr := hFrame mj.vault (hDE.1 j mj (fun h => hj (Option.some.inj h).symm) hmj) (hDV.1 j mj (fun h => hj (Option.some.inj h).symm) hmj)
      exact ⟨by simpa [hMints] using hMI, v, by simpa [hFr] using hv, hvm, by simpa [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] using hvo, hva⟩
  · intro j oj hoj; simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hoj
    by_cases hj : j = ordIdx
    · cases hj; simp at hoj; subst hoj; exact ⟨e', he', by dsimp only; omega⟩
    · simp [hj] at hoj; obtain ⟨e, he, hge⟩ := hInv.2.1 j oj hoj
      have hFr := hFrame oj.escrow (hDE.2 j oj (fun h => hj (Option.some.inj h).symm) hoj) (hDV.2 j oj (fun h => hj (Option.some.inj h).symm) hoj)
      exact ⟨e, by simpa [hFr] using he, hge⟩
  · intro j pj hpj; simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hpj
    by_cases hj : j = posIdx
    · cases hj; simp at hpj; subst hpj; refine ⟨by dsimp only; constructor <;> intro h <;> omega, fun m0 hm0 => ?_⟩
      simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hPmkt, beq_self_eq_true, ↓reduceIte] at hm0; cases hm0; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp [hj] at hpj; obtain ⟨hZ, hM⟩ := hInv.2.2 j pj hpj; refine ⟨hZ, fun m0 hm0 => ?_⟩
      simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hm0
      by_cases hjm : pj.marketIdx = o.marketIdx
      · simp [hjm] at hm0; subst hm0; exact hM m (by simpa [hjm] using hm)
      · simp [hjm] at hm0; exact hM m0 hm0
theorem stepDecreasePosition_preserves_inv {s s' : PerpsState} {ordIdx posIdx : Nat} {caller : Pubkey} {feePool feeRecv payoutToEscrow : Nat}
    (hInv : GlobalInv s) (hDisj : ∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
      DisjointAccounts s (some o.marketIdx) (some ordIdx) o.escrow ∧ DisjointAccounts s (some o.marketIdx) (some ordIdx) m.vault)
    (hOk : stepDecreasePosition s ordIdx posIdx caller feePool feeRecv payoutToEscrow = .ok s') : GlobalInv s' := by
  unfold stepDecreasePosition at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ho : s.orders ordIdx with | none => rw [ho] at hOk; cases hOk | some o =>
  cases hp : s.positions posIdx with | none => rw [ho, hp] at hOk; cases hOk | some p =>
  rw [ho, hp] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPM, hOk⟩ := ite_err_eq_ok hOk
  have hPmkt : p.marketIdx = o.marketIdx := Classical.byContradiction fun h => hPM (Or.inl h)
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hm : s.markets o.marketIdx with | none => rw [hm] at hOk; cases hOk | some m =>
  rw [hm] at hOk; dsimp only at hOk; obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hmint : s.tokens.mints m.collateralMint with | none => rw [hmint] at hOk; cases hOk | some mint =>
  rw [hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken m.vault m.collateralMint o.escrow s.storeAuth true payoutToEscrow mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk | ok out =>
  rw [ht] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hv' : out.newState.accounts m.vault with | none => rw [hv'] at hOk; cases hOk | some v' =>
  rw [hv'] at hOk; dsimp only at hOk; obtain ⟨hVG, hOk⟩ := ite_err_eq_ok hOk; cases hOk
  obtain ⟨hDE, hDV⟩ := hDisj o m ho hm; obtain ⟨hMints, hFrame, ⟨e0, e', he0, he', heAmt, _, _⟩, hSrcMeta⟩ := transferChecked_props hNe ht
  refine ⟨?_, ?_, ?_⟩
  · intro j mj hmj; simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hmj
    by_cases hj : j = o.marketIdx
    · cases hj; simp at hmj; subst hmj; obtain ⟨hMI, v, hv, hvm, hvo, _⟩ := hInv.1 o.marketIdx m hm; have ⟨hvM, hvO⟩ := hSrcMeta v v' hv hv'
      exact ⟨by simpa [hMints] using hMI, v', hv', by simpa [hvM] using hvm, by simpa [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hvO] using hvo, by dsimp only; omega⟩
    · simp [hj] at hmj; obtain ⟨hMI, v, hv, hvm, hvo, hva⟩ := hInv.1 j mj hmj
      have hFr := hFrame mj.vault (hDV.1 j mj (fun h => hj (Option.some.inj h).symm) hmj) (hDE.1 j mj (fun h => hj (Option.some.inj h).symm) hmj)
      exact ⟨by simpa [hMints] using hMI, v, by simpa [hFr] using hv, hvm, by simpa [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] using hvo, hva⟩
  · intro j oj hoj; simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hoj
    by_cases hj : j = ordIdx
    · cases hj; simp at hoj; subst hoj; obtain ⟨e, he, hge⟩ := hInv.2.1 ordIdx o ho; rw [he] at he0; cases he0; exact ⟨e', he', by dsimp only; omega⟩
    · simp [hj] at hoj; obtain ⟨e, he, hge⟩ := hInv.2.1 j oj hoj
      have hFr := hFrame oj.escrow (hDV.2 j oj (fun h => hj (Option.some.inj h).symm) hoj) (hDE.2 j oj (fun h => hj (Option.some.inj h).symm) hoj)
      exact ⟨e, by simpa [hFr] using he, hge⟩
  · intro j pj hpj; simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hpj
    by_cases hj : j = posIdx
    · cases hj; simp at hpj; subst hpj; refine ⟨by simp, fun m0 hm0 => ?_⟩
      simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hPmkt, beq_self_eq_true, ↓reduceIte] at hm0; cases hm0; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp [hj] at hpj; obtain ⟨hZ, hM⟩ := hInv.2.2 j pj hpj; refine ⟨hZ, fun m0 hm0 => ?_⟩
      simp only [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket] at hm0
      by_cases hjm : pj.marketIdx = o.marketIdx
      · simp [hjm] at hm0; subst hm0; exact hM m (by simpa [hjm] using hm)
      · simp [hjm] at hm0; exact hM m0 hm0
theorem stepCloseOrder_preserves_inv {s s' : PerpsState} {ordIdx : Nat} {caller dstPk mintPk : Pubkey} (hInv : GlobalInv s)
    (hDisj : ∀ o, s.orders ordIdx = some o → DisjointAccounts s none (some ordIdx) o.escrow ∧ DisjointAccounts s none (some ordIdx) dstPk)
    (hOk : stepCloseOrder s ordIdx caller dstPk mintPk = .ok s') : GlobalInv s' := by
  unfold stepCloseOrder at hOk
  cases ho : s.orders ordIdx with | none => rw [ho] at hOk; cases hOk | some o =>
  rw [ho] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk
  cases he : s.tokens.accounts o.escrow with | none => rw [he] at hOk; cases hOk | some e =>
  cases hmint : s.tokens.mints mintPk with | none => rw [he, hmint] at hOk; cases hOk | some mint =>
  rw [he, hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken o.escrow mintPk dstPk o.escrow true e.amount mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk | ok out =>
  rw [ht] at hOk; dsimp only at hOk; cases hOk; obtain ⟨hDE, hDD⟩ := hDisj o ho; obtain ⟨hMints, hFrame, _, _⟩ := transferChecked_props hNe ht
  refine ⟨?_, ?_, fun j pj hpj => hInv.2.2 j pj hpj⟩
  · intro j mj hmj; obtain ⟨hMI, v, hv, hvm, hvo, hva⟩ := hInv.1 j mj hmj
    have hFr := hFrame mj.vault (hDE.1 j mj (by simp) hmj) (hDD.1 j mj (by simp) hmj)
    exact ⟨by simpa [hMints] using hMI, v, by simpa [hFr] using hv, hvm, hvo, hva⟩
  · intro j oj hoj
    by_cases hj : j = ordIdx
    · cases hj; simp at hoj
    · simp [hj] at hoj; obtain ⟨ej, hej, hge⟩ := hInv.2.1 j oj hoj
      have hFr := hFrame oj.escrow (hDE.2 j oj (fun h => hj (Option.some.inj h).symm) hoj) (hDD.2 j oj (fun h => hj (Option.some.inj h).symm) hoj)
      exact ⟨ej, by simpa [hFr] using hej, hge⟩
end Solana.Protocols.GmxSolana.Perps
