/-
  Solana/Protocols/SaveSolend/Global.lean — Formal Verification of Save / Solend (v2.0.2)
  Program: `So1endDq2YkqhipRh3WViPa8hdiSpxWy6z3Z6tMCpAo` (Native Rust)
  Profile: Root `Cargo.toml:12-13` `[profile.release]` has `overflow-checks = true`.
  Source:  `/home/pgi/trading/audits/save-solend/token-lending/`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.SaveSolend

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk

def WAD : Nat := 1000000000000000000
def U64_MAX : Nat := 18446744073709551615
def MAX_BONUS_PCT : Nat := 25            -- `reserve.rs:33`
def LIQUIDATION_CLOSE_FACTOR : Nat := 20 -- `reserve.rs:24`
def MIN_CTOKEN_RATIO_PCT : Nat := 1      -- `processor.rs:3022`

theorem ite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {k : RuntimeResult α} {v : α}
    (h : (if P then Except.error e else k) = Except.ok v) : ¬P ∧ k = Except.ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

def divCeil (a b : Nat) : Nat := if b = 0 then 0 else (a + b - 1) / b

theorem divCeil_mul_ge {a b : Nat} (hb : b > 0) : divCeil a b * b ≥ a := by
  have hne : b ≠ 0 := Nat.ne_of_gt hb
  simp only [divCeil, hne, ↓reduceIte]
  have h1 := Nat.div_add_mod (a + b - 1) b; have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1; omega

/-! ### 1. CollateralExchangeRate & Rounding (`sdk/src/state/reserve.rs:198-219, 875-930`) -/

def exchangeRate (mintSupply totalLiq : Nat) : Nat :=
  if mintSupply = 0 ∨ totalLiq = 0 then WAD else (mintSupply * WAD) / totalLiq
def liqToColl (liq rate : Nat) : Nat := (liq * rate) / WAD
def collToLiq (coll rate : Nat) : Nat := if rate = 0 then 0 else (coll * WAD) / rate

/-- **Zero Round-Trip Extraction (Fixed Exchange Rate, `reserve.rs:904-929`)**:
    Depositing `liq` tokens at rate `r > 0` and immediately redeeming all minted cTokens
    at the same rate `r` yields `≤ liq` tokens. -/
theorem deposit_redeem_no_roundtrip_profit {liq rate : Nat} (hr : rate > 0) :
    collToLiq (liqToColl liq rate) rate ≤ liq := by
  have hne : rate ≠ 0 := Nat.ne_of_gt hr
  simp only [collToLiq, liqToColl, hne, ↓reduceIte]
  have h1 : (liq * rate) / WAD * WAD ≤ liq * rate := Nat.div_mul_le_self (liq * rate) WAD
  have h2 : ((liq * rate) / WAD * WAD) / rate ≤ (liq * rate) / rate := Nat.div_le_div_right h1
  have h3 : (liq * rate) / rate = liq := Nat.mul_div_cancel liq hr
  omega

/-- **Exchange-Rate Monotonicity under Deposit (`reserve.rs:198-207, 875-887`)**:
    Minting `c = liqToColl l (exchangeRate S L)` satisfies `(S + c) * L ≤ S * (L + l)`, so
    liquidity-per-cToken `(L + l) / (S + c) ≥ L / S` never decreases for existing holders. -/
theorem deposit_preserves_liq_per_ctoken {S L l : Nat} (hS : S > 0) (hL : L > 0) :
    let r := exchangeRate S L
    let c := liqToColl l r
    (S + c) * L ≤ S * (L + l) := by
  have hSne : S ≠ 0 := Nat.ne_of_gt hS
  have hLne : L ≠ 0 := Nat.ne_of_gt hL
  dsimp only [exchangeRate, liqToColl]
  simp only [hSne, hLne, or_self, ↓reduceIte]
  have h1 : (l * ((S * WAD) / L)) / WAD * WAD ≤ l * ((S * WAD) / L) :=
    Nat.div_mul_le_self _ WAD
  have h2 : ((S * WAD) / L) * L ≤ S * WAD := Nat.div_mul_le_self (S * WAD) L
  have h3 : l * (((S * WAD) / L) * L) ≤ l * (S * WAD) := Nat.mul_le_mul_left l h2
  have h4 : ((l * ((S * WAD) / L)) / WAD * L) * WAD ≤ (l * S) * WAD := by
    calc ((l * ((S * WAD) / L)) / WAD * L) * WAD
        = ((l * ((S * WAD) / L)) / WAD * WAD) * L := by rw [Nat.mul_right_comm]
      _ ≤ (l * ((S * WAD) / L)) * L := Nat.mul_le_mul_right L h1
      _ = l * (((S * WAD) / L) * L) := Nat.mul_assoc _ _ _
      _ ≤ l * (S * WAD) := h3
      _ = (l * S) * WAD := by rw [Nat.mul_assoc]
  have h5 : (l * ((S * WAD) / L)) / WAD * L ≤ l * S :=
    Nat.le_of_mul_le_mul_right h4 (by decide)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm S l]
  omega

/-- **Redeem Bounded by Exchange Rate (`reserve.rs:210-219`)**: `collToLiq c r * r ≤ c * WAD`. -/
theorem redeem_bounded_by_rate {c rate : Nat} (hr : rate > 0) :
    collToLiq c rate * rate ≤ c * WAD := by
  have hne : rate ≠ 0 := Nat.ne_of_gt hr
  simp only [collToLiq, hne, ↓reduceIte]
  exact Nat.div_mul_le_self (c * WAD) rate

/-! ### 2. Reserve, Obligation & World State (`reserve.rs`, `obligation.rs`, `processor.rs`) -/

structure ReserveState where
  availableAmount         : Nat
  borrowedAmount          : Nat
  accumulatedProtocolFees : Nat
  collateralMintSupply    : Nat
  attributedBorrowValue   : Nat
  flashLoanFeeWad         : Nat
  isStale                 : Bool
  deriving Repr, DecidableEq

/-- `reserve.rs:689-693`: `total_supply = available + borrowed - accumulated_protocol_fees`. -/
def ReserveState.totalSupply (r : ReserveState) : Nat :=
  r.availableAmount + r.borrowedAmount - r.accumulatedProtocolFees

structure ObligationState where
  depositedCollateral  : Nat
  borrowedAmount       : Nat
  depositedValue       : Nat
  borrowedValue        : Nat
  unhealthyBorrowValue : Nat
  closeable            : Bool
  deriving Repr, DecidableEq

structure SolendWorld where
  reserve            : ReserveState
  obligation         : ObligationState
  actualVaultBalance : Nat
  deriving Repr, DecidableEq

/-- **Global Solvency Invariant**: vault backing, protocol-fee bound, debt & collateral bounds,
    and `u64` range safety. -/
def GlobalInv (w : SolendWorld) : Prop :=
  w.actualVaultBalance ≥ w.reserve.availableAmount ∧
  w.reserve.accumulatedProtocolFees ≤ w.reserve.availableAmount + w.reserve.borrowedAmount ∧
  w.obligation.borrowedAmount ≤ w.reserve.borrowedAmount ∧
  w.obligation.depositedCollateral ≤ w.reserve.collateralMintSupply ∧
  w.reserve.availableAmount ≤ U64_MAX ∧
  w.reserve.collateralMintSupply ≤ U64_MAX

/-! ### 3. Core Instruction Transitions (`processor.rs`) -/

/-- `processor.rs:665-764`: `_deposit_reserve_liquidity` (guarded against `source == supply`). -/
def stepDepositLiquidity (w : SolendWorld) (liqAmt : Nat) (sourceEqSupply : Bool) :
    RuntimeResult SolendWorld :=
  if liqAmt = 0 then .error (.ProgramError 1)
  else if sourceEqSupply then .error (.ProgramError 2)
  else if w.reserve.isStale then .error (.ProgramError 3)
  else if w.reserve.availableAmount + liqAmt > U64_MAX then .error (.ProgramError 4)
  else
    let collAmt := liqToColl liqAmt (exchangeRate w.reserve.collateralMintSupply w.reserve.totalSupply)
    if w.reserve.collateralMintSupply + collAmt > U64_MAX then .error (.ProgramError 4)
    else .ok { w with
      reserve := { w.reserve with
        availableAmount := w.reserve.availableAmount + liqAmt
        collateralMintSupply := w.reserve.collateralMintSupply + collAmt
        isStale := true }
      actualVaultBalance := w.actualVaultBalance + liqAmt }

/-- `processor.rs:812-926`: `_redeem_reserve_collateral` (guarded against `dest == supply`). -/
def stepRedeemCollateral (w : SolendWorld) (collAmt : Nat) (destEqSupply : Bool) :
    RuntimeResult SolendWorld :=
  if collAmt = 0 then .error (.ProgramError 1)
  else if destEqSupply then .error (.ProgramError 2)
  else if w.reserve.isStale then .error (.ProgramError 3)
  else if collAmt > w.reserve.collateralMintSupply then .error (.ProgramError 4)
  else if w.reserve.collateralMintSupply - collAmt < w.obligation.depositedCollateral then
    .error (.ProgramError 5)
  else
    let rate := exchangeRate w.reserve.collateralMintSupply w.reserve.totalSupply
    if rate = 0 then .error (.ProgramError 4)
    else
      let liqAmt := collToLiq collAmt rate
      if liqAmt > w.reserve.availableAmount then .error (.ProgramError 6)
      else if w.reserve.availableAmount - liqAmt + w.reserve.borrowedAmount <
              w.reserve.accumulatedProtocolFees then .error (.ProgramError 4)
      else .ok { w with
        reserve := { w.reserve with
          availableAmount := w.reserve.availableAmount - liqAmt
          collateralMintSupply := w.reserve.collateralMintSupply - collAmt
          isStale := true }
        actualVaultBalance := w.actualVaultBalance - liqAmt }

/-- `processor.rs:2519-2597`: `process_redeem_fees`. -/
def stepRedeemFees (w : SolendWorld) : RuntimeResult SolendWorld :=
  if w.reserve.isStale then .error (.ProgramError 3)
  else
    let amt := min w.reserve.availableAmount w.reserve.accumulatedProtocolFees
    if amt = 0 then .error (.ProgramError 7)
    else .ok { w with
      reserve := { w.reserve with
        availableAmount := w.reserve.availableAmount - amt
        accumulatedProtocolFees := w.reserve.accumulatedProtocolFees - amt
        isStale := true }
      actualVaultBalance := w.actualVaultBalance - amt }

/-- `processor.rs:2630-2775, 3447-3474`: `_flash_borrow_reserve_liquidity`.
    Enforces `flash_loan_fee_wad ≠ U64_MAX`, top-level non-CPI (`isCpi = false`),
    unique matching `FlashRepayReserveLiquidity` (`foundUniqueRepay = true`), and `destEqSupply = false`. -/
def stepFlashBorrow (w : SolendWorld) (liqAmt : Nat)
    (destEqSupply isCpi foundUniqueRepay : Bool) : RuntimeResult SolendWorld :=
  if destEqSupply then .error (.ProgramError 2)
  else if w.reserve.flashLoanFeeWad = U64_MAX then .error (.ProgramError 8)
  else if isCpi then .error (.ProgramError 9)
  else if !foundUniqueRepay then .error (.ProgramError 10)
  else if liqAmt > w.reserve.availableAmount then .error (.ProgramError 6)
  else .ok { w with
    reserve := { w.reserve with
      availableAmount := w.reserve.availableAmount - liqAmt
      borrowedAmount := w.reserve.borrowedAmount + liqAmt
      isStale := true }
    actualVaultBalance := w.actualVaultBalance - liqAmt }

/-- `processor.rs:2812-2952`: `_flash_repay_reserve_liquidity`. -/
def stepFlashRepay (w : SolendWorld) (liqAmt borrowIdx currentIdx : Nat)
    (sourceEqSupply isCpi : Bool) : RuntimeResult SolendWorld :=
  if sourceEqSupply then .error (.ProgramError 2)
  else if isCpi then .error (.ProgramError 9)
  else if borrowIdx > currentIdx then .error (.ProgramError 11)
  else if w.reserve.availableAmount + liqAmt > U64_MAX then .error (.ProgramError 4)
  else if liqAmt > w.reserve.borrowedAmount then .error (.ProgramError 4)
  else if w.reserve.borrowedAmount - liqAmt < w.obligation.borrowedAmount then
    .error (.ProgramError 12)
  else .ok { w with
    reserve := { w.reserve with
      availableAmount := w.reserve.availableAmount + liqAmt
      borrowedAmount := w.reserve.borrowedAmount - liqAmt
      isStale := true }
    actualVaultBalance := w.actualVaultBalance + liqAmt }

/-- `processor.rs:2954-3043`: `process_forgive_debt`. Requires market owner signer,
    empty deposits, and enforces `total_supply' ≥ collateralMintSupply * 1%`. -/
def stepForgiveDebt (w : SolendWorld) (reqAmt : Nat) (isOwnerSigner : Bool) :
    RuntimeResult SolendWorld :=
  if !isOwnerSigner then .error (.ProgramError 13)
  else if w.reserve.isStale then .error (.ProgramError 3)
  else if w.obligation.depositedCollateral ≠ 0 then .error (.ProgramError 2)
  else
    let minTotalSupply := (w.reserve.collateralMintSupply * MIN_CTOKEN_RATIO_PCT) / 100
    if w.reserve.totalSupply < minTotalSupply then .error (.ProgramError 4)
    else
      let forgiveAmt := min reqAmt (min w.obligation.borrowedAmount (w.reserve.totalSupply - minTotalSupply))
      .ok { w with
        reserve := { w.reserve with
          borrowedAmount := w.reserve.borrowedAmount - forgiveAmt
          isStale := true }
        obligation := { w.obligation with
          borrowedAmount := w.obligation.borrowedAmount - forgiveAmt } }

/-- `processor.rs:2015-2225`: `_liquidate_obligation` (verbatim dual-unpack semantics!).
    Lines 2041 & 2069 unpack `repay_reserve` and `withdraw_reserve` independently;
    line 2184 packs `repay_reserve`, and line 2190-2199 packs the STALE `withdraw_reserve`
    when `withdrawAmt == obligation.depositedCollateral`! -/
def stepLiquidateVerbatim (w : SolendWorld) (repayAmt settleAmt withdrawAmt : Nat)
    (sameReserve : Bool) : RuntimeResult SolendWorld :=
  if w.reserve.isStale then .error (.ProgramError 3)
  else if w.obligation.depositedValue = 0 ∨ w.obligation.borrowedValue = 0 then .error (.ProgramError 2)
  else if w.obligation.borrowedValue < w.obligation.unhealthyBorrowValue ∧ !w.obligation.closeable then
    .error (.ProgramError 14)
  else if repayAmt = 0 ∨ withdrawAmt = 0 then .error (.ProgramError 15)
  else if settleAmt > w.obligation.borrowedAmount ∨ settleAmt > w.reserve.borrowedAmount then
    .error (.ProgramError 4)
  else if withdrawAmt > w.obligation.depositedCollateral then .error (.ProgramError 4)
  else if w.reserve.availableAmount + repayAmt > U64_MAX then .error (.ProgramError 4)
  else
    let rRepay : ReserveState := { w.reserve with
      availableAmount := w.reserve.availableAmount + repayAmt
      borrowedAmount := w.reserve.borrowedAmount - settleAmt
      isStale := true }
    let rFinal : ReserveState :=
      if sameReserve ∧ withdrawAmt = w.obligation.depositedCollateral then
        { w.reserve with
          attributedBorrowValue := w.reserve.attributedBorrowValue - w.obligation.depositedValue }
      else rRepay
    .ok {
      reserve := rFinal
      obligation := { w.obligation with
        borrowedAmount := w.obligation.borrowedAmount - settleAmt
        depositedCollateral := w.obligation.depositedCollateral - withdrawAmt }
      actualVaultBalance := w.actualVaultBalance + repayAmt }

/-- `processor.rs:3205-3272`: `process_donate_to_reserve` (verbatim stale-unpack semantics!).
    Line 3234 unpacks `reserve` BEFORE `_refresh_reserve_interest` (line 3256), then line 3269
    packs the stale `reserve` (with `+ donateAmt`), erasing `accruedInterest`! -/
def stepDonateVerbatim (w : SolendWorld) (donateAmt accruedInterest : Nat) :
    RuntimeResult SolendWorld :=
  if w.reserve.availableAmount + donateAmt > U64_MAX then .error (.ProgramError 4)
  else
    let r0 := w.reserve
    let _rRefreshed := { r0 with borrowedAmount := r0.borrowedAmount + accruedInterest }
    .ok { w with
      reserve := { r0 with availableAmount := r0.availableAmount + donateAmt, isStale := true }
      actualVaultBalance := w.actualVaultBalance + donateAmt }

/-! ### 4. Inductive Preservation Theorems (`SPO-1..SPO-8`) -/

theorem stepDepositLiquidity_preserves_inv {w w' : SolendWorld} {liqAmt : Nat} {srcEq : Bool}
    (hInv : GlobalInv w) (hOk : stepDepositLiquidity w liqAmt srcEq = .ok w') :
    GlobalInv w' ∧ w'.actualVaultBalance = w.actualVaultBalance + liqAmt := by
  unfold stepDepositLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hU1, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hU2, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hV, hF, hB, hC, hAmax, hCmax⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> dsimp [SolendWorld.reserve] <;> omega

theorem stepRedeemCollateral_preserves_inv {w w' : SolendWorld} {collAmt : Nat} {dstEq : Bool}
    (hInv : GlobalInv w) (hOk : stepRedeemCollateral w collAmt dstEq = .ok w') :
    GlobalInv w' ∧ w'.reserve.collateralMintSupply = w.reserve.collateralMintSupply - collAmt := by
  unfold stepRedeemCollateral at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC1, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hC2, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hL1, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hF1, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hV, hF, hB, hC, hAmax, hCmax⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> dsimp [SolendWorld.reserve] <;> omega

theorem stepRedeemFees_preserves_inv {w w' : SolendWorld} (hInv : GlobalInv w)
    (hOk : stepRedeemFees w = .ok w') :
    GlobalInv w' ∧ w'.reserve.totalSupply = w.reserve.totalSupply := by
  unfold stepRedeemFees at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hV, hF, hB, hC, hAmax, hCmax⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    dsimp [SolendWorld.reserve, ReserveState.totalSupply] <;> omega

/-- **Flash-Loan Atomicity Theorem (`processor.rs:2599-2952`)**:
    A valid top-level `FlashBorrow` followed by its matching `FlashRepay` preserves `GlobalInv`
    and restores `availableAmount`, `borrowedAmount`, and `actualVaultBalance` identically. -/
theorem flashloan_pair_atomicity {w w1 w2 : SolendWorld}
    {liqAmt borrowIdx currentIdx : Nat} {dstEq isCpi1 foundRepay srcEq isCpi2 : Bool}
    (hInv : GlobalInv w)
    (hB : stepFlashBorrow w liqAmt dstEq isCpi1 foundRepay = .ok w1)
    (hR : stepFlashRepay w1 liqAmt borrowIdx currentIdx srcEq isCpi2 = .ok w2) :
    GlobalInv w2 ∧ isCpi1 = false ∧ foundRepay = true ∧ isCpi2 = false ∧
    w2.reserve.availableAmount = w.reserve.availableAmount ∧
    w2.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w2.actualVaultBalance = w.actualVaultBalance := by
  unfold stepFlashBorrow at hB
  obtain ⟨_, hB⟩ := ite_err_eq_ok hB; obtain ⟨_, hB⟩ := ite_err_eq_ok hB
  obtain ⟨hNotC1, hB⟩ := ite_err_eq_ok hB; obtain ⟨hFound, hB⟩ := ite_err_eq_ok hB
  obtain ⟨hAvail, hB⟩ := ite_err_eq_ok hB
  injection hB with hw1; subst hw1
  unfold stepFlashRepay at hR
  obtain ⟨_, hR⟩ := ite_err_eq_ok hR; obtain ⟨hNotC2, hR⟩ := ite_err_eq_ok hR
  obtain ⟨_, hR⟩ := ite_err_eq_ok hR; obtain ⟨hU, hR⟩ := ite_err_eq_ok hR
  obtain ⟨_, hR⟩ := ite_err_eq_ok hR; obtain ⟨_, hR⟩ := ite_err_eq_ok hR
  injection hR with hw2; subst hw2
  have hC1 : isCpi1 = false := by cases isCpi1 <;> simp_all
  have hF1 : foundRepay = true := by cases foundRepay <;> simp_all
  have hC2 : isCpi2 = false := by cases isCpi2 <;> simp_all
  rcases hInv with ⟨hV, hF, hB0, hC0, hAmax, hCmax⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hC1, hF1, hC2, ?_, ?_, ?_⟩ <;>
    dsimp [SolendWorld.reserve] <;> omega

/-- **Forgive-Debt Floor Theorem (`processor.rs:3022-3040`)**:
    `process_forgive_debt` preserves `GlobalInv` and enforces the 1% minimum cToken ratio. -/
theorem stepForgiveDebt_preserves_inv {w w' : SolendWorld} {reqAmt : Nat} {isOwner : Bool}
    (hInv : GlobalInv w) (hOk : stepForgiveDebt w reqAmt isOwner = .ok w') :
    GlobalInv w' ∧
    w'.reserve.totalSupply ≥ (w'.reserve.collateralMintSupply * MIN_CTOKEN_RATIO_PCT) / 100 := by
  unfold stepForgiveDebt at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hMin, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hV, hF, hB, hC, hAmax, hCmax⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    dsimp [SolendWorld.reserve, ReserveState.totalSupply] at hMin ⊢ <;> omega

/-- **Liquidation LTV Safety (Distinct Reserves, `processor.rs:2117-2225`)**:
    When `repay_reserve ≠ withdraw_reserve` (`sameReserve = false`), `_liquidate_obligation`
    only succeeds on unhealthy or closeable obligations, preserves `GlobalInv`, and keeps
    `actualVaultBalance = availableAmount` exact. -/
theorem stepLiquidate_distinct_reserves_safe {w w' : SolendWorld}
    {repayAmt settleAmt withdrawAmt : Nat} (hInv : GlobalInv w)
    (hExact : w.actualVaultBalance = w.reserve.availableAmount)
    (hSettle : settleAmt ≤ repayAmt)
    (hOk : stepLiquidateVerbatim w repayAmt settleAmt withdrawAmt false = .ok w') :
    GlobalInv w' ∧
    (w.obligation.borrowedValue ≥ w.obligation.unhealthyBorrowValue ∨
     w.obligation.closeable = true) ∧
    w'.actualVaultBalance = w'.reserve.availableAmount ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount - settleAmt := by
  unfold stepLiquidateVerbatim at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hUnhealthy, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hS1, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hW1, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hU1, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hV, hF, hB, hC, hAmax, hCmax⟩
  have hLtv : w.obligation.borrowedValue ≥ w.obligation.unhealthyBorrowValue ∨
              w.obligation.closeable = true := by
    by_cases hc : w.obligation.closeable = true
    · exact Or.inr hc
    · left
      exact Nat.le_of_not_lt fun hlt =>
        hUnhealthy ⟨hlt, by cases hcb : w.obligation.closeable <;> simp_all⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hLtv, ?_, ?_⟩ <;> simp <;> omega

/-! ### 5. Concrete Lean 4 Counterexamples (REAL VULNERABILITIES) -/

/-- **VULNERABILITY 1 (HIGH — Permissionless Duplicate-Account Reserve Clobber)**:
    `token-lending/program/src/processor.rs:2041, 2069, 2182-2199` (`_liquidate_obligation`).
    When `repay_reserve == withdraw_reserve` and `withdraw_amount == collateral.deposited_amount`,
    line 2195 packs the STALE `withdraw_reserve` unpacked at line 2069, OVERWRITING line 2184's
    `repay_reserve.liquidity.repay(...)`:
    - `100` repaid tokens are transferred into the vault (`actualVaultBalance = 1100`),
      yet `reserve.availableAmount` stays `1000` (permanently trapped/unaccounted).
    - `obligation.borrowedAmount` drops to `0`, yet `reserve.borrowedAmount` stays `100`
      (permanent unbacked phantom debt inflating utilization & borrow rates).
    - `reserve.isStale` is reverted to `false`. -/
theorem counterexample_liquidate_same_reserve_clobber :
    ∃ (w w' : SolendWorld),
      GlobalInv w ∧
      w.actualVaultBalance = w.reserve.availableAmount ∧
      stepLiquidateVerbatim w 100 100 105 true = .ok w' ∧
      w'.actualVaultBalance = w'.reserve.availableAmount + 100 ∧
      w'.reserve.borrowedAmount = 100 ∧
      w'.obligation.borrowedAmount = 0 ∧
      w'.reserve.isStale = false := by
  let w : SolendWorld := {
    reserve := {
      availableAmount := 1000, borrowedAmount := 100, accumulatedProtocolFees := 0
      collateralMintSupply := 1100, attributedBorrowValue := 105
      flashLoanFeeWad := 3000000000000000, isStale := false }
    obligation := {
      depositedCollateral := 105, borrowedAmount := 100, depositedValue := 105
      borrowedValue := 100, unhealthyBorrowValue := 95, closeable := false }
    actualVaultBalance := 1000 }
  refine ⟨w, _, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp [w, GlobalInv, U64_MAX]
  omega

/-- **VULNERABILITY 2 (MEDIUM — Stale-Unpack Interest Clobber in `process_donate_to_reserve`)**:
    `token-lending/program/src/processor.rs:3234, 3256, 3269`.
    Unpacks `reserve` at line 3234 BEFORE `_refresh_reserve_interest` (line 3256), then packs
    the stale `reserve` at line 3269, erasing all `accruedInterest > 0` (even for `donateAmt = 0`). -/
theorem counterexample_donate_stale_unpack_clobber :
    ∃ (w w' : SolendWorld),
      GlobalInv w ∧
      stepDonateVerbatim w 0 50 = .ok w' ∧
      w'.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
      w'.reserve.borrowedAmount < w.reserve.borrowedAmount + 50 := by
  let w : SolendWorld := {
    reserve := {
      availableAmount := 1000, borrowedAmount := 500, accumulatedProtocolFees := 0
      collateralMintSupply := 1500, attributedBorrowValue := 0
      flashLoanFeeWad := 3000000000000000, isStale := false }
    obligation := {
      depositedCollateral := 0, borrowedAmount := 500, depositedValue := 0
      borrowedValue := 500, unhealthyBorrowValue := 400, closeable := false }
    actualVaultBalance := 1000 }
  refine ⟨w, _, ?_, rfl, rfl, by decide⟩
  dsimp [w, GlobalInv, U64_MAX]
  omega

end Solana.Protocols.SaveSolend
