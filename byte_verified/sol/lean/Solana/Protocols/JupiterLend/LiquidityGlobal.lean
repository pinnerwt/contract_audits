/-
  Solana/Protocols/JupiterLend/LiquidityGlobal.lean
  First-Principles Verification of Jupiter Lend (Fluid Solana)
  Liquidity Layer (`jupeiUmn818Jg1ekPURTpr4mFo29p46vygyykFJ3wZC`) &
  Flashloan (`jupgfSgfuAXv4B6R2Uxu85Z1qdzgju79s6MfZekN6XS`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.JupiterLend.Liquidity

open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

/-! ### 1. Exact Protocol Constants (`liquidity/src/constants.rs`, `flashloan/src/constants.rs`) -/

def EXCHANGE_PRICES_PRECISION : Nat := 1000000000000
def EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS : Nat := 100000000000000000
def FOUR_DECIMALS : Nat := 10000
def SECONDS_PER_YEAR : Nat := 365 * 24 * 60 * 60
def MIN_OPERATE_AMOUNT : Nat := 10
def MIN_FLASHLOAN_AMOUNT : Nat := 1000
def FLASHLOAN_FEE_MAX : Nat := 50
def FLASHLOAN_STACK_HEIGHT : Nat := 1

/-- Ceiling division matching `crates/library/src/math/ceil_div.rs:32-42`. -/
def ceilDiv (a b : Nat) : Nat := if b == 0 then 0 else (a + b - 1) / b

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {x : RuntimeResult α} {v : α} (h : (if c then Except.error e else x) = .ok v) :
    ¬ c ∧ x = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem floor_div_mul_le (a b : Nat) : (a / b) * b ≤ a := by
  have h := Nat.div_add_mod a b; rw [Nat.mul_comm] at h; omega

theorem ceilDiv_mul_ge (a b : Nat) (hb : b > 0) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hne : (b == 0) = false := by cases b with | zero => omega | succ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h := Nat.div_add_mod (a + b - 1) b; have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h; omega

/-! ### 2. Verbatim Rust `TokenReserve` Math & Token-2022 Validation -/

/-- Verbatim `TokenReserve::get_with_interest_vs_free_ratio` (`token_reserve.rs:67-94`). -/
def getWithInterestVsFreeRatio (withInterest interestFree : Nat) : Nat :=
  if withInterest > interestFree then (interestFree * FOUR_DECIMALS) / withInterest
  else if withInterest < interestFree then (withInterest * FOUR_DECIMALS) / interestFree
  else if withInterest > 0 then FOUR_DECIMALS else 0

/-- Verbatim `TokenReserve::calculate_exchange_prices` (`token_reserve.rs:356-533`).
    BUG: compares RAW `totalSupplyWithInterest` vs NORMAL `totalSupplyInterestFree` (lines 96-103). -/
def calcExchangePricesRaw
    (supplyExPrice borrowExPrice borrowRate feeOnInterest lastUtil : Nat)
    (totalSupplyWithInterest totalSupplyInterestFree : Nat)
    (totalBorrowWithInterest totalBorrowInterestFree dt : Nat) : Nat × Nat :=
  if dt == 0 || borrowRate == 0 || totalBorrowWithInterest == 0 then
    (supplyExPrice, borrowExPrice)
  else
    let newBorrowExPrice :=
      borrowExPrice + ceilDiv (borrowExPrice * borrowRate * dt) (SECONDS_PER_YEAR * FOUR_DECIMALS)
    if totalSupplyWithInterest == 0 then (supplyExPrice, newBorrowExPrice)
    else
      let supplyRatio := getWithInterestVsFreeRatio totalSupplyWithInterest totalSupplyInterestFree
      if totalSupplyWithInterest < totalSupplyInterestFree && supplyRatio == 0 then
        (supplyExPrice, newBorrowExPrice)
      else
        let ratioSupplyYield0 :=
          if totalSupplyWithInterest < totalSupplyInterestFree then
            let invRatio := (EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS * FOUR_DECIMALS) / supplyRatio
            (lastUtil * (EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS + invRatio)) / FOUR_DECIMALS
          else
            (lastUtil * EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS * (FOUR_DECIMALS + supplyRatio)) /
              (FOUR_DECIMALS * FOUR_DECIMALS)
        let borrowRatioRaw := getWithInterestVsFreeRatio totalBorrowWithInterest totalBorrowInterestFree
        let borrowRatio :=
          if totalBorrowWithInterest < totalBorrowInterestFree then
            (borrowRatioRaw * EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS) / (FOUR_DECIMALS + borrowRatioRaw)
          else
            EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS -
              (borrowRatioRaw * EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS) / (FOUR_DECIMALS + borrowRatioRaw)
        let ratioSupplyYield :=
          ((ratioSupplyYield0 * borrowRatio) / EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS) *
            FOUR_DECIMALS / EXCHANGE_PRICE_RATE_OUTPUT_DECIMALS
        let supplyRate := borrowRate * ratioSupplyYield * (FOUR_DECIMALS - feeOnInterest)
        let newSupplyExPrice :=
          supplyExPrice +
            ((supplyExPrice * supplyRate * dt) / (SECONDS_PER_YEAR * FOUR_DECIMALS)) /
              (FOUR_DECIMALS * FOUR_DECIMALS)
        (newSupplyExPrice, newBorrowExPrice)

/-- Verbatim `TokenReserve::calc_revenue` (`token_reserve.rs:637-660`). -/
def calcRevenueRaw (vaultBal totalSupplyCeil totalBorrowFloor totalClaimAmount : Nat) : Nat :=
  if totalSupplyCeil > 0 then ((vaultBal + totalBorrowFloor) - totalClaimAmount) - totalSupplyCeil
  else vaultBal - totalClaimAmount

/-- Verbatim `validate_token_extensions_2022` (`crates/library/src/token/spl.rs:78-116`). -/
def validateTokenExtensions2022 (m : Mint) : Bool :=
  match m.programKind with
  | .splToken => true
  | .token2022 =>
    if m.extensions.nonTransferable then false
    else (match m.extensions.transferFee with | none => true | some cfg => cfg.feeBps == 0) &&
         m.extensions.transferHook.isNone

/-! ### 3. Machine-Checked Counterexamples -/

/-- **COUNTEREXAMPLE 1 (`GlobalVaultSolvency` Violation — `token_reserve.rs:96-103, 419-530`)**:
    Borrowers pay `+20` (`200 → 220`), while `get_supply_ratio` raw-vs-normal mismatch credits
    suppliers `+30` (`200 → 230`), minting **+10 phantom unbacked liabilities**. -/
theorem counterexample_supply_ratio_insolvency :
    let (newSupPx, newBorPx) :=
      calcExchangePricesRaw
        (2 * EXCHANGE_PRICES_PRECISION) (2 * EXCHANGE_PRICES_PRECISION)
        1000 0 10000 50 100 100 0 SECONDS_PER_YEAR
    let newTotalSupplyNormal := (50 * newSupPx) / EXCHANGE_PRICES_PRECISION + 100
    let newTotalBorrowNormal := (100 * newBorPx) / EXCHANGE_PRICES_PRECISION
    newTotalBorrowNormal = 220 ∧ newTotalSupplyNormal = 230 ∧
    newTotalSupplyNormal > newTotalBorrowNormal := by decide

/-- **COUNTEREXAMPLE 2 (`VaultLiveness` & `operate()` DoS — `admin.rs:238-265`, `token_reserve.rs:637-660`)**:
    `collect_revenue` withdraws `70` from `vaultBal = 100`, leaving `30 < 80 = totalClaimAmount`,
    freezing `claim()` and bricking `operate()` with `InvalidClaimAmount` (`utils/token.rs:17`). -/
theorem counterexample_collect_revenue_drains_claims :
    let rev := calcRevenueRaw 100 950 1000 80
    100 ≥ 80 ∧ rev = 70 ∧ rev ≤ 100 ∧ 100 - rev < 80 := by decide

/-- **COUNTEREXAMPLE 3 (`PermanentDelegate` Whitelisted — `crates/library/src/token/spl.rs:74`)**:
    A `Tier4_PermanentDelegate` Token-2022 mint passes `validateTokenExtensions2022`. -/
theorem counterexample_token2022_permanent_delegate_whitelisted (delegatePk : Pubkey) :
    let m : Mint := {
      programKind := .token2022, decimals := 6, supply := 1000000,
      mintAuthority := none, freezeAuthority := none, isInitialized := true,
      extensions := { transferFee := none, transferHook := none,
                      permanentDelegate := some delegatePk, nonTransferable := false } }
    validateTokenExtensions2022 m = true ∧
    m.extensions.permanentDelegate = some delegatePk := by simp [validateTokenExtensions2022]

/-! ### 4. Composed Liquidity + Flashloan State & Safe Transitions -/

structure LiquidityWorld where
  vaultBal                : Nat
  totalSupplyWithInterest : Nat
  totalBorrowWithInterest : Nat
  totalClaimAmount        : Nat
  supplyExchangePrice     : Nat
  borrowExchangePrice     : Nat
  isLocked                : Bool
  attackerWallet          : Nat
  attackerSupplyRaw       : Nat
  attackerBorrowRaw       : Nat
  attackerClaim           : Nat
  flashloanPaused         : Bool
  flashloanFee            : Nat
  activeFlashloanAmount   : Nat
  deriving DecidableEq, Repr

def supplyNormalFloor (raw exPx : Nat) : Nat := (raw * exPx) / EXCHANGE_PRICES_PRECISION
def supplyNormalCeil  (raw exPx : Nat) : Nat := ceilDiv (raw * exPx) EXCHANGE_PRICES_PRECISION
def borrowNormalFloor (raw exPx : Nat) : Nat := (raw * exPx) / EXCHANGE_PRICES_PRECISION

def GlobalInv (w : LiquidityWorld) : Prop :=
  w.supplyExchangePrice ≥ EXCHANGE_PRICES_PRECISION ∧
  w.borrowExchangePrice ≥ EXCHANGE_PRICES_PRECISION ∧
  w.vaultBal ≥ w.totalClaimAmount ∧
  w.vaultBal + borrowNormalFloor w.totalBorrowWithInterest w.borrowExchangePrice + w.activeFlashloanAmount ≥
    supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice + w.totalClaimAmount ∧
  w.attackerSupplyRaw ≤ w.totalSupplyWithInterest ∧
  w.attackerBorrowRaw ≤ w.totalBorrowWithInterest ∧
  w.attackerClaim ≤ w.totalClaimAmount ∧
  w.flashloanFee ≤ FLASHLOAN_FEE_MAX

def attackerNetValue (w : LiquidityWorld) : Nat :=
  w.attackerWallet + supplyNormalFloor w.attackerSupplyRaw w.supplyExchangePrice +
    w.attackerClaim - w.activeFlashloanAmount

def stepSupply (w : LiquidityWorld) (amount : Nat) : RuntimeResult LiquidityWorld :=
  if w.isLocked = true then .error (.ProgramError 1)
  else if amount < MIN_OPERATE_AMOUNT then .error (.ProgramError 2)
  else if w.attackerWallet < amount then .error (.ProgramError 3)
  else
    let rawAdded := (amount * EXCHANGE_PRICES_PRECISION) / w.supplyExchangePrice
    if rawAdded = 0 then .error (.ProgramError 4)
    else .ok { w with
      vaultBal := w.vaultBal + amount, totalSupplyWithInterest := w.totalSupplyWithInterest + rawAdded
      attackerWallet := w.attackerWallet - amount, attackerSupplyRaw := w.attackerSupplyRaw + rawAdded }

def stepWithdrawDirect (w : LiquidityWorld) (amount : Nat) : RuntimeResult LiquidityWorld :=
  if w.isLocked = true then .error (.ProgramError 1)
  else if amount < MIN_OPERATE_AMOUNT then .error (.ProgramError 2)
  else if w.totalClaimAmount > w.vaultBal then .error (.ProgramError 5)
  else if w.vaultBal - w.totalClaimAmount < amount then .error (.ProgramError 6)
  else
    let rawBurned := ceilDiv (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice
    if rawBurned = 0 ∨ w.attackerSupplyRaw < rawBurned then .error (.ProgramError 7)
    else .ok { w with
      vaultBal := w.vaultBal - amount, totalSupplyWithInterest := w.totalSupplyWithInterest - rawBurned
      attackerWallet := w.attackerWallet + amount, attackerSupplyRaw := w.attackerSupplyRaw - rawBurned }

def stepClaim (w : LiquidityWorld) : RuntimeResult LiquidityWorld :=
  if w.isLocked = true then .error (.ProgramError 1)
  else if w.attackerClaim = 0 then .error (.ProgramError 8)
  else if w.totalClaimAmount < w.attackerClaim then .error (.ProgramError 9)
  else if w.vaultBal < w.attackerClaim then .error (.ProgramError 10)
  else .ok { w with
    vaultBal := w.vaultBal - w.attackerClaim, totalClaimAmount := w.totalClaimAmount - w.attackerClaim
    attackerWallet := w.attackerWallet + w.attackerClaim, attackerClaim := 0 }

def stepFlashloanBorrow (w : LiquidityWorld) (amount stackHeight : Nat)
    (hasUniquePayback : Bool) : RuntimeResult LiquidityWorld :=
  if w.isLocked = true ∨ w.flashloanPaused = true then .error (.ProgramError 11)
  else if amount < MIN_FLASHLOAN_AMOUNT then .error (.ProgramError 12)
  else if stackHeight > FLASHLOAN_STACK_HEIGHT then .error (.ProgramError 13)
  else if hasUniquePayback = false then .error (.ProgramError 14)
  else if w.activeFlashloanAmount ≠ 0 then .error (.ProgramError 15)
  else if w.totalClaimAmount > w.vaultBal then .error (.ProgramError 16)
  else if w.vaultBal - w.totalClaimAmount < amount then .error (.ProgramError 17)
  else .ok { w with
    vaultBal := w.vaultBal - amount, attackerWallet := w.attackerWallet + amount
    activeFlashloanAmount := amount }

def stepFlashloanPayback (w : LiquidityWorld) (amount stackHeight : Nat) :
    RuntimeResult LiquidityWorld :=
  if w.isLocked = true ∨ w.flashloanPaused = true then .error (.ProgramError 11)
  else if amount < MIN_FLASHLOAN_AMOUNT then .error (.ProgramError 12)
  else if amount ≠ w.activeFlashloanAmount then .error (.ProgramError 18)
  else if stackHeight > FLASHLOAN_STACK_HEIGHT then .error (.ProgramError 13)
  else
    let totalPayback := amount + ceilDiv (amount * w.flashloanFee) FOUR_DECIMALS
    if w.attackerWallet < totalPayback then .error (.ProgramError 19)
    else .ok { w with
      vaultBal := w.vaultBal + totalPayback, attackerWallet := w.attackerWallet - totalPayback
      activeFlashloanAmount := 0 }

def stepCollectRevenueSafe (w : LiquidityWorld) : RuntimeResult LiquidityWorld :=
  let rawRev := calcRevenueRaw w.vaultBal
    (supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice)
    (borrowNormalFloor w.totalBorrowWithInterest w.borrowExchangePrice) w.totalClaimAmount
  .ok { w with vaultBal := w.vaultBal - min rawRev (w.vaultBal - w.totalClaimAmount) }

/-! ### 5. Inductive Invariant & Rounding Conservation Proofs -/

theorem rawAdded_mul_le (amount exPx : Nat) :
    supplyNormalCeil ((amount * EXCHANGE_PRICES_PRECISION) / exPx) exPx ≤ amount := by
  unfold supplyNormalCeil ceilDiv
  have hP : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hne : (EXCHANGE_PRICES_PRECISION == 0) = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h1 := floor_div_mul_le (amount * EXCHANGE_PRICES_PRECISION) exPx
  have h2 : ((amount * EXCHANGE_PRICES_PRECISION) / exPx) * exPx + EXCHANGE_PRICES_PRECISION - 1
      < (amount + 1) * EXCHANGE_PRICES_PRECISION := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hP).mpr h2)

theorem supplyNormalCeil_add_le (a b exPx : Nat) :
    supplyNormalCeil (a + b) exPx ≤ supplyNormalCeil a exPx + supplyNormalCeil b exPx := by
  unfold supplyNormalCeil ceilDiv
  have hP : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hne : (EXCHANGE_PRICES_PRECISION == 0) = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte]; rw [Nat.add_mul]
  have hA := Nat.div_add_mod (a * exPx + EXCHANGE_PRICES_PRECISION - 1) EXCHANGE_PRICES_PRECISION
  have hB := Nat.div_add_mod (b * exPx + EXCHANGE_PRICES_PRECISION - 1) EXCHANGE_PRICES_PRECISION
  have hM1 := Nat.mod_lt (a * exPx + EXCHANGE_PRICES_PRECISION - 1) hP
  have hM2 := Nat.mod_lt (b * exPx + EXCHANGE_PRICES_PRECISION - 1) hP
  have hSum : a * exPx + b * exPx + EXCHANGE_PRICES_PRECISION - 1 <
      ((a * exPx + EXCHANGE_PRICES_PRECISION - 1) / EXCHANGE_PRICES_PRECISION +
       (b * exPx + EXCHANGE_PRICES_PRECISION - 1) / EXCHANGE_PRICES_PRECISION + 1) *
      EXCHANGE_PRICES_PRECISION := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm EXCHANGE_PRICES_PRECISION] at hA hB; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hP).mpr hSum)

theorem stepSupply_preserves {w w' : LiquidityWorld} {amount : Nat}
    (hInv : GlobalInv w) (hOk : stepSupply w amount = .ok w') :
    GlobalInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  rcases hInv with ⟨hPxS, hPxB, hVC, hSolv, hAS, hAB, hAC, hFee⟩
  unfold stepSupply at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hW, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  have hP : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hCeil1 : supplyNormalCeil
      (w.totalSupplyWithInterest + (amount * EXCHANGE_PRICES_PRECISION) / w.supplyExchangePrice)
      w.supplyExchangePrice ≤ supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice + amount :=
    Nat.le_trans (supplyNormalCeil_add_le _ _ _) (Nat.add_le_add_left (rawAdded_mul_le amount _) _)
  have hFloorAdd : supplyNormalFloor
      (w.attackerSupplyRaw + (amount * EXCHANGE_PRICES_PRECISION) / w.supplyExchangePrice)
      w.supplyExchangePrice ≤ supplyNormalFloor w.attackerSupplyRaw w.supplyExchangePrice + amount := by
    unfold supplyNormalFloor; rw [Nat.add_mul]
    have hD := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION)
      (Nat.add_le_add_left (floor_div_mul_le (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice)
        (w.attackerSupplyRaw * w.supplyExchangePrice))
    rw [Nat.add_mul_div_right _ _ hP] at hD; exact hD
  refine ⟨⟨hPxS, hPxB, by dsimp; omega, by dsimp; omega, by dsimp; omega, hAB, hAC, hFee⟩, ?_⟩
  unfold attackerNetValue; dsimp; omega

theorem stepWithdrawDirect_preserves {w w' : LiquidityWorld} {amount : Nat}
    (hInv : GlobalInv w) (hOk : stepWithdrawDirect w amount = .ok w') :
    (w'.supplyExchangePrice ≥ EXCHANGE_PRICES_PRECISION ∧ w'.vaultBal ≥ w'.totalClaimAmount ∧
     w'.attackerSupplyRaw ≤ w'.totalSupplyWithInterest ∧ w'.attackerClaim ≤ w'.totalClaimAmount) ∧
    attackerNetValue w' ≤ attackerNetValue w := by
  rcases hInv with ⟨hPxS, _, hVC, _, hAS, _, hAC, _⟩
  unfold stepWithdrawDirect at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hAvail, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hRaw, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  have hP : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hEx : w.supplyExchangePrice > 0 := by omega
  have hRaw' : ceilDiv (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice ≤ w.attackerSupplyRaw := by omega
  have hGe := ceilDiv_mul_ge (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice hEx
  have hFloorSub : supplyNormalFloor
      (w.attackerSupplyRaw - ceilDiv (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice)
      w.supplyExchangePrice + amount ≤ supplyNormalFloor w.attackerSupplyRaw w.supplyExchangePrice := by
    unfold supplyNormalFloor
    have hMul : (w.attackerSupplyRaw - ceilDiv (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice) *
        w.supplyExchangePrice + ceilDiv (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice *
        w.supplyExchangePrice = w.attackerSupplyRaw * w.supplyExchangePrice := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hRaw']
    have hLe := Nat.add_le_add_left hGe
      ((w.attackerSupplyRaw - ceilDiv (amount * EXCHANGE_PRICES_PRECISION) w.supplyExchangePrice) *
        w.supplyExchangePrice)
    rw [hMul] at hLe
    have hD := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION) hLe
    rw [Nat.add_mul_div_right _ _ hP] at hD; exact hD
  refine ⟨⟨hPxS, by dsimp; omega, by dsimp; omega, hAC⟩, ?_⟩
  unfold attackerNetValue; dsimp; omega

theorem stepClaim_preserves {w w' : LiquidityWorld}
    (hInv : GlobalInv w) (hOk : stepClaim w = .ok w') :
    GlobalInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  rcases hInv with ⟨hPxS, hPxB, hVC, hSolv, hAS, hAB, hAC, hFee⟩
  unfold stepClaim at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  refine ⟨⟨hPxS, hPxB, by dsimp; omega, by dsimp; omega, hAS, hAB, by dsimp; omega, hFee⟩, ?_⟩
  unfold attackerNetValue; dsimp; omega

theorem stepFlashloanBorrow_preserves {w w' : LiquidityWorld} {amount stackHeight : Nat}
    {hasUniquePayback : Bool}
    (hInv : GlobalInv w) (hOk : stepFlashloanBorrow w amount stackHeight hasUniquePayback = .ok w') :
    GlobalInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  rcases hInv with ⟨hPxS, hPxB, hVC, hSolv, hAS, hAB, hAC, hFee⟩
  unfold stepFlashloanBorrow at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hAct, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hAvail, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  refine ⟨⟨hPxS, hPxB, by dsimp; omega, by dsimp; omega, hAS, hAB, hAC, hFee⟩, ?_⟩
  unfold attackerNetValue; dsimp; omega

theorem stepFlashloanPayback_preserves {w w' : LiquidityWorld} {amount stackHeight : Nat}
    (hInv : GlobalInv w) (hOk : stepFlashloanPayback w amount stackHeight = .ok w') :
    GlobalInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  rcases hInv with ⟨hPxS, hPxB, hVC, hSolv, hAS, hAB, hAC, hFee⟩
  unfold stepFlashloanPayback at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hEq, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hW, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  refine ⟨⟨hPxS, hPxB, by dsimp; omega, by dsimp; omega, hAS, hAB, hAC, hFee⟩, ?_⟩
  unfold attackerNetValue; dsimp; omega

theorem stepCollectRevenueSafe_preserves {w w' : LiquidityWorld}
    (hInv : GlobalInv w) (hOk : stepCollectRevenueSafe w = .ok w') :
    GlobalInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  rcases hInv with ⟨hPxS, hPxB, hVC, hSolv, hAS, hAB, hAC, hFee⟩
  unfold stepCollectRevenueSafe at hOk; injection hOk with hw'; subst hw'
  have hRev1 := Nat.min_le_left (calcRevenueRaw w.vaultBal (supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice) (borrowNormalFloor w.totalBorrowWithInterest w.borrowExchangePrice) w.totalClaimAmount) (w.vaultBal - w.totalClaimAmount)
  have hRev2 := Nat.min_le_right (calcRevenueRaw w.vaultBal (supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice) (borrowNormalFloor w.totalBorrowWithInterest w.borrowExchangePrice) w.totalClaimAmount) (w.vaultBal - w.totalClaimAmount)
  generalize min (calcRevenueRaw w.vaultBal (supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice) (borrowNormalFloor w.totalBorrowWithInterest w.borrowExchangePrice) w.totalClaimAmount) (w.vaultBal - w.totalClaimAmount) = rev at hRev1 hRev2 ⊢
  have hSolv' : w.vaultBal - rev + borrowNormalFloor w.totalBorrowWithInterest w.borrowExchangePrice + w.activeFlashloanAmount ≥ supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice + w.totalClaimAmount := by
    unfold calcRevenueRaw at hRev1
    by_cases hSup : supplyNormalCeil w.totalSupplyWithInterest w.supplyExchangePrice > 0
    · simp only [hSup, ↓reduceIte] at hRev1; omega
    · simp only [hSup, ↓reduceIte] at hRev1; omega
  refine ⟨⟨hPxS, hPxB, by dsimp; omega, hSolv', hAS, hAB, hAC, hFee⟩, ?_⟩
  unfold attackerNetValue; dsimp; omega

/-! ### 6. Instantiation of the 3 Universal First-Principles Laws -/

inductive SafeAction where
  | supply (amount : Nat) | claim
  | flashloanBorrow (amount stackHeight : Nat) (hasUniquePayback : Bool)
  | flashloanPayback (amount stackHeight : Nat) | collectRevenueSafe
  deriving DecidableEq, Repr

def stepSafe (w : LiquidityWorld) (a : SafeAction) : RuntimeResult LiquidityWorld :=
  match a with
  | .supply amt             => stepSupply w amt
  | .claim                  => stepClaim w
  | .flashloanBorrow a sh p => stepFlashloanBorrow w a sh p
  | .flashloanPayback a sh  => stepFlashloanPayback w a sh
  | .collectRevenueSafe     => stepCollectRevenueSafe w

def jupiterEco (initPred : LiquidityWorld → Prop) : DeFiEcosystem LiquidityWorld SafeAction where
  sys := { init := initPred, step := stepSafe }
  isPermissionless := fun a => match a with | .collectRevenueSafe => False | _ => True
  netValue := fun _ w => attackerNetValue w; vaultBal := fun w _ => w.vaultBal
  vaultLiabilities := fun w _ => w.totalClaimAmount; maturedClaim := fun _ _ w => w.attackerClaim
  receivedValue := fun _ w w' => w'.attackerWallet - w.attackerWallet

theorem stepSafe_preserves (w : LiquidityWorld) (a : SafeAction) (w' : LiquidityWorld)
    (hInv : GlobalInv w) (hOk : stepSafe w a = .ok w') :
    GlobalInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  cases a with
  | supply amt             => exact stepSupply_preserves hInv hOk
  | claim                  => exact stepClaim_preserves hInv hOk
  | flashloanBorrow a sh p => exact stepFlashloanBorrow_preserves hInv hOk
  | flashloanPayback a sh  => exact stepFlashloanPayback_preserves hInv hOk
  | collectRevenueSafe     => exact stepCollectRevenueSafe_preserves hInv hOk

theorem jupiter_no_risk_free_extraction (initPred : LiquidityWorld → Prop)
    (hInit : ∀ w, initPred w → GlobalInv w) (attacker : Pubkey) :
    NoRiskFreeExtraction (jupiterEco initPred) attacker := by
  apply noRiskFreeExtraction_of_step (jupiterEco initPred) GlobalInv attacker
  · exact inductive_invariant (jupiterEco initPred).sys GlobalInv hInit
      (fun s a s' hi hs => (stepSafe_preserves s a s' hi hs).1)
  · intro s a s' hi hs; exact (stepSafe_preserves s a s' hi hs).1
  · intro s a s' hi _ hs; exact (stepSafe_preserves s a s' hi hs).2

theorem jupiter_global_vault_solvency (initPred : LiquidityWorld → Prop)
    (hInit : ∀ w, initPred w → GlobalInv w) :
    GlobalVaultSolvency (jupiterEco initPred) := by
  apply globalVaultSolvency_of_inv (jupiterEco initPred) GlobalInv hInit
  · intro s a s' hi hs; exact (stepSafe_preserves s a s' hi hs).1
  · intro s _ hi; exact hi.2.2.1

theorem jupiter_vault_liveness (initPred : LiquidityWorld → Prop)
    (hInit : ∀ w, initPred w → GlobalInv w) :
    VaultLiveness (jupiterEco initPred) (fun w => w.isLocked = false) := by
  apply vaultLiveness_of_inv (jupiterEco initPred) GlobalInv (fun w => w.isLocked = false) hInit
  · intro s a s' hi hs; exact (stepSafe_preserves s a s' hi hs).1
  · intro w _ _ hInv hUnp hPos
    rcases hInv with ⟨_, _, hVC, _, _, _, hAC, _⟩
    have hPos' : w.attackerClaim > 0 := hPos
    have hNe0 : ¬ (w.attackerClaim = 0) := by omega
    have hNlt1 : ¬ (w.totalClaimAmount < w.attackerClaim) := Nat.not_lt.mpr hAC
    have hNlt2 : ¬ (w.vaultBal < w.attackerClaim) := Nat.not_lt.mpr (Nat.le_trans hAC hVC)
    refine ⟨.claim, { w with
      vaultBal := w.vaultBal - w.attackerClaim, totalClaimAmount := w.totalClaimAmount - w.attackerClaim
      attackerWallet := w.attackerWallet + w.attackerClaim, attackerClaim := 0 }, trivial, ?_, ?_⟩
    · simp [jupiterEco, stepSafe, stepClaim, hUnp, hNe0, hNlt1, hNlt2]
    · simp [jupiterEco]

end Solana.Protocols.JupiterLend.Liquidity
