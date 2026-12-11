/-
  Solana/Protocols/JupiterLend/VaultsGlobal.lean — Jupiter Lend Vaults & Oracle Formal Model
  Vaults Program ID: `jupr81YtYssSyPt8jbnGuiWon5f6x9TcDEFxYe3Bdzi` (`programs/vaults/src/lib.rs:19`)
  Oracle Program ID: `jupnw4B6Eqs7ft6rxpzYLJZYSnrpRgPcr589n5Kv4oc` (`programs/oracle/src/lib.rs:28`)
  Profile: `Cargo.toml:15-16` (`overflow-checks = true`).
  Instantiates `Solana.Ecosystem.FirstPrinciples` for all 3 Universal Laws:
    1. `NoRiskFreeExtraction`  2. `GlobalVaultSolvency`  3. `VaultLiveness`
  Plus 3 concrete counterexamples faithful to exact Rust `file:line`:
    - `counterexample_oracle_clock_drift_breaks_liveness` (`oracle/src/helper.rs:164-179`)
    - `counterexample_neg_magnifier_underflow_freezes_vault` (`vaults/src/state/vault_state.rs:325-337`)
    - `counterexample_empty_max_withdraw_deposits_two` (`vaults/src/state/position.rs:131-143`, `user.rs:344-346`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.JupiterLend.Vaults
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
abbrev EXCHANGE_PRICES_PRECISION : Nat := 1000000000000    -- 1e12 (`vaults/src/constants.rs:4`)
abbrev EXCHANGE_PRICE_SCALE_FACTOR : Nat := 10^18          -- 1e18 (`vaults/src/constants.rs:7`)
abbrev SECONDS_PER_YEAR : Nat := 31536000                  -- `vaults/src/constants.rs:12`
abbrev FOUR_DECIMALS : Nat := 10000                        -- `vaults/src/constants.rs:16`
abbrev THREE_DECIMALS : Nat := 1000                        -- `vaults/src/constants.rs:18`
abbrev MIN_OPERATE : Nat := 1000                           -- `vaults/src/constants.rs:33`
abbrev MIN_DEBT : Nat := 1000                              -- `vaults/src/constants.rs:40`
abbrev MAX_LIQUIDATION_PENALTY : Nat := 9970               -- 99.7% (`vaults/src/constants.rs:52`)
abbrev MAX_AGE_OPERATE : Nat := 600                        -- 10m (`oracle/src/constants.rs:8`)
abbrev MAX_AGE_LIQUIDATE : Nat := 7200                     -- 2h (`oracle/src/constants.rs:10`)
theorem ite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError} {k : RuntimeResult α}
    {v : α} (h : (if P then Except.error e else k) = Except.ok v) : ¬P ∧ k = Except.ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩
def divCeil (num den : Nat) : Nat := if den = 0 then 0 else (num + den - 1) / den
theorem divCeil_mul_ge {num den : Nat} (hDen : den > 0) : divCeil num den * den ≥ num := by
  have hne : den ≠ 0 := Nat.ne_of_gt hDen; simp only [divCeil, hne, ↓reduceIte]
  have h1 := Nat.div_add_mod (num + den - 1) den; have h2 := Nat.mod_lt (num + den - 1) hDen
  rw [Nat.mul_comm] at h1; omega
theorem div_mul_le (a b : Nat) : (a / b) * b ≤ a := by
  by_cases hb : b = 0
  · subst hb; simp
  · have h := Nat.div_add_mod a b; rw [Nat.mul_comm] at h; omega
theorem div_add_le_div {a b d : Nat} (hd : d > 0) : a / d + b / d ≤ (a + b) / d := by
  have h1 := Nat.div_add_mod a d; have h2 := Nat.div_add_mod b d
  have h3 := Nat.div_add_mod (a + b) d; have hm := Nat.mod_lt (a + b) hd
  have hmul : d * (a / d + b / d) < d * ((a + b) / d + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  have hlt := Nat.lt_of_mul_lt_mul_left hmul; omega
theorem div_add_le_div_plus_one {a b d : Nat} (hd : d > 0) : (a + b) / d ≤ a / d + b / d + 1 := by
  have h1 := Nat.div_add_mod a d; have h2 := Nat.div_add_mod b d
  have h3 := Nat.div_add_mod (a + b) d; have hm1 := Nat.mod_lt a hd; have hm2 := Nat.mod_lt b hd
  have hmul : d * ((a + b) / d) < d * (a / d + b / d + 2) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm d 2]; omega
  have hlt := Nat.lt_of_mul_lt_mul_left hmul; omega
def colRawToNormal (raw exPrice : Nat) : Nat := (raw * exPrice) / EXCHANGE_PRICES_PRECISION
def debtRawToNormalCeil (raw exPrice : Nat) : Nat := divCeil (raw * exPrice) EXCHANGE_PRICES_PRECISION
theorem floor_raw_val_le {amt p : Nat} : colRawToNormal ((amt * EXCHANGE_PRICES_PRECISION) / p) p ≤ amt := by
  unfold colRawToNormal
  have h2 := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION) (div_mul_le (amt * EXCHANGE_PRICES_PRECISION) p)
  have h3 : (amt * EXCHANGE_PRICES_PRECISION) / EXCHANGE_PRICES_PRECISION = amt := Nat.mul_div_cancel amt (by decide)
  omega
theorem ceil_raw_val_ge {amt p : Nat} (hp : p > 0) :
    colRawToNormal (divCeil (amt * EXCHANGE_PRICES_PRECISION) p) p ≥ amt := by
  unfold colRawToNormal
  have h2 := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION) (divCeil_mul_ge (num := amt * EXCHANGE_PRICES_PRECISION) hp)
  have h3 : (amt * EXCHANGE_PRICES_PRECISION) / EXCHANGE_PRICES_PRECISION = amt := Nat.mul_div_cancel amt (by decide)
  omega
theorem colRaw_add_le {x y p : Nat} : colRawToNormal (x + y) p ≤ colRawToNormal x p + colRawToNormal y p + 1 := by
  unfold colRawToNormal; rw [Nat.add_mul]; exact div_add_le_div_plus_one (by decide)
theorem colRaw_add_ge {x y p : Nat} : colRawToNormal x p + colRawToNormal y p ≤ colRawToNormal (x + y) p := by
  unfold colRawToNormal; rw [Nat.add_mul]; exact div_add_le_div (by decide)
theorem colRaw_sub_add_le {x y p : Nat} (hle : y ≤ x) :
    colRawToNormal (x - y) p + colRawToNormal y p ≤ colRawToNormal x p := by
  have h := colRaw_add_ge (x := x - y) (y := y) (p := p); rwa [Nat.sub_add_cancel hle] at h
theorem colRaw_le_sub_plus_ceil {x y p : Nat} (hle : y ≤ x) :
    colRawToNormal x p ≤ colRawToNormal (x - y) p + debtRawToNormalCeil y p := by
  unfold colRawToNormal debtRawToNormalCeil
  have hP : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hEq : x * p = (x - y) * p + y * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  rw [hEq]
  have h1 := Nat.div_add_mod ((x - y) * p) EXCHANGE_PRICES_PRECISION; have hm1 := Nat.mod_lt ((x - y) * p) hP
  have h2 := divCeil_mul_ge (num := y * p) hP; have h3 := Nat.div_add_mod ((x - y) * p + y * p) EXCHANGE_PRICES_PRECISION
  have hmul : EXCHANGE_PRICES_PRECISION * (((x - y) * p + y * p) / EXCHANGE_PRICES_PRECISION) <
      EXCHANGE_PRICES_PRECISION * ((x - y) * p / EXCHANGE_PRICES_PRECISION + divCeil (y * p) EXCHANGE_PRICES_PRECISION + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm EXCHANGE_PRICES_PRECISION (divCeil _ _)]; omega
  have hlt := Nat.lt_of_mul_lt_mul_left hmul; omega

/-! ### 1. Verbatim Oracle & Exchange Price Sync (`oracle/src/helper.rs`, `vaults/src/state/vault_state.rs`) -/

/-- `programs/oracle/src/helper.rs:164-179`: `verify_publish_time`.
    Reverts with `ProgramError 6001` (`LibraryMathError`) if `currentTime < publishTime` (clock drift!). -/
def verifyPublishTime (currentTime publishTime : Nat) (isLiquidate : Bool) : RuntimeResult Unit :=
  if currentTime < publishTime then .error (.ProgramError 6001)
  else
    let maxAge := if isLiquidate then MAX_AGE_LIQUIDATE else MAX_AGE_OPERATE
    if currentTime - publishTime > maxAge then .error (.ProgramError 6002) else .ok ()

/-- `programs/vaults/src/state/vault_state.rs:310-337`: `load_exchange_prices` (supply leg).
    If `supplyRateMagnifier < 0` and `rateChange > scaled`, `safe_sub` underflows! -/
def loadSupplyExPrice (oldVaultEx oldLiqEx newLiqEx timeDiff : Nat) (magnifier : Int) :
    RuntimeResult Nat :=
  if oldLiqEx = 0 ∨ newLiqEx < oldLiqEx then .error (.ProgramError 7001)
  else
    let incPct := (newLiqEx * EXCHANGE_PRICE_SCALE_FACTOR) / oldLiqEx
    let scaled := (oldVaultEx * incPct) / EXCHANGE_PRICE_SCALE_FACTOR
    if magnifier = 0 then .ok scaled
    else
      let rateChange := (oldVaultEx * timeDiff * magnifier.natAbs) / FOUR_DECIMALS / SECONDS_PER_YEAR
      if magnifier > 0 then .ok (scaled + rateChange)
      else if scaled < rateChange then .error (.ProgramError 7002)
      else .ok (scaled - rateChange)

/-- `programs/vaults/src/state/position.rs:131-143` + `module/user.rs:332-346`:
    Max-withdraw (`new_col == i128::MIN`) on a 9-decimal vault when `col_raw == 0`. -/
def evalMaxWithdraw9Dec (colRaw supplyExPrice : Nat) : Int :=
  let rawScaled : Int := -(((colRaw * supplyExPrice) / EXCHANGE_PRICES_PRECISION : Nat) : Int) + 1
  if rawScaled > 0 then rawScaled + 1 else rawScaled

/-! ### 2. Vault World State & Verbatim Instructions (`programs/vaults/src/module/user.rs`) -/

structure VaultWorld where
  supplyMint            : Mint
  borrowMint            : Mint
  vaultSupplyExPrice    : Nat      -- ≥ 1e12 (`EXCHANGE_PRICES_PRECISION`)
  vaultBorrowExPrice    : Nat      -- ≥ 1e12
  liqSupplyExPrice      : Nat      -- ≥ 1e12
  liqBorrowExPrice      : Nat      -- ≥ 1e12
  supplyRateMagnifier   : Int      -- [-10000, 10000]
  borrowRateMagnifier   : Int      -- [-10000, 10000]
  collateralFactor      : Nat      -- in THREE_DECIMALS (e.g. 800 = 80%)
  liquidationThreshold  : Nat      -- in THREE_DECIMALS (e.g. 900 = 90%)
  liquidationMaxLimit   : Nat      -- in THREE_DECIMALS (e.g. 950 = 95%)
  liquidationPenalty    : Nat      -- in FOUR_DECIMALS (e.g. 100 = 1%)
  borrowFee             : Nat      -- in FOUR_DECIMALS (e.g. 10 = 0.1%)
  totalSupplyRaw        : Nat      -- `vault_state.total_supply`
  totalBorrowRaw        : Nat      -- `vault_state.total_borrow`
  actualSupplyVaultBal  : Nat      -- Liquidity layer supply backing (normal units)
  actualBorrowVaultBal  : Nat      -- Liquidity layer borrow liquidity (normal units)
  attackerColRaw        : Nat      -- attacker's raw collateral
  attackerDebtRaw       : Nat      -- attacker's raw debt
  otherColRaw           : Nat      -- other users' raw collateral
  otherDebtRaw          : Nat      -- other users' raw debt
  attackerSupplyTokens  : Nat      -- attacker's liquid supply tokens
  attackerBorrowTokens  : Nat      -- attacker's liquid borrow tokens
  lastUpdateTs          : Nat
  currentTs             : Nat
  oraclePublishTs       : Nat
  deriving Repr

/-- `operate` Supply (`position.rs:104-116`, `user.rs:344-346`):
    Credits `floor(amt * 1e12 / supplyEx)` raw collateral, transfers `amt + 1` supply tokens IN. -/
def stepSupply (w : VaultWorld) (amt : Nat) : RuntimeResult VaultWorld :=
  if amt < MIN_OPERATE ∨ w.vaultSupplyExPrice = 0 ∨ w.attackerSupplyTokens < amt + 1 then .error (.ProgramError 1)
  else
    let colAdded := (amt * EXCHANGE_PRICES_PRECISION) / w.vaultSupplyExPrice
    .ok { w with attackerSupplyTokens := w.attackerSupplyTokens - (amt + 1), actualSupplyVaultBal := w.actualSupplyVaultBal + (amt + 1), attackerColRaw := w.attackerColRaw + colAdded, totalSupplyRaw := w.totalSupplyRaw + colAdded }
/-- `operate` Partial Withdraw (`position.rs:117-130`, `user.rs:332-343`):
    Deducts `ceil(amt * 1e12 / supplyEx)` raw collateral, transfers `amt` supply tokens OUT. -/
def stepWithdraw (w : VaultWorld) (amt : Nat) : RuntimeResult VaultWorld :=
  if amt < MIN_OPERATE ∨ w.vaultSupplyExPrice = 0 then .error (.ProgramError 2)
  else
    let colRemoved := divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultSupplyExPrice
    if colRemoved > w.attackerColRaw ∨ w.actualSupplyVaultBal < amt then .error (.ProgramError 3)
    else if w.attackerDebtRaw > 0 ∧ (w.currentTs < w.oraclePublishTs ∨ w.currentTs - w.oraclePublishTs > MAX_AGE_OPERATE) then .error (.ProgramError 6001)
    else if w.supplyRateMagnifier < 0 ∧ w.vaultSupplyExPrice < (w.vaultSupplyExPrice * (w.currentTs - w.lastUpdateTs) * w.supplyRateMagnifier.natAbs) / FOUR_DECIMALS / SECONDS_PER_YEAR then .error (.ProgramError 7002)
    else .ok { w with attackerSupplyTokens := w.attackerSupplyTokens + amt, actualSupplyVaultBal := w.actualSupplyVaultBal - amt, attackerColRaw := w.attackerColRaw - colRemoved, totalSupplyRaw := w.totalSupplyRaw - colRemoved }
/-- `operate` Borrow (`position.rs:150-172`, `utils/operate.rs:48-131`):
    Adds `ceil(amt * 1e12 / borrowEx) + fee` raw debt, transfers `amt` borrow tokens OUT. -/
def stepBorrow (w : VaultWorld) (amt : Nat) : RuntimeResult VaultWorld :=
  if amt < MIN_OPERATE ∨ w.vaultBorrowExPrice = 0 ∨ w.actualBorrowVaultBal < amt then .error (.ProgramError 4)
  else if w.currentTs < w.oraclePublishTs ∨ w.currentTs - w.oraclePublishTs > MAX_AGE_OPERATE then .error (.ProgramError 6001)
  else
    let borrowRaw := divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultBorrowExPrice
    let addedRaw := borrowRaw + divCeil (borrowRaw * w.borrowFee) FOUR_DECIMALS
    if w.attackerDebtRaw + addedRaw < MIN_DEBT then .error (.ProgramError 5)
    else .ok { w with attackerBorrowTokens := w.attackerBorrowTokens + amt, actualBorrowVaultBal := w.actualBorrowVaultBal - amt, attackerDebtRaw := w.attackerDebtRaw + addedRaw, totalBorrowRaw := w.totalBorrowRaw + addedRaw }
/-- `operate` Payback (`position.rs:173-188`, `user.rs:348-355`):
    Reduces raw debt by `floor(amt * 1e12 / borrowEx) - 1`, transfers `amt + 1` borrow tokens IN. -/
def stepPayback (w : VaultWorld) (amt : Nat) : RuntimeResult VaultWorld :=
  if amt < MIN_OPERATE ∨ w.vaultBorrowExPrice = 0 ∨ w.attackerBorrowTokens < amt + 1 then .error (.ProgramError 6)
  else
    let rawRed := (amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice
    if rawRed = 0 then .error (.ProgramError 7)
    else if rawRed - 1 > w.attackerDebtRaw then .error (.ProgramError 8)
    else .ok { w with attackerBorrowTokens := w.attackerBorrowTokens - (amt + 1), actualBorrowVaultBal := w.actualBorrowVaultBal + (amt + 1), attackerDebtRaw := w.attackerDebtRaw - (rawRed - 1), totalBorrowRaw := w.totalBorrowRaw - (rawRed - 1) }

/-- `liquidate` Self-Liquidation (`module/user.rs:513-975`, `structs.rs:347-399`):
    Pays `ceil(d * borrowEx / 1e12)` borrow tokens IN, receives `floor(c * supplyEx / 1e12)` OUT. -/
def stepSelfLiquidate (w : VaultWorld) (debtLiqRaw colLiqRaw : Nat) : RuntimeResult VaultWorld :=
  if debtLiqRaw = 0 ∨ debtLiqRaw > w.attackerDebtRaw ∨ colLiqRaw > w.attackerColRaw then
    .error (.ProgramError 9)
  else if w.liquidationMaxLimit * 10 + w.liquidationPenalty > MAX_LIQUIDATION_PENALTY then
    .error (.ProgramError 10)
  else if w.currentTs < w.oraclePublishTs ∨ w.currentTs - w.oraclePublishTs > MAX_AGE_LIQUIDATE then
    .error (.ProgramError 6001)
  else
    let actualDebt := debtRawToNormalCeil debtLiqRaw w.vaultBorrowExPrice
    let actualCol := colRawToNormal colLiqRaw w.vaultSupplyExPrice
    if w.attackerBorrowTokens < actualDebt ∨ w.actualSupplyVaultBal < actualCol then
      .error (.ProgramError 11)
    else
      .ok { w with
        attackerBorrowTokens := w.attackerBorrowTokens - actualDebt
        actualBorrowVaultBal := w.actualBorrowVaultBal + actualDebt
        attackerSupplyTokens := w.attackerSupplyTokens + actualCol
        actualSupplyVaultBal := w.actualSupplyVaultBal - actualCol
        attackerDebtRaw      := w.attackerDebtRaw - debtLiqRaw
        totalBorrowRaw       := w.totalBorrowRaw - debtLiqRaw
        attackerColRaw       := w.attackerColRaw - colLiqRaw
        totalSupplyRaw       := w.totalSupplyRaw - colLiqRaw }

inductive VaultAction where
  | supply        (amt : Nat)
  | withdraw      (amt : Nat)
  | borrow        (amt : Nat)
  | payback       (amt : Nat)
  | selfLiquidate (debtLiqRaw colLiqRaw : Nat)
  deriving Repr

def vaultStep (w : VaultWorld) : VaultAction → RuntimeResult VaultWorld
  | .supply amt        => stepSupply w amt
  | .withdraw amt      => stepWithdraw w amt
  | .borrow amt        => stepBorrow w amt
  | .payback amt       => stepPayback w amt
  | .selfLiquidate d c => stepSelfLiquidate w d c

/-! ### 3. Inductive Invariant & Universal First-Principles Laws -/

def GlobalInv (w : VaultWorld) : Prop :=
  w.vaultSupplyExPrice ≥ EXCHANGE_PRICES_PRECISION ∧
  w.vaultBorrowExPrice ≥ EXCHANGE_PRICES_PRECISION ∧
  w.totalSupplyRaw = w.attackerColRaw + w.otherColRaw ∧
  w.totalBorrowRaw = w.attackerDebtRaw + w.otherDebtRaw ∧
  w.actualSupplyVaultBal ≥ colRawToNormal w.totalSupplyRaw w.vaultSupplyExPrice ∧
  w.liquidationMaxLimit * 10 + w.liquidationPenalty ≤ MAX_LIQUIDATION_PENALTY ∧
  w.collateralFactor < w.liquidationThreshold ∧
  w.liquidationThreshold < w.liquidationMaxLimit ∧
  isSafeMint w.supplyMint ∧
  isSafeMint w.borrowMint

def supplyEquity (w : VaultWorld) : Nat :=
  w.attackerSupplyTokens + colRawToNormal w.attackerColRaw w.vaultSupplyExPrice

def borrowSurplus (w : VaultWorld) : Nat :=
  w.attackerBorrowTokens - colRawToNormal w.attackerDebtRaw w.vaultBorrowExPrice

def attackerNetValue (w : VaultWorld) : Nat := supplyEquity w + borrowSurplus w

theorem vaultStep_preserves_inv_and_no_gain {w w' : VaultWorld} {a : VaultAction}
    (hInv : GlobalInv w) (hOk : vaultStep w a = .ok w') :
    GlobalInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  rcases hInv with ⟨hVS, hVB, hTotS, hTotB, hSolv, hPen, hCF, hLT, hMS, hMB⟩
  have hVSpos : w.vaultSupplyExPrice > 0 := by unfold EXCHANGE_PRICES_PRECISION at hVS; omega
  have hVBpos : w.vaultBorrowExPrice > 0 := by unfold EXCHANGE_PRICES_PRECISION at hVB; omega
  cases a with
  | supply amt =>
      dsimp only [vaultStep, stepSupply] at hOk
      obtain ⟨hC, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      have hColLe := floor_raw_val_le (amt := amt) (p := w.vaultSupplyExPrice)
      have hTotLe := colRaw_add_le (x := w.totalSupplyRaw) (y := (amt * EXCHANGE_PRICES_PRECISION) / w.vaultSupplyExPrice) (p := w.vaultSupplyExPrice)
      have hAttLe := colRaw_add_le (x := w.attackerColRaw) (y := (amt * EXCHANGE_PRICES_PRECISION) / w.vaultSupplyExPrice) (p := w.vaultSupplyExPrice)
      refine ⟨⟨hVS, hVB, by dsimp only; omega, hTotB, by dsimp only; omega, hPen, hCF, hLT, hMS, hMB⟩, ?_⟩
      unfold attackerNetValue supplyEquity borrowSurplus; dsimp only; omega
  | withdraw amt =>
      dsimp only [vaultStep, stepWithdraw] at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC1, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      injection hOk with hw'; subst hw'
      have hCeilGe := ceil_raw_val_ge (amt := amt) hVSpos
      have hSubSolv := colRaw_sub_add_le (x := w.totalSupplyRaw) (y := divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultSupplyExPrice) (p := w.vaultSupplyExPrice) (by omega)
      have hSubAtt := colRaw_sub_add_le (x := w.attackerColRaw) (y := divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultSupplyExPrice) (p := w.vaultSupplyExPrice) (by omega)
      refine ⟨⟨hVS, hVB, by dsimp only; omega, hTotB, by dsimp only; omega, hPen, hCF, hLT, hMS, hMB⟩, ?_⟩
      unfold attackerNetValue supplyEquity borrowSurplus; dsimp only; omega
  | borrow amt =>
      dsimp only [vaultStep, stepBorrow] at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      have hCeilGe := ceil_raw_val_ge (amt := amt) hVBpos
      have hMono : colRawToNormal (divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultBorrowExPrice) w.vaultBorrowExPrice ≤
          colRawToNormal (divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultBorrowExPrice + divCeil (divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultBorrowExPrice * w.borrowFee) FOUR_DECIMALS) w.vaultBorrowExPrice := by
        unfold colRawToNormal; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      have hDebtGe := colRaw_add_ge (x := w.attackerDebtRaw)
        (y := divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultBorrowExPrice + divCeil (divCeil (amt * EXCHANGE_PRICES_PRECISION) w.vaultBorrowExPrice * w.borrowFee) FOUR_DECIMALS)
        (p := w.vaultBorrowExPrice)
      refine ⟨⟨hVS, hVB, hTotS, by dsimp only; omega, hSolv, hPen, hCF, hLT, hMS, hMB⟩, ?_⟩
      unfold attackerNetValue supplyEquity borrowSurplus; dsimp only; omega
  | payback amt =>
      dsimp only [vaultStep, stepPayback] at hOk
      obtain ⟨hC0, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC1, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨hC2, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      have hPRawLe : colRawToNormal ((amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice - 1) w.vaultBorrowExPrice ≤ amt := by
        have hMono : colRawToNormal ((amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice - 1) w.vaultBorrowExPrice ≤
            colRawToNormal ((amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice) w.vaultBorrowExPrice := by
          unfold colRawToNormal; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        have hFl := floor_raw_val_le (amt := amt) (p := w.vaultBorrowExPrice); omega
      have hDropLe : colRawToNormal w.attackerDebtRaw w.vaultBorrowExPrice ≤
          colRawToNormal (w.attackerDebtRaw - ((amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice - 1)) w.vaultBorrowExPrice +
          colRawToNormal ((amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice - 1) w.vaultBorrowExPrice + 1 := by
        have h := colRaw_add_le (x := w.attackerDebtRaw - ((amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice - 1))
          (y := (amt * EXCHANGE_PRICES_PRECISION) / w.vaultBorrowExPrice - 1) (p := w.vaultBorrowExPrice)
        rwa [Nat.sub_add_cancel (by omega)] at h
      refine ⟨⟨hVS, hVB, hTotS, by dsimp only; omega, hSolv, hPen, hCF, hLT, hMS, hMB⟩, ?_⟩
      unfold attackerNetValue supplyEquity borrowSurplus; dsimp only; omega
  | selfLiquidate d c =>
      dsimp only [vaultStep, stepSelfLiquidate] at hOk
      obtain ⟨hC0, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC3, hOk⟩ := ite_err_eq_ok hOk
      injection hOk with hw'; subst hw'
      have hSubSolv := colRaw_sub_add_le (x := w.totalSupplyRaw) (y := c) (p := w.vaultSupplyExPrice) (by omega)
      have hSubAttCol := colRaw_sub_add_le (x := w.attackerColRaw) (y := c) (p := w.vaultSupplyExPrice) (by omega)
      have hDebtDrop := colRaw_le_sub_plus_ceil (x := w.attackerDebtRaw) (y := d) (p := w.vaultBorrowExPrice) (by omega)
      refine ⟨⟨hVS, hVB, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hPen, hCF, hLT, hMS, hMB⟩, ?_⟩
      unfold attackerNetValue supplyEquity borrowSurplus; dsimp only; omega

def jupVaultEco (init : VaultWorld → Prop) (attackerPk vaultPk : Pubkey) :
    DeFiEcosystem VaultWorld VaultAction where
  sys              := { init := init, step := vaultStep }
  isPermissionless := fun _ => True
  netValue         := fun pk w => if pk = attackerPk then attackerNetValue w else 0
  vaultBal         := fun w v => if v = vaultPk then w.actualSupplyVaultBal else 0
  vaultLiabilities := fun w v => if v = vaultPk then colRawToNormal w.totalSupplyRaw w.vaultSupplyExPrice else 0
  maturedClaim     := fun _ v w =>
    if v = vaultPk ∧ w.attackerDebtRaw = 0 ∧
       colRawToNormal w.attackerColRaw w.vaultSupplyExPrice ≥ MIN_OPERATE + 1
    then colRawToNormal w.attackerColRaw w.vaultSupplyExPrice - 1 else 0
  receivedValue    := fun _ w w' => w'.attackerSupplyTokens - w.attackerSupplyTokens

/-- **Law I (`NoRiskFreeExtraction`)**: No finite sequence of permissionless Vaults actions
    (`supply`, `withdraw`, `borrow`, `payback`, `selfLiquidate`) increases `attackerNetValue`. -/
theorem jupVault_law1_no_extraction (init : VaultWorld → Prop) (attackerPk vaultPk : Pubkey)
    (hInit : ∀ w, init w → GlobalInv w) :
    NoRiskFreeExtraction (jupVaultEco init attackerPk vaultPk) attackerPk := by
  apply noRiskFreeExtraction_of_step (jupVaultEco init attackerPk vaultPk) GlobalInv attackerPk
  · exact inductive_invariant _ GlobalInv hInit (fun _ _ _ hi hok => (vaultStep_preserves_inv_and_no_gain hi hok).1)
  · exact fun _ _ _ hi hok => (vaultStep_preserves_inv_and_no_gain hi hok).1
  · intro w a w' hi _ hok; simp only [jupVaultEco, ↓reduceIte]
    exact (vaultStep_preserves_inv_and_no_gain hi hok).2

/-- **Law II (`GlobalVaultSolvency`)**: `actualSupplyVaultBal ≥ colRawToNormal totalSupplyRaw vS`
    in every reachable state. -/
theorem jupVault_law2_solvency (init : VaultWorld → Prop) (attackerPk vaultPk : Pubkey)
    (hInit : ∀ w, init w → GlobalInv w) :
    GlobalVaultSolvency (jupVaultEco init attackerPk vaultPk) := by
  apply globalVaultSolvency_of_inv (jupVaultEco init attackerPk vaultPk) GlobalInv hInit
  · exact fun _ _ _ hi hok => (vaultStep_preserves_inv_and_no_gain hi hok).1
  · intro w v hi; simp only [jupVaultEco]; split
    · exact hi.2.2.2.2.1
    · exact Nat.le_refl 0

/-- **Law III (`VaultLiveness`)**: Under non-negative rate magnifier (`supplyRateMagnifier ≥ 0`),
    every debt-free supplier with `colVal ≥ MIN_OPERATE + 1` has a succeeding permissionless
    `withdraw` delivering `≥ maturedClaim`. -/
theorem jupVault_law3_liveness (init : VaultWorld → Prop) (attackerPk vaultPk : Pubkey)
    (hInit : ∀ w, init w → GlobalInv w) :
    VaultLiveness (jupVaultEco init attackerPk vaultPk) (fun w => w.supplyRateMagnifier ≥ 0) := by
  apply vaultLiveness_of_inv (jupVaultEco init attackerPk vaultPk) GlobalInv
    (fun w => w.supplyRateMagnifier ≥ 0) hInit
  · exact fun _ _ _ hi hok => (vaultStep_preserves_inv_and_no_gain hi hok).1
  · intro w u v hi hUnp hPos
    simp only [jupVaultEco] at hPos ⊢
    by_cases hCond : v = vaultPk ∧ w.attackerDebtRaw = 0 ∧
        colRawToNormal w.attackerColRaw w.vaultSupplyExPrice ≥ MIN_OPERATE + 1
    · rcases hCond with ⟨hv, hNoDebt, hMin⟩
      let claim := colRawToNormal w.attackerColRaw w.vaultSupplyExPrice - 1
      let colRem := divCeil (claim * EXCHANGE_PRICES_PRECISION) w.vaultSupplyExPrice
      have hVSpos : w.vaultSupplyExPrice > 0 := by have := hi.1; unfold EXCHANGE_PRICES_PRECISION at this; omega
      have hRemLe : colRem ≤ w.attackerColRaw := by
        dsimp only [colRem]; unfold divCeil; simp only [Nat.ne_of_gt hVSpos, ↓reduceIte]
        have h1 : (claim + 1) * EXCHANGE_PRICES_PRECISION ≤ w.attackerColRaw * w.vaultSupplyExPrice := by
          have hd := Nat.div_add_mod (w.attackerColRaw * w.vaultSupplyExPrice) EXCHANGE_PRICES_PRECISION
          have hEq : claim + 1 = (w.attackerColRaw * w.vaultSupplyExPrice) / EXCHANGE_PRICES_PRECISION := by
            dsimp only [claim]; unfold colRawToNormal at *; omega
          rw [hEq, Nat.mul_comm]; omega
        have h2 : claim * EXCHANGE_PRICES_PRECISION + w.vaultSupplyExPrice - 1 < (w.attackerColRaw + 1) * w.vaultSupplyExPrice := by
          have hPrec : EXCHANGE_PRICES_PRECISION ≤ w.vaultSupplyExPrice := hi.1
          rw [Nat.add_mul, Nat.one_mul] at h1 ⊢; omega
        have hlt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2); omega
      have hBalGe : w.actualSupplyVaultBal ≥ claim := by
        have hSolv := hi.2.2.2.2.1; have hTot := hi.2.2.1
        have hMono : colRawToNormal w.attackerColRaw w.vaultSupplyExPrice ≤ colRawToNormal w.totalSupplyRaw w.vaultSupplyExPrice := by
          unfold colRawToNormal; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
        omega
      have hNotNeg : ¬(w.supplyRateMagnifier < 0) := by omega
      refine ⟨.withdraw claim, { w with
        attackerSupplyTokens := w.attackerSupplyTokens + claim
        actualSupplyVaultBal := w.actualSupplyVaultBal - claim
        attackerColRaw       := w.attackerColRaw - colRem
        totalSupplyRaw       := w.totalSupplyRaw - colRem }, trivial, ?_, ?_⟩
      · dsimp only [vaultStep, stepWithdraw]
        have hc0 : ¬(claim < MIN_OPERATE ∨ w.vaultSupplyExPrice = 0) := by omega
        have hc1 : ¬(colRem > w.attackerColRaw ∨ w.actualSupplyVaultBal < claim) := by omega
        have hc2 : ¬(w.attackerDebtRaw > 0 ∧ (w.currentTs < w.oraclePublishTs ∨ w.currentTs - w.oraclePublishTs > MAX_AGE_OPERATE)) := by omega
        have hc3 : ¬(w.supplyRateMagnifier < 0 ∧ w.vaultSupplyExPrice < (w.vaultSupplyExPrice * (w.currentTs - w.lastUpdateTs) * w.supplyRateMagnifier.natAbs) / FOUR_DECIMALS / SECONDS_PER_YEAR) := fun h => hNotNeg h.1
        simp only [hc0, hc1, hc2, hc3, ↓reduceIte, colRem]
      · simp only [hv, hNoDebt, hMin, and_self, ↓reduceIte]; dsimp only [claim]; omega
    · simp [hCond] at hPos

/-! ### 4. Concrete Counterexamples (Faithful to Exact Rust `file:line`) -/

/-- **Counterexample 1 (`programs/oracle/src/helper.rs:164-179`)**:
    When Solana's `Clock::unix_timestamp` lags behind a Redstone feed's `publish_time` by even
    1 second (`currentTime = 1700000000`, `publishTime = 1700000001`), `verify_publish_time`
    underflows on `current_time.safe_sub(publish_time)?` and reverts BOTH `operate` AND `liquidate`. -/
theorem counterexample_oracle_clock_drift_breaks_liveness :
    verifyPublishTime 1700000000 1700000001 false = .error (.ProgramError 6001) ∧
    verifyPublishTime 1700000000 1700000001 true  = .error (.ProgramError 6001) :=
  ⟨rfl, rfl⟩

/-- **Counterexample 2 (`programs/vaults/src/state/vault_state.rs:325-337`, `admin.rs:380-408`)**:
    When `supply_rate_magnifier = -10000` (`-100%/yr`) and `time_diff = SECONDS_PER_YEAR + 1`
    with flat liquidity exchange price, `load_exchange_prices` underflows — permanently blocking
    BOTH user withdrawals AND admin `update_supply_rate_magnifier` recovery! -/
theorem counterexample_neg_magnifier_underflow_freezes_vault :
    loadSupplyExPrice EXCHANGE_PRICES_PRECISION EXCHANGE_PRICES_PRECISION
      EXCHANGE_PRICES_PRECISION (SECONDS_PER_YEAR + 1) (-10000) = .error (.ProgramError 7002) :=
  rfl

/-- **Counterexample 3 (`programs/vaults/src/state/position.rs:131-143`, `module/user.rs:344-346`)**:
    Calling max-withdraw (`new_col == i128::MIN`) on an empty position (`col_raw == 0`) in a
    9-decimal vault evaluates to `+2` lamports deposit instead of reverting. -/
theorem counterexample_empty_max_withdraw_deposits_two :
    evalMaxWithdraw9Dec 0 EXCHANGE_PRICES_PRECISION = 2 :=
  rfl

end Solana.Protocols.JupiterLend.Vaults
