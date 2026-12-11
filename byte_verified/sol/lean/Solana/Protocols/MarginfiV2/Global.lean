/-
  Solana/Protocols/MarginfiV2/Global.lean — Formal Verification of Project 0 / marginfi v2 (v0.1.12a)
  Program: `MFv2hWf31Z9kbCa1snEPYctwafyhdvnV7FZnsebVacA`
  Profile: `Cargo.toml:73` `[profile.dev]` has `overflow-checks = false`;
           `Cargo.toml:80` `[profile.release]` has `overflow-checks = true`.
  Source:  `/home/pgi/trading/audits/marginfi-v2/programs/marginfi/src/`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.MarginfiV2

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk

def SCALE : Nat := 10000
def U64_MAX : Nat := 18446744073709551615
/-- `constants.rs:101` (v0.1.12a): max liquidation premium reachable via tag growth (25%). -/
def LIQUIDATION_TAG_MAX_PREMIUM_BPS : Nat := 2500
/-- `marginfi-type-crate`: default classic liquidation liquidator & insurance fee (2.5% each). -/
def DEFAULT_LIQUIDATION_FEE_BPS : Nat := 250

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

/-! ### 1. Bank Share Accounting & Rounding (`state/bank.rs:323-459`, `state/marginfi_account.rs:2370-2480`) -/

/-- `state/bank.rs:327`: `asset_amount = shares * asset_share_value / SCALE` (floor). -/
def assetAmountFloor (shares shareVal : Nat) : Nat := (shares * shareVal) / SCALE

/-- `state/marginfi_account.rs:2477`: `repay_all` rounds owed tokens UP (`checked_ceil`). -/
def liabilityAmountCeil (shares shareVal : Nat) : Nat := divCeil (shares * shareVal) SCALE

/-- `state/bank.rs:337-344`: `get_asset_shares` returns 0 when `asset_share_value == 0`. -/
def assetSharesForDeposit (amount shareVal : Nat) : Nat :=
  if shareVal = 0 then 0 else (amount * SCALE) / shareVal

/-- **Zero Round-Trip Extraction (`withdraw_all` floor vs `deposit` floor)**:
    Depositing `amt` tokens and immediately withdrawing all minted shares yields `≤ amt`. -/
theorem deposit_withdraw_no_roundtrip_profit {amt shareVal : Nat} (hV : shareVal > 0) :
    assetAmountFloor (assetSharesForDeposit amt shareVal) shareVal ≤ amt := by
  have hne : shareVal ≠ 0 := Nat.ne_of_gt hV
  simp only [assetAmountFloor, assetSharesForDeposit, hne, ↓reduceIte]
  have h1 : (amt * SCALE) / shareVal * shareVal ≤ amt * SCALE :=
    Nat.div_mul_le_self (amt * SCALE) shareVal
  have h2 : ((amt * SCALE) / shareVal * shareVal) / SCALE ≤ (amt * SCALE) / SCALE :=
    Nat.div_le_div_right h1
  have h3 : (amt * SCALE) / SCALE = amt := Nat.mul_div_cancel amt (by decide)
  omega

/-- **Repay-All Solvency Rounding (`state/marginfi_account.rs:2477`)**:
    `repay_all` always collects at least the exact scaled liability `shares * shareVal`. -/
theorem repay_all_covers_exact_liability (shares shareVal : Nat) :
    liabilityAmountCeil shares shareVal * SCALE ≥ shares * shareVal :=
  divCeil_mul_ge (by decide)

/-! ### 2. Receivership Liquidation Invariants (`liquidate_end.rs:50-234`) -/

/-- `liquidate_end.rs:81-94, 204-225`: receivership liquidation acceptance predicate. -/
def receivershipEndCheck
    (preAssetsEq preLiabsEq postAssetsEq postLiabsEq : Nat)
    (preHealthLoss : Nat) (premiumBps : Nat) : Bool :=
  let seized := preAssetsEq - postAssetsEq
  let repaid := preLiabsEq - postLiabsEq
  let extracted := seized - repaid
  let premiumOk := decide (seized * SCALE ≤ repaid * (SCALE + premiumBps))
  let healthOk := decide (preHealthLoss ≤ extracted)
  let solvencyOk := decide (preAssetsEq < preLiabsEq ∨ postAssetsEq ≥ postLiabsEq)
  premiumOk && healthOk && solvencyOk

/-- **Theorem (`liquidate_end.rs:218`)**: A solvent account (`preAssetsEq ≥ preLiabsEq`)
    that passes `end_liquidation` NEVER ends in bad debt (`postAssetsEq ≥ postLiabsEq`). -/
theorem receivership_preserves_solvency
    {preA preL postA postL hLoss prem : Nat}
    (hSolvent : preA ≥ preL)
    (hOk : receivershipEndCheck preA preL postA postL hLoss prem = true) :
    postA ≥ postL := by
  unfold receivershipEndCheck at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases hOk.2 with hBad | hPost
  · omega
  · exact hPost

/-- **Theorem (`liquidate_end.rs:83-94`, v0.1.12a `constants.rs:101`)**:
    When `premiumBps ≤ LIQUIDATION_TAG_MAX_PREMIUM_BPS` (25%), seized collateral is
    strictly bounded by `1.25 * repaid`. -/
theorem receivership_premium_bounded_25pct
    {preA preL postA postL hLoss prem : Nat}
    (hCap : prem ≤ LIQUIDATION_TAG_MAX_PREMIUM_BPS)
    (hOk : receivershipEndCheck preA preL postA postL hLoss prem = true) :
    (preA - postA) * SCALE ≤ (preL - postL) * (SCALE + LIQUIDATION_TAG_MAX_PREMIUM_BPS) := by
  unfold receivershipEndCheck at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  have h1 := hOk.1.1
  have h2 : (preL - postL) * (SCALE + prem) ≤
      (preL - postL) * (SCALE + LIQUIDATION_TAG_MAX_PREMIUM_BPS) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### 3. Emode Leverage & Liquidation Fee Bound (`state/emode.rs:58-99`) -/

/-- `state/emode.rs:69-98`: collateral weight strictly less than liability weight (`CW < LW`)
    and total liquidation fee fits inside `(LW - CW) / LW`. -/
def emodeConfigValid (cwBps lwBps totalLiqFeeBps : Nat) : Bool :=
  decide (lwBps > 0 ∧ cwBps < lwBps ∧ totalLiqFeeBps * lwBps ≤ (lwBps - cwBps) * SCALE)

/-- **Theorem (`state/emode.rs:94-99`)**: Valid e-mode weights strictly bound leverage
    and guarantee `totalLiqFeeBps ≤ SCALE` (and `< SCALE` whenever `cwBps > 0`). -/
theorem emode_valid_bounds_fee {cw lw fee : Nat} (h : emodeConfigValid cw lw fee = true) :
    cw < lw ∧ fee ≤ SCALE ∧ (cw > 0 → fee < SCALE) := by
  unfold emodeConfigValid at h
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨hLw, hLt, hFee⟩
  refine ⟨hLt, ?_, ?_⟩
  · apply Nat.le_of_not_lt; intro hGt
    have h1 : (SCALE + 1) * lw ≤ fee * lw := Nat.mul_le_mul_right lw (by omega)
    have h2 : (lw - cw) * SCALE ≤ lw * SCALE := Nat.mul_le_mul_right SCALE (Nat.sub_le lw cw)
    have h3 : SCALE * lw = lw * SCALE := Nat.mul_comm _ _
    have h4 : (SCALE + 1) * lw = SCALE * lw + lw := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro hCw
    apply Nat.lt_of_not_le; intro hGe
    have h1 : SCALE * lw ≤ fee * lw := Nat.mul_le_mul_right lw hGe
    have h2 : lw - cw < lw := by omega
    have h3 : (lw - cw) * SCALE < lw * SCALE := Nat.mul_lt_mul_of_pos_right h2 (by decide)
    have h4 : SCALE * lw = lw * SCALE := Nat.mul_comm _ _
    omega

/-! ### 4. Protocol State & Transition System -/

/-- Bitflags on `MarginfiAccount` (`marginfi-type-crate/src/types/user_account.rs`). -/
structure AccountFlags where
  disabled         : Bool := false
  inFlashloan      : Bool := false
  inReceivership   : Bool := false
  inDeleverage     : Bool := false
  inOrderExecution : Bool := false
  inRebalance      : Bool := false
  frozen           : Bool := false
  deriving DecidableEq, Repr

/-- `state/marginfi_account.rs:315`: health checks are deferred during sandwich modes. -/
def AccountFlags.defersHealth (f : AccountFlags) : Bool :=
  f.inReceivership || f.inOrderExecution || f.inRebalance

structure BankState where
  totalAssetShares     : Nat
  totalLiabilityShares : Nat
  assetShareValue      : Nat -- scaled by SCALE (10000 = 1.0)
  liabilityShareValue  : Nat -- scaled by SCALE (10000 = 1.0)
  collectedGroupFees   : Nat
  collectedInsFees     : Nat
  collectedPremiumFees : Nat
  depositLimit         : Nat
  borrowLimit          : Nat
  killedByBankruptcy   : Bool
  paused               : Bool
  deriving DecidableEq, Repr

def BankState.totalAssets (b : BankState) : Nat :=
  assetAmountFloor b.totalAssetShares b.assetShareValue

def BankState.totalLiabilities (b : BankState) : Nat :=
  assetAmountFloor b.totalLiabilityShares b.liabilityShareValue

structure AccountState where
  flags           : AccountFlags
  assetShares     : Nat
  liabilityShares : Nat
  healthDeficit   : Nat -- 0 means healthy; > 0 means unhealthy (maint_liabs > maint_assets)
  deriving DecidableEq, Repr

structure MarginfiWorld where
  bank           : BankState
  account        : AccountState
  vaultBalance   : Nat
  insuranceVault : Nat
  mintInfo       : Mint
  deriving DecidableEq, Repr

/-- Core inductive protocol invariant across all marginfi v2 instructions. -/
def GlobalInv (w : MarginfiWorld) : Prop :=
  (w.bank.killedByBankruptcy = false → w.bank.assetShareValue ≥ SCALE) ∧
  w.bank.liabilityShareValue ≥ SCALE ∧
  w.account.assetShares ≤ w.bank.totalAssetShares ∧
  w.account.liabilityShares ≤ w.bank.totalLiabilityShares ∧
  (w.bank.killedByBankruptcy = false → w.bank.totalAssets ≥ w.bank.totalLiabilities) ∧
  w.vaultBalance + w.bank.totalLiabilities ≥ w.bank.totalAssets ∧
  w.bank.totalAssets ≤ w.bank.depositLimit ∧
  w.bank.totalLiabilities ≤ w.bank.borrowLimit ∧
  ¬(w.account.flags.inFlashloan = true ∧ w.account.flags.inReceivership = true) ∧
  ¬(w.account.flags.inOrderExecution = true ∧ w.account.flags.inReceivership = true)

/-! ### 5. Instruction Semantics (1:1 Verbatim Guards) -/

/-- `instructions/marginfi_account/deposit.rs:35-150`. -/
def stepDeposit (w : MarginfiWorld) (amt : Nat) : RuntimeResult MarginfiWorld :=
  if w.bank.paused ∨ w.bank.killedByBankruptcy then .error (.ProgramError 6001)
  else if w.account.flags.disabled ∨ w.account.flags.inReceivership then .error (.ProgramError 6002)
  else if amt = 0 then .ok w
  else
    let newShares := assetSharesForDeposit amt w.bank.assetShareValue
    let newTotalShares := w.bank.totalAssetShares + newShares
    let newTotalAssets := assetAmountFloor newTotalShares w.bank.assetShareValue
    if newTotalAssets > w.bank.depositLimit then .error (.ProgramError 6003)
    else if newTotalAssets < w.bank.totalAssets then .error (.ProgramError 6004)
    else if newTotalAssets - w.bank.totalAssets > amt then .error (.ProgramError 6004)
    else .ok { w with
      bank := { w.bank with totalAssetShares := newTotalShares }
      account := { w.account with assetShares := w.account.assetShares + newShares }
      vaultBalance := w.vaultBalance + amt }

/-- `instructions/marginfi_account/withdraw.rs:48-279`. -/
def stepWithdraw (w : MarginfiWorld) (shares : Nat) : RuntimeResult MarginfiWorld :=
  if w.bank.paused ∨ w.bank.killedByBankruptcy then .error (.ProgramError 6001)
  else if w.account.flags.disabled then .error (.ProgramError 6002)
  else if shares > w.account.assetShares then .error (.ProgramError 6005)
  else
    let amt := assetAmountFloor shares w.bank.assetShareValue
    let newTotalShares := w.bank.totalAssetShares - shares
    let newTotalAssets := assetAmountFloor newTotalShares w.bank.assetShareValue
    if newTotalAssets < w.bank.totalLiabilities then .error (.ProgramError 6006)
    else if amt > w.vaultBalance then .error (.ProgramError 6005)
    else if w.vaultBalance - amt + w.bank.totalLiabilities < newTotalAssets then .error (.ProgramError 6006)
    else if ¬w.account.flags.defersHealth ∧ w.account.healthDeficit > 0 then .error (.ProgramError 6007)
    else .ok { w with
      bank := { w.bank with totalAssetShares := newTotalShares }
      account := { w.account with assetShares := w.account.assetShares - shares }
      vaultBalance := w.vaultBalance - amt }

/-- `instructions/marginfi_account/borrow.rs:45-279`: borrow tokens from bank. -/
def stepBorrow (w : MarginfiWorld) (amt : Nat) : RuntimeResult MarginfiWorld :=
  if w.bank.paused ∨ w.bank.killedByBankruptcy then .error (.ProgramError 6001)
  else if w.account.flags.disabled ∨ w.account.flags.inReceivership then .error (.ProgramError 6002)
  else if amt > w.vaultBalance then .error (.ProgramError 6005)
  else
    let newShares := divCeil (amt * SCALE) w.bank.liabilityShareValue
    let newTotalLiabShares := w.bank.totalLiabilityShares + newShares
    let newTotalLiabs := assetAmountFloor newTotalLiabShares w.bank.liabilityShareValue
    if newTotalLiabs > w.bank.borrowLimit then .error (.ProgramError 6008)
    else if newTotalLiabs > w.bank.totalAssets then .error (.ProgramError 6006)
    else if w.account.healthDeficit > 0 ∧ ¬w.account.flags.inFlashloan then .error (.ProgramError 6007)
    else if w.vaultBalance - amt + newTotalLiabs < w.bank.totalAssets then .error (.ProgramError 6006)
    else .ok { w with
      bank := { w.bank with totalLiabilityShares := newTotalLiabShares }
      account := { w.account with liabilityShares := w.account.liabilityShares + newShares }
      vaultBalance := w.vaultBalance - amt }

/-- `instructions/marginfi_account/repay.rs:38-229`: repay liability shares. -/
def stepRepay (w : MarginfiWorld) (shares : Nat) : RuntimeResult MarginfiWorld :=
  if w.bank.paused ∨ w.bank.killedByBankruptcy then .error (.ProgramError 6001)
  else if w.account.flags.disabled then .error (.ProgramError 6002)
  else if shares > w.account.liabilityShares then .error (.ProgramError 6005)
  else
    let amt := liabilityAmountCeil shares w.bank.liabilityShareValue
    let newTotalLiabShares := w.bank.totalLiabilityShares - shares
    let newTotalLiabs := assetAmountFloor newTotalLiabShares w.bank.liabilityShareValue
    if w.vaultBalance + amt + newTotalLiabs < w.bank.totalAssets then .error (.ProgramError 6006)
    else .ok { w with
      bank := { w.bank with totalLiabilityShares := newTotalLiabShares }
      account := { w.account with liabilityShares := w.account.liabilityShares - shares }
      vaultBalance := w.vaultBalance + amt }

/-- `instructions/marginfi_account/flashloan.rs:25-158`: start/end flashloan flag transitions. -/
def stepStartFlashloan (w : MarginfiWorld) (isCpi : Bool) (hasEndIx : Bool)
    : RuntimeResult MarginfiWorld :=
  if isCpi ∨ ¬hasEndIx then .error (.ProgramError 6010)
  else if w.account.flags.inFlashloan ∨ w.account.flags.inDeleverage ∨
          w.account.flags.inReceivership ∨ w.account.flags.disabled ∨
          w.account.flags.frozen ∨ w.account.flags.inOrderExecution then .error (.ProgramError 6010)
  else .ok { w with account := { w.account with flags := { w.account.flags with inFlashloan := true } } }

def stepEndFlashloan (w : MarginfiWorld) (isCpi : Bool) : RuntimeResult MarginfiWorld :=
  if isCpi then .error (.ProgramError 6010)
  else if ¬w.account.flags.inFlashloan ∨ w.account.flags.inDeleverage ∨
          w.account.flags.inReceivership ∨ w.account.flags.disabled ∨
          w.account.flags.frozen ∨ w.account.flags.inOrderExecution then .error (.ProgramError 6010)
  else if w.account.healthDeficit > 0 then .error (.ProgramError 6007) -- check_account_init_health
  else .ok { w with account := { w.account with flags := { w.account.flags with inFlashloan := false } } }

/-- `instructions/marginfi_account/liquidate.rs:788-796` (VERBATIM):
    Notice `LendingAccountLiquidate` ONLY checks `!liquidatee.get_flag(ACCOUNT_IN_RECEIVERSHIP)`!
    It does NOT check `ACCOUNT_IN_ORDER_EXECUTION`, `ACCOUNT_IN_REBALANCE`, `ACCOUNT_IN_FLASHLOAN`,
    and does NOT call `validate_not_cpi_by_stack_height()`. -/
def stepClassicLiquidateCheck (w : MarginfiWorld) : RuntimeResult Unit :=
  if w.bank.paused then .error (.ProgramError 6001)
  else if w.account.flags.inReceivership then .error (.ProgramError 6011)
  else if w.account.healthDeficit = 0 then .error (.ProgramError 6012)
  else .ok ()

/-! ### 6. Inductive Invariant Preservation Proofs -/

theorem stepDeposit_preserves_inv {w w' : MarginfiWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepDeposit w amt = .ok w') :
    GlobalInv w' ∧ w'.vaultBalance ≥ w.vaultBalance := by
  unfold stepDeposit at hOk
  obtain ⟨hAct, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  by_cases hZ : amt = 0
  · simp [hZ] at hOk; subst hOk; exact ⟨hInv, Nat.le_refl _⟩
  · simp only [hZ, ↓reduceIte] at hOk
    obtain ⟨hCap, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hMono, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨hDiff, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
    rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hNK : w.bank.killedByBankruptcy = false := by cases hk : w.bank.killedByBankruptcy <;> simp_all
    refine ⟨⟨h1, h2, by simp only; omega, h4, ?_, ?_, ?_, h8, h9, h10⟩, Nat.le_add_right _ _⟩
    · intro _; have := h5 hNK; simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
    · simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
    · simp only [BankState.totalAssets] at *; omega

theorem stepWithdraw_preserves_inv {w w' : MarginfiWorld} {shares : Nat}
    (hInv : GlobalInv w) (hOk : stepWithdraw w shares = .ok w') :
    GlobalInv w' ∧ w'.account.assetShares = w.account.assetShares - shares := by
  unfold stepWithdraw at hOk
  obtain ⟨hAct, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hSh, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hUtil, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hVault, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hCons, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hSubLe : assetAmountFloor (w.bank.totalAssetShares - shares) w.bank.assetShareValue ≤
      assetAmountFloor w.bank.totalAssetShares w.bank.assetShareValue :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine ⟨⟨h1, h2, by simp only; omega, h4, ?_, ?_, ?_, h8, h9, h10⟩, rfl⟩
  · intro _; simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
  · simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
  · simp only [BankState.totalAssets] at *; omega

theorem stepBorrow_preserves_inv {w w' : MarginfiWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepBorrow w amt = .ok w') :
    GlobalInv w' ∧ w'.bank.totalAssetShares = w.bank.totalAssetShares := by
  unfold stepBorrow at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBL, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hUtil, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hCons, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨⟨h1, h2, h3, by simp only; omega, ?_, ?_, h7, ?_, h9, h10⟩, rfl⟩
  · intro _; simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
  · simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
  · simp only [BankState.totalLiabilities] at *; omega

theorem stepRepay_preserves_inv {w w' : MarginfiWorld} {shares : Nat}
    (hInv : GlobalInv w) (hOk : stepRepay w shares = .ok w') :
    GlobalInv w' ∧ w'.vaultBalance ≥ w.vaultBalance := by
  unfold stepRepay at hOk
  obtain ⟨hAct, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hSh, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hCons, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hNK : w.bank.killedByBankruptcy = false := by cases hk : w.bank.killedByBankruptcy <;> simp_all
  have hLiabLe : assetAmountFloor (w.bank.totalLiabilityShares - shares) w.bank.liabilityShareValue ≤
      assetAmountFloor w.bank.totalLiabilityShares w.bank.liabilityShareValue :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine ⟨⟨h1, h2, h3, by simp only; omega, ?_, ?_, h7, ?_, h9, h10⟩, Nat.le_add_right _ _⟩
  · intro _; have := h5 hNK; simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
  · simp only [BankState.totalAssets, BankState.totalLiabilities] at *; omega
  · simp only [BankState.totalLiabilities] at *; omega

theorem stepStartFlashloan_preserves_inv {w w' : MarginfiWorld} {isCpi hasEnd : Bool}
    (hInv : GlobalInv w) (hOk : stepStartFlashloan w isCpi hasEnd = .ok w') :
    GlobalInv w' ∧ isCpi = false ∧ hasEnd = true ∧ w'.account.flags.inFlashloan = true := by
  unfold stepStartFlashloan at hOk
  obtain ⟨hC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hF, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩
  have hNotRec : w.account.flags.inReceivership = false := by
    cases hr : w.account.flags.inReceivership <;> simp_all
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩, ?_, ?_, rfl⟩
  · simp [hNotRec]
  · cases isCpi <;> simp_all
  · cases hasEnd <;> simp_all

theorem stepEndFlashloan_preserves_inv {w w' : MarginfiWorld} {isCpi : Bool}
    (hInv : GlobalInv w) (hOk : stepEndFlashloan w isCpi = .ok w') :
    GlobalInv w' ∧ w'.account.flags.inFlashloan = false ∧ w'.account.healthDeficit = 0 := by
  unfold stepEndFlashloan at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hH, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp, h10⟩, rfl, by simp only; omega⟩

inductive MarginfiAction where
  | deposit (amt : Nat) | withdraw (shares : Nat) | borrow (amt : Nat) | repay (shares : Nat)
  | startFlashloan (isCpi hasEnd : Bool) | endFlashloan (isCpi : Bool)

def marginfiSystem (init : MarginfiWorld → Prop) : SolanaSystem MarginfiWorld MarginfiAction where
  init := init
  step w act := match act with
    | .deposit a           => stepDeposit w a
    | .withdraw s          => stepWithdraw w s
    | .borrow a            => stepBorrow w a
    | .repay s             => stepRepay w s
    | .startFlashloan c e  => stepStartFlashloan w c e
    | .endFlashloan c      => stepEndFlashloan w c

theorem marginfi_global_inductive_invariant (init : MarginfiWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv w) :
    ∀ w, Reachable (marginfiSystem init) w → GlobalInv w := by
  apply inductive_invariant (marginfiSystem init) GlobalInv hInit
  intro w act w' hInv hStep
  cases act with
  | deposit a          => exact (stepDeposit_preserves_inv hInv hStep).1
  | withdraw s         => exact (stepWithdraw_preserves_inv hInv hStep).1
  | borrow a           => exact (stepBorrow_preserves_inv hInv hStep).1
  | repay s            => exact (stepRepay_preserves_inv hInv hStep).1
  | startFlashloan c e => exact (stepStartFlashloan_preserves_inv hInv hStep).1
  | endFlashloan c     => exact (stepEndFlashloan_preserves_inv hInv hStep).1

/-! ### 7. Concrete Counterexample: Missing Sandwich Flags in `LendingAccountLiquidate` -/

/-- **Counterexample (`instructions/marginfi_account/liquidate.rs:788-796`, `withdraw.rs:232`)**:
    During `ACCOUNT_IN_ORDER_EXECUTION` / `ACCOUNT_IN_REBALANCE`, `withdraw` skips its health
    check (`defersHealth = true`), leaving an initially healthy account transiently unhealthy
    (`healthDeficit > 0`). `LendingAccountLiquidate` ONLY checks `!ACCOUNT_IN_RECEIVERSHIP`
    (omitting `ACCOUNT_IN_ORDER_EXECUTION | ACCOUNT_IN_REBALANCE | ACCOUNT_IN_FLASHLOAN` and
    `validate_not_cpi_by_stack_height()`), so `stepClassicLiquidateCheck` succeeds mid-sandwich. -/
theorem counterexample_classic_liquidate_during_order_execution :
    ∃ w : MarginfiWorld,
      GlobalInv w ∧ w.account.flags.inOrderExecution = true ∧
      w.account.flags.defersHealth = true ∧ w.account.healthDeficit > 0 ∧
      stepClassicLiquidateCheck w = .ok () := by
  let w : MarginfiWorld := {
    bank := {
      totalAssetShares := 1000, totalLiabilityShares := 500, assetShareValue := SCALE,
      liabilityShareValue := SCALE, collectedGroupFees := 0, collectedInsFees := 0,
      collectedPremiumFees := 0, depositLimit := 1000000, borrowLimit := 1000000,
      killedByBankruptcy := false, paused := false }
    account := {
      flags := { inOrderExecution := true }, assetShares := 0,
      liabilityShares := 500, healthDeficit := 100 }
    vaultBalance := 500, insuranceVault := 0
    mintInfo := {
      programKind := .splToken, decimals := 6, supply := 1000000,
      isInitialized := true, mintAuthority := none, freezeAuthority := none } }
  refine ⟨w, ?_, rfl, rfl, by decide, rfl⟩
  refine ⟨fun _ => Nat.le_refl _, Nat.le_refl _, by decide, by decide,
    fun _ => by decide, by decide, by decide, by decide, by decide, by decide⟩

end Solana.Protocols.MarginfiV2
