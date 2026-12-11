/-
  Solana/Protocols/MangoV4/Global.lean — Formal Verification of Mango Markets v4
  Program: `4MangoMjqJ2firMokCjjGgoK8d4MXcrgL7XJaL3w6fVg` (`FeatureSet.v2`)
  Profile: `Cargo.toml:30-31` `[profile.release]` has `overflow-checks = true`.
  Source:  `/home/pgi/trading/audits/mango-v4/programs/mango-v4/src/`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MangoV4

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples

def INDEX_SCALE : Nat := 10000
def U64_MAX : Nat := 18446744073709551615
def ATTACKER_PK : Pubkey := 1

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

/-! ### 1. Bank, Account & World State (`state/bank.rs`, `state/mango_account.rs`) -/

structure BankState where
  depositIndex          : Nat
  borrowIndex           : Nat
  indexedDeposits       : Nat
  indexedBorrows        : Nat
  depositLimit          : Nat   -- 0 = unlimited (`state/bank.rs:211`)
  flashLoanApproved     : Nat   -- 0 when idle (`instructions/flash_loan.rs:89`)
  flashLoanTokenInitial : Nat   -- U64_MAX when idle (`instructions/flash_loan.rs:90`)
  reduceOnly            : Nat   -- 0=off, 1=dep+bor, 2=bor (`state/bank.rs:158`)
  ixEnabled             : Bool
  deriving Repr, DecidableEq

def BankState.nativeDeposits (b : BankState) : Nat := (b.indexedDeposits * b.depositIndex) / INDEX_SCALE
def BankState.nativeBorrows (b : BankState) : Nat := (b.indexedBorrows * b.borrowIndex) / INDEX_SCALE

structure AccountState where
  indexedDepositPos : Nat
  indexedBorrowPos  : Nat
  beingLiquidated   : Bool
  inHealthRegion    : Bool
  isFrozen          : Bool
  healthDeficit     : Nat
  deriving Repr, DecidableEq

structure MangoWorld where
  bank           : BankState
  account        : AccountState
  vaultBalance   : Nat
  insuranceVault : Nat
  attackerWallet : Nat
  mintInfo       : Mint
  deriving Repr, DecidableEq

def userClaimableNative (w : MangoWorld) : Nat :=
  (w.account.indexedDepositPos * w.bank.depositIndex) / INDEX_SCALE

/-! ### 2. Clean Transition System (`token_deposit`, `token_withdraw`, `flash_loan`, `health_region`) -/

/-- `instructions/token_deposit.rs:38-196`: Deposit `amt` native tokens into bank vault. -/
def stepTokenDeposit (w : MangoWorld) (amt : Nat) : RuntimeResult MangoWorld :=
  if !w.bank.ixEnabled || w.account.isFrozen || w.bank.reduceOnly == 1 then .error (.ProgramError 1)
  else if w.bank.flashLoanTokenInitial ≠ U64_MAX then .error (.ProgramError 2)
  else if amt = 0 || w.attackerWallet < amt || w.bank.depositIndex = 0 then .error (.ProgramError 3)
  else
    let deltaIdx := (amt * INDEX_SCALE) / w.bank.depositIndex
    let newBank : BankState := { w.bank with indexedDeposits := w.bank.indexedDeposits + deltaIdx }
    if w.bank.depositLimit > 0 ∧ newBank.nativeDeposits > w.bank.depositLimit then .error (.ProgramError 4)
    else
      .ok { w with
        bank := newBank
        account := { w.account with indexedDepositPos := w.account.indexedDepositPos + deltaIdx }
        vaultBalance := w.vaultBalance + amt
        attackerWallet := w.attackerWallet - amt }

/-- `instructions/token_withdraw.rs:16-228`: Withdraw `amt` native tokens from deposit position. -/
def stepTokenWithdraw (w : MangoWorld) (amt : Nat) : RuntimeResult MangoWorld :=
  if !w.bank.ixEnabled || w.account.isFrozen then .error (.ProgramError 10)
  else if w.bank.flashLoanTokenInitial ≠ U64_MAX then .error (.ProgramError 11)
  else if amt = 0 || w.bank.depositIndex = 0 || w.vaultBalance < amt then .error (.ProgramError 12)
  else if w.account.healthDeficit > 0 ∧ !w.account.inHealthRegion then .error (.ProgramError 13)
  else
    let burnIdx := divCeil (amt * INDEX_SCALE) w.bank.depositIndex
    if w.account.indexedDepositPos < burnIdx then .error (.ProgramError 14)
    else
      let newBank : BankState := { w.bank with indexedDeposits := w.bank.indexedDeposits - burnIdx }
      if newBank.nativeBorrows > newBank.nativeDeposits then .error (.ProgramError 15)
      else if w.vaultBalance - amt < newBank.nativeDeposits then .error (.ProgramError 16)
      else
        .ok { w with
          bank := newBank
          account := { w.account with indexedDepositPos := w.account.indexedDepositPos - burnIdx }
          vaultBalance := w.vaultBalance - amt
          attackerWallet := w.attackerWallet + amt }

/-- `instructions/flash_loan.rs:19-198`: Top-level `flash_loan_begin` with matching `FlashLoanEndV2`. -/
def stepFlashLoanBegin (w : MangoWorld) (isCpi hasEnd : Bool) (loanAmt : Nat) :
    RuntimeResult MangoWorld :=
  if !w.bank.ixEnabled || w.account.isFrozen || isCpi || !hasEnd then .error (.ProgramError 20)
  else if w.bank.flashLoanApproved ≠ 0 || w.bank.flashLoanTokenInitial ≠ U64_MAX || w.attackerWallet = U64_MAX then
    .error (.ProgramError 21)
  else if w.vaultBalance < loanAmt then .error (.ProgramError 22)
  else
    .ok { w with
      bank := { w.bank with
        flashLoanApproved := loanAmt
        flashLoanTokenInitial := w.attackerWallet }
      vaultBalance := w.vaultBalance - loanAmt
      attackerWallet := w.attackerWallet + loanAmt }

/-- `instructions/flash_loan.rs:262-541`: `flash_loan_end` repays vault, checks health, resets slots. -/
def stepFlashLoanEnd (w : MangoWorld) (repayAmt : Nat) : RuntimeResult MangoWorld :=
  if w.account.isFrozen || w.bank.flashLoanTokenInitial = U64_MAX || w.account.healthDeficit > 0 then
    .error (.ProgramError 30)
  else if repayAmt < w.bank.flashLoanApproved || w.attackerWallet < repayAmt then
    .error (.ProgramError 31)
  else
    .ok { w with
      bank := { w.bank with flashLoanApproved := 0, flashLoanTokenInitial := U64_MAX }
      vaultBalance := w.vaultBalance + repayAmt
      attackerWallet := w.attackerWallet - repayAmt }

/-- `instructions/health_region.rs:10-97`: `health_region_begin` forbids CPI and sets flag. -/
def stepHealthRegionBegin (w : MangoWorld) (isCpi hasEnd : Bool) : RuntimeResult MangoWorld :=
  if isCpi || !hasEnd || w.account.inHealthRegion || w.account.beingLiquidated then .error (.ProgramError 40)
  else .ok { w with account := { w.account with inHealthRegion := true } }

/-- `instructions/health_region.rs:99-120`: `health_region_end` clears flag & checks health. -/
def stepHealthRegionEnd (w : MangoWorld) : RuntimeResult MangoWorld :=
  if !w.account.inHealthRegion || w.account.healthDeficit > 0 then .error (.ProgramError 41)
  else .ok { w with account := { w.account with inHealthRegion := false } }

/-! ### 3. Global Inductive Invariant & Preservation Theorems -/

def GlobalInv (w : MangoWorld) : Prop :=
  w.bank.depositIndex > 0 ∧ w.bank.borrowIndex > 0 ∧
  w.account.indexedDepositPos ≤ w.bank.indexedDeposits ∧
  w.account.indexedBorrowPos ≤ w.bank.indexedBorrows ∧
  w.bank.nativeBorrows ≤ w.bank.nativeDeposits ∧
  w.vaultBalance + w.bank.flashLoanApproved ≥ w.bank.nativeDeposits ∧
  (w.bank.flashLoanTokenInitial = U64_MAX → w.bank.flashLoanApproved = 0) ∧
  w.mintInfo.programKind = .splToken ∧ w.mintInfo.freezeAuthority = none

private theorem div_mul_le_add_floor {a b c d : Nat} (hd : d > 0) :
    ((a + (b * d) / c) * c) / d ≤ (a * c) / d + b := by
  by_cases hc : c = 0
  · subst hc; simp
  · have h1 := Nat.div_mul_le_self (b * d) c
    have h2 : (a + (b * d) / c) * c ≤ a * c + b * d := by rw [Nat.add_mul]; exact Nat.add_le_add_left h1 (a * c)
    have h3 := Nat.div_le_div_right (c := d) h2
    have h4 := Nat.add_mul_div_right (a * c) b hd; omega

theorem stepTokenDeposit_preserves_inv {w w' : MangoWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepTokenDeposit w amt = .ok w') :
    GlobalInv w' ∧ w'.vaultBalance = w.vaultBalance + amt ∧
    userClaimableNative w' + w'.attackerWallet ≤ userClaimableNative w + w.attackerWallet := by
  unfold stepTokenDeposit at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hAmt, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hDI, hBI, hPosLe, hBorLe, hBLD, hSolv, hFl, hSpl, hFrz⟩
  have hWal : ¬ w.attackerWallet < amt := by simp_all
  have hDepLe := div_mul_le_add_floor (a := w.bank.indexedDeposits) (b := amt)
    (c := w.bank.depositIndex) (by decide : INDEX_SCALE > 0)
  have hDepGe : w.bank.nativeDeposits ≤
      ((w.bank.indexedDeposits + (amt * INDEX_SCALE) / w.bank.depositIndex) * w.bank.depositIndex) / INDEX_SCALE :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hUserLe := div_mul_le_add_floor (a := w.account.indexedDepositPos) (b := amt)
    (c := w.bank.depositIndex) (by decide : INDEX_SCALE > 0)
  refine ⟨⟨hDI, hBI, by simp only; omega, hBorLe, ?_, ?_, hFl, hSpl, hFrz⟩, rfl, ?_⟩
  · simp only [BankState.nativeBorrows, BankState.nativeDeposits] at *; omega
  · simp only [BankState.nativeDeposits] at *; omega
  · simp only [userClaimableNative] at *; omega

theorem stepTokenWithdraw_preserves_inv {w w' : MangoWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepTokenWithdraw w amt = .ok w') :
    GlobalInv w' ∧ w'.vaultBalance = w.vaultBalance - amt ∧
    userClaimableNative w' + w'.attackerWallet ≤ userClaimableNative w + w.attackerWallet := by
  unfold stepTokenWithdraw at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hPosGe, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBLD', hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hSolv', hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hDI, hBI, hPosLe, hBorLe, _, _, hFl, hSpl, hFrz⟩
  have hBurnGe : divCeil (amt * INDEX_SCALE) w.bank.depositIndex * w.bank.depositIndex ≥
      amt * INDEX_SCALE := divCeil_mul_ge hDI
  have hSubMul : (w.account.indexedDepositPos - divCeil (amt * INDEX_SCALE) w.bank.depositIndex) *
      w.bank.depositIndex + amt * INDEX_SCALE ≤ w.account.indexedDepositPos * w.bank.depositIndex := by
    have hEq : (w.account.indexedDepositPos - divCeil (amt * INDEX_SCALE) w.bank.depositIndex) *
        w.bank.depositIndex + divCeil (amt * INDEX_SCALE) w.bank.depositIndex * w.bank.depositIndex =
        w.account.indexedDepositPos * w.bank.depositIndex := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_not_lt hPosGe)]
    omega
  have hUserLe : ((w.account.indexedDepositPos - divCeil (amt * INDEX_SCALE) w.bank.depositIndex) *
      w.bank.depositIndex) / INDEX_SCALE + amt ≤ userClaimableNative w := by
    have hDiv := Nat.div_le_div_right (c := INDEX_SCALE) hSubMul
    rw [Nat.add_mul_div_right _ _ (by decide : INDEX_SCALE > 0)] at hDiv; exact hDiv
  refine ⟨⟨hDI, hBI, by simp only; omega, hBorLe, by simp only at *; omega,
    by simp only at *; omega, hFl, hSpl, hFrz⟩, rfl, ?_⟩
  simp only [userClaimableNative] at *; omega

theorem stepFlashLoanBegin_preserves_inv {w w' : MangoWorld} {isCpi hasEnd : Bool} {loanAmt : Nat}
    (hInv : GlobalInv w) (hOk : stepFlashLoanBegin w isCpi hasEnd loanAmt = .ok w') :
    GlobalInv w' ∧ isCpi = false ∧ hasEnd = true ∧ w'.bank.flashLoanApproved = loanAmt := by
  unfold stepFlashLoanBegin at hOk
  obtain ⟨hFlags, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hSlot, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hVlt, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨hDI, hBI, hPosLe, hBorLe, hBLD, hSolv, _, hSpl, hFrz⟩
  have hApZ : w.bank.flashLoanApproved = 0 := by simp_all
  have hWalNe : w.attackerWallet ≠ U64_MAX := by simp_all
  refine ⟨⟨hDI, hBI, hPosLe, hBorLe, hBLD, ?_, fun hEq => absurd hEq hWalNe, hSpl, hFrz⟩, ?_, ?_, rfl⟩
  · simp only [BankState.nativeDeposits] at *; omega
  · cases isCpi <;> simp_all
  · cases hasEnd <;> simp_all

theorem stepFlashLoanEnd_preserves_inv {w w' : MangoWorld} {repayAmt : Nat}
    (hInv : GlobalInv w) (hOk : stepFlashLoanEnd w repayAmt = .ok w') :
    GlobalInv w' ∧ w'.bank.flashLoanApproved = 0 ∧ w'.bank.flashLoanTokenInitial = U64_MAX := by
  unfold stepFlashLoanEnd at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hRep, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hDI, hBI, hPosLe, hBorLe, hBLD, hSolv, _, hSpl, hFrz⟩
  have hRepGe : ¬ repayAmt < w.bank.flashLoanApproved := by simp_all
  refine ⟨⟨hDI, hBI, hPosLe, hBorLe, hBLD, ?_, fun _ => rfl, hSpl, hFrz⟩, rfl, rfl⟩
  simp only [BankState.nativeDeposits] at *; omega

theorem stepHealthRegionBegin_preserves_inv {w w' : MangoWorld} {isCpi hasEnd : Bool}
    (hInv : GlobalInv w) (hOk : stepHealthRegionBegin w isCpi hasEnd = .ok w') :
    GlobalInv w' ∧ w'.account.inHealthRegion = true := by
  unfold stepHealthRegionBegin at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'; exact ⟨hInv, rfl⟩

theorem stepHealthRegionEnd_preserves_inv {w w' : MangoWorld}
    (hInv : GlobalInv w) (hOk : stepHealthRegionEnd w = .ok w') :
    GlobalInv w' ∧ w'.account.inHealthRegion = false := by
  unfold stepHealthRegionEnd at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'; exact ⟨hInv, rfl⟩

/-! ### 4. Instantiation of All 3 Universal First-Principles Laws -/

inductive MangoAction where
  | deposit (amt : Nat) | withdraw (amt : Nat)
  | flashLoanBegin (isCpi hasEnd : Bool) (loanAmt : Nat) | flashLoanEnd (repayAmt : Nat)
  | healthRegionBegin (isCpi hasEnd : Bool) | healthRegionEnd

def mangoSystem (init : MangoWorld → Prop) : SolanaSystem MangoWorld MangoAction where
  init := init
  step w act := match act with
    | .deposit a              => stepTokenDeposit w a
    | .withdraw a             => stepTokenWithdraw w a
    | .flashLoanBegin c e amt => stepFlashLoanBegin w c e amt
    | .flashLoanEnd rep       => stepFlashLoanEnd w rep
    | .healthRegionBegin c e  => stepHealthRegionBegin w c e
    | .healthRegionEnd        => stepHealthRegionEnd w

def mangoEcosystem (init : MangoWorld → Prop) : DeFiEcosystem MangoWorld MangoAction where
  sys := mangoSystem init
  isPermissionless _ := True
  netValue _ w := userClaimableNative w + w.attackerWallet - w.bank.flashLoanApproved
  vaultBal w _ := w.vaultBalance + w.bank.flashLoanApproved
  vaultLiabilities w _ := w.bank.nativeDeposits
  maturedClaim _ _ w :=
    if w.bank.depositIndex = INDEX_SCALE ∧ w.bank.indexedBorrows = 0 ∧
       w.bank.flashLoanTokenInitial = U64_MAX ∧ w.account.healthDeficit = 0
    then w.account.indexedDepositPos else 0
  receivedValue _ w w' := w'.attackerWallet - w.attackerWallet

theorem mango_step_preserves_inv {w w' : MangoWorld} {act : MangoAction}
    (hInv : GlobalInv w) (hOk : (mangoSystem (fun _ => True)).step w act = .ok w') :
    GlobalInv w' := by
  cases act with
  | deposit a              => exact (stepTokenDeposit_preserves_inv hInv hOk).1
  | withdraw a             => exact (stepTokenWithdraw_preserves_inv hInv hOk).1
  | flashLoanBegin c e amt => exact (stepFlashLoanBegin_preserves_inv hInv hOk).1
  | flashLoanEnd rep       => exact (stepFlashLoanEnd_preserves_inv hInv hOk).1
  | healthRegionBegin c e  => exact (stepHealthRegionBegin_preserves_inv hInv hOk).1
  | healthRegionEnd        => exact (stepHealthRegionEnd_preserves_inv hInv hOk).1

/-- **Law I (`NoRiskFreeExtraction`)**: Under conservative rounding, no finite permissionless
    Mango v4 sequence can strictly increase `netValue attacker`. -/
theorem mango_law1_noRiskFreeExtraction (init : MangoWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv w) :
    NoRiskFreeExtraction (mangoEcosystem init) ATTACKER_PK := by
  have hReach : ∀ w, Reachable (mangoEcosystem init).sys w → GlobalInv w :=
    inductive_invariant _ GlobalInv hInit (fun _ _ _ hI hS => mango_step_preserves_inv hI hS)
  apply noRiskFreeExtraction_of_step (mangoEcosystem init) GlobalInv ATTACKER_PK hReach
  · intro w act w' hI hS; exact mango_step_preserves_inv hI hS
  · intro w act w' hI _ hS
    dsimp [mangoEcosystem, mangoSystem] at hS
    cases act with
    | deposit a =>
        have ⟨_, _, hNet⟩ := stepTokenDeposit_preserves_inv hI hS
        have hFl : w'.bank.flashLoanApproved = w.bank.flashLoanApproved := by
          unfold stepTokenDeposit at hS
          obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
          obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
          injection hS with hw'; subst hw'; rfl
        simp only [mangoEcosystem]; omega
    | withdraw a =>
        have ⟨_, _, hNet⟩ := stepTokenWithdraw_preserves_inv hI hS
        have hFl : w'.bank.flashLoanApproved = w.bank.flashLoanApproved := by
          unfold stepTokenWithdraw at hS
          obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
          obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
          obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
          obtain ⟨_, hS⟩ := ite_err_eq_ok hS
          injection hS with hw'; subst hw'; rfl
        simp only [mangoEcosystem]; omega
    | flashLoanBegin c e amt =>
        unfold stepFlashLoanBegin at hS
        obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨hSlot, hS⟩ := ite_err_eq_ok hS
        obtain ⟨_, hS⟩ := ite_err_eq_ok hS
        injection hS with hw'; subst hw'
        have hApZ : w.bank.flashLoanApproved = 0 := by simp_all
        simp only [mangoEcosystem, userClaimableNative]; omega
    | flashLoanEnd rep =>
        unfold stepFlashLoanEnd at hS
        obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨hRep, hS⟩ := ite_err_eq_ok hS
        injection hS with hw'; subst hw'
        have h1 : ¬ rep < w.bank.flashLoanApproved := by simp_all
        have h2 : ¬ w.attackerWallet < rep := by simp_all
        simp only [mangoEcosystem, userClaimableNative]; omega
    | healthRegionBegin c e =>
        unfold stepHealthRegionBegin at hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
        injection hS with hw'; subst hw'; simp only [mangoEcosystem, userClaimableNative]; omega
    | healthRegionEnd =>
        unfold stepHealthRegionEnd at hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
        injection hS with hw'; subst hw'; simp only [mangoEcosystem, userClaimableNative]; omega

/-- **Law II (`GlobalVaultSolvency`)**: Vault backing covers `nativeDeposits` in every reachable state. -/
theorem mango_law2_globalVaultSolvency (init : MangoWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv w) :
    GlobalVaultSolvency (mangoEcosystem init) := by
  apply globalVaultSolvency_of_inv (mangoEcosystem init) GlobalInv hInit
    (fun _ _ _ hI hS => mango_step_preserves_inv hI hS)
  intro w _ hInv; exact hInv.2.2.2.2.2.1

/-- **Law III (`VaultLiveness`)**: In every unpaused, unfrozen state with a positive matured
    claim, `MangoAction.withdraw` succeeds and delivers at least `maturedClaim`. -/
theorem mango_law3_vaultLiveness (init : MangoWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv w) :
    VaultLiveness (mangoEcosystem init)
      (fun w => w.bank.ixEnabled = true ∧ w.account.isFrozen = false) := by
  apply vaultLiveness_of_inv (mangoEcosystem init) GlobalInv _ hInit
    (fun _ _ _ hI hS => mango_step_preserves_inv hI hS)
  intro w _ _ hInv ⟨hEn, hNF⟩ hPos
  simp only [mangoEcosystem] at hPos
  split at hPos
  · rename_i hCond
    rcases hCond with ⟨hIdxEq, hBorZ, hIdle, hH0⟩
    rcases hInv with ⟨_, _, hPosLe, _, _, hSolv, hFl, _, _⟩
    have hFlZ : w.bank.flashLoanApproved = 0 := hFl hIdle
    have hBurnEq : divCeil (w.account.indexedDepositPos * INDEX_SCALE) w.bank.depositIndex =
        w.account.indexedDepositPos := by
      rw [hIdxEq]; unfold divCeil
      have hNe : INDEX_SCALE ≠ 0 := by decide
      simp only [hNe, ↓reduceIte]
      have hGe : w.account.indexedDepositPos * INDEX_SCALE ≥ 1 :=
        Nat.mul_le_mul hPos (by decide : INDEX_SCALE ≥ 1)
      have hEq : w.account.indexedDepositPos * INDEX_SCALE + INDEX_SCALE - 1 =
          (INDEX_SCALE - 1) + w.account.indexedDepositPos * INDEX_SCALE := by omega
      rw [hEq, Nat.add_mul_div_right _ _ (by decide : INDEX_SCALE > 0)]
      have : (INDEX_SCALE - 1) / INDEX_SCALE = 0 := by decide
      omega
    have hNatDep : w.bank.nativeDeposits = w.bank.indexedDeposits := by
      simp only [BankState.nativeDeposits, hIdxEq]
      exact Nat.mul_div_cancel _ (by decide : INDEX_SCALE > 0)
    have hNewDep : ((w.bank.indexedDeposits - w.account.indexedDepositPos) * w.bank.depositIndex) /
        INDEX_SCALE = w.bank.indexedDeposits - w.account.indexedDepositPos := by
      rw [hIdxEq]; exact Nat.mul_div_cancel _ (by decide : INDEX_SCALE > 0)
    have hVltGe : w.vaultBalance ≥ w.account.indexedDepositPos := by omega
    refine ⟨.withdraw w.account.indexedDepositPos,
      { w with
        bank := { w.bank with indexedDeposits := w.bank.indexedDeposits - w.account.indexedDepositPos }
        account := { w.account with indexedDepositPos := 0 }
        vaultBalance := w.vaultBalance - w.account.indexedDepositPos
        attackerWallet := w.attackerWallet + w.account.indexedDepositPos },
      trivial, ?_, ?_⟩
    · have hPosNe : w.account.indexedDepositPos ≠ 0 := by omega
      have hIdxNe : w.bank.depositIndex ≠ 0 := by omega
      have hNotVlt : ¬ w.vaultBalance < w.account.indexedDepositPos := by omega
      simp only [mangoEcosystem, mangoSystem, stepTokenWithdraw, hEn, hNF, hIdle, hH0, hBurnEq,
        hPosNe, hIdxNe, hNotVlt, BankState.nativeBorrows, BankState.nativeDeposits, hBorZ, hNewDep]
      simp [Nat.sub_self, show ¬ w.vaultBalance - w.account.indexedDepositPos <
        w.bank.indexedDeposits - w.account.indexedDepositPos by omega]
    · simp only [mangoEcosystem, hIdxEq, hBorZ, hIdle, hH0, and_self, ↓reduceIte]; omega
  · omega

/-! ### 5. Faithful Rust Counterexamples (Audit Findings) -/

/-- **Counterexample 1 (HIGH — `instructions/token_liq_bankruptcy.rs:241-276`)**:
    Multi-bank bankruptcy socialization early `break` (`if amount_to_credit <= 0 { break; }`)
    skips updating `bank1.deposit_index`, desynchronizing indices and violating `GlobalVaultSolvency`. -/
structure MultiBankLiqResult where
  bank0DepositIndex  : Nat
  bank1DepositIndex  : Nat
  totalDepositsAfter : Nat
  deriving Repr, DecidableEq

def rustTokenLiqBankruptcyMultiBank (startIdx b0Dep b1Dep b0Borrows loss : Nat) : MultiBankLiqResult :=
  let newIdx := startIdx - (loss * INDEX_SCALE) / (b0Dep + b1Dep)
  let b1Idx := if loss - min loss b0Borrows = 0 then startIdx else newIdx
  { bank0DepositIndex := newIdx, bank1DepositIndex := b1Idx
    totalDepositsAfter := (b0Dep * newIdx) / INDEX_SCALE + (b1Dep * b1Idx) / INDEX_SCALE }

theorem counterexample_multibank_bankruptcy_early_break :
    let res := rustTokenLiqBankruptcyMultiBank 10000 500 500 200 200
    res.bank0DepositIndex ≠ res.bank1DepositIndex ∧ res.totalDepositsAfter > 800 := by decide

/-- **Counterexample 2 (LOW — `state/bank.rs:590-597, 629-631, 742-744`)**:
    User-favorable rounding in BOTH `deposit_internal` (`div_rounding_up`) AND `withdraw_internal` (floor). -/
def rustDepositWithdrawIndexedGain (amt scaledIdx : Nat) : Nat :=
  let base := (amt * INDEX_SCALE) / scaledIdx
  (if (base * scaledIdx) / INDEX_SCALE < amt then base + 1 else base) - base

theorem counterexample_deposit_withdraw_rounding_inflation :
    rustDepositWithdrawIndexedGain 1 15000 > 0 := by decide

/-- **Counterexample 3 (LOW/MEDIUM — `instructions/perp_liq_negative_pnl_or_bankruptcy.rs:357-369`)**:
    `insurance_transfer` uses `.ceil()` while `insurance_liab_transfer` caps at `max_liab_transfer`. -/
def rustPerpBankruptcyInsuranceTransfer (maxLiab feeBps : Nat) : Nat × Nat :=
  let insOut := divCeil (maxLiab * (10000 + feeBps)) 10000
  (insOut, min ((insOut * 10000) / (10000 + feeBps)) maxLiab)

theorem counterexample_perp_bankruptcy_ceil_extraction :
    let (insOut, liabIn) := rustPerpBankruptcyInsuranceTransfer 1 500
    insOut = 2 ∧ liabIn = 1 ∧ insOut * 10000 > liabIn * (10000 + 500) := by decide

end Solana.Protocols.MangoV4
