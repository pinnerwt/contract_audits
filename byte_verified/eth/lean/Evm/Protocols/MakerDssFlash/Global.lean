/-
  Evm/Protocols/MakerDssFlash/Global.lean — Formal Verification of MakerDAO DSS Flash (`DssFlash.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/dss-flash/src/`):
    `flash.sol` (45-183: `DssFlash`, `rely`/`deny`/`auth`, `lock`, `file`, `maxFlashLoan`, `flashFee`,
    `flashLoan`, `vatDaiFlashLoan`), `base/FlashLoanReceiverBase.sol` (23-57).
  Composes raw subsystems (`stepFlash` + `stepGovernance`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.MakerDssFlash
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def RAY : Nat := 1_000_000_000_000_000_000_000_000_000                                 -- `src/flash.sol:95` (`10**27`)
def RAD : Nat := 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000         -- `src/flash.sol:96` (`10**45`)
def CALLBACK_SUCCESS : Nat := 0x439148f0                                               -- `src/flash.sol:64`
def CALLBACK_SUCCESS_VAT_DAI : Nat := 0x3b8434a1                                       -- `src/flash.sol:65`
def DAI_TOKEN : Address := addr 0x6B17                                                 -- DAI (`src/flash.sol:59`)
def DSS_FLASH : Address := addr 0x1EB4                                                 -- `DssFlash` (`src/flash.sol:45`)

inductive FlashAccount where | borrower | alice | dssFlash | governance deriving DecidableEq, Repr, Inhabited
def FlashAccount.toAddr : FlashAccount → Address
  | .borrower => addr 0xB077 | .alice => addr 0xA11CE | .dssFlash => DSS_FLASH | .governance => addr 0x60B

/-- Adversarial multi-account global state for MakerDAO `DssFlash` (`src/flash.sol:45-183`). -/
structure MakerDssFlashWorld where
  daiSupply      : Nat                -- ERC-20 DAI total supply [wad]
  daiBal         : FlashAccount → Nat -- ERC-20 DAI balances [wad] (`src/flash.sol:24,145,154`)
  vatDai         : FlashAccount → Nat -- Internal `Vat.dai[usr]` balances [rad] (`src/flash.sol:38,170,179`)
  vatSinFlash    : Nat                -- `Vat.sin[address(this)]` flash debt [rad] (`src/flash.sol:144,156,170,179`)
  vatVice        : Nat                -- `Vat.vice` total unbacked debt [rad]
  maxCeiling     : Nat                -- `max` debt ceiling [wad] (`src/flash.sol:61,105`)
  toll           : Nat                -- Fee rate (`0` unconditionally in `DssFlash` v2, `src/flash.sol:129`)
  vowBal         : Nat                -- `vow` fee settlement balance (`0` under zero-toll `DssFlash`)
  locked         : Nat                -- `locked` reentrancy guard (`0` or `1`, `src/flash.sol:62,74-79`)
  vatLive        : Nat                -- `vat.live()` (`1` active, `0` shutdown, `src/flash.sol:140,168`)
  wards          : FlashAccount → Nat -- `wards[usr]` auth mapping (`src/flash.sol:48-54`)
  activeLoanKind : Nat                -- `0` idle, `1` `flashLoan`, `2` `vatDaiFlashLoan`
  activeLoanAmt  : Nat                -- In-flight principal ([wad] for kind 1, [rad] for kind 2)
  activeBorrower : FlashAccount       -- Active flash-loan receiver
  callStack      : List CallFrame     -- Explicit EVM call stack (`Evm.Runtime.Calls`)
  daiSpec        : TokenSpec          -- DAI ERC-20 spec

def updAcc (f : FlashAccount → Nat) (a : FlashAccount) (v : Nat) : FlashAccount → Nat := fun x => if x == a then v else f x
def sumAcc (f : FlashAccount → Nat) : Nat := f .borrower + f .alice + f .dssFlash + f .governance

/-- `DssFlash.maxFlashLoan` (`src/flash.sol:112-120`) & `flashFee` (`src/flash.sol:122-130`). -/
def maxFlashLoan (s : MakerDssFlashWorld) (token : Address) : Nat :=
  if token == DAI_TOKEN && s.locked == 0 then s.maxCeiling else 0
def flashFee (s : MakerDssFlashWorld) (token : Address) (amount : Nat) : RuntimeResult Nat :=
  if token != DAI_TOKEN then .error (.Revert "DssFlash/token-unsupported") else .ok ((amount * s.toll) / RAY)

inductive FlashAction where
  | enterFlashLoan (receiver : FlashAccount) (token : Address) (amount : Nat)
  | resumeFlashLoan (callbackRet : Nat)
  | enterVatDaiFlashLoan (receiver : FlashAccount) (amountRad : Nat)
  | resumeVatDaiFlashLoan (callbackRet : Nat)
  | transferDai (fromAcc toAcc : FlashAccount) (amount : Nat)
  | moveVatDai (fromAcc toAcc : FlashAccount) (amountRad : Nat) deriving DecidableEq, Repr

inductive GovAction where
  | fileMax (caller : FlashAccount) (newMax : Nat) | rely (caller usr : FlashAccount)
  | deny (caller usr : FlashAccount) | shutdownVat (caller : FlashAccount) deriving DecidableEq, Repr

/-- Raw flash-mint & callback frame subsystem (`src/flash.sol:74-79, 132-182`). -/
def stepFlash (s : MakerDssFlashWorld) (act : FlashAction) : RuntimeResult MakerDssFlashWorld :=
  match act with
  | .enterFlashLoan receiver token amount => -- `src/flash.sol:74-79, 132-148`
      if s.locked != 0 then .error (.Revert "DssFlash/reentrancy-guard")
      else if token != DAI_TOKEN then .error (.Revert "DssFlash/token-unsupported")
      else if amount > s.maxCeiling then .error (.Revert "DssFlash/ceiling-exceeded")
      else if s.vatLive != 1 then .error (.Revert "DssFlash/vat-not-live")
      else
        match pushCallFrame HardforkConfig.cancun s.callStack
                { caller := DSS_FLASH, callee := receiver.toAddr, kind := .call, value := 0, locked := true, cachedState := amount } with
        | .error e => .error e
        | .ok stack' =>
            let amt := amount * RAY
            .ok { s with daiSupply := s.daiSupply + amount, daiBal := updAcc s.daiBal receiver (s.daiBal receiver + amount),
                         vatSinFlash := s.vatSinFlash + amt, vatVice := s.vatVice + amt,
                         locked := 1, activeLoanKind := 1, activeLoanAmt := amount, activeBorrower := receiver, callStack := stack' }
  | .resumeFlashLoan callbackRet => -- `src/flash.sol:149-158, 78`
      if s.locked != 1 || s.activeLoanKind != 1 then .error (.Revert "DssFlash/no-active-flash")
      else if callbackRet != CALLBACK_SUCCESS then .error (.Revert "DssFlash/callback-failed")
      else if s.daiBal s.activeBorrower < s.activeLoanAmt then .error .InsufficientBalance
      else
        let amt := s.activeLoanAmt * RAY
        .ok { s with daiSupply := s.daiSupply - s.activeLoanAmt,
                     daiBal := updAcc s.daiBal s.activeBorrower (s.daiBal s.activeBorrower - s.activeLoanAmt),
                     vatSinFlash := s.vatSinFlash - amt, vatVice := s.vatVice - amt,
                     locked := 0, activeLoanKind := 0, activeLoanAmt := 0, callStack := s.callStack.tail }
  | .enterVatDaiFlashLoan receiver amountRad => -- `src/flash.sol:74-79, 162-172`
      if s.locked != 0 then .error (.Revert "DssFlash/reentrancy-guard")
      else if amountRad > s.maxCeiling * RAY then .error (.Revert "DssFlash/ceiling-exceeded")
      else if s.vatLive != 1 then .error (.Revert "DssFlash/vat-not-live")
      else
        match pushCallFrame HardforkConfig.cancun s.callStack
                { caller := DSS_FLASH, callee := receiver.toAddr, kind := .call, value := 0, locked := true, cachedState := amountRad } with
        | .error e => .error e
        | .ok stack' =>
            .ok { s with vatDai := updAcc s.vatDai receiver (s.vatDai receiver + amountRad),
                         vatSinFlash := s.vatSinFlash + amountRad, vatVice := s.vatVice + amountRad,
                         locked := 1, activeLoanKind := 2, activeLoanAmt := amountRad, activeBorrower := receiver, callStack := stack' }
  | .resumeVatDaiFlashLoan callbackRet => -- `src/flash.sol:174-181, 78`
      if s.locked != 1 || s.activeLoanKind != 2 then .error (.Revert "DssFlash/no-active-vat-flash")
      else if callbackRet != CALLBACK_SUCCESS_VAT_DAI then .error (.Revert "DssFlash/callback-failed")
      else if s.vatDai .dssFlash < s.activeLoanAmt then .error .InsufficientBalance
      else
        .ok { s with vatDai := updAcc s.vatDai .dssFlash (s.vatDai .dssFlash - s.activeLoanAmt),
                     vatSinFlash := s.vatSinFlash - s.activeLoanAmt, vatVice := s.vatVice - s.activeLoanAmt,
                     locked := 0, activeLoanKind := 0, activeLoanAmt := 0, callStack := s.callStack.tail }
  | .transferDai fromAcc toAcc amount =>
      if s.daiBal fromAcc < amount then .error .InsufficientBalance
      else let b1 := updAcc s.daiBal fromAcc (s.daiBal fromAcc - amount)
           .ok { s with daiBal := updAcc b1 toAcc (b1 toAcc + amount) }
  | .moveVatDai fromAcc toAcc amountRad => -- `FlashLoanReceiverBase.sol:52-55`
      if s.vatDai fromAcc < amountRad then .error .InsufficientBalance
      else let v1 := updAcc s.vatDai fromAcc (s.vatDai fromAcc - amountRad)
           .ok { s with vatDai := updAcc v1 toAcc (v1 toAcc + amountRad) }

/-- Raw governance & Emergency Shutdown subsystem (`src/flash.sol:48-54, 102-109, 140, 168`). -/
def stepGovernance (s : MakerDssFlashWorld) (act : GovAction) : RuntimeResult MakerDssFlashWorld :=
  match act with
  | .fileMax caller newMax => -- `src/flash.sol:102-109`
      if s.wards caller != 1 then .error (.Revert "DssFlash/not-authorized")
      else if newMax > RAD then .error (.Revert "DssFlash/ceiling-too-high")
      else .ok { s with maxCeiling := newMax }
  | .rely caller usr => if s.wards caller != 1 then .error (.Revert "DssFlash/not-authorized") else .ok { s with wards := updAcc s.wards usr 1 }
  | .deny caller usr => if s.wards caller != 1 then .error (.Revert "DssFlash/not-authorized") else .ok { s with wards := updAcc s.wards usr 0 }
  | .shutdownVat caller => if s.wards caller != 1 then .error (.Revert "DssFlash/not-authorized") else .ok { s with vatLive := 0 }

def activeFlashDebtRad (s : MakerDssFlashWorld) : Nat :=
  if s.locked == 0 then 0 else if s.activeLoanKind == 1 then s.activeLoanAmt * RAY else s.activeLoanAmt

/-- **MakerDAO DSS Flash Global Conservation & Ceiling Invariant**:
    Exact ERC-20 DAI conservation, zero-residual flash-mint debt when idle (`locked = 0 → vatSinFlash = 0`),
    ceiling bound `maxCeiling ≤ RAD`, zero toll, and valid reentrancy lock `locked ∈ {0, 1}`. -/
def MakerDssFlashGlobalInv (s : MakerDssFlashWorld) : Prop :=
  sumAcc s.daiBal = s.daiSupply ∧ s.vatSinFlash = activeFlashDebtRad s ∧ s.vatSinFlash ≤ s.vatVice ∧
  s.maxCeiling ≤ RAD ∧ s.toll = 0 ∧ (s.locked = 0 ∨ s.locked = 1) ∧
  (s.locked = 0 → s.vatSinFlash = 0 ∧ s.activeLoanKind = 0 ∧ s.activeLoanAmt = 0) ∧
  (s.locked = 1 → s.activeLoanKind = 1 ∨ s.activeLoanKind = 2)

def dssFlashSystem (init : MakerDssFlashWorld → Prop) :
    EvmSystem MakerDssFlashWorld (Action2 FlashAction GovAction) := compose2 init stepFlash stepGovernance

private theorem sumAcc_upd (f : FlashAccount → Nat) (a : FlashAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v ∧ f a ≤ sumAcc f := by cases a <;> simp [sumAcc, updAcc] <;> omega

theorem stepFlash_preserves_inv (s : MakerDssFlashWorld) (act : FlashAction) (s' : MakerDssFlashWorld)
    (hInv : MakerDssFlashGlobalInv s) (hStep : stepFlash s act = .ok s') : MakerDssFlashGlobalInv s' := by
  rcases hInv with ⟨hSum, hSin, hVice, hMax, hToll, hLock, hIdle, hAct⟩
  cases act with
  | enterFlashLoan receiver token amount =>
      simp only [stepFlash, pushCallFrame] at hStep
      rcases ite_err_eq_ok hStep with ⟨hL0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      split at hStep
      · cases hStep
      · injection hStep with hEq; subst hEq; dsimp only [MakerDssFlashGlobalInv]
        have hL : s.locked = 0 := by revert hL0; cases s.locked <;> simp
        rcases hIdle hL with ⟨hSin0, _, _⟩; have ⟨h1, _⟩ := sumAcc_upd s.daiBal receiver (s.daiBal receiver + amount)
        exact ⟨by omega, by simp [activeFlashDebtRad, hSin0], by omega, hMax, hToll, Or.inr rfl, (fun h => by cases h), fun _ => Or.inl rfl⟩
  | resumeFlashLoan callbackRet =>
      simp only [stepFlash] at hStep
      rcases ite_err_eq_ok hStep with ⟨hCond, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      have hL : s.locked = 1 := by revert hCond; cases s.locked with | zero => simp | succ n => cases n <;> simp
      have hK : s.activeLoanKind = 1 := by revert hCond; rw [hL]; cases s.activeLoanKind with | zero => simp | succ n => cases n <;> simp
      have hSinEq : s.vatSinFlash = s.activeLoanAmt * RAY := by simpa [activeFlashDebtRad, hL, hK] using hSin
      injection hStep with hEq; subst hEq; dsimp only [MakerDssFlashGlobalInv]
      have ⟨h1, hLe⟩ := sumAcc_upd s.daiBal s.activeBorrower (s.daiBal s.activeBorrower - s.activeLoanAmt)
      exact ⟨by omega, by simp [activeFlashDebtRad, hSinEq], by omega, hMax, hToll, Or.inl rfl, fun _ => ⟨by omega, rfl, rfl⟩, (fun h => by cases h)⟩
  | enterVatDaiFlashLoan receiver amountRad =>
      simp only [stepFlash, pushCallFrame] at hStep
      rcases ite_err_eq_ok hStep with ⟨hL0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      split at hStep
      · cases hStep
      · injection hStep with hEq; subst hEq; dsimp only [MakerDssFlashGlobalInv]
        have hL : s.locked = 0 := by revert hL0; cases s.locked <;> simp
        rcases hIdle hL with ⟨hSin0, _, _⟩
        exact ⟨hSum, by simp [activeFlashDebtRad, hSin0], by omega, hMax, hToll, Or.inr rfl, (fun h => by cases h), fun _ => Or.inr rfl⟩
  | resumeVatDaiFlashLoan callbackRet =>
      simp only [stepFlash] at hStep
      rcases ite_err_eq_ok hStep with ⟨hCond, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hL : s.locked = 1 := by revert hCond; cases s.locked with | zero => simp | succ n => cases n <;> simp
      have hK : s.activeLoanKind = 2 := by
        revert hCond; rw [hL]; cases s.activeLoanKind with | zero => simp | succ n => cases n with | zero => simp | succ m => cases m <;> simp
      have hSinEq : s.vatSinFlash = s.activeLoanAmt := by simpa [activeFlashDebtRad, hL, hK] using hSin
      injection hStep with hEq; subst hEq; dsimp only [MakerDssFlashGlobalInv]
      exact ⟨hSum, by simp [activeFlashDebtRad, hSinEq], by omega, hMax, hToll, Or.inl rfl, fun _ => ⟨by omega, rfl, rfl⟩, (fun h => by cases h)⟩
  | transferDai fromAcc toAcc amount =>
      simp only [stepFlash] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have ⟨h1, hLe1⟩ := sumAcc_upd s.daiBal fromAcc (s.daiBal fromAcc - amount)
      have ⟨h2, _⟩ := sumAcc_upd (updAcc s.daiBal fromAcc (s.daiBal fromAcc - amount)) toAcc (updAcc s.daiBal fromAcc (s.daiBal fromAcc - amount) toAcc + amount)
      exact ⟨by dsimp; omega, hSin, hVice, hMax, hToll, hLock, hIdle, hAct⟩
  | moveVatDai fromAcc toAcc amountRad =>
      simp only [stepFlash] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hSin, hVice, hMax, hToll, hLock, hIdle, hAct⟩

theorem stepGovernance_preserves_inv (s : MakerDssFlashWorld) (act : GovAction) (s' : MakerDssFlashWorld)
    (hInv : MakerDssFlashGlobalInv s) (hStep : stepGovernance s act = .ok s') : MakerDssFlashGlobalInv s' := by
  rcases hInv with ⟨hSum, hSin, hVice, hMax, hToll, hLock, hIdle, hAct⟩
  cases act with
  | fileMax caller newMax =>
      simp only [stepGovernance] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hSin, hVice, by dsimp; omega, hToll, hLock, hIdle, hAct⟩
  | rely caller usr | deny caller usr | shutdownVat caller =>
      simp only [stepGovernance] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hSin, hVice, hMax, hToll, hLock, hIdle, hAct⟩

/-- **Inductive Zero-Residual Flash-Mint Conservation & Ceiling Theorem** (`compose2_inductive_invariant`). -/
theorem dss_flash_conservation_inductive (init : MakerDssFlashWorld → Prop)
    (hInit : ∀ s, init s → MakerDssFlashGlobalInv s) :
    ∀ s, Reachable (dssFlashSystem init) s → MakerDssFlashGlobalInv s :=
  compose2_inductive_invariant init MakerDssFlashGlobalInv stepFlash stepGovernance
    hInit stepFlash_preserves_inv stepGovernance_preserves_inv

def specDai : TokenSpec := { tokenAddr := DAI_TOKEN, flags := {} }
def witnessFlashState : MakerDssFlashWorld := {
  daiSupply := 1_000, daiBal := fun a => match a with | .alice => 1_000 | _ => 0,
  vatDai := fun _ => 0, vatSinFlash := 0, vatVice := 0, maxCeiling := 500_000_000,
  toll := 0, vowBal := 0, locked := 0, vatLive := 1, wards := fun a => match a with | .governance => 1 | _ => 0,
  activeLoanKind := 0, activeLoanAmt := 0, activeBorrower := .borrower, callStack := [], daiSpec := specDai }

theorem witnessFlashState_valid : MakerDssFlashGlobalInv witnessFlashState :=
  ⟨rfl, rfl, Nat.le_refl 0, by dsimp [witnessFlashState, RAD]; omega, rfl, Or.inl rfl, fun _ => ⟨rfl, rfl, rfl⟩, (fun h => by cases h)⟩

def witnessS1 : MakerDssFlashWorld := { witnessFlashState with
  daiSupply := 500_001_000, daiBal := updAcc witnessFlashState.daiBal .borrower 500_000_000,
  vatSinFlash := 500_000_000 * RAY, vatVice := 500_000_000 * RAY, locked := 1, activeLoanKind := 1,
  activeLoanAmt := 500_000_000, activeBorrower := .borrower,
  callStack := [{ caller := DSS_FLASH, callee := FlashAccount.borrower.toAddr,
                  kind := .call, value := 0, locked := true, cachedState := 500_000_000 }] }
def witnessS2 : MakerDssFlashWorld := { witnessS1 with
  daiSupply := 1_000, daiBal := updAcc witnessS1.daiBal .borrower 0,
  vatSinFlash := 0, vatVice := 0, locked := 0, activeLoanKind := 0, activeLoanAmt := 0, callStack := [] }
def witnessS3 : MakerDssFlashWorld := { witnessS2 with maxCeiling := 0 }

/-- **Real Seam / Counterexample Theorem (Zero-Fee 500M DAI Flash-Mint Amplification & Governance Halt Seam)**
    (`src/flash.sol:102-159`): Zero-balance borrower flash-mints `500_000_000` DAI at `0` fee (`vowBal = 0`),
    inflating `daiSupply` to `500_001_000` mid-callback while `locked = 1` blocks reentrancy & sets `maxFlashLoan = 0`;
    repayment restores `vatSinFlash = 0`, and governance `file("max", 0)` immediately halts flash-mint liveness. -/
theorem counterexample_dss_flash_zero_fee_amplification_and_halt :
    MakerDssFlashGlobalInv witnessFlashState ∧ flashFee witnessFlashState DAI_TOKEN 500_000_000 = .ok 0 ∧
    (∃ s1 s2 s3,
      stepFlash witnessFlashState (.enterFlashLoan .borrower DAI_TOKEN 500_000_000) = .ok s1 ∧
      MakerDssFlashGlobalInv s1 ∧ s1.locked = 1 ∧ s1.daiBal .borrower = 500_000_000 ∧
      s1.daiSupply = 500_001_000 ∧ maxFlashLoan s1 DAI_TOKEN = 0 ∧
      stepFlash s1 (.enterFlashLoan .borrower DAI_TOKEN 1) = .error (.Revert "DssFlash/reentrancy-guard") ∧
      stepFlash s1 (.resumeFlashLoan CALLBACK_SUCCESS) = .ok s2 ∧
      MakerDssFlashGlobalInv s2 ∧ s2.locked = 0 ∧ s2.vatSinFlash = 0 ∧ s2.vowBal = 0 ∧
      stepGovernance s2 (.fileMax .governance 0) = .ok s3 ∧
      MakerDssFlashGlobalInv s3 ∧ maxFlashLoan s3 DAI_TOKEN = 0 ∧
      stepFlash s3 (.enterFlashLoan .borrower DAI_TOKEN 1) = .error (.Revert "DssFlash/ceiling-exceeded")) := by
  have hFee : flashFee witnessFlashState DAI_TOKEN 500_000_000 = .ok 0 := by simp [flashFee, witnessFlashState]
  have hs1 : stepFlash witnessFlashState (.enterFlashLoan .borrower DAI_TOKEN 500_000_000) = .ok witnessS1 := by
    simp [stepFlash, pushCallFrame, HardforkConfig.cancun, HardforkConfig.ofHardfork, witnessFlashState, witnessS1]
  have hs2 : stepFlash witnessS1 (.resumeFlashLoan CALLBACK_SUCCESS) = .ok witnessS2 := by
    simp [stepFlash, updAcc, witnessFlashState, witnessS1, witnessS2]
  have hs3 : stepGovernance witnessS2 (.fileMax .governance 0) = .ok witnessS3 := by
    simp [stepGovernance, witnessFlashState, witnessS1, witnessS2, witnessS3]
  have hInv1 := stepFlash_preserves_inv _ _ _ witnessFlashState_valid hs1
  have hInv2 := stepFlash_preserves_inv _ _ _ hInv1 hs2
  have hInv3 := stepGovernance_preserves_inv _ _ _ hInv2 hs3
  have hReent : stepFlash witnessS1 (.enterFlashLoan .borrower DAI_TOKEN 1) = .error (.Revert "DssFlash/reentrancy-guard") := by
    simp [stepFlash, witnessS1]
  have hHalt : stepFlash witnessS3 (.enterFlashLoan .borrower DAI_TOKEN 1) = .error (.Revert "DssFlash/ceiling-exceeded") := by
    simp [stepFlash, witnessS3, witnessS2]
  exact ⟨witnessFlashState_valid, hFee, witnessS1, witnessS2, witnessS3, hs1, hInv1, rfl,
         by simp [witnessS1, updAcc], rfl, by simp [maxFlashLoan, witnessS1], hReent,
         hs2, hInv2, rfl, rfl, rfl, hs3, hInv3, by simp [maxFlashLoan, witnessS3, witnessS2], hHalt⟩

end Evm.Protocols.MakerDssFlash
