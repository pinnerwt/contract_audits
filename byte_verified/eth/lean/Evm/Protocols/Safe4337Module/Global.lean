/-
  Evm/Protocols/Safe4337Module/Global.lean — Formal Verification of Safe 4337 Module
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/safe-modules/modules/`):
    `4337/contracts/Safe4337Module.sol` (109-127, 133-193, 199-212, 236-358),
    `4337/contracts/SafeModuleSetup.sol` (14-26),
    `4337/contracts/interfaces/Safe.sol` (12-65),
    `allowances/contracts/AllowanceModule.sol` (33-76).
  Composes raw subsystems (`stepEntryPointUserOp` + `stepModuleSetupAdmin`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Safe4337Module
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def SIG_STATIC_LEN : Nat := 65 -- `Safe4337Module.sol:237` (`0x41` bytes per Safe owner signature)
def OP_CALL : Nat := 0         -- `interfaces/Safe.sol:15` (`0: Call`)
def OP_DELEGATECALL : Nat := 1 -- `interfaces/Safe.sol:15` (`1: DelegateCall`)

inductive SafeAccount where | safe | entryPoint | bundler | target | attacker deriving DecidableEq, Repr, Inhabited

/-- Global Safe 4337 Module + Safe Account + EntryPoint state (`Safe4337Module.sol`, `SafeModuleSetup.sol`). -/
structure Safe4337World where
  ethBalance         : SafeAccount → Nat -- Native ETH balances across Safe, EntryPoint, bundler, target, attacker
  totalEthSupply     : Nat               -- Total native ETH conserved across the closed account universe
  entryPointDeposit  : Nat               -- Safe prefund deposit held at `SUPPORTED_ENTRYPOINT` (`Safe4337Module.sol:158-162`)
  moduleEnabled      : Bool              -- Whether `Safe4337Module` is enabled (`SafeModuleSetup.sol:21-25`)
  ownerThreshold     : Nat               -- `ISafe.getThreshold()` (`Safe4337Module.sol:291`)
  safeGuardActive    : Bool              -- Whether Safe's `TransactionGuard` is configured on `execTransaction`
  safeGuardBypassed  : Bool              -- Whether `executeUserOp` `DELEGATECALL` bypassed Safe's `TransactionGuard`
  lastValidAfter     : Nat               -- Unpacked `validAfter` from `userOp.signature[0:6]` (`Safe4337Module.sol:316`)
  lastValidUntil     : Nat               -- Unpacked `validUntil` from `userOp.signature[6:12]` (`Safe4337Module.sol:317`)
  lastSigValid       : Bool              -- Result of `_validateSignatures` (`Safe4337Module.sol:284-299`)
  lastValidatedNonce : Nat               -- EntryPoint `userOp.nonce` hashed in `EncodedSafeOpStruct` (`Safe4337Module.sol:333`)
  prefundToken       : TokenSpec         -- Native ETH / WETH settlement profile (`specWeth`)

def updAcc (f : SafeAccount → Nat) (a : SafeAccount) (v : Nat) : SafeAccount → Nat := fun x => if x == a then v else f x
def sumEth (f : SafeAccount → Nat) : Nat := f .safe + f .entryPoint + f .bundler + f .target + f .attacker
def transferEth (f : SafeAccount → Nat) (src dst : SafeAccount) (amt : Nat) : SafeAccount → Nat :=
  if src == dst then f else updAcc (updAcc f src (f src - amt)) dst (f dst + amt)

inductive EntryPointAction where
  | validateUserOp (erc2771Sender msgSender userOpSender : SafeAccount) (selectorAllowed : Bool)
      (validAfter validUntil nonce sigLen : Nat) (sigsValid : Bool) (missingAccountFunds : Nat)
  | executeUserOp (erc2771Sender msgSender recipient : SafeAccount)
      (value operation newThreshold : Nat) (withErrorString : Bool) deriving DecidableEq, Repr

inductive ModuleAdminAction where
  | enableModuleViaSetup (caller : SafeAccount) | disableModule (caller : SafeAccount)
  | setSafeGuard (caller : SafeAccount) (active : Bool)
  | withdrawEntryPointDeposit (caller recipient : SafeAccount) (amount : Nat) deriving DecidableEq, Repr

/-- Raw ERC-4337 `validateUserOp` / `executeUserOp` / `executeUserOpWithErrorString` subsystem
    (`Safe4337Module.sol:122-193, 236-358`).
    Faithfully models:
      1. `onlySupportedEntryPoint` ERC-2771 `_msgSender() == SUPPORTED_ENTRYPOINT` check (`122-127`).
      2. `userOp.sender == msg.sender` check preventing ERC-2771 spoofing (`142-144`).
      3. `selector` allowlist (`executeUserOp` / `executeUserOpWithErrorString`, `148-151`).
      4. `_checkSignaturesLength` (`236-273`) + `checkSignatures` (`291-295`).
      5. `missingAccountFunds` prefund paid via `execTransactionFromModule` EVEN IF `!validSignature`,
         ignoring return value (`156-162`).
      6. `executeUserOp` / `executeUserOpWithErrorString` forwarding arbitrary `operation` (`0=Call`, `1=DelegateCall`)
         to `ISafe(msg.sender).execTransactionFromModule` (`172-193`), bypassing Safe's `TransactionGuard`. -/
def stepEntryPointUserOp (s : Safe4337World) (act : EntryPointAction) : RuntimeResult Safe4337World :=
  match act with
  | .validateUserOp erc2771Sender msgSender userOpSender selectorAllowed
      validAfter validUntil nonce sigLen sigsValid missingAccountFunds =>
      if erc2771Sender != .entryPoint then .error (.Revert "UnsupportedEntryPoint")
      else if userOpSender != msgSender || msgSender != .safe then .error (.Revert "InvalidCaller")
      else if !selectorAllowed then .error (.Revert "UnsupportedExecutionFunction")
      else
        let sigOk := sigsValid && (sigLen >= s.ownerThreshold * SIG_STATIC_LEN)
        let payPrefund := missingAccountFunds > 0 && s.moduleEnabled && missingAccountFunds ≤ s.ethBalance .safe
        let bal' := if payPrefund then transferEth s.ethBalance .safe .entryPoint missingAccountFunds else s.ethBalance
        let dep' := if payPrefund then s.entryPointDeposit + missingAccountFunds else s.entryPointDeposit
        .ok { s with
          ethBalance := bal', entryPointDeposit := dep',
          lastValidAfter := validAfter, lastValidUntil := validUntil,
          lastSigValid := sigOk, lastValidatedNonce := nonce }
  | .executeUserOp erc2771Sender msgSender recipient value operation newThreshold _withErrorString =>
      if erc2771Sender != .entryPoint then .error (.Revert "UnsupportedEntryPoint")
      else if msgSender != .safe then .error (.Revert "ExecutionFailed")
      else if !s.moduleEnabled then .error (.Revert "ExecutionFailed")
      else if operation > OP_DELEGATECALL then .error (.Revert "ExecutionFailed")
      else if value > s.ethBalance .safe then .error (.Revert "ExecutionFailed")
      else
        let bal' := transferEth s.ethBalance .safe recipient value
        let isDel := operation == OP_DELEGATECALL
        let thr' := if isDel && newThreshold > 0 then newThreshold else s.ownerThreshold
        let bypass' := s.safeGuardBypassed || (isDel && s.safeGuardActive)
        .ok { s with ethBalance := bal', ownerThreshold := thr', safeGuardBypassed := bypass' }

/-- Raw Safe module setup (`SafeModuleSetup.sol:21-25`) and EntryPoint deposit settlement subsystem. -/
def stepModuleSetupAdmin (s : Safe4337World) (act : ModuleAdminAction) : RuntimeResult Safe4337World :=
  match act with
  | .enableModuleViaSetup caller => if caller != .safe then .error (.Revert "GS031") else .ok { s with moduleEnabled := true }
  | .disableModule caller => if caller != .safe then .error (.Revert "GS031") else .ok { s with moduleEnabled := false }
  | .setSafeGuard caller active => if caller != .safe then .error (.Revert "GS031") else .ok { s with safeGuardActive := active }
  | .withdrawEntryPointDeposit caller recipient amount =>
      if caller != .entryPoint then .error (.Revert "UnsupportedEntryPoint")
      else if amount > s.entryPointDeposit then .error .InsufficientBalance
      else if amount > s.ethBalance .entryPoint then .error .InsufficientBalance
      else .ok { s with ethBalance := transferEth s.ethBalance .entryPoint recipient amount,
                        entryPointDeposit := s.entryPointDeposit - amount }

/-- **Safe 4337 Module Global Conservation & EntryPoint Solvency Invariant**. -/
def Safe4337GlobalInv (s : Safe4337World) : Prop :=
  sumEth s.ethBalance = s.totalEthSupply ∧ s.entryPointDeposit ≤ s.ethBalance .entryPoint ∧
  s.ownerThreshold > 0 ∧ s.prefundToken.flags.feeBps = 0

/-- Wrapper-free composed Safe 4337 Module system (`stepEntryPointUserOp` + `stepModuleSetupAdmin`). -/
def safe4337System (init : Safe4337World → Prop) :
    EvmSystem Safe4337World (Action2 EntryPointAction ModuleAdminAction) :=
  compose2 init stepEntryPointUserOp stepModuleSetupAdmin

private theorem transferEth_sum (f : SafeAccount → Nat) (src dst : SafeAccount) (amt : Nat)
    (hLe : amt ≤ f src) : sumEth (transferEth f src dst amt) = sumEth f := by
  cases src <;> cases dst <;> simp [transferEth, sumEth, updAcc] <;> omega

private theorem transferEth_ep_ge (f : SafeAccount → Nat) (dst : SafeAccount) (amt : Nat) :
    f .entryPoint ≤ transferEth f .safe dst amt .entryPoint := by
  cases dst <;> simp [transferEth, updAcc] <;> omega

theorem stepEntryPointUserOp_preserves_inv (s : Safe4337World) (act : EntryPointAction) (s' : Safe4337World)
    (hInv : Safe4337GlobalInv s) (hStep : stepEntryPointUserOp s act = .ok s') : Safe4337GlobalInv s' := by
  rcases hInv with ⟨hSum, hDep, hThr, hFee0⟩
  cases act with
  | validateUserOp erc2771Sender msgSender userOpSender selectorAllowed
      validAfter validUntil nonce sigLen sigsValid missingAccountFunds =>
      simp only [stepEntryPointUserOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [Safe4337GlobalInv]
      by_cases hPay : (missingAccountFunds > 0 && s.moduleEnabled && missingAccountFunds ≤ s.ethBalance .safe) = true
      · simp only [hPay, ↓reduceIte]
        have hLe : missingAccountFunds ≤ s.ethBalance .safe := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hPay; exact hPay.2
        have hSum' := transferEth_sum s.ethBalance .safe .entryPoint missingAccountFunds hLe
        have hEp : transferEth s.ethBalance .safe .entryPoint missingAccountFunds .entryPoint =
            s.ethBalance .entryPoint + missingAccountFunds := by simp [transferEth, updAcc]
        exact ⟨by omega, by omega, hThr, hFee0⟩
      · simp only [hPay, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hSum, hDep, hThr, hFee0⟩
  | executeUserOp erc2771Sender msgSender recipient value operation newThreshold withErrorString =>
      simp only [stepEntryPointUserOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hVal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [Safe4337GlobalInv]
      have hLe : value ≤ s.ethBalance .safe := by simp at hVal; omega
      have hSum' := transferEth_sum s.ethBalance .safe recipient value hLe
      have hEp := transferEth_ep_ge s.ethBalance recipient value
      have hThr' : (if ((operation == OP_DELEGATECALL) && decide (newThreshold > 0)) = true
                    then newThreshold else s.ownerThreshold) > 0 := by
        split
        · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.2
        · exact hThr
      exact ⟨by omega, by omega, hThr', hFee0⟩

theorem stepModuleSetupAdmin_preserves_inv (s : Safe4337World) (act : ModuleAdminAction) (s' : Safe4337World)
    (hInv : Safe4337GlobalInv s) (hStep : stepModuleSetupAdmin s act = .ok s') : Safe4337GlobalInv s' := by
  rcases hInv with ⟨hSum, hDep, hThr, hFee0⟩
  cases act with
  | enableModuleViaSetup caller | disableModule caller | setSafeGuard caller _ =>
      simp only [stepModuleSetupAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSum, hDep, hThr, hFee0⟩
  | withdrawEntryPointDeposit caller recipient amount =>
      simp only [stepModuleSetupAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAmtDep, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAmtBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [Safe4337GlobalInv]
      have hLeBal : amount ≤ s.ethBalance .entryPoint := by simp at hAmtBal; omega
      have hSum' := transferEth_sum s.ethBalance .entryPoint recipient amount hLeBal
      have hDep' : s.entryPointDeposit - amount ≤ transferEth s.ethBalance .entryPoint recipient amount .entryPoint := by
        cases recipient <;> simp [transferEth, updAcc] <;> omega
      exact ⟨by omega, hDep', hThr, hFee0⟩

/-- **Inductive ETH Conservation & EntryPoint Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem safe_4337_module_conservation_inductive (init : Safe4337World → Prop)
    (hInit : ∀ s, init s → Safe4337GlobalInv s) :
    ∀ s, Reachable (safe4337System init) s → Safe4337GlobalInv s :=
  compose2_inductive_invariant init Safe4337GlobalInv stepEntryPointUserOp stepModuleSetupAdmin
    hInit stepEntryPointUserOp_preserves_inv stepModuleSetupAdmin_preserves_inv

/-- **EntryPoint-Only Authentication Theorem** (`Safe4337Module.sol:122-127`):
    Any `validateUserOp` or `executeUserOp` call whose ERC-2771 `_msgSender()` is not `SUPPORTED_ENTRYPOINT`
    unconditionally reverts with `"UnsupportedEntryPoint"`. -/
theorem only_supported_entrypoint_auth (s : Safe4337World) (erc2771Sender : SafeAccount)
    (hNe : erc2771Sender ≠ .entryPoint) :
    (∀ msgSender uoSender sel va vu n sl sv maf,
      stepEntryPointUserOp s (.validateUserOp erc2771Sender msgSender uoSender sel va vu n sl sv maf) =
        .error (.Revert "UnsupportedEntryPoint")) ∧
    (∀ msgSender rec v op nt we,
      stepEntryPointUserOp s (.executeUserOp erc2771Sender msgSender rec v op nt we) =
        .error (.Revert "UnsupportedEntryPoint")) := by
  have hBne : (erc2771Sender != .entryPoint) = true := by cases erc2771Sender <;> simp_all
  exact ⟨fun _ _ _ _ _ _ _ _ _ => by simp [stepEntryPointUserOp, hBne],
         fun _ _ _ _ _ _ => by simp [stepEntryPointUserOp, hBne]⟩

def witnessSafeInit : Safe4337World := {
  ethBalance := fun a => if a == .safe then 1_000_000 else 0,
  totalEthSupply := 1_000_000, entryPointDeposit := 0,
  moduleEnabled := true, ownerThreshold := 3,
  safeGuardActive := true, safeGuardBypassed := false,
  lastValidAfter := 0, lastValidUntil := 0, lastSigValid := false,
  lastValidatedNonce := 0, prefundToken := specWeth }

def witnessPrefundedInvalidSig : Safe4337World := { witnessSafeInit with
  ethBalance := fun a => match a with | .safe => 950_000 | .entryPoint => 50_000 | _ => 0,
  entryPointDeposit := 50_000, lastValidAfter := 100, lastValidUntil := 200,
  lastSigValid := false, lastValidatedNonce := 1 }

def witnessDelegateCallBypassed : Safe4337World := { witnessPrefundedInvalidSig with
  ethBalance := fun a => match a with | .safe => 550_000 | .entryPoint => 50_000 | .attacker => 400_000 | _ => 0,
  ownerThreshold := 1, safeGuardBypassed := true }

theorem witnessSafeInit_valid : Safe4337GlobalInv witnessSafeInit := ⟨rfl, by decide, by decide, rfl⟩

/-- **Real Seam / Counterexample Theorem (Prefund on Invalid Sig + `DELEGATECALL` Safe Guard Bypass)**
    (`Safe4337Module.sol:156-162, 172-193`, `interfaces/Safe.sol:12-28`):
    1. A non-EntryPoint caller attempting `executeUserOp` is rejected (`UnsupportedEntryPoint`).
    2. `validateUserOp` with `sigsValid = false` and `missingAccountFunds = 50_000` STILL moves `50_000` ETH
       from Safe to EntryPoint (`s1.lastSigValid = false ∧ s1.entryPointDeposit = 50_000`).
    3. `executeUserOp` with `operation = 1` (`DELEGATECALL`) executes via `execTransactionFromModule` while
       `safeGuardActive = true`, bypassing Safe's `TransactionGuard` (`s2.safeGuardBypassed = true`), lowering
       `ownerThreshold` from `3` to `1`, and transferring `400_000` ETH to `.attacker` while preserving `Safe4337GlobalInv`. -/
theorem counterexample_safe_4337_delegatecall_guard_bypass_and_prefund_seam :
    Safe4337GlobalInv witnessSafeInit ∧
    stepEntryPointUserOp witnessSafeInit (.executeUserOp .attacker .safe .attacker 400_000 OP_DELEGATECALL 1 false) =
      .error (.Revert "UnsupportedEntryPoint") ∧
    (∃ s1 s2,
      stepEntryPointUserOp witnessSafeInit
        (.validateUserOp .entryPoint .safe .safe true 100 200 1 195 false 50_000) = .ok s1 ∧
      Safe4337GlobalInv s1 ∧ s1.lastSigValid = false ∧ s1.entryPointDeposit = 50_000 ∧
      stepEntryPointUserOp s1
        (.executeUserOp .entryPoint .safe .attacker 400_000 OP_DELEGATECALL 1 false) = .ok s2 ∧
      Safe4337GlobalInv s2 ∧ s2.safeGuardActive = true ∧ s2.safeGuardBypassed = true ∧
      s2.ownerThreshold = 1 ∧ s2.ethBalance .attacker = 400_000) := by
  have h1 : stepEntryPointUserOp witnessSafeInit
      (.validateUserOp .entryPoint .safe .safe true 100 200 1 195 false 50_000) = .ok witnessPrefundedInvalidSig := by
    simp [stepEntryPointUserOp, witnessSafeInit, witnessPrefundedInvalidSig, SIG_STATIC_LEN]
    funext a; cases a <;> rfl
  have h2 : stepEntryPointUserOp witnessPrefundedInvalidSig
      (.executeUserOp .entryPoint .safe .attacker 400_000 OP_DELEGATECALL 1 false) = .ok witnessDelegateCallBypassed := by
    simp [stepEntryPointUserOp, witnessPrefundedInvalidSig, witnessSafeInit, witnessDelegateCallBypassed, OP_DELEGATECALL]
    funext a; cases a <;> rfl
  have hInv1 := stepEntryPointUserOp_preserves_inv _ _ _ witnessSafeInit_valid h1
  have hInv2 := stepEntryPointUserOp_preserves_inv _ _ _ hInv1 h2
  refine ⟨witnessSafeInit_valid, rfl, witnessPrefundedInvalidSig, witnessDelegateCallBypassed,
    h1, hInv1, rfl, rfl, h2, hInv2, rfl, rfl, rfl, rfl⟩

end Evm.Protocols.Safe4337Module
