/-
  Evm/Protocols/LidoGateSeal/Global.lean — Formal Verification of Lido GateSeal & GateSealFactory
  Audited Vyper (`/home/pgi/trading/audits/evm-next165/lido-gateseal/contracts/`):
    `GateSeal.vy` (34-81, 85-104, 131-194), `GateSealFactory.vy` (27-76),
    `test_helpers/SealableMock.vy` (1-35).
  Composes raw subsystems (`stepGateSeal` + `stepSealableDao`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.LidoGateSeal
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def SECONDS_PER_DAY           : Nat := 86_400     -- `GateSeal.vy:38`
def MIN_SEAL_DURATION_SECONDS : Nat := 345_600    -- `GateSeal.vy:42-43` (4 days)
def MAX_SEAL_DURATION_SECONDS : Nat := 1_209_600  -- `GateSeal.vy:49-50` (14 days)
def MAX_SEALABLES             : Nat := 8          -- `GateSeal.vy:56`, `GateSealFactory.vy:35`
def MAX_EXPIRY_PERIOD_SECONDS : Nat := 31_536_000 -- `GateSeal.vy:59-60` (365 days)
def EIP5202_CODE_OFFSET       : Nat := 3          -- `GateSealFactory.vy:29`

inductive GateSealAccount where
  | sealingCommittee | lidoDao | attacker | factoryDeployer
  deriving DecidableEq, Repr, Inhabited

inductive SealableTarget where
  | withdrawalQueue | validatorsExitBus | unregisteredTarget
  deriving DecidableEq, Repr, Inhabited

/-- Global Lido GateSeal + Factory + Sealables state (`GateSeal.vy:66-81`, `GateSealFactory.vy:38`, `SealableMock.vy:1-35`). -/
structure LidoGateSealWorld where
  blockTimestamp         : Nat
  deployedAt             : Nat
  sealingCommittee       : GateSealAccount
  sealDurationSeconds    : Nat
  expiryTimestamp        : Nat
  initialExpiryTimestamp : Nat
  sealed                 : Bool
  sealedAt               : Nat
  sealCount              : Nat
  isSealable             : SealableTarget → Bool
  hasPauseRole           : SealableTarget → Bool
  pausedUntil            : SealableTarget → Nat
  factoryDeployedCount   : Nat
  blueprintSet           : Bool
  protectedToken         : TokenSpec

def updTargetNat (f : SealableTarget → Nat) (t : SealableTarget) (v : Nat) : SealableTarget → Nat :=
  fun x => if x == t then v else f x
def updTargetBool (f : SealableTarget → Bool) (t : SealableTarget) (v : Bool) : SealableTarget → Bool :=
  fun x => if x == t then v else f x

/-- Verbatim `GateSeal._is_expired()` (`GateSeal.vy:187-188`). -/
def isExpired (s : LidoGateSealWorld) : Bool := decide (s.blockTimestamp ≥ s.expiryTimestamp)
/-- Verbatim `IPausableUntil.isPaused()` (`GateSeal.vy:36, 175`, `SealableMock.vy:34-35`). -/
def isPaused (s : LidoGateSealWorld) (t : SealableTarget) : Bool := decide (s.blockTimestamp < s.pausedUntil t)
def applyPause (s : LidoGateSealWorld) (t : SealableTarget) (selected : Bool) : Nat :=
  if selected && !isPaused s t then s.blockTimestamp + s.sealDurationSeconds else s.pausedUntil t

inductive GateSealAction where
  | triggerSeal (caller : GateSealAccount) (sealWQ sealVEB sealUnreg : Bool)
  | createGateSeal (caller : GateSealAccount) (duration expiry sealablesCount : Nat)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

inductive SealableDaoAction where
  | daoResume (caller : GateSealAccount) (target : SealableTarget)
  | daoSetPauseRole (caller : GateSealAccount) (target : SealableTarget) (granted : Bool)
  deriving DecidableEq, Repr

/-- Raw GateSeal & Factory subsystem (`GateSeal.vy:85-104, 138-193`, `GateSealFactory.vy:53-76`). -/
def stepGateSeal (s : LidoGateSealWorld) (act : GateSealAction) : RuntimeResult LidoGateSealWorld :=
  match act with
  | .triggerSeal caller sealWQ sealVEB sealUnreg =>
      if caller != s.sealingCommittee then .error (.Revert "sender: not SEALING_COMMITTEE")
      else if isExpired s then .error (.Revert "gate seal: expired")
      else if !(sealWQ || sealVEB || sealUnreg) then .error (.Revert "sealables: empty subset")
      else if (sealWQ && !s.isSealable .withdrawalQueue) || (sealVEB && !s.isSealable .validatorsExitBus) ||
              (sealUnreg && !s.isSealable .unregisteredTarget) then
        .error (.Revert "sealables: includes a non-sealable")
      else if (sealWQ && !s.hasPauseRole .withdrawalQueue) || (sealVEB && !s.hasPauseRole .validatorsExitBus) ||
              (sealUnreg && !s.hasPauseRole .unregisteredTarget) then
        .error (.Revert "seal: raw_call pauseFor failed")
      else
        let nextPaused : SealableTarget → Nat := fun t => match t with
          | .withdrawalQueue    => applyPause s .withdrawalQueue sealWQ
          | .validatorsExitBus  => applyPause s .validatorsExitBus sealVEB
          | .unregisteredTarget => applyPause s .unregisteredTarget sealUnreg
        .ok { s with
          expiryTimestamp := s.blockTimestamp, sealed := true, sealedAt := s.blockTimestamp,
          sealCount := s.sealCount + 1, pausedUntil := nextPaused }
  | .createGateSeal _ duration expiry sealablesCount =>
      if !s.blueprintSet then .error (.Revert "blueprint: zero address")
      else if duration < MIN_SEAL_DURATION_SECONDS then .error (.Revert "seal duration: too short")
      else if duration > MAX_SEAL_DURATION_SECONDS then .error (.Revert "seal duration: exceeds max")
      else if sealablesCount == 0 || sealablesCount > MAX_SEALABLES then .error (.Revert "sealables: invalid list")
      else if expiry ≤ s.blockTimestamp then .error (.Revert "expiry timestamp: must be in the future")
      else if expiry > s.blockTimestamp + MAX_EXPIRY_PERIOD_SECONDS then .error (.Revert "expiry timestamp: exceeds max expiry period")
      else .ok { s with factoryDeployedCount := s.factoryDeployedCount + 1 }
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Raw Sealable DAO subsystem — premature resume ("break the seal") & role management (`GateSeal.vy:47-48, 69, 72-73`). -/
def stepSealableDao (s : LidoGateSealWorld) (act : SealableDaoAction) : RuntimeResult LidoGateSealWorld :=
  match act with
  | .daoResume caller target =>
      if caller != .lidoDao then .error (.Revert "sender: not LIDO_DAO")
      else .ok { s with pausedUntil := updTargetNat s.pausedUntil target s.blockTimestamp }
  | .daoSetPauseRole caller target granted =>
      if caller != .lidoDao then .error (.Revert "sender: not LIDO_DAO")
      else .ok { s with hasPauseRole := updTargetBool s.hasPauseRole target granted }

/-- **Lido GateSeal Global One-Shot, Expiry-Bound & Pause-Duration Invariant**. -/
def LidoGateSealGlobalInv (s : LidoGateSealWorld) : Prop :=
  s.blueprintSet = true ∧
  MIN_SEAL_DURATION_SECONDS ≤ s.sealDurationSeconds ∧ s.sealDurationSeconds ≤ MAX_SEAL_DURATION_SECONDS ∧
  s.deployedAt ≤ s.blockTimestamp ∧
  s.initialExpiryTimestamp ≤ s.deployedAt + MAX_EXPIRY_PERIOD_SECONDS ∧
  s.expiryTimestamp ≤ s.initialExpiryTimestamp ∧
  s.isSealable .unregisteredTarget = false ∧
  (s.sealed = false → s.sealCount = 0 ∧ s.sealedAt = 0) ∧
  (s.sealed = true → s.sealCount = 1 ∧ s.expiryTimestamp = s.sealedAt ∧ s.sealedAt ≤ s.blockTimestamp) ∧
  (∀ t : SealableTarget, s.pausedUntil t ≤ s.blockTimestamp + MAX_SEAL_DURATION_SECONDS) ∧
  s.protectedToken.flags.isUpgradeable = true ∧ s.protectedToken.flags.isRebasing = true

def lidoGateSealSystem (init : LidoGateSealWorld → Prop) :
    EvmSystem LidoGateSealWorld (Action2 GateSealAction SealableDaoAction) :=
  compose2 init stepGateSeal stepSealableDao

private theorem applyPause_bound (s : LidoGateSealWorld) (t : SealableTarget) (sel : Bool)
    (hDur : s.sealDurationSeconds ≤ MAX_SEAL_DURATION_SECONDS)
    (hCur : s.pausedUntil t ≤ s.blockTimestamp + MAX_SEAL_DURATION_SECONDS) :
    applyPause s t sel ≤ s.blockTimestamp + MAX_SEAL_DURATION_SECONDS := by
  unfold applyPause; split <;> omega

theorem stepGateSeal_preserves_inv (s : LidoGateSealWorld) (act : GateSealAction) (s' : LidoGateSealWorld)
    (hInv : LidoGateSealGlobalInv s) (hStep : stepGateSeal s act = .ok s') : LidoGateSealGlobalInv s' := by
  rcases hInv with ⟨hBp, hDmin, hDmax, hDep, hInitExp, hExpLe, hUnreg, hNotS, hS, hPause, hUpg, hReb⟩
  cases act with
  | triggerSeal caller sealWQ sealVEB sealUnreg =>
      simp only [stepGateSeal] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNotExp, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; simp only [LidoGateSealGlobalInv]
      have hLtExp : s.blockTimestamp < s.expiryTimestamp := by simp [isExpired] at hNotExp; omega
      have hNotSealed : s.sealed = false := by
        cases hs : s.sealed with
        | false => rfl
        | true => rcases hS hs with ⟨_, hEqE, hLeT⟩; omega
      have hCnt0 : s.sealCount = 0 := (hNotS hNotSealed).1
      refine ⟨hBp, hDmin, hDmax, hDep, hInitExp, by omega, hUnreg, by simp, ?_, ?_, hUpg, hReb⟩
      · intro _; exact ⟨by omega, trivial, Nat.le_refl _⟩
      · intro t; cases t with
        | withdrawalQueue    => exact applyPause_bound s .withdrawalQueue sealWQ hDmax (hPause .withdrawalQueue)
        | validatorsExitBus  => exact applyPause_bound s .validatorsExitBus sealVEB hDmax (hPause .validatorsExitBus)
        | unregisteredTarget => exact applyPause_bound s .unregisteredTarget sealUnreg hDmax (hPause .unregisteredTarget)
  | createGateSeal _ _ _ _ =>
      simp only [stepGateSeal] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨hBp, hDmin, hDmax, hDep, hInitExp, hExpLe, hUnreg, hNotS, hS, hPause, hUpg, hReb⟩
  | advanceTime dt =>
      simp only [stepGateSeal] at hStep; injection hStep with hEq; subst hEq; simp only [LidoGateSealGlobalInv]
      refine ⟨hBp, hDmin, hDmax, by omega, hInitExp, hExpLe, hUnreg, hNotS, ?_, ?_, hUpg, hReb⟩
      · intro hs; rcases hS hs with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
      · intro t; have := hPause t; omega

theorem stepSealableDao_preserves_inv (s : LidoGateSealWorld) (act : SealableDaoAction) (s' : LidoGateSealWorld)
    (hInv : LidoGateSealGlobalInv s) (hStep : stepSealableDao s act = .ok s') : LidoGateSealGlobalInv s' := by
  rcases hInv with ⟨hBp, hDmin, hDmax, hDep, hInitExp, hExpLe, hUnreg, hNotS, hS, hPause, hUpg, hReb⟩
  cases act with
  | daoResume caller target =>
      simp only [stepSealableDao] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [LidoGateSealGlobalInv]
      refine ⟨hBp, hDmin, hDmax, hDep, hInitExp, hExpLe, hUnreg, hNotS, hS, ?_, hUpg, hReb⟩
      intro t; simp only [updTargetNat]
      split
      · omega
      · exact hPause t
  | daoSetPauseRole caller target granted =>
      simp only [stepSealableDao] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨hBp, hDmin, hDmax, hDep, hInitExp, hExpLe, hUnreg, hNotS, hS, hPause, hUpg, hReb⟩

/-- **Inductive One-Shot, Expiry-Bound & Pause-Duration Theorem** (`compose2_inductive_invariant`). -/
theorem lido_gateseal_global_inv_inductive (init : LidoGateSealWorld → Prop)
    (hInit : ∀ s, init s → LidoGateSealGlobalInv s) :
    ∀ s, Reachable (lidoGateSealSystem init) s → LidoGateSealGlobalInv s :=
  compose2_inductive_invariant init LidoGateSealGlobalInv stepGateSeal stepSealableDao
    hInit stepGateSeal_preserves_inv stepSealableDao_preserves_inv

/-- **One-Shot Non-Replay Theorem** (`GateSeal.vy:141, 145, 149, 187-193`):
    Once `sealed = true`, `_expire_immediately()` permanently enforces `isExpired s = true`,
    so any subsequent or reentrant `seal()` call reverts. -/
theorem sealed_gateseal_cannot_seal_again (s : LidoGateSealWorld)
    (hInv : LidoGateSealGlobalInv s) (hSealed : s.sealed = true)
    (caller : GateSealAccount) (w v u : Bool) :
    ∀ s', stepGateSeal s (.triggerSeal caller w v u) ≠ .ok s' := by
  intro s' hStep
  rcases hInv.2.2.2.2.2.2.2.2.1 hSealed with ⟨_, hEqE, hLeT⟩
  have hExp : isExpired s = true := by simp [isExpired]; omega
  simp only [stepGateSeal] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; simp [hExp] at hStep

/-- Concrete deployed GateSeal protecting Lido `WithdrawalQueue` and `ValidatorsExitBusOracle` (`GateSeal.vy:50, 53, 60`). -/
def wActive : LidoGateSealWorld := {
  blockTimestamp := 1_700_000_000, deployedAt := 1_700_000_000, sealingCommittee := .sealingCommittee,
  sealDurationSeconds := MAX_SEAL_DURATION_SECONDS,
  expiryTimestamp := 1_700_000_000 + MAX_EXPIRY_PERIOD_SECONDS,
  initialExpiryTimestamp := 1_700_000_000 + MAX_EXPIRY_PERIOD_SECONDS,
  sealed := false, sealedAt := 0, sealCount := 0,
  isSealable := fun t => match t with | .withdrawalQueue | .validatorsExitBus => true | .unregisteredTarget => false,
  hasPauseRole := fun t => match t with | .withdrawalQueue | .validatorsExitBus => true | .unregisteredTarget => false,
  pausedUntil := fun _ => 0, factoryDeployedCount := 1, blueprintSet := true, protectedToken := specStEth }

theorem wActive_valid : LidoGateSealGlobalInv wActive := by
  refine ⟨rfl, by decide, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl,
    fun _ => ⟨rfl, rfl⟩, by simp [wActive], ?_, rfl, rfl⟩
  intro t; cases t <;> simp [wActive, MAX_SEAL_DURATION_SECONDS]

/-- **Real Seam 1 (Zero-Timelock Instant 14-Day Halt of Lido Withdrawals)** (`GateSeal.vy:9-12, 50, 62-66, 138-182`). -/
theorem counterexample_zero_timelock_instant_halt_seam :
    ∃ s1, stepGateSeal wActive (.triggerSeal .sealingCommittee true true false) = .ok s1 ∧
      LidoGateSealGlobalInv s1 ∧ s1.blockTimestamp = wActive.blockTimestamp ∧
      isPaused s1 .withdrawalQueue = true ∧ isPaused s1 .validatorsExitBus = true ∧
      s1.pausedUntil .withdrawalQueue = wActive.blockTimestamp + MAX_SEAL_DURATION_SECONDS ∧
      isExpired s1 = true := by
  let s1 : LidoGateSealWorld := { wActive with
    expiryTimestamp := wActive.blockTimestamp, sealed := true, sealedAt := wActive.blockTimestamp, sealCount := 1,
    pausedUntil := fun t => match t with
      | .withdrawalQueue | .validatorsExitBus => wActive.blockTimestamp + MAX_SEAL_DURATION_SECONDS
      | .unregisteredTarget => 0 }
  have h1 : stepGateSeal wActive (.triggerSeal .sealingCommittee true true false) = .ok s1 := by
    simp [stepGateSeal, wActive, s1, isExpired, applyPause, isPaused, MAX_EXPIRY_PERIOD_SECONDS, MAX_SEAL_DURATION_SECONDS]
  exact ⟨s1, h1, stepGateSeal_preserves_inv _ _ _ wActive_valid h1, rfl, by decide, by decide, rfl, by decide⟩

/-- **Real Seam 2 (Post-Expiry Difficulty-Bomb Emergency Failure)** (`GateSeal.vy:15-20, 81, 145, 187-188`). -/
theorem counterexample_post_expiry_emergency_failure_seam :
    ∃ s1, stepGateSeal wActive (.advanceTime MAX_EXPIRY_PERIOD_SECONDS) = .ok s1 ∧
      LidoGateSealGlobalInv s1 ∧ isExpired s1 = true ∧ isPaused s1 .withdrawalQueue = false ∧
      stepGateSeal s1 (.triggerSeal .sealingCommittee true true false) = .error (.Revert "gate seal: expired") := by
  let s1 : LidoGateSealWorld := { wActive with blockTimestamp := wActive.blockTimestamp + MAX_EXPIRY_PERIOD_SECONDS }
  have h1 : stepGateSeal wActive (.advanceTime MAX_EXPIRY_PERIOD_SECONDS) = .ok s1 := rfl
  have hRev : stepGateSeal s1 (.triggerSeal .sealingCommittee true true false) = .error (.Revert "gate seal: expired") := by
    simp [stepGateSeal, s1, wActive, isExpired, MAX_EXPIRY_PERIOD_SECONDS]
  exact ⟨s1, h1, stepGateSeal_preserves_inv _ _ _ wActive_valid h1, by decide, by decide, hRev⟩

end Evm.Protocols.LidoGateSeal
