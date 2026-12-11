/-
  Evm/Protocols/Ens/Global.lean — Formal Verification of ENS (`BaseRegistrarImplementation` + `NameWrapper`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next105/ens/contracts/`):
    - `ethregistrar/BaseRegistrarImplementation.sol` (lines 10-17, 62-76, 96-175)
    - `wrapper/NameWrapper.sol` (lines 48-58, 143-154, 214-222, 246-279, 382-396, 421-436, 843-856, 996-1090)
    - `wrapper/INameWrapper.sol` (lines 10-24)

  Composes raw registrar (`stepRegistrar`) and wrapper (`stepWrapper`) subsystems via
  `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Ens
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive EnsAccount where | zero | alice | bob | wrapper | controller deriving DecidableEq, Repr, Inhabited

def EnsAccount.toAddr : EnsAccount → Address
  | .zero => addr 0x0 | .alice => addr 0xA11CE | .bob => addr 0xB0B | .wrapper => addr 0xD441 | .controller => addr 0x2535

def GRACE_PERIOD          : Nat := 7776000  -- 90 days (`BaseRegistrarImplementation.sol:17`, `NameWrapper.sol:48`)
def CANNOT_UNWRAP         : Nat := 1        -- `INameWrapper.sol:10`
def CANNOT_BURN_FUSES     : Nat := 2        -- `INameWrapper.sol:11`
def PARENT_CANNOT_CONTROL : Nat := 65536    -- `1 << 16` (`INameWrapper.sol:18`)
def IS_DOT_ETH            : Nat := 131072   -- `1 << 17` (`INameWrapper.sol:19`)
def OWNER_CONTROLLED_MASK : Nat := 65535    -- `~PARENT_CONTROLLED_FUSES` (`NameWrapper.sol:1061`)
def specEnsNameToken      : TokenSpec := { tokenAddr := addr 0xD441, flags := { hasCallbackHook := true } }

structure EnsWorld where
  nameOwner          : EnsAccount
  expiry             : Nat                -- `expiries[id]` (`BaseRegistrarImplementation.sol:10`)
  gracePeriod        : Nat                -- `GRACE_PERIOD = 90 days`
  fuses              : Nat                -- stored `NameWrapper` fuse bitmask (`NameWrapper.sol:151`)
  wrapped            : Bool               -- whether ERC-721 is held by `NameWrapper`
  blockTimestamp     : Nat                -- `block.timestamp`
  controllerApproved : EnsAccount → Bool  -- `controllers[addr]` (`BaseRegistrarImplementation.sol:16`)

def isAvailable (s : EnsWorld) : Bool := s.expiry + s.gracePeriod < s.blockTimestamp
def effectiveFuses (s : EnsWorld) : Nat := if s.expiry + s.gracePeriod < s.blockTimestamp then 0 else s.fuses
def effectiveOwner (s : EnsWorld) : EnsAccount :=
  if s.expiry + s.gracePeriod < s.blockTimestamp && (s.fuses &&& PARENT_CANNOT_CONTROL == PARENT_CANNOT_CONTROL)
  then .zero else s.nameOwner
def canFusesBeBurned (f : Nat) : Bool :=
  if (f &&& OWNER_CONTROLLED_MASK) == 0 then true
  else (f &&& CANNOT_UNWRAP == CANNOT_UNWRAP) && (f &&& PARENT_CANNOT_CONTROL == PARENT_CANNOT_CONTROL)

inductive RegistrarAction where
  | register (caller newOwner : EnsAccount) (duration : Nat)
  | renew (caller : EnsAccount) (duration : Nat)
  | reclaim (caller newController : EnsAccount)
  | advanceTime (newTimestamp : Nat) deriving DecidableEq, Repr

inductive WrapperAction where
  | wrapETH2LD (caller wrappedOwner : EnsAccount) (ownerControlledFuses : Nat)
  | unwrapETH2LD (caller registrant : EnsAccount)
  | setFuses (caller : EnsAccount) (ownerControlledFuses : Nat) deriving DecidableEq, Repr

/-- Raw `BaseRegistrarImplementation` transitions (`BaseRegistrarImplementation.sol:110-175`). -/
def stepRegistrar (s : EnsWorld) (act : RegistrarAction) : RuntimeResult EnsWorld :=
  match act with
  | .register caller newOwner duration =>
      if !s.controllerApproved caller then .error (.Revert "OnlyController")
      else if !(isAvailable s) then .error (.Revert "NameNotAvailable")
      else if duration == 0 then .error (.Revert "InvalidDuration")
      else if newOwner == .zero then .error (.Revert "ZeroOwner")
      else .ok { s with nameOwner := newOwner, expiry := s.blockTimestamp + duration, wrapped := false, fuses := 0 }
  | .renew caller duration =>
      if !s.controllerApproved caller then .error (.Revert "OnlyController")
      else if s.expiry + s.gracePeriod < s.blockTimestamp then .error (.Revert "NameExpired")
      else if s.expiry == 0 || duration == 0 then .error (.Revert "InvalidDuration")
      else .ok { s with expiry := s.expiry + duration }
  | .reclaim caller _newController =>
      if s.expiry ≤ s.blockTimestamp then .error (.Revert "NameExpired")
      else if s.wrapped || caller != s.nameOwner then .error (.Revert "NotApprovedOrOwner")
      else .ok s
  | .advanceTime newTimestamp =>
      if newTimestamp < s.blockTimestamp then .error (.Revert "NonMonotonicTime")
      else .ok { s with blockTimestamp := newTimestamp }

/-- Raw `NameWrapper` transitions (`NameWrapper.sol:246-279, 382-396, 421-436`). -/
def stepWrapper (s : EnsWorld) (act : WrapperAction) : RuntimeResult EnsWorld :=
  match act with
  | .wrapETH2LD caller wrappedOwner ownerControlledFuses =>
      if s.expiry ≤ s.blockTimestamp then .error (.Revert "NameExpired")
      else if s.wrapped || caller != s.nameOwner then .error (.Revert "Unauthorised")
      else if wrappedOwner == .zero then .error (.Revert "ZeroOwner")
      else
        let newFuses := ownerControlledFuses ||| PARENT_CANNOT_CONTROL ||| IS_DOT_ETH
        if !canFusesBeBurned newFuses then .error (.Revert "OperationProhibited")
        else .ok { s with nameOwner := wrappedOwner, wrapped := true, fuses := newFuses }
  | .unwrapETH2LD caller registrant =>
      if !s.wrapped then .error (.Revert "NameIsNotWrapped")
      else if effectiveOwner s != caller || s.expiry < s.blockTimestamp then .error (.Revert "Unauthorised")
      else if registrant == .wrapper || registrant == .zero then .error (.Revert "IncorrectTargetOwner")
      else if (effectiveFuses s &&& CANNOT_UNWRAP) == CANNOT_UNWRAP then .error (.Revert "OperationProhibited")
      else .ok { s with nameOwner := registrant, wrapped := false, fuses := 0 }
  | .setFuses caller ownerControlledFuses =>
      if !s.wrapped then .error (.Revert "NameIsNotWrapped")
      else if effectiveOwner s != caller || s.expiry < s.blockTimestamp then .error (.Revert "Unauthorised")
      else if (effectiveFuses s &&& CANNOT_BURN_FUSES) == CANNOT_BURN_FUSES then .error (.Revert "OperationProhibited")
      else
        let newFuses := ownerControlledFuses ||| effectiveFuses s
        if !canFusesBeBurned newFuses then .error (.Revert "OperationProhibited")
        else .ok { s with fuses := newFuses }

def ensSystem (init : EnsWorld → Prop) : EvmSystem EnsWorld (Action2 RegistrarAction WrapperAction) :=
  compose2 init stepRegistrar stepWrapper

def EnsGlobalInv (s : EnsWorld) : Prop :=
  s.gracePeriod = GRACE_PERIOD ∧
  (s.wrapped = true → (s.fuses &&& PARENT_CANNOT_CONTROL) = PARENT_CANNOT_CONTROL ∧ (s.fuses &&& IS_DOT_ETH) = IS_DOT_ETH) ∧
  (s.wrapped = false → s.fuses = 0) ∧ canFusesBeBurned s.fuses = true

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {x : Except α β} {v : β}
    (h : (if c then Except.error e else x) = Except.ok v) : ¬ c ∧ x = Except.ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h
private theorem canFusesBeBurned_zero : canFusesBeBurned 0 = true := by decide
private theorem land_lor_right (a b m : Nat) (h : a &&& m = m) : (b ||| a) &&& m = m := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_or]
  have hi := congrArg (fun x => x.testBit i) h; rw [Nat.testBit_and] at hi; cases hm : m.testBit i <;> simp_all
private theorem land_lor_left (a b m : Nat) (h : a &&& m = m) : (a ||| b) &&& m = m := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_or]
  have hi := congrArg (fun x => x.testBit i) h; rw [Nat.testBit_and] at hi; cases hm : m.testBit i <;> simp_all

theorem stepRegistrar_preserves_inv (s : EnsWorld) (act : RegistrarAction) (s' : EnsWorld)
    (hInv : EnsGlobalInv s) (hStep : stepRegistrar s act = .ok s') : EnsGlobalInv s' := by
  rcases hInv with ⟨hGrace, hWrap, hUnwrap, hBurn⟩; cases act with
  | register _ _ _ =>
      simp only [stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hGrace, (fun h => by cases h), (fun _ => rfl), canFusesBeBurned_zero⟩
  | renew _ _ =>
      simp only [stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hGrace, hWrap, hUnwrap, hBurn⟩
  | reclaim _ _ =>
      simp only [stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hGrace, hWrap, hUnwrap, hBurn⟩
  | advanceTime _ =>
      simp only [stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hGrace, hWrap, hUnwrap, hBurn⟩

theorem stepWrapper_preserves_inv (s : EnsWorld) (act : WrapperAction) (s' : EnsWorld)
    (hInv : EnsGlobalInv s) (hStep : stepWrapper s act = .ok s') : EnsGlobalInv s' := by
  rcases hInv with ⟨hGrace, hWrap, hUnwrap, hBurn⟩; cases act with
  | wrapETH2LD _ _ ownerControlledFuses =>
      simp only [stepWrapper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCan, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨hGrace, fun _ => ⟨land_lor_left _ IS_DOT_ETH PARENT_CANNOT_CONTROL
        (land_lor_right PARENT_CANNOT_CONTROL ownerControlledFuses PARENT_CANNOT_CONTROL (by decide)),
        land_lor_right IS_DOT_ETH _ IS_DOT_ETH (by decide)⟩, (fun h => by cases h), by simpa using hCan⟩
  | unwrapETH2LD _ _ =>
      simp only [stepWrapper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hGrace, (fun h => by cases h), (fun _ => rfl), canFusesBeBurned_zero⟩
  | setFuses _ ownerControlledFuses =>
      simp only [stepWrapper] at hStep; rcases ite_err_eq_ok hStep with ⟨hW, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAuth, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCan, hStep⟩; injection hStep with hEq; subst hEq
      have hW' : s.wrapped = true := by simpa using hW
      have hNotExp : ¬(s.expiry + s.gracePeriod < s.blockTimestamp) := by
        have hLe : ¬(s.expiry < s.blockTimestamp) := fun hLt => hAuth (by simp [hLt]); omega
      have hEff : effectiveFuses s = s.fuses := by simp [effectiveFuses, hNotExp]
      rcases hWrap hW' with ⟨hPcc, hEth⟩
      refine ⟨hGrace, fun _ => ⟨by rw [hEff]; exact land_lor_right s.fuses ownerControlledFuses PARENT_CANNOT_CONTROL hPcc,
        by rw [hEff]; exact land_lor_right s.fuses ownerControlledFuses IS_DOT_ETH hEth⟩, (fun h => by simp [hW'] at h), by simpa using hCan⟩

/-- **Fuse Monotonicity & Active Registration Ownership Theorem**:
    Inductive `EnsGlobalInv` via `compose2_inductive_invariant`, non-expired names cannot be
    re-registered, and burned `CANNOT_UNWRAP` cannot be un-burned before expiry + grace period. -/
theorem ens_fuse_and_ownership_inductive (init : EnsWorld → Prop) (hInit : ∀ s, init s → EnsGlobalInv s) :
    (∀ s, Reachable (ensSystem init) s → EnsGlobalInv s) ∧
    (∀ s caller newOwner duration, s.controllerApproved caller = true →
      s.blockTimestamp ≤ s.expiry + s.gracePeriod →
      stepRegistrar s (.register caller newOwner duration) = .error (.Revert "NameNotAvailable")) ∧
    (∀ s act s', (ensSystem init).step s act = .ok s' →
      s.wrapped = true → s'.blockTimestamp ≤ s.expiry + s.gracePeriod →
      (effectiveFuses s &&& CANNOT_UNWRAP) = CANNOT_UNWRAP →
      s'.wrapped = true ∧ (effectiveFuses s' &&& CANNOT_UNWRAP) = CANNOT_UNWRAP) := by
  refine ⟨compose2_inductive_invariant init EnsGlobalInv stepRegistrar stepWrapper
            hInit stepRegistrar_preserves_inv stepWrapper_preserves_inv, ?_, ?_⟩
  · intro s caller newOwner duration hCtrl hLe
    have hAvail : isAvailable s = false := by simp [isAvailable]; omega
    simp [stepRegistrar, hCtrl, hAvail]
  · intro s act s' hStep hW hBefore hCU; cases act with
    | a rAct => cases rAct with
      | register _ _ _ =>
          simp only [ensSystem, compose2, stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          rcases ite_err_eq_ok hStep with ⟨hAv, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; dsimp only at hBefore; simp [isAvailable] at hAv; omega
      | renew _ duration =>
          simp only [ensSystem, compose2, stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; dsimp only at hBefore
          have h1 : ¬(s.expiry + s.gracePeriod < s.blockTimestamp) := by omega
          have h2 : ¬(s.expiry + duration + s.gracePeriod < s.blockTimestamp) := by omega
          simp only [effectiveFuses, h1, h2, ↓reduceIte] at hCU ⊢; exact ⟨hW, hCU⟩
      | reclaim _ _ =>
          simp only [ensSystem, compose2, stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          injection hStep with hEq; subst hEq; exact ⟨hW, hCU⟩
      | advanceTime newTimestamp =>
          simp only [ensSystem, compose2, stepRegistrar] at hStep; rcases ite_err_eq_ok hStep with ⟨hMono, hStep⟩; injection hStep with hEq; subst hEq; dsimp only at hBefore
          have h1 : ¬(s.expiry + s.gracePeriod < s.blockTimestamp) := by omega
          have h2 : ¬(s.expiry + s.gracePeriod < newTimestamp) := by omega
          simp only [effectiveFuses, h1, h2, ↓reduceIte] at hCU ⊢; exact ⟨hW, hCU⟩
    | b wAct => cases wAct with
      | wrapETH2LD _ _ _ =>
          simp only [ensSystem, compose2, stepWrapper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNotW, _⟩; simp [hW] at hNotW
      | unwrapETH2LD _ _ =>
          simp only [ensSystem, compose2, stepWrapper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNoCU, _⟩; simp [hCU] at hNoCU
      | setFuses _ ownerControlledFuses =>
          simp only [ensSystem, compose2, stepWrapper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; dsimp only at hBefore
          have h1 : ¬(s.expiry + s.gracePeriod < s.blockTimestamp) := by omega
          simp only [effectiveFuses, h1, ↓reduceIte] at hCU ⊢; exact ⟨hW, land_lor_right s.fuses ownerControlledFuses CANNOT_UNWRAP hCU⟩

def witnessEnsState : EnsWorld := {
  nameOwner := .alice, expiry := 1000, gracePeriod := GRACE_PERIOD
  fuses := CANNOT_UNWRAP ||| PARENT_CANNOT_CONTROL ||| IS_DOT_ETH
  wrapped := true, blockTimestamp := 500, controllerApproved := fun a => a == .controller }
theorem witnessEnsState_valid : EnsGlobalInv witnessEnsState :=
  ⟨rfl, fun _ => ⟨by decide, by decide⟩, (fun h => by cases h), by decide⟩
/-- **Counterexample — Expiry + `GRACE_PERIOD` Fuse Reset & Permissionless Re-Registration Hijack**
    (`BaseRegistrarImplementation.sol:101-104, 130-155`, `NameWrapper.sol:843-856`). -/
theorem counterexample_ens_expiry_resets_fuses_seam :
    ∃ s1 s2,
      stepWrapper witnessEnsState (.unwrapETH2LD .alice .alice) = .error (.Revert "OperationProhibited") ∧
      stepRegistrar witnessEnsState (.register .controller .bob 31536000) = .error (.Revert "NameNotAvailable") ∧
      stepRegistrar witnessEnsState (.advanceTime (1000 + GRACE_PERIOD + 1)) = .ok s1 ∧
      effectiveFuses s1 = 0 ∧ effectiveOwner s1 = .zero ∧
      stepRegistrar s1 (.register .controller .bob 31536000) = .ok s2 ∧
      s2.nameOwner = .bob ∧ s2.wrapped = false ∧ s2.fuses = 0 ∧ EnsGlobalInv s2 := by
  let s1 : EnsWorld := { witnessEnsState with blockTimestamp := 1000 + GRACE_PERIOD + 1 }
  let s2 : EnsWorld := { s1 with nameOwner := .bob, expiry := 1000 + GRACE_PERIOD + 1 + 31536000, wrapped := false, fuses := 0 }
  have hNotExp0 : ¬(1000 + GRACE_PERIOD < 500) := by decide
  have hExp1 : 1000 + GRACE_PERIOD < 1000 + GRACE_PERIOD + 1 := by decide
  have hMono : ¬(1000 + GRACE_PERIOD + 1 < 500) := by decide
  have hCU : ((CANNOT_UNWRAP ||| PARENT_CANNOT_CONTROL ||| IS_DOT_ETH) &&& CANNOT_UNWRAP == CANNOT_UNWRAP) = true := by decide
  have hPcc : ((CANNOT_UNWRAP ||| PARENT_CANNOT_CONTROL ||| IS_DOT_ETH) &&& PARENT_CANNOT_CONTROL == PARENT_CANNOT_CONTROL) = true := by decide
  refine ⟨s1, s2, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ⟨rfl, (fun h => by cases h), (fun _ => rfl), canFusesBeBurned_zero⟩⟩
  · simp only [stepWrapper, witnessEnsState, effectiveOwner, effectiveFuses, hNotExp0, hCU,
               show ¬(1000 < 500) by decide, show (EnsAccount.alice == EnsAccount.wrapper || EnsAccount.alice == EnsAccount.zero) = false by decide,
               decide_false, Bool.false_and, Bool.or_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true, bne_self_eq_false]
  · simp only [stepRegistrar, isAvailable, witnessEnsState, hNotExp0, decide_false, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]
  · simp only [stepRegistrar, witnessEnsState, s1, hMono, ↓reduceIte]
  · simp only [effectiveFuses, s1, witnessEnsState, hExp1, ↓reduceIte]
  · simp only [effectiveOwner, s1, witnessEnsState, hExp1, hPcc, decide_true, Bool.true_and, ↓reduceIte]
  · simp only [stepRegistrar, isAvailable, s1, s2, witnessEnsState, hExp1, show (31536000 == 0) = false by decide,
               decide_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true, beq_iff_eq, reduceCtorEq]

end Evm.Protocols.Ens
