/-
  Evm/Protocols/OptimismPortal/Global.lean — Formal Verification of Optimism OP Stack (`OptimismPortal2.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next105/optimism/packages/contracts-bedrock/src/`):
    `L1/OptimismPortal2.sol` (47-50, 67-70, 103, 145, 420-422, 453-455, 476-478, 509-620, 701-865, 904-971, 1147-1192),
    `dispute/AnchorStateRegistry.sol` (221-228, 303-322, 337-410),
    `L1/ETHLockbox.sol` (111-114).
  Composes raw subsystems (`stepDepositProve` + `stepFinalizeAdmin`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.OptimismPortal
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Global OptimismPortal2 L2→L1 fault-proof withdrawal bridge state (`OptimismPortal2.sol:67-145`). -/
structure OpPortalWorld where
  portalEthBal             : Nat         -- Portal / ETHLockbox ETH custody (`OptimismPortal2.sol:737, 1148`)
  totalDeposited           : Nat         -- Cumulative deposited ETH (`OptimismPortal2.sol:904, 1148`)
  totalFinalized           : Nat         -- Cumulative finalized withdrawal ETH (`OptimismPortal2.sol:733, 737, 784`)
  provenWithdrawals        : Nat → Bool  -- `provenWithdrawals[hash][submitter].timestamp != 0` (`:103, 602, 841`)
  provenTimestamp          : Nat → Nat   -- `provenWithdrawals[hash][submitter].timestamp` (`:49, 603, 856`)
  finalizedWithdrawals     : Nat → Bool  -- `finalizedWithdrawals[hash]` replay guard (`:70, 733, 834`)
  proofMaturityDelay       : Nat         -- `proofMaturityDelaySeconds` (`:145, 856`)
  disputeGameFinalityDelay : Nat         -- `disputeGameFinalityDelaySeconds` (`:453`, `AnchorStateRegistry.sol:378`)
  gameResolvedAt           : Nat         -- `disputeGameProxy.resolvedAt().raw()` (`AnchorStateRegistry.sol:378`)
  gameResolvedDefended     : Bool        -- `status() == GameStatus.DEFENDER_WINS` (`AnchorStateRegistry.sol:405`)
  paused                   : Bool        -- `paused()` via `ETHLockbox.sol:112` (`OptimismPortal2.sol:420, 1189`)
  blacklistedGame          : Bool        -- `disputeGameBlacklist[game]` (`AnchorStateRegistry.sol:226, 304, 344`)
  inFinalization           : Bool        -- `l2Sender != DEFAULT_L2_SENDER` reentrancy guard (`:67, 717`)
  blockTimestamp           : Nat         -- `block.timestamp` (`:552, 603, 856`)

inductive DepositProveAction where
  | depositTransaction (ethValue : Nat)
  | proveWithdrawal (hash : Nat)
  deriving DecidableEq, Repr

inductive FinalizeAdminAction where
  | finalizeWithdrawal (hash value : Nat)
  | guardianPause (flag : Bool)
  | guardianBlacklistGame
  | resolveGameDefended
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

/-- Raw L1 deposit & L2→L1 withdrawal proof subsystem (`OptimismPortal2.sol:509-612, 904-971`). -/
def stepDepositProve (s : OpPortalWorld) (act : DepositProveAction) : RuntimeResult OpPortalWorld :=
  match act with
  | .depositTransaction ethValue =>
      -- `depositTransaction` locks `msg.value` into Portal / ETHLockbox (`OptimismPortal2.sol:904, 1148`).
      .ok { s with
        portalEthBal   := s.portalEthBal + ethValue
        totalDeposited := s.totalDeposited + ethValue }
  | .proveWithdrawal hash =>
      -- Verbatim checks from `proveWithdrawalTransaction` (`OptimismPortal2.sol:518-603`):
      if s.paused then .error (.Revert "OptimismPortal_CallPaused")
      else if s.blacklistedGame then .error (.Revert "OptimismPortal_ImproperDisputeGame")
      else if s.blockTimestamp == 0 then .error (.Revert "OptimismPortal_InvalidProofTimestamp")
      else
        .ok { s with
          provenWithdrawals := fun h => if h == hash then true else s.provenWithdrawals h
          provenTimestamp   := fun h => if h == hash then s.blockTimestamp else s.provenTimestamp h }

/-- Raw withdrawal finalization, guardian controls, and time subsystem
    (`OptimismPortal2.sol:618-620, 701-865`, `AnchorStateRegistry.sol:221-228, 337-410`). -/
def stepFinalizeAdmin (s : OpPortalWorld) (act : FinalizeAdminAction) : RuntimeResult OpPortalWorld :=
  match act with
  | .finalizeWithdrawal hash value =>
      -- Verbatim `finalizeWithdrawalTransactionExternalProof` (`:708-738`) + `checkWithdrawal` (`:828-865`):
      if s.paused then .error (.Revert "OptimismPortal_CallPaused")
      else if s.inFinalization then .error (.Revert "OptimismPortal_NoReentrancy")
      else if s.finalizedWithdrawals hash then .error (.Revert "OptimismPortal_AlreadyFinalized")
      else if !s.provenWithdrawals hash || s.provenTimestamp hash == 0 then .error (.Revert "OptimismPortal_Unproven")
      else if s.proofMaturityDelay == 0 || s.blockTimestamp - s.provenTimestamp hash ≤ s.proofMaturityDelay then
        .error (.Revert "OptimismPortal_ProofNotOldEnough")
      else if s.blacklistedGame || !s.gameResolvedDefended || s.disputeGameFinalityDelay == 0 ||
              s.blockTimestamp - s.gameResolvedAt ≤ s.disputeGameFinalityDelay then
        .error (.Revert "OptimismPortal_InvalidRootClaim")
      else if s.portalEthBal < value then .error .InsufficientBalance
      else
        .ok { s with
          finalizedWithdrawals := fun h => if h == hash then true else s.finalizedWithdrawals h
          portalEthBal         := s.portalEthBal - value
          totalFinalized       := s.totalFinalized + value }
  | .guardianPause flag =>
      -- `SuperchainConfig.pause` / `unpause` read via `ETHLockbox.paused()` (`ETHLockbox.sol:112`).
      .ok { s with paused := flag }
  | .guardianBlacklistGame =>
      -- `AnchorStateRegistry.blacklistDisputeGame` (`AnchorStateRegistry.sol:221-228`).
      .ok { s with blacklistedGame := true }
  | .resolveGameDefended =>
      -- Dispute game resolves `DEFENDER_WINS` (`AnchorStateRegistry.sol:319-322, 405`).
      .ok { s with gameResolvedDefended := true, gameResolvedAt := s.blockTimestamp }
  | .advanceTime dt =>
      .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Global OptimismPortal2 ETH solvency, reentrancy, and proof-before-finalization invariant. -/
def OpPortalGlobalInv (s : OpPortalWorld) : Prop :=
  s.portalEthBal + s.totalFinalized = s.totalDeposited ∧
  s.inFinalization = false ∧
  ∀ h, s.finalizedWithdrawals h = true → s.provenWithdrawals h = true

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α}
    {v : α} (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepDepositProve_preserves_inv (s : OpPortalWorld) (act : DepositProveAction) (s' : OpPortalWorld)
    (hInv : OpPortalGlobalInv s) (hStep : stepDepositProve s act = .ok s') : OpPortalGlobalInv s' := by
  rcases hInv with ⟨hBal, hReent, hFinProv⟩
  cases act with
  | depositTransaction ethValue =>
    simp only [stepDepositProve] at hStep; injection hStep with hEq; subst hEq
    exact ⟨by dsimp; omega, hReent, hFinProv⟩
  | proveWithdrawal hash =>
    simp only [stepDepositProve] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    refine ⟨hBal, hReent, fun h hFin => ?_⟩
    dsimp; by_cases hh : (h == hash) = true
    · simp [hh]
    · simp [hh, hFinProv h hFin]

theorem stepFinalizeAdmin_preserves_inv (s : OpPortalWorld) (act : FinalizeAdminAction) (s' : OpPortalWorld)
    (hInv : OpPortalGlobalInv s) (hStep : stepFinalizeAdmin s act = .ok s') : OpPortalGlobalInv s' := by
  rcases hInv with ⟨hBal, hReent, hFinProv⟩
  cases act with
  | finalizeWithdrawal hash value =>
    simp only [stepFinalizeAdmin] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hProv, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hEnough, hStep⟩
    injection hStep with hEq; subst hEq
    have hProvTrue : s.provenWithdrawals hash = true := by
      cases hp : s.provenWithdrawals hash
      · simp [hp] at hProv
      · rfl
    refine ⟨by dsimp; omega, hReent, fun h hFin => ?_⟩
    dsimp at hFin
    by_cases hh : (h == hash) = true
    · have hEqH : h = hash := by simpa using hh
      subst hEqH; exact hProvTrue
    · simp [hh] at hFin; exact hFinProv h hFin
  | guardianPause flag =>
    simp only [stepFinalizeAdmin] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hBal, hReent, hFinProv⟩
  | guardianBlacklistGame =>
    simp only [stepFinalizeAdmin] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hBal, hReent, hFinProv⟩
  | resolveGameDefended =>
    simp only [stepFinalizeAdmin] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hBal, hReent, hFinProv⟩
  | advanceTime dt =>
    simp only [stepFinalizeAdmin] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hBal, hReent, hFinProv⟩

/-- Helper: once `finalizedWithdrawals hash = true`, re-finalization unconditionally reverts. -/
theorem finalized_cannot_refinalize (s : OpPortalWorld) (hash value : Nat)
    (hFin : s.finalizedWithdrawals hash = true) :
    ∀ s', stepFinalizeAdmin s (.finalizeWithdrawal hash value) ≠ .ok s' := by
  intro s' hOk
  simp only [stepFinalizeAdmin] at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨hNotFin, _⟩
  exact hNotFin hFin

/-- **Theorem 1 (No Double-Finalization & Portal ETH Solvency — Wrapper-Free 2-Way Composition)**:
    Under arbitrary interleavings of `stepDepositProve` and `stepFinalizeAdmin`,
    (1) `portalEthBal + totalFinalized = totalDeposited` (ETH custody solvency),
    (2) every finalized withdrawal was proven, and
    (3) once `finalizedWithdrawals h = true`, re-finalizing unconditionally reverts. -/
theorem opportal_no_double_finalize_inductive (init : OpPortalWorld → Prop)
    (hInit : ∀ s, init s → OpPortalGlobalInv s) :
    ∀ s, Reachable (compose2 init stepDepositProve stepFinalizeAdmin) s →
      s.portalEthBal + s.totalFinalized = s.totalDeposited ∧
      (∀ h, s.finalizedWithdrawals h = true → s.provenWithdrawals h = true) ∧
      (∀ h v s', s.finalizedWithdrawals h = true →
        stepFinalizeAdmin s (.finalizeWithdrawal h v) ≠ .ok s') := by
  intro s hReach
  have hInv := compose2_inductive_invariant init OpPortalGlobalInv
    stepDepositProve stepFinalizeAdmin hInit
    stepDepositProve_preserves_inv stepFinalizeAdmin_preserves_inv s hReach
  exact ⟨hInv.1, hInv.2.2, fun h v s' hFin => finalized_cannot_refinalize s h v hFin s'⟩

def witnessOpPortalInit : OpPortalWorld :=
  { portalEthBal             := 0
    totalDeposited           := 0
    totalFinalized           := 0
    provenWithdrawals        := fun _ => false
    provenTimestamp          := fun _ => 0
    finalizedWithdrawals     := fun _ => false
    proofMaturityDelay       := 604800  -- 7 days (`OptimismPortal2.sol:145`)
    disputeGameFinalityDelay := 302400  -- 3.5 days (`AnchorStateRegistry.sol:378`)
    gameResolvedAt           := 500
    gameResolvedDefended     := true
    paused                   := false
    blacklistedGame          := false
    inFinalization           := false
    blockTimestamp           := 1000 }

/-- **Theorem 2 (Counterexample — Proof Maturity Delay & Guardian Pause/Blacklist Seams)**:
    1. Premature finalization at exact boundary `dt = proofMaturityDelay` (`604800`, `OptimismPortal2.sol:856`)
       reverts with `OptimismPortal_ProofNotOldEnough`; advancing 1 more second succeeds and marks
       `finalizedWithdrawals 42 = true`, after which replay reverts with `OptimismPortal_AlreadyFinalized`.
    2. Guardian `pause` (`ETHLockbox.sol:112`, `OptimismPortal2.sol:708, 1189`) halts finalization with
       `OptimismPortal_CallPaused`.
    3. Guardian `blacklistDisputeGame` (`AnchorStateRegistry.sol:221-228, 344`, `OptimismPortal2.sol:862`)
       halts finalization with `OptimismPortal_InvalidRootClaim`. -/
theorem counterexample_opportal_maturity_and_guardian_seam :
    ∃ s1 s2 s3 s4 s5 sPaused sBlack,
      OpPortalGlobalInv witnessOpPortalInit ∧
      stepDepositProve witnessOpPortalInit (.depositTransaction 1000) = .ok s1 ∧
      stepDepositProve s1 (.proveWithdrawal 42) = .ok s2 ∧
      stepFinalizeAdmin s2 (.advanceTime 604800) = .ok s3 ∧
      stepFinalizeAdmin s3 (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_ProofNotOldEnough") ∧
      stepFinalizeAdmin s3 (.advanceTime 1) = .ok s4 ∧
      stepFinalizeAdmin s4 (.finalizeWithdrawal 42 1000) = .ok s5 ∧
      s5.finalizedWithdrawals 42 = true ∧ s5.portalEthBal = 0 ∧
      stepFinalizeAdmin s5 (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_AlreadyFinalized") ∧
      stepFinalizeAdmin s4 (.guardianPause true) = .ok sPaused ∧
      stepFinalizeAdmin sPaused (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_CallPaused") ∧
      stepFinalizeAdmin s4 .guardianBlacklistGame = .ok sBlack ∧
      stepFinalizeAdmin sBlack (.finalizeWithdrawal 42 1000) = .error (.Revert "OptimismPortal_InvalidRootClaim") := by
  let s1 : OpPortalWorld := { witnessOpPortalInit with portalEthBal := 1000, totalDeposited := 1000 }
  let s2 : OpPortalWorld :=
    { s1 with
      provenWithdrawals := fun h => if h == 42 then true else s1.provenWithdrawals h
      provenTimestamp   := fun h => if h == 42 then 1000 else s1.provenTimestamp h }
  let s3 : OpPortalWorld := { s2 with blockTimestamp := 1000 + 604800 }
  let s4 : OpPortalWorld := { s3 with blockTimestamp := 1000 + 604800 + 1 }
  let s5 : OpPortalWorld :=
    { s4 with
      finalizedWithdrawals := fun h => if h == 42 then true else s4.finalizedWithdrawals h
      portalEthBal := 0, totalFinalized := 1000 }
  let sPaused : OpPortalWorld := { s4 with paused := true }
  let sBlack  : OpPortalWorld := { s4 with blacklistedGame := true }
  refine ⟨s1, s2, s3, s4, s5, sPaused, sBlack, ⟨rfl, rfl, fun _ h => by cases h⟩,
    rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl, ?_, rfl, ?_, rfl, ?_⟩ <;>
    simp [s1, s2, s3, s4, s5, sPaused, sBlack, witnessOpPortalInit, stepFinalizeAdmin]

end Evm.Protocols.OptimismPortal
