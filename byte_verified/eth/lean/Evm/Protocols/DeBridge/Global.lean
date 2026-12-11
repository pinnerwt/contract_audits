/-
  Evm/Protocols/DeBridge/Global.lean — Formal Verification of deBridge Gate & SignatureVerifier (#158)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/debridge/contracts/`):
    - `transfers/DeBridgeGate.sol`: `isSubmissionUsed` (`:65, 310-311`), `isBlockedSubmission` (`:67, 537-546, 579`),
      `send` (`:229-279`), `_send` (`:635-781`, `balanceAfter - balanceBefore` `:707-710`, fees `:722-765`, `:774`),
      `claim` (`:282-334`, no `nonReentrant`, `whenNotPaused` `:290`), `_claim` (`:874-942`, `:887`),
      `pause`/`unpause` (`:499-506`), `withdrawFee` (`:509-526`, `onlyFeeProxy`, no `whenNotPaused`).
    - `transfers/SignatureVerifier.sol`: `submit` (`:58-114`, `minConfirmations`, `requiredOraclesCount`,
      `confirmationThreshold`, `excessConfirmations`).
    - `transfers/OraclesManager.sol`: `minConfirmations` (`:14, 57, 67-70`), `excessConfirmations` (`:16, 74-77`).
    - `periphery/FeeProxy.sol`: `withdrawFee` (`:105-152`), `_swap` (`:236-256`, zero slippage protection).
  Composes raw subsystems (`stepUserFee` + `stepClaimGov`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.DeBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def updNat {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x == k then v else m x

/-- Multi-account adversarial global state of `DeBridgeGate` + `SignatureVerifier` + `FeeProxy`. -/
structure DeBridgeWorld where
  escrowBal             : Nat           -- Actual ERC-20 balance held by `DeBridgeGate`
  debridgeBal           : Nat           -- `getDebridge[debridgeId].balance` (`DeBridgeGate.sol:774, 887`)
  collectedFees         : Nat           -- `getDebridgeFeeInfo[debridgeId].collectedFees` (`DeBridgeGate.sol:763`)
  withdrawnFees         : Nat           -- `getDebridgeFeeInfo[debridgeId].withdrawnFees` (`DeBridgeGate.sol:516`)
  nonce                 : Nat           -- `DeBridgeGate.nonce` (`DeBridgeGate.sol:57, 844`)
  userBal               : Address → Nat -- Multi-account external ERC-20 balances
  isSubmissionUsed      : Nat → Bool    -- `DeBridgeGate.isSubmissionUsed[submissionId]` (`:65, 310-311`)
  isBlockedSubmission   : Nat → Bool    -- `DeBridgeGate.isBlockedSubmission[submissionId]` (`:67, 539, 579`)
  transferFeeBps        : Nat           -- `globalTransferFeeBps` / chain transfer fee (`:96, 755-757`)
  assetFixedFee         : Nat           -- `getDebridgeFeeInfo[id].getChainFee[chainTo]` (`:728`)
  amountThreshold       : Nat           -- `getAmountThreshold[debridgeId]` (`:71, 584`)
  minConfirmations      : Nat           -- `OraclesManager.minConfirmations` (`OraclesManager.sol:14, 57, 68`)
  excessConfirmations   : Nat           -- `OraclesManager.excessConfirmations` (`OraclesManager.sol:16, 75`)
  requiredOraclesCount  : Nat           -- `OraclesManager.requiredOraclesCount` (`SignatureVerifier.sol:96`)
  confirmationThreshold : Nat           -- `SignatureVerifier.confirmationThreshold` (`:15, 109`)
  submissionsInBlock    : Nat           -- `SignatureVerifier.submissionsInBlock` (`:17, 101`)
  paused                : Bool          -- `PausableUpgradeable._paused` (`DeBridgeGate.sol:499-506`)
  admin                 : Address       -- `DEFAULT_ADMIN_ROLE` (`DeBridgeGate.sol:145-148`)
  govMonitoring         : Address       -- `GOVMONITORING_ROLE` (`DeBridgeGate.sol:41, 150-153, 499`)
  feeProxy              : Address       -- `DeBridgeGate.feeProxy` (`DeBridgeGate.sol:84, 135-138, 509`)
  token                 : TokenSpec     -- Native ERC-20 token bridged on this chain

inductive UserFeeAction where
  | send (caller : Address) (rawAmount : Nat) (useAssetFee : Bool) -- `DeBridgeGate.sol:229-279, 635-781`
  | withdrawFee (caller : Address)                                 -- `DeBridgeGate.sol:509-526` (no `whenNotPaused`)
  deriving DecidableEq, Repr

inductive ClaimGovAction where
  | claim (caller receiver : Address) (subId amount execFee validSigs reqSigs : Nat) -- `DeBridgeGate.sol:282-334` + `SignatureVerifier.sol:58-114`
  | pause (caller : Address)                                                         -- `DeBridgeGate.sol:499-501` (`onlyGovMonitoring`)
  | unpause (caller : Address)                                                       -- `DeBridgeGate.sol:504-506` (`onlyAdmin`)
  | blockSubmission (caller : Address) (subId : Nat) (blocked : Bool)                -- `DeBridgeGate.sol:537-546` (`onlyAdmin`)
  | setMinConfirmations (caller : Address) (mc : Nat)                                -- `OraclesManager.sol:67-70` (`onlyAdmin`)
  deriving DecidableEq, Repr

/-- Raw user `send` & `feeProxy.withdrawFee` subsystem (`DeBridgeGate.sol:229-279, 509-526, 635-781`). -/
def stepUserFee (s : DeBridgeWorld) (act : UserFeeAction) : RuntimeResult DeBridgeWorld :=
  match act with
  | .send caller rawAmount useAssetFee =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.userBal caller < rawAmount then .error .InsufficientBalance
      else
        let received := deliveredAmount s.token rawAmount -- `DeBridgeGate.sol:707-710`
        let fixFee := if useAssetFee then s.assetFixedFee else 0
        if useAssetFee && s.assetFixedFee == 0 then .error (.Revert "NotSupportedFixedFee")
        else if received < fixFee then .error (.Revert "TransferAmountNotCoverFees")
        else
          let transferFee := (s.transferFeeBps * (received - fixFee)) / 10000 -- `:755-757`
          let totalFee := transferFee + fixFee                                -- `:761`
          if received < totalFee then .error (.Revert "TransferAmountNotCoverFees")
          else .ok { s with
            escrowBal := s.escrowBal + received, debridgeBal := s.debridgeBal + (received - totalFee)
            collectedFees := s.collectedFees + totalFee, nonce := s.nonce + 1
            userBal := updAddr s.userBal caller (s.userBal caller - rawAmount) }
  | .withdrawFee caller =>
      if caller != s.feeProxy then .error (.Revert "FeeProxyBadRole")
      else let amt := s.collectedFees - s.withdrawnFees -- `:512`
        if amt == 0 then .error (.Revert "NotEnoughReserves")
        else if s.escrowBal < amt then .error .InsufficientBalance
        else .ok { s with withdrawnFees := s.withdrawnFees + amt, escrowBal := s.escrowBal - amt
                          userBal := updAddr s.userBal s.feeProxy (s.userBal s.feeProxy + deliveredAmount s.token amt) }

/-- Raw `claim` (`SignatureVerifier.submit`) & governance subsystem (`DeBridgeGate.sol:282-334, 499-546`). -/
def stepClaimGov (s : DeBridgeWorld) (act : ClaimGovAction) : RuntimeResult DeBridgeWorld :=
  match act with
  | .claim caller receiver subId amount execFee validSigs reqSigs =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.isSubmissionUsed subId then .error (.Revert "SubmissionUsed")           -- `:310`
      else if s.isBlockedSubmission subId then .error (.Revert "SubmissionBlocked")     -- `:579`
      else if reqSigs != s.requiredOraclesCount then .error (.Revert "NotConfirmedByRequiredOracles") -- `SignatureVerifier.sol:96`
      else
        let argExcess := if amount >= s.amountThreshold then s.excessConfirmations else 0 -- `DeBridgeGate.sol:584`
        let needConf := if argExcess > s.minConfirmations then argExcess else s.minConfirmations -- `SignatureVerifier.sol:64-66`
        let nextSubs := if validSigs >= s.minConfirmations then s.submissionsInBlock + 1 else s.submissionsInBlock
        if nextSubs > s.confirmationThreshold && validSigs < s.excessConfirmations then .error (.Revert "NotConfirmedThreshold")
        else if validSigs < needConf then .error (.Revert "SubmissionNotConfirmed")     -- `SignatureVerifier.sol:113`
        else if s.debridgeBal < amount + execFee then .error .ArithmeticOverflow        -- `DeBridgeGate.sol:887`
        else if s.escrowBal < amount + execFee then .error .InsufficientBalance
        else
          let ub1 := updAddr s.userBal caller (s.userBal caller + deliveredAmount s.token execFee)
          .ok { s with isSubmissionUsed := updNat s.isSubmissionUsed subId true, submissionsInBlock := nextSubs
                       debridgeBal := s.debridgeBal - (amount + execFee), escrowBal := s.escrowBal - (amount + execFee)
                       userBal := updAddr ub1 receiver (ub1 receiver + deliveredAmount s.token amount) }
  | .pause caller =>
      if caller != s.govMonitoring then .error (.Revert "GovMonitoringBadRole") else .ok { s with paused := true }
  | .unpause caller =>
      if caller != s.admin then .error (.Revert "AdminBadRole") else .ok { s with paused := false }
  | .blockSubmission caller subId blocked =>
      if caller != s.admin then .error (.Revert "AdminBadRole")
      else .ok { s with isBlockedSubmission := updNat s.isBlockedSubmission subId blocked }
  | .setMinConfirmations caller mc =>
      if caller != s.admin then .error (.Revert "AdminBadRole")
      else if mc == 0 || mc > s.excessConfirmations then .error (.Revert "LowMinConfirmations")
      else .ok { s with minConfirmations := mc }

/-- Global invariant: exact escrow solvency (`escrowBal = debridgeBal + unwithdrawnFees`),
    valid quorum config, `isSubmissionUsed` replay guard, `isBlockedSubmission` guard, & quorum threshold. -/
def GlobalInv (s : DeBridgeWorld) : Prop :=
  (s.withdrawnFees ≤ s.collectedFees ∧ s.escrowBal = s.debridgeBal + (s.collectedFees - s.withdrawnFees)) ∧
  (0 < s.minConfirmations ∧ s.minConfirmations ≤ s.excessConfirmations) ∧
  (∀ subId, s.isSubmissionUsed subId = true → ∀ c r amt ef vs rs s', stepClaimGov s (.claim c r subId amt ef vs rs) ≠ .ok s') ∧
  (∀ subId, s.isBlockedSubmission subId = true → ∀ c r amt ef vs rs s', stepClaimGov s (.claim c r subId amt ef vs rs) ≠ .ok s') ∧
  (∀ c r subId amt ef vs rs s', (vs < s.minConfirmations ∨ rs ≠ s.requiredOraclesCount) → stepClaimGov s (.claim c r subId amt ef vs rs) ≠ .ok s')

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem claim_guards_hold (s : DeBridgeWorld) :
    (∀ subId, s.isSubmissionUsed subId = true → ∀ c r amt ef vs rs s', stepClaimGov s (.claim c r subId amt ef vs rs) ≠ .ok s') ∧
    (∀ subId, s.isBlockedSubmission subId = true → ∀ c r amt ef vs rs s', stepClaimGov s (.claim c r subId amt ef vs rs) ≠ .ok s') ∧
    (∀ c r subId amt ef vs rs s', (vs < s.minConfirmations ∨ rs ≠ s.requiredOraclesCount) → stepClaimGov s (.claim c r subId amt ef vs rs) ≠ .ok s') := by
  refine ⟨fun subId hU c r amt ef vs rs s' hOk => ?_, fun subId hB c r amt ef vs rs s' hOk => ?_,
          fun c r subId amt ef vs rs s' hQ hOk => ?_⟩
  · simp only [stepClaimGov] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hN, _⟩; exact hN hU
  · simp only [stepClaimGov] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hN, _⟩; exact hN hB
  · simp only [stepClaimGov] at hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hReq, hOk⟩
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hNeed, _⟩
    rcases hQ with hLow | hNe
    · simp only [gt_iff_lt] at hNeed; split at hNeed <;> split at hNeed <;> omega
    · exact hNe (by simpa using hReq)

theorem stepUserFee_preserves_inv (s : DeBridgeWorld) (act : UserFeeAction) (s' : DeBridgeWorld)
    (hInv : GlobalInv s) (hStep : stepUserFee s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨⟨hWLe, hCons⟩, hConf, _⟩
  cases act with
  | send caller rawAmount useAssetFee =>
    simp only [stepUserFee] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hCov, hStep⟩; injection hStep with hEq; subst hEq
    exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, hConf, claim_guards_hold _⟩
  | withdrawFee caller =>
    simp only [stepUserFee] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
    exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, hConf, claim_guards_hold _⟩

theorem stepClaimGov_preserves_inv (s : DeBridgeWorld) (act : ClaimGovAction) (s' : DeBridgeWorld)
    (hInv : GlobalInv s) (hStep : stepClaimGov s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨⟨hWLe, hCons⟩, hConf, _⟩
  cases act with
  | claim caller receiver subId amount execFee validSigs reqSigs =>
    simp only [stepClaimGov] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hDb, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩
    injection hStep with hEq; subst hEq; exact ⟨⟨hWLe, by dsimp; omega⟩, hConf, claim_guards_hold _⟩
  | pause caller =>
    simp only [stepClaimGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨⟨hWLe, hCons⟩, hConf, claim_guards_hold _⟩
  | unpause caller =>
    simp only [stepClaimGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨⟨hWLe, hCons⟩, hConf, claim_guards_hold _⟩
  | blockSubmission caller subId blocked =>
    simp only [stepClaimGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨⟨hWLe, hCons⟩, hConf, claim_guards_hold _⟩
  | setMinConfirmations caller mc =>
    simp only [stepClaimGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hMc, hStep⟩
    injection hStep with hEq; subst hEq
    exact ⟨⟨hWLe, hCons⟩, by dsimp; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hMc; omega, claim_guards_hold _⟩

/-- **Theorem 1 (deBridge Escrow Solvency, Replay Protection & Quorum Enforcement — Wrapper-Free `compose2`)**. -/
theorem debridge_solvency_and_replay_inductive
    (init : DeBridgeWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepUserFee stepClaimGov) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepUserFee stepClaimGov hInit stepUserFee_preserves_inv stepClaimGov_preserves_inv

def specFot100Bps : TokenSpec := { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }

def mkDeBridgeInit (tok : TokenSpec) (user admin govMon feePrx : Address) : DeBridgeWorld :=
  { escrowBal := 0, debridgeBal := 0, collectedFees := 0, withdrawnFees := 0, nonce := 0
    userBal := fun a => if a == user then 1000 else 0
    isSubmissionUsed := fun _ => false, isBlockedSubmission := fun _ => false
    transferFeeBps := 100, assetFixedFee := 0, amountThreshold := 10000
    minConfirmations := 8, excessConfirmations := 12, requiredOraclesCount := 1
    confirmationThreshold := 10, submissionsInBlock := 0, paused := false
    admin := admin, govMonitoring := govMon, feeProxy := feePrx, token := tok }

/-- **Theorem 2 (Counterexample — Validator Quorum Compromise Escrow Drain, Asymmetric Pause & FoT Outbound Haircut)**. -/
theorem counterexample_debridge_quorum_drain_pause_and_fot_seam :
    ∃ (user attacker admin govMon feePrx : Address) (s1 s2 sPaused sFee sF1 sF2 : DeBridgeWorld),
      let s0 := mkDeBridgeInit specWeth user admin govMon feePrx
      let sF0 := mkDeBridgeInit specFot100Bps user admin govMon feePrx
      GlobalInv s0 ∧ stepUserFee s0 (.send user 1000 false) = .ok s1 ∧
      s1.debridgeBal = 990 ∧ s1.collectedFees = 10 ∧
      stepClaimGov s1 (.claim attacker attacker 42 990 0 8 1) = .ok s2 ∧
      s2.debridgeBal = 0 ∧ s2.userBal attacker = 990 ∧
      stepClaimGov s2 (.claim attacker attacker 42 990 0 8 1) = .error (.Revert "SubmissionUsed") ∧
      stepClaimGov s2 (.pause govMon) = .ok sPaused ∧
      stepClaimGov sPaused (.claim user user 99 0 0 8 1) = .error (.Revert "Pausable: paused") ∧
      stepClaimGov sPaused (.unpause govMon) = .error (.Revert "AdminBadRole") ∧
      stepUserFee sPaused (.withdrawFee feePrx) = .ok sFee ∧ sFee.escrowBal = 0 ∧
      ¬ isSafeErc20 sF0.token ∧ stepUserFee sF0 (.send user 1000 false) = .ok sF1 ∧
      stepClaimGov sF1 (.claim attacker attacker 7 981 0 8 1) = .ok sF2 ∧
      sF2.debridgeBal = 0 ∧ sF2.userBal attacker < 981 := by
  let user := addr 0x1111; let attacker := addr 0x2222; let admin := addr 0x3333
  let govMon := addr 0x4444; let feePrx := addr 0x5555
  let s0 := mkDeBridgeInit specWeth user admin govMon feePrx
  let sF0 := mkDeBridgeInit specFot100Bps user admin govMon feePrx
  let s1 : DeBridgeWorld := { s0 with escrowBal := 1000, debridgeBal := 990, collectedFees := 10, nonce := 1, userBal := updAddr s0.userBal user 0 }
  let s2 : DeBridgeWorld := { s1 with isSubmissionUsed := updNat s1.isSubmissionUsed 42 true, submissionsInBlock := 1, debridgeBal := 0, escrowBal := 10, userBal := updAddr (updAddr s1.userBal attacker 0) attacker 990 }
  let sPaused : DeBridgeWorld := { s2 with paused := true }
  let sFee : DeBridgeWorld := { sPaused with withdrawnFees := 10, escrowBal := 0, userBal := updAddr sPaused.userBal feePrx 10 }
  let sF1 : DeBridgeWorld := { sF0 with escrowBal := 990, debridgeBal := 981, collectedFees := 9, nonce := 1, userBal := updAddr sF0.userBal user 0 }
  let sF2 : DeBridgeWorld := { sF1 with isSubmissionUsed := updNat sF1.isSubmissionUsed 7 true, submissionsInBlock := 1, debridgeBal := 0, escrowBal := 9, userBal := updAddr (updAddr sF1.userBal attacker 0) attacker 972 }
  refine ⟨user, attacker, admin, govMon, feePrx, s1, s2, sPaused, sFee, sF1, sF2,
    ⟨⟨by decide, rfl⟩, by decide, claim_guards_hold _⟩,
    by simp [s0, s1, mkDeBridgeInit, stepUserFee, specWeth, deliveredAmount, user, addr],
    rfl, rfl,
    by simp [s1, s2, s0, mkDeBridgeInit, stepClaimGov, specWeth, deliveredAmount, updAddr, user, attacker, addr],
    rfl, by simp [s2, updAddr, attacker],
    by simp [s2, s1, s0, mkDeBridgeInit, stepClaimGov, updNat],
    by simp [s2, sPaused, s1, s0, mkDeBridgeInit, stepClaimGov, govMon],
    by simp [sPaused, stepClaimGov],
    by simp [sPaused, s2, s1, s0, mkDeBridgeInit, stepClaimGov, govMon, admin, addr],
    by simp [sPaused, sFee, s2, s1, s0, mkDeBridgeInit, stepUserFee, specWeth, deliveredAmount, updAddr, user, attacker, feePrx, addr],
    rfl,
    fun hSafe => by rcases hSafe with ⟨hFee, _⟩; simp [mkDeBridgeInit, specFot100Bps] at hFee,
    by simp [sF0, sF1, mkDeBridgeInit, stepUserFee, specFot100Bps, deliveredAmount, user, addr],
    by simp [sF1, sF2, sF0, mkDeBridgeInit, stepClaimGov, specFot100Bps, deliveredAmount, updAddr, user, attacker, addr],
    rfl, by simp [sF2, updAddr, attacker]⟩

end Evm.Protocols.DeBridge
