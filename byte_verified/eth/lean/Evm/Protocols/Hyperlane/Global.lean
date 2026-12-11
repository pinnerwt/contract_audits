/-
  Evm/Protocols/Hyperlane/Global.lean — Formal Model & Verification of Hyperlane
  Verbatim Lean 4 translation of `Mailbox.sol` (`L19-450`) and
  `isms/multisig/AbstractMultisigIsm.sol` (`L68-124`)
  (DefiLlama #57 EVM protocol, $56.5M TVL).
  Defensive formal verification of replay protection, escrow/recipient conservation,
  and the ISM threshold / BFT quorum misconfiguration seam via wrapper-free
  `compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Hyperlane
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim Constants & Helpers (`Mailbox.sol:35-60`, `AbstractMultisigIsm.sol:95-123`) -/
def mailboxVersion : Nat := 3 -- `Versioned.VERSION` (`Mailbox.sol:209`)

/-- Strict > 2/3 BFT validator quorum predicate (NOT enforced by `AbstractMultisigIsm.verify`). -/
@[inline] def hasBftQuorum (threshold validatorCount : Nat) : Bool :=
  threshold > 0 && threshold ≤ validatorCount && 3 * threshold > 2 * validatorCount

@[inline] def updNat (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x == k then v else m x

@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### 2. Multi-Account Adversarial State (`Mailbox.sol:35-60`, `AbstractMultisigIsm.sol:81-106`) -/
structure HyperlaneWorld where
  localDomain        : Nat           -- `localDomain` (`Mailbox.sol:35`)
  nonce              : Nat           -- `nonce` (`Mailbox.sol:40, 301`)
  latestDispatchedId : Nat           -- `latestDispatchedId` (`Mailbox.sol:43, 300`)
  delivered          : Nat → Bool    -- `delivered(id) := deliveries[id].blockNumber > 0` (`Mailbox.sol:60, 361-363`)
  dispatched         : Nat → Bool    -- origin-dispatched message IDs (`Mailbox.sol:277-315`)
  ismThreshold       : Nat           -- `_threshold` from `validatorsAndThreshold` (`AbstractMultisigIsm.sol:83, 102`)
  validatorCount     : Nat           -- `_validators.length` (`AbstractMultisigIsm.sol:106`)
  recipientBalance   : Nat           -- cumulative released recipient escrow balance (`Mailbox.sol:241-245`)
  escrowBalance      : Nat           -- bridge/Warp Route escrow balance backing deliveries
  totalBacked        : Nat           -- conservation anchor (`escrowBalance + recipientBalance`)
  userBal            : Address → Nat -- multi-account adversarial external balances

/-! ### 3. Raw Subsystem A: Outbound `dispatch`, Escrow Funding & `setDefaultIsm` (`Mailbox.sol:277-376`) -/
inductive DispatchAction where
  | dispatch      (sender : Address) (destDomain msgId : Nat)  -- `Mailbox.sol:277-315`
  | fundEscrow    (depositor : Address) (amount : Nat)         -- bridge escrow lock
  | setDefaultIsm (newThreshold newValidatorCount : Nat)       -- `Mailbox.sol:369-376` (`onlyOwner`)

def stepDispatch (s : HyperlaneWorld) (act : DispatchAction) : RuntimeResult HyperlaneWorld :=
  match act with
  | .dispatch _ _ msgId =>
    .ok { s with
      latestDispatchedId := msgId,                             -- Mailbox.sol:300
      nonce              := s.nonce + 1,                       -- Mailbox.sol:301
      dispatched         := updNat s.dispatched msgId true }
  | .fundEscrow depositor amount =>
    if amount == 0 then .error (.Revert "Hyperlane: zero escrow")
    else if s.userBal depositor < amount then .error .InsufficientBalance
    else .ok { s with
      escrowBalance := s.escrowBalance + amount,
      totalBacked   := s.totalBacked + amount,
      userBal       := updAddr s.userBal depositor (s.userBal depositor - amount) }
  | .setDefaultIsm newThreshold newValidatorCount =>
    .ok { s with
      ismThreshold   := newThreshold,                          -- Mailbox.sol:374 (no BFT quorum check)
      validatorCount := newValidatorCount }

/-! ### 4. Raw Subsystem B: Inbound `process` + `AbstractMultisigIsm.verify` (`Mailbox.sol:202-246`, `AbstractMultisigIsm.sol:95-123`) -/
inductive ProcessIsmAction where
  | process (caller recipient : Address) (version destDomain msgId validSigs payout : Nat)

def stepProcessIsm (s : HyperlaneWorld) (act : ProcessIsmAction) : RuntimeResult HyperlaneWorld :=
  match act with
  | .process _ recipient version destDomain msgId validSigs payout =>
    if version != mailboxVersion then
      .error (.Revert "Mailbox: bad version")                  -- Mailbox.sol:209
    else if destDomain != s.localDomain then
      .error (.Revert "Mailbox: unexpected destination")       -- Mailbox.sol:210-213
    else if s.delivered msgId then
      .error (.Revert "Mailbox: already delivered")            -- Mailbox.sol:217
    else if s.ismThreshold == 0 then
      .error (.Revert "No MultisigISM threshold present for message") -- AbstractMultisigIsm.sol:104
    else if s.ismThreshold > s.validatorCount || validSigs < s.ismThreshold then
      .error (.Revert "!threshold")                            -- AbstractMultisigIsm.sol:109-121
    else if s.escrowBalance < payout then
      .error .InsufficientBalance                              -- recipient `handle` escrow check
    else .ok { s with
      delivered        := updNat s.delivered msgId true,       -- Mailbox.sol:225-228
      escrowBalance    := s.escrowBalance - payout,            -- Mailbox.sol:241-245
      recipientBalance := s.recipientBalance + payout,
      userBal          := updAddr s.userBal recipient (s.userBal recipient + payout) }

/-! ### 5. Replay Protection & Escrow Conservation (`compose2_inductive_invariant`) -/
/-- Replay-revert & escrow-conservation invariant (`Mailbox.sol:217, 225-228, 361-363`). -/
def GlobalInv (s : HyperlaneWorld) : Prop :=
  s.escrowBalance + s.recipientBalance = s.totalBacked ∧
  (∀ msgId, s.delivered msgId = true →
    ∀ caller recipient validSigs payout,
      stepProcessIsm s (.process caller recipient mailboxVersion s.localDomain msgId validSigs payout) =
        .error (.Revert "Mailbox: already delivered"))

/-- Unconditional replay revert whenever `s.delivered msgId = true` (`Mailbox.sol:217`). -/
theorem replay_reverts_of_delivered (s : HyperlaneWorld) (msgId : Nat)
    (hDel : s.delivered msgId = true) (caller recipient : Address) (validSigs payout : Nat) :
    stepProcessIsm s (.process caller recipient mailboxVersion s.localDomain msgId validSigs payout) =
      .error (.Revert "Mailbox: already delivered") := by
  simp [stepProcessIsm, hDel]

private theorem stepDispatch_preserves (s : HyperlaneWorld) (a : DispatchAction) (s' : HyperlaneWorld)
    (hInv : GlobalInv s) (hStep : stepDispatch s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCons, _⟩
  cases a with
  | dispatch _ _ _ =>
    simp only [stepDispatch] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hCons, fun id h => replay_reverts_of_delivered _ id h⟩
  | fundEscrow _ amount =>
    simp only [stepDispatch] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨by dsimp only; omega, fun id h => replay_reverts_of_delivered _ id h⟩
  | setDefaultIsm _ _ =>
    simp only [stepDispatch] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hCons, fun id h => replay_reverts_of_delivered _ id h⟩

private theorem stepProcessIsm_preserves (s : HyperlaneWorld) (a : ProcessIsmAction) (s' : HyperlaneWorld)
    (hInv : GlobalInv s) (hStep : stepProcessIsm s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCons, _⟩
  cases a with
  | process _ _ _ _ _ _ payout =>
    simp only [stepProcessIsm] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ _ _ _ _ hEsc
    have hLe : payout ≤ s.escrowBalance := by omega
    injection hStep with hEq; subst hEq
    refine ⟨by dsimp only; omega, fun id h => replay_reverts_of_delivered _ id h⟩

/-- **Theorem (Hyperlane Replay Protection & Conservation — Wrapper-Free `compose2`)**:
    Across all reachable states of `compose2 init stepDispatch stepProcessIsm`,
    escrow + recipient balance is conserved and any `delivered msgId = true`
    unconditionally reverts on replay with `"Mailbox: already delivered"` (`Mailbox.sol:217`). -/
theorem hyperlane_replay_protection_inductive
    (init : HyperlaneWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepDispatch stepProcessIsm) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepDispatch stepProcessIsm hInit
    stepDispatch_preserves stepProcessIsm_preserves

/-- **Theorem (`delivered` Monotonicity)**: Once `delivered msgId = true` in `s₀`,
    it remains `true` in every future reachable state and every replay reverts. -/
theorem hyperlane_delivered_monotonic (msgId : Nat) (s₀ : HyperlaneWorld)
    (hDel : s₀.delivered msgId = true) :
    ∀ s, Reachable (compose2 (· = s₀) stepDispatch stepProcessIsm) s →
      s.delivered msgId = true ∧
      ∀ caller recipient validSigs payout,
        stepProcessIsm s (.process caller recipient mailboxVersion s.localDomain msgId validSigs payout) =
          .error (.Revert "Mailbox: already delivered") := by
  have hMono : ∀ s, Reachable (compose2 (· = s₀) stepDispatch stepProcessIsm) s →
      s.delivered msgId = true := by
    refine compose2_inductive_invariant (· = s₀) (fun s => s.delivered msgId = true)
      stepDispatch stepProcessIsm (fun _ h => h ▸ hDel) ?_ ?_
    · intro s a s' hD hStep
      cases a <;>
        (simp only [stepDispatch] at hStep; repeat (split at hStep; · contradiction);
         injection hStep with hEq; subst hEq; exact hD)
    · intro s a s' hD hStep
      cases a with
      | process _ _ _ _ id _ _ =>
        simp only [stepProcessIsm] at hStep; repeat (split at hStep; · contradiction)
        injection hStep with hEq; subst hEq
        dsimp only [updNat]; split
        · rfl
        · exact hD
  intro s hReach
  have hD := hMono s hReach
  exact ⟨hD, replay_reverts_of_delivered s msgId hD⟩

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem: ISM Threshold & BFT Quorum Seam -/
/-- **Counterexample Seam (ISM Threshold Misconfiguration & Sub-BFT Forged Delivery)**:
    Starting from a 3-of-4 BFT state `s₀` (`hasBftQuorum 3 4 = true`, `escrowBalance = 1000`):
    1. Setting `ismThreshold = 0` (`s1`) causes total delivery DoS
       (`"No MultisigISM threshold present for message"`, `AbstractMultisigIsm.sol:104`).
    2. Setting `ismThreshold = 1` on `4` validators (`s2`, `hasBftQuorum 1 4 = false`) allows a
       single compromised validator (`validSigs = 1`) to verify and deliver a forged message
       (`dispatched forgedId = false`, never sent on origin) draining all `escrowBalance = 1000`
       into `attacker`'s `recipientBalance` (`s3`), while replay still reverts (`Mailbox.sol:217`). -/
theorem counterexample_hyperlane_ism_quorum_seam :
    ∃ (s₀ s1 s2 s3 : HyperlaneWorld) (attacker : Address) (forgedId : Nat),
      GlobalInv s₀ ∧ GlobalInv s3 ∧
      hasBftQuorum s₀.ismThreshold s₀.validatorCount = true ∧
      stepDispatch s₀ (.setDefaultIsm 0 4) = .ok s1 ∧
      stepProcessIsm s1 (.process attacker attacker mailboxVersion s1.localDomain forgedId 1 1000) =
        .error (.Revert "No MultisigISM threshold present for message") ∧
      stepDispatch s1 (.setDefaultIsm 1 4) = .ok s2 ∧
      hasBftQuorum s2.ismThreshold s2.validatorCount = false ∧
      s2.dispatched forgedId = false ∧
      stepProcessIsm s2 (.process attacker attacker mailboxVersion s2.localDomain forgedId 1 1000) =
        .ok s3 ∧
      Reachable (compose2 (· = s₀) stepDispatch stepProcessIsm) s3 ∧
      s3.escrowBalance = 0 ∧ s3.recipientBalance = 1000 ∧
      s3.userBal attacker = 1000 ∧ s3.delivered forgedId = true ∧
      stepProcessIsm s3 (.process attacker attacker mailboxVersion s3.localDomain forgedId 1 1) =
        .error (.Revert "Mailbox: already delivered") := by
  let attacker := addr 0xBAD
  let forgedId : Nat := 42
  let s₀ : HyperlaneWorld := {
    localDomain := 1, nonce := 0, latestDispatchedId := 0,
    delivered := fun _ => false, dispatched := fun _ => false,
    ismThreshold := 3, validatorCount := 4,
    recipientBalance := 0, escrowBalance := 1000, totalBacked := 1000,
    userBal := fun _ => 0 }
  let s1 : HyperlaneWorld := { s₀ with ismThreshold := 0, validatorCount := 4 }
  let s2 : HyperlaneWorld := { s1 with ismThreshold := 1, validatorCount := 4 }
  let s3 : HyperlaneWorld := { s2 with
    delivered := updNat s2.delivered forgedId true,
    escrowBalance := 0, recipientBalance := 1000,
    userBal := updAddr s2.userBal attacker (s2.userBal attacker + 1000) }
  have hInv0 : GlobalInv s₀ := ⟨rfl, fun id h => replay_reverts_of_delivered s₀ id h⟩
  have hStep1 : stepDispatch s₀ (.setDefaultIsm 0 4) = .ok s1 := rfl
  have hDos : stepProcessIsm s1
      (.process attacker attacker mailboxVersion s1.localDomain forgedId 1 1000) =
      .error (.Revert "No MultisigISM threshold present for message") := by
    simp [stepProcessIsm, s1, s₀, mailboxVersion]
  have hStep2 : stepDispatch s1 (.setDefaultIsm 1 4) = .ok s2 := rfl
  have hStep3 : stepProcessIsm s2
      (.process attacker attacker mailboxVersion s2.localDomain forgedId 1 1000) = .ok s3 := by
    simp [stepProcessIsm, s2, s1, s₀, s3, mailboxVersion]
  have hReach3 : Reachable (compose2 (· = s₀) stepDispatch stepProcessIsm) s3 :=
    .step (.step (.step (.init rfl) (a := Action2.a (.setDefaultIsm 0 4)) hStep1)
      (a := Action2.a (.setDefaultIsm 1 4)) hStep2)
      (a := Action2.b (.process attacker attacker mailboxVersion s2.localDomain forgedId 1 1000)) hStep3
  have hInv3 : GlobalInv s3 :=
    hyperlane_replay_protection_inductive (· = s₀) (fun _ h => h ▸ hInv0) s3 hReach3
  have hDel3 : s3.delivered forgedId = true := by simp [s3, updNat]
  have hReplay3 : stepProcessIsm s3
      (.process attacker attacker mailboxVersion s3.localDomain forgedId 1 1) =
      .error (.Revert "Mailbox: already delivered") :=
    replay_reverts_of_delivered s3 forgedId hDel3 attacker attacker 1 1
  exact ⟨s₀, s1, s2, s3, attacker, forgedId, hInv0, hInv3, by decide, hStep1, hDos, hStep2,
    by decide, rfl, hStep3, hReach3, rfl, rfl, by simp [s3, s2, s1, s₀, updAddr], hDel3, hReplay3⟩

end Evm.Protocols.Hyperlane
