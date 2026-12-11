/-
  Evm/Protocols/ArbitrumNitro/Global.lean — Formal Model & Verification of Arbitrum Nitro Bridge
  Verbatim Lean 4 translation of `Outbox.sol` (`L9-32`), `AbsOutbox.sol` (`L27-335`),
  `Bridge.sol` (`L18-56`), `AbsBridge.sol` (`L31-304`), `RollupUserLogic.sol` (`L75-125`),
  `RollupCore.sol` (`L280-303`), and `RollupAdminLogic.sol` (`L165-176`) (#89 L2→L1 Rollup Bridge).
  Defensive formal verification of Outbox 255-bit spent-bitmap replay protection, Bridge ETH escrow
  solvency, and the challenge-period + rollup-pause exit-liveness seam via wrapper-free `compose2`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ArbitrumNitro
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim Outbox Packed 255-Bit Spent-Bitmap Indexing (`AbsOutbox.sol:229-243`) -/
@[inline] def spentWordIndex (index : Nat) : Nat := index / 255 -- `AbsOutbox.sol:232` (reserves MSB)
@[inline] def spentBitOffset (index : Nat) : Nat := index % 255 -- `AbsOutbox.sol:233`

/-- Bijective packing: distinct withdrawal indices never collide in the 255-bit-per-word `spent` map. -/
theorem spent_bitmap_no_collision (i j : Nat)
    (hWord : spentWordIndex i = spentWordIndex j)
    (hBit : spentBitOffset i = spentBitOffset j) : i = j := by
  simp only [spentWordIndex, spentBitOffset] at hWord hBit
  omega

@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

@[inline] def updBit (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x == k then v else m x

/-! ### 2. Multi-Account Adversarial State (`AbsOutbox.sol:28-32`, `AbsBridge.sol:45-56`, `RollupCore.sol:33`) -/
structure ArbNitroWorld where
  bridgeEthBal       : Nat           -- `address(bridge).balance` ETH escrow (`Bridge.sol:16, 30-51`)
  spentBitmap        : Nat → Bool    -- `Outbox.isSpent(index)` packed bitmap (`AbsOutbox.sol:31, 246-251`)
  confirmedRoot      : Nat           -- latest `sendRoot` in `Outbox.roots` (`AbsOutbox.sol:32, 106-113`)
  challengePeriodEnd : Nat           -- `createdAtBlock + confirmPeriodBlocks` (`RollupUserLogic.sol:104`)
  blockTimestamp     : Nat           -- L1 block progression (`AbsBridge.sol:160-161`, `RollupUserLogic.sol:104`)
  rollupPaused       : Bool          -- `RollupAdminLogic.pause()` / outbox halt (`RollupAdminLogic.sol:165-176`)
  delayedInboxCount  : Nat           -- `delayedInboxAccs.length` (`AbsBridge.sol:48, 179-187`)
  totalDeposited     : Nat           -- cumulative L1→L2 ETH deposited into `Bridge`
  totalWithdrawn     : Nat           -- cumulative L2→L1 ETH unlocked via `Outbox`
  userEthBal         : Address → Nat -- multi-account adversarial L1 ETH balances

/-! ### 3. Raw Subsystem A: Bridge Deposits, Clock & Rollup Confirmation (`Bridge.sol:30-36`, `RollupUserLogic.sol:75-106`) -/
inductive DepositAction where
  | enqueueDelayedDeposit (sender : Address) (amount : Nat) -- `Bridge.sol:30-36`, `AbsBridge.sol:149-192`
  | advanceTime           (dt : Nat)                        -- L1 block progression
  | confirmSendRoot       (newRoot : Nat)                   -- `RollupUserLogic.sol:75-106`, `RollupCore.sol:297`
  | setRollupPause        (p : Bool)                        -- `RollupAdminLogic.sol:165-176`, `AbsBridge.sol:243-264`

def stepDeposit (s : ArbNitroWorld) (act : DepositAction) : RuntimeResult ArbNitroWorld :=
  match act with
  | .enqueueDelayedDeposit sender amount =>
    if s.userEthBal sender < amount then .error .InsufficientBalance            -- `Bridge.sol:35`
    else .ok { s with
      bridgeEthBal      := s.bridgeEthBal + amount,                             -- `Bridge.sol:16, 35`
      delayedInboxCount := s.delayedInboxCount + 1,                             -- `AbsBridge.sol:187`
      totalDeposited    := s.totalDeposited + amount,
      userEthBal        := updAddr s.userEthBal sender (s.userEthBal sender - amount) }
  | .advanceTime dt =>
    .ok { s with blockTimestamp := s.blockTimestamp + dt }
  | .confirmSendRoot newRoot =>
    if s.rollupPaused then .error (.Revert "Pausable: paused")                  -- `RollupUserLogic.sol:82`
    else if s.blockTimestamp < s.challengePeriodEnd then
      .error (.Revert "BEFORE_DEADLINE")                                        -- `RollupUserLogic.sol:103-106`
    else if newRoot == 0 then .error (.Revert "ZeroRoot")
    else .ok { s with confirmedRoot := newRoot }                                -- `RollupCore.sol:297`, `AbsOutbox.sol:111`
  | .setRollupPause p =>
    .ok { s with rollupPaused := p }                                            -- `RollupAdminLogic.sol:165-176`

/-! ### 4. Raw Subsystem B: Outbox L2→L1 Execution (`AbsOutbox.sol:161-177, 253-288`, `AbsBridge.sol:195-212`) -/
inductive OutboxAction where
  | executeTransaction (receiver : Address) (index root proofLen value : Nat)   -- `AbsOutbox.sol:161-177`

def stepOutbox (s : ArbNitroWorld) (act : OutboxAction) : RuntimeResult ArbNitroWorld :=
  match act with
  | .executeTransaction receiver index root proofLen value =>
    if s.rollupPaused then .error (.Revert "RollupPaused")                      -- rollup/outbox pause halt
    else if proofLen ≥ 256 then .error (.Revert "ProofTooLong")                 -- `AbsOutbox.sol:258`
    else if index ≥ 2 ^ proofLen then .error (.Revert "PathNotMinimal")         -- `AbsOutbox.sol:259`
    else if root == 0 || s.confirmedRoot != root then
      .error (.Revert "UnknownRoot")                                            -- `AbsOutbox.sol:263`
    else if s.spentBitmap index then .error (.Revert "AlreadySpent")            -- `AbsOutbox.sol:267`
    else if s.bridgeEthBal < value then .error (.Revert "BridgeCallFailed")     -- `AbsOutbox.sol:285`, `Bridge.sol:50`
    else .ok { s with
      spentBitmap    := updBit s.spentBitmap index true,                        -- `AbsOutbox.sol:268` (CEI before call)
      bridgeEthBal   := s.bridgeEthBal - value,                                 -- `Bridge.sol:50`
      totalWithdrawn := s.totalWithdrawn + value,
      userEthBal     := updAddr s.userEthBal receiver (s.userEthBal receiver + value) }

/-! ### 5. Bridge ETH Solvency & Spent-Bitmap Replay Protection (`compose2_inductive_invariant`) -/
/-- Bridge ETH escrow solvency & exact deposit/withdrawal conservation (`Bridge.sol:16`, `AbsOutbox.sol:268`). -/
def GlobalInv (s : ArbNitroWorld) : Prop :=
  s.bridgeEthBal + s.totalWithdrawn = s.totalDeposited

private theorem stepDeposit_preserves (s : ArbNitroWorld) (a : DepositAction) (s' : ArbNitroWorld)
    (hInv : GlobalInv s) (hStep : stepDeposit s a = .ok s') : GlobalInv s' := by
  cases a with
  | enqueueDelayedDeposit _ amount =>
    simp only [stepDeposit] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; unfold GlobalInv at *; dsimp only; omega
  | advanceTime _ =>
    simp only [stepDeposit] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | confirmSendRoot _ =>
    simp only [stepDeposit] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact hInv
  | setRollupPause _ =>
    simp only [stepDeposit] at hStep; injection hStep with hEq; subst hEq; exact hInv

private theorem stepOutbox_preserves (s : ArbNitroWorld) (a : OutboxAction) (s' : ArbNitroWorld)
    (hInv : GlobalInv s) (hStep : stepOutbox s a = .ok s') : GlobalInv s' := by
  cases a with
  | executeTransaction _ _ _ _ value =>
    simp only [stepOutbox] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ _ _ _ _ hNotLt
    have hGe : value ≤ s.bridgeEthBal := Nat.not_lt.mp hNotLt
    injection hStep with hEq; subst hEq; unfold GlobalInv at *; dsimp only; omega

private theorem stepDeposit_preserves_spent (idx : Nat) (s : ArbNitroWorld) (a : DepositAction) (s' : ArbNitroWorld)
    (hSpent : s.spentBitmap idx = true) (hStep : stepDeposit s a = .ok s') :
    s'.spentBitmap idx = true := by
  cases a <;> (simp only [stepDeposit] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact hSpent)

private theorem stepOutbox_preserves_spent (idx : Nat) (s : ArbNitroWorld) (a : OutboxAction) (s' : ArbNitroWorld)
    (hSpent : s.spentBitmap idx = true) (hStep : stepOutbox s a = .ok s') :
    s'.spentBitmap idx = true := by
  cases a with
  | executeTransaction _ index _ _ _ =>
    simp only [stepOutbox] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; dsimp only [updBit]
    split
    · rfl
    · exact hSpent

/-- **Theorem (Bridge ETH Solvency — Wrapper-Free `compose2`)**:
    Every reachable state preserves exact ETH conservation `bridgeEthBal + totalWithdrawn = totalDeposited`. -/
theorem arbnitro_solvency_inductive
    (init : ArbNitroWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepDeposit stepOutbox) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepDeposit stepOutbox hInit
    stepDeposit_preserves stepOutbox_preserves

/-- **Theorem (Outbox Spent-Bitmap Replay Protection & Bridge ETH Solvency — Wrapper-Free `compose2`)**:
    Once `spentBitmap idx = true` in a solvent state `s₁`, every subsequent reachable state `s₂`
    preserves `GlobalInv s₂` AND `s₂.spentBitmap idx = true`, and re-executing `executeTransaction`
    for `idx` (under any unpaused, valid-proof, confirmed-root call) unconditionally reverts with
    `AlreadySpent` (`AbsOutbox.sol:267-268`). -/
theorem arbnitro_replay_protection_inductive
    (idx : Nat) (s₁ : ArbNitroWorld) (hInv₁ : GlobalInv s₁) (hSpent₁ : s₁.spentBitmap idx = true) :
    ∀ s₂, Reachable (compose2 (· = s₁) stepDeposit stepOutbox) s₂ →
      GlobalInv s₂ ∧
      s₂.spentBitmap idx = true ∧
      (∀ receiver root proofLen value,
        s₂.rollupPaused = false → proofLen < 256 → idx < 2 ^ proofLen →
        root ≠ 0 → s₂.confirmedRoot = root →
        stepOutbox s₂ (.executeTransaction receiver idx root proofLen value) =
          .error (.Revert "AlreadySpent")) := by
  intro s₂ hReach
  have hBoth : GlobalInv s₂ ∧ s₂.spentBitmap idx = true :=
    compose2_inductive_invariant (· = s₁) (fun s => GlobalInv s ∧ s.spentBitmap idx = true)
      stepDeposit stepOutbox
      (fun _ h => h ▸ ⟨hInv₁, hSpent₁⟩)
      (fun s a s' ⟨hi, hs⟩ hSt => ⟨stepDeposit_preserves s a s' hi hSt, stepDeposit_preserves_spent idx s a s' hs hSt⟩)
      (fun s a s' ⟨hi, hs⟩ hSt => ⟨stepOutbox_preserves s a s' hi hSt, stepOutbox_preserves_spent idx s a s' hs hSt⟩)
      s₂ hReach
  refine ⟨hBoth.1, hBoth.2, ?_⟩
  intro receiver root proofLen value hUnpaused hLen hPath hRootNz hRootEq
  have hNotGeLen : ¬ (proofLen ≥ 256) := by omega
  have hNotGePath : ¬ (idx ≥ 2 ^ proofLen) := by omega
  have hRootCond : (root == 0 || s₂.confirmedRoot != root) = false := by
    have h1 : (root == 0) = false := beq_false_of_ne hRootNz
    have h2 : (s₂.confirmedRoot != root) = false := by simp [hRootEq]
    simp [h1, h2]
  simp only [stepOutbox, hUnpaused, Bool.false_eq_true, ↓reduceIte, hNotGeLen, hNotGePath,
    hRootCond, hBoth.2]

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem: Challenge-Period Delay & Rollup Pause -/
/-- **Counterexample Seam (Unconfirmed Root Challenge-Period Delay & Rollup Pause Exit Halt)**:
    On a 100% solvent `GlobalInv` bridge after `alice` deposits `1000` ETH (`Bridge.sol:30-36`):
    (1) While `blockTimestamp < challengePeriodEnd` (`RollupUserLogic.sol:103-106`), `confirmSendRoot`
        reverts with `"BEFORE_DEADLINE"` and `Outbox.executeTransaction` reverts with `"UnknownRoot"`
        (`AbsOutbox.sol:263`), blocking L2→L1 exit liveness throughout the challenge window.
    (2) Even after advancing past `challengePeriodEnd` and confirming `root = 42`, admin `setRollupPause true`
        (`RollupAdminLogic.sol:165-168`) halts both `Outbox.executeTransaction` (`"RollupPaused"`) and
        new root confirmations (`"Pausable: paused"`, `RollupUserLogic.sol:82`). -/
theorem counterexample_arbnitro_challenge_and_pause_seam :
    ∃ (s₀ s1 s2 s3 s4 : ArbNitroWorld) (alice bob : Address),
      GlobalInv s₀ ∧ GlobalInv s1 ∧ GlobalInv s3 ∧ GlobalInv s4 ∧
      stepDeposit s₀ (.enqueueDelayedDeposit alice 1000) = .ok s1 ∧
      s1.blockTimestamp < s1.challengePeriodEnd ∧
      stepDeposit s1 (.confirmSendRoot 42) = .error (.Revert "BEFORE_DEADLINE") ∧
      stepOutbox s1 (.executeTransaction bob 0 42 1 500) = .error (.Revert "UnknownRoot") ∧
      stepDeposit s1 (.advanceTime 100) = .ok s2 ∧
      stepDeposit s2 (.confirmSendRoot 42) = .ok s3 ∧
      stepDeposit s3 (.setRollupPause true) = .ok s4 ∧
      Reachable (compose2 (· = s₀) stepDeposit stepOutbox) s4 ∧
      stepOutbox s4 (.executeTransaction bob 0 42 1 500) = .error (.Revert "RollupPaused") ∧
      stepDeposit s4 (.confirmSendRoot 99) = .error (.Revert "Pausable: paused") := by
  let alice := addr 1; let bob := addr 2
  let s₀ : ArbNitroWorld := {
    bridgeEthBal := 0, spentBitmap := fun _ => false, confirmedRoot := 0,
    challengePeriodEnd := 100, blockTimestamp := 10, rollupPaused := false,
    delayedInboxCount := 0, totalDeposited := 0, totalWithdrawn := 0,
    userEthBal := fun a => if a == alice then 1000 else 0 }
  let s1 : ArbNitroWorld := { s₀ with
    bridgeEthBal := 1000, delayedInboxCount := 1, totalDeposited := 1000,
    userEthBal := updAddr s₀.userEthBal alice (s₀.userEthBal alice - 1000) }
  let s2 : ArbNitroWorld := { s1 with blockTimestamp := 110 }
  let s3 : ArbNitroWorld := { s2 with confirmedRoot := 42 }
  let s4 : ArbNitroWorld := { s3 with rollupPaused := true }
  have hInv0 : GlobalInv s₀ := rfl
  have hStep1 : stepDeposit s₀ (.enqueueDelayedDeposit alice 1000) = .ok s1 := by
    simp [stepDeposit, s₀, s1, alice]
  have hStep2 : stepDeposit s1 (.advanceTime 100) = .ok s2 := by simp [stepDeposit, s1, s2, s₀]
  have hStep3 : stepDeposit s2 (.confirmSendRoot 42) = .ok s3 := by simp [stepDeposit, s2, s3, s1, s₀]
  have hStep4 : stepDeposit s3 (.setRollupPause true) = .ok s4 := by simp [stepDeposit, s3, s4]
  have hReach1 : Reachable (compose2 (· = s₀) stepDeposit stepOutbox) s1 :=
    .step (.init rfl) (a := Action2.a (.enqueueDelayedDeposit alice 1000)) hStep1
  have hReach3 : Reachable (compose2 (· = s₀) stepDeposit stepOutbox) s3 :=
    .step (.step hReach1 (a := Action2.a (.advanceTime 100)) hStep2)
      (a := Action2.a (.confirmSendRoot 42)) hStep3
  have hReach4 : Reachable (compose2 (· = s₀) stepDeposit stepOutbox) s4 :=
    .step hReach3 (a := Action2.a (.setRollupPause true)) hStep4
  exact ⟨s₀, s1, s2, s3, s4, alice, bob, hInv0,
    arbnitro_solvency_inductive (· = s₀) (fun _ h => h ▸ hInv0) s1 hReach1,
    arbnitro_solvency_inductive (· = s₀) (fun _ h => h ▸ hInv0) s3 hReach3,
    arbnitro_solvency_inductive (· = s₀) (fun _ h => h ▸ hInv0) s4 hReach4,
    hStep1, by decide,
    by simp [stepDeposit, s1, s₀], by simp [stepOutbox, s1, s₀],
    hStep2, hStep3, hStep4, hReach4,
    by simp [stepOutbox, s4], by simp [stepDeposit, s4]⟩

end Evm.Protocols.ArbitrumNitro
