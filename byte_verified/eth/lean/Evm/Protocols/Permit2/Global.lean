/-
  Evm/Protocols/Permit2/Global.lean — Formal Model & Verification of Uniswap Permit2 (#74)
  Verbatim Lean 4 translation of:
    - `SignatureTransfer.sol:19,22-29,51-68,130-156` (`permitTransferFrom`, `nonceBitmap`, `_useUnorderedNonce`, `sigDeadline`)
    - `AllowanceTransfer.sol:23,26-40,59-61,76-142` (`approve`, `permit`, `transferFrom`, `lockdown`, `invalidateNonces`)
    - `libraries/Allowance.sol:8,13-47` (`updateAll`, `updateAmountAndExpiration`) & `IAllowanceTransfer.sol:79-86` (`PackedAllowance`)
  Defensive verification of Replay Protection & Allowance Conservation (`compose2`, zero wrappers)
  and machine-checked counterexample for the `type(uint160).max` infinite allowance drain & expiry boundary seam.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Permit2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim Solidity Type Bounds (`IAllowanceTransfer.sol:79-86`, `AllowanceTransfer.sol:82,121`) -/
@[inline] def UINT160_MAX : Nat := (1 <<< 160) - 1
@[inline] def UINT48_MAX  : Nat := (1 <<< 48) - 1
@[inline] def UINT16_MAX  : Nat := (1 <<< 16) - 1
@[inline] def setNonceUsed (m : Nat → Bool) (n : Nat) : Nat → Bool := fun k => if k == n then true else m k

/-! ### 2. Multi-Account Permit2 World State (`SignatureTransfer.sol:19`, `AllowanceTransfer.sol:23`) -/
structure Permit2World where
  ownerBal           : Nat        -- ERC-20 balance of `owner`
  spenderBal         : Nat        -- ERC-20 balance of `spender` / recipient
  totalSupply        : Nat        -- conserved sum `ownerBal + spenderBal`
  packedAmount       : Nat        -- `PackedAllowance.amount` (`uint160`, `IAllowanceTransfer.sol:81`)
  packedExpiration   : Nat        -- `PackedAllowance.expiration` (`uint48`, `IAllowanceTransfer.sol:83`)
  packedNonce        : Nat        -- `PackedAllowance.nonce` (`uint48`, `IAllowanceTransfer.sol:85`)
  unorderedNonceUsed : Nat → Bool -- `nonceBitmap[owner][wordPos] & (1 << bitPos)` (`SignatureTransfer.sol:19,150-156`)
  blockTimestamp     : Nat        -- `block.timestamp` (`uint48`-bounded)
  token              : TokenSpec  -- underlying ERC-20 token risk profile

/-! ### 3. Raw Subsystem A: `SignatureTransfer` (`SignatureTransfer.sol:22-68,130-156`) -/
inductive SignatureTransferAction where
  | permitTransferFrom       (permittedAmount requestedAmount nonce deadline : Nat)
  | invalidateUnorderedNonce (nonce : Nat)

def stepSignatureTransfer (s : Permit2World) (act : SignatureTransferAction) : RuntimeResult Permit2World :=
  match act with
  | .permitTransferFrom permittedAmount requestedAmount nonce deadline =>
    if s.blockTimestamp > deadline then .error (.Revert "SignatureExpired")          -- SignatureTransfer.sol:60
    else if requestedAmount > permittedAmount then .error (.Revert "InvalidAmount")  -- SignatureTransfer.sol:61
    else if s.unorderedNonceUsed nonce then .error (.Revert "InvalidNonce")          -- SignatureTransfer.sol:63,150-156
    else if requestedAmount > s.ownerBal then .error .InsufficientBalance            -- SignatureTransfer.sol:67
    else
      .ok { s with
        ownerBal           := s.ownerBal - requestedAmount,
        spenderBal         := s.spenderBal + deliveredAmount s.token requestedAmount,
        unorderedNonceUsed := setNonceUsed s.unorderedNonceUsed nonce }
  | .invalidateUnorderedNonce nonce =>
    .ok { s with unorderedNonceUsed := setNonceUsed s.unorderedNonceUsed nonce }     -- SignatureTransfer.sol:130-134

/-! ### 4. Raw Subsystem B: `AllowanceTransfer` (`AllowanceTransfer.sol:26-142`, `Allowance.sol:13-42`) -/
inductive AllowanceTransferAction where
  | approve          (amount expiration : Nat)                   -- AllowanceTransfer.sol:26-30
  | permit           (amount expiration nonce sigDeadline : Nat) -- AllowanceTransfer.sol:33-40,131-142
  | transferFrom     (amount : Nat)                              -- AllowanceTransfer.sol:59-61,76-94
  | lockdown                                                     -- AllowanceTransfer.sol:97-110
  | invalidateNonces (newNonce : Nat)                            -- AllowanceTransfer.sol:113-126
  | advanceTime      (dt : Nat)                                  -- block timestamp progression

def stepAllowanceTransfer (s : Permit2World) (act : AllowanceTransferAction) : RuntimeResult Permit2World :=
  match act with
  | .approve amount expiration =>
    if amount > UINT160_MAX || expiration > UINT48_MAX then .error (.Revert "TypeOverflow")
    else
      let storedExp := if expiration == 0 then s.blockTimestamp else expiration      -- Allowance.sol:40
      .ok { s with packedAmount := amount, packedExpiration := storedExp }
  | .permit amount expiration nonce sigDeadline =>
    if amount > UINT160_MAX || expiration > UINT48_MAX || nonce > UINT48_MAX then .error (.Revert "TypeOverflow")
    else if s.blockTimestamp > sigDeadline then .error (.Revert "SignatureExpired")  -- AllowanceTransfer.sol:34
    else if s.packedNonce != nonce then .error (.Revert "InvalidNonce")              -- AllowanceTransfer.sol:138
    else
      let storedNonce := (nonce + 1) % (UINT48_MAX + 1)                              -- Allowance.sol:21 (unchecked)
      let storedExp   := if expiration == 0 then s.blockTimestamp else expiration    -- Allowance.sol:24
      .ok { s with packedAmount := amount, packedExpiration := storedExp, packedNonce := storedNonce }
  | .transferFrom amount =>
    if amount > UINT160_MAX then .error (.Revert "TypeOverflow")
    else if s.blockTimestamp > s.packedExpiration then .error (.Revert "AllowanceExpired") -- AllowanceTransfer.sol:79
    else if s.packedAmount != UINT160_MAX && amount > s.packedAmount then
      .error (.Revert "InsufficientAllowance")                                       -- AllowanceTransfer.sol:82-84
    else if amount > s.ownerBal then .error .InsufficientBalance                     -- AllowanceTransfer.sol:93
    else
      -- AllowanceTransfer.sol:82-90: type(uint160).max sentinel does NOT decrement!
      let nextAmount := if s.packedAmount == UINT160_MAX then UINT160_MAX else s.packedAmount - amount
      .ok { s with
        ownerBal     := s.ownerBal - amount,
        spenderBal   := s.spenderBal + deliveredAmount s.token amount,
        packedAmount := nextAmount }
  | .lockdown => .ok { s with packedAmount := 0 }                                    -- AllowanceTransfer.sol:106
  | .invalidateNonces newNonce =>
    if newNonce > UINT48_MAX then .error (.Revert "TypeOverflow")
    else if newNonce ≤ s.packedNonce then .error (.Revert "InvalidNonce")            -- AllowanceTransfer.sol:116
    else if newNonce - s.packedNonce > UINT16_MAX then .error (.Revert "ExcessiveInvalidation") -- AllowanceTransfer.sol:121
    else .ok { s with packedNonce := newNonce }                                      -- AllowanceTransfer.sol:124
  | .advanceTime dt =>
    if s.blockTimestamp + dt > UINT48_MAX then .error (.Revert "TimestampOverflow")
    else .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-! ### 5. Replay Protection & Allowance Conservation (`compose2_inductive_invariant`) -/
def GlobalInv (s : Permit2World) : Prop :=
  isSafeErc20 s.token ∧ s.ownerBal + s.spenderBal = s.totalSupply ∧
  s.packedAmount ≤ UINT160_MAX ∧ s.packedExpiration ≤ UINT48_MAX ∧
  s.packedNonce ≤ UINT48_MAX ∧ s.blockTimestamp ≤ UINT48_MAX

private theorem stepSig_preserves (s : Permit2World) (a : SignatureTransferAction) (s' : Permit2World)
    (hInv : GlobalInv s) (hStep : stepSignatureTransfer s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hCons, hAmt, hExp, hNonce, hTs⟩
  cases a with
  | permitTransferFrom _ req _ _ =>
    simp only [stepSignatureTransfer] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_, hAmt, hExp, hNonce, hTs⟩
    dsimp only; rw [safeErc20_exact_delivery s.token req hSafe]; omega
  | invalidateUnorderedNonce _ =>
    simp only [stepSignatureTransfer] at hStep
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, hCons, hAmt, hExp, hNonce, hTs⟩

private theorem stepAllow_preserves (s : Permit2World) (a : AllowanceTransferAction) (s' : Permit2World)
    (hInv : GlobalInv s) (hStep : stepAllowanceTransfer s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hCons, hAmt, hExp, hNonce, hTs⟩
  cases a with
  | approve amount expiration =>
    simp only [stepAllowanceTransfer] at hStep; split at hStep; · contradiction
    rename_i hBnd; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
    refine ⟨hSafe, hCons, by dsimp only; omega, ?_, hNonce, hTs⟩
    dsimp only; split <;> omega
  | permit amount expiration nonce _ =>
    simp only [stepAllowanceTransfer] at hStep; split at hStep; · contradiction
    rename_i hBnd; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
    refine ⟨hSafe, hCons, by dsimp only; omega, by dsimp only; split <;> omega, ?_, hTs⟩
    dsimp only; have := Nat.mod_lt (nonce + 1) (by unfold UINT48_MAX; omega : 0 < UINT48_MAX + 1); omega
  | transferFrom amount =>
    simp only [stepAllowanceTransfer] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_, by dsimp only; split <;> omega, hExp, hNonce, hTs⟩
    dsimp only; rw [safeErc20_exact_delivery s.token amount hSafe]; omega
  | lockdown =>
    simp only [stepAllowanceTransfer] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hCons, Nat.zero_le _, hExp, hNonce, hTs⟩
  | invalidateNonces _ =>
    simp only [stepAllowanceTransfer] at hStep; split at hStep; · contradiction
    rename_i hBnd; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, hCons, hAmt, hExp, by dsimp only; omega, hTs⟩
  | advanceTime _ =>
    simp only [stepAllowanceTransfer] at hStep; split at hStep; · contradiction
    rename_i hBnd; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hCons, hAmt, hExp, hNonce, by dsimp only; omega⟩

/-- **Theorem 1a (Permit2 Inductive Conservation & Bounds — Wrapper-Free `compose2`)**:
    Under arbitrary interleaving of `stepSignatureTransfer` and `stepAllowanceTransfer` with
    `isSafeErc20` tokens, token balances are conserved and `PackedAllowance` fields stay in bounds. -/
theorem permit2_replay_and_allowance_inductive
    (init : Permit2World → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepSignatureTransfer stepAllowanceTransfer) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepSignatureTransfer stepAllowanceTransfer hInit
    stepSig_preserves stepAllow_preserves

/-- **Theorem 1b (Unordered Nonce Replay Protection — `SignatureTransfer.sol:63,150-156`)**:
    A spent unordered nonce (`unorderedNonceUsed nonce = true`) unconditionally reverts with
    `InvalidNonce` when deadline & requested amount are valid. -/
theorem permit2_spent_nonce_reverts (s : Permit2World) (permitted req nonce deadline : Nat)
    (hUsed : s.unorderedNonceUsed nonce = true)
    (hDl : s.blockTimestamp ≤ deadline) (hAmt : req ≤ permitted) :
    stepSignatureTransfer s (.permitTransferFrom permitted req nonce deadline) =
      .error (.Revert "InvalidNonce") := by
  simp only [stepSignatureTransfer]
  have h1 : ¬(s.blockTimestamp > deadline) := by omega
  have h2 : ¬(req > permitted) := by omega
  simp [h1, h2, hUsed]

/-- **Theorem 1c (Allowance Conservation — `AllowanceTransfer.sol:79-93`)**:
    `AllowanceTransfer.transferFrom` never pulls more than `packedAmount`, requires
    `blockTimestamp ≤ packedExpiration`, and strictly decrements any finite allowance. -/
theorem permit2_allowance_transfer_bounded (s s' : Permit2World) (amt : Nat)
    (hInv : GlobalInv s) (hStep : stepAllowanceTransfer s (.transferFrom amt) = .ok s') :
    amt ≤ s.packedAmount ∧ s.blockTimestamp ≤ s.packedExpiration ∧
    (s.packedAmount < UINT160_MAX → s'.packedAmount = s.packedAmount - amt) := by
  rcases hInv with ⟨_, _, hPacked, _, _, _⟩
  simp only [stepAllowanceTransfer] at hStep
  split at hStep; · contradiction
  rename_i hMax
  split at hStep; · contradiction
  rename_i hExp
  split at hStep; · contradiction
  rename_i hAllow
  split at hStep; · contradiction
  injection hStep with hEq; subst hEq
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hAllow
  refine ⟨?_, by omega, fun hFin => by
    dsimp only; have hNe : (s.packedAmount == UINT160_MAX) = false := beq_false_of_ne (by omega); simp [hNe]⟩
  by_cases hInf : s.packedAmount = UINT160_MAX
  · omega
  · have := hAllow hInf; omega

/-! ### 6. Machine-Checked Real Seam / Counterexample: `type(uint160).max` Infinite Drain & Expiry Boundary -/
/-- **Theorem 2 (Counterexample Seam — `type(uint160).max` Non-Decrementing Drain & `expiration == 0` Boundary)**:
    1. Owner calls `approve(type(uint160).max, 0)` (`Allowance.sol:40`), setting `packedExpiration = blockTimestamp`
       and `packedAmount = UINT160_MAX`.
    2. At the exact boundary `blockTimestamp == packedExpiration`, `block.timestamp > allowed.expiration`
       (`AllowanceTransfer.sol:79`) is false, so `transferFrom` succeeds.
    3. Because `packedAmount == UINT160_MAX` skips decrement (`AllowanceTransfer.sol:82`), a compromised
       spender/router executes repeated `transferFrom` calls (600 then 400) to drain the entire 1000-token
       owner balance while `packedAmount` stays `UINT160_MAX` — until `advanceTime 1` triggers `AllowanceExpired`. -/
theorem counterexample_permit2_max_allowance_drain_seam :
    ∃ (s₀ s1 s2 s3 s4 : Permit2World),
      GlobalInv s₀ ∧ GlobalInv s3 ∧
      stepAllowanceTransfer s₀ (.approve UINT160_MAX 0) = .ok s1 ∧
      s1.packedExpiration = s1.blockTimestamp ∧
      stepAllowanceTransfer s1 (.transferFrom 600) = .ok s2 ∧
      s2.packedAmount = UINT160_MAX ∧
      stepAllowanceTransfer s2 (.transferFrom 400) = .ok s3 ∧
      s3.ownerBal = 0 ∧ s3.spenderBal = 1000 ∧ s3.packedAmount = UINT160_MAX ∧
      Reachable (compose2 (· = s₀) stepSignatureTransfer stepAllowanceTransfer) s3 ∧
      stepAllowanceTransfer s3 (.advanceTime 1) = .ok s4 ∧
      stepAllowanceTransfer s4 (.transferFrom 1) = .error (.Revert "AllowanceExpired") := by
  let s₀ : Permit2World := {
    ownerBal := 1000, spenderBal := 0, totalSupply := 1000,
    packedAmount := 0, packedExpiration := 0, packedNonce := 0,
    unorderedNonceUsed := fun _ => false, blockTimestamp := 100, token := specWeth }
  let s1 : Permit2World := { s₀ with packedAmount := UINT160_MAX, packedExpiration := 100 }
  let s2 : Permit2World := { s1 with ownerBal := 400, spenderBal := 600 }
  let s3 : Permit2World := { s2 with ownerBal := 0, spenderBal := 1000 }
  let s4 : Permit2World := { s3 with blockTimestamp := 101 }
  have hInv0 : GlobalInv s₀ :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp only [s₀]; unfold UINT48_MAX; omega⟩
  have h1 : stepAllowanceTransfer s₀ (.approve UINT160_MAX 0) = .ok s1 := by
    simp [stepAllowanceTransfer, s₀, s1, UINT160_MAX, UINT48_MAX]
  have h2 : stepAllowanceTransfer s1 (.transferFrom 600) = .ok s2 := by
    simp [stepAllowanceTransfer, s1, s2, s₀, deliveredAmount, specWeth, UINT160_MAX]
  have h3 : stepAllowanceTransfer s2 (.transferFrom 400) = .ok s3 := by
    simp [stepAllowanceTransfer, s2, s3, s1, s₀, deliveredAmount, specWeth, UINT160_MAX]
  have h4 : stepAllowanceTransfer s3 (.advanceTime 1) = .ok s4 := by
    simp [stepAllowanceTransfer, s3, s4, s2, s1, s₀, UINT48_MAX]
  have hExpRev : stepAllowanceTransfer s4 (.transferFrom 1) = .error (.Revert "AllowanceExpired") := by
    simp [stepAllowanceTransfer, s4, s3, s2, s1, UINT160_MAX]
  have hR3 : Reachable (compose2 (· = s₀) stepSignatureTransfer stepAllowanceTransfer) s3 :=
    .step (.step (.step (.init rfl) (a := Action2.b (.approve UINT160_MAX 0)) h1)
      (a := Action2.b (.transferFrom 600)) h2)
      (a := Action2.b (.transferFrom 400)) h3
  exact ⟨s₀, s1, s2, s3, s4, hInv0,
    permit2_replay_and_allowance_inductive (· = s₀) (fun _ h => h ▸ hInv0) s3 hR3,
    h1, rfl, h2, rfl, h3, rfl, rfl, rfl, hR3, h4, hExpRev⟩

end Evm.Protocols.Permit2
