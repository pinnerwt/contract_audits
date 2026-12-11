/-
  Evm/Protocols/LayerZeroV2/Global.lean — Formal Model & Verification of LayerZero V2
  Verbatim Lean 4 translation of `EndpointV2.sol` (`L83-352`), `MessagingChannel.sol` (`L10-151`),
  `ReceiveUln302.sol` (`L33-66`), `ReceiveUlnBase.sol` (`L43-124`), and `UlnBase.sol` (`L32, 146-185`)
  (DefiLlama #64 EVM protocol — omnichain messaging).
  Defensive formal verification of nonce replay protection, payload clearance, escrow conservation,
  and the OApp single-DVN threshold misconfiguration seam via wrapper-free
  `compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.LayerZeroV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim Constants & Helpers (`UlnBase.sol:32, 146-148`, `MessagingChannel.sol:134-142`) -/
def maxDvnCount : Nat := 127 -- `UlnBase.MAX_COUNT = (type(uint8).max - 1) / 2` (`UlnBase.sol:32`)

/-- Multi-DVN quorum predicate (`≥ 2` independent DVNs; NOT enforced by `UlnBase._assertAtLeastOneDVN`). -/
@[inline] def hasMultiDvnQuorum (requiredDvnCount : Nat) : Bool :=
  requiredDvnCount ≥ 2

@[inline] def updNat (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x == k then v else m x

@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- Verbatim gapless verified-nonce check `for (i = lo + 1; i <= hi; ++i)` (`MessagingChannel.sol:137-139`). -/
def gaplessVerified (pv : Nat → Bool) (lo hi : Nat) : Bool :=
  match hi with
  | 0 => true
  | k + 1 => if k + 1 ≤ lo then true else pv (k + 1) && gaplessVerified pv lo k

/-! ### 2. Multi-Account Adversarial State (`MessagingChannel.sol:16-20`, `ReceiveUlnBase.sol:18-19`) -/
structure LzV2World where
  outboundNonce     : Nat           -- `outboundNonce[sender][dstEid][receiver]` (`MessagingChannel.sol:20`)
  lazyInboundNonce  : Nat           -- `lazyInboundNonce[receiver][srcEid][sender]` (`MessagingChannel.sol:17`)
  payloadVerified   : Nat → Bool    -- `inboundPayloadHash[...][n] != EMPTY_PAYLOAD_HASH` (`MessagingChannel.sol:19, 73`)
  payloadExecuted   : Nat → Bool    -- tracks nonces cleared via `lzReceive` / `clear` (`MessagingChannel.sol:150`)
  sentNonce         : Nat → Bool    -- origin-dispatched nonces (`EndpointV2.sol:116-143`)
  requiredDvnCount  : Nat           -- `UlnConfig.requiredDVNCount` (`UlnBase.sol:11`)
  confirmedDvnCount : Nat           -- distinct DVN verifications in `hashLookup` (`ReceiveUlnBase.sol:18-19, 44`)
  oappEscrowBal     : Nat           -- OApp / OFT bridge escrow balance backing `lzReceive`
  recipientBal      : Nat           -- cumulative released escrow balance
  totalBacked       : Nat           -- conservation anchor (`oappEscrowBal + recipientBal`)
  userBal           : Address → Nat -- multi-account adversarial external balances

/-! ### 3. Raw Subsystem A: Outbound `send`, ULN Config, DVN `verify` & `EndpointV2.verify` -/
inductive SendVerifyAction where
  | send            (sender : Address)               -- `EndpointV2.send` (`EndpointV2.sol:83-144`)
  | fundEscrow      (depositor : Address) (amt : Nat) -- OApp escrow lock
  | setUlnConfig    (newRequiredDvnCount : Nat)      -- `ReceiveUln302.setConfig` (`ReceiveUln302.sol:33-43`)
  | dvnVerify                                        -- `ReceiveUln302.verify` (`ReceiveUln302.sol:64-66`)
  | commitAndVerify (nonce : Nat)                    -- `ReceiveUln302.commitVerification` + `EndpointV2.verify`

def stepSendVerify (s : LzV2World) (act : SendVerifyAction) : RuntimeResult LzV2World :=
  match act with
  | .send _ =>
    let nextNonce := s.outboundNonce + 1
    .ok { s with
      outboundNonce := nextNonce,                                   -- MessagingChannel.sol:30
      sentNonce     := updNat s.sentNonce nextNonce true }
  | .fundEscrow depositor amt =>
    if amt == 0 then .error (.Revert "LZ: zero escrow")
    else if s.userBal depositor < amt then .error .InsufficientBalance
    else .ok { s with
      oappEscrowBal := s.oappEscrowBal + amt,
      totalBacked   := s.totalBacked + amt,
      userBal       := updAddr s.userBal depositor (s.userBal depositor - amt) }
  | .setUlnConfig newRequiredDvnCount =>
    if newRequiredDvnCount == 0 then .error (.Revert "LZ_ULN_AtLeastOneDVN") -- UlnBase.sol:147
    else if newRequiredDvnCount > maxDvnCount then .error (.Revert "LZ_ULN_InvalidRequiredDVNCount") -- UlnBase.sol:159
    else .ok { s with requiredDvnCount := newRequiredDvnCount } -- UlnBase.sol:184 (no multi-DVN check)
  | .dvnVerify =>
    .ok { s with confirmedDvnCount := s.confirmedDvnCount + 1 } -- ReceiveUlnBase.sol:44
  | .commitAndVerify nonce =>
    if s.requiredDvnCount == 0 then .error (.Revert "LZ_ULN_AtLeastOneDVN") -- UlnBase.sol:117, 147
    else if s.confirmedDvnCount < s.requiredDvnCount then .error (.Revert "LZ_ULN_Verifying") -- ReceiveUlnBase.sol:60-61
    else if nonce == 0 then .error (.Revert "LZ_InvalidNonce") -- MessagingChannel.sol:49
    else if !(nonce > s.lazyInboundNonce || s.payloadVerified nonce) then
      .error (.Revert "LZ_PathNotVerifiable") -- EndpointV2.sol:156, 349-352
    else .ok { s with
      payloadVerified   := updNat s.payloadVerified nonce true, -- MessagingChannel.sol:45
      confirmedDvnCount := 0 }                                  -- ReceiveUlnBase.sol:66-68

/-! ### 4. Raw Subsystem B: Inbound `lzReceive` & `clear` (`EndpointV2.sol:172-217`, `MessagingChannel.sol:126-151`) -/
inductive ReceiveAction where
  | lzReceive (executor recipient : Address) (nonce payout : Nat) -- `EndpointV2.lzReceive` (`EndpointV2.sol:172-183`)
  | clear     (oapp : Address) (nonce : Nat)                      -- `EndpointV2.clear` (`EndpointV2.sol:211-217`)

def stepReceive (s : LzV2World) (act : ReceiveAction) : RuntimeResult LzV2World :=
  match act with
  | .lzReceive _ recipient nonce payout =>
    if nonce > s.lazyInboundNonce && !gaplessVerified s.payloadVerified s.lazyInboundNonce nonce then
      .error (.Revert "LZ_InvalidNonce") -- MessagingChannel.sol:138
    else if !s.payloadVerified nonce then .error (.Revert "LZ_PayloadHashNotFound") -- MessagingChannel.sol:147
    else if s.oappEscrowBal < payout then .error .InsufficientBalance -- OApp `lzReceive` escrow check
    else .ok { s with
      lazyInboundNonce := if nonce > s.lazyInboundNonce then nonce else s.lazyInboundNonce, -- MessagingChannel.sol:140
      payloadVerified  := updNat s.payloadVerified nonce false, -- MessagingChannel.sol:150 (CEI before call)
      payloadExecuted  := updNat s.payloadExecuted nonce true,
      oappEscrowBal    := s.oappEscrowBal - payout,
      recipientBal     := s.recipientBal + payout,
      userBal          := updAddr s.userBal recipient (s.userBal recipient + payout) }
  | .clear _ nonce =>
    if nonce > s.lazyInboundNonce && !gaplessVerified s.payloadVerified s.lazyInboundNonce nonce then
      .error (.Revert "LZ_InvalidNonce") -- MessagingChannel.sol:138
    else if !s.payloadVerified nonce then .error (.Revert "LZ_PayloadHashNotFound") -- MessagingChannel.sol:147
    else .ok { s with
      lazyInboundNonce := if nonce > s.lazyInboundNonce then nonce else s.lazyInboundNonce,
      payloadVerified  := updNat s.payloadVerified nonce false, -- MessagingChannel.sol:150
      payloadExecuted  := updNat s.payloadExecuted nonce true }

/-! ### 5. Nonce Replay Protection & Payload Clearance (`compose2_inductive_invariant`) -/
/-- Escrow conservation & cleared-nonce replay/re-verification protection (`EndpointV2.sol:156, 180, 349-352`). -/
def GlobalInv (s : LzV2World) : Prop :=
  s.oappEscrowBal + s.recipientBal = s.totalBacked ∧
  (∀ n, s.payloadExecuted n = true → n ≤ s.lazyInboundNonce ∧ s.payloadVerified n = false)

/-- Unconditional `lzReceive` replay revert once `payloadExecuted n = true` (`MessagingChannel.sol:147, 150`). -/
theorem replay_reverts_of_executed (s : LzV2World) (n : Nat)
    (hInv : GlobalInv s) (hExec : s.payloadExecuted n = true)
    (executor recipient : Address) (payout : Nat) :
    stepReceive s (.lzReceive executor recipient n payout) =
      .error (.Revert "LZ_PayloadHashNotFound") := by
  have ⟨hLe, hUnver⟩ := hInv.2 n hExec
  have hNotGt : ¬ (n > s.lazyInboundNonce) := by omega
  simp [stepReceive, hNotGt, hUnver]

/-- Unconditional `verify` re-verification revert once `payloadExecuted n = true` (`EndpointV2.sol:156, 349-352`). -/
theorem reverify_reverts_of_executed (s : LzV2World) (n : Nat)
    (hInv : GlobalInv s) (hExec : s.payloadExecuted n = true)
    (hDvn : s.requiredDvnCount ≠ 0) (hConf : s.requiredDvnCount ≤ s.confirmedDvnCount) (hNz : n ≠ 0) :
    stepSendVerify s (.commitAndVerify n) = .error (.Revert "LZ_PathNotVerifiable") := by
  have ⟨hLe, hUnver⟩ := hInv.2 n hExec
  have hNotGt : ¬ (n > s.lazyInboundNonce) := by omega
  have hNotLt : ¬ (s.confirmedDvnCount < s.requiredDvnCount) := by omega
  simp [stepSendVerify, hDvn, hNotLt, hNz, hNotGt, hUnver]

private theorem stepSendVerify_preserves (s : LzV2World) (a : SendVerifyAction) (s' : LzV2World)
    (hInv : GlobalInv s) (hStep : stepSendVerify s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCons, hExecInv⟩
  cases a with
  | send _ | dvnVerify =>
    simp only [stepSendVerify] at hStep; injection hStep with hEq; subst hEq; exact ⟨hCons, hExecInv⟩
  | fundEscrow _ amt =>
    simp only [stepSendVerify] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨by dsimp only; omega, hExecInv⟩
  | setUlnConfig _ =>
    simp only [stepSendVerify] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨hCons, hExecInv⟩
  | commitAndVerify nonce =>
    simp only [stepSendVerify] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ _ _ hVerif
    injection hStep with hEq; subst hEq
    refine ⟨hCons, fun n hE => ?_⟩
    have ⟨hLe, hUnver⟩ := hExecInv n hE
    refine ⟨hLe, ?_⟩
    dsimp only [updNat]
    by_cases hNe : n = nonce
    · subst hNe; simp [hUnver, show ¬ (n > s.lazyInboundNonce) by omega] at hVerif
    · simp [beq_iff_eq, hNe, hUnver]

private theorem stepReceive_preserves (s : LzV2World) (a : ReceiveAction) (s' : LzV2World)
    (hInv : GlobalInv s) (hStep : stepReceive s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCons, hExecInv⟩
  cases a with
  | lzReceive _ _ nonce payout =>
    simp only [stepReceive] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ _ hEsc
    have hLeEsc : payout ≤ s.oappEscrowBal := by omega
    injection hStep with hEq; subst hEq
    refine ⟨by dsimp only; omega, fun n hE => ?_⟩
    dsimp only [updNat] at hE ⊢
    by_cases hEqN : n = nonce
    · subst hEqN; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨by split <;> omega, trivial⟩
    · simp only [beq_iff_eq, hEqN, ↓reduceIte] at hE ⊢
      have ⟨hLe, hUnver⟩ := hExecInv n hE; exact ⟨by split <;> omega, hUnver⟩
  | clear _ nonce =>
    simp only [stepReceive] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hCons, fun n hE => ?_⟩
    dsimp only [updNat] at hE ⊢
    by_cases hEqN : n = nonce
    · subst hEqN; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨by split <;> omega, trivial⟩
    · simp only [beq_iff_eq, hEqN, ↓reduceIte] at hE ⊢
      have ⟨hLe, hUnver⟩ := hExecInv n hE; exact ⟨by split <;> omega, hUnver⟩

/-- **Theorem (LayerZero V2 Replay Protection & Payload Clearance — Wrapper-Free `compose2`)**:
    Across all reachable states of `compose2 init stepSendVerify stepReceive`,
    OApp escrow + recipient balance is conserved and every executed nonce `n` satisfies
    `n ≤ lazyInboundNonce ∧ payloadVerified n = false`, so replaying `lzReceive` unconditionally
    reverts with `"LZ_PayloadHashNotFound"` (`MessagingChannel.sol:147, 150`). -/
theorem lzv2_replay_protection_inductive
    (init : LzV2World → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepSendVerify stepReceive) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepSendVerify stepReceive hInit
    stepSendVerify_preserves stepReceive_preserves

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem: Single-DVN Quorum Seam -/
/-- **Counterexample Seam (OApp Misconfigured `requiredDVNCount = 1` / Compromised DVN)**:
    Starting from a 2-DVN state `s₀` (`hasMultiDvnQuorum 2 = true`, `oappEscrowBal = 1000`):
    1. OApp/delegate sets `requiredDvnCount = 1` (`s1`, `UlnBase.sol:147, 184` allows 1 DVN;
       `hasMultiDvnQuorum 1 = false`).
    2. A single compromised DVN calls `dvnVerify` (`s2`, `confirmedDvnCount = 1`).
    3. `commitAndVerify 1` verifies a forged packet (`sentNonce 1 = false`, never sent on origin) (`s3`).
    4. `lzReceive` clears `inboundPayloadHash[1]` and drains all `oappEscrowBal = 1000` to `attacker` (`s4`),
       while any replay of nonce `1` unconditionally reverts (`"LZ_PayloadHashNotFound"`). -/
theorem counterexample_lzv2_dvn_quorum_seam :
    ∃ (s₀ s1 s2 s3 s4 : LzV2World) (attacker : Address),
      GlobalInv s₀ ∧ GlobalInv s4 ∧
      hasMultiDvnQuorum s₀.requiredDvnCount = true ∧
      stepSendVerify s₀ (.setUlnConfig 1) = .ok s1 ∧
      hasMultiDvnQuorum s1.requiredDvnCount = false ∧
      stepSendVerify s1 .dvnVerify = .ok s2 ∧
      s2.sentNonce 1 = false ∧
      stepSendVerify s2 (.commitAndVerify 1) = .ok s3 ∧
      stepReceive s3 (.lzReceive attacker attacker 1 1000) = .ok s4 ∧
      Reachable (compose2 (· = s₀) stepSendVerify stepReceive) s4 ∧
      s4.oappEscrowBal = 0 ∧ s4.recipientBal = 1000 ∧
      s4.userBal attacker = 1000 ∧ s4.payloadExecuted 1 = true ∧ s4.lazyInboundNonce = 1 ∧
      stepReceive s4 (.lzReceive attacker attacker 1 1) =
        .error (.Revert "LZ_PayloadHashNotFound") := by
  let attacker := addr 0xBAD
  let s₀ : LzV2World := {
    outboundNonce := 0, lazyInboundNonce := 0, payloadVerified := fun _ => false,
    payloadExecuted := fun _ => false, sentNonce := fun _ => false, requiredDvnCount := 2,
    confirmedDvnCount := 0, oappEscrowBal := 1000, recipientBal := 0, totalBacked := 1000,
    userBal := fun _ => 0 }
  let s1 : LzV2World := { s₀ with requiredDvnCount := 1 }
  let s2 : LzV2World := { s1 with confirmedDvnCount := 1 }
  let s3 : LzV2World := { s2 with payloadVerified := updNat s2.payloadVerified 1 true, confirmedDvnCount := 0 }
  let s4 : LzV2World := { s3 with
    lazyInboundNonce := 1, payloadVerified := updNat s3.payloadVerified 1 false,
    payloadExecuted := updNat s3.payloadExecuted 1 true, oappEscrowBal := 0, recipientBal := 1000,
    userBal := updAddr s3.userBal attacker (s3.userBal attacker + 1000) }
  have hInv0 : GlobalInv s₀ := ⟨rfl, fun _ h => by simp [s₀] at h⟩
  have hStep1 : stepSendVerify s₀ (.setUlnConfig 1) = .ok s1 := by simp [stepSendVerify, s₀, s1, maxDvnCount]
  have hStep2 : stepSendVerify s1 .dvnVerify = .ok s2 := rfl
  have hStep3 : stepSendVerify s2 (.commitAndVerify 1) = .ok s3 := by simp [stepSendVerify, s2, s1, s₀, s3]
  have hStep4 : stepReceive s3 (.lzReceive attacker attacker 1 1000) = .ok s4 := by simp [stepReceive, gaplessVerified, updNat, s3, s2, s1, s₀, s4]
  have hReach4 : Reachable (compose2 (· = s₀) stepSendVerify stepReceive) s4 :=
    .step (.step (.step (.step (.init rfl) (a := Action2.a (.setUlnConfig 1)) hStep1) (a := Action2.a .dvnVerify) hStep2)
      (a := Action2.a (.commitAndVerify 1)) hStep3) (a := Action2.b (.lzReceive attacker attacker 1 1000)) hStep4
  have hInv4 : GlobalInv s4 := lzv2_replay_protection_inductive (· = s₀) (fun _ h => h ▸ hInv0) s4 hReach4
  have hExec4 : s4.payloadExecuted 1 = true := by simp [s4, updNat]
  have hReplay4 : stepReceive s4 (.lzReceive attacker attacker 1 1) = .error (.Revert "LZ_PayloadHashNotFound") :=
    replay_reverts_of_executed s4 1 hInv4 hExec4 attacker attacker 1
  exact ⟨s₀, s1, s2, s3, s4, attacker, hInv0, hInv4, by decide, hStep1, by decide, hStep2,
    rfl, hStep3, hStep4, hReach4, rfl, rfl, by simp [s4, s3, s2, s1, s₀, updAddr], hExec4, rfl, hReplay4⟩

end Evm.Protocols.LayerZeroV2
