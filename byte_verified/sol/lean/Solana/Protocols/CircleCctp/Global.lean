/-
  Solana/Protocols/CircleCctp/Global.lean — Formal Security Verification of Circle CCTP Solana (v1 & v2)
  Programs: `message-transmitter`, `token-messenger-minter`, `message-transmitter-v2`, `token-messenger-minter-v2`
  NOTE: Both `Cargo.toml:10` and `programs/v2/Cargo.toml:10` set `[profile.release] overflow-checks = true`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.CircleCctp
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def MIN_FEE_MULTIPLIER : Nat := 10000000
def FINALITY_THRESHOLD_FINALIZED : Nat := 2000
def TOKEN_MESSENGER_MIN_FINALITY_THRESHOLD : Nat := 500
def U64_MAX : Nat := 2 ^ 64 - 1
inductive CctpError where
  | programPaused | invalidAttestationLength | invalidSignatureRecoveryId
  | invalidSignatureSValue | invalidSignatureOrderOrDupe | invalidAttesterSignature
  | tooFewEnabledAttesters | signatureThresholdTooLow | invalidSignatureThreshold
  | invalidAttester | attesterAlreadyEnabled | attesterAlreadyDisabled
  | nonceAlreadyUsed | accountAlreadyInUse | invalidAmount
  | messageExpired | feeExceedsAmount | feeExceedsMaxFee
  | unsupportedFinalityThreshold | insufficientCustody
  deriving DecidableEq, Repr
abbrev CctpResult (α : Type) := Except CctpError α
/-! ### Part 1: Secp256k1 Attestation Verification & Attester Rotation -/
structure AttestationSig where
  recoveryId : Nat
  isHighS : Bool
  recoveredAttester : Pubkey
  deriving DecidableEq, Repr, Inhabited
structure MessageTransmitterCfg where
  signatureThreshold : Nat
  enabledAttesters : List Pubkey
  paused : Bool
  localDomain : Nat
  deriving DecidableEq, Repr, Inhabited
/-- `message-transmitter/src/state.rs:136-189` & `message-transmitter-v2/src/state.rs:130-183`. -/
def recoverAttester (sig : AttestationSig) : CctpResult Pubkey :=
  if sig.recoveryId < 27 ∨ sig.recoveryId > 30 then .error .invalidSignatureRecoveryId
  else if sig.isHighS then .error .invalidSignatureSValue
  else .ok sig.recoveredAttester
/-- `message-transmitter/src/state.rs:99-128` — strictly increasing recovered attesters. -/
def verifyAttestationLoop (enabled : List Pubkey) (lastAttester : Pubkey) :
    List AttestationSig → CctpResult Unit
  | [] => .ok ()
  | sig :: rest =>
      match recoverAttester sig with
      | .error e => .error e
      | .ok recovered =>
          if recovered ≤ lastAttester then .error .invalidSignatureOrderOrDupe
          else if !enabled.contains recovered then .error .invalidAttesterSignature
          else verifyAttestationLoop enabled recovered rest
/-- `message-transmitter/src/state.rs:85-128` & `message-transmitter-v2/src/state.rs:79-122`. -/
def verifyAttestationSignatures (cfg : MessageTransmitterCfg) (sigs : List AttestationSig) :
    CctpResult Unit :=
  if sigs.length ≠ cfg.signatureThreshold then .error .invalidAttestationLength
  else verifyAttestationLoop cfg.enabledAttesters 0 sigs
private theorem verifyLoop_sound :
    ∀ (sigs : List AttestationSig) (enabled : List Pubkey) (last : Pubkey),
      verifyAttestationLoop enabled last sigs = .ok () →
      (∀ s ∈ sigs, 27 ≤ s.recoveryId ∧ s.recoveryId ≤ 30 ∧ s.isHighS = false ∧
        last < s.recoveredAttester ∧ enabled.contains s.recoveredAttester = true) ∧
      (sigs.map (·.recoveredAttester)).Pairwise (· < ·)
  | [], _, _, _ => ⟨fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | sig :: rest, enabled, last, hOk => by
      unfold verifyAttestationLoop recoverAttester at hOk
      by_cases hr : sig.recoveryId < 27 ∨ sig.recoveryId > 30
      · simp [hr] at hOk
      · simp only [hr, ↓reduceIte] at hOk
        cases hs : sig.isHighS with
        | true => simp [hs] at hOk
        | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hle : sig.recoveredAttester ≤ last
            · simp [hle] at hOk
            · simp only [hle, ↓reduceIte] at hOk
              cases hen : enabled.contains sig.recoveredAttester with
              | false => simp only [hen, Bool.not_false, ↓reduceIte] at hOk; cases hOk
              | true =>
                  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
                  have ⟨hRestAll, hRestPw⟩ := verifyLoop_sound rest enabled sig.recoveredAttester hOk
                  have hGt : last < sig.recoveredAttester := Nat.lt_of_not_le hle
                  refine ⟨fun s hMem => ?_, List.Pairwise.cons (fun a ha => ?_) hRestPw⟩
                  · rcases List.mem_cons.mp hMem with rfl | hIn
                    · exact ⟨by omega, by omega, hs, hGt, hen⟩
                    · have h := hRestAll s hIn
                      exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_trans hGt h.2.2.2.1, h.2.2.2.2⟩
                  · rcases List.mem_map.mp ha with ⟨s, hIn, rfl⟩; exact (hRestAll s hIn).2.2.2.1
/-- **Theorem 1 (`state.rs:85-189`) — Secp256k1 Attestation Soundness**. -/
theorem verify_attestation_sound {cfg : MessageTransmitterCfg} {sigs : List AttestationSig}
    (hOk : verifyAttestationSignatures cfg sigs = .ok ()) :
    sigs.length = cfg.signatureThreshold ∧
    (∀ s ∈ sigs, 27 ≤ s.recoveryId ∧ s.recoveryId ≤ 30 ∧ s.isHighS = false ∧
      0 < s.recoveredAttester ∧ cfg.enabledAttesters.contains s.recoveredAttester = true) ∧
    (sigs.map (·.recoveredAttester)).Pairwise (· < ·) := by
  unfold verifyAttestationSignatures at hOk
  by_cases hLen : sigs.length ≠ cfg.signatureThreshold
  · simp [hLen] at hOk
  · simp only [hLen, ↓reduceIte] at hOk
    have hLoop := verifyLoop_sound sigs cfg.enabledAttesters 0 hOk
    exact ⟨Classical.not_not.mp hLen, hLoop.1, hLoop.2⟩
/-- `enable_attester.rs:61-89`, `disable_attester.rs:65-104`, `set_signature_threshold.rs:50-84`. -/
def enableAttester (cfg : MessageTransmitterCfg) (newAttester : Pubkey) : CctpResult MessageTransmitterCfg :=
  if newAttester = 0 then .error .invalidAttester
  else if cfg.enabledAttesters.contains newAttester then .error .attesterAlreadyEnabled
  else .ok { cfg with enabledAttesters := cfg.enabledAttesters ++ [newAttester] }
def disableAttester (cfg : MessageTransmitterCfg) (attester : Pubkey) : CctpResult MessageTransmitterCfg :=
  if cfg.enabledAttesters.length ≤ 1 then .error .tooFewEnabledAttesters
  else if cfg.enabledAttesters.length ≤ cfg.signatureThreshold then .error .signatureThresholdTooLow
  else if !cfg.enabledAttesters.contains attester then .error .attesterAlreadyDisabled
  else .ok { cfg with enabledAttesters := cfg.enabledAttesters.erase attester }
def setSignatureThreshold (cfg : MessageTransmitterCfg) (newThreshold : Nat) : CctpResult MessageTransmitterCfg :=
  if newThreshold = 0 then .error .invalidSignatureThreshold
  else if cfg.enabledAttesters.length < newThreshold then .error .invalidSignatureThreshold
  else .ok { cfg with signatureThreshold := newThreshold }
def quorumInv (cfg : MessageTransmitterCfg) : Prop :=
  0 < cfg.signatureThreshold ∧ cfg.signatureThreshold ≤ cfg.enabledAttesters.length
/-- **Theorem 2 (`enable_attester.rs`, `disable_attester.rs`, `set_signature_threshold.rs`)**. -/
theorem attester_rotation_preserves_quorum {cfg cfg' : MessageTransmitterCfg} (hInv : quorumInv cfg) :
    (∀ a, enableAttester cfg a = .ok cfg' → quorumInv cfg') ∧
    (∀ a, disableAttester cfg a = .ok cfg' → quorumInv cfg') ∧
    (∀ t, setSignatureThreshold cfg t = .ok cfg' → quorumInv cfg') := by
  rcases hInv with ⟨hPos, hLe⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a hOk; unfold enableAttester at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    injection hOk with hEq; subst hEq
    exact ⟨hPos, by simp only [List.length_append, List.length_singleton]; omega⟩
  · intro a hOk; unfold disableAttester at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    injection hOk with hEq; subst hEq
    have hErase : (cfg.enabledAttesters.erase a).length ≥ cfg.enabledAttesters.length - 1 := by
      by_cases hMem : a ∈ cfg.enabledAttesters
      · rw [List.length_erase_of_mem hMem]; omega
      · rw [List.erase_of_not_mem hMem]; omega
    exact ⟨hPos, by dsimp only; omega⟩
  · intro t hOk; unfold setSignatureThreshold at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    injection hOk with hEq; subst hEq; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
/-! ### Part 2: Nonce Replay Protection — V1 Unflushed-Buffer Reentrancy vs V2 `init` PDA -/
structure NonceV1State where
  onChainUsed : Nat → Bool
  execCount : Nat → Nat
/-- Models v1 `receive_message.rs:153, 207-215`: `use_nonce` mutates only the in-memory
    `Box<Account<UsedNonces>>` without calling `used_nonces.exit()` before `invoke_signed`. -/
def v1ReceiveEnter (st : NonceV1State) (nonce : Nat) : CctpResult (NonceV1State × (Nat → Bool)) :=
  if st.onChainUsed nonce then .error .nonceAlreadyUsed
  else .ok ({ st with execCount := fun n => if n = nonce then st.execCount n + 1 else st.execCount n },
            fun n => if n = nonce then true else st.onChainUsed n)
def v1ReceiveExit (st : NonceV1State) (inMem : Nat → Bool) : NonceV1State :=
  { st with onChainUsed := inMem }
/-- **Theorem 3 (COUNTEREXAMPLE — `message-transmitter/src/instructions/receive_message.rs:153, 207-215`)**:
    In CCTP v1, a custom `receiver` making an external CPI that reenters `receive_message` before
    Anchor `exit()` flushes `used_nonces` executes `handle_receive_message` twice (`execCount = 2`). -/
theorem counterexample_v1_receive_message_reentrant_replay :
    ∃ (s0 sFinal : NonceV1State) (nonce : Nat),
      s0.onChainUsed nonce = false ∧ s0.execCount nonce = 0 ∧
      (∃ s1 inMem1 s2 inMem2,
        v1ReceiveEnter s0 nonce = .ok (s1, inMem1) ∧
        v1ReceiveEnter s1 nonce = .ok (s2, inMem2) ∧
        sFinal = v1ReceiveExit (v1ReceiveExit s2 inMem2) inMem1) ∧
      sFinal.execCount nonce = 2 := by
  let s0 : NonceV1State := { onChainUsed := fun _ => false, execCount := fun _ => 0 }
  let inMem : Nat → Bool := fun n => if n = 1 then true else false
  let s1 : NonceV1State := { onChainUsed := fun _ => false, execCount := fun n => if n = 1 then 1 else 0 }
  let s2 : NonceV1State := { onChainUsed := fun _ => false, execCount := fun n => if n = 1 then 2 else 0 }
  let sFinal := v1ReceiveExit (v1ReceiveExit s2 inMem) inMem
  refine ⟨s0, sFinal, 1, rfl, rfl, ⟨s1, inMem, s2, inMem, rfl, ?_, rfl⟩, rfl⟩
  have hS : { s1 with execCount := fun n => if n = 1 then s1.execCount n + 1 else s1.execCount n } = s2 := by
    simp only [s1, s2]; congr 1; funext n; by_cases h : n = 1 <;> simp [h]
  unfold v1ReceiveEnter; simp only [s1, Bool.false_eq_true, ↓reduceIte]
  exact congrArg Except.ok (Prod.ext hS rfl)
structure NonceV2State where
  pdaExists : Nat → Bool
  execCount : Nat → Nat
/-- Models v2 `message-transmitter-v2/src/instructions/receive_message.rs:60-70` (`#[account(init)]`). -/
def v2ReceiveInit (st : NonceV2State) (nonce : Nat) : CctpResult NonceV2State :=
  if st.pdaExists nonce then .error .accountAlreadyInUse
  else .ok { pdaExists := fun n => if n = nonce then true else st.pdaExists n,
             execCount := fun n => if n = nonce then st.execCount n + 1 else st.execCount n }
/-- **Theorem 4 (`message-transmitter-v2/src/instructions/receive_message.rs:60-70`)**. -/
theorem v2_receive_message_prevents_replay {st st' : NonceV2State} {nonce : Nat}
    (hOk : v2ReceiveInit st nonce = .ok st') :
    st'.pdaExists nonce = true ∧ v2ReceiveInit st' nonce = .error .accountAlreadyInUse ∧
    (∀ n, n ≠ nonce → st'.pdaExists n = st.pdaExists n) := by
  unfold v2ReceiveInit at hOk; split at hOk; · cases hOk
  injection hOk with hEq; subst hEq
  exact ⟨by simp, by simp [v2ReceiveInit], fun n hNe => by simp [hNe]⟩
/-! ### Part 3: TokenMessengerMinter V2 Fee Math & Conservation -/
/-- `token-messenger-minter-v2/src/token_messenger_v2/state.rs:62-76`. -/
def getMinFeeAmount (minFee amount : Nat) : CctpResult Nat :=
  if minFee = 0 then .ok 0
  else if amount ≤ 1 then .error .invalidAmount
  else .ok (max ((amount * minFee) / MIN_FEE_MULTIPLIER) 1)
/-- **Theorem 5 (`token_messenger_v2/state.rs:62-76`, `set_min_fee.rs:49-53`) — Zero `u64` Truncation**. -/
theorem getMinFeeAmount_no_u64_truncation {minFee amount fee : Nat}
    (hBound : minFee < MIN_FEE_MULTIPLIER) (hAmtU64 : amount ≤ U64_MAX)
    (hOk : getMinFeeAmount minFee amount = .ok fee) :
    (minFee = 0 → fee = 0) ∧ (minFee > 0 → 1 ≤ fee ∧ fee < amount ∧ fee ≤ U64_MAX) := by
  unfold getMinFeeAmount at hOk
  by_cases h0 : minFee = 0
  · simp [h0] at hOk; subst hOk; exact ⟨fun _ => rfl, fun h => by omega⟩
  · simp only [h0, ↓reduceIte] at hOk
    by_cases h1 : amount ≤ 1
    · simp [h1] at hOk
    · simp only [h1, ↓reduceIte] at hOk; injection hOk with hEq; subst hEq
      refine ⟨fun h => absurd h h0, fun _ => ?_⟩
      have hDivLt : (amount * minFee) / MIN_FEE_MULTIPLIER < amount := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < MIN_FEE_MULTIPLIER)]
        exact Nat.mul_lt_mul_of_pos_left hBound (by omega)
      exact ⟨Nat.le_max_right _ _, by omega, by omega⟩
/-- `handle_receive_finalized_message.rs:142-218` & `handle_receive_unfinalized_message.rs:41-58`. -/
def handleReceiveV2 (paused : Bool) (custodyBal amount feeExecuted maxFee expBlock slot finExec : Nat)
    (isUnfin : Bool) : CctpResult (Nat × Nat × Nat) :=
  if paused then .error .programPaused
  else if isUnfin ∧ finExec < TOKEN_MESSENGER_MIN_FINALITY_THRESHOLD then .error .unsupportedFinalityThreshold
  else if expBlock ≠ 0 ∧ expBlock ≤ slot then .error .messageExpired
  else if feeExecuted ≥ amount then .error .feeExceedsAmount
  else if feeExecuted > maxFee then .error .feeExceedsMaxFee
  else if custodyBal < amount then .error .insufficientCustody
  else .ok (custodyBal - amount, feeExecuted, amount - feeExecuted)
/-- **Theorem 6 (`handle_receive_finalized_message.rs:175-208`) — Exact Fee + Recipient Conservation**. -/
theorem handleReceiveV2_conservation {paused : Bool} {custodyBal amount feeExec maxFee expBlock slot finExec : Nat}
    {isUnfin : Bool} {custody' feeOut recOut : Nat}
    (hOk : handleReceiveV2 paused custodyBal amount feeExec maxFee expBlock slot finExec isUnfin
      = .ok (custody', feeOut, recOut)) :
    feeOut + recOut = amount ∧ 1 ≤ recOut ∧ feeOut ≤ maxFee ∧ custody' + amount = custodyBal := by
  unfold handleReceiveV2 at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  injection hOk with hEq; rcases Prod.mk.inj hEq with ⟨hC, hRest⟩; rcases Prod.mk.inj hRest with ⟨hF, hR⟩; omega
/-! ### Part 4: Universal First-Principles Laws (`FirstPrinciples.lean`) -/
def CUSTODY_VAULT : Pubkey := 100
def FEE_RECIPIENT : Pubkey := 101
def sumAll : List (Pubkey × Nat) → Nat | [] => 0 | (_, a) :: xs => a + sumAll xs
def sumFor (u : Pubkey) : List (Pubkey × Nat) → Nat | [] => 0 | (p, a) :: xs => (if p = u then a else 0) + sumFor u xs
def firstClaim (u : Pubkey) : List (Pubkey × Nat) → Nat | [] => 0 | (p, a) :: xs => if p = u ∧ a > 0 then a else firstClaim u xs
def removeClaim (u : Pubkey) (a : Nat) : List (Pubkey × Nat) → Option (List (Pubkey × Nat))
  | [] => none | (p, amt) :: xs => if p = u ∧ amt = a then some xs else (removeClaim u a xs).map ((p, amt) :: ·)
private theorem sumFor_le_sumAll (u : Pubkey) : ∀ xs, sumFor u xs ≤ sumAll xs
  | [] => Nat.le_refl 0
  | (_, _) :: xs => by have ih := sumFor_le_sumAll u xs; simp only [sumFor, sumAll]; split <;> omega
private theorem firstClaim_le_sumFor (u : Pubkey) : ∀ xs, firstClaim u xs ≤ sumFor u xs
  | [] => Nat.le_refl 0
  | (p, a) :: xs => by
      have ih := firstClaim_le_sumFor u xs; simp only [firstClaim, sumFor]
      by_cases h : p = u ∧ a > 0
      · simp [h]
      · simp only [h, ↓reduceIte]; split <;> omega
private theorem firstClaim_pos_removable (u : Pubkey) :
    ∀ xs, firstClaim u xs > 0 → ∃ xs', removeClaim u (firstClaim u xs) xs = some xs'
  | [], h => by simp [firstClaim] at h
  | (p, a) :: xs, h => by
      simp only [firstClaim] at h ⊢
      by_cases hp : p = u ∧ a > 0
      · simp only [hp, and_self, ↓reduceIte]; exact ⟨xs, by simp [removeClaim]⟩
      · simp only [hp, ↓reduceIte] at h ⊢
        obtain ⟨xs', hRem⟩ := firstClaim_pos_removable u xs h
        have hNe : ¬(p = u ∧ a = firstClaim u xs) := fun ⟨hpu, ha⟩ => hp ⟨hpu, ha ▸ h⟩
        exact ⟨(p, a) :: xs', by unfold removeClaim; simp [hNe, hRem]⟩
private theorem removeClaim_sums {u : Pubkey} {a : Nat} :
    ∀ {xs xs' : List (Pubkey × Nat)}, removeClaim u a xs = some xs' →
      sumAll xs = a + sumAll xs' ∧ (∀ w, sumFor w xs = (if w = u then a else 0) + sumFor w xs')
  | [], _, h => by simp [removeClaim] at h
  | (p, amt) :: xs, xs', h => by
      unfold removeClaim at h
      by_cases hm : p = u ∧ amt = a
      · rcases hm with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        refine ⟨rfl, fun w => ?_⟩; simp only [sumFor]; by_cases hw : p = w
        · subst hw; simp
        · simp [hw, Ne.symm hw]
      · simp only [hm, ↓reduceIte] at h
        cases hr : removeClaim u a xs with
        | none => rw [hr] at h; cases h
        | some rest =>
            rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            have ⟨hAll, hFor⟩ := removeClaim_sums hr
            refine ⟨by simp [sumAll]; omega, fun w => ?_⟩; have hFw := hFor w; simp only [sumFor]; omega
structure CctpState where
  paused : Bool
  burnLimit : Nat
  custodyBal : Nat
  userBal : Pubkey → Nat
  claims : List (Pubkey × Nat)
  usedNonces : Nat → Bool
  nextFreshNonce : Nat
inductive CctpAction where
  | depositForBurn (user : Pubkey) (amount maxFee : Nat)
  | receiveMessageV2 (recipient : Pubkey) (nonce amount feeExec maxFee expBlock slot finExec : Nat) (isUnfin : Bool)
  | replenishCustody (amount : Nat) | pause | unpause
def cctpIsPermissionless : CctpAction → Prop
  | .depositForBurn _ _ _ | .receiveMessageV2 _ _ _ _ _ _ _ _ _ => True | _ => False
def cctpStep (s : CctpState) (act : CctpAction) : RuntimeResult CctpState :=
  match act with
  | .depositForBurn user amount maxFee =>
      if s.paused then .error (.ProgramError 1)
      else if amount = 0 ∨ amount > s.burnLimit ∨ maxFee ≥ amount then .error (.ProgramError 2)
      else if s.userBal user < amount then .error (.ProgramError 3)
      else .ok { s with userBal := fun u => if u = user then s.userBal u - amount else s.userBal u }
  | .receiveMessageV2 recipient nonce amount feeExec maxFee expBlock slot finExec isUnfin =>
      if s.paused then .error (.ProgramError 1)
      else if s.usedNonces nonce then .error (.ProgramError 4)
      else if recipient = CUSTODY_VAULT ∨ recipient = FEE_RECIPIENT then .error (.ProgramError 5)
      else match removeClaim recipient amount s.claims with
      | none => .error (.ProgramError 6)
      | some claims' =>
          match handleReceiveV2 s.paused s.custodyBal amount feeExec maxFee expBlock slot finExec isUnfin with
          | .error _ => .error (.ProgramError 7)
          | .ok (custody', feeOut, recOut) =>
              .ok { s with
                custodyBal := custody', claims := claims'
                usedNonces := fun n => if n = nonce then true else s.usedNonces n
                nextFreshNonce := max s.nextFreshNonce (nonce + 1)
                userBal := fun u => if u = recipient then s.userBal u + recOut
                  else if u = FEE_RECIPIENT then s.userBal u + feeOut else s.userBal u }
  | .replenishCustody amount => .ok { s with custodyBal := s.custodyBal + amount }
  | .pause => .ok { s with paused := true }
  | .unpause => .ok { s with paused := false }
def cctpInv (s : CctpState) : Prop :=
  s.custodyBal ≥ sumAll s.claims ∧ (∀ n, n ≥ s.nextFreshNonce → s.usedNonces n = false)
def cctpNetValue (u : Pubkey) (s : CctpState) : Nat := s.userBal u + sumFor u s.claims
def cctpEco : DeFiEcosystem CctpState CctpAction where
  sys := { init := cctpInv, step := cctpStep }
  isPermissionless := cctpIsPermissionless
  netValue := cctpNetValue
  vaultBal := fun s v => if v = CUSTODY_VAULT then s.custodyBal else 0
  vaultLiabilities := fun s v => if v = CUSTODY_VAULT then sumAll s.claims else 0
  maturedClaim := fun u v s =>
    if v = CUSTODY_VAULT ∧ u ≠ CUSTODY_VAULT ∧ u ≠ FEE_RECIPIENT then firstClaim u s.claims else 0
  receivedValue := fun u s s' => s'.userBal u - s.userBal u
private theorem cctp_step_preserves_inv (s : CctpState) (a : CctpAction) (s' : CctpState)
    (hInv : cctpInv s) (hStep : cctpStep s a = .ok s') : cctpInv s' := by
  rcases hInv with ⟨hSolv, hFresh⟩
  cases a with
  | depositForBurn _ _ _ =>
      simp only [cctpStep] at hStep; split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      injection hStep with hEq; subst hEq; exact ⟨hSolv, hFresh⟩
  | receiveMessageV2 recipient nonce amount feeExec maxFee expBlock slot finExec isUnfin =>
      simp only [cctpStep] at hStep; split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      cases hRem : removeClaim recipient amount s.claims with
      | none => rw [hRem] at hStep; cases hStep
      | some claims' =>
          rw [hRem] at hStep
          cases hR : handleReceiveV2 s.paused s.custodyBal amount feeExec maxFee expBlock slot finExec isUnfin with
          | error _ => rw [hR] at hStep; cases hStep
          | ok res =>
              rcases res with ⟨custody', feeOut, recOut⟩; rw [hR] at hStep; injection hStep with hEq; subst hEq
              have hCons := handleReceiveV2_conservation hR; have ⟨hAll, _⟩ := removeClaim_sums hRem
              refine ⟨by dsimp only; omega, fun n hn => ?_⟩
              dsimp only at hn ⊢
              have hNe : n ≠ nonce := by omega
              have hGe : n ≥ s.nextFreshNonce := by omega
              simp [hNe, hFresh n hGe]
  | replenishCustody _ => simp only [cctpStep] at hStep; injection hStep with hEq; subst hEq; exact ⟨by dsimp only; omega, hFresh⟩
  | pause => simp only [cctpStep] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSolv, hFresh⟩
  | unpause => simp only [cctpStep] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSolv, hFresh⟩
/-- **Law I (`NoRiskFreeExtraction`)**. -/
theorem cctp_law1_no_risk_free_extraction (attacker : Pubkey) (hNeFee : attacker ≠ FEE_RECIPIENT) :
    NoRiskFreeExtraction cctpEco attacker := by
  apply noRiskFreeExtraction_of_step cctpEco cctpInv attacker
    (inductive_invariant cctpEco.sys cctpInv (fun _ h => h) cctp_step_preserves_inv) cctp_step_preserves_inv
  intro s a s' _ hPerm hStep
  cases a with
  | depositForBurn user _ _ =>
      simp only [cctpEco, cctpStep] at hStep; split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      injection hStep with hEq; subst hEq
      simp only [cctpEco, cctpNetValue]; by_cases hu : attacker = user <;> simp [hu]
  | receiveMessageV2 recipient nonce amount feeExec maxFee expBlock slot finExec isUnfin =>
      simp only [cctpEco, cctpStep] at hStep; split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      cases hRem : removeClaim recipient amount s.claims with
      | none => rw [hRem] at hStep; cases hStep
      | some claims' =>
          rw [hRem] at hStep
          cases hR : handleReceiveV2 s.paused s.custodyBal amount feeExec maxFee expBlock slot finExec isUnfin with
          | error _ => rw [hR] at hStep; cases hStep
          | ok res =>
              rcases res with ⟨custody', feeOut, recOut⟩; rw [hR] at hStep; injection hStep with hEq; subst hEq
              have hCons := handleReceiveV2_conservation hR; have ⟨_, hFor⟩ := removeClaim_sums hRem
              have hAtt := hFor attacker; simp only [cctpEco, cctpNetValue]
              by_cases hu : attacker = recipient
              · simp only [hu, ↓reduceIte] at hAtt ⊢; omega
              · simp only [hu, hNeFee, ↓reduceIte] at hAtt ⊢; omega
  | replenishCustody _ => exact absurd hPerm id
  | pause => exact absurd hPerm id
  | unpause => exact absurd hPerm id
/-- **Law II (`GlobalVaultSolvency`)**. -/
theorem cctp_law2_global_vault_solvency : GlobalVaultSolvency cctpEco := by
  apply globalVaultSolvency_of_inv cctpEco cctpInv (fun _ h => h) cctp_step_preserves_inv
  intro s v hInv; simp only [cctpEco]; by_cases hv : v = CUSTODY_VAULT
  · simp [hv]; exact hInv.1
  · simp [hv]
/-- **Law III (`VaultLiveness`)**. -/
theorem cctp_law3_vault_liveness : VaultLiveness cctpEco (fun s => s.paused = false) := by
  apply vaultLiveness_of_inv cctpEco cctpInv (fun s => s.paused = false) (fun _ h => h) cctp_step_preserves_inv
  intro s u v hInv hUnp hPos; simp only [cctpEco] at hPos
  by_cases hCond : v = CUSTODY_VAULT ∧ u ≠ CUSTODY_VAULT ∧ u ≠ FEE_RECIPIENT
  · rw [ite_eq_left_iff.mpr (fun h => absurd hCond h)] at hPos
    rcases hCond with ⟨hv, hNeC, hNeF⟩; rcases hInv with ⟨hSolv, hFresh⟩
    let amt := firstClaim u s.claims
    obtain ⟨claims', hRem⟩ := firstClaim_pos_removable u s.claims hPos
    have hAmtLeCust : amt ≤ s.custodyBal :=
      Nat.le_trans (Nat.le_trans (firstClaim_le_sumFor u s.claims) (sumFor_le_sumAll u s.claims)) hSolv
    let act := CctpAction.receiveMessageV2 u s.nextFreshNonce amt 0 0 0 0 FINALITY_THRESHOLD_FINALIZED false
    have hNon : s.usedNonces s.nextFreshNonce = false := hFresh s.nextFreshNonce (Nat.le_refl _)
    have hH : handleReceiveV2 s.paused s.custodyBal amt 0 0 0 0 FINALITY_THRESHOLD_FINALIZED false =
        .ok (s.custodyBal - amt, 0, amt) := by
      unfold handleReceiveV2
      have hNotLt : ¬(s.custodyBal < amt) := Nat.not_lt.mpr hAmtLeCust
      have hNotGe : ¬(0 ≥ amt) := by omega
      simp [hUnp, hNotGe, hNotLt]
    let s' : CctpState := { s with
      custodyBal := s.custodyBal - amt, claims := claims'
      usedNonces := fun n => if n = s.nextFreshNonce then true else s.usedNonces n
      nextFreshNonce := max s.nextFreshNonce (s.nextFreshNonce + 1)
      userBal := fun w => if w = u then s.userBal w + amt else if w = FEE_RECIPIENT then s.userBal w + 0 else s.userBal w }
    refine ⟨act, s', trivial, ?_, ?_⟩
    · show cctpStep s act = .ok s'; unfold cctpStep; dsimp only [act]
      rw [ite_eq_right_iff.mpr (by simp [hUnp]), ite_eq_right_iff.mpr (by simp [hNon])]
      rw [ite_eq_right_iff.mpr (by intro h; rcases h with rfl | rfl <;> contradiction), hRem, hH]
    · show s'.userBal u - s.userBal u ≥ (if v = CUSTODY_VAULT ∧ u ≠ CUSTODY_VAULT ∧ u ≠ FEE_RECIPIENT then firstClaim u s.claims else 0)
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hv, hNeC, hNeF⟩ h)]; simp only [s', ↓reduceIte]; omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hCond)] at hPos; exact absurd hPos (by omega)
end Solana.Protocols.CircleCctp
