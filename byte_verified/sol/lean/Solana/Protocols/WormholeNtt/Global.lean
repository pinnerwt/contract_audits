/-
  Solana/Protocols/WormholeNtt/Global.lean — Formal Security Verification of Wormhole NTT Solana
  Programs: `example-native-token-transfers`, `ntt-transceiver`, `wormhole-governance`, `ntt-messages`
  NOTE: Workspace `Cargo.toml:65-66` sets `[profile.release] overflow-checks = true`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.WormholeNtt
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def RATE_LIMIT_DURATION : Nat := 86400
def TRIMMED_DECIMALS : Nat := 8
def BITMAP_BITS : Nat := 128
def U64_MAX : Nat := 2 ^ 64 - 1
def CUSTODY_VAULT : Pubkey := 1
inductive NttError where
  | paused | cantReleaseYet | transferAlreadyRedeemed | transferCannotBeRedeemed
  | transferNotApproved | messageAlreadySent | invalidMode | transferExceedsRateLimit
  | disabledTransceiver | badAmountAfterTransfer | badAmountAfterBurn | zeroThreshold
  | thresholdTooHigh | overflowExponent | overflowScaledAmount | bitmapIndexOutOfBounds
  | noRegisteredTransceivers | insufficientBalance | insufficientCustody | notAuthorized
  deriving DecidableEq, Repr
abbrev NttResult (α : Type) := Except NttError α
private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {k : Except ε α} {r : α}
    (h : (if c then .error e else k) = .ok r) : ¬c ∧ k = .ok r := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩
/-! ### Part 1: Decimal Trimming & Dust Removal (`ntt-messages/src/trimmed_amount.rs:59-115`) -/
structure TrimmedAmount where
  amount   : Nat
  decimals : Nat
  deriving DecidableEq, Repr, Inhabited
def scaleAmount (amount fromDec toDec : Nat) : NttResult Nat :=
  if fromDec = toDec then .ok amount
  else if fromDec > toDec then
    if fromDec - toDec > 18 then .error .overflowExponent else .ok (amount / (10 ^ (fromDec - toDec)))
  else
    if toDec - fromDec > 18 then .error .overflowExponent
    else if amount * (10 ^ (toDec - fromDec)) > U64_MAX then .error .overflowScaledAmount
    else .ok (amount * (10 ^ (toDec - fromDec)))
def trimAmount (amount fromDec toDec : Nat) : NttResult TrimmedAmount :=
  let targetDec := min TRIMMED_DECIMALS (min fromDec toDec)
  match scaleAmount amount fromDec targetDec with
  | .error e => .error e
  | .ok a    => .ok { amount := a, decimals := targetDec }
def untrimAmount (t : TrimmedAmount) (toDec : Nat) : NttResult Nat :=
  scaleAmount t.amount t.decimals toDec
def removeDust (amount fromDec toDec : Nat) : NttResult (Nat × TrimmedAmount) :=
  match trimAmount amount fromDec toDec with
  | .error e => .error e
  | .ok trimmed =>
      match untrimAmount trimmed fromDec with
      | .error e    => .error e
      | .ok cleaned => .ok (cleaned, trimmed)
private theorem nat_div_mul_le (a b : Nat) : (a / b) * b ≤ a := by
  have h := Nat.div_add_mod a b; rw [Nat.mul_comm] at h; omega
/-- **Theorem 1 (`trimmed_amount.rs:59-115`) — Zero-Dust Conservation & Roundtrip Exactness**. -/
theorem removeDust_sound {amount fromDec toDec cleaned : Nat} {trimmed : TrimmedAmount}
    (hOk : removeDust amount fromDec toDec = .ok (cleaned, trimmed)) :
    cleaned ≤ amount ∧ untrimAmount trimmed fromDec = .ok cleaned := by
  unfold removeDust at hOk
  cases hT : trimAmount amount fromDec toDec with
  | error e => simp [hT] at hOk
  | ok tr =>
      simp only [hT] at hOk
      cases hU : untrimAmount tr fromDec with
      | error e => simp [hU] at hOk
      | ok cl =>
          simp only [hU, Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
          refine ⟨?_, hU⟩; unfold trimAmount at hT
          have hLe : min TRIMMED_DECIMALS (min fromDec toDec) ≤ fromDec :=
            Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
          generalize ht : min TRIMMED_DECIMALS (min fromDec toDec) = tDec at hT hLe
          cases hS : scaleAmount amount fromDec tDec with
          | error e => simp [hS] at hT
          | ok a =>
              simp only [hS, Except.ok.injEq] at hT; subst hT
              unfold untrimAmount scaleAmount at hU; unfold scaleAmount at hS
              by_cases hEq : fromDec = tDec
              · subst hEq; simp at hS hU; omega
              · have hGt : fromDec > tDec := by omega
                have hNe : ¬ (tDec = fromDec) := by omega
                have hNotGt : ¬ (tDec > fromDec) := by omega
                simp only [hEq, ↓reduceIte, hGt] at hS
                simp only [hNe, ↓reduceIte, hNotGt] at hU
                rcases ite_err_eq_ok hS with ⟨_, hS⟩; cases hS
                rcases ite_err_eq_ok hU with ⟨_, hU⟩
                rcases ite_err_eq_ok hU with ⟨_, hU⟩; cases hU
                exact nat_div_mul_le amount _
/-! ### Part 2: Rate Limiter & Backflow (`queue/rate_limit.rs:58-132`) -/
structure RateLimitState where
  limit            : Nat
  capacityAtLastTx : Nat
  lastTxTimestamp  : Nat
  deriving DecidableEq, Repr, Inhabited
def rateLimitInv (rl : RateLimitState) : Prop :=
  rl.limit ≤ U64_MAX ∧ rl.capacityAtLastTx ≤ rl.limit
def capacityAt (rl : RateLimitState) (now : Nat) : Nat :=
  min (rl.capacityAtLastTx + ((now - rl.lastTxTimestamp) * rl.limit) / RATE_LIMIT_DURATION) rl.limit
inductive RateLimitOutcome where
  | consumed (ts : Nat) (next : RateLimitState)
  | delayed  (releaseTs : Nat) (next : RateLimitState)
  deriving DecidableEq, Repr
def consumeOrDelay (rl : RateLimitState) (now amount : Nat) : RateLimitOutcome :=
  let cap := capacityAt rl now
  if cap ≥ amount then .consumed now { rl with capacityAtLastTx := cap - amount, lastTxTimestamp := now }
  else .delayed (now + RATE_LIMIT_DURATION) rl
def refillRateLimit (rl : RateLimitState) (now amount : Nat) : RateLimitState :=
  { rl with capacityAtLastTx := min (capacityAt rl now + amount) rl.limit, lastTxTimestamp := now }
def setRateLimit (rl : RateLimitState) (now newLimit : Nat) : RateLimitState :=
  let cur := capacityAt rl now
  let newCap := if rl.limit > newLimit then cur - (rl.limit - newLimit) else cur + (newLimit - rl.limit)
  { limit := newLimit, capacityAtLastTx := min newCap newLimit, lastTxTimestamp := now }
/-- **Theorem 2 (`queue/rate_limit.rs:58-87`) — No `as u64` Truncation & Capacity Cap**. -/
theorem capacityAt_le_limit (rl : RateLimitState) (now : Nat) (hInv : rateLimitInv rl) :
    capacityAt rl now ≤ rl.limit ∧ capacityAt rl now ≤ U64_MAX :=
  ⟨Nat.min_le_right _ _, Nat.le_trans (Nat.min_le_right _ _) hInv.1⟩
/-- **Theorem 3 (`queue/rate_limit.rs:94-132`) — Rate-Limit Invariant Preservation**. -/
theorem rateLimit_ops_preserve_inv (rl : RateLimitState) (now amount newLimit : Nat)
    (hInv : rateLimitInv rl) (hNewU64 : newLimit ≤ U64_MAX) :
    (match consumeOrDelay rl now amount with
     | .consumed _ next => rateLimitInv next
     | .delayed _ next  => rateLimitInv next) ∧
    rateLimitInv (refillRateLimit rl now amount) ∧
    rateLimitInv (setRateLimit rl now newLimit) := by
  refine ⟨?_, ⟨hInv.1, Nat.min_le_right _ _⟩, ⟨hNewU64, Nat.min_le_right _ _⟩⟩
  unfold consumeOrDelay
  by_cases h : capacityAt rl now ≥ amount
  · simp only [h, ↓reduceIte]
    exact ⟨hInv.1, Nat.le_trans (Nat.sub_le _ _) (capacityAt_le_limit rl now hInv).1⟩
  · simp only [h, ↓reduceIte]; exact hInv
/-! ### Part 3: Inbox Linear State Machine & Transceiver Quorum (`queue/inbox.rs`, `admin/mod.rs`) -/
inductive ReleaseStatus where
  | notApproved | releaseAfter (ts : Nat) | released
  deriving DecidableEq, Repr, Inhabited
structure InboxItem where
  amount           : Nat
  recipientAddress : Pubkey
  releaseStatus    : ReleaseStatus
  deriving DecidableEq, Repr, Inhabited
def inboxReleaseAfter (item : InboxItem) (ts : Nat) : NttResult InboxItem :=
  if item.releaseStatus ≠ .notApproved then .error .transferCannotBeRedeemed
  else .ok { item with releaseStatus := .releaseAfter ts }
def inboxTryRelease (item : InboxItem) (now : Nat) : NttResult (Bool × InboxItem) :=
  match item.releaseStatus with
  | .notApproved => .ok (false, item)
  | .releaseAfter ts =>
      if ts > now then .ok (false, item) else .ok (true, { item with releaseStatus := .released })
  | .released => .error .transferAlreadyRedeemed
/-- **Theorem 4 (`queue/inbox.rs:47-69`) — Linear Replay Protection**. -/
theorem inbox_linear_no_replay {item item' : InboxItem} {now ts2 now2 : Nat}
    (hRel : inboxTryRelease item now = .ok (true, item')) :
    item'.releaseStatus = .released ∧
    inboxTryRelease item' now2 = .error .transferAlreadyRedeemed ∧
    inboxReleaseAfter item' ts2 = .error .transferCannotBeRedeemed := by
  unfold inboxTryRelease at hRel
  cases hs : item.releaseStatus with
  | notApproved => simp [hs] at hRel
  | released => simp [hs] at hRel
  | releaseAfter ts =>
      simp only [hs] at hRel
      by_cases hGt : ts > now
      · simp [hGt] at hRel
      · simp only [hGt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hRel
        rcases hRel with ⟨_, rfl⟩; exact ⟨rfl, rfl, by unfold inboxReleaseAfter; simp⟩
structure QuorumCfg where
  threshold    : Nat
  enabledCount : Nat
  deriving DecidableEq, Repr, Inhabited
def quorumInv (q : QuorumCfg) : Prop :=
  1 ≤ q.threshold ∧ q.threshold ≤ q.enabledCount ∧ q.enabledCount ≤ BITMAP_BITS
def deregisterTransceiver (q : QuorumCfg) : NttResult QuorumCfg :=
  if q.enabledCount = 0 then .error .disabledTransceiver
  else if q.enabledCount - 1 = 0 then .error .zeroThreshold
  else .ok { threshold := min q.threshold (q.enabledCount - 1), enabledCount := q.enabledCount - 1 }
def setThreshold (q : QuorumCfg) (t : Nat) : NttResult QuorumCfg :=
  if t > q.enabledCount then .error .thresholdTooHigh
  else if t = 0 then .error .zeroThreshold
  else .ok { q with threshold := t }
/-- **Theorem 5 (`admin/mod.rs:164-180, 275-281`) — Transceiver Quorum Invariant**. -/
theorem quorum_ops_preserve_inv {q q' : QuorumCfg} (hInv : quorumInv q) :
    (deregisterTransceiver q = .ok q' → quorumInv q') ∧
    (∀ t, setThreshold q t = .ok q' → quorumInv q') := by
  refine ⟨fun h => ?_, fun t h => ?_⟩
  · unfold deregisterTransceiver at h
    rcases ite_err_eq_ok h with ⟨h0, h⟩; rcases ite_err_eq_ok h with ⟨h1, h⟩; cases h
    rcases hInv with ⟨hT1, _, hMax⟩; refine ⟨?_, Nat.min_le_right _ _, ?_⟩ <;> dsimp <;> omega
  · unfold setThreshold at h
    rcases ite_err_eq_ok h with ⟨hHi, h⟩; rcases ite_err_eq_ok h with ⟨hZ, h⟩; cases h
    rcases hInv with ⟨_, _, hMax⟩; refine ⟨?_, ?_, hMax⟩ <;> dsimp <;> omega
/-! ### Part 4: Token-2022 TransferFee & PermanentDelegate Counterexamples -/
def transferLockWithFee (custodyBefore amount fee : Nat) : NttResult Nat :=
  if fee > amount then .error .badAmountAfterTransfer
  else if custodyBefore + (amount - fee) ≠ custodyBefore + amount then .error .badAmountAfterTransfer
  else .ok (custodyBefore + amount)
def releaseInboundUnlockWithFee (custodyBefore amount fee : Nat) : NttResult (Nat × Nat) :=
  if custodyBefore < amount then .error .insufficientCustody
  else if fee > amount then .error .badAmountAfterTransfer
  else .ok (custodyBefore - amount, amount - fee)
/-- **Theorem 6 (`transfer.rs:350`, `release_inbound.rs:236`) — Token-2022 `TransferFee` Counterexample**. -/
theorem counterexample_transferFee_short_delivery :
    ∃ (custody amount fee custody' received : Nat),
      0 < fee ∧ fee ≤ amount ∧
      transferLockWithFee custody amount fee = .error .badAmountAfterTransfer ∧
      releaseInboundUnlockWithFee custody amount fee = .ok (custody', received) ∧
      received < amount :=
  ⟨1000, 1000, 10, 0, 990, by omega, by omega, by unfold transferLockWithFee; simp,
   by unfold releaseInboundUnlockWithFee; simp, by omega⟩
/-- **Theorem 7 (`initialize.rs:49`, `TokenRiskProfile`) — Token-2022 `PermanentDelegate` Counterexample**. -/
theorem counterexample_permanentDelegate_insolvency :
    ∃ (m : Mint) (custodyBal liabilities delegateDebit : Nat),
      RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate ∧
      custodyBal ≥ liabilities ∧ delegateDebit ≤ custodyBal ∧
      custodyBal - delegateDebit < liabilities :=
  let m : Mint := { mintAuthority := some 10, supply := 1000, decimals := 6, isInitialized := true,
                    freezeAuthority := none, programKind := .token2022,
                    extensions := { permanentDelegate := some 99 } }
  ⟨m, 1000, 1000, 100, rfl, by omega, by omega, by omega⟩
/-! ### Part 5: Full NTT Locking Transition System & 3 Universal First-Principles Laws -/
def totalPending : List (Pubkey × Nat) → Nat
  | [] => 0 | (_, a) :: xs => a + totalPending xs
def lookupPending (u : Pubkey) : List (Pubkey × Nat) → Nat
  | [] => 0 | (k, a) :: xs => (if k = u then a else 0) + lookupPending u xs
def clearPending (u : Pubkey) : List (Pubkey × Nat) → List (Pubkey × Nat)
  | [] => [] | (k, a) :: xs => if k = u then clearPending u xs else (k, a) :: clearPending u xs
private theorem totalPending_clear_add (u : Pubkey) :
    ∀ xs, totalPending (clearPending u xs) + lookupPending u xs = totalPending xs
  | [] => rfl
  | (k, a) :: xs => by
      have ih := totalPending_clear_add u xs
      by_cases h : k = u <;> simp [clearPending, lookupPending, totalPending, h] <;> omega
private theorem lookupPending_le_total (u : Pubkey) (xs : List (Pubkey × Nat)) :
    lookupPending u xs ≤ totalPending xs := by have h := totalPending_clear_add u xs; omega
private theorem lookupPending_clear (u x : Pubkey) :
    ∀ xs, lookupPending x (clearPending u xs) = if x = u then 0 else lookupPending x xs
  | [] => by simp [clearPending, lookupPending]
  | (k, a) :: xs => by
      have ih := lookupPending_clear u x xs
      by_cases hku : k = u
      · by_cases hxu : x = u
        · subst hxu; simp [clearPending, hku, ih]
        · have hkx : ¬ (u = x) := fun h => hxu h.symm
          simp [clearPending, lookupPending, hku, hxu, hkx, ih]
      · by_cases hxu : x = u
        · subst hxu; simp [clearPending, lookupPending, hku, ih]
        · simp [clearPending, lookupPending, hku, hxu, ih]
structure NttState where
  paused        : Bool
  clock         : Nat
  custodyBal    : Nat
  outboxRL      : RateLimitState
  inboxRL       : RateLimitState
  userBal       : Pubkey → Nat
  outboundClaim : Pubkey → Nat
  pending       : List (Pubkey × Nat)
  deriving Inhabited
inductive NttAction where
  | transferLock (user : Pubkey) (amount : Nat) (shouldQueue : Bool)
  | redeemApprove (user : Pubkey) (amount : Nat)
  | releaseInboundUnlock (user : Pubkey)
  | advanceClock (dt : Nat) | setPaused (p : Bool)
  deriving DecidableEq, Repr
def nttInit (s : NttState) : Prop :=
  s.paused = false ∧ s.custodyBal = 0 ∧ rateLimitInv s.outboxRL ∧ rateLimitInv s.inboxRL ∧
  s.pending = [] ∧ (∀ u, s.outboundClaim u = 0)
def nttInv (s : NttState) : Prop :=
  rateLimitInv s.outboxRL ∧ rateLimitInv s.inboxRL ∧ s.custodyBal ≥ totalPending s.pending
def nttStep (s : NttState) (a : NttAction) : RuntimeResult NttState :=
  match a with
  | .transferLock u amt shouldQueue =>
      if s.paused then .error (.ProgramError 1)
      else if s.userBal u < amt then .error (.ProgramError 2)
      else match consumeOrDelay s.outboxRL s.clock amt with
        | .consumed now nextOut =>
            .ok { s with
              custodyBal := s.custodyBal + amt, outboxRL := nextOut,
              inboxRL := refillRateLimit s.inboxRL now amt,
              userBal := fun x => if x = u then s.userBal u - amt else s.userBal x,
              outboundClaim := fun x => if x = u then s.outboundClaim u + amt else s.outboundClaim x }
        | .delayed _ nextOut =>
            if !shouldQueue then .error (.ProgramError 3)
            else .ok { s with
              custodyBal := s.custodyBal + amt, outboxRL := nextOut,
              userBal := fun x => if x = u then s.userBal u - amt else s.userBal x,
              outboundClaim := fun x => if x = u then s.outboundClaim u + amt else s.outboundClaim x }
  | .redeemApprove u amt =>
      if s.outboundClaim u < amt then .error (.ProgramError 4)
      else if s.custodyBal < totalPending s.pending + amt then .error (.ProgramError 5)
      else match consumeOrDelay s.inboxRL s.clock amt with
        | .consumed now nextIn =>
            .ok { s with
              outboxRL := refillRateLimit s.outboxRL now amt, inboxRL := nextIn,
              outboundClaim := fun x => if x = u then s.outboundClaim u - amt else s.outboundClaim x,
              pending := (u, amt) :: s.pending }
        | .delayed _ nextIn =>
            .ok { s with
              inboxRL := nextIn,
              outboundClaim := fun x => if x = u then s.outboundClaim u - amt else s.outboundClaim x,
              pending := (u, amt) :: s.pending }
  | .releaseInboundUnlock u =>
      if s.paused then .error (.ProgramError 1)
      else let claim := lookupPending u s.pending
        if claim = 0 then .error (.ProgramError 6)
        else if s.custodyBal < claim then .error (.ProgramError 7)
        else .ok { s with
          custodyBal := s.custodyBal - claim,
          userBal := fun x => if x = u then s.userBal u + claim else s.userBal x,
          pending := clearPending u s.pending }
  | .advanceClock dt => .ok { s with clock := s.clock + dt }
  | .setPaused p     => .ok { s with paused := p }
def nttIsPermissionless : NttAction → Prop | .setPaused _ => False | _ => True
def nttNetValue (u : Pubkey) (s : NttState) : Nat :=
  s.userBal u + s.outboundClaim u + lookupPending u s.pending
def nttEco : DeFiEcosystem NttState NttAction := {
  sys := { init := nttInit, step := nttStep }, isPermissionless := nttIsPermissionless,
  netValue := nttNetValue,
  vaultBal := fun s v => if v = CUSTODY_VAULT then s.custodyBal else 0,
  vaultLiabilities := fun s v => if v = CUSTODY_VAULT then totalPending s.pending else 0,
  maturedClaim := fun u v s => if v = CUSTODY_VAULT then lookupPending u s.pending else 0,
  receivedValue := fun u s s' => s'.userBal u - s.userBal u
}
private theorem nttInit_implies_inv : ∀ s, nttInit s → nttInv s := by
  intro s ⟨_, _, hO, hI, hP, _⟩; exact ⟨hO, hI, by simp [hP, totalPending]⟩
private theorem nttStep_preserves_inv : ∀ s a s', nttInv s → nttStep s a = .ok s' → nttInv s' := by
  intro s a s' ⟨hO, hI, hSolv⟩ hStep
  cases a with
  | transferLock u amt sq =>
      unfold nttStep at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hRL := rateLimit_ops_preserve_inv s.outboxRL s.clock amt s.outboxRL.limit hO hO.1
      cases hC : consumeOrDelay s.outboxRL s.clock amt with
      | consumed now nextOut =>
          simp only [hC, Except.ok.injEq] at hStep; subst hStep; rw [hC] at hRL
          exact ⟨hRL.1, (rateLimit_ops_preserve_inv s.inboxRL now amt s.inboxRL.limit hI hI.1).2.1,
                 by dsimp; omega⟩
      | delayed _ nextOut =>
          simp only [hC] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; cases hStep
          rw [hC] at hRL; exact ⟨hRL.1, hI, by dsimp; omega⟩
  | redeemApprove u amt =>
      unfold nttStep at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hs, hStep⟩
      have hRL := rateLimit_ops_preserve_inv s.inboxRL s.clock amt s.inboxRL.limit hI hI.1
      cases hC : consumeOrDelay s.inboxRL s.clock amt with
      | consumed now nextIn =>
          simp only [hC, Except.ok.injEq] at hStep; subst hStep; rw [hC] at hRL
          exact ⟨(rateLimit_ops_preserve_inv s.outboxRL now amt s.outboxRL.limit hO hO.1).2.1,
                 hRL.1, by simp [totalPending]; omega⟩
      | delayed _ nextIn =>
          simp only [hC, Except.ok.injEq] at hStep; subst hStep; rw [hC] at hRL
          exact ⟨hO, hRL.1, by simp [totalPending]; omega⟩
  | releaseInboundUnlock u =>
      unfold nttStep at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; cases hStep
      have hSum := totalPending_clear_add u s.pending; exact ⟨hO, hI, by dsimp; omega⟩
  | advanceClock _ => unfold nttStep at hStep; cases hStep; exact ⟨hO, hI, hSolv⟩
  | setPaused _    => unfold nttStep at hStep; cases hStep; exact ⟨hO, hI, hSolv⟩
/-- **Theorem 8 (Law I — `NoRiskFreeExtraction`)**. -/
theorem ntt_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction nttEco attacker := by
  have hReach : ∀ s, Reachable nttEco.sys s → nttInv s :=
    inductive_invariant nttEco.sys nttInv nttInit_implies_inv nttStep_preserves_inv
  apply noRiskFreeExtraction_of_step nttEco nttInv attacker hReach nttStep_preserves_inv
  intro s a s' _ hPerm hStep; change nttStep s a = .ok s' at hStep
  cases a with
  | setPaused _ => exact False.elim hPerm
  | advanceClock _ => unfold nttStep at hStep; cases hStep; exact Nat.le_refl _
  | transferLock u amt sq =>
      unfold nttStep at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hb, hStep⟩
      cases hC : consumeOrDelay s.outboxRL s.clock amt with
      | consumed _ _ =>
          simp only [hC, Except.ok.injEq] at hStep; subst hStep
          change nttNetValue attacker _ ≤ nttNetValue attacker s
          unfold nttNetValue; dsimp; by_cases ha : attacker = u <;> simp [ha] <;> omega
      | delayed _ _ =>
          simp only [hC] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; cases hStep
          change nttNetValue attacker _ ≤ nttNetValue attacker s
          unfold nttNetValue; dsimp; by_cases ha : attacker = u <;> simp [ha] <;> omega
  | redeemApprove u amt =>
      unfold nttStep at hStep
      rcases ite_err_eq_ok hStep with ⟨hc, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hC : consumeOrDelay s.inboxRL s.clock amt with
      | consumed _ _ =>
          simp only [hC, Except.ok.injEq] at hStep; subst hStep
          change nttNetValue attacker _ ≤ nttNetValue attacker s
          unfold nttNetValue; dsimp; simp only [lookupPending]
          by_cases ha : attacker = u
          · subst ha; simp; omega
          · have hne : ¬ (u = attacker) := fun h => ha h.symm; simp [ha, hne]
      | delayed _ _ =>
          simp only [hC, Except.ok.injEq] at hStep; subst hStep
          change nttNetValue attacker _ ≤ nttNetValue attacker s
          unfold nttNetValue; dsimp; simp only [lookupPending]
          by_cases ha : attacker = u
          · subst ha; simp; omega
          · have hne : ¬ (u = attacker) := fun h => ha h.symm; simp [ha, hne]
  | releaseInboundUnlock u =>
      unfold nttStep at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; cases hStep
      change nttNetValue attacker _ ≤ nttNetValue attacker s
      unfold nttNetValue; dsimp; rw [lookupPending_clear u attacker s.pending]
      by_cases ha : attacker = u <;> simp [ha] <;> omega
/-- **Theorem 9 (Law II — `GlobalVaultSolvency`)**. -/
theorem ntt_law2_global_vault_solvency : GlobalVaultSolvency nttEco := by
  apply globalVaultSolvency_of_inv nttEco nttInv nttInit_implies_inv nttStep_preserves_inv
  intro s v ⟨_, _, hSolv⟩
  show (if v = CUSTODY_VAULT then s.custodyBal else 0) ≥
       (if v = CUSTODY_VAULT then totalPending s.pending else 0)
  by_cases hv : v = CUSTODY_VAULT <;> simp [hv, hSolv]
/-- **Theorem 10 (Law III — `VaultLiveness`)**. -/
theorem ntt_law3_vault_liveness : VaultLiveness nttEco (fun s => s.paused = false) := by
  apply vaultLiveness_of_inv nttEco nttInv (fun s => s.paused = false)
    nttInit_implies_inv nttStep_preserves_inv
  intro s u v ⟨_, _, hSolv⟩ hUnp hPos
  change (if v = CUSTODY_VAULT then lookupPending u s.pending else 0) > 0 at hPos
  by_cases hv : v = CUSTODY_VAULT
  · simp only [hv, ↓reduceIte] at hPos
    have hLe : lookupPending u s.pending ≤ s.custodyBal :=
      Nat.le_trans (lookupPending_le_total u s.pending) hSolv
    refine ⟨.releaseInboundUnlock u,
            { s with
              custodyBal := s.custodyBal - lookupPending u s.pending,
              userBal := fun x => if x = u then s.userBal u + lookupPending u s.pending else s.userBal x,
              pending := clearPending u s.pending },
            trivial, ?_, ?_⟩
    · change nttStep s (.releaseInboundUnlock u) = _; unfold nttStep
      have hNe0 : lookupPending u s.pending ≠ 0 := by omega
      have hNotLt : ¬ (s.custodyBal < lookupPending u s.pending) := by omega
      simp [hUnp, hNe0, hNotLt]
    · simp [nttEco, hv]
  · simp [hv] at hPos
end Solana.Protocols.WormholeNtt
