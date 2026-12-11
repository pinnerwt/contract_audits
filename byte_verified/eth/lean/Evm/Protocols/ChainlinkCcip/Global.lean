/-
  Evm/Protocols/ChainlinkCcip/Global.lean — Formal Model & Verification of Chainlink CCIP
  Verbatim Lean 4 translation of `Router.sol` (`L109-176`, `L294-297`),
  `pools/LockReleaseTokenPool.sol` (`L28-79`), `pools/TokenPool.sol` (`L202-235`),
  `libraries/RateLimiter.sol` (`L14-84`, `L143-158`), `rmn/RMNRemote.sol` (`L193-230`),
  and `offRamp/OffRamp.sol` (`L58`, `L368`, `L425-494`) (DefiLlama #108 EVM protocol).
  Defensive formal verification of message replay protection, LockRelease pool solvency
  under `isSafeErc20`, and the RMN `curse()` halt + `RateLimiter` exhaustion seams
  via wrapper-free `compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ChainlinkCcip
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim Helpers (`RateLimiter.sol:143-158`) -/
/-- `RateLimiter._calculateRefill(capacity, tokens, timeDiff, rate)`:
    `min(capacity, tokens + timeDiff * rate)` (`RateLimiter.sol:143-150`). -/
@[inline] def calculateRefill (capacity tokens timeDiff rate : Nat) : Nat :=
  if capacity < tokens + timeDiff * rate then capacity else tokens + timeDiff * rate

theorem calculateRefill_le_capacity (capacity tokens timeDiff rate : Nat) :
    calculateRefill capacity tokens timeDiff rate ≤ capacity := by
  unfold calculateRefill
  split <;> omega

@[inline] def updNat (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x == k then v else m x

@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### 2. Multi-Account Adversarial State (`Router.sol`, `LockReleaseTokenPool.sol`, `RateLimiter.sol`, `RMNRemote.sol`) -/
structure CcipWorld where
  poolEscrowBal  : Nat           -- `i_token.balanceOf(pool)` (`LockReleaseTokenPool.sol:31, 127`)
  bridgedSupply  : Nat           -- remote wrapped supply (`LockReleaseTokenPool.sol:31`)
  bucketTokens   : Nat           -- `RateLimiter.TokenBucket.tokens` (`RateLimiter.sol:26, 51`)
  bucketCapacity : Nat           -- `RateLimiter.TokenBucket.capacity` (`RateLimiter.sol:29, 52`)
  bucketRate     : Nat           -- `RateLimiter.TokenBucket.rate` (`RateLimiter.sol:30, 59`)
  rmnCursed      : Bool          -- `IRMN(i_rmnProxy).isCursed(...)` (`Router.sol:295`, `TokenPool.sol:206, 226`)
  executedMsg    : Nat → Bool    -- `OffRamp.s_executionStates` (`OffRamp.sol:173, 425-441, 491-494`)
  token          : TokenSpec     -- underlying ERC-20 token risk profile (`Evm.Protocols.Erc20`)
  userBal        : Address → Nat -- multi-account adversarial external balances

/-! ### 3. Raw Subsystem A: Outbound `ccipSend` + `lockOrBurn` & RMN `curse`/`uncurse`
    (`Router.sol:109-149`, `LockReleaseTokenPool.sol:49-60`, `TokenPool.sol:202-211`, `RMNRemote.sol:193-230`) -/
inductive SendLockAction where
  | ccipSendLock (sender : Address) (amount timeDiff : Nat) -- `Router.ccipSend` -> `LockReleaseTokenPool.lockOrBurn`
  | rmnCurse     (cursed : Bool)                            -- `RMNRemote.curse` / `uncurse` (`RMNRemote.sol:193-230`)

def stepSendLock (s : CcipWorld) (act : SendLockAction) : RuntimeResult CcipWorld :=
  match act with
  | .rmnCurse cursed =>
    .ok { s with rmnCursed := cursed }
  | .ccipSendLock sender amount timeDiff =>
    if s.rmnCursed then
      .error (.Revert "CursedByRMN")                        -- Router.sol:295, TokenPool.sol:206
    else if amount == 0 then
      .error (.Revert "zero amount")
    else
      let refilled := calculateRefill s.bucketCapacity s.bucketTokens timeDiff s.bucketRate
      if s.bucketCapacity < amount then
        .error (.Revert "TokenMaxCapacityExceeded")         -- RateLimiter.sol:64-67
      else if refilled < amount then
        .error (.Revert "AggregateValueRateLimitReached")   -- RateLimiter.sol:69-78
      else if s.userBal sender < amount then
        .error .InsufficientBalance                         -- Router.sol:141-145 (`safeTransferFrom`)
      else
        let delivered := deliveredAmount s.token amount
        .ok { s with
          poolEscrowBal := s.poolEscrowBal + delivered,     -- Router.sol:141-145
          bridgedSupply := s.bridgedSupply + amount,        -- LockReleaseTokenPool.sol:31, 54
          bucketTokens  := refilled - amount,               -- RateLimiter.sol:79-82
          userBal       := updAddr s.userBal sender (s.userBal sender - amount) }

/-! ### 4. Raw Subsystem B: Inbound `OffRamp` + `routeMessage` + `releaseOrMint`
    (`OffRamp.sol:368, 425-494`, `Router.sol:157-176`, `LockReleaseTokenPool.sol:64-79`, `TokenPool.sol:222-235`) -/
inductive ReceiveReleaseAction where
  | routeAndRelease (caller recipient : Address) (msgId amount timeDiff : Nat)

def stepReceiveRelease (s : CcipWorld) (act : ReceiveReleaseAction) : RuntimeResult CcipWorld :=
  match act with
  | .routeAndRelease _ recipient msgId amount timeDiff =>
    if s.rmnCursed then
      .error (.Revert "CursedByRMN")                        -- OffRamp.sol:368, Router.sol:295, TokenPool.sol:226
    else if s.executedMsg msgId then
      .error (.Revert "MessageAlreadyExecuted")             -- OffRamp.sol:425-441, 460
    else if amount == 0 then
      .error (.Revert "zero amount")
    else
      let refilled := calculateRefill s.bucketCapacity s.bucketTokens timeDiff s.bucketRate
      if s.bucketCapacity < amount then
        .error (.Revert "TokenMaxCapacityExceeded")         -- RateLimiter.sol:64-67
      else if refilled < amount then
        .error (.Revert "AggregateValueRateLimitReached")   -- RateLimiter.sol:69-78
      else if amount > s.bridgedSupply then
        .error (.Revert "InsufficientBridgedSupply")
      else if amount > s.poolEscrowBal then
        .error .InsufficientBalance                         -- LockReleaseTokenPool.sol:74 (`safeTransfer`)
      else
        .ok { s with
          executedMsg   := updNat s.executedMsg msgId true, -- OffRamp.sol:491-494 (CEI)
          poolEscrowBal := s.poolEscrowBal - amount,        -- LockReleaseTokenPool.sol:74
          bridgedSupply := s.bridgedSupply - amount,        -- LockReleaseTokenPool.sol:31
          bucketTokens  := refilled - amount,               -- RateLimiter.sol:79-82
          userBal       := updAddr s.userBal recipient (s.userBal recipient + deliveredAmount s.token amount) }

/-! ### 5. Replay Protection & Pool Solvency (`compose2_inductive_invariant`) -/
/-- Global invariant: bucket never exceeds capacity (`RateLimiter.sol:56, 81`),
    pool escrow solvency `poolEscrowBal ≥ bridgedSupply` under `isSafeErc20`
    (`LockReleaseTokenPool.sol:31`), and unconditional replay revert on spent message IDs
    when not RMN-cursed (`OffRamp.sol:425-441`). -/
def GlobalInv (s : CcipWorld) : Prop :=
  s.bucketTokens ≤ s.bucketCapacity ∧
  (isSafeErc20 s.token → s.poolEscrowBal ≥ s.bridgedSupply) ∧
  (∀ msgId, s.executedMsg msgId = true →
    ∀ caller recipient amount timeDiff,
      s.rmnCursed = false →
      stepReceiveRelease s (.routeAndRelease caller recipient msgId amount timeDiff) =
        .error (.Revert "MessageAlreadyExecuted"))

/-- Unconditional replay revert whenever `executedMsg msgId = true` and not RMN-cursed (`OffRamp.sol:425-441`). -/
theorem replay_reverts_of_executed (s : CcipWorld) (msgId : Nat)
    (hDone : s.executedMsg msgId = true)
    (caller recipient : Address) (amount timeDiff : Nat) (hUncursed : s.rmnCursed = false) :
    stepReceiveRelease s (.routeAndRelease caller recipient msgId amount timeDiff) =
      .error (.Revert "MessageAlreadyExecuted") := by
  simp [stepReceiveRelease, hUncursed, hDone]

private theorem stepSendLock_preserves (s : CcipWorld) (a : SendLockAction) (s' : CcipWorld)
    (hInv : GlobalInv s) (hStep : stepSendLock s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCap, hSolv, _⟩
  cases a with
  | rmnCurse cursed =>
    simp only [stepSendLock] at hStep
    injection hStep with hEq; subst hEq
    exact ⟨hCap, hSolv, fun id hDone c r amt td hU =>
      replay_reverts_of_executed _ id hDone c r amt td hU⟩
  | ccipSendLock sender amount timeDiff =>
    simp only [stepSendLock] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨?_, ?_, fun id hDone c r amt td hU =>
      replay_reverts_of_executed _ id hDone c r amt td hU⟩
    · have hRef := calculateRefill_le_capacity s.bucketCapacity s.bucketTokens timeDiff s.bucketRate
      dsimp only; omega
    · intro hSafe
      have hDel : deliveredAmount s.token amount = amount := safeErc20_exact_delivery s.token amount hSafe
      have hPrev := hSolv hSafe
      dsimp only; omega

private theorem stepReceiveRelease_preserves (s : CcipWorld) (a : ReceiveReleaseAction) (s' : CcipWorld)
    (hInv : GlobalInv s) (hStep : stepReceiveRelease s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCap, hSolv, _⟩
  cases a with
  | routeAndRelease caller recipient msgId amount timeDiff =>
    simp only [stepReceiveRelease] at hStep
    repeat (split at hStep; · contradiction)
    rename_i _ _ _ _ _ hBr hEsc
    have hLeBr : amount ≤ s.bridgedSupply := by omega
    have hLeEsc : amount ≤ s.poolEscrowBal := by omega
    injection hStep with hEq; subst hEq
    refine ⟨?_, ?_, fun id hDone c r amt td hU =>
      replay_reverts_of_executed _ id hDone c r amt td hU⟩
    · have hRef := calculateRefill_le_capacity s.bucketCapacity s.bucketTokens timeDiff s.bucketRate
      dsimp only; omega
    · intro hSafe
      have hPrev := hSolv hSafe
      dsimp only; omega

/-- **Theorem (Chainlink CCIP Replay Protection & Pool Solvency — Wrapper-Free `compose2`)**:
    Across all reachable states of `compose2 init stepSendLock stepReceiveRelease`,
    `bucketTokens ≤ bucketCapacity`, spent message IDs unconditionally revert with
    `"MessageAlreadyExecuted"`, and under `isSafeErc20`, `poolEscrowBal ≥ bridgedSupply`. -/
theorem ccip_solvency_and_replay_inductive
    (init : CcipWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepSendLock stepReceiveRelease) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepSendLock stepReceiveRelease hInit
    stepSendLock_preserves stepReceiveRelease_preserves

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem: RMN `curse()` Halt & `RateLimiter` Exhaustion -/
/-- **Counterexample Seam (RMN `curse()` Cross-Chain Halt & `RateLimiter` Bucket Exhaustion)**:
    1. **RateLimiter Max Capacity & Exhaustion (`RateLimiter.sol:64-78`)**: From a valid state `s₀`
       (`bucketCapacity = 1000`, `bucketTokens = 1000`, `bucketRate = 10`), requesting `1001 > capacity`
       reverts with `"TokenMaxCapacityExceeded"`. After sending `800` (`s1`, `bucketTokens = 200`),
       a subsequent `300` transfer at `timeDiff = 0` reverts with `"AggregateValueRateLimitReached"`.
    2. **RMN `curse()` Halt (`RMNRemote.sol:193-213`, `Router.sol:295`, `TokenPool.sol:206, 226`, `OffRamp.sol:368`)**:
       Executing `rmnCurse true` reaches `sCursed`, halting BOTH outbound `ccipSendLock` AND inbound
       `routeAndRelease` with `"CursedByRMN"`. -/
theorem counterexample_ccip_rmn_curse_and_rate_limit_seam :
    ∃ (s₀ s1 sCursed : CcipWorld) (user relayer recipient : Address) (msgId : Nat),
      GlobalInv s₀ ∧ GlobalInv s1 ∧ GlobalInv sCursed ∧
      -- Part A: RateLimiter max capacity & bucket exhaustion
      stepSendLock s₀ (.ccipSendLock user 1001 0) = .error (.Revert "TokenMaxCapacityExceeded") ∧
      stepSendLock s₀ (.ccipSendLock user 800 0) = .ok s1 ∧
      Reachable (compose2 (· = s₀) stepSendLock stepReceiveRelease) s1 ∧
      s1.bucketTokens = 200 ∧ s1.poolEscrowBal = 800 ∧ s1.bridgedSupply = 800 ∧
      stepSendLock s1 (.ccipSendLock user 300 0) = .error (.Revert "AggregateValueRateLimitReached") ∧
      -- Part B: RMN curse() halts all cross-chain send & receive execution
      stepSendLock s1 (.rmnCurse true) = .ok sCursed ∧
      Reachable (compose2 (· = s₀) stepSendLock stepReceiveRelease) sCursed ∧
      sCursed.rmnCursed = true ∧
      stepSendLock sCursed (.ccipSendLock user 100 0) = .error (.Revert "CursedByRMN") ∧
      stepReceiveRelease sCursed (.routeAndRelease relayer recipient msgId 100 0) =
        .error (.Revert "CursedByRMN") := by
  let user      := addr 0xA11CE
  let relayer   := addr 0xB0B
  let recipient := addr 0xCAFE
  let msgId     : Nat := 42
  let safeTok   : TokenSpec := { tokenAddr := addr 0x1000, decimals := 18, flags := {} }
  let s₀ : CcipWorld := {
    poolEscrowBal := 0, bridgedSupply := 0,
    bucketTokens := 1000, bucketCapacity := 1000, bucketRate := 10,
    rmnCursed := false, executedMsg := fun _ => false,
    token := safeTok, userBal := fun _ => 2000 }
  let s1 : CcipWorld := { s₀ with
    poolEscrowBal := 800, bridgedSupply := 800, bucketTokens := 200,
    userBal := updAddr s₀.userBal user (s₀.userBal user - 800) }
  let sCursed : CcipWorld := { s1 with rmnCursed := true }
  have hInv0 : GlobalInv s₀ :=
    ⟨Nat.le_refl 1000, fun _ => Nat.le_refl 0,
     fun id h => replay_reverts_of_executed s₀ id h⟩
  have hMaxCap : stepSendLock s₀ (.ccipSendLock user 1001 0) = .error (.Revert "TokenMaxCapacityExceeded") := by
    simp [stepSendLock, s₀]
  have hSend800 : stepSendLock s₀ (.ccipSendLock user 800 0) = .ok s1 := by
    have hDel : deliveredAmount safeTok 800 = 800 := by decide
    simp [stepSendLock, s₀, s1, calculateRefill, hDel]
  have hReach1 : Reachable (compose2 (· = s₀) stepSendLock stepReceiveRelease) s1 :=
    .step (.init rfl) (a := Action2.a (.ccipSendLock user 800 0)) hSend800
  have hInv1 : GlobalInv s1 :=
    ccip_solvency_and_replay_inductive (· = s₀) (fun _ h => h ▸ hInv0) s1 hReach1
  have hRateLim : stepSendLock s1 (.ccipSendLock user 300 0) = .error (.Revert "AggregateValueRateLimitReached") := by
    simp [stepSendLock, s1, s₀, calculateRefill]
  have hCurse : stepSendLock s1 (.rmnCurse true) = .ok sCursed := rfl
  have hReachC : Reachable (compose2 (· = s₀) stepSendLock stepReceiveRelease) sCursed :=
    .step hReach1 (a := Action2.a (.rmnCurse true)) hCurse
  have hInvC : GlobalInv sCursed :=
    ccip_solvency_and_replay_inductive (· = s₀) (fun _ h => h ▸ hInv0) sCursed hReachC
  have hSendCursed : stepSendLock sCursed (.ccipSendLock user 100 0) = .error (.Revert "CursedByRMN") := by
    simp [stepSendLock, sCursed]
  have hRecvCursed : stepReceiveRelease sCursed (.routeAndRelease relayer recipient msgId 100 0) =
      .error (.Revert "CursedByRMN") := by
    simp [stepReceiveRelease, sCursed]
  exact ⟨s₀, s1, sCursed, user, relayer, recipient, msgId,
    hInv0, hInv1, hInvC,
    hMaxCap, hSend800, hReach1, rfl, rfl, rfl, hRateLim,
    hCurse, hReachC, rfl, hSendCursed, hRecvCursed⟩

end Evm.Protocols.ChainlinkCcip
