/-
  Solana/Protocols/DualStakingOptions/Global.lean — Formal Security Verification of Dual Finance Staking Options
  Program: `staking_options` (`4yx1NJ4Vqf2zT1oVLk4SySBhhDJXmXFt88ncm4gPxtL7`, Anchor 0.27.0, classic SPL Token)
  Note: Workspace `Cargo.toml` omits `[profile.release] overflow-checks = true`, though protocol math uses `checked_*`.
  Findings proved as concrete Lean 4 counterexamples:
    1. HIGH (Law III & Escrow Theft): `instructions/modify_expiration.rs:6-48` + `withdraw.rs:92-191` —
       `modify_expiration` checks `user_so_account.amount == option_mint.supply` but omits `reverse_option_mint.supply == 0`.
       After users call `exercise_reversible` (burning `option_mint` to 0 and minting `reverse_option_mint`),
       `state.authority` can force `option_expiration = 0`, permanently freezing `reverse_exercise` and draining `quote_vault`.
    2. MEDIUM (Access-Control): `instructions/withdraw.rs:228-254` —
       `WithdrawAll` omits `quote_account.key() == state.quote_account`, allowing `state.authority` to redirect quote proceeds.
    3. MEDIUM (Law III Permanent Freeze): `instructions/withdraw.rs:146-150` —
       `total_quote_tokens.checked_mul(fee_bps)` uses `u64` (not `u128`) with no partial-withdraw path,
       permanently freezing `quote_vault` when `quote_vault.amount > u64::MAX / fee_bps`.
    4. LOW (Accounting / Config): `instructions/issue.rs:9-35` & `config.rs:33` —
       `options_available` subtracts raw `amount` while minting `amount / lot_size` lots (stranding `amount % lot_size`
       until expiration), and `lot_size == 0` is unvalidated in `config*`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.DualStakingOptions
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def U64_MAX : Nat := 18446744073709551615
def FEE_DENOM_EXERCISE : Nat := 1000
def FEE_NUM_EXERCISE : Nat := 35
def FEE_DENOM_BPS : Nat := 10000
def BASE_VAULT_KEY : Pubkey := 4001
def QUOTE_VAULT_KEY : Pubkey := 4002
inductive SoError where
  | wrongMint | expired | notYetExpired | invalidState | invalidVault | invalidMint
  | incorrectFeeAccount | notEnoughTokens | incorrectAuthority | tooManyStrikes
  | invalidExpiration | invalidName | mathOverflow
  deriving DecidableEq, Repr
abbrev SoResult (α : Type) := Except SoError α
private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {b : Except ε α} {v : α}
    (h : (if c then .error e else b) = .ok v) : ¬c ∧ b = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
/-! ### Part 1: Exact 1:1 Fee & Lot Arithmetic (`exercise.rs`, `withdraw.rs`, `issue.rs`) -/
/-- `instructions/exercise.rs:31-40`: `fee = payment * 35 / 1000` (in `u64`). -/
def calcExerciseFeeU64 (payment : Nat) (isExempt : Bool) : SoResult Nat :=
  if isExempt then .ok 0
  else if payment * FEE_NUM_EXERCISE > U64_MAX then .error .mathOverflow
  else .ok ((payment * FEE_NUM_EXERCISE) / FEE_DENOM_EXERCISE)
/-- `instructions/withdraw.rs:137-151`: `fee = total_quote_tokens * fee_bps / 10_000` (in `u64`). -/
def calcWithdrawAllFeeU64 (totalQuote feeBps : Nat) (isExempt : Bool) : SoResult Nat :=
  if isExempt then .ok 0
  else if feeBps > FEE_DENOM_BPS then .error .mathOverflow
  else if totalQuote * feeBps > U64_MAX then .error .mathOverflow
  else .ok ((totalQuote * feeBps) / FEE_DENOM_BPS)
/-- Remediated `u128` fee calculation for `withdraw_all` (never overflows for any `u64` balance). -/
def calcWithdrawAllFeeSafe (totalQuote feeBps : Nat) (isExempt : Bool) : SoResult Nat :=
  if isExempt then .ok 0
  else if feeBps > FEE_DENOM_BPS then .error .mathOverflow
  else .ok ((totalQuote * feeBps) / FEE_DENOM_BPS)
/-- `instructions/issue.rs:9`: `amount_lots = amount.checked_div(lot_size)`. -/
def calcIssueLots (amount lotSize : Nat) : SoResult Nat :=
  if lotSize = 0 then .error .mathOverflow else .ok (amount / lotSize)
theorem calcExerciseFeeU64_le {payment fee : Nat} {ex : Bool}
    (hOk : calcExerciseFeeU64 payment ex = .ok fee) : fee ≤ payment := by
  unfold calcExerciseFeeU64 at hOk; cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    have ⟨_, hEq⟩ := ite_err_eq_ok hOk; injection hEq with hEq; subst hEq
    calc (payment * 35) / 1000
        ≤ (payment * 1000) / 1000 := Nat.div_le_div_right (Nat.mul_le_mul_left payment (by decide))
      _ = payment := Nat.mul_div_cancel payment (by decide : 0 < 1000)
  · simp at hOk; omega
theorem calcWithdrawAllFeeSafe_le {totalQuote feeBps fee : Nat} {ex : Bool}
    (hOk : calcWithdrawAllFeeSafe totalQuote feeBps ex = .ok fee) : fee ≤ totalQuote := by
  unfold calcWithdrawAllFeeSafe at hOk; cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    have ⟨hLe, hEq⟩ := ite_err_eq_ok hOk; injection hEq with hEq; subst hEq
    have hBps : feeBps ≤ 10000 := Nat.not_lt.mp hLe
    calc (totalQuote * feeBps) / 10000
        ≤ (totalQuote * 10000) / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_left totalQuote hBps)
      _ = totalQuote := Nat.mul_div_cancel totalQuote (by decide : 0 < 10000)
  · simp at hOk; omega
theorem calcIssueLots_backing_le {amount lotSize lots : Nat}
    (hOk : calcIssueLots amount lotSize = .ok lots) : lots * lotSize ≤ amount := by
  unfold calcIssueLots at hOk
  have ⟨_, hEq⟩ := ite_err_eq_ok hOk; injection hEq with hEq; subst hEq
  exact Nat.div_mul_le_self amount lotSize
/-! ### Part 2: Counterexamples 1–4 (Vulnerabilities Proved in Lean 4) -/
structure ReversibleSoState where
  (authority configuredQuoteAccount : Pubkey)
  (now optionExpiration subscriptionPeriodEnd lotSize strike strikesLen
   optionsAvailable optionSupply reverseOptionSupply baseVault quoteVault
   aliceBase aliceQuote aliceOptions aliceReverseOptions authOptions authQuote feeQuote : Nat)
  closed : Bool
  deriving DecidableEq, Repr
/-- `instructions/exercise.rs:173-259` (`exercise_reversible`). -/
def stepExerciseReversible (s : ReversibleSoState) (amountLots : Nat) : SoResult ReversibleSoState :=
  if s.closed then .error .invalidState else if s.now > s.optionExpiration then .error .expired
  else if s.aliceOptions < amountLots ∨ s.aliceQuote < amountLots * s.strike ∨ s.baseVault < amountLots * s.lotSize then .error .notEnoughTokens
  else .ok { s with optionSupply := s.optionSupply - amountLots, reverseOptionSupply := s.reverseOptionSupply + amountLots, aliceOptions := s.aliceOptions - amountLots, aliceReverseOptions := s.aliceReverseOptions + amountLots, aliceQuote := s.aliceQuote - amountLots * s.strike, quoteVault := s.quoteVault + amountLots * s.strike, baseVault := s.baseVault - amountLots * s.lotSize, aliceBase := s.aliceBase + amountLots * s.lotSize }
/-- `instructions/exercise.rs:324-407` (`reverse_exercise`). -/
def stepReverseExercise (s : ReversibleSoState) (amountLots : Nat) : SoResult ReversibleSoState :=
  if s.closed then .error .invalidState else if s.now > s.optionExpiration then .error .expired
  else if s.aliceReverseOptions < amountLots ∨ s.quoteVault < amountLots * s.strike ∨ s.aliceBase < amountLots * s.lotSize then .error .notEnoughTokens
  else .ok { s with reverseOptionSupply := s.reverseOptionSupply - amountLots, optionSupply := s.optionSupply + amountLots, aliceReverseOptions := s.aliceReverseOptions - amountLots, aliceOptions := s.aliceOptions + amountLots, quoteVault := s.quoteVault - amountLots * s.strike, aliceQuote := s.aliceQuote + amountLots * s.strike, aliceBase := s.aliceBase - amountLots * s.lotSize, baseVault := s.baseVault + amountLots * s.lotSize }
/-- `instructions/modify_expiration.rs:6-48` (ACTUAL BUGGY CODE: omits `reverse_option_mint.supply == 0`). -/
def stepModifyExpirationBuggy (s : ReversibleSoState) (caller : Pubkey) (newExp : Nat) : SoResult ReversibleSoState :=
  if s.closed then .error .invalidState else if caller ≠ s.authority then .error .incorrectAuthority
  else if s.strikesLen ≠ 1 then .error .tooManyStrikes else if newExp > s.optionExpiration then .error .invalidExpiration
  else if s.authOptions ≠ s.optionSupply then .error .notEnoughTokens
  else .ok { s with optionExpiration := newExp, subscriptionPeriodEnd := min s.subscriptionPeriodEnd newExp }
/-- `instructions/withdraw.rs:92-191` (ACTUAL BUGGY CODE: omits `quote_account == state.quote_account`, `u64` mul). -/
def stepWithdrawAllBuggy (s : ReversibleSoState) (caller _destQuote : Pubkey) (feeBps : Nat) : SoResult ReversibleSoState :=
  if s.closed then .error .invalidState else if caller ≠ s.authority then .error .incorrectAuthority
  else if s.now ≤ s.subscriptionPeriodEnd then .error .notYetExpired
  else if s.now > s.optionExpiration then
    match calcWithdrawAllFeeU64 s.quoteVault feeBps false with
    | .error e => .error e
    | .ok fee => .ok { s with baseVault := 0, quoteVault := 0, authQuote := s.authQuote + (s.quoteVault - fee), feeQuote := s.feeQuote + fee, closed := true }
  else .ok { s with baseVault := s.baseVault - s.optionsAvailable, optionsAvailable := 0 }
/-- **COUNTEREXAMPLE 1 (HIGH — Law III `VaultLiveness` & Escrow Theft in `modify_expiration.rs:6-48`)**. -/
theorem counterexample_modify_expiration_rugs_reverse_options :
    let s0 : ReversibleSoState := {
      authority := 1, configuredQuoteAccount := 99, now := 500, optionExpiration := 1000,
      subscriptionPeriodEnd := 800, lotSize := 10, strike := 100, strikesLen := 1,
      optionsAvailable := 0, optionSupply := 100, reverseOptionSupply := 0,
      baseVault := 1000, quoteVault := 0, aliceBase := 0, aliceQuote := 10000,
      aliceOptions := 100, aliceReverseOptions := 0, authOptions := 0, authQuote := 0, feeQuote := 0, closed := false }
    ∃ s1 s2 s3,
      stepExerciseReversible s0 100 = .ok s1 ∧ stepModifyExpirationBuggy s1 1 0 = .ok s2 ∧
      stepReverseExercise s2 100 = .error .expired ∧ stepWithdrawAllBuggy s2 1 777 350 = .ok s3 ∧
      s2.aliceReverseOptions = 100 ∧ s3.quoteVault = 0 ∧ s3.authQuote = 9650 :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- **COUNTEREXAMPLE 2 (MEDIUM — `withdraw.rs:228-254` Unvalidated `quote_account`)**. -/
theorem counterexample_withdraw_all_redirects_quote_account :
    let s : ReversibleSoState := {
      authority := 1, configuredQuoteAccount := 99, now := 1001, optionExpiration := 1000,
      subscriptionPeriodEnd := 800, lotSize := 10, strike := 100, strikesLen := 1,
      optionsAvailable := 0, optionSupply := 0, reverseOptionSupply := 0,
      baseVault := 0, quoteVault := 10000, aliceBase := 0, aliceQuote := 0,
      aliceOptions := 0, aliceReverseOptions := 0, authOptions := 0, authQuote := 0, feeQuote := 0, closed := false }
    ∃ s', stepWithdrawAllBuggy s 1 777 350 = .ok s' ∧ (777 : Pubkey) ≠ s.configuredQuoteAccount ∧ s'.authQuote = 9650 :=
  ⟨_, rfl, by decide, rfl⟩
/-- **COUNTEREXAMPLE 3 (MEDIUM — Law III Permanent Freeze in `withdraw.rs:146-150`)**. -/
theorem counterexample_withdraw_all_u64_overflow_freezes_quote_vault :
    60000000000000000 ≤ U64_MAX ∧
    calcWithdrawAllFeeU64 60000000000000000 350 false = .error .mathOverflow :=
  ⟨by decide, rfl⟩
/-- **COUNTEREXAMPLE 4 (LOW — `issue.rs:9-35` Dust Stranding & `config.rs:33` Zero `lot_size`)**. -/
theorem counterexample_issue_dust_and_zero_lot_size :
    calcIssueLots 150 100 = .ok 1 ∧ 1 * 100 < 150 ∧ calcIssueLots 150 0 = .error .mathOverflow :=
  ⟨rfl, by decide, rfl⟩
/-! ### Part 3: Remediated Global Protocol Model & All 3 Universal First-Principles Laws -/
private def updateBal (f : Pubkey → Nat) (k : Pubkey) (v : Nat) : Pubkey → Nat :=
  fun x => if x = k then v else f x
def SumBound (f : Pubkey → Nat) (S : Nat) : Prop :=
  ∀ xs : List Pubkey, xs.Nodup → (xs.map f).sum ≤ S
private theorem sumBound_zero {f : Pubkey → Nat} (h : ∀ u, f u = 0) : SumBound f 0 := by
  intro xs hNd; induction xs with
  | nil => simp
  | cons x xs ih => rw [List.nodup_cons] at hNd; have := ih hNd.2; simp [h x]; omega
private theorem sumBound_single {f : Pubkey → Nat} {S : Nat} (h : SumBound f S) (u : Pubkey) : f u ≤ S := by
  simpa using h [u] (by simp)
private theorem sum_map_update_eq {f : Pubkey → Nat} {k : Pubkey} {v : Nat} :
    ∀ xs : List Pubkey, k ∉ xs → (xs.map (updateBal f k v)).sum = (xs.map f).sum
  | [], _ => rfl
  | x :: xs, hNot => by
      have hx : x ≠ k := fun h => hNot (h ▸ List.mem_cons_self)
      have hRest : k ∉ xs := fun h => hNot (List.mem_cons_of_mem x h)
      simp [updateBal, hx, sum_map_update_eq xs hRest]
private theorem sum_map_update_add_le {f : Pubkey → Nat} {k : Pubkey} {d : Nat} :
    ∀ xs : List Pubkey, xs.Nodup → (xs.map (updateBal f k (f k + d))).sum ≤ (xs.map f).sum + d
  | [], _ => by simp
  | x :: xs, hNd => by
      rw [List.nodup_cons] at hNd; rcases hNd with ⟨hNotIn, hNdXs⟩
      by_cases hxk : x = k
      · subst hxk; have hEq := sum_map_update_eq (f := f) (k := x) (v := f x + d) xs hNotIn
        simp only [List.map_cons, List.sum_cons, updateBal, ↓reduceIte, hEq]; omega
      · have ih := sum_map_update_add_le (f := f) (k := k) (d := d) xs hNdXs
        simp only [List.map_cons, List.sum_cons, updateBal, hxk, ↓reduceIte]; omega
private theorem sumBound_add {f : Pubkey → Nat} {S d : Nat} (h : SumBound f S) (k : Pubkey) :
    SumBound (updateBal f k (f k + d)) (S + d) := fun xs hNd => by
  have := sum_map_update_add_le (f := f) (k := k) (d := d) xs hNd; have := h xs hNd; omega
private theorem sum_map_update_sub_in {f : Pubkey → Nat} {k : Pubkey} {d : Nat} (hd : d ≤ f k) :
    ∀ xs : List Pubkey, xs.Nodup → k ∈ xs → (xs.map (updateBal f k (f k - d))).sum + d = (xs.map f).sum
  | [], _, hIn => by simp at hIn
  | x :: xs, hNd, hIn => by
      rw [List.nodup_cons] at hNd; rcases hNd with ⟨hNotIn, hNdXs⟩
      by_cases hxk : x = k
      · subst hxk; have hEq := sum_map_update_eq (f := f) (k := x) (v := f x - d) xs hNotIn
        simp only [List.map_cons, List.sum_cons, updateBal, ↓reduceIte, hEq]; omega
      · have hInXs : k ∈ xs := by simp [List.mem_cons] at hIn; exact hIn.resolve_left (Ne.symm hxk)
        have ih := sum_map_update_sub_in (f := f) (k := k) (d := d) hd xs hNdXs hInXs
        simp only [List.map_cons, List.sum_cons, updateBal, hxk, ↓reduceIte]; omega
private theorem sumBound_sub {f : Pubkey → Nat} {S d : Nat} (h : SumBound f S) (k : Pubkey) (hd : d ≤ f k) :
    SumBound (updateBal f k (f k - d)) (S - d) := fun xs hNd => by
  by_cases hIn : k ∈ xs
  · have := sum_map_update_sub_in (f := f) (k := k) (d := d) hd xs hNd hIn; have := h xs hNd; omega
  · have hEq := sum_map_update_eq (f := f) (k := k) (v := f k - d) xs hIn
    have hS := h (k :: xs) (List.nodup_cons.mpr ⟨hIn, hNd⟩); simp only [List.map_cons, List.sum_cons] at hS; omega
structure DualSoState where
  (authority issueAuthority configuredQuoteAccount : Pubkey)
  (now optionExpiration subscriptionPeriodEnd lotSize strike feeBps
   optionsAvailable optionSupply reverseOptionSupply baseVault quoteVault : Nat)
  (userBase userQuote userOptions userReverseOptions : Pubkey → Nat)
  closed : Bool
inductive DualSoAction where
  | addTokens (caller : Pubkey) (amount : Nat)
  | issue (caller recipient : Pubkey) (amount : Nat)
  | exercise (caller : Pubkey) (amountLots : Nat)
  | exerciseReversible (caller : Pubkey) (amountLots : Nat)
  | reverseExercise (caller : Pubkey) (amountLots : Nat)
  | modifyExpiration (caller : Pubkey) (newExp : Nat)
  | withdraw (caller : Pubkey)
  | withdrawAll (caller destQuote : Pubkey)
  | advanceTime (dt : Nat)
/-- Remediated transition function enforcing: (1) `reverseOptionSupply = 0` in `modifyExpiration`,
    (2) `destQuote = configuredQuoteAccount` and `u128` fee math in `withdrawAll`, (3) `lotSize > 0`. -/
def stepDualSo (s : DualSoState) (act : DualSoAction) : RuntimeResult DualSoState :=
  match act with
  | .addTokens caller amt =>
      if s.closed ∨ s.now > s.subscriptionPeriodEnd ∨ s.userBase caller < amt then .error (.ProgramError 1)
      else .ok { s with baseVault := s.baseVault + amt, optionsAvailable := s.optionsAvailable + amt, userBase := updateBal s.userBase caller (s.userBase caller - amt) }
  | .issue caller recipient amt =>
      if s.closed ∨ (caller ≠ s.authority ∧ caller ≠ s.issueAuthority) ∨ s.now > s.subscriptionPeriodEnd
         ∨ s.optionsAvailable < amt ∨ s.lotSize = 0 then .error (.ProgramError 2)
      else .ok { s with optionsAvailable := s.optionsAvailable - amt, optionSupply := s.optionSupply + amt / s.lotSize, userOptions := updateBal s.userOptions recipient (s.userOptions recipient + amt / s.lotSize) }
  | .exercise caller lots =>
      let payment := lots * s.strike; let baseOut := lots * s.lotSize
      if s.closed ∨ s.now > s.optionExpiration ∨ s.userOptions caller < lots ∨ s.optionSupply < lots
         ∨ s.userQuote caller < payment ∨ s.baseVault < baseOut then .error (.ProgramError 3)
      else .ok { s with optionSupply := s.optionSupply - lots, baseVault := s.baseVault - baseOut, userOptions := updateBal s.userOptions caller (s.userOptions caller - lots), userQuote := updateBal s.userQuote caller (s.userQuote caller - payment), userBase := updateBal s.userBase caller (s.userBase caller + baseOut) }
  | .exerciseReversible caller lots =>
      let payment := lots * s.strike; let baseOut := lots * s.lotSize
      if s.closed ∨ s.now > s.optionExpiration ∨ s.userOptions caller < lots ∨ s.optionSupply < lots
         ∨ s.userQuote caller < payment ∨ s.baseVault < baseOut then .error (.ProgramError 4)
      else .ok { s with optionSupply := s.optionSupply - lots, reverseOptionSupply := s.reverseOptionSupply + lots, baseVault := s.baseVault - baseOut, quoteVault := s.quoteVault + payment, userOptions := updateBal s.userOptions caller (s.userOptions caller - lots), userReverseOptions := updateBal s.userReverseOptions caller (s.userReverseOptions caller + lots), userQuote := updateBal s.userQuote caller (s.userQuote caller - payment), userBase := updateBal s.userBase caller (s.userBase caller + baseOut) }
  | .reverseExercise caller lots =>
      let payment := lots * s.strike; let baseIn := lots * s.lotSize
      if s.closed ∨ s.now > s.optionExpiration ∨ s.userReverseOptions caller < lots ∨ s.reverseOptionSupply < lots
         ∨ s.userBase caller < baseIn ∨ s.quoteVault < payment then .error (.ProgramError 5)
      else .ok { s with reverseOptionSupply := s.reverseOptionSupply - lots, optionSupply := s.optionSupply + lots, quoteVault := s.quoteVault - payment, baseVault := s.baseVault + baseIn, userReverseOptions := updateBal s.userReverseOptions caller (s.userReverseOptions caller - lots), userOptions := updateBal s.userOptions caller (s.userOptions caller + lots), userBase := updateBal s.userBase caller (s.userBase caller - baseIn), userQuote := updateBal s.userQuote caller (s.userQuote caller + payment) }
  | .modifyExpiration caller newExp =>
      if s.closed ∨ caller ≠ s.authority ∨ newExp > s.optionExpiration
         ∨ s.userOptions caller ≠ s.optionSupply ∨ s.reverseOptionSupply ≠ 0 then .error (.ProgramError 6)
      else .ok { s with optionExpiration := newExp, subscriptionPeriodEnd := min s.subscriptionPeriodEnd newExp }
  | .withdraw caller =>
      if s.closed ∨ caller ≠ s.authority ∨ s.now ≤ s.subscriptionPeriodEnd then .error (.ProgramError 7)
      else if s.now > s.optionExpiration then .ok { s with baseVault := 0, optionsAvailable := 0 }
      else if s.baseVault < s.optionsAvailable then .error (.ProgramError 7)
      else .ok { s with baseVault := s.baseVault - s.optionsAvailable, optionsAvailable := 0 }
  | .withdrawAll caller destQuote =>
      if s.closed ∨ caller ≠ s.authority ∨ s.now ≤ s.subscriptionPeriodEnd ∨ destQuote ≠ s.configuredQuoteAccount
      then .error (.ProgramError 8)
      else if s.now > s.optionExpiration then .ok { s with baseVault := 0, quoteVault := 0, optionsAvailable := 0, closed := true }
      else if s.baseVault < s.optionsAvailable then .error (.ProgramError 8)
      else .ok { s with baseVault := s.baseVault - s.optionsAvailable, optionsAvailable := 0 }
  | .advanceTime dt => .ok { s with now := s.now + dt }
def DualSoInv (s : DualSoState) : Prop :=
  s.lotSize > 0 ∧ s.feeBps ≤ FEE_DENOM_BPS ∧ s.subscriptionPeriodEnd ≤ s.optionExpiration ∧
  SumBound s.userOptions s.optionSupply ∧ SumBound s.userReverseOptions s.reverseOptionSupply ∧
  (s.closed = false → s.now ≤ s.optionExpiration →
    s.baseVault ≥ s.optionsAvailable + s.optionSupply * s.lotSize ∧
    s.quoteVault ≥ s.reverseOptionSupply * s.strike)
def dualSoInit (s : DualSoState) : Prop :=
  s.lotSize > 0 ∧ s.feeBps ≤ FEE_DENOM_BPS ∧ s.subscriptionPeriodEnd ≤ s.optionExpiration ∧
  s.optionSupply = 0 ∧ s.reverseOptionSupply = 0 ∧ s.baseVault = s.optionsAvailable ∧ s.quoteVault = 0 ∧
  (∀ u, s.userOptions u = 0) ∧ (∀ u, s.userReverseOptions u = 0) ∧ s.closed = false
theorem dualSoInit_implies_inv (s : DualSoState) (h : dualSoInit s) : DualSoInv s := by
  rcases h with ⟨hLot, hFee, hExp, hOS, hRS, hBV, hQV, hUO, hUR, _⟩
  exact ⟨hLot, hFee, hExp, hOS ▸ sumBound_zero hUO, hRS ▸ sumBound_zero hUR,
    fun _ _ => ⟨by simp [hOS, hBV], by simp [hRS, hQV]⟩⟩
theorem stepDualSo_preserves_inv (s : DualSoState) (a : DualSoAction) (s' : DualSoState)
    (hInv : DualSoInv s) (hStep : stepDualSo s a = .ok s') : DualSoInv s' := by
  rcases hInv with ⟨hLot, hFee, hExp, hUO, hUR, hSolv⟩
  cases a with
  | addTokens caller amt =>
      unfold stepDualSo at hStep; have ⟨_, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      exact ⟨hLot, hFee, hExp, hUO, hUR, fun hCl hNow => by
        simp only at hCl hNow ⊢; have ⟨_, _⟩ := hSolv hCl hNow; omega⟩
  | issue caller recipient amt =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      have hBack : (amt / s.lotSize) * s.lotSize ≤ amt := Nat.div_mul_le_self amt s.lotSize
      refine ⟨hLot, hFee, hExp, sumBound_add hUO recipient, hUR, fun hCl hNow => ?_⟩
      simp only at hCl hNow ⊢; have ⟨_, _⟩ := hSolv hCl hNow
      have := Nat.add_mul s.optionSupply (amt / s.lotSize) s.lotSize; omega
  | exercise caller lots =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      refine ⟨hLot, hFee, hExp, sumBound_sub hUO caller (by omega), hUR, fun hCl hNow => ?_⟩
      simp only at hCl hNow ⊢; have ⟨_, _⟩ := hSolv hCl hNow
      have := Nat.sub_mul s.optionSupply lots s.lotSize
      have := Nat.mul_le_mul_right s.lotSize (by omega : lots ≤ s.optionSupply); omega
  | exerciseReversible caller lots =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      refine ⟨hLot, hFee, hExp, sumBound_sub hUO caller (by omega), sumBound_add hUR caller, fun hCl hNow => ?_⟩
      simp only at hCl hNow ⊢; have ⟨_, _⟩ := hSolv hCl hNow
      have := Nat.sub_mul s.optionSupply lots s.lotSize
      have := Nat.mul_le_mul_right s.lotSize (by omega : lots ≤ s.optionSupply)
      have := Nat.add_mul s.reverseOptionSupply lots s.strike; omega
  | reverseExercise caller lots =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      refine ⟨hLot, hFee, hExp, sumBound_add hUO caller, sumBound_sub hUR caller (by omega), fun hCl hNow => ?_⟩
      simp only at hCl hNow ⊢; have ⟨_, _⟩ := hSolv hCl hNow
      have := Nat.add_mul s.optionSupply lots s.lotSize; have := Nat.sub_mul s.reverseOptionSupply lots s.strike; omega
  | modifyExpiration caller newExp =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      exact ⟨hLot, hFee, Nat.min_le_right _ _, hUO, hUR, fun hCl hNow => by
        simp only at hCl hNow ⊢; exact hSolv hCl (by omega)⟩
  | withdraw caller =>
      unfold stepDualSo at hStep; have ⟨_, hRest⟩ := ite_err_eq_ok hStep
      by_cases hGt : s.now > s.optionExpiration
      · simp [hGt] at hRest; subst hRest; exact ⟨hLot, hFee, hExp, hUO, hUR, fun _ hNow => by simp only at hNow; omega⟩
      · simp only [hGt, ↓reduceIte] at hRest; have ⟨_, hEq⟩ := ite_err_eq_ok hRest; injection hEq with hEq; subst hEq
        exact ⟨hLot, hFee, hExp, hUO, hUR, fun hCl hNow => by
          simp only at hCl hNow ⊢; have ⟨_, _⟩ := hSolv hCl hNow; omega⟩
  | withdrawAll caller destQuote =>
      unfold stepDualSo at hStep; have ⟨_, hRest⟩ := ite_err_eq_ok hStep
      by_cases hGt : s.now > s.optionExpiration
      · simp [hGt] at hRest; subst hRest; exact ⟨hLot, hFee, hExp, hUO, hUR, fun hCl _ => by simp at hCl⟩
      · simp only [hGt, ↓reduceIte] at hRest; have ⟨_, hEq⟩ := ite_err_eq_ok hRest; injection hEq with hEq; subst hEq
        exact ⟨hLot, hFee, hExp, hUO, hUR, fun hCl hNow => by
          simp only at hCl hNow ⊢; have ⟨_, _⟩ := hSolv hCl hNow; omega⟩
  | advanceTime dt =>
      unfold stepDualSo at hStep; injection hStep with hEq; subst hEq
      exact ⟨hLot, hFee, hExp, hUO, hUR, fun hCl hNow => by simp only at hCl hNow ⊢; exact hSolv hCl (by omega)⟩
def dualSoIsPermissionless : DualSoAction → Prop
  | .addTokens _ _ | .exercise _ _ | .exerciseReversible _ _ | .reverseExercise _ _ | .advanceTime _ => True
  | .issue _ _ _ | .modifyExpiration _ _ | .withdraw _ | .withdrawAll _ _ => False
def dualSoEco : DeFiEcosystem DualSoState DualSoAction where
  sys := { init := dualSoInit, step := stepDualSo }
  isPermissionless := dualSoIsPermissionless
  netValue := fun u s => s.userBase u * s.strike + s.userQuote u * s.lotSize
  vaultBal := fun s v =>
    if v = BASE_VAULT_KEY then s.baseVault else if v = QUOTE_VAULT_KEY then s.quoteVault else 0
  vaultLiabilities := fun s v =>
    if s.closed ∨ s.now > s.optionExpiration then 0
    else if v = BASE_VAULT_KEY then s.optionsAvailable + s.optionSupply * s.lotSize
    else if v = QUOTE_VAULT_KEY then s.reverseOptionSupply * s.strike else 0
  maturedClaim := fun u v s =>
    if v = BASE_VAULT_KEY then
      if s.userQuote u ≥ s.userOptions u * s.strike then s.userOptions u * s.lotSize else 0
    else if v = QUOTE_VAULT_KEY then
      if s.userBase u ≥ s.userReverseOptions u * s.lotSize then s.userReverseOptions u * s.strike else 0
    else 0
  receivedValue := fun u s s' => (s'.userBase u - s.userBase u) + (s'.userQuote u - s.userQuote u)
private theorem net_swap_preserve (b q lots L K : Nat) (hSub : lots * K ≤ q) :
    (b + lots * L) * K + (q - lots * K) * L ≤ b * K + q * L := by
  have h1 := Nat.add_mul b (lots * L) K; have h2 := Nat.sub_mul q (lots * K) L
  have hComm : lots * L * K = lots * K * L := by rw [Nat.mul_assoc, Nat.mul_comm L K, ← Nat.mul_assoc]
  have hLe := Nat.mul_le_mul_right L hSub; omega
/-- **Law I (`NoRiskFreeExtraction`)**: No finite permissionless sequence increases attacker net value. -/
theorem dual_so_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction dualSoEco attacker := by
  apply noRiskFreeExtraction_of_step dualSoEco DualSoInv attacker
    (inductive_invariant dualSoEco.sys DualSoInv dualSoInit_implies_inv stepDualSo_preserves_inv)
    stepDualSo_preserves_inv
  intro s a s' _ hPerm hStep
  dsimp only [dualSoEco] at hStep
  cases a with
  | addTokens caller amt =>
      unfold stepDualSo at hStep; have ⟨_, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      simp only [dualSoEco, updateBal]; split
      · next hA => subst hA; have := Nat.mul_le_mul_right s.strike (Nat.sub_le (s.userBase attacker) amt); omega
      · exact Nat.le_refl _
  | exercise caller lots =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      simp only [dualSoEco, updateBal]; split
      · next hA => subst hA; exact net_swap_preserve _ _ _ _ _ (by omega)
      · exact Nat.le_refl _
  | exerciseReversible caller lots =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      simp only [dualSoEco, updateBal]; split
      · next hA => subst hA; exact net_swap_preserve _ _ _ _ _ (by omega)
      · exact Nat.le_refl _
  | reverseExercise caller lots =>
      unfold stepDualSo at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      simp only [dualSoEco, updateBal]; split
      · next hA => subst hA; have := net_swap_preserve (s.userQuote attacker) (s.userBase attacker) lots s.strike s.lotSize (by omega); omega
      · exact Nat.le_refl _
  | advanceTime dt =>
      unfold stepDualSo at hStep; injection hStep with hEq; subst hEq; exact Nat.le_refl _
  | issue _ _ _ | modifyExpiration _ _ | withdraw _ | withdrawAll _ _ => cases hPerm
/-- **Law II (`GlobalVaultSolvency`)**: Both `base_vault` and `quote_vault` cover all active liabilities. -/
theorem dual_so_law2_global_vault_solvency : GlobalVaultSolvency dualSoEco := by
  apply globalVaultSolvency_of_inv dualSoEco DualSoInv dualSoInit_implies_inv stepDualSo_preserves_inv
  intro s v ⟨_, _, _, _, _, hSolv⟩
  simp only [dualSoEco]
  by_cases hExp : s.closed ∨ s.now > s.optionExpiration
  · simp [hExp]
  · simp only [hExp, ↓reduceIte]
    have hCl : s.closed = false := by cases h : s.closed <;> simp_all
    have ⟨hB, hQ⟩ := hSolv hCl (by omega)
    by_cases hvB : v = BASE_VAULT_KEY
    · simp [hvB]; exact hB
    · by_cases hvQ : v = QUOTE_VAULT_KEY
      · simp [hvQ]; exact hQ
      · simp [hvB, hvQ]
/-- **Law III (`VaultLiveness`)**: Before expiration, every option or reverse-option holder can exit. -/
theorem dual_so_law3_vault_liveness :
    VaultLiveness dualSoEco (fun s => s.closed = false ∧ s.now ≤ s.optionExpiration) := by
  apply vaultLiveness_of_inv dualSoEco DualSoInv _ dualSoInit_implies_inv stepDualSo_preserves_inv
  intro s u v ⟨_, _, _, hUO, hUR, hSolv⟩ ⟨hCl, hNow⟩ hPos
  have ⟨hB, hQ⟩ := hSolv hCl hNow
  simp only [dualSoEco] at hPos ⊢
  by_cases hvB : v = BASE_VAULT_KEY
  · simp only [hvB, ↓reduceIte] at hPos ⊢
    by_cases hHasQ : s.userQuote u ≥ s.userOptions u * s.strike
    · have hOptLe := sumBound_single hUO u
      have hBaseLe : s.userOptions u * s.lotSize ≤ s.baseVault := by have := Nat.mul_le_mul_right s.lotSize hOptLe; omega
      refine ⟨.exercise u (s.userOptions u),
        { s with optionSupply := s.optionSupply - s.userOptions u, baseVault := s.baseVault - s.userOptions u * s.lotSize, userOptions := updateBal s.userOptions u 0, userQuote := updateBal s.userQuote u (s.userQuote u - s.userOptions u * s.strike), userBase := updateBal s.userBase u (s.userBase u + s.userOptions u * s.lotSize) },
        trivial, by unfold stepDualSo; simp [hCl, Nat.not_lt.mpr hNow, hOptLe, hHasQ, hBaseLe], by simp [updateBal, hHasQ]⟩
    · simp [hHasQ] at hPos
  · simp only [hvB, ↓reduceIte] at hPos ⊢
    by_cases hvQ : v = QUOTE_VAULT_KEY
    · simp only [hvQ, ↓reduceIte] at hPos ⊢
      by_cases hHasB : s.userBase u ≥ s.userReverseOptions u * s.lotSize
      · have hRevLe := sumBound_single hUR u
        have hQuoteLe : s.userReverseOptions u * s.strike ≤ s.quoteVault := by have := Nat.mul_le_mul_right s.strike hRevLe; omega
        refine ⟨.reverseExercise u (s.userReverseOptions u),
          { s with reverseOptionSupply := s.reverseOptionSupply - s.userReverseOptions u, optionSupply := s.optionSupply + s.userReverseOptions u, quoteVault := s.quoteVault - s.userReverseOptions u * s.strike, baseVault := s.baseVault + s.userReverseOptions u * s.lotSize, userReverseOptions := updateBal s.userReverseOptions u 0, userOptions := updateBal s.userOptions u (s.userOptions u + s.userReverseOptions u), userBase := updateBal s.userBase u (s.userBase u - s.userReverseOptions u * s.lotSize), userQuote := updateBal s.userQuote u (s.userQuote u + s.userReverseOptions u * s.strike) },
          trivial, by unfold stepDualSo; simp [hCl, Nat.not_lt.mpr hNow, hRevLe, hHasB, hQuoteLe], by simp [updateBal, hHasB]⟩
      · simp [hHasB] at hPos
    · simp [hvQ] at hPos
end Solana.Protocols.DualStakingOptions
