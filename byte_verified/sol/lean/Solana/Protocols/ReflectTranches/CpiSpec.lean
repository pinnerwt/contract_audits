/-
  Solana/Protocols/ReflectTranches/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking Reflect Junior
  Tranche Router (`T1TANpTeScyeqVzzgNViGDNrkQ6qHz9KrSBS4aNXvGT` -> RLP `JrXLmS6aYJNJDVxdAfjNJE5wikT8ubf3TA9iL2JA9Av`).

  Exports:
    - Pinned `FeatureSet.v2` (`REFLECT_TRANCHES_FEATURES`)
    - Caller-facing CPI Hoare-triple (`cpi_swapRouteV3_reflect_spec`) with:
      * Solvency & `RouterInv` preservation
      * Reserved custody monotonicity (`pdaReserveBal` and `pdaLpBal` non-decreasing)
      * Frame condition on unrelated users (`u ≠ a.user`)
      * Explicit PDA-signer safety precondition (`tokenProgram = SPL_TOKEN_PROGRAM_ID ∧ token2022Program = SPL_TOKEN_2022_PROGRAM_ID`)
    - Full-weight zero-trap theorem (`cpi_full_weight_no_trapped_tokens`)
    - `TokenRiskProfile` classification for RLP reserve & LP mints
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.ReflectTranches.Global

namespace Solana.Protocols.ReflectTranches.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.ReflectTranches

/-- Pinned target `FeatureSet` for Reflect Junior Tranche Router (`SBPFv2+`). -/
def REFLECT_TRANCHES_FEATURES : FeatureSet := FeatureSet.v2

/-- True iff every logged `TITAN_PDA` CPI invocation targets only genuine SPL Token
    or Token-2022 programs. -/
def cpiSignersSafe (log : List (Pubkey × Pubkey)) : Prop :=
  ∀ p sig, (p, sig) ∈ log → p = SPL_TOKEN_PROGRAM_ID ∨ p = SPL_TOKEN_2022_PROGRAM_ID

/--
  **CPI Spec 1 (`cpi::swap_route_v3` — ReflectJuniorDeposit)**:
  Invoking `stepSwapRouteV3` from a state satisfying `RouterInv` and `cpiSignersSafe`
  under genuine SPL token program IDs (`a.tokenProgram = SPL_TOKEN_PROGRAM_ID ∧
  a.token2022Program = SPL_TOKEN_2022_PROGRAM_ID`):
    1. Preserves `RouterInv` and `GlobalVaultSolvency`;
    2. Never decreases `titan_pda`'s custody balances (`s.pdaReserveBal ≤ s'.pdaReserveBal`,
       `s.pdaLpBal = s'.pdaLpBal`);
    3. Preserves `cpiSignersSafe s'.cpiSignerLog` (no PDA signer escalation);
    4. **Frame Condition**: leaves every unrelated user `u ≠ a.user` untouched.
-/
theorem cpi_swapRouteV3_reflect_spec
    {s s' : RouterState} {a : SwapRouteAction} {u : Pubkey}
    (hInv     : RouterInv s)
    (hSafeLog : cpiSignersSafe s.cpiSignerLog)
    (hTok     : a.tokenProgram = SPL_TOKEN_PROGRAM_ID)
    (hTok22   : a.token2022Program = SPL_TOKEN_2022_PROGRAM_ID)
    (hNeUser  : u ≠ a.user)
    (hOk      : stepSwapRouteV3 s a = .ok s') :
    RouterInv s' ∧
    s.pdaReserveBal ≤ s'.pdaReserveBal ∧
    s.pdaLpBal = s'.pdaLpBal ∧
    cpiSignersSafe s'.cpiSignerLog ∧
    s'.userReserveBal u = s.userReserveBal u ∧
    s'.userLpBal u = s.userLpBal u := by
  have hInv' := stepSwapRouteV3_preserves_inv hInv hOk
  unfold stepSwapRouteV3 at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  dsimp only at hOk
  by_cases hZero : (a.amount * Nat.min a.weightNanos WEIGHT_DENOM) / WEIGHT_DENOM = 0
  · simp only [hZero, ↓reduceIte, Except.ok.injEq] at hOk
    cases hOk
    refine ⟨hInv', Nat.le_add_right _ _, rfl, hSafeLog, ?_, rfl⟩
    simp [updateBal, hNeUser]
  · simp only [hZero, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk
    cases hOk
    refine ⟨hInv', Nat.le_add_right _ _, rfl, ?_, ?_, ?_⟩
    · intro p sig hMem
      simp only [List.mem_cons, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, _⟩ | hOld
      · unfold selectTokenProgram
        cases a.outputMintIs2022
        · exact Or.inl hTok
        · exact Or.inr hTok22
      · exact hSafeLog p sig hOld
    · simp [updateBal, hNeUser]
    · simp [updateBal, hNeUser]

/--
  **CPI Spec 2 (Full-Weight Zero-Trap Condition)**:
  When a caller supplies `weightNanos ≥ WEIGHT_DENOM` (`1_000_000_000`, i.e., 100%),
  zero input tokens are trapped in `titan_pda`'s reserve ATA (`s'.userTrappedBal a.user =
  s.userTrappedBal a.user`).
-/
theorem cpi_full_weight_no_trapped_tokens
    {s s' : RouterState} {a : SwapRouteAction}
    (hFull : a.weightNanos ≥ WEIGHT_DENOM)
    (hOk   : stepSwapRouteV3 s a = .ok s') :
    s'.userTrappedBal a.user = s.userTrappedBal a.user := by
  have hMin : Nat.min a.weightNanos WEIGHT_DENOM = WEIGHT_DENOM := Nat.min_eq_right hFull
  have hInp : (a.amount * Nat.min a.weightNanos WEIGHT_DENOM) / WEIGHT_DENOM = a.amount := by
    rw [hMin]
    exact Nat.mul_div_cancel a.amount (by decide)
  unfold stepSwapRouteV3 at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  dsimp only at hOk
  rw [hInp] at hOk
  by_cases hZero : a.amount = 0
  · simp only [hZero, ↓reduceIte, Except.ok.injEq] at hOk
    cases hOk
    simp [updateBal]
  · simp only [hZero, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk
    cases hOk
    simp [updateBal]

/-! ### Token-2022 Risk Tier Classification (`src/reflect_junior/mod.rs:334,340,365`) -/

/-- RLP junior tranche deposits accept ONLY classic SPL Token mints (`programKind = .splToken`)
    with no freeze authority on the LP mint (`src/reflect_junior/mod.rs:334-340, :365`). -/
def isRlpSupportedMint (m : Mint) : Bool :=
  m.programKind == .splToken && m.freezeAuthority.isNone

/-- **Theorem**: Any RLP-supported mint is classified as `RiskTier.tier0Safe`
    (exact delivery, zero transfer fee, zero transfer hook, zero permanent delegate,
    no freeze authority) and satisfies `SplToken.isSafeMint`. -/
theorem rlpSupportedMint_is_tier0Safe (m : Mint) (h : isRlpSupportedMint m = true) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  unfold isRlpSupportedMint at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hKind, hNoFreeze⟩
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    unfold RiskTier.ofProfile classifyMint
    simp [hKind, hNoFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- **Theorem**: Every Token-2022 mint (including `Tier1` transfer-fee, `Tier3` transfer-hook,
    and `Tier4` permanent-delegate mints) is rejected by RLP's classic-SPL gate, though
    `SwapRouteV3` itself routes Token-2022 mints through unchecked `token_2022_program`. -/
theorem token2022_rejected_by_rlp (m : Mint) (h : m.programKind = .token2022) :
    isRlpSupportedMint m = false := by
  unfold isRlpSupportedMint
  simp [h]

end Solana.Protocols.ReflectTranches.CpiSpec
