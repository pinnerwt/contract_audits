/-
  Solana/Protocols/SerumSwap/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external protocols invoking Serum Swap
  (`22Y43yTVxuUkoRKdm9thyRhQ3SdgQS7c7kB6UNCiaczD`, pinned `FeatureSet.v0`).

  Exports: `cpi_swap_spec`, `cpi_swap_transitive_spec`, `cpi_close_account_spec`,
  and `TokenRiskProfile` classification (`isSerumSwapSafeMint` → `SplToken.isSafeMint`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.SerumSwap.Global

namespace Solana.Protocols.SerumSwap.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.SerumSwap

/--
  **CPI Spec 1 (`cpi::swap`)**:
  Invoking hardened `swap` from a state satisfying `SwapInv`:
    1. Preserves `SwapInv`;
    2. Enforces `dexProgram = DEX_PROGRAM_ID`, `tokenProgram = TOKEN_PROGRAM_ID`, `fromMint ≠ toMint`;
    3. Enforces `toAmt > 0` and `toAmt * 10^minRate.fromDecimals ≥ fromAmt * minRate.rate`;
    4. **Frame Condition**: leaves every unrelated user `u ≠ caller` and vault `w ≠ vault` untouched.
-/
theorem cpi_swap_spec
    {s s' : SwapState} {caller vault fromMint toMint dexProgram tokenProgram u w : Pubkey}
    {side : Side} {fromAmt toAmt : Nat} {minRate : ExchangeRate}
    (hInv  : SwapInv s)
    (hNeU  : u ≠ caller)
    (hNeW  : w ≠ vault)
    (hOk   : stepSwap s (.swap caller vault fromMint toMint dexProgram tokenProgram
                          side fromAmt toAmt minRate) = .ok s') :
    SwapInv s' ∧
    dexProgram = DEX_PROGRAM_ID ∧
    tokenProgram = TOKEN_PROGRAM_ID ∧
    fromMint ≠ toMint ∧
    toAmt > 0 ∧
    toAmt * (10 ^ minRate.fromDecimals) ≥ fromAmt * minRate.rate ∧
    s'.userBal u = s.userBal u ∧
    s'.vaultBal w = s.vaultBal w ∧
    s'.ooExists u = s.ooExists u := by
  have hInv' := stepSwap_preserves_inv hInv hOk
  simp only [stepSwap] at hOk
  have ⟨hProgs, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hMints, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hRc : applyRiskChecks {
    givenAmount := fromAmt, minExchangeRate := { minRate with quoteDecimals := 0 },
    fromAmount := fromAmt, toAmount := toAmt, quoteAmount := 0, spillAmount := 0,
    fromMint := fromMint, toMint := toMint, quoteMint := fromMint, authority := caller } with
  | error e => simp [hRc] at hOk
  | ok _ =>
    simp only [hRc, Except.ok.injEq] at hOk
    subst hOk
    have hBound := applyRiskChecks_strict_bound (Or.inr rfl) hRc
    simp only [Nat.pow_zero, Nat.mul_one] at hBound
    have hDex : dexProgram = DEX_PROGRAM_ID :=
      Classical.byContradiction (fun h => hProgs (Or.inl h))
    have hTok : tokenProgram = TOKEN_PROGRAM_ID :=
      Classical.byContradiction (fun h => hProgs (Or.inr h))
    refine ⟨hInv', hDex, hTok, hMints, hBound.1, hBound.2, ?_, ?_, rfl⟩
    · simp [updateMap, hNeU]
    · simp [updateMap, hNeW]

/--
  **CPI Spec 2 (`cpi::swap_transitive`)**:
  Invoking hardened `swap_transitive` (`strict = true`) from a state satisfying `SwapInv`:
    1. Preserves `SwapInv`;
    2. Enforces `dexProgram = DEX_PROGRAM_ID`, `tokenProgram = TOKEN_PROGRAM_ID`,
       `fromMint ≠ toMint`, and `minRate.strict = true`;
    3. Enforces `toAmt > 0` and exact strict slippage bound;
    4. **Frame Condition**: leaves unrelated users `u ≠ caller` and vaults `w ≠ vault` untouched.
-/
theorem cpi_swap_transitive_spec
    {s s' : SwapState}
    {caller vault fromMint toMint quoteMint dexProgram tokenProgram u w : Pubkey}
    {fromAmt toAmt quoteAmt spillAmt : Nat} {minRate : ExchangeRate}
    (hInv  : SwapInv s)
    (hNeU  : u ≠ caller)
    (hNeW  : w ≠ vault)
    (hOk   : stepSwap s (.swapTransitive caller vault fromMint toMint quoteMint dexProgram
                          tokenProgram fromAmt toAmt quoteAmt spillAmt minRate) = .ok s') :
    SwapInv s' ∧
    dexProgram = DEX_PROGRAM_ID ∧
    tokenProgram = TOKEN_PROGRAM_ID ∧
    fromMint ≠ toMint ∧
    minRate.strict = true ∧
    toAmt > 0 ∧
    toAmt * (10 ^ minRate.fromDecimals) * (10 ^ minRate.quoteDecimals) ≥
      fromAmt * minRate.rate * (10 ^ minRate.quoteDecimals) ∧
    s'.userBal u = s.userBal u ∧
    s'.vaultBal w = s.vaultBal w := by
  have hInv' := stepSwap_preserves_inv hInv hOk
  simp only [stepSwap] at hOk
  have ⟨hProgs, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hMints, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hNotNotStrict, hOk⟩ := ite_err_eq_ok hOk
  have hStrict : minRate.strict = true := by
    cases h : minRate.strict <;> simp_all
  cases hRc : applyRiskChecks {
    givenAmount := fromAmt, minExchangeRate := minRate,
    fromAmount := fromAmt, toAmount := toAmt, quoteAmount := quoteAmt, spillAmount := spillAmt,
    fromMint := fromMint, toMint := toMint, quoteMint := quoteMint, authority := caller } with
  | error e => simp [hRc] at hOk
  | ok _ =>
    simp only [hRc, Except.ok.injEq] at hOk
    subst hOk
    have hBound := applyRiskChecks_strict_bound (Or.inl hStrict) hRc
    have hDex : dexProgram = DEX_PROGRAM_ID :=
      Classical.byContradiction (fun h => hProgs (Or.inl h))
    have hTok : tokenProgram = TOKEN_PROGRAM_ID :=
      Classical.byContradiction (fun h => hProgs (Or.inr h))
    refine ⟨hInv', hDex, hTok, hMints, hStrict, hBound.1, hBound.2, ?_, ?_⟩
    · simp [updateMap, hNeU]
    · simp [updateMap, hNeW]

/--
  **CPI Spec 3 (`cpi::close_account`)**:
  Invoking hardened `close_account` from a state satisfying `SwapInv`:
    1. Preserves `SwapInv`;
    2. Enforces `dexProgram = DEX_PROGRAM_ID` and `caller = ooOwner`;
    3. Marks `ooExists ooOwner = false` and refunds `s.ooRent ooOwner` to `dest`;
    4. **Frame Condition**: leaves unrelated users `u ≠ dest` and accounts `w ≠ ooOwner` untouched.
-/
theorem cpi_close_account_spec
    {s s' : SwapState} {caller ooOwner dest market dexProgram u w : Pubkey}
    (hInv   : SwapInv s)
    (hNeU   : u ≠ dest)
    (hNeW   : w ≠ ooOwner)
    (hOk    : stepAccount s (.closeAccount caller ooOwner dest market dexProgram) = .ok s') :
    SwapInv s' ∧
    dexProgram = DEX_PROGRAM_ID ∧
    caller = ooOwner ∧
    s'.ooExists ooOwner = false ∧
    s'.userBal dest = s.userBal dest + s.ooRent ooOwner ∧
    s'.userBal u = s.userBal u ∧
    s'.vaultBal w = s.vaultBal w := by
  have hInv' := stepAccount_preserves_inv hInv hOk
  simp only [stepAccount] at hOk
  have ⟨hDexNe, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hOwnNe, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  simp only [Except.ok.injEq] at hOk
  subst hOk
  have hDex : dexProgram = DEX_PROGRAM_ID := Classical.byContradiction hDexNe
  have hOwn : caller = ooOwner := Classical.byContradiction hOwnNe
  refine ⟨hInv', hDex, hOwn, ?_, ?_, ?_, ?_⟩
  · simp [updateMap]
  · simp [updateMap]
  · simp [updateMap, hNeU]
  · simp [updateMap, hNeW]

/-! ### Token Risk Classification (`Solana.Protocols.TokenRiskProfile`) -/

/-- Serum Swap uses legacy `anchor_spl::token` (`token::accessor::amount` / `mint` + Serum DEX v3)
    without Token-2022 transfer-fee or transfer-hook handling. Only `tier0Safe` mints are safe. -/
def isSerumSwapSafeMint (m : Mint) : Bool :=
  RiskTier.ofProfile (classifyMint m) == .tier0Safe

theorem serumSwapSafeMint_implies_isSafeMint (m : Mint) (h : isSerumSwapSafeMint m = true) :
    SplToken.isSafeMint m := by
  unfold isSerumSwapSafeMint at h
  simp only [beq_iff_eq] at h
  unfold RiskTier.ofProfile at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hPD hTH hNF hTF
          have hNT : (classifyMint m).isNonTransferable = false := by
            cases h1 : (classifyMint m).isNonTransferable
            · rfl
            · simp [h1] at hNF
          exact cleanProfile_implies_isSafeMint m (by simpa using hTF) (by simpa using hTH)
            (by simpa using hPD) hNT

end Solana.Protocols.SerumSwap.CpiSpec
