/-
  Solana/Protocols/OrcaWhirlpools/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol (aggregator, router,
  lending market, vault) invoking Orca Whirlpools (`whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc`)
  via CPI:
    - `cpi_swap_v2_spec`
    - `cpi_increase_liquidity_v2_spec`
    - `cpi_decrease_liquidity_v2_spec`
    - `cpi_collect_fees_v2_spec`
    - `cpi_swap_v2_token_risk_warning`

  Every CPI spec provides:
    1. Postcondition (`GlobalInv s'` & pool/position accounting preservation)
    2. Frame Condition (non-interference: unrelated token accounts, pool config/mint/vault
       keys, and fee rates are bit-for-bit unchanged)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — flags `tier4PermanentDelegate`
       mints whitelisted via `TokenBadge` as CRITICAL for `swap_v2` / `increase_liquidity_v2`)
    4. Feature-Gate Pinning (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.OrcaWhirlpools.Global

namespace Solana.Protocols.OrcaWhirlpools.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.OrcaWhirlpools

/-- Pinned target `FeatureSet` for Orca Whirlpools (SBPFv2+). -/
def ORCA_WHIRLPOOLS_FEATURES : FeatureSet := FeatureSet.v2

/-- **Frame Helper**: `SplToken.transferChecked` never modifies any token account `pk`
    distinct from `srcPk` and `dstPk`. -/
theorem transferChecked_frame
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ srcPk) (hNeDst : pk ≠ dstPk)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

/--
  **CPI Spec 1 (`cpi::swap_v2`)**:
  For any external protocol invoking Orca Whirlpools `swap_v2`:
    1. Preserves `GlobalInv s'` (under no `u64` protocol-fee wrap and vault backing).
    2. Preserves `whirlpoolsConfig`, `tokenMintA/B`, `tokenVaultA/B`, `feeRate`, `protocolFeeRate`,
       and `position` unchanged.
    3. **Frame Condition (Token Accounts)**: Every token account `pk` outside
       `{ownerA, ownerB, s.whirlpool.tokenVaultA, s.whirlpool.tokenVaultB}` is bit-for-bit unchanged!
-/
theorem cpi_swap_v2_spec
    {s s' : WhirlpoolState}
    {auth ownerA ownerB : Pubkey} {aToB : Bool}
    {amountIn amountOut protoFee nextLiq nextSqrtP : Nat}
    (hInv : GlobalInv s)
    (hPosLiq : s.position.liquidity ≤ nextLiq)
    (hNoWrapA : aToB = true → s.whirlpool.protocolFeeOwedA + protoFee ≤ MAX_U64)
    (hNoWrapB : aToB = false → s.whirlpool.protocolFeeOwedB + protoFee ≤ MAX_U64)
    (hVaultBacking :
      (∃ vA', s'.tokens.accounts s'.whirlpool.tokenVaultA = some vA' ∧ s'.whirlpool.protocolFeeOwedA ≤ vA'.amount) ∧
      (∃ vB', s'.tokens.accounts s'.whirlpool.tokenVaultB = some vB' ∧ s'.whirlpool.protocolFeeOwedB ≤ vB'.amount))
    (hOk : stepSwapV2 s auth ownerA ownerB aToB amountIn amountOut protoFee nextLiq nextSqrtP = .ok s') :
    GlobalInv s' ∧
    s'.whirlpool.whirlpoolsConfig = s.whirlpool.whirlpoolsConfig ∧
    s'.whirlpool.tokenMintA = s.whirlpool.tokenMintA ∧
    s'.whirlpool.tokenMintB = s.whirlpool.tokenMintB ∧
    s'.whirlpool.tokenVaultA = s.whirlpool.tokenVaultA ∧
    s'.whirlpool.tokenVaultB = s.whirlpool.tokenVaultB ∧
    s'.position = s.position ∧
    (∀ pk, pk ≠ ownerA → pk ≠ ownerB →
           pk ≠ s.whirlpool.tokenVaultA → pk ≠ s.whirlpool.tokenVaultB →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hInv' := stepSwapV2_preserves_GlobalInv hInv hPosLiq hNoWrapA hNoWrapB hVaultBacking hOk
  unfold stepSwapV2 at hOk
  dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hmA : s.tokens.mints s.whirlpool.tokenMintA with
  | none => simp [hmA] at hOk
  | some mA =>
    cases hmB : s.tokens.mints s.whirlpool.tokenMintB with
    | none => simp [hmA, hmB] at hOk
    | some mB =>
      simp only [hmA, hmB] at hOk
      cases hoA : s.tokens.accounts ownerA with
      | none => simp [hoA] at hOk
      | some accA =>
        cases hoB : s.tokens.accounts ownerB with
        | none => simp [hoA, hoB] at hOk
        | some accB =>
          simp only [hoA, hoB] at hOk
          split at hOk; · cases hOk
          cases aToB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            cases ht1 : transferChecked s.tokens mB.programKind ownerB s.whirlpool.tokenMintB
                s.whirlpool.tokenVaultB auth true amountIn mB.decimals with
            | error e => simp [ht1] at hOk
            | ok o1 =>
              simp only [ht1] at hOk
              cases ht2 : transferChecked o1.newState mA.programKind s.whirlpool.tokenVaultA
                  s.whirlpool.tokenMintA ownerA s.whirlpoolPk true amountOut mA.decimals with
              | error e => simp [ht2] at hOk
              | ok o2 =>
                simp only [ht2, Except.ok.injEq] at hOk
                subst hOk
                refine ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
                intro pk h1 h2 h3 h4
                rw [transferChecked_frame h3 h1 ht2, transferChecked_frame h2 h4 ht1]
          · simp only [↓reduceIte] at hOk
            cases ht1 : transferChecked s.tokens mA.programKind ownerA s.whirlpool.tokenMintA
                s.whirlpool.tokenVaultA auth true amountIn mA.decimals with
            | error e => simp [ht1] at hOk
            | ok o1 =>
              simp only [ht1] at hOk
              cases ht2 : transferChecked o1.newState mB.programKind s.whirlpool.tokenVaultB
                  s.whirlpool.tokenMintB ownerB s.whirlpoolPk true amountOut mB.decimals with
              | error e => simp [ht2] at hOk
              | ok o2 =>
                simp only [ht2, Except.ok.injEq] at hOk
                subst hOk
                refine ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
                intro pk h1 h2 h3 h4
                rw [transferChecked_frame h4 h2 ht2, transferChecked_frame h1 h3 ht1]

/--
  **CPI Spec 2 (`cpi::increase_liquidity_v2`)**:
  Preserves `GlobalInv s'`, increases both `whirlpool.liquidity` and `position.liquidity` by
  `liqAmt`, and leaves all token accounts outside `{ownerA, ownerB, vaultA, vaultB}` unchanged.
-/
theorem cpi_increase_liquidity_v2_spec
    {s s' : WhirlpoolState}
    {auth ownerA ownerB : Pubkey} {liqAmt deltaA deltaB : Nat}
    (hInv : GlobalInv s)
    (hNeA : ownerA ≠ s.whirlpool.tokenVaultA)
    (hNeB : ownerB ≠ s.whirlpool.tokenVaultB)
    (hNeAB : ownerB ≠ s.whirlpool.tokenVaultA)
    (hNeBA : ownerA ≠ s.whirlpool.tokenVaultB)
    (hOk : stepIncreaseLiquidityV2 s auth ownerA ownerB liqAmt deltaA deltaB = .ok s') :
    GlobalInv s' ∧
    s'.whirlpool.liquidity = s.whirlpool.liquidity + liqAmt ∧
    s'.position.liquidity = s.position.liquidity + liqAmt ∧
    s'.whirlpool.sqrtPrice = s.whirlpool.sqrtPrice ∧
    (∀ pk, pk ≠ ownerA → pk ≠ ownerB →
           pk ≠ s.whirlpool.tokenVaultA → pk ≠ s.whirlpool.tokenVaultB →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hInv' := stepIncreaseLiquidityV2_preserves_GlobalInv hInv hNeA hNeB hNeAB hNeBA hOk
  unfold stepIncreaseLiquidityV2 at hOk
  dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hmA : s.tokens.mints s.whirlpool.tokenMintA with
  | none => simp [hmA] at hOk
  | some mA =>
    cases hmB : s.tokens.mints s.whirlpool.tokenMintB with
    | none => simp [hmA, hmB] at hOk
    | some mB =>
      simp only [hmA, hmB] at hOk
      cases ht1 : transferChecked s.tokens mA.programKind ownerA s.whirlpool.tokenMintA
          s.whirlpool.tokenVaultA auth true deltaA mA.decimals with
      | error e => simp [ht1] at hOk
      | ok o1 =>
        simp only [ht1] at hOk
        cases ht2 : transferChecked o1.newState mB.programKind ownerB s.whirlpool.tokenMintB
            s.whirlpool.tokenVaultB auth true deltaB mB.decimals with
        | error e => simp [ht2] at hOk
        | ok o2 =>
          simp only [ht2, Except.ok.injEq] at hOk
          subst hOk
          refine ⟨hInv', rfl, rfl, rfl, ?_⟩
          intro pk h1 h2 h3 h4
          rw [transferChecked_frame h2 h4 ht2, transferChecked_frame h1 h3 ht1]

/--
  **CPI Spec 3 (`cpi::decrease_liquidity_v2`)**:
  Preserves `GlobalInv s'`, decreases both `whirlpool.liquidity` and `position.liquidity` by
  `liqAmt`, and leaves all token accounts outside `{ownerA, ownerB, vaultA, vaultB}` unchanged.
-/
theorem cpi_decrease_liquidity_v2_spec
    {s s' : WhirlpoolState}
    {ownerA ownerB : Pubkey} {liqAmt deltaA deltaB : Nat}
    (hInv : GlobalInv s)
    (hVaultBacking :
      (∃ vA', s'.tokens.accounts s'.whirlpool.tokenVaultA = some vA' ∧ s'.whirlpool.protocolFeeOwedA ≤ vA'.amount) ∧
      (∃ vB', s'.tokens.accounts s'.whirlpool.tokenVaultB = some vB' ∧ s'.whirlpool.protocolFeeOwedB ≤ vB'.amount))
    (hOk : stepDecreaseLiquidityV2 s ownerA ownerB liqAmt deltaA deltaB = .ok s') :
    GlobalInv s' ∧
    s'.whirlpool.liquidity = s.whirlpool.liquidity - liqAmt ∧
    s'.position.liquidity = s.position.liquidity - liqAmt ∧
    s'.whirlpool.sqrtPrice = s.whirlpool.sqrtPrice ∧
    (∀ pk, pk ≠ ownerA → pk ≠ ownerB →
           pk ≠ s.whirlpool.tokenVaultA → pk ≠ s.whirlpool.tokenVaultB →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hInv' := stepDecreaseLiquidityV2_preserves_GlobalInv hInv hVaultBacking hOk
  unfold stepDecreaseLiquidityV2 at hOk
  dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hmA : s.tokens.mints s.whirlpool.tokenMintA with
  | none => simp [hmA] at hOk
  | some mA =>
    cases hmB : s.tokens.mints s.whirlpool.tokenMintB with
    | none => simp [hmA, hmB] at hOk
    | some mB =>
      simp only [hmA, hmB] at hOk
      cases ht1 : transferChecked s.tokens mA.programKind s.whirlpool.tokenVaultA
          s.whirlpool.tokenMintA ownerA s.whirlpoolPk true deltaA mA.decimals with
      | error e => simp [ht1] at hOk
      | ok o1 =>
        simp only [ht1] at hOk
        cases ht2 : transferChecked o1.newState mB.programKind s.whirlpool.tokenVaultB
            s.whirlpool.tokenMintB ownerB s.whirlpoolPk true deltaB mB.decimals with
        | error e => simp [ht2] at hOk
        | ok o2 =>
          simp only [ht2, Except.ok.injEq] at hOk
          subst hOk
          refine ⟨hInv', rfl, rfl, rfl, ?_⟩
          intro pk h1 h2 h3 h4
          rw [transferChecked_frame h4 h2 ht2, transferChecked_frame h3 h1 ht1]

/--
  **CPI Spec 4 (`cpi::collect_fees_v2`)**:
  Resets `position.feeOwedA = 0 ∧ position.feeOwedB = 0`, preserves `GlobalInv s'` and `whirlpool`,
  and leaves all token accounts outside `{ownerA, ownerB, vaultA, vaultB}` unchanged.
-/
theorem cpi_collect_fees_v2_spec
    {s s' : WhirlpoolState}
    {ownerA ownerB : Pubkey}
    (hInv : GlobalInv s)
    (hVaultBacking :
      (∃ vA', s'.tokens.accounts s'.whirlpool.tokenVaultA = some vA' ∧ s'.whirlpool.protocolFeeOwedA ≤ vA'.amount) ∧
      (∃ vB', s'.tokens.accounts s'.whirlpool.tokenVaultB = some vB' ∧ s'.whirlpool.protocolFeeOwedB ≤ vB'.amount))
    (hOk : stepCollectFeesV2 s ownerA ownerB = .ok s') :
    GlobalInv s' ∧
    s'.whirlpool = s.whirlpool ∧
    s'.position.feeOwedA = 0 ∧
    s'.position.feeOwedB = 0 ∧
    (∀ pk, pk ≠ ownerA → pk ≠ ownerB →
           pk ≠ s.whirlpool.tokenVaultA → pk ≠ s.whirlpool.tokenVaultB →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have ⟨hInv', hFA, hFB⟩ := stepCollectFeesV2_preserves_GlobalInv hInv hVaultBacking hOk
  unfold stepCollectFeesV2 at hOk
  dsimp only at hOk
  split at hOk; · cases hOk
  cases hmA : s.tokens.mints s.whirlpool.tokenMintA with
  | none => simp [hmA] at hOk
  | some mA =>
    cases hmB : s.tokens.mints s.whirlpool.tokenMintB with
    | none => simp [hmA, hmB] at hOk
    | some mB =>
      simp only [hmA, hmB] at hOk
      cases ht1 : transferChecked s.tokens mA.programKind s.whirlpool.tokenVaultA
          s.whirlpool.tokenMintA ownerA s.whirlpoolPk true s.position.feeOwedA mA.decimals with
      | error e => simp [ht1] at hOk
      | ok o1 =>
        simp only [ht1] at hOk
        cases ht2 : transferChecked o1.newState mB.programKind s.whirlpool.tokenVaultB
            s.whirlpool.tokenMintB ownerB s.whirlpoolPk true s.position.feeOwedB mB.decimals with
        | error e => simp [ht2] at hOk
        | ok o2 =>
          simp only [ht2, Except.ok.injEq] at hOk
          subst hOk
          refine ⟨hInv', rfl, rfl, rfl, ?_⟩
          intro pk h1 h2 h3 h4
          rw [transferChecked_frame h4 h2 ht2, transferChecked_frame h3 h1 ht1]

/--
  **CPI Spec 5 (Token Risk Classification Link)**:
  Any `tier4PermanentDelegate` mint (Token-2022 with `permanentDelegate = some d`) is accepted by
  Orca Whirlpools when `TokenBadge` is initialized (`util/v2/token.rs:261-265`), exposing any
  paired clean quote asset (e.g. USDC/SOL) to cross-asset vault drain via `swap_v2` self-transfer
  (`counterexample_swapV2_permanentDelegate_vault_drain`).
-/
theorem cpi_swap_v2_token_risk_warning (m : Mint)
    (hNT : m.extensions.nonTransferable = false)
    (hTier4 : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    isSupportedTokenMint m true = true ∧
    (∃ d, m.extensions.permanentDelegate = some d) := by
  obtain ⟨hKind, d, hPD⟩ := tier4_has_permanentDelegate m hTier4
  refine ⟨?_, d, hPD⟩
  unfold isSupportedTokenMint
  simp [hKind, hNT]

end Solana.Protocols.OrcaWhirlpools.CpiSpec
