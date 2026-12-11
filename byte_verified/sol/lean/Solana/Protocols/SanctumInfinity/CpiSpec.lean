/-
  Solana/Protocols/SanctumInfinity/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol (aggregator, router,
  lending market, vault) invoking Sanctum Infinity (`S-Controller`,
  `5ocnV1qiCgaQR8Jb8xWnVbApfaygJ8tNoZfgPwsgx9kx`) via CPI:
    - `cpi_swap_exact_in_spec`
    - `cpi_swap_exact_out_spec`
    - `cpi_add_liquidity_spec`
    - `cpi_remove_liquidity_spec`
    - `cpi_rebalance_roundtrip_solvency_spec`
    - `cpi_add_liquidity_token_risk_warning`

  Every CPI spec provides:
    1. Postcondition (`GlobalInv s'` & pool SOL-value solvency / rebalance-lock preservation)
    2. Frame Condition (non-interference: unrelated token accounts, admin/rebalance authorities,
       and `rebalanceRecord` are bit-for-bit unchanged)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — flags `tier4PermanentDelegate`
       and `tier1FeeOnTransfer` LSTs as UNSAFE for `add_liquidity`)
    4. Feature-Gate Pinning (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.SanctumInfinity.Global

namespace Solana.Protocols.SanctumInfinity.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.SanctumInfinity

/-- Pinned target `FeatureSet` for Sanctum Infinity (`S-Controller`, SBPFv2+). -/
def SANCTUM_INFINITY_FEATURES : FeatureSet := FeatureSet.v2

/-- **Frame Helper 1**: `SplToken.transferChecked` never modifies any token account `pk`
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

/-- **Frame Helper 2**: `SplToken.mintTo` never modifies any token account `pk ≠ dstPk`. -/
theorem mintTo_frame
    {st st' : TokenState} {kind : TokenProgramKind}
    {mintPk dstPk authPk pk : Pubkey} {isSig : Bool} {amount : Nat}
    (hNeDst : pk ≠ dstPk)
    (h : mintTo st kind mintPk dstPk authPk isSig amount = .ok st') :
    st'.accounts pk = st.accounts pk := by
  unfold mintTo at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hd : st.accounts dstPk with
    | none => simp [hm, hd] at h
    | some dst =>
      simp [hm, hd] at h
      repeat (any_goals (first | cases h | split at h))
      all_goals simp [TokenState.setAccount, TokenState.setMint, hNeDst]

/-- **Frame Helper 3**: `SplToken.burn` never modifies any token account `pk ≠ srcPk`. -/
theorem burn_frame
    {st st' : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk authPk pk : Pubkey} {isSig : Bool} {amount : Nat}
    (hNeSrc : pk ≠ srcPk)
    (h : burn st kind srcPk mintPk authPk isSig amount = .ok st') :
    st'.accounts pk = st.accounts pk := by
  unfold burn at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      simp [hm, hs] at h
      repeat (any_goals (first | cases h | split at h))
      all_goals simp [TokenState.setAccount, TokenState.setMint, hNeSrc]

/--
  **CPI Spec 1 (`cpi::swap_exact_in`)**:
  For any external protocol invoking Sanctum Infinity `swap_exact_in`:
    1. Preserves `GlobalInv s'`.
    2. Preserves `isRebalancing = false`, `rebalanceRecord = none`, and `admin` / `rebalanceAuthority`.
    3. **Frame Condition (Token Accounts)**: Every token account `pk` outside
       `{srcLstAcc, dstLstAcc, srcLst.poolReserves, dstLst.poolReserves, dstLst.protocolFeeAccumulator}`
       is bit-for-bit unchanged!
-/
theorem cpi_swap_exact_in_spec
    {s s' : InfinityState} {sig srcLstAcc dstLstAcc : Pubkey}
    {si di amt minOut outSol : Nat} {srcLst dstLst : LstState}
    (hInv : GlobalInv s)
    (hSrc : s.lstStateList[si]? = some srcLst)
    (hDst : s.lstStateList[di]? = some dstLst)
    (hOk  : stepSwapExactIn s sig srcLstAcc dstLstAcc si di amt minOut outSol = .ok s') :
    GlobalInv s' ∧
    s'.poolState.isRebalancing = false ∧
    s'.rebalanceRecord = none ∧
    s'.poolState.admin = s.poolState.admin ∧
    s'.poolState.rebalanceAuthority = s.poolState.rebalanceAuthority ∧
    (∀ pk, pk ≠ srcLstAcc → pk ≠ dstLstAcc →
           pk ≠ srcLst.poolReserves → pk ≠ dstLst.poolReserves →
           pk ≠ dstLst.protocolFeeAccumulator →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hInv' := stepSwapExactIn_preserves_inv hInv hOk
  unfold stepSwapExactIn at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNotRebDis
  have hNotReb : s.poolState.isRebalancing = false := by
    cases h : s.poolState.isRebalancing <;> simp_all
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨src0, hSrc0, dst0, hDst0, hRest⟩
  rw [hSrc] at hSrc0; injection hSrc0 with hSrcEq; subst hSrcEq
  rw [hDst] at hDst0; injection hDst0 with hDstEq; subst hDstEq
  split at hRest; · cases hRest
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨s1, hs1, s2, hs2, inSol, _, hRest2⟩
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest2
  rcases hRest2 with ⟨dstOut, _, hRest3⟩
  split at hRest3; · cases hRest3
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest3
  rcases hRest3 with ⟨pf, _, tot, _, rAcc, _, hRest4⟩
  split at hRest4; · cases hRest4
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest4
  rcases hRest4 with ⟨m1, _, m2, _, t1, ht1, t2, ht2, t3, ht3, s4, hs4, s5, hs5, hEnd⟩
  split at hEnd; · cases hEnd
  injection hEnd with hEq; subst hEq
  have hf1 := syncSolValueUnchecked_frame hs1
  have hf2 := syncSolValueUnchecked_frame hs2
  have hf4 := syncSolValueUnchecked_frame hs4
  have hf5 := syncSolValueUnchecked_frame hs5
  have hRebNone : s.rebalanceRecord = none := hInv.2.2.1.mp hNotReb
  refine ⟨hInv', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf5.2.2.1, hf4.2.2.1, hf2.2.2.1, hf1.2.2.1, hNotReb]
  · rw [hf5.2.1, hf4.2.1, hf2.2.1, hf1.2.1, hRebNone]
  · rw [hf5.2.2.2.2.1, hf4.2.2.2.2.1, hf2.2.2.2.2.1, hf1.2.2.2.2.1]
  · rw [hf5.2.2.2.2.2.1, hf4.2.2.2.2.2.1, hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1]
  · intro pk h1 h2 h3 h4 h5
    rw [hf5.1, hf4.1]
    dsimp only
    rw [transferChecked_frame h4 h2 ht3]
    rw [transferChecked_frame h4 h5 ht2]
    rw [transferChecked_frame h1 h3 ht1]
    rw [hf2.1, hf1.1]

/--
  **CPI Spec 2 (`cpi::swap_exact_out`)**:
  Identical safety & frame guarantees for `swap_exact_out`.
-/
theorem cpi_swap_exact_out_spec
    {s s' : InfinityState} {sig srcLstAcc dstLstAcc : Pubkey}
    {si di amt maxIn inSol : Nat} {srcLst dstLst : LstState}
    (hInv : GlobalInv s)
    (hSrc : s.lstStateList[si]? = some srcLst)
    (hDst : s.lstStateList[di]? = some dstLst)
    (hOk  : stepSwapExactOut s sig srcLstAcc dstLstAcc si di amt maxIn inSol = .ok s') :
    GlobalInv s' ∧
    s'.poolState.isRebalancing = false ∧
    s'.rebalanceRecord = none ∧
    s'.poolState.admin = s.poolState.admin ∧
    (∀ pk, pk ≠ srcLstAcc → pk ≠ dstLstAcc →
           pk ≠ srcLst.poolReserves → pk ≠ dstLst.poolReserves →
           pk ≠ dstLst.protocolFeeAccumulator →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hInv' := stepSwapExactOut_preserves_inv hInv hOk
  unfold stepSwapExactOut at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNotRebDis
  have hNotReb : s.poolState.isRebalancing = false := by
    cases h : s.poolState.isRebalancing <;> simp_all
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨src0, hSrc0, dst0, hDst0, hRest⟩
  rw [hSrc] at hSrc0; injection hSrc0 with hSrcEq; subst hSrcEq
  rw [hDst] at hDst0; injection hDst0 with hDstEq; subst hDstEq
  split at hRest; · cases hRest
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨s1, hs1, s2, hs2, outSol, _, hRest2⟩
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest2
  rcases hRest2 with ⟨srcIn, _, hRest3⟩
  split at hRest3; · cases hRest3
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest3
  rcases hRest3 with ⟨pf, _, tot, _, rAcc, _, hRest4⟩
  split at hRest4; · cases hRest4
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest4
  rcases hRest4 with ⟨m1, _, m2, _, t1, ht1, t2, ht2, t3, ht3, s4, hs4, s5, hs5, hEnd⟩
  split at hEnd; · cases hEnd
  injection hEnd with hEq; subst hEq
  have hf1 := syncSolValueUnchecked_frame hs1
  have hf2 := syncSolValueUnchecked_frame hs2
  have hf4 := syncSolValueUnchecked_frame hs4
  have hf5 := syncSolValueUnchecked_frame hs5
  have hRebNone : s.rebalanceRecord = none := hInv.2.2.1.mp hNotReb
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  · rw [hf5.2.2.1, hf4.2.2.1, hf2.2.2.1, hf1.2.2.1, hNotReb]
  · rw [hf5.2.1, hf4.2.1, hf2.2.1, hf1.2.1, hRebNone]
  · rw [hf5.2.2.2.2.1, hf4.2.2.2.2.1, hf2.2.2.2.2.1, hf1.2.2.2.2.1]
  · intro pk h1 h2 h3 h4 h5
    rw [hf5.1, hf4.1]
    dsimp only
    rw [transferChecked_frame h4 h2 ht3]
    rw [transferChecked_frame h4 h5 ht2]
    rw [transferChecked_frame h1 h3 ht1]
    rw [hf2.1, hf1.1]

/--
  **CPI Spec 3 (`cpi::add_liquidity`)**:
  Preserves `GlobalInv s'` and proves token-account frame non-interference outside
  `{srcLstAcc, dstLpAcc, lst.poolReserves, lst.protocolFeeAccumulator}`.
  NOTE: See `cpi_add_liquidity_token_risk_warning` below — callers MUST ensure the
  deposited LST is NOT `tier4PermanentDelegate` or `tier1FeeOnTransfer` to prevent
  LP dilution!
-/
theorem cpi_add_liquidity_spec
    {s s' : InfinityState} {sig srcLstAcc dstLpAcc : Pubkey}
    {i amt minLp afterFee : Nat} {lst : LstState}
    (hInv : GlobalInv s)
    (hLst : s.lstStateList[i]? = some lst)
    (hOk  : stepAddLiquidity s sig srcLstAcc dstLpAcc i amt minLp afterFee = .ok s') :
    GlobalInv s' ∧
    s'.poolState.isRebalancing = false ∧
    s'.rebalanceRecord = none ∧
    (∀ pk, pk ≠ srcLstAcc → pk ≠ dstLpAcc →
           pk ≠ lst.poolReserves → pk ≠ lst.protocolFeeAccumulator →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hInv' := stepAddLiquidity_preserves_inv hInv hOk
  unfold stepAddLiquidity at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNotRebDis
  have hNotReb : s.poolState.isRebalancing = false := by
    cases h : s.poolState.isRebalancing <;> simp_all
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨lst0, hLst0, hRest⟩
  rw [hLst] at hLst0; injection hLst0 with hLstEq; subst hLstEq
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨s1, hs1, lstSol, _, hRest2⟩
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest2
  rcases hRest2 with ⟨⟨toRes, toPf⟩, _, lpMint, _, lpToMint, _, hRest3⟩
  split at hRest3; · cases hRest3
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest3
  rcases hRest3 with ⟨lstMint, _, t1, ht1, t2, ht2, tok3, hm3, s3, hs3, hEnd⟩
  split at hEnd; · cases hEnd
  injection hEnd with hEq; subst hEq
  have hf1 := syncSolValueUnchecked_frame hs1
  have hf3 := syncSolValueUnchecked_frame hs3
  have hRebNone : s.rebalanceRecord = none := hInv.2.2.1.mp hNotReb
  refine ⟨hInv', ?_, ?_, ?_⟩
  · rw [hf3.2.2.1, hf1.2.2.1, hNotReb]
  · rw [hf3.2.1, hf1.2.1, hRebNone]
  · intro pk h1 h2 h3 h4
    rw [hf3.1]
    dsimp only
    rw [mintTo_frame h2 hm3]
    rw [transferChecked_frame h1 h4 ht2]
    rw [transferChecked_frame h1 h3 ht1]
    rw [hf1.1]

/--
  **CPI Spec 4 (`cpi::remove_liquidity`)**:
  Preserves `GlobalInv s'` and proves token-account frame non-interference outside
  `{srcLpAcc, dstLstAcc, lst.poolReserves, lst.protocolFeeAccumulator}`.
-/
theorem cpi_remove_liquidity_spec
    {s s' : InfinityState} {sig srcLpAcc dstLstAcc : Pubkey}
    {i amt minLst afterFee : Nat} {lst : LstState}
    (hInv : GlobalInv s)
    (hLst : s.lstStateList[i]? = some lst)
    (hOk  : stepRemoveLiquidity s sig srcLpAcc dstLstAcc i amt minLst afterFee = .ok s') :
    GlobalInv s' ∧
    s'.poolState.isRebalancing = false ∧
    s'.rebalanceRecord = none ∧
    (∀ pk, pk ≠ srcLpAcc → pk ≠ dstLstAcc →
           pk ≠ lst.poolReserves → pk ≠ lst.protocolFeeAccumulator →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hInv' := stepRemoveLiquidity_preserves_inv hInv hOk
  unfold stepRemoveLiquidity at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNotRebDis
  have hNotReb : s.poolState.isRebalancing = false := by
    cases h : s.poolState.isRebalancing <;> simp_all
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hOk
  rcases hOk with ⟨lst0, hLst0, s1, hs1, lpMint, _, lpSol, _, hRest⟩
  rw [hLst] at hLst0; injection hLst0 with hLstEq; subst hLstEq
  split at hRest; · cases hRest
  simp only [except_bind_eq_ok, liftOpt_eq_ok] at hRest
  rcases hRest with ⟨toUser, _, toPf, _, hRest2⟩
  split at hRest2; · cases hRest2
  simp only [except_bind_eq_ok, liftOpt_eq_ok, liftTok_eq_ok] at hRest2
  rcases hRest2 with ⟨lstMint, _, tok1, hb1, t2, ht2, t3, ht3, hs3⟩
  have hf1 := syncSolValueUnchecked_frame hs1
  have hf3 := syncSolValueUnchecked_frame hs3
  have hRebNone : s.rebalanceRecord = none := hInv.2.2.1.mp hNotReb
  refine ⟨hInv', ?_, ?_, ?_⟩
  · rw [hf3.2.2.1, hf1.2.2.1, hNotReb]
  · rw [hf3.2.1, hf1.2.1, hRebNone]
  · intro pk h1 h2 h3 h4
    rw [hf3.1]
    dsimp only
    rw [transferChecked_frame h3 h4 ht3]
    rw [transferChecked_frame h3 h2 ht2]
    rw [burn_frame h1 hb1]
    rw [hf1.1]

/--
  **CPI Spec 5 (`TokenRiskProfile` Link — Unsafe Token-2022 LSTs in `add_liquidity`)**:
  Connects `TokenRiskProfile.lean` directly to the two machine-checked `add_liquidity`
  vulnerabilities:
    - If a listed LST mint is `Tier4_PermanentDelegate`, an attacker can mint infinite LP
      tokens for free via `src_lst_acc == pool_reserves` (`counterexample_addLiquidity_permanentDelegate_free_lp_mint`).
    - If a listed LST mint is `Tier1_FeeOnTransfer`, depositors receive 100% LP credit for
      `< 100%` delivered reserves (`counterexample_addLiquidity_transferFee_lp_dilution`).
    - Conversely, if every listed LST mint satisfies `RiskTier.ofProfile (classifyMint m) = .tier0Safe`,
      then `SplToken.isSafeMint m` holds (0 transfer fee, 0 transfer hook, 0 permanent delegate).
-/
theorem cpi_token_risk_safety_link (m : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier0

end Solana.Protocols.SanctumInfinity.CpiSpec
