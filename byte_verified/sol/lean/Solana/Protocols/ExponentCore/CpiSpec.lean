/-
  Solana/Protocols/ExponentCore/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking Exponent Finance
  (`ExponentnaRg3CQbW6dqQNZKXp7gtZ9DGMp1cwC4HAS7`) via CPI:
  Postconditions (`VaultInv` / solvency), Frame Conditions, `TokenRiskProfile` gate, `FeatureSet.v2`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.ExponentCore.Global

namespace Solana.Protocols.ExponentCore.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.ExponentCore

/-- Pinned target `FeatureSet` for Exponent Core (`SBPFv2+`). -/
def EXPONENT_CORE_FEATURES : FeatureSet := FeatureSet.v2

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
  **CPI Spec 1 (`cpi::strip`)**:
  Invoking `strip` preserves `VaultInv`, vault solvency
  (`totalSyInEscrow ≥ syForPt + uncollectedSy + treasurySy`), and leaves
  `authority`, `syProgram`, `escrowSy`, `treasurySy`, and `uncollectedSy` unchanged.
-/
theorem cpi_strip_spec
    {v v' : VaultState} {curRate now amountSy amtPy : Nat}
    (hInv : VaultInv v)
    (hOk  : stepStrip v curRate now amountSy = .ok (v', amtPy)) :
    VaultInv v' ∧
    v'.syForPt + v'.uncollectedSy + v'.treasurySy ≤ v'.totalSyInEscrow ∧
    v'.authority = v.authority ∧
    v'.syProgram = v.syProgram ∧
    v'.escrowSy  = v.escrowSy ∧
    v'.treasurySy = v.treasurySy ∧
    v'.uncollectedSy = v.uncollectedSy := by
  have hInv' := stepStrip_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.solvency, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepStrip at hOk
    split at hOk; · cases hOk
    dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, _⟩
    rfl
  )

/--
  **CPI Spec 2 (`cpi::merge`)**:
  Invoking `merge` (active or post-expiry, including rate slashing below ATH watermark)
  preserves `VaultInv`, vault solvency, and leaves `authority`, `syProgram`, `escrowSy`,
  and `uncollectedSy` unchanged.
-/
theorem cpi_merge_spec
    {v v' : VaultState} {curRate now amountPy amtSy : Nat}
    (hInv : VaultInv v)
    (hOk  : stepMerge v curRate now amountPy = .ok (v', amtSy)) :
    VaultInv v' ∧
    v'.syForPt + v'.uncollectedSy + v'.treasurySy ≤ v'.totalSyInEscrow ∧
    v'.authority = v.authority ∧
    v'.syProgram = v.syProgram ∧
    v'.escrowSy  = v.escrowSy ∧
    v'.uncollectedSy = v.uncollectedSy := by
  have hInv' := stepMerge_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.solvency, ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepMerge at hOk
    dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, _⟩
    rfl
  )

/--
  **CPI Spec 3 (`cpi::collect_interest`)**:
  Invoking `collect_interest` preserves `VaultInv`, exact fee split `userSy + feeSy = amt`,
  and leaves `authority`, `syProgram`, `escrowSy`, `ptSupply`, and `treasurySy` unchanged.
-/
theorem cpi_collect_interest_spec
    {v v' : VaultState} {pos pos' : YtPosition} {amt userSy feeSy : Nat}
    (hInv : VaultInv v)
    (hOk  : stepCollectInterest v pos amt = .ok (v', pos', userSy, feeSy)) :
    VaultInv v' ∧
    v'.syForPt + v'.uncollectedSy + v'.treasurySy ≤ v'.totalSyInEscrow ∧
    userSy + feeSy = amt ∧
    v'.authority = v.authority ∧
    v'.ptSupply  = v.ptSupply ∧
    v'.treasurySy = v.treasurySy := by
  have ⟨hInv', hSum⟩ := stepCollectInterest_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.solvency, hSum, ?_, ?_, ?_⟩
  all_goals (
    unfold stepCollectInterest at hOk
    split at hOk; · cases hOk
    dsimp only at hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  )

/--
  **CPI Spec 4 (`TokenRiskProfile` Warning for Emission Instructions)**:
  Any external integrator or admin adding an emission mint to `CollectEmission` /
  `MarketCollectEmission` / `ClaimFarmEmissions` MUST verify `isSafeMint m` (no Token-2022
  `TransferFeeConfig`, `TransferHook`, `PermanentDelegate`, or `NonTransferable`).
-/
theorem cpi_emission_token_risk_safe_gate (m : Mint)
    (hFee  : (classifyMint m).hasTransferFee = false)
    (hHook : (classifyMint m).hasTransferHook = false)
    (hPD   : (classifyMint m).hasPermanentDelegate = false)
    (hNT   : (classifyMint m).isNonTransferable = false) :
    isSafeMint m :=
  cleanProfile_implies_isSafeMint m hFee hHook hPD hNT

end Solana.Protocols.ExponentCore.CpiSpec
