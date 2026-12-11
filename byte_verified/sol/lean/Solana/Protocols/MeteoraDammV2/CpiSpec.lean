/-
  Solana/Protocols/MeteoraDammV2/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for Meteora DAMM v2 (`cp-amm`)

  Provides reusable CPI contracts for external Solana protocols invoking Meteora DAMM v2:
    1. Caller Postconditions (`GlobalInv s'` & locked/vested liquidity preservation).
    2. Frame Conditions (unrelated pools, positions, `tokenBadges`, & token accounts unchanged).
    3. `TokenRiskProfile` classification link (`tier0Safe` vs `TokenBadge`-whitelisted
       `tier4PermanentDelegate` pools exposed to self-transfer vault drain!).
    4. Content-Addressed Feature-Gate Pinning (`FeatureSet.v2`).
-/

import Solana.FeatureGates
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.MeteoraDammV2.Global

namespace Solana.Protocols.MeteoraDammV2.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.MeteoraDammV2

/-- Pinned target `FeatureSet` for Meteora DAMM v2 (`solana = 4.1.2`, SBPFv2+). -/
def METEORA_DAMM_V2_FEATURES : FeatureSet := FeatureSet.v2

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
  cases hm : st.mints mintPk <;> cases hs : st.accounts srcPk <;> cases hd : st.accounts dstPk <;>
    simp [hm, hs, hd] at h
  repeat (any_goals (first | cases h | split at h))
  all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

/-- **CPI Spec 1 (`cpi::swap` / `cpi::swap2` A→B ExactIn)**:
    1. Preserves `GlobalInv s'` under `SwapSafePrecond`.
    2. Frame: `positions`, `tokenBadges`, other pools, and unrelated token accounts are UNCHANGED. -/
theorem cpi_swap_exact_in_spec
    {s s' : DammState} {poolPk payer inputTokPk outputTokPk : Pubkey}
    {amountIn minOut rawOut feeAmt : Nat}
    (hInv  : GlobalInv s)
    (hSafe : SwapSafePrecond s inputTokPk outputTokPk)
    (hOk   : stepSwapExactInAtoB s poolPk payer inputTokPk outputTokPk
               amountIn minOut rawOut feeAmt = .ok s') :
    GlobalInv s' ∧
    s'.positions = s.positions ∧
    s'.tokenBadges = s.tokenBadges ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ p, s.pools poolPk = some p →
      ∀ pk, pk ≠ inputTokPk → pk ≠ outputTokPk →
            pk ≠ p.tokenAVault → pk ≠ p.tokenBVault →
            s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv : GlobalInv s' := stepSwapExactInAtoB_preserves_inv hInv hSafe hOk
  unfold stepSwapExactInAtoB at hOk
  cases hp : s.pools poolPk with
  | none => simp [hp] at hOk
  | some p0 =>
    simp only [hp] at hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    cases hmA : s.tokens.mints p0.tokenAMint <;> cases hmB : s.tokens.mints p0.tokenBMint <;>
      simp only [hmA, hmB] at hOk
    all_goals try cases hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    rcases dite_err_eq_ok hOk with ⟨_, hOk⟩; rcases dite_err_eq_ok hOk with ⟨_, hOk⟩
    cases hsf : splitFees p0.poolFees feeAmt false <;> simp only [hsf] at hOk
    · cases hOk
    rcases dite_err_eq_ok hOk with ⟨_, hOk⟩
    split at hOk; · cases hOk
    rename_i out1 ht1
    split at hOk; · cases hOk
    rename_i out2 ht2
    cases hOk
    have ht1' := liftToken_ok_iff.mp ht1; have ht2' := liftToken_ok_iff.mp ht2
    refine ⟨hGInv, rfl, rfl, ?_, ?_⟩
    · intro otherPk hNe; simp [DammState.setPool, hNe]
    · intro p hp' pk h1 h2 h3 h4
      cases hp'; dsimp only
      rw [transferChecked_frame h4 h2 ht2', transferChecked_frame h1 h3 ht1']

/-- **CPI Spec 2 (`cpi::remove_liquidity`)**:
    1. Preserves `vestedLiquidity` and `permanentLockedLiquidity` (cannot withdraw locked funds).
    2. Frame: `tokenBadges`, other pools, other positions, and unrelated token accounts are UNCHANGED. -/
theorem cpi_remove_liquidity_spec
    {s s' : DammState} {poolPk posPk tokAPk tokBPk : Pubkey}
    {liqDelta amtA amtB minA minB : Nat} {pos : PositionState}
    (hPos : s.positions posPk = some pos)
    (hOk  : stepRemoveLiquidity s poolPk posPk tokAPk tokBPk liqDelta amtA amtB minA minB = .ok s') :
    (∃ pos', s'.positions posPk = some pos' ∧
      pos'.vestedLiquidity = pos.vestedLiquidity ∧
      pos'.permanentLockedLiquidity = pos.permanentLockedLiquidity) ∧
    s'.tokenBadges = s.tokenBadges ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ otherPos, otherPos ≠ posPk → s'.positions otherPos = s.positions otherPos) ∧
    (∀ p, s.pools poolPk = some p →
      ∀ pk, pk ≠ tokAPk → pk ≠ tokBPk → pk ≠ p.tokenAVault → pk ≠ p.tokenBVault →
            s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hLock := stepRemoveLiquidity_preserves_locked hPos hOk
  unfold stepRemoveLiquidity at hOk
  cases hp : s.pools poolPk with
  | none => simp [hp, hPos] at hOk
  | some p0 =>
    simp only [hp, hPos] at hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    cases hmA : s.tokens.mints p0.tokenAMint <;> cases hmB : s.tokens.mints p0.tokenBMint <;>
      simp only [hmA, hmB] at hOk
    all_goals try cases hOk
    rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
    split at hOk; · cases hOk
    rename_i out1 ht1
    split at hOk; · cases hOk
    rename_i out2 ht2
    cases hOk
    have ht1' := liftToken_ok_iff.mp ht1; have ht2' := liftToken_ok_iff.mp ht2
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · obtain ⟨pos', h1, h2, h3, _⟩ := hLock; exact ⟨pos', h1, h2, h3⟩
    · intro otherPk hNe; simp [DammState.setPosition, DammState.setPool, hNe]
    · intro otherPos hNe; simp [DammState.setPosition, DammState.setPool, hNe]
    · intro p hp' pk h1 h2 h3 h4
      cases hp'; dsimp only
      rw [transferChecked_frame h4 h2 ht2', transferChecked_frame h3 h1 ht1']

/-- **Token Risk Classification Link 1 (`Tier0` Safe Mints)**:
    Any `tier0Safe` mint passes `isPermissionlessSupportedMint` without a `TokenBadge`
    and satisfies `SplToken.isSafeMint` (exact delivery, zero CPI hook, zero permanent delegate). -/
theorem tier0_mint_permissionless_and_safe (s : DammState) (mintPk : Pubkey) (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isPermissionlessSupportedMint m = true ∧
    validateMint s mintPk m none = .ok () ∧
    isSafeMint m := by
  have hSafe := tier0_implies_isSafeMint m hTier
  have hPerm : isPermissionlessSupportedMint m = true := by
    unfold isPermissionlessSupportedMint
    rcases hSafe with hSpl | ⟨_, hHook, hPD, hNT⟩
    · simp [hSpl]
    · cases hk : m.programKind <;> simp [hHook, hPD, hNT]
  exact ⟨hPerm, by simp [validateMint, hPerm], hSafe⟩

/-- **Token Risk Classification Link 2 (`Tier4` `PermanentDelegate` Risk Gate)**:
    Any `tier4PermanentDelegate` mint is REJECTED permissionlessly (`utils/token.rs:260`)
    and can ONLY enter a Meteora DAMM v2 pool via `TokenBadge` whitelisting (`utils/token.rs:283-303`)
    — exposing that pool to the `PermanentDelegate` self-transfer drain proved in
    `counterexample_permanent_delegate_swap_self_transfer` and
    `counterexample_permanent_delegate_add_liquidity_self_transfer`! -/
theorem tier4_mint_blocked_permissionlessly (s : DammState) (mintPk : Pubkey) (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    isPermissionlessSupportedMint m = false ∧
    validateMint s mintPk m none = .error .invalidTokenBadge ∧
    poolExposedToPermanentDelegate m m = true := by
  obtain ⟨h22, d, hPD⟩ := tier4_has_permanentDelegate m hTier
  have hPerm : isPermissionlessSupportedMint m = false := by
    simp [isPermissionlessSupportedMint, h22, hPD]
  refine ⟨hPerm, by simp [validateMint, hPerm], ?_⟩
  simp [poolExposedToPermanentDelegate, classifyMint, h22, hPD]

end Solana.Protocols.MeteoraDammV2.CpiSpec
