/-
  Solana/Protocols/DriftV2/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for Drift Protocol v2 (`programs/drift/src/`)

  Provides reusable CPI contract theorems (postcondition + frame conditions +
  `TokenRiskProfile` classification links + `compose4_inductive_invariant`) for any
  external Solana protocol invoking Drift v2 (`deposit`, `withdraw`,
  `update_spot_market_cumulative_interest`, `swap_base_asset`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.DriftV2.Global

namespace Solana.Protocols.DriftV2.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.DriftV2

/-- Pinned target `FeatureSet` for Drift Protocol v2 (Agave / SBPFv2). -/
def DRIFT_V2_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`cpi::deposit`)**:
    Preserves `GlobalInv s'` and leaves all perp markets, other spot markets,
    and all token accounts outside `{userTokPk, m.vault}` bit-for-bit unchanged. -/
theorem cpi_deposit_spec
    {s s' : DriftState} {idx amount : Nat} {userTokPk authPk : Pubkey}
    (hInv : GlobalInv s)
    (hDist : VaultsDistinctFrom s idx userTokPk ∧
      ∀ m, s.spotMarkets idx = some m → VaultsDistinctFrom s idx m.vault)
    (hOk : stepDeposit s idx userTokPk authPk amount = .ok s') :
    GlobalInv s' ∧
    s'.perpMarkets = s.perpMarkets ∧
    (∀ j, j ≠ idx → s'.spotMarkets j = s.spotMarkets j) ∧
    (∀ m, s.spotMarkets idx = some m →
      ∀ pk, pk ≠ userTokPk → pk ≠ m.vault →
            s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv := stepDeposit_preserves_inv hInv hDist hOk
  unfold stepDeposit at hOk
  cases hm : s.spotMarkets idx with
  | none => rw [hm] at hOk; cases hOk
  | some m =>
    rw [hm] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hmint : s.tokens.mints m.mint with
    | none => rw [hmint] at hOk; cases hOk
    | some mint =>
      rw [hmint] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases ht : transferChecked s.tokens m.tokenProgram userTokPk m.mint m.vault authPk true amount mint.decimals with
      | error _ => rw [ht] at hOk; cases hOk
      | ok out =>
        rw [ht] at hOk; dsimp only at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        cases hOk
        refine ⟨hGInv, rfl, fun j hj => by simp [DriftState.setSpot, hj], ?_⟩
        intro m0 hm0 pk h1 h2
        cases hm0
        exact transferChecked_frame h1 h2 ht

/-- **CPI Spec 2 (`cpi::withdraw`)**:
    Preserves `GlobalInv s'` and leaves all perp markets, other spot markets,
    and all token accounts outside `{userTokPk, m.vault}` bit-for-bit unchanged. -/
theorem cpi_withdraw_spec
    {s s' : DriftState} {idx amount : Nat} {userTokPk : Pubkey}
    (hInv : GlobalInv s)
    (hDist : VaultsDistinctFrom s idx userTokPk ∧
      ∀ m, s.spotMarkets idx = some m → VaultsDistinctFrom s idx m.vault)
    (hOk : stepWithdraw s idx userTokPk amount = .ok s') :
    GlobalInv s' ∧
    s'.perpMarkets = s.perpMarkets ∧
    (∀ j, j ≠ idx → s'.spotMarkets j = s.spotMarkets j) ∧
    (∀ m, s.spotMarkets idx = some m →
      ∀ pk, pk ≠ userTokPk → pk ≠ m.vault →
            s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv := stepWithdraw_preserves_inv hInv hDist hOk
  unfold stepWithdraw at hOk
  cases hm : s.spotMarkets idx with
  | none => rw [hm] at hOk; cases hOk
  | some m =>
    rw [hm] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hmint : s.tokens.mints m.mint with
    | none => rw [hmint] at hOk; cases hOk
    | some mint =>
      rw [hmint] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases ht : transferChecked s.tokens m.tokenProgram m.vault m.mint userTokPk s.driftSigner true amount mint.decimals with
      | error _ => rw [ht] at hOk; cases hOk
      | ok out =>
        rw [ht] at hOk; dsimp only at hOk
        cases hv' : out.newState.accounts m.vault with
        | none => rw [hv'] at hOk; cases hOk
        | some v' =>
          rw [hv'] at hOk; dsimp only at hOk
          obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
          cases hOk
          refine ⟨hGInv, rfl, fun j hj => by simp [DriftState.setSpot, hj], ?_⟩
          intro m0 hm0 pk h1 h2
          cases hm0
          exact transferChecked_frame h2 h1 ht

/-- **CPI Spec 3 (`cpi::update_spot_market_cumulative_interest`)**:
    Preserves `GlobalInv s'` and leaves all perp markets, token accounts,
    and unrelated spot markets bit-for-bit unchanged. -/
theorem cpi_update_spot_interest_spec
    {s s' : DriftState} {idx now borrowRate : Nat}
    (hInv : GlobalInv s)
    (hOk : stepUpdateSpotInterest s idx now borrowRate = .ok s') :
    GlobalInv s' ∧
    s'.perpMarkets = s.perpMarkets ∧
    s'.tokens = s.tokens ∧
    (∀ j, j ≠ idx → s'.spotMarkets j = s.spotMarkets j) := by
  have hGInv := stepUpdateSpotInterest_preserves_inv hInv hOk
  unfold stepUpdateSpotInterest at hOk
  cases hm : s.spotMarkets idx with
  | none => rw [hm] at hOk; cases hOk
  | some m =>
    rw [hm] at hOk; dsimp only at hOk
    split at hOk
    · cases hOk; exact ⟨hGInv, rfl, rfl, fun _ _ => rfl⟩
    · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      split at hOk
      · cases hOk; exact ⟨hGInv, rfl, rfl, fun _ _ => rfl⟩
      · split at hOk
        · cases hOk; exact ⟨hGInv, rfl, rfl, fun _ _ => rfl⟩
        · cases hv : s.tokens.accounts m.vault with
          | none => rw [hv] at hOk; cases hOk
          | some v =>
            rw [hv] at hOk; dsimp only at hOk
            obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
            cases hOk
            exact ⟨hGInv, rfl, rfl, fun j hj => by simp [DriftState.setSpot, hj]⟩

/-- **CPI Spec 4 (`cpi::swap_base_asset`)**:
    Preserves `GlobalInv s'` and leaves all spot markets, token accounts,
    and unrelated perp markets bit-for-bit unchanged. -/
theorem cpi_swap_perp_amm_spec
    {s s' : DriftState} {idx swapAmt : Nat} {dir : SwapDirection}
    (hInv : GlobalInv s)
    (hOk : stepSwapPerpAmm s idx swapAmt dir = .ok s') :
    GlobalInv s' ∧
    s'.spotMarkets = s.spotMarkets ∧
    s'.tokens = s.tokens ∧
    (∀ j, j ≠ idx → s'.perpMarkets j = s.perpMarkets j) := by
  have hGInv := stepSwapPerpAmm_preserves_inv hInv hOk
  unfold stepSwapPerpAmm at hOk
  cases ha : s.perpMarkets idx with
  | none => rw [ha] at hOk; cases hOk
  | some a =>
    rw [ha] at hOk; dsimp only at hOk
    cases hOut : calculateSwapOutput swapAmt a.baseAssetReserve dir a.sqrtK with
    | error _ => rw [hOut] at hOk; cases hOk
    | ok pair =>
      rcases pair with ⟨newQuote, newBase⟩
      rw [hOut] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases hOk
      exact ⟨hGInv, rfl, rfl, fun j hj => by simp [DriftState.setPerp, hj]⟩

/-! ### TokenRiskProfile Classification Links -/

/-- Any `Tier0` (`tier0Safe`) mint passes `validateMintFee` and satisfies `isSafeMint`. -/
theorem tier0_mint_safe_for_drift (m : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    validateMintFee m = true ∧ isSafeMint m := by
  have hSafe := tier0_implies_isSafeMint m hTier0
  refine ⟨?_, hSafe⟩
  rcases hSafe with hSpl | ⟨hFee, _, _, _⟩
  · simp [validateMintFee, hSpl]
  · unfold validateMintFee
    cases hk : m.programKind <;> simp [hFee]

/-- **Risk Warning (`Tier4_PermanentDelegate`)**: Any `Tier4` mint with `transferFee = none`
    passes Drift v2's `validateMintFee` (`controller/token.rs:214-227`), yet carries an
    active `permanentDelegate = some d` that can bypass `drift_signer` vault ownership! -/
theorem tier4_mint_exposed_in_drift (m : Mint)
    (hTier4 : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate)
    (hNoFee : m.extensions.transferFee = none) :
    validateMintFee m = true ∧
    (m.programKind = .token2022 ∧ ∃ d, m.extensions.permanentDelegate = some d) := by
  have hPD := tier4_has_permanentDelegate m hTier4
  exact ⟨by unfold validateMintFee; simp [hPD.1, hNoFee], hPD⟩

end Solana.Protocols.DriftV2.CpiSpec
