/-
  Solana/Protocols/SolanaPerpetuals/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Solana Labs Perpetuals Reference (`programs/perpetuals`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SolanaPerpetuals.Global

namespace Solana.Protocols.SolanaPerpetuals.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.SolanaPerpetuals

/-- Pinned target `FeatureSet` for `perpetuals` (Anchor 0.27 / `anchor_spl::token`, SBPFv0). -/
def PERPETUALS_FEATURES : FeatureSet := FeatureSet.v0

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- Classic SPL Token mints without a freeze authority are `Tier0_Safe` under the hardened
    Perpetuals program (`anchor_spl::token::Token` transfers exact amounts with no fee/hook). -/
theorem perps_classic_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- Any Token-2022 mint with transfer fees is **AT RISK** (not `Tier0_Safe`): Perpetuals
    credits `custody.assets.owned` / `collateral` by the nominal `amount_in` without checking
    pre/post vault balance delta, causing vault under-collateralization if Token-2022 fees apply. -/
theorem perps_token2022_at_risk (m : Mint)
    (hKind : m.programKind = .token2022) (hFee : m.extensions.transferFee.isSome = true) :
    RiskTier.ofProfile (classifyMint m) ≠ .tier0Safe := by
  intro h
  simp only [RiskTier.ofProfile, classifyMint, hKind, hFee] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h

/-! ### 2. Caller-Facing CPI Hoare Specifications (Hardened Protocol) -/

/-- **CPI Spec 1 (`AddLiquidity`)**: Preserves `HardenedInv`, conserves `user + vault` on custody `cid`,
    increases `assetsOwned` by `amountIn`, and frames all positions & unrelated users/custodies. -/
theorem cpi_addLiquidity_spec {s s' : PerpsState} {user : Pubkey} {cid amountIn : Nat}
    (hInv : HardenedInv s)
    (hOk : stepPerpsHardened s (.addLiquidity user cid amountIn) = .ok s') :
    HardenedInv s' ∧
    cid ≤ 1 ∧ amountIn > 0 ∧
    s'.userTok user cid + (s'.getCustody cid).vaultBal = s.userTok user cid + (s.getCustody cid).vaultBal ∧
    (s'.getCustody cid).assetsOwned = (s.getCustody cid).assetsOwned + amountIn ∧
    (∀ k, s'.positions k = s.positions k) ∧
    (∀ u c, (u ≠ user ∨ c ≠ cid) → s'.userTok u c = s.userTok u c) := by
  have hInv' := stepPerpsHardened_preserves hInv hOk
  unfold stepPerpsHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  by_cases hc : cid = 0
  · subst hc
    refine ⟨hInv', by omega, by omega, ?_, ?_, fun _ => rfl, ?_⟩
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte, and_self] at *; omega
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte]
    · intro u c hne; simp only [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte]
      have : ¬(u = user ∧ c = 0) := fun ⟨h1, h2⟩ => hne.elim (fun h => h h1) (fun h => h h2)
      simp [this]
  · refine ⟨hInv', by omega, by omega, ?_, ?_, fun _ => by simp [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc], ?_⟩
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte, and_self] at *; omega
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte]
    · intro u c hne; simp only [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte]
      have : ¬(u = user ∧ c = cid) := fun ⟨h1, h2⟩ => hne.elim (fun h => h h1) (fun h => h h2)
      simp [this]

/-- **CPI Spec 2 (`RemoveLiquidity`)**: Preserves `HardenedInv` (including `assetsOwned ≥ assetsLocked`),
    conserves `user + vault` on custody `cid`, burns `lpIn`, and frames all positions & unrelated users. -/
theorem cpi_removeLiquidity_spec {s s' : PerpsState} {user : Pubkey} {cid lpIn : Nat}
    (hInv : HardenedInv s)
    (hOk : stepPerpsHardened s (.removeLiquidity user cid lpIn) = .ok s') :
    HardenedInv s' ∧
    cid ≤ 1 ∧ lpIn > 0 ∧
    s'.lpSupply + lpIn = s.lpSupply ∧
    s'.lpBal user + lpIn = s.lpBal user ∧
    s'.userTok user cid + (s'.getCustody cid).vaultBal = s.userTok user cid + (s.getCustody cid).vaultBal ∧
    (s'.getCustody cid).assetsOwned ≥ (s'.getCustody cid).assetsLocked ∧
    (∀ k, s'.positions k = s.positions k) ∧
    (∀ u, u ≠ user → s'.lpBal u = s.lpBal u) := by
  have hInv' := stepPerpsHardened_preserves hInv hOk
  unfold stepPerpsHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  have hSupGe : lpIn ≤ s.lpSupply := Nat.le_trans (by omega) (sumLe_single hInv.2.2.2.2.2.2.2.2.1 user)
  by_cases hc : cid = 0
  · subst hc
    refine ⟨hInv', by omega, by omega, by dsimp only; omega, ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · simp only [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte]; omega
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte, and_self] at *; omega
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte] at *; omega
    · intro u hne; simp [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hne]
  · refine ⟨hInv', by omega, by omega, by dsimp only; omega, ?_, ?_, ?_, fun _ => by simp [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc], ?_⟩
    · simp only [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte]; omega
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte, and_self] at *; omega
    · simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte] at *; omega
    · intro u hne; simp [PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, hne]

/-- **CPI Spec 3 (`OpenShort`)**: Preserves `HardenedInv`, conserves `user + c1.vaultBal`, locks
    `lockedAmt`, credits LP fee share `(feeAmt - pFee)` to `c1.assetsOwned` (SP-5 fix), and frames
    unrelated positions & users. -/
theorem cpi_openShort_spec {s s' : PerpsState} {user : Pubkey} {pid collatAmt lockedAmt borrowUsd feeAmt : Nat}
    (hInv : HardenedInv s)
    (hOk : stepPerpsHardened s (.openShort user pid collatAmt lockedAmt borrowUsd feeAmt) = .ok s') :
    HardenedInv s' ∧
    s'.userTok user 1 + s'.c1.vaultBal = s.userTok user 1 + s.c1.vaultBal ∧
    s'.c1.assetsLocked = s.c1.assetsLocked + lockedAmt ∧
    s'.c1.assetsOwned = s.c1.assetsOwned + (feeAmt - feeCeil s.c0.protocolShareBps feeAmt) ∧
    (s'.positions pid).active = true ∧
    (∀ k, k ≠ pid → s'.positions k = s.positions k) ∧
    (∀ u, s'.lpBal u = s.lpBal u) := by
  have hInv' := stepPerpsHardened_preserves hInv hOk
  unfold stepPerpsHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  refine ⟨hInv', ?_, rfl, rfl, by simp [PerpsState.setPos], fun k hne => by simp [PerpsState.setPos, PerpsState.setUserTok, hne], fun _ => rfl⟩
  simp only [PerpsState.setUserTok, PerpsState.setPos, and_self, ↓reduceIte]; omega

/-- **CPI Spec 4 (`CloseShort`)**: Preserves `HardenedInv`, conserves `user + c1.vaultBal`,
    decrements BOTH `c0` & `c1` `shortOpenPositions` (SP-2 fix), preserves `c1.assetsOwned ≥ c1.assetsLocked`
    (SP-3 fix), closes `positions pid`, and frames unrelated positions & LP balances. -/
theorem cpi_closeShort_spec {s s' : PerpsState} {user : Pubkey} {pid payoutAmt feeAmt : Nat}
    (hInv : HardenedInv s)
    (hOk : stepPerpsHardened s (.closeShort user pid payoutAmt feeAmt) = .ok s') :
    HardenedInv s' ∧
    s'.userTok user 1 + s'.c1.vaultBal = s.userTok user 1 + s.c1.vaultBal ∧
    s'.c0.shortOpenPositions + 1 = s.c0.shortOpenPositions ∧
    s'.c1.shortOpenPositions + 1 = s.c1.shortOpenPositions ∧
    s'.c1.assetsOwned ≥ s'.c1.assetsLocked ∧
    (s'.positions pid).active = false ∧
    (∀ k, k ≠ pid → s'.positions k = s.positions k) ∧
    (∀ u, s'.lpBal u = s.lpBal u) := by
  have hInv' := stepPerpsHardened_preserves hInv hOk
  unfold stepPerpsHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  refine ⟨hInv', ?_, by dsimp only; omega, by dsimp only; omega, hInv'.2.2.2.2.2.2.2.1, by simp [PerpsState.setPos], fun k hne => by simp [PerpsState.setPos, PerpsState.setUserTok, hne], fun _ => rfl⟩
  simp only [PerpsState.setUserTok, PerpsState.setPos, and_self, ↓reduceIte]; omega

/-- **CPI Spec 5 (`RemoveCollateral`)**: Preserves `HardenedInv`, enforces `rcvMint = c1.mint` (SP-4 fix),
    conserves `user + c1.vaultBal`, and frames unrelated positions & `c0`. -/
theorem cpi_removeCollateral_spec {s s' : PerpsState} {user : Pubkey} {pid : Nat} {rcvMint : Pubkey} {amt : Nat}
    (hInv : HardenedInv s)
    (hOk : stepPerpsHardened s (.removeCollateral user pid rcvMint amt) = .ok s') :
    HardenedInv s' ∧
    rcvMint = s.c1.mint ∧
    s'.userTok user 1 + s'.c1.vaultBal = s.userTok user 1 + s.c1.vaultBal ∧
    s'.c0 = s.c0 ∧
    (∀ k, k ≠ pid → s'.positions k = s.positions k) ∧
    (∀ u, s'.lpBal u = s.lpBal u) := by
  have hInv' := stepPerpsHardened_preserves hInv hOk
  unfold stepPerpsHardened at hOk; dsimp only at hOk
  have h1 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; injection hOk with hs'; subst hs'
  have hMint : rcvMint = s.c1.mint := Decidable.byContradiction (fun hne => h1 (Or.inr (Or.inr (Or.inr (Or.inr hne)))))
  refine ⟨hInv', hMint, ?_, rfl, fun k hne => by simp [PerpsState.setPos, PerpsState.setUserTok, hne], fun _ => rfl⟩
  simp only [PerpsState.setUserTok, PerpsState.setPos, and_self, ↓reduceIte]; omega

end Solana.Protocols.SolanaPerpetuals.CpiSpec
