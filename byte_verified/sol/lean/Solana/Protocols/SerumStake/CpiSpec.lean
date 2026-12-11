/-
  Solana/Protocols/SerumStake/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Serum Staking (`registry` + `lockup`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SerumStake.Global

namespace Solana.Protocols.SerumStake.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.SerumStake

/-- Pinned target `FeatureSet` for Serum Staking (`solana-program 1.6.6`, Anchor `0.4.4`, SBPFv0). -/
def SERUM_STAKE_FEATURES : FeatureSet := FeatureSet.v0

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- Classic SPL Token mints without a freeze authority are `Tier0_Safe` (`isSafeMint`) under
    Serum Staking (both `registry` and `lockup` hardcode `token_program.key == &token::ID`). -/
theorem serumStake_classic_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- Token-2022 mints with transfer fees are **AT RISK** (`≠ tier0Safe`) and incompatible with
    Serum Staking's hardcoded legacy `token::ID` checks (`registry/src/lib.rs:731`, `lockup/src/lib.rs:218`). -/
theorem serumStake_token2022_fee_at_risk (m : Mint)
    (hKind : m.programKind = .token2022) (hFee : m.extensions.transferFee.isSome = true) :
    RiskTier.ofProfile (classifyMint m) ≠ .tier0Safe := by
  intro h
  simp only [RiskTier.ofProfile, classifyMint, hKind, hFee] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h

/-- Token-2022 mints with a `PermanentDelegate` are `Tier4_PermanentDelegate` (highest risk). -/
theorem serumStake_token2022_pd_tier4 (m : Mint) (d : Pubkey)
    (hKind : m.programKind = .token2022) (hPd : m.extensions.permanentDelegate = some d) :
    RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate := by
  simp [RiskTier.ofProfile, classifyMint, hKind, hPd]

/-! ### 2. Caller-Facing CPI Hoare Specifications (Hardened Protocol) -/

/-- **CPI Spec 1 (`Stake`)**: Preserves `HardenedInv`, conserves `attVault + attVaultStake`,
    mints exact `sptAmt`, updates `attLastStakeTs = s.clock`, and frames honest/vendor balances. -/
theorem cpi_stake_spec {s s' : HardenedState} {sptAmt : Nat}
    (hInv : HardenedInv s) (hOk : stepHardened s (.stake sptAmt) = .ok s') :
    HardenedInv s' ∧
    s'.attVault + s'.attVaultStake = s.attVault + s.attVaultStake ∧
    s'.attSpt = s.attSpt + sptAmt ∧
    s'.attLastStakeTs = s.clock ∧
    s'.honSpt = s.honSpt ∧ s'.honVaultStake = s.honVaultStake ∧ s'.vendorVault = s.vendorVault := by
  have hInv' := (stepHardened_preserves hInv hOk).1
  unfold stepHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; injection hOk with hs'; subst hs'; dsimp only
  exact ⟨hInv', by omega, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`StartUnstake`)**: Preserves `HardenedInv`, burns `sptAmt`, conserves
    `vaultStake + vaultPw`, persists `attLastStakeTs = s.clock`, and frames `vendorVault`. -/
theorem cpi_startUnstake_spec {s s' : HardenedState} {sptAmt : Nat}
    (hInv : HardenedInv s) (hOk : stepHardened s (.startUnstake true sptAmt) = .ok s') :
    HardenedInv s' ∧
    s'.attSpt + sptAmt = s.attSpt ∧
    s'.attVaultStake + s'.attVaultPw = s.attVaultStake + s.attVaultPw ∧
    s'.attLastStakeTs = s.clock ∧
    s'.honSpt = s.honSpt ∧ s'.vendorVault = s.vendorVault := by
  have hInv' := (stepHardened_preserves hInv hOk).1
  unfold stepHardened at hOk; dsimp only at hOk
  esplit hOk; have hC := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hC
  injection hOk with hs'; subst hs'; dsimp only
  exact ⟨hInv', by omega, by omega, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`EndUnstake`)**: Preserves `HardenedInv`, conserves `attVaultPw + attVault`,
    and frames `attSpt`, `honSpt`, and `vendorVault`. -/
theorem cpi_endUnstake_spec {s s' : HardenedState} {amt : Nat}
    (hInv : HardenedInv s) (hOk : stepHardened s (.endUnstake true amt) = .ok s') :
    HardenedInv s' ∧
    s'.attVaultPw + s'.attVault = s.attVaultPw + s.attVault ∧
    s'.attSpt = s.attSpt ∧ s'.honSpt = s.honSpt ∧ s'.vendorVault = s.vendorVault := by
  have hInv' := (stepHardened_preserves hInv hOk).1
  unfold stepHardened at hOk; dsimp only at hOk
  esplit hOk; injection hOk with hs'; subst hs'; dsimp only
  exact ⟨hInv', by omega, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`Withdraw`)**: Preserves `HardenedInv`, conserves `attVault + attWallet`,
    and frames `attSpt`, `honSpt`, and `vendorVault`. -/
theorem cpi_withdraw_spec {s s' : HardenedState} {amt : Nat}
    (hInv : HardenedInv s) (hOk : stepHardened s (.withdraw amt) = .ok s') :
    HardenedInv s' ∧
    s'.attVault + s'.attWallet = s.attVault + s.attWallet ∧
    s'.attSpt = s.attSpt ∧ s'.honSpt = s.honSpt ∧ s'.vendorVault = s.vendorVault := by
  have hInv' := (stepHardened_preserves hInv hOk).1
  unfold stepHardened at hOk; dsimp only at hOk
  esplit hOk; injection hOk with hs'; subst hs'; dsimp only
  exact ⟨hInv', by omega, rfl, rfl, rfl⟩

/-- **CPI Spec 5 (`ClaimReward`)**: Preserves `HardenedInv`, enforces strict `attLastStakeTs < vendorStartTs`,
    marks `attClaimed = true`, conserves `vendorVault + attWallet`, and frames `attSpt` and `honSpt`. -/
theorem cpi_claimReward_spec {s s' : HardenedState}
    (hInv : HardenedInv s) (hOk : stepHardened s (.claimReward true) = .ok s') :
    HardenedInv s' ∧
    s.attLastStakeTs < s.vendorStartTs ∧
    s'.attClaimed = true ∧
    s'.vendorVault + s'.attWallet = s.vendorVault + s.attWallet ∧
    s'.attSpt = s.attSpt ∧ s'.honSpt = s.honSpt := by
  have hInv' := (stepHardened_preserves hInv hOk).1
  unfold stepHardened at hOk; dsimp only at hOk
  esplit hOk; have hC := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; injection hOk with hs'; subst hs'; dsimp only
  have hLt : s.attLastStakeTs < s.vendorStartTs := by simp_all
  exact ⟨hInv', hLt, rfl, by omega, rfl, rfl⟩

end Solana.Protocols.SerumStake.CpiSpec
