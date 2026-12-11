/-
  Solana/Protocols/MarinadeBonds/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Program ID: `vBoNdEvzMrSai7is21XgVYik65mqtaKXuSdMBJ1xkW4`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MarinadeBonds.Global

namespace Solana.Protocols.MarinadeBonds.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.MarinadeBonds

/-- Pinned target `FeatureSet` for Marinade Validator Bonds (`vBoNdEvzMrSai7is21XgVYik65mqtaKXuSdMBJ1xkW4`). -/
def MARINADE_BONDS_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Classification (`mint_bond.rs:48-51`)**: `VBOND` mint is `RiskTier.tier0Safe`. -/
theorem vbond_mint_tier0_safe {attacker : Pubkey} {w : BondsWorld}
    (hInv : GlobalInv attacker w) :
    RiskTier.ofProfile (classifyMint w.bondMintInfo) = .tier0Safe ∧
    isSafeMint w.bondMintInfo := by
  have hTier : RiskTier.ofProfile (classifyMint w.bondMintInfo) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hInv.1, hInv.2.1]
  exact ⟨hTier, tier0_implies_isSafeMint _ hTier⟩

/-- **CPI Spec 1 (`cpi::fund_bond`)**: Preserves `GlobalInv`, frame on settlement/withdraw, exact deposit. -/
theorem cpi_fund_bond_spec {attacker : Pubkey} {w w' : BondsWorld}
    {lam : Nat} {locked active : Bool}
    (hInv : GlobalInv attacker w)
    (hOk  : stepFundBond w lam locked active = .ok w') :
    GlobalInv attacker w' ∧
    w'.settlement = w.settlement ∧
    w'.settlementClaims = w.settlementClaims ∧
    w'.settlementStakeLamports = w.settlementStakeLamports ∧
    w'.withdrawReq = w.withdrawReq ∧
    w'.bondStakeLamports = w.bondStakeLamports + lam := by
  have hG := stepFundBond_preserves_inv hInv hOk
  unfold stepFundBond at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`cpi::claim_withdraw_request`)**: Preserves `GlobalInv`; cannot touch settlement stake. -/
theorem cpi_claim_withdraw_spec {attacker : Pubkey} {w w' : BondsWorld}
    {signer wd : Pubkey} {lam : Nat}
    (hInv : GlobalInv attacker w)
    (hOk  : stepClaimWithdrawRequest w signer wd lam = .ok w') :
    GlobalInv attacker w' ∧
    w'.settlement = w.settlement ∧
    w'.settlementClaims = w.settlementClaims ∧
    w'.settlementStakeLamports = w.settlementStakeLamports ∧
    w'.bondStakeLamports ≤ w.bondStakeLamports := by
  have hG := stepClaimWithdrawRequest_preserves_inv hInv hOk
  unfold stepClaimWithdrawRequest at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hWr : w.withdrawReq with
  | none => rw [hWr] at hOk; cases hOk
  | some wr =>
    rw [hWr] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk
    · split at hOk; · cases hOk
      split at hOk; · cases hOk
      injection hOk with hw'; subst hw'
      exact ⟨hG, rfl, rfl, rfl, Nat.sub_le _ _⟩
    · injection hOk with hw'; subst hw'
      exact ⟨hG, rfl, rfl, rfl, Nat.sub_le _ _⟩

/-- **CPI Spec 3 (`cpi::fund_settlement`)**: Preserves `GlobalInv`, frame on withdraw/claims, monotonic funding. -/
theorem cpi_fund_settlement_spec {attacker : Pubkey} {w w' : BondsWorld}
    {op payer : Pubkey} {lam rent : Nat}
    (hInv : GlobalInv attacker w)
    (hOk  : stepFundSettlement w op lam rent payer = .ok w') :
    GlobalInv attacker w' ∧
    w'.withdrawReq = w.withdrawReq ∧
    w'.settlementClaims = w.settlementClaims ∧
    w'.userBalance = w.userBalance ∧
    w'.settlementStakeLamports ≥ w.settlementStakeLamports := by
  have hG := stepFundSettlement_preserves_inv hInv hOk
  unfold stepFundSettlement at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hSt : w.settlement with
  | none => rw [hSt] at hOk; cases hOk
  | some st =>
    rw [hSt] at hOk; dsimp only at hOk
    split at hOk
    · injection hOk with hw'; subst hw'; exact ⟨hG, rfl, rfl, rfl, Nat.le_refl _⟩
    · split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk
      · injection hOk with hw'; subst hw'; exact ⟨hG, rfl, rfl, rfl, Nat.le_add_right _ _⟩
      · split at hOk; · cases hOk
        injection hOk with hw'; subst hw'; exact ⟨hG, rfl, rfl, rfl, Nat.le_add_right _ _⟩

/-- **CPI Spec 4 (`cpi::claim_settlement_v2`)**: Preserves `GlobalInv`, exact payout, frame, bitmap non-replay. -/
theorem cpi_claim_settlement_v2_spec {attacker : Pubkey} {w w' : BondsWorld}
    {ben kf kt : Pubkey} {idx clm : Nat}
    (hInv : GlobalInv attacker w)
    (hOk  : stepClaimSettlementV2 w ben idx clm kf kt = .ok w') :
    GlobalInv attacker w' ∧
    w'.bondStakeLamports = w.bondStakeLamports ∧
    w'.withdrawReq = w.withdrawReq ∧
    w'.userBalance ben = w.userBalance ben + clm ∧
    w'.settlementStakeLamports = w.settlementStakeLamports - clm ∧
    (∀ ben2 clm2 kf2 kt2, ∃ e, stepClaimSettlementV2 w' ben2 idx clm2 kf2 kt2 = .error e) := by
  have hG := stepClaimSettlementV2_preserves_inv hInv hOk
  have hNR : ∀ ben2 clm2 kf2 kt2, ∃ e, stepClaimSettlementV2 w' ben2 idx clm2 kf2 kt2 = .error e :=
    fun _ _ _ _ => claimSettlementV2_no_replay hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := stepClaimSettlementV2_ok hOk
  exact ⟨hG, rfl, rfl, by simp, rfl, hNR⟩

/-- **CPI Spec 5 (`cpi::close_settlement_v2`)**: Preserves `GlobalInv`, frame on bond/withdraw/user, closes PDAs. -/
theorem cpi_close_settlement_v2_spec {attacker : Pubkey} {w w' : BondsWorld}
    (hInv : GlobalInv attacker w)
    (hOk  : stepCloseSettlementV2 w = .ok w') :
    GlobalInv attacker w' ∧
    w'.bondStakeLamports = w.bondStakeLamports ∧
    w'.withdrawReq = w.withdrawReq ∧
    w'.userBalance = w.userBalance ∧
    w'.settlement = none ∧
    w'.settlementClaims = none := by
  have hG := stepCloseSettlementV2_preserves_inv hInv hOk
  unfold stepCloseSettlementV2 at hOk
  split at hOk; · cases hOk
  cases hSt : w.settlement <;> cases hSc : w.settlementClaims <;> simp [hSt, hSc] at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, rfl, rfl, rfl, rfl, rfl⟩

end Solana.Protocols.MarinadeBonds.CpiSpec
