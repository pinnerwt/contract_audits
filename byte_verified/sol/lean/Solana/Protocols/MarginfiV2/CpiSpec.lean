/-
  Solana/Protocols/MarginfiV2/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Program: `MFv2hWf31Z9kbCa1snEPYctwafyhdvnV7FZnsebVacA` (`FeatureSet.v2`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.MarginfiV2.Global

namespace Solana.Protocols.MarginfiV2.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.MarginfiV2

def MARGINFI_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Theorem (`SECURITY.md:120-129`, `state/bank.rs:1153-1315`)**:
    marginfi v2 intentionally delegates Token-2022 extension screening to the group admin
    (program does not reject `TransferFee`, `PermanentDelegate`, or `TransferHook`).
    Downstream CPI callers receive `RiskTier.tier0Safe` when the bank mint is legacy SPL Token
    with `freezeAuthority = none`, and `RiskTier.tier4PermanentDelegate` whenever a Token-2022
    bank mint enables `permanentDelegate`. -/
theorem marginfi_mint_risk_profile (m : Mint) :
    (m.programKind = .splToken → m.freezeAuthority = none →
      RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m) ∧
    (m.programKind = .token2022 → m.extensions.permanentDelegate.isSome = true →
      RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) := by
  constructor
  · intro hk hf
    have hT : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
      simp [RiskTier.ofProfile, classifyMint, hk, hf]
    exact ⟨hT, tier0_implies_isSafeMint _ hT⟩
  · intro hk hpd
    simp [RiskTier.ofProfile, classifyMint, hk, hpd]

/-- **CPI Spec 1 (`lending_account_deposit`)**: preserves `GlobalInv`, never decreases vault
    balance, and leaves `totalLiabilityShares` and `account.flags` unchanged. -/
theorem cpi_deposit_spec {w w' : MarginfiWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepDeposit w amt = .ok w') :
    GlobalInv w' ∧
    w'.vaultBalance ≥ w.vaultBalance ∧
    w'.bank.totalLiabilityShares = w.bank.totalLiabilityShares ∧
    w'.account.flags = w.account.flags := by
  have ⟨hG, hV⟩ := stepDeposit_preserves_inv hInv hOk
  unfold stepDeposit at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  by_cases hZ : amt = 0
  · simp [hZ] at hOk; subst hOk; exact ⟨hG, hV, rfl, rfl⟩
  · simp only [hZ, ↓reduceIte] at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hw'; subst hw'
    exact ⟨hG, hV, rfl, rfl⟩

/-- **CPI Spec 2 (`lending_account_withdraw`)**: preserves `GlobalInv`, burns exactly `shares`,
    and leaves `totalLiabilityShares` and `account.flags` unchanged. -/
theorem cpi_withdraw_spec {w w' : MarginfiWorld} {shares : Nat}
    (hInv : GlobalInv w) (hOk : stepWithdraw w shares = .ok w') :
    GlobalInv w' ∧
    w'.account.assetShares = w.account.assetShares - shares ∧
    w'.bank.totalLiabilityShares = w.bank.totalLiabilityShares ∧
    w'.account.flags = w.account.flags := by
  have ⟨hG, hS⟩ := stepWithdraw_preserves_inv hInv hOk
  unfold stepWithdraw at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hS, rfl, rfl⟩

/-- **CPI Spec 3 (`lending_account_borrow`)**: preserves `GlobalInv`, leaves `totalAssetShares`
    and `account.flags` unchanged. -/
theorem cpi_borrow_spec {w w' : MarginfiWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepBorrow w amt = .ok w') :
    GlobalInv w' ∧
    w'.bank.totalAssetShares = w.bank.totalAssetShares ∧
    w'.account.flags = w.account.flags := by
  have ⟨hG, hA⟩ := stepBorrow_preserves_inv hInv hOk
  unfold stepBorrow at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hA, rfl⟩

/-- **CPI Spec 4 (`lending_account_repay`)**: preserves `GlobalInv`, increases vault balance,
    and leaves `totalAssetShares` and `account.flags` unchanged. -/
theorem cpi_repay_spec {w w' : MarginfiWorld} {shares : Nat}
    (hInv : GlobalInv w) (hOk : stepRepay w shares = .ok w') :
    GlobalInv w' ∧
    w'.vaultBalance ≥ w.vaultBalance ∧
    w'.bank.totalAssetShares = w.bank.totalAssetShares ∧
    w'.account.flags = w.account.flags := by
  have ⟨hG, hV⟩ := stepRepay_preserves_inv hInv hOk
  unfold stepRepay at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hV, rfl, rfl⟩

/-- **CPI Spec 5 (`lending_account_start_flashloan` / `end_flashloan` Non-CPI Atomicity)**:
    Both flashloan boundary instructions MUST execute at top-level (`isCpi = false`);
    `end_flashloan` restores `inFlashloan = false` and enforces `healthDeficit = 0`. -/
theorem cpi_flashloan_atomicity_spec {w w1 w2 : MarginfiWorld} {isCpi1 hasEnd isCpi2 : Bool}
    (hInv : GlobalInv w)
    (hStart : stepStartFlashloan w isCpi1 hasEnd = .ok w1)
    (hEnd : stepEndFlashloan w1 isCpi2 = .ok w2) :
    GlobalInv w2 ∧
    isCpi1 = false ∧ hasEnd = true ∧ isCpi2 = false ∧
    w2.account.flags.inFlashloan = false ∧ w2.account.healthDeficit = 0 := by
  have ⟨hG1, hC1, hE1, _⟩ := stepStartFlashloan_preserves_inv hInv hStart
  have ⟨hG2, hFl2, hH2⟩ := stepEndFlashloan_preserves_inv hG1 hEnd
  have hC2 : isCpi2 = false := by
    unfold stepEndFlashloan at hEnd
    obtain ⟨hNotC, _⟩ := ite_err_eq_ok hEnd
    cases isCpi2 <;> simp_all
  exact ⟨hG2, hC1, hE1, hC2, hFl2, hH2⟩

end Solana.Protocols.MarginfiV2.CpiSpec
