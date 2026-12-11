/-
  Solana/Protocols/MangoV4/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Program: `4MangoMjqJ2firMokCjjGgoK8d4MXcrgL7XJaL3w6fVg` (`FeatureSet.v2`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.MangoV4.Global

namespace Solana.Protocols.MangoV4.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.MangoV4

def MANGO_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Theorem (`accounts_ix/token_deposit.rs:43`, `accounts_ix/token_withdraw.rs:48`)**:
    Mango v4 restricts all bank vaults to legacy SPL Token (`Program<'info, Token>`),
    rejecting Token-2022 mints (transfer fees, hooks, permanent delegate).
    Any legacy SPL Token bank mint with `freezeAuthority = none` is `RiskTier.tier0Safe`. -/
theorem mango_mint_risk_profile (m : Mint) :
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

/-- **CPI Spec 1 (`token_deposit`)**: preserves `GlobalInv`, increases `vaultBalance` by `amt`,
    and leaves `indexedBorrows`, `insuranceVault`, and `inHealthRegion` unchanged. -/
theorem cpi_token_deposit_spec {w w' : MangoWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepTokenDeposit w amt = .ok w') :
    GlobalInv w' ∧
    w'.vaultBalance = w.vaultBalance + amt ∧
    w'.bank.indexedBorrows = w.bank.indexedBorrows ∧
    w'.insuranceVault = w.insuranceVault ∧
    w'.account.inHealthRegion = w.account.inHealthRegion := by
  have ⟨hG, hV, _⟩ := stepTokenDeposit_preserves_inv hInv hOk
  unfold stepTokenDeposit at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hV, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`token_withdraw`)**: preserves `GlobalInv`, transfers `amt` from vault,
    and leaves `indexedBorrows`, `insuranceVault`, and `inHealthRegion` unchanged. -/
theorem cpi_token_withdraw_spec {w w' : MangoWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepTokenWithdraw w amt = .ok w') :
    GlobalInv w' ∧
    w'.vaultBalance = w.vaultBalance - amt ∧
    w'.bank.indexedBorrows = w.bank.indexedBorrows ∧
    w'.insuranceVault = w.insuranceVault ∧
    w'.account.inHealthRegion = w.account.inHealthRegion := by
  have ⟨hG, hV, _⟩ := stepTokenWithdraw_preserves_inv hInv hOk
  unfold stepTokenWithdraw at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hV, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`flash_loan_begin` / `flash_loan_end` Non-CPI Atomicity)**:
    `flash_loan_begin` MUST execute at top-level (`isCpi = false`) with a matching
    `FlashLoanEndV2` (`hasEnd = true`). `flash_loan_end` restores `flashLoanApproved = 0`,
    `flashLoanTokenInitial = U64_MAX`, and `vaultBalance ≥ w.vaultBalance`. -/
theorem cpi_flashloan_atomicity_spec {w w1 w2 : MangoWorld}
    {isCpi hasEnd : Bool} {loanAmt repayAmt : Nat}
    (hInv : GlobalInv w)
    (hBegin : stepFlashLoanBegin w isCpi hasEnd loanAmt = .ok w1)
    (hEnd : stepFlashLoanEnd w1 repayAmt = .ok w2) :
    GlobalInv w2 ∧
    isCpi = false ∧ hasEnd = true ∧
    w2.bank.flashLoanApproved = 0 ∧
    w2.bank.flashLoanTokenInitial = U64_MAX ∧
    w2.vaultBalance ≥ w.vaultBalance := by
  have ⟨hG1, hC, hE, hAp⟩ := stepFlashLoanBegin_preserves_inv hInv hBegin
  have ⟨hG2, hAp2, hInit2⟩ := stepFlashLoanEnd_preserves_inv hG1 hEnd
  have hV1 : w1.vaultBalance = w.vaultBalance - loanAmt ∧ w.vaultBalance ≥ loanAmt := by
    unfold stepFlashLoanBegin at hBegin
    obtain ⟨_, hBegin⟩ := ite_err_eq_ok hBegin; obtain ⟨_, hBegin⟩ := ite_err_eq_ok hBegin
    obtain ⟨hVlt, hBegin⟩ := ite_err_eq_ok hBegin
    injection hBegin with hw1; subst hw1
    exact ⟨rfl, Nat.le_of_not_lt hVlt⟩
  have hV2 : w2.vaultBalance = w1.vaultBalance + repayAmt ∧ repayAmt ≥ loanAmt := by
    unfold stepFlashLoanEnd at hEnd
    obtain ⟨_, hEnd⟩ := ite_err_eq_ok hEnd; obtain ⟨hRep, hEnd⟩ := ite_err_eq_ok hEnd
    injection hEnd with hw2; subst hw2
    have hGe : ¬ repayAmt < w1.bank.flashLoanApproved := by simp_all
    rw [hAp] at hGe
    exact ⟨rfl, Nat.le_of_not_lt hGe⟩
  refine ⟨hG2, hC, hE, hAp2, hInit2, ?_⟩
  omega

/-- **CPI Spec 4 (`health_region_begin` / `health_region_end` Non-CPI Atomicity)**:
    `health_region_begin` MUST execute at top-level (`isCpi = false`) with a matching
    `HealthRegionEnd` (`hasEnd = true`), and `health_region_end` clears `inHealthRegion`
    and leaves vault balances untouched. -/
theorem cpi_health_region_atomicity_spec {w w1 w2 : MangoWorld} {isCpi hasEnd : Bool}
    (hInv : GlobalInv w)
    (hBegin : stepHealthRegionBegin w isCpi hasEnd = .ok w1)
    (hEnd : stepHealthRegionEnd w1 = .ok w2) :
    GlobalInv w2 ∧
    isCpi = false ∧ hasEnd = true ∧
    w2.account.inHealthRegion = false ∧
    w2.vaultBalance = w.vaultBalance := by
  have ⟨hG1, _⟩ := stepHealthRegionBegin_preserves_inv hInv hBegin
  have ⟨hG2, hHR2⟩ := stepHealthRegionEnd_preserves_inv hG1 hEnd
  unfold stepHealthRegionBegin at hBegin
  obtain ⟨hCond, hBegin⟩ := ite_err_eq_ok hBegin
  injection hBegin with hw1; subst hw1
  unfold stepHealthRegionEnd at hEnd
  obtain ⟨_, hEnd⟩ := ite_err_eq_ok hEnd
  injection hEnd with hw2; subst hw2
  refine ⟨hG2, ?_, ?_, hHR2, rfl⟩
  · cases isCpi <;> simp_all
  · cases hasEnd <;> simp_all

end Solana.Protocols.MangoV4.CpiSpec
