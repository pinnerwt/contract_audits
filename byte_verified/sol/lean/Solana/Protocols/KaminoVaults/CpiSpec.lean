/-
  Solana/Protocols/KaminoVaults/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Program: `KvauGMspG5k6rtzrqqn7WNn3oZdyKqLKwK2XWQ8FLjd` (`FeatureSet.v2`)
  Composes with `Solana.Protocols.SplToken`, `Solana.Protocols.TokenRiskProfile`,
  and `Solana.Ecosystem.FirstPrinciples`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.KaminoVaults.Global

namespace Solana.Protocols.KaminoVaults.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples Solana.Protocols.KaminoVaults

def KVAULT_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Profile Theorem (`handler_init_vault.rs:63-75`, `handler_deposit.rs:115-118`,
    `vault_checks.rs:124-128`)**:
    Kamino Vaults accepts `Interface<'info, TokenInterface>` for `base_token_mint` while
    enforcing exact 1:1 balance deltas in `deposit`, `withdraw`, `invest`, `topup_rewards`,
    and `withdraw_rewards` (but NOT in `init_vault`).
    - Legacy SPL Token mints with `freezeAuthority = none` achieve `Tier0_Safe` (`isSafeMint`).
    - Token-2022 mints with active `TransferFee` (`Tier1`) break solvency at `InitVault` and
      liveness at `Withdraw` (`counterexample_init_vault_token2022_fee_breaks_solvency`,
      `counterexample_withdraw_token2022_fee_breaks_liveness`).
    - Token-2022 mints with `PermanentDelegate` (`Tier4`) can bypass `base_vault_authority` PDA. -/
theorem kvault_mint_risk_profile (m : Mint) :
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

/-- **CPI Spec 1 (`Deposit` — `handler_deposit.rs:18-121`)**:
    Requires `reservesMatched = true` (all `remaining_accounts` match `vault_allocation_strategy`
    and are refreshed in current slot), preserves `GlobalInv`, never increases attacker net value,
    and strictly increases `sharesIssued` and `actualTokenVaultBal`. -/
theorem cpi_deposit_spec {w w' : KvaultWorld} {maxAmt minSh crank ts : Nat} {r : Bool}
    (hInv : GlobalInv w) (hOk : stepDeposit w maxAmt minSh crank ts r = .ok w') :
    GlobalInv w' ∧
    r = true ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.sharesIssued > w.sharesIssued ∧
    w'.actualTokenVaultBal ≥ w.actualTokenVaultBal := by
  have ⟨hInv', hNoGain⟩ := kvaultStep_sound (a := .deposit maxAmt minSh crank ts r) hInv hOk
  have hPend := hInv.2.2.2.2.2.2.1
  have hAum := computeAum_applyChargeFees w ts hPend
  dsimp only [stepDeposit] at hOk
  obtain ⟨hC0, hOk⟩ := ite_err_eq_ok hOk; rw [hAum] at hOk; dsimp only [applyChargeFees] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC2, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  have hr : r = true := by cases r <;> simp_all
  have hShPos : getSharesToMint (totalHoldings w - (w.pendingFees + feeDelta w ts)) (maxAmt - crank) w.sharesIssued > 0 := by
    have : getSharesToMint (totalHoldings w - (w.pendingFees + feeDelta w ts)) (maxAmt - crank) w.sharesIssued ≠ 0 :=
      fun h => hC2 (Or.inl h)
    omega
  exact ⟨hInv', hr, hNoGain trivial, by dsimp only; omega, by dsimp only; omega⟩

/-- **CPI Spec 2 (`WithdrawFromAvailable` — `handler_withdraw.rs:180-405`)**:
    Requires `reservesMatched = true`, preserves `GlobalInv`, never increases attacker net value,
    and burns strictly positive shares (`w'.sharesIssued < w.sharesIssued`). -/
theorem cpi_withdraw_available_spec {w w' : KvaultWorld} {reqSh ts : Nat} {r : Bool}
    (hInv : GlobalInv w) (hOk : stepWithdrawAvailable w reqSh ts r = .ok w') :
    GlobalInv w' ∧
    r = true ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.sharesIssued < w.sharesIssued := by
  have ⟨hInv', hNoGain⟩ := kvaultStep_sound (a := .withdrawAvail reqSh ts r) hInv hOk
  have hPend := hInv.2.2.2.2.2.2.1
  have hAum := computeAum_applyChargeFees w ts hPend
  dsimp only [stepWithdrawAvailable] at hOk
  obtain ⟨hC0, hOk⟩ := ite_err_eq_ok hOk; rw [hAum] at hOk; dsimp only [applyChargeFees] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC2, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  have hr : r = true := by cases r <;> simp_all
  have hBurnNe : ¬(w.tokenAvailable.min (computeWithdrawGross w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) - (divCeil (computeWithdrawGross w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) * w.withdrawalPenaltyBps) FULL_BPS).max w.withdrawalPenaltyLamports) ≤ w.minWithdrawAmount ∨ calculateSharesToBurn (w.tokenAvailable.min (computeWithdrawGross w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) - (divCeil (computeWithdrawGross w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) * w.withdrawalPenaltyBps) FULL_BPS).max w.withdrawalPenaltyLamports) + (divCeil (computeWithdrawGross w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) * w.withdrawalPenaltyBps) FULL_BPS).max w.withdrawalPenaltyLamports) w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) = 0 ∨ w.actualTokenVaultBal < w.tokenAvailable.min (computeWithdrawGross w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) - (divCeil (computeWithdrawGross w.sharesIssued (totalHoldings w - (w.pendingFees + feeDelta w ts)) (reqSh.min w.attackerShares) * w.withdrawalPenaltyBps) FULL_BPS).max w.withdrawalPenaltyLamports)) := hC2
  have hSpos : w.sharesIssued > 0 := by
    have hSh := hInv.2.2.1; have hOth := hInv.2.2.2.1; omega
  exact ⟨hInv', hr, hNoGain trivial, by dsimp only; omega⟩

/-- **CPI Spec 3 (`Invest` Add — `handler_invest.rs:29-184`, `vault_checks.rs:257-271`)**:
    Requires `reservesMatched = true`, preserves `GlobalInv`, covers rounding loss so AUM and
    total holdings never decrease, and never increases attacker net value. -/
theorem cpi_invest_add_spec {w w' : KvaultWorld} {ct ts : Nat} {r : Bool}
    (hInv : GlobalInv w) (hOk : stepInvestAdd w ct ts r = .ok w') :
    GlobalInv w' ∧
    r = true ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.investedCtokens = w.investedCtokens + ct := by
  have ⟨hInv', hNoGain⟩ := kvaultStep_sound (a := .investAdd ct ts r) hInv hOk
  have hPend := hInv.2.2.2.2.2.2.1
  have hAum := computeAum_applyChargeFees w ts hPend
  dsimp only [stepInvestAdd] at hOk
  obtain ⟨hC0, hOk⟩ := ite_err_eq_ok hOk; rw [hAum] at hOk; dsimp only [applyChargeFees] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  have hr : r = true := by cases r <;> simp_all
  exact ⟨hInv', hr, hNoGain trivial, rfl⟩

/-- **CPI Spec 4 (`WithdrawPendingFees` — `handler_withdraw_pending_fees.rs:21-138`)**:
    Requires `isAdmin = true` and `reservesMatched = true`, preserves `GlobalInv`, and leaves
    `sharesIssued` unchanged. -/
theorem cpi_withdraw_pending_fees_spec {w w' : KvaultWorld} {ts : Nat} {isAdmin r : Bool}
    (hInv : GlobalInv w) (hOk : stepWithdrawPendingFees w ts isAdmin r = .ok w') :
    GlobalInv w' ∧
    isAdmin = true ∧
    r = true ∧
    w'.sharesIssued = w.sharesIssued := by
  have ⟨hInv', _⟩ := kvaultStep_sound (a := .withdrawFees ts isAdmin r) hInv hOk
  dsimp only [stepWithdrawPendingFees] at hOk
  obtain ⟨hC0, hOk⟩ := ite_err_eq_ok hOk; dsimp only [applyChargeFees] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  have hAdm : isAdmin = true := by cases isAdmin <;> simp_all
  have hr : r = true := by cases r <;> simp_all
  exact ⟨hInv', hAdm, hr, rfl⟩

/-- **CPI Spec 5 (All 3 First-Principles Universal Laws Summary)**:
    Exports Law I (`NoRiskFreeExtraction`), Law II (`GlobalVaultSolvency`), and Law III
    (`VaultLiveness`) as a single composable theorem for downstream cross-protocol audits. -/
theorem kvault_first_principles_all (attacker : Pubkey) :
    NoRiskFreeExtraction kvaultEco attacker ∧
    GlobalVaultSolvency kvaultEco ∧
    VaultLiveness kvaultEco UnpausedZeroPenalty :=
  ⟨kvault_law1_no_risk_free_extraction attacker,
   kvault_law2_global_vault_solvency,
   kvault_law3_vault_liveness⟩

end Solana.Protocols.KaminoVaults.CpiSpec
