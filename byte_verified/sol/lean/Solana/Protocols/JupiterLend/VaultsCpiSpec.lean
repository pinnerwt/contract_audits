/-
  Solana/Protocols/JupiterLend/VaultsCpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Vaults Program ID: `jupr81YtYssSyPt8jbnGuiWon5f6x9TcDEFxYe3Bdzi` (`FeatureSet.v2`)
  Oracle Program ID: `jupnw4B6Eqs7ft6rxpzYLJZYSnrpRgPcr589n5Kv4oc` (`FeatureSet.v2`)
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
import Solana.Protocols.JupiterLend.VaultsGlobal

namespace Solana.Protocols.JupiterLend.VaultsCpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples Solana.Protocols.JupiterLend.Vaults

def VAULTS_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Profile Theorem (`crates/library/src/token/spl.rs:66-116`)**:
    `validate_token_extensions_2022` rejects active `TransferFeeConfig` (non-zero bps) and active
    `TransferHook`, but explicitly whitelists `PermanentDelegate` (`spl.rs:74`) and currently-0-bps
    `TransferFeeConfig` (`spl.rs:68`).
    - Legacy SPL Token mints with `freezeAuthority = none` achieve `tier0Safe` (`isSafeMint`).
    - Token-2022 mints with `PermanentDelegate` are classified `tier4PermanentDelegate` (issuer can
      bypass vault authority PDA and drain reserves). -/
theorem jupVault_mint_risk_profile (m : Mint) :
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

/-- **CPI Spec 1 (`operate` Supply — `position.rs:104-116`, `user.rs:344-346`)**:
    Preserves `GlobalInv`, never increases `attackerNetValue`, increases `actualSupplyVaultBal`
    by `amt + 1`, and leaves `otherColRaw`, `otherDebtRaw`, and `totalBorrowRaw` unchanged (Frame). -/
theorem cpi_supply_spec {w w' : VaultWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepSupply w amt = .ok w') :
    GlobalInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.actualSupplyVaultBal = w.actualSupplyVaultBal + amt + 1 ∧
    w'.otherColRaw = w.otherColRaw ∧
    w'.otherDebtRaw = w.otherDebtRaw ∧
    w'.totalBorrowRaw = w.totalBorrowRaw := by
  have ⟨hInv', hNoGain⟩ := vaultStep_preserves_inv_and_no_gain (a := .supply amt) hInv hOk
  dsimp only [stepSupply] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  exact ⟨hInv', hNoGain, by dsimp only; omega, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`operate` Withdraw — `position.rs:117-130`, `user.rs:332-343`)**:
    Preserves `GlobalInv`, never increases `attackerNetValue`, delivers exactly `amt` supply tokens,
    and preserves unrelated user positions (`otherColRaw`, `otherDebtRaw`) and `totalBorrowRaw`. -/
theorem cpi_withdraw_spec {w w' : VaultWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepWithdraw w amt = .ok w') :
    GlobalInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.attackerSupplyTokens = w.attackerSupplyTokens + amt ∧
    w'.otherColRaw = w.otherColRaw ∧
    w'.otherDebtRaw = w.otherDebtRaw ∧
    w'.totalBorrowRaw = w.totalBorrowRaw := by
  have ⟨hInv', hNoGain⟩ := vaultStep_preserves_inv_and_no_gain (a := .withdraw amt) hInv hOk
  dsimp only [stepWithdraw] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hInv', hNoGain, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`operate` Borrow — `position.rs:150-172`, `utils/operate.rs:48-131`)**:
    Requires non-future fresh oracle (`oraclePublishTs ≤ currentTs ≤ oraclePublishTs + 600`),
    preserves `GlobalInv`, never increases `attackerNetValue`, increases `totalBorrowRaw`,
    and leaves `totalSupplyRaw` and `otherColRaw`/`otherDebtRaw` unchanged (Frame). -/
theorem cpi_borrow_spec {w w' : VaultWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepBorrow w amt = .ok w') :
    GlobalInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w.oraclePublishTs ≤ w.currentTs ∧
    w.currentTs - w.oraclePublishTs ≤ MAX_AGE_OPERATE ∧
    w'.totalBorrowRaw ≥ w.totalBorrowRaw ∧
    w'.totalSupplyRaw = w.totalSupplyRaw ∧
    w'.otherColRaw = w.otherColRaw ∧
    w'.otherDebtRaw = w.otherDebtRaw := by
  have ⟨hInv', hNoGain⟩ := vaultStep_preserves_inv_and_no_gain (a := .borrow amt) hInv hOk
  dsimp only [stepBorrow] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hFresh, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  exact ⟨hInv', hNoGain, by omega, by omega, by dsimp only; omega, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`operate` Payback — `position.rs:173-188`, `user.rs:348-355`)**:
    Preserves `GlobalInv`, never increases `attackerNetValue`, increases `actualBorrowVaultBal`
    by `amt + 1`, and leaves `totalSupplyRaw` and `otherColRaw`/`otherDebtRaw` unchanged (Frame). -/
theorem cpi_payback_spec {w w' : VaultWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepPayback w amt = .ok w') :
    GlobalInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.actualBorrowVaultBal = w.actualBorrowVaultBal + amt + 1 ∧
    w'.totalSupplyRaw = w.totalSupplyRaw ∧
    w'.otherColRaw = w.otherColRaw ∧
    w'.otherDebtRaw = w.otherDebtRaw := by
  have ⟨hInv', hNoGain⟩ := vaultStep_preserves_inv_and_no_gain (a := .payback amt) hInv hOk
  dsimp only [stepPayback] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  exact ⟨hInv', hNoGain, by dsimp only; omega, rfl, rfl, rfl⟩

/-- **CPI Spec 5 (`liquidate` Self-Liquidate — `module/user.rs:513-975`, `structs.rs:347-399`)**:
    Enforces `liquidationMaxLimit * 10 + liquidationPenalty ≤ MAX_LIQUIDATION_PENALTY` (99.7%)
    and oracle freshness (`≤ 7200s`), preserves `GlobalInv`, never increases `attackerNetValue`,
    and preserves unrelated user positions (`otherColRaw`, `otherDebtRaw`). -/
theorem cpi_self_liquidate_spec {w w' : VaultWorld} {d c : Nat}
    (hInv : GlobalInv w) (hOk : stepSelfLiquidate w d c = .ok w') :
    GlobalInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w.oraclePublishTs ≤ w.currentTs ∧
    w.currentTs - w.oraclePublishTs ≤ MAX_AGE_LIQUIDATE ∧
    w'.otherColRaw = w.otherColRaw ∧
    w'.otherDebtRaw = w.otherDebtRaw := by
  have ⟨hInv', hNoGain⟩ := vaultStep_preserves_inv_and_no_gain (a := .selfLiquidate d c) hInv hOk
  dsimp only [stepSelfLiquidate] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hFresh, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hInv', hNoGain, by omega, by omega, rfl, rfl⟩

/-- **CPI Spec 6 (`oracle::verify_publish_time` — `programs/oracle/src/helper.rs:164-179`)**:
    Exact postcondition: succeeds iff `publishTime ≤ currentTime` (no clock lag) AND
    `currentTime - publishTime ≤ (if isLiquidate then MAX_AGE_LIQUIDATE else MAX_AGE_OPERATE)`. -/
theorem cpi_oracle_verify_publish_time_spec (currentTime publishTime : Nat) (isLiq : Bool) :
    verifyPublishTime currentTime publishTime isLiq = .ok () ↔
      publishTime ≤ currentTime ∧
      currentTime - publishTime ≤ (if isLiq then MAX_AGE_LIQUIDATE else MAX_AGE_OPERATE) := by
  unfold verifyPublishTime
  constructor
  · intro h
    obtain ⟨h1, h⟩ := ite_err_eq_ok h
    obtain ⟨h2, _⟩ := ite_err_eq_ok h
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    have hc1 : ¬(currentTime < publishTime) := by omega
    have hc2 : ¬(currentTime - publishTime > (if isLiq then MAX_AGE_LIQUIDATE else MAX_AGE_OPERATE)) := by omega
    simp [hc1, hc2]

end Solana.Protocols.JupiterLend.VaultsCpiSpec
