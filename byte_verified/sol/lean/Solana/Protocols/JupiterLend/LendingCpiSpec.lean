/-
  Solana/Protocols/JupiterLend/LendingCpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Programs:
    - `lending`: `jup3YeL8QhtSx1e253b2FDvsMNC87fDrgQZivbrndc9` (`FeatureSet.v2`)
    - `lendingRewardRateModel`: `jup7TthsMgcR9Y3L277b8Eo9uboVSmu1utkuXHNUKar` (`FeatureSet.v2`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.JupiterLend.LendingGlobal

namespace Solana.Protocols.JupiterLend.LendingCpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.JupiterLend.Lending

def JUPITER_LEND_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Profile (`crates/library/src/token/spl.rs:66-116`)**:
    `validate_token_extensions_2022` checks `transfer_fee_basis_points == 0` and
    `transfer_hook.program_id.is_none()` at init time, but does NOT verify that the extension
    authorities are `None`, and explicitly whitelists `PermanentDelegate`.
    - Legacy SPL Token mints with `freezeAuthority = none` (USDC, SOL, USDT) achieve `tier0Safe`.
    - Token-2022 mints with `PermanentDelegate` are `tier4PermanentDelegate` (AT RISK). -/
theorem jupiter_lend_mint_risk_profile (m : Mint) :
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

/-- **CPI Spec 1 (`deposit`)**: preserves `BaseInv`, does not increase attacker `netValue`,
    deducts `amount` from `userAssets`, mints `> 0` shares, and preserves exchange prices. -/
theorem cpi_deposit_spec {w w' : LendingWorld} {amount : Nat}
    (hInv : BaseInv w) (hOk : stepDeposit w amount = .ok w') :
    BaseInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.userAssets = w.userAssets - amount ∧
    w'.fTokenSupply > w.fTokenSupply ∧
    w'.tokenExchangePrice = w.tokenExchangePrice ∧
    w'.liquidityExchangePrice = w.liquidityExchangePrice := by
  have ⟨hB, hNet⟩ := stepDeposit_preserves_base hInv hOk
  unfold stepDeposit at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hShNe, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hB, hNet, rfl, by dsimp only; omega, rfl, rfl⟩

/-- **CPI Spec 2 (`withdraw`)**: preserves `BaseInv`, does not increase attacker `netValue`,
    delivers `assets` to `userAssets`, burns `withdrawSharesBurn assets price` shares,
    and preserves exchange prices. -/
theorem cpi_withdraw_spec {w w' : LendingWorld} {assets : Nat}
    (hInv : BaseInv w) (hOk : stepWithdraw w assets = .ok w') :
    BaseInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.userAssets = w.userAssets + assets ∧
    w'.fTokenSupply = w.fTokenSupply - withdrawSharesBurn assets w.tokenExchangePrice ∧
    w'.tokenExchangePrice = w.tokenExchangePrice ∧
    w'.liquidityExchangePrice = w.liquidityExchangePrice := by
  have ⟨hB, hNet⟩ := stepWithdraw_preserves_base hInv hOk
  unfold stepWithdraw at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hB, hNet, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`redeem`)**: preserves `BaseInv`, burns **exact** `shares`,
    delivers `previewRedeem shares price` assets, and does not increase attacker `netValue`. -/
theorem cpi_redeem_spec {w w' : LendingWorld} {shares : Nat}
    (hInv : BaseInv w) (hOk : stepRedeem w shares = .ok w') :
    BaseInv w' ∧
    attackerNetValue w' ≤ attackerNetValue w ∧
    w'.userAssets = w.userAssets + previewRedeem shares w.tokenExchangePrice ∧
    w'.fTokenSupply = w.fTokenSupply - shares ∧
    w'.userShares = w.userShares - shares := by
  have hExact := redeem_exact_burn_when_price_ge_prec (shares := shares) hInv.1
  unfold stepRedeem at hOk
  have ⟨hB, hNet⟩ := stepWithdraw_preserves_base hInv hOk
  unfold stepWithdraw at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hB, hNet, rfl, by rw [hExact], by rw [hExact]⟩

/-- **CPI Spec 4 (`update_rate`)**: preserves `BaseInv`, monotonically advances
    `tokenExchangePrice` and `liquidityExchangePrice`, and leaves `fTokenSupply`,
    `userShares`, `userAssets`, and `liquidityRawPosition` untouched (Frame Condition). -/
theorem cpi_update_rate_spec {w w' : LendingWorld} {newLiqPrice : Nat}
    (hInv : BaseInv w) (hOk : stepUpdateRate w newLiqPrice = .ok w') :
    BaseInv w' ∧
    w'.tokenExchangePrice ≥ w.tokenExchangePrice ∧
    w'.liquidityExchangePrice = newLiqPrice ∧
    w'.fTokenSupply = w.fTokenSupply ∧
    w'.userShares = w.userShares ∧
    w'.userAssets = w.userAssets ∧
    w'.liquidityRawPosition = w.liquidityRawPosition := by
  unfold stepUpdateRate at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hGe, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hTP, hLP, hUS⟩
  have hMono : calcNewPriceNoRewards w.tokenExchangePrice w.liquidityExchangePrice newLiqPrice ≥
      w.tokenExchangePrice := Nat.le_add_right _ _
  exact ⟨⟨Nat.le_trans hTP hMono, Nat.le_trans hLP (Nat.le_of_not_lt hGe), hUS⟩, hMono, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 5 (`rebalance`)**: requires `isRebalancer = true`, preserves `BaseInv`,
    restores `liquidityBalance w' ≥ totalAssets w'`, and leaves `fTokenSupply` and
    `userShares` unchanged (Frame Condition). -/
theorem cpi_rebalance_spec {w w' : LendingWorld} {isRebalancer : Bool}
    (hInv : BaseInv w) (hOk : stepRebalance w isRebalancer = .ok w') :
    BaseInv w' ∧
    isRebalancer = true ∧
    liquidityBalance w' ≥ totalAssets w' ∧
    w'.fTokenSupply = w.fTokenSupply ∧
    w'.userShares = w.userShares := by
  unfold stepRebalance at hOk
  obtain ⟨hReb, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hSub, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  have hRebTrue : isRebalancer = true := by cases isRebalancer <;> simp_all
  have hE : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hLPPos : w.liquidityExchangePrice > 0 := Nat.lt_of_lt_of_le hE hInv.2.1
  let delta := totalAssets w - liquidityBalance w
  let rawDelta := divCeil (delta * EXCHANGE_PRICES_PRECISION) w.liquidityExchangePrice
  have hCeil : rawDelta * w.liquidityExchangePrice ≥ delta * EXCHANGE_PRICES_PRECISION :=
    divCeil_mul_ge hLPPos
  have hBal : liquidityBalance { w with liquidityRawPosition := w.liquidityRawPosition + rawDelta } ≥
      totalAssets w := by
    have h1 : (w.liquidityRawPosition + rawDelta) * w.liquidityExchangePrice ≥
        w.liquidityRawPosition * w.liquidityExchangePrice + delta * EXCHANGE_PRICES_PRECISION := by
      rw [Nat.add_mul]; omega
    have h2 := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION) h1
    rw [Nat.add_mul_div_right _ _ hE] at h2
    change ((w.liquidityRawPosition + rawDelta) * w.liquidityExchangePrice) / EXCHANGE_PRICES_PRECISION ≥
      totalAssets w
    have hLB : liquidityBalance w = (w.liquidityRawPosition * w.liquidityExchangePrice) / EXCHANGE_PRICES_PRECISION := rfl
    omega
  exact ⟨hInv, hRebTrue, hBal, rfl, rfl⟩

end Solana.Protocols.JupiterLend.LendingCpiSpec
