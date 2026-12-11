/-
  Solana/Protocols/JupiterLend/LiquidityCpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Programs:
    - Liquidity Layer: `jupeiUmn818Jg1ekPURTpr4mFo29p46vygyykFJ3wZC` (`FeatureSet.v2`)
    - Flashloan:       `jupgfSgfuAXv4B6R2Uxu85Z1qdzgju79s6MfZekN6XS` (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.JupiterLend.LiquidityGlobal

namespace Solana.Protocols.JupiterLend.LiquidityCpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.JupiterLend.Liquidity

def JUPITER_LEND_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Profile (`crates/library/src/token/spl.rs:66-116`)**:
    1. Legacy `spl_token` mints with `freezeAuthority = none` achieve `RiskTier.tier0Safe`
       and `isSafeMint` (exact delivery, zero transfer hook, zero permanent delegate).
    2. Token-2022 mints with `PermanentDelegate` (`RiskTier.tier4PermanentDelegate`) are
       **AT RISK** because `WHITELISTED_EXTENSIONS` (`spl.rs:74`) explicitly permits
       `ExtensionType::PermanentDelegate` without validation. -/
theorem jupiter_mint_risk_profile (m : Mint) :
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

/-- **CPI Spec 1 (`operate` Supply — `programs/liquidity/src/module/user.rs:37-119`)**:
    Preserves `GlobalInv`, increases `vaultBal` by `amount`, leaves `totalClaimAmount` and
    `activeFlashloanAmount` unchanged, and never increases attacker net value. -/
theorem cpi_operate_supply_spec {w w' : LiquidityWorld} {amount : Nat}
    (hInv : GlobalInv w) (hOk : stepSupply w amount = .ok w') :
    GlobalInv w' ∧
    w'.vaultBal = w.vaultBal + amount ∧
    w'.totalClaimAmount = w.totalClaimAmount ∧
    w'.activeFlashloanAmount = w.activeFlashloanAmount ∧
    attackerNetValue w' ≤ attackerNetValue w := by
  have ⟨hG, hN⟩ := stepSupply_preserves hInv hOk
  unfold stepSupply at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, rfl, rfl, rfl, hN⟩

/-- **CPI Spec 2 (`operate` Withdraw DIRECT — `user.rs:176-239`, `utils/token.rs:26-29`)**:
    Decreases `vaultBal` by `amount`, leaves `totalClaimAmount` and `activeFlashloanAmount`
    unchanged, maintains `vaultBal' ≥ totalClaimAmount'`, and never increases attacker net value. -/
theorem cpi_operate_withdraw_direct_spec {w w' : LiquidityWorld} {amount : Nat}
    (hInv : GlobalInv w) (hOk : stepWithdrawDirect w amount = .ok w') :
    w'.vaultBal = w.vaultBal - amount ∧
    w'.vaultBal ≥ w'.totalClaimAmount ∧
    w'.totalClaimAmount = w.totalClaimAmount ∧
    w'.activeFlashloanAmount = w.activeFlashloanAmount ∧
    attackerNetValue w' ≤ attackerNetValue w := by
  have ⟨hCore, hN⟩ := stepWithdrawDirect_preserves hInv hOk
  unfold stepWithdrawDirect at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨rfl, hCore.2.1, rfl, rfl, hN⟩

/-- **CPI Spec 3 (`claim` — `programs/liquidity/src/module/user.rs:303-334`)**:
    Preserves `GlobalInv`, transfers `w.attackerClaim` from `vault` to user wallet,
    resets `attackerClaim = 0`, and leaves `totalSupplyWithInterest` / `activeFlashloanAmount` unchanged. -/
theorem cpi_claim_spec {w w' : LiquidityWorld}
    (hInv : GlobalInv w) (hOk : stepClaim w = .ok w') :
    GlobalInv w' ∧
    w'.vaultBal = w.vaultBal - w.attackerClaim ∧
    w'.totalClaimAmount = w.totalClaimAmount - w.attackerClaim ∧
    w'.attackerClaim = 0 ∧
    w'.totalSupplyWithInterest = w.totalSupplyWithInterest ∧
    w'.activeFlashloanAmount = w.activeFlashloanAmount := by
  have ⟨hG, _⟩ := stepClaim_preserves hInv hOk
  unfold stepClaim at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`flashloan_borrow` + `flashloan_payback` Atomicity — `flashloan/src/lib.rs:106-189`)**:
    Both instructions reject CPI (`stackHeight ≤ 1`), preserve `GlobalInv`, restore
    `activeFlashloanAmount = 0`, leave `totalSupplyWithInterest` & `totalClaimAmount` unchanged,
    and strictly increase or preserve `vaultBal` by `ceil(amount * flashloanFee / 10_000) ≥ 0`. -/
theorem cpi_flashloan_atomicity_spec {w w1 w2 : LiquidityWorld}
    {amount sh1 sh2 : Nat} {hasUniquePayback : Bool}
    (hInv : GlobalInv w)
    (hBor : stepFlashloanBorrow w amount sh1 hasUniquePayback = .ok w1)
    (hPay : stepFlashloanPayback w1 amount sh2 = .ok w2) :
    GlobalInv w2 ∧
    sh1 ≤ FLASHLOAN_STACK_HEIGHT ∧
    sh2 ≤ FLASHLOAN_STACK_HEIGHT ∧
    w2.activeFlashloanAmount = 0 ∧
    w2.vaultBal = w.vaultBal + ceilDiv (amount * w.flashloanFee) FOUR_DECIMALS ∧
    w2.totalSupplyWithInterest = w.totalSupplyWithInterest ∧
    w2.totalClaimAmount = w.totalClaimAmount := by
  have ⟨hInv1, _⟩ := stepFlashloanBorrow_preserves hInv hBor
  have ⟨hInv2, _⟩ := stepFlashloanPayback_preserves hInv1 hPay
  unfold stepFlashloanBorrow at hBor
  obtain ⟨_, hBor⟩ := ite_err_eq_ok hBor
  obtain ⟨_, hBor⟩ := ite_err_eq_ok hBor
  obtain ⟨hSh1, hBor⟩ := ite_err_eq_ok hBor
  obtain ⟨_, hBor⟩ := ite_err_eq_ok hBor
  obtain ⟨_, hBor⟩ := ite_err_eq_ok hBor
  obtain ⟨_, hBor⟩ := ite_err_eq_ok hBor
  obtain ⟨hAvail, hBor⟩ := ite_err_eq_ok hBor
  injection hBor with hw1; subst hw1
  unfold stepFlashloanPayback at hPay
  obtain ⟨_, hPay⟩ := ite_err_eq_ok hPay
  obtain ⟨_, hPay⟩ := ite_err_eq_ok hPay
  obtain ⟨_, hPay⟩ := ite_err_eq_ok hPay
  obtain ⟨hSh2, hPay⟩ := ite_err_eq_ok hPay
  obtain ⟨_, hPay⟩ := ite_err_eq_ok hPay
  injection hPay with hw2; subst hw2
  have hSh1' : sh1 ≤ FLASHLOAN_STACK_HEIGHT := by simp at hSh1; omega
  have hSh2' : sh2 ≤ FLASHLOAN_STACK_HEIGHT := by simp at hSh2; omega
  have hAvail' : amount ≤ w.vaultBal - w.totalClaimAmount := by simp at hAvail; omega
  have hVC := hInv.2.2.1
  exact ⟨hInv2, hSh1', hSh2', rfl, by dsimp; omega, rfl, rfl⟩

end Solana.Protocols.JupiterLend.LiquidityCpiSpec
