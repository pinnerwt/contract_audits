/-
  Solana/Protocols/GooseFxGamma/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for GooseFX Gamma (`GAMMA7meSFWaBXF25oSUgmGRwaW6sCMFLmBNiMSdbHVT`)

  Exports reusable CPI contracts for external Solana protocols invoking GooseFX Gamma:
    1. Postconditions (`GammaCoreInv s'`) & Frame Conditions (unrelated users' LP shares
       and token balances, `kaminoPool`, and fee config rates unchanged) for `deposit`,
       `withdraw`, and `swap_base_input`.
    2. `TokenRiskProfile` classification links (`tier0Safe` vs `MINT_WHITELIST`-admitted
       `tier4PermanentDelegate` mints such as PYUSD, `utils/token.rs:22-27,176-197`).
    3. Kamino CPI hazard warning (`rebalance.rs:55-85,202-214`) pinned to `FeatureSet.v2`.
-/
import Solana.FeatureGates
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.GooseFxGamma.Global

namespace Solana.Protocols.GooseFxGamma.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.GooseFxGamma

/-- Pinned target `FeatureSet` for GooseFX Gamma (`solana-program = 1.18`, Anchor 0.30.1). -/
def GOOSEFX_GAMMA_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`cpi::swap_base_input` 0→1)**:
    1. Preserves `GammaCoreInv s'`.
    2. Frame: `actorLp`, `otherLp`, `kaminoPool`, fee rates, and all unrelated users' balances are UNCHANGED. -/
theorem cpi_swap0To1_spec
    {s s' : GammaState} {payer : Pubkey} {amtIn dynFeeRate : Nat}
    (hInv : GammaCoreInv s)
    (hOk  : gammaCoreStep s (.swap0To1 payer amtIn dynFeeRate) = .ok s') :
    GammaCoreInv s' ∧
    s'.actorLp = s.actorLp ∧ s'.otherLp = s.otherLp ∧
    s'.kaminoPool = s.kaminoPool ∧
    s'.protoRate = s.protoRate ∧ s'.fundRate = s.fundRate ∧ s'.tradeRate = s.tradeRate ∧
    (∀ u, u ≠ payer → s'.userBal0 u = s.userBal0 u ∧ s'.userBal1 u = s.userBal1 u) := by
  have hG := gammaCoreStep_preserves_inv s (.swap0To1 payer amtIn dynFeeRate) s' hInv hOk
  unfold gammaCoreStep at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; unfold stepSwap0To1Aux at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; injection hOk with hEq; subst hEq
  refine ⟨hG, rfl, rfl, rfl, rfl, rfl, rfl, fun u hNe => ?_⟩
  have hBeq : (u == payer) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- **CPI Spec 2 (`cpi::deposit`)**:
    1. Preserves `GammaCoreInv s'`.
    2. Frame: `kaminoPool`, fee rates, and all unrelated users' token balances are UNCHANGED. -/
theorem cpi_deposit_spec
    {s s' : GammaState} {owner : Pubkey} {lpAmt : Nat}
    (hInv : GammaCoreInv s)
    (hOk  : gammaCoreStep s (.deposit owner lpAmt) = .ok s') :
    GammaCoreInv s' ∧
    s'.kaminoPool = s.kaminoPool ∧
    s'.protoRate = s.protoRate ∧ s'.fundRate = s.fundRate ∧ s'.tradeRate = s.tradeRate ∧
    (∀ u, u ≠ owner → s'.userBal0 u = s.userBal0 u ∧ s'.userBal1 u = s.userBal1 u) := by
  have hG := gammaCoreStep_preserves_inv s (.deposit owner lpAmt) s' hInv hOk
  unfold gammaCoreStep at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  injection hOk with hEq; subst hEq
  refine ⟨hG, rfl, rfl, rfl, rfl, fun u hNe => ?_⟩
  have hBeq : (u == owner) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- **CPI Spec 3 (`cpi::withdraw`)**:
    1. Preserves `GammaCoreInv s'`.
    2. Frame: `kaminoPool`, fee rates, and all unrelated users' token balances are UNCHANGED. -/
theorem cpi_withdraw_spec
    {s s' : GammaState} {owner : Pubkey} {lpAmt : Nat}
    (hInv : GammaCoreInv s)
    (hOk  : gammaCoreStep s (.withdraw owner lpAmt) = .ok s') :
    GammaCoreInv s' ∧
    s'.kaminoPool = s.kaminoPool ∧
    s'.protoRate = s.protoRate ∧ s'.fundRate = s.fundRate ∧ s'.tradeRate = s.tradeRate ∧
    (∀ u, u ≠ owner → s'.userBal0 u = s.userBal0 u ∧ s'.userBal1 u = s.userBal1 u) := by
  have hG := gammaCoreStep_preserves_inv s (.withdraw owner lpAmt) s' hInv hOk
  unfold gammaCoreStep at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  injection hOk with hEq; subst hEq
  refine ⟨hG, rfl, rfl, rfl, rfl, fun u hNe => ?_⟩
  have hBeq : (u == owner) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- **Token Risk Classification Link 1 (`Tier0` Safe Mints)**:
    Every `tier0Safe` mint passes `isSupportedMint m false` permissionlessly and satisfies
    `SplToken.isSafeMint` (exact delivery, no transfer hook, no permanent delegate). -/
theorem tier0_mint_permissionless_and_safe (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSupportedMint m false = true ∧ isSafeMint m := by
  have hSafe := tier0_implies_isSafeMint m hTier
  refine ⟨?_, hSafe⟩
  unfold isSupportedMint
  rcases hSafe with hSpl | ⟨_, hHook, hPD, hNT⟩
  · simp [hSpl]
  · cases hk : m.programKind <;> simp [hHook, hPD, hNT]

/-- **Token Risk Classification Link 2 (`Tier4` `PermanentDelegate` Whitelist Gate)**:
    Every `tier4PermanentDelegate` mint is rejected by `isSupportedMint m false`, but
    `MINT_WHITELIST` (`utils/token.rs:22-27,181-184`) overrides this check (`inWhitelist = true`),
    exposing whitelisted pools (e.g. PYUSD) to direct issuer vault drains. -/
theorem tier4_mint_blocked_unless_whitelisted (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    isSupportedMint m false = false ∧ isSupportedMint m true = true := by
  obtain ⟨h22, _, hPD⟩ := tier4_has_permanentDelegate m hTier
  simp [isSupportedMint, h22, hPD]

/-- **Kamino CPI Hazard Summary (`rebalance.rs:55-85,202-214`)**:
    External protocols integrating with Gamma pools MUST verify `max_shared_token0 == 0` and
    `max_shared_token1 == 0`; otherwise permissionless `rebalance_kamino` violates
    `GlobalVaultSolvency` and permits arbitrary Kamino market hijacking. -/
theorem kamino_rebalance_hazard_witness (attackerMarket : Pubkey)
    (hNe : attackerMarket ≠ OFFICIAL_KAMINO_MARKET) :
    (∃ s s', poolActual0 s.pool = poolLiabilities0 s.pool ∧
      stepRebalanceKamino0 s OFFICIAL_KAMINO_MARKET = .ok s' ∧
      poolActual0 s'.pool < poolLiabilities0 s'.pool) ∧
    (∃ s s', s.pool.kaminoMarket0 = none ∧
      stepRebalanceKamino0 s attackerMarket = .ok s' ∧
      s'.pool.kaminoMarket0 = some attackerMarket ∧
      s'.kaminoPool attackerMarket = 500 ∧
      s'.pool.kaminoMarket0 ≠ some OFFICIAL_KAMINO_MARKET) :=
  ⟨counterexample_rebalance_kamino_violates_solvency,
   counterexample_rebalance_arbitrary_kamino_market_hijack attackerMarket hNe⟩

end Solana.Protocols.GooseFxGamma.CpiSpec
