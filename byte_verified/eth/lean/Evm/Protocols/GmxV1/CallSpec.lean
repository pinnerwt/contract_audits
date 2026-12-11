/-
  Evm/Protocols/GmxV1/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for GMX V1 (`Vault.sol` + `GlpManager.sol`)
  Exports `GmxV1CallSpec` (`HardforkConfig.cancun`), `gmx_v1_callspec_risk_profile`, and
  `gmx_v1_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop165`:
    - GLP (`GlpManager.sol:30, 223, 246`) is a non-rebasing, immutable ERC-20 gated by `cooldownDuration`
      (`GlpManager.sol:234`) and `inPrivateMode` (`GlpManager.sol:99, 109`), classified `tier2BlacklistOrPausable`.
    - `nonReentrant` guards `buyUSDG`/`sellUSDG`/`swap`/`increasePosition`/`decreasePosition`/`liquidatePosition`
      (`Vault.sol:452, 484, 520, 563, 631, 701`) and `addLiquidity`/`removeLiquidity` (`GlpManager.sol:98, 108`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.GmxV1.Global

namespace Evm.Protocols.GmxV1
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for GMX V1 GLP (`GlpManager.sol:30`, cooldown & `inPrivateMode` redemption gating). -/
def specGlp : TokenSpec :=
  { tokenAddr := addr 0x4277
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for GMX V1 (`Vault.sol` + `GlpManager.sol` + `VaultPriceFeed.sol`). -/
structure GmxV1CallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  glpToken                   : TokenSpec      := specGlp
  glpRiskTier                : RiskTier       := classifyToken specGlp
  vaultAndManagerNonReentrant: Bool           := true   -- `nonReentrant` (`Vault.sol:452..701`, `GlpManager.sol:98, 108`)
  zeroPriceImpactOracleSwap  : Bool           := true   -- `amountOut = amountIn * priceIn / priceOut` (`Vault.sol:537`)
  reservedBlocksSellUsdg     : Bool           := true   -- `reservedAmounts <= poolAmounts` (`Vault.sol:498, 1143`)
  cooldownBlocksRedeem       : Bool           := true   -- `lastAddedAt + cooldownDuration <= now` (`GlpManager.sol:234`)
  govCanTransferVaultTokens  : Bool           := true   -- `upgradeVault` transfers raw ERC-20s (`Vault.sol:437-440`)
  deriving DecidableEq, Repr

def canonicalGmxV1Spec : GmxV1CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; GLP is non-rebasing, immutable (`isUpgradeable = false`),
    and `tier2BlacklistOrPausable` (`cooldownDuration` + `inPrivateMode` gating). -/
theorem gmx_v1_callspec_risk_profile :
    canonicalGmxV1Spec.hardfork = HardforkConfig.cancun ∧
    canonicalGmxV1Spec.glpToken.flags.isRebasing = false ∧
    canonicalGmxV1Spec.glpToken.flags.isUpgradeable = false ∧
    canonicalGmxV1Spec.glpToken.flags.hasBlacklist = true ∧
    canonicalGmxV1Spec.glpRiskTier = .tier2BlacklistOrPausable ∧
    canonicalGmxV1Spec.vaultAndManagerNonReentrant = true ∧
    canonicalGmxV1Spec.zeroPriceImpactOracleSwap = true ∧
    canonicalGmxV1Spec.reservedBlocksSellUsdg = true ∧
    canonicalGmxV1Spec.cooldownBlocksRedeem = true ∧
    canonicalGmxV1Spec.govCanTransferVaultTokens = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `addLiquidityEth`)**:
    Preserves `GmxV1GlobalInv`, `ethReserved`, `usdcPoolAmount`, `usdcVaultBal`, `posReserve`, and `cooldownDuration`,
    while increasing `ethVaultBal` by `deliveredAmount s.ethToken amount`. -/
theorem gmx_v1_add_liquidity_hoare_spec (s s' : GmxV1World) (caller : GmxAccount) (amount : Nat)
    (hInv : GmxV1GlobalInv s)
    (hStep : stepGlpSwap s (.addLiquidityEth caller amount) = .ok s') :
    GmxV1GlobalInv s' ∧
    s'.ethReserved = s.ethReserved ∧ s'.usdcPoolAmount = s.usdcPoolAmount ∧
    s'.usdcVaultBal = s.usdcVaultBal ∧ s'.posReserve = s.posReserve ∧
    s'.cooldownDuration = s.cooldownDuration ∧
    s'.ethVaultBal = s.ethVaultBal + deliveredAmount s.ethToken amount := by
  have hInv' := stepGlpSwap_preserves_inv s (.addLiquidityEth caller amount) s' hInv hStep
  simp only [stepGlpSwap] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    Cooldown lock (`GlpManager.sol:234`), high-utilization `reservedAmounts` blocking `sellUSDG`/GLP
    redemption (`Vault.sol:498, 1143`), and zero-price-impact oracle-latency extraction (`Vault.sol:537`). -/
theorem gmx_v1_cross_protocol_seam :
    ∃ sT sPos sSwap,
      GmxV1GlobalInv witnessGmxV1State ∧
      stepGlpSwap witnessGmxV1State (.removeLiquidityEth .alice 150_000_000) =
        .error (.Revert "GlpManager: cooldown duration not yet passed") ∧
      stepPerpGov witnessGmxV1State (.advanceTime 1000) = .ok sT ∧
      stepPerpGov sT (.increaseLongEth .attacker 10_000 180_000_000) = .ok sPos ∧
      GmxV1GlobalInv sPos ∧
      stepGlpSwap sPos (.removeLiquidityEth .alice 150_000_000) =
        .error (.Revert "Vault: reservedAmounts exceeded") ∧
      stepGlpSwap sPos (.swapUsdcToEth 20_000_000) = .ok sSwap ∧
      GmxV1GlobalInv sSwap ∧
      (sPos.ethVaultBal - sSwap.ethVaultBal) * 2_100_000 / PRICE_PREC > 20_000_000 :=
  counterexample_gmx_v1_utilization_dos_and_oracle_arb_seam

end Evm.Protocols.GmxV1
