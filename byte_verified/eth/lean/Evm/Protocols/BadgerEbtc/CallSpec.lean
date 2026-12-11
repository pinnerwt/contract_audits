/-
  Evm/Protocols/BadgerEbtc/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Badger DAO (`eBTC`)

  Exports `EbtcCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop105`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `eBTC` (`EBTCToken.sol`) is `tier0Safe` (non-upgradeable, 0-fee, non-rebasing ERC-20),
          while collateral `stETH` (`specStEth`) is `tier4UpgradeableAdmin` (upgradeable + rebasing LST).
    - Liquidation & FlashLoan Boundary:
        * `ActivePool.flashLoan` (`ActivePool.sol:289-338`) enforces share & stETH rate invariance.
        * `CdpManager.liquidate` (`LiquidationLibrary.sol:80-97`, `EbtcBase.sol:126-146`) allows
          liquidation of healthy CDPs (`MCR <= ICR <= TCR`) when `TCR < CCR = 125%` (Recovery Mode).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.BadgerEbtc.Global

namespace Evm.Protocols.BadgerEbtc

open Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Badger DAO `eBTC` CDP protocol. -/
structure EbtcCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  debtToken                 : TokenSpec      := specEbtc
  collateralToken           : TokenSpec      := specStEth
  debtRiskTier              : RiskTier       := classifyToken specEbtc
  collateralRiskTier        : RiskTier       := classifyToken specStEth
  mcrBps                    : Nat            := MCR_BPS
  ccrBps                    : Nat            := CCR_BPS
  liquidatorRewardWei       : Nat            := LIQUIDATOR_REWARD
  recoveryModeCanLiqHealthy : Bool           := true
  flashLoanChecksShareRate  : Bool           := true
  deriving DecidableEq, Repr

def canonicalEbtcSpec : EbtcCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    eBTC is pinned to `HardforkConfig.cancun`, `eBTC` debt is `tier0Safe` (`isSafeErc20`),
    collateral `stETH` is `tier4UpgradeableAdmin`, `MCR = 110%`, `CCR = 125%`, and
    `LIQUIDATOR_REWARD = 0.2e18` stETH gas stipend. -/
theorem ebtc_callspec_risk_profile :
    canonicalEbtcSpec.hardfork = HardforkConfig.cancun ∧
    canonicalEbtcSpec.debtRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalEbtcSpec.debtToken ∧
    canonicalEbtcSpec.collateralRiskTier = .tier4UpgradeableAdmin ∧
    canonicalEbtcSpec.mcrBps = 11000 ∧
    canonicalEbtcSpec.ccrBps = 12500 ∧
    canonicalEbtcSpec.liquidatorRewardWei = 2 * 10 ^ 17 ∧
    canonicalEbtcSpec.recoveryModeCanLiqHealthy = true ∧
    canonicalEbtcSpec.flashLoanChecksShareRate = true := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `ActivePool.flashLoan`)**:
    Under `EbtcGlobalInv s`, a successful `ActivePool.flashLoan` preserves `EbtcGlobalInv`
    and leaves `activeCollShares`, `totalEbtcDebt`, `stEthShareRate`, `btcEthPrice`, and `tcrBps`
    strictly unchanged (`ActivePool.sol:322-333`). -/
theorem ebtc_flashloan_hoare_spec (s s' : EbtcWorld) (amount : Nat)
    (hInv : EbtcGlobalInv s)
    (hStep : stepCdp s (.flashLoan amount) = .ok s') :
    EbtcGlobalInv s' ∧
    s'.activeCollShares = s.activeCollShares ∧ s'.totalEbtcDebt = s.totalEbtcDebt ∧
    s'.stEthShareRate = s.stEthShareRate ∧ s'.btcEthPrice = s.btcEthPrice ∧ s'.tcrBps = s.tcrBps := by
  have hInv' := stepCdp_preserves_inv s (.flashLoan amount) s' hInv hStep
  simp only [stepCdp] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Recovery Mode & stETH Negative Rebase Seam)**:
    Downstream vaults/leverage loops holding eBTC CDPs MUST account for Recovery Mode (`TCR < 125%`)
    triggered by stETH negative rebase or BTC/ETH spikes, which enables liquidation of healthy CDPs
    above `MCR = 110%` (`111.76% >= 110%`). -/
theorem ebtc_cross_protocol_seam :
    ∃ s1 s2,
      stepLiquidateRebase witnessEbtcState (.syncRebaseAndPrice (95 * 10 ^ 16) (17 * WAD) true) = .ok s1 ∧
      EbtcGlobalInv s1 ∧ s1.tcrBps < s1.ccrBps ∧
      computeCrBps (s1.cdpCollShares .bob) (s1.cdpDebt .bob) s1.stEthShareRate s1.btcEthPrice ≥ s1.mcrBps ∧
      stepLiquidateRebase s1 (.liquidate .bob) = .ok s2 ∧
      EbtcGlobalInv s2 ∧ s2.cdpCollShares .bob = 0 ∧ s2.cdpDebt .bob = 0 :=
  counterexample_ebtc_recovery_mode_and_steth_slash_seam

end Evm.Protocols.BadgerEbtc
