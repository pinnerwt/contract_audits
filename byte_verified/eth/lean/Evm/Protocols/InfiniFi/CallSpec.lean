/-
  Evm/Protocols/InfiniFi/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for infiniFi (`iUSD` / `siUSD` / `liUSD`)

  Exports `InfiniFiCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop65`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet; `InfiniFiGatewayV1.sol:8, 22` uses
      EIP-1153 `ReentrancyGuardTransient`).
    - Token Risk Classification (`TokenRiskProfile`):
        * `ReceiptToken` (`iUSD`, `ReceiptToken.sol:11-34`): 0 transfer fee, non-rebasing, no ERC-777 callback,
          no per-address blacklist, YET `CoreControlled` grants `GOVERNOR` arbitrary `emergencyAction`
          (`CoreControlled.sol:84-101`) and `YieldSharing` can depeg `FixedPriceOracle` on extreme loss
          (`YieldSharing.sol:271-276`) → `tier4UpgradeableAdmin`.
        * `LockedPositionToken` (`liUSD`, `LockedPositionToken.sol:18, 40-56`): per-address epoch transfer
          restrictions via `TRANSFER_RESTRICTOR` (`tier4UpgradeableAdmin`).
        * Backing collateral (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
    - Reentrancy Boundary: `InfiniFiGatewayV1` enforces EIP-1153 `nonReentrant` (`InfiniFiGatewayV1.sol:22, 91, 299`);
      `RedeemController.redeem` burns `ReceiptToken` BEFORE `safeTransfer` (`RedeemController.sol:114-115`, CEI).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.InfiniFi.Global

namespace Evm.Protocols.InfiniFi
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for infiniFi `iUSD` (`ReceiptToken.sol:11-34`, `CoreControlled.sol:84-101`). -/
def specIUsd : TokenSpec :=
  { tokenAddr := addr 0x105D
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for infiniFi (`iUSD` / `siUSD` / `liUSD`). -/
structure InfiniFiCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  iUsdToken                : TokenSpec      := specIUsd
  collateralToken          : TokenSpec      := specUsdc
  iUsdRiskTier             : RiskTier       := classifyToken specIUsd
  collateralRiskTier       : RiskTier       := classifyToken specUsdc
  usesTransientReentrancy  : Bool           := true
  redeemFollowsCEI         : Bool           := true
  illiquidityQueueSeam     : Bool           := true
  juniorLossHaircutSeam    : Bool           := true
  deriving DecidableEq, Repr

def canonicalInfiniFiSpec : InfiniFiCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    infiniFi is pinned to `HardforkConfig.cancun` (EIP-1153 `ReentrancyGuardTransient`); `iUSD` satisfies
    `isSafeErc20` on ERC-20 transfers while governance `emergencyAction` / oracle control places it in
    `tier4UpgradeableAdmin`. -/
theorem infinifi_callspec_risk_profile :
    canonicalInfiniFiSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalInfiniFiSpec.iUsdToken ∧
    canonicalInfiniFiSpec.iUsdToken.flags.isUpgradeable = true ∧
    canonicalInfiniFiSpec.iUsdRiskTier = .tier4UpgradeableAdmin ∧
    canonicalInfiniFiSpec.collateralRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deployToIlliquid`)**:
    Under `InfiniFiGlobalInv s`, deploying liquid reserves into illiquid maturity farms preserves
    `InfiniFiGlobalInv`, `receiptSupply`, `stakedSupply`, `lockedSupply`, and `userReceipt`, while
    conserving total backing `liquidReserves + illiquidDeployed`. -/
theorem infinifi_deploy_hoare_spec (s s' : InfiniFiWorld) (amt : Nat)
    (hInv : InfiniFiGlobalInv s) (hStep : stepAllocator s (.deployToIlliquid amt) = .ok s') :
    InfiniFiGlobalInv s' ∧ s'.receiptSupply = s.receiptSupply ∧ s'.stakedSupply = s.stakedSupply ∧
    s'.lockedSupply = s.lockedSupply ∧ s'.userReceipt = s.userReceipt ∧
    s'.liquidReserves + s'.illiquidDeployed = s.liquidReserves + s.illiquidDeployed := by
  have hInv' := stepAllocator_preserves_inv s (.deployToIlliquid amt) s' hInv hStep
  simp only [stepAllocator] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; dsimp; exact ⟨hInv', rfl, rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Fractional-Reserve Illiquidity & Junior Loss Waterfall)**:
    Downstream protocols relying on instant `iUSD` redemption (`InfiniFiGatewayV1.redeem` /
    `RedeemController.redeem`) MUST account for fractional-reserve illiquidity blocking instant
    redemption until maturity farms unwind, and `liUSD`/`siUSD` integrators MUST account for
    junior-tranche slashing (`LockingController.applyLosses` → `StakedToken.applyLosses`). -/
theorem infinifi_cross_protocol_seam :
    ∃ s1, stepAllocator witnessInfiniFiState (.deployToIlliquid 800) = .ok s1 ∧ InfiniFiGlobalInv s1 ∧
      s1.liquidReserves < 500 ∧
      stepUser s1 (.redeem .alice 500) = .error (.Revert "InsufficientLiquidReserves") ∧
      (∃ s2 s3, stepAllocator s1 (.unwindIlliquid 500) = .ok s2 ∧ InfiniFiGlobalInv s2 ∧
        stepUser s2 (.redeem .alice 500) = .ok s3 ∧ InfiniFiGlobalInv s3) ∧
      (∃ sLoss, stepAllocator s1 (.applyFarmLoss 300) = .ok sLoss ∧ InfiniFiGlobalInv sLoss ∧
        sLoss.lockedSupply = 0 ∧ sLoss.stakedSupply < s1.stakedSupply) :=
  counterexample_infinifi_fractional_reserve_illiquidity_seam.2

end Evm.Protocols.InfiniFi
