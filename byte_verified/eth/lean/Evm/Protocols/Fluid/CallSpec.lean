/-
  Evm/Protocols/Fluid/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Fluid Lending
  Exports `FluidCallSpec` pinned to `HardforkConfig.cancun` for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`audits/evm-next20/fluid/contracts/`):
    - `liquidity/common/helpers.sol:24-37`: `StatusGuard.checkStatus` global reentrancy + pause lock.
    - `liquidity/userModule/main.sol:823-833`: `balanceBefore/After` callback enforces exact/excess delivery.
    - `liquidity/userModule/main.sol:177-182`, `fToken/main.sol:101-124`: automated `withdrawalLimit` rate-limiter.
    - `liquidity/proxy.sol` / `infiniteProxy/proxy.sol`: InfiniteProxy upgradeable architecture (`isUpgradeable = true`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Fluid.Global

namespace Evm.Protocols.Fluid
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def FLUID_FTOKEN_ADDR : Address := addr 0xF101

/-- Fluid `fToken` ERC-4626 share token (`fToken/main.sol:61`, Beacon/InfiniteProxy upgradeable). -/
def fluidFTokenSpec : TokenSpec :=
  { tokenAddr := FLUID_FTOKEN_ADDR, decimals := 18,
    flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee Call Specification for Fluid Lending & Liquidity Layer. -/
structure FluidCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  fTokenSpec               : TokenSpec      := fluidFTokenSpec
  fTokenRiskTier           : RiskTier       := classifyToken fluidFTokenSpec
  requiredUnderlyingTier   : RiskTier       := .tier0Safe
  isUpgradeable            : Bool           := true  -- InfiniteProxy / BeaconProxy (`liquidity/proxy.sol`)
  hasReentrancyGuard       : Bool           := true  -- `StatusGuard.checkStatus` (`helpers.sol:24-37`)
  usesBalanceCallback      : Bool           := true  -- `balanceBefore/After` (`userModule/main.sol:823-833`)
  hasAutomatedWithdrawCap  : Bool           := true  -- `UserModule__WithdrawalLimitReached` (`main.sol:177-182`)
  preservesGlobalInv       : ∀ s a s', FluidInv s → fluidSystem.step s a = .ok s' → FluidInv s'
  frameTokenSpec           : ∀ s a s', fluidSystem.step s a = .ok s' → s'.token = s.token

private theorem fluid_frame_token (s : FluidWorld) (a : Action2 OperateAction LiquidateAction)
    (s' : FluidWorld) (hStep : fluidSystem.step s a = .ok s') : s'.token = s.token := by
  cases a with
  | a x =>
    simp only [fluidSystem, compose2, stepOperate] at hStep
    split at hStep; · contradiction
    cases x <;> dsimp only at hStep <;> (repeat (split at hStep; · contradiction)) <;> (injection hStep with hEq; subst hEq; rfl)
  | b x =>
    simp only [fluidSystem, compose2, stepLiquidate] at hStep
    split at hStep; · contradiction
    cases x <;> dsimp only at hStep <;> (repeat (split at hStep; · contradiction)) <;> (injection hStep with hEq; subst hEq; rfl)

/-- Canonical verified `FluidCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def canonicalFluidCallSpec : FluidCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepOperate_preserves s x s' hInv hStep
    | b x => exact stepLiquidate_preserves s x s' hInv hStep
  frameTokenSpec := fluid_frame_token

/-- Caller-side `tier0Safe` underlying asset assumption implies `isSafeErc20`. -/
theorem fluid_tier0_implies_safe_token (s : FluidWorld)
    (h : classifyToken s.token = .tier0Safe) : isSafeErc20 s.token :=
  (tier0_implies_safe_and_immutable s.token h).1

/-- Hardfork pinning (`Cancun`) & `tier4UpgradeableAdmin` classification for upgradeable `fToken`. -/
theorem fluid_risk_classification :
    canonicalFluidCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalFluidCallSpec.hardfork ∧
    canonicalFluidCallSpec.fTokenRiskTier = .tier4UpgradeableAdmin ∧
    isSafeErc20 canonicalFluidCallSpec.fTokenSpec :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol liveness seam boundary: automated withdrawal-limit rate-limiter blocks large exits. -/
theorem fluid_cross_protocol_seams :
    ∃ s alice, Reachable fluidSystem s ∧
      s.actualBal = 1000 ∧ s.totalBorrow = 0 ∧ s.userSupply alice = 1000 ∧ s.withdrawalLimit = 900 ∧
      stepOperate s (.withdraw alice 200) = .error (.Revert "FluidLiquidityWithdrawLimit") :=
  counterexample_fluid_withdrawal_limit_blocks_exit

end Evm.Protocols.Fluid
