/-
  Evm/Protocols/PythEvm/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Pyth EVM Pull Oracle
  Exports `PythCallSpec` for `Evm.Ecosystem.CrossProtocolTop125` (pinned to `HardforkConfig.cancun`):
    - Token Risk (`TokenRiskProfile`): `specWeth` → `tier0Safe`, `specUsdc` → `tier4UpgradeableAdmin`.
    - Reentrancy / Read Boundary: `getPriceUnsafe` (`Pyth.sol:184-194`) and `getPriceNoOlderThan`
      (`AbstractPyth.sol:50-60`) are `STATICCALL`-safe view reads; `updatePriceFeeds` (`Pyth.sol:64-79`)
      is `payable` and retains `msg.value >= getUpdateFee` in contract escrow.
    - Cross-Protocol Seams: `getPriceUnsafe` ignores staleness AND `getPriceNoOlderThan` ignores wide `conf`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.PythEvm.Global

namespace Evm.Protocols.PythEvm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Pyth EVM (`Pyth.sol` + `AbstractPyth.sol`). -/
structure PythCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  pricedCollateralToken     : TokenSpec      := specWeth
  pricedStableToken         : TokenSpec      := specUsdc
  collateralRiskTier        : RiskTier       := classifyToken specWeth
  stableRiskTier            : RiskTier       := classifyToken specUsdc
  staticCallSafeRead        : Bool           := true
  monotonicPublishTime      : Bool           := true
  unsafeStalePriceSeam      : Bool           := true
  wideConfidenceIgnoredSeam : Bool           := true
  deriving DecidableEq, Repr

def canonicalPythSpec : PythCallSpec := {}

/-- **Spec Theorem 1 (Hardfork, Monotonicity & Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `specWeth` is `tier0Safe`, `specUsdc` is `tier4UpgradeableAdmin`. -/
theorem pyth_callspec_risk_profile :
    canonicalPythSpec.hardfork = HardforkConfig.cancun ∧
    canonicalPythSpec.collateralRiskTier = .tier0Safe ∧
    canonicalPythSpec.stableRiskTier = .tier4UpgradeableAdmin ∧
    canonicalPythSpec.staticCallSafeRead = true ∧
    canonicalPythSpec.monotonicPublishTime = true ∧
    canonicalPythSpec.unsafeStalePriceSeam = true ∧
    canonicalPythSpec.wideConfidenceIgnoredSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `updatePriceFeeds`)**:
    Preserves `PythGlobalInv`, enforces monotonic `publishTime`, escrows `msgValue ≥ requiredUpdateFee`,
    and frames `blockTimestamp`, `maxAge`, `updateFeeWei`, and `wormholeValid`. -/
theorem pyth_update_hoare_spec (s s' : PythWorld)
    (newPrice newConf newPublishTime numUpdates msgValue : Nat) (vaaValid : Bool)
    (hInv : PythGlobalInv s)
    (hStep : stepUpdate s (.updatePriceFeeds newPrice newConf newPublishTime numUpdates msgValue vaaValid) = .ok s') :
    PythGlobalInv s' ∧
    s.publishTime ≤ s'.publishTime ∧
    s'.feeEscrowBal = s.feeEscrowBal + msgValue ∧
    requiredUpdateFee s numUpdates ≤ msgValue ∧
    s'.blockTimestamp = s.blockTimestamp ∧
    s'.maxAge = s.maxAge ∧
    s'.updateFeeWei = s.updateFeeWei ∧
    s'.wormholeValid = s.wormholeValid := by
  have hInv' := (stepUpdate_preserves_inv s _ s' hInv hStep).1
  have hMono := stepUpdate_overwrite_iff_strictly_newer s s' newPrice newConf newPublishTime numUpdates msgValue vaaValid hStep
  simp only [stepUpdate] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  split at hStep
  · injection hStep with hEq; subst hEq
    exact ⟨hInv', hMono.1, hMono.2.2.2.1, hMono.2.2.2.2, rfl, rfl, rfl, rfl⟩
  · injection hStep with hEq; subst hEq
    exact ⟨hInv', hMono.1, hMono.2.2.2.1, hMono.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — `getPriceUnsafe` Staleness & Unchecked Wide `conf`)**:
    Downstream lending/perps protocols integrating Pyth MUST NOT call `getPriceUnsafe` without a staleness check,
    AND when calling `getPriceNoOlderThan` MUST additionally bound `conf / price` to prevent volatile-market mispricing. -/
theorem pyth_cross_protocol_seam :
    ∃ sStale sUnsafe sWideConf sAcceptedWide,
      PythGlobalInv witnessPythInit ∧
      stepRead witnessPythInit (.advanceTime 3600) = .ok sStale ∧
      absDiff sStale.blockTimestamp sStale.publishTime > sStale.maxAge ∧
      stepRead sStale .getPriceUnsafe = .ok sUnsafe ∧
      sUnsafe.lastConsumerPrice = 200_000_000_000 ∧
      stepRead sStale (.getPriceNoOlderThan sStale.maxAge) = .error (.Revert "StalePrice") ∧
      stepUpdate sStale (.updatePriceFeeds 200_000_000_000 120_000_000_000 4600 1 1 true) = .ok sWideConf ∧
      sWideConf.publishTime = 4600 ∧
      sWideConf.conf > sWideConf.price / 2 ∧
      stepRead sWideConf (.getPriceNoOlderThan sWideConf.maxAge) = .ok sAcceptedWide ∧
      sAcceptedWide.lastConsumerConf = 120_000_000_000 ∧
      stepRead sWideConf (.getPriceHardened sWideConf.maxAge 200) = .error (.Revert "ConfidenceTooWide") :=
  counterexample_pyth_unsafe_stale_and_wide_conf_seam

end Evm.Protocols.PythEvm
