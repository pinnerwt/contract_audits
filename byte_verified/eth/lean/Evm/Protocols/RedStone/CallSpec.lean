/-
  Evm/Protocols/RedStone/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for RedStone Oracles
  Exports `RedStoneCallSpec` for `Evm.Ecosystem.CrossProtocolTop125` (pinned to `HardforkConfig.cancun`):
    - Token Risk (`TokenRiskProfile`): `specWeth` → `tier0Safe`, `specUsdc` → `tier4UpgradeableAdmin`.
    - Read Boundary: `RedstoneConsumerBase` is stateless `view` calldata extraction (`STATICCALL`-safe).
    - Cross-Protocol Seam: `RedstoneDefaultsLib.validateTimestamp` (`:12-13, 18-34`) permits 180s-old
      signed packages and non-monotonic replay unless overridden by the consumer.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.RedStone.Global

namespace Evm.Protocols.RedStone
open Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for RedStone Calldata Pull Oracle consumers. -/
structure RedStoneCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  pricedCollateralToken     : TokenSpec      := specWeth
  pricedStableToken         : TokenSpec      := specUsdc
  collateralRiskTier        : RiskTier       := classifyToken specWeth
  stableRiskTier            : RiskTier       := classifyToken specUsdc
  staticCallSafeRead        : Bool           := true
  enforcesUniqueSignerQuota : Bool           := true
  timestampCherryPickSeam   : Bool           := true
  defaultMaxAgeSec          : Nat            := DEFAULT_MAX_DATA_TIMESTAMP_DELAY_SECONDS
  defaultMaxFutureSkewSec   : Nat            := DEFAULT_MAX_DATA_TIMESTAMP_AHEAD_SECONDS
  deriving DecidableEq, Repr

def canonicalRedStoneSpec : RedStoneCallSpec := {}

/-- **Spec Theorem 1 (Hardfork, Signer Quorum & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `specWeth` is `tier0Safe`, `specUsdc` is `tier4UpgradeableAdmin`. -/
theorem redstone_callspec_risk_profile :
    canonicalRedStoneSpec.hardfork = HardforkConfig.cancun ∧
    canonicalRedStoneSpec.collateralRiskTier = .tier0Safe ∧
    canonicalRedStoneSpec.stableRiskTier = .tier4UpgradeableAdmin ∧
    canonicalRedStoneSpec.staticCallSafeRead = true ∧
    canonicalRedStoneSpec.enforcesUniqueSignerQuota = true ∧
    canonicalRedStoneSpec.timestampCherryPickSeam = true ∧
    canonicalRedStoneSpec.defaultMaxAgeSec = 180 ∧
    canonicalRedStoneSpec.defaultMaxFutureSkewSec = 60 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `getOracleNumericValueFromTxMsg`)**:
    Preserves `RedStoneGlobalInv`, enforces signer threshold & timestamp window, computes median
    `aggregatedPrice`, and frames `uniqueSignersThreshold`, `maxDataAgeSec`, `maxFutureSkewSec`. -/
theorem redstone_validate_hoare_spec (s s' : RedStoneWorld)
    (txBlockTs pkgTsMs uniqueSigners : Nat) (values : List Nat)
    (hInv : RedStoneGlobalInv s)
    (hStep : stepValidate s (.extractAndValidate txBlockTs pkgTsMs uniqueSigners values) = .ok s') :
    RedStoneGlobalInv s' ∧
    s'.validSignersCount ≥ s'.uniqueSignersThreshold ∧
    timestampInWindow s'.dataPackageTimestamp s'.blockTimestamp s'.maxDataAgeSec s'.maxFutureSkewSec ∧
    s'.aggregatedPrice = aggregateValues values ∧
    s'.uniqueSignersThreshold = s.uniqueSignersThreshold ∧
    s'.maxDataAgeSec = s.maxDataAgeSec ∧
    s'.maxFutureSkewSec = s.maxFutureSkewSec := by
  have hInv' := stepValidate_preserves_inv s (.extractAndValidate txBlockTs pkgTsMs uniqueSigners values) s' hInv hStep
  simp only [stepValidate] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hTsPos, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  have hPkgPos : pkgTsMs / 1000 > 0 := by simp only [beq_iff_eq] at hTsPos; omega
  by_cases hFut : txBlockTs < pkgTsMs / 1000
  · simp only [hFut, ↓reduceIte] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    have hVal := hInv'.2.2.2 hPkgPos; exact ⟨hInv', hVal.1, hVal.2, rfl, rfl, rfl, rfl⟩
  · simp only [hFut, ↓reduceIte] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    have hVal := hInv'.2.2.2 hPkgPos; exact ⟨hInv', hVal.1, hVal.2, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — 3-Minute Timestamp Window Cherry-Pick & Replay)**:
    Downstream consumers MUST override `validateTimestamp` with tighter freshness + monotonic
    `lastTimestamp` checks or price latency arbitrage into fees. -/
theorem redstone_cross_protocol_seam :
    ∃ sFresh sStale,
      RedStoneGlobalInv witnessRedStoneInit ∧
      stepValidate witnessRedStoneInit (.extractAndValidate 1000 1_000_000 3 [2800_00000000, 2800_00000000, 2800_00000000]) = .ok sFresh ∧
      sFresh.dataPackageTimestamp = 1000 ∧ sFresh.aggregatedPrice = 2800_00000000 ∧
      stepValidate sFresh (.extractAndValidate 1000 820_000 3 [3000_00000000, 3000_00000000, 3000_00000000]) = .ok sStale ∧
      RedStoneGlobalInv sStale ∧ sStale.dataPackageTimestamp < sFresh.dataPackageTimestamp ∧
      sFresh.blockTimestamp - sStale.dataPackageTimestamp = DEFAULT_MAX_DATA_TIMESTAMP_DELAY_SECONDS ∧
      sStale.aggregatedPrice > sFresh.aggregatedPrice ∧
      stepValidate sFresh (.extractAndValidate 1000 819_000 3 [3000_00000000, 3000_00000000, 3000_00000000]) =
        .error (.Revert "TimestampIsTooOld") :=
  counterexample_redstone_timestamp_window_cherrypick_seam

end Evm.Protocols.RedStone
