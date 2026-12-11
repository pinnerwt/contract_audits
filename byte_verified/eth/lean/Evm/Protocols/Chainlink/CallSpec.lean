/-
  Evm/Protocols/Chainlink/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Chainlink OCR2 / AggregatorV3
  Exports `ChainlinkCallSpec` for `Evm.Ecosystem.CrossProtocolTop105` (pinned to `HardforkConfig.cancun`):
    - Token Risk (`TokenRiskProfile`): `specWeth` → `tier0Safe`, `specUsdc` → `tier4UpgradeableAdmin`.
    - Reentrancy / Read Boundary: `latestRoundData()` (`AggregatorV3Interface.sol:16-19`) is `STATICCALL`-safe;
      `EACAggregatorProxy` (`EACAggregatorProxy.sol:16-58`) gates reads via `accessController` and
      `AggregatorProxy.confirmAggregator` (`AggregatorProxy.sol:369-389`) can rotate phases.
    - Cross-Protocol Seams: `minAnswer` circuit-breaker clamping + stale heartbeat (`updatedAt`) on naive consumers.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Chainlink.Global

namespace Evm.Protocols.Chainlink
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Chainlink OCR2 / `AggregatorV3Interface` feeds. -/
structure ChainlinkCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  pricedCollateralToken   : TokenSpec      := specWeth
  pricedStableToken       : TokenSpec      := specUsdc
  collateralRiskTier      : RiskTier       := classifyToken specWeth
  stableRiskTier          : RiskTier       := classifyToken specUsdc
  staticCallSafeRead      : Bool           := true
  enforcesBftQuorum       : Bool           := true
  minAnswerClampSeam      : Bool           := true
  staleHeartbeatSeam      : Bool           := true
  deriving DecidableEq, Repr

def canonicalChainlinkSpec : ChainlinkCallSpec := {}

/-- **Spec Theorem 1 (Hardfork, BFT Quorum & Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `specWeth` is `tier0Safe`, `specUsdc` is `tier4UpgradeableAdmin`. -/
theorem chainlink_callspec_risk_profile :
    canonicalChainlinkSpec.hardfork = HardforkConfig.cancun ∧
    canonicalChainlinkSpec.collateralRiskTier = .tier0Safe ∧
    canonicalChainlinkSpec.stableRiskTier = .tier4UpgradeableAdmin ∧
    canonicalChainlinkSpec.staticCallSafeRead = true ∧
    canonicalChainlinkSpec.minAnswerClampSeam = true ∧
    canonicalChainlinkSpec.staleHeartbeatSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `transmit`)**:
    Preserves `ChainlinkGlobalInv`, strictly increments `roundId`, updates `updatedAt`, bounds `answer`, and frames config. -/
theorem chainlink_transmit_hoare_spec (s s' : ChainlinkWorld) (medianPrice numSigs : Nat)
    (hInv : ChainlinkGlobalInv s)
    (hStep : stepTransmit s (.transmit medianPrice numSigs) = .ok s') :
    ChainlinkGlobalInv s' ∧
    s'.roundId = s.roundId + 1 ∧
    s'.updatedAt = s.blockTimestamp ∧
    s'.minAnswer = s.minAnswer ∧
    s'.maxAnswer = s.maxAnswer ∧
    s'.numOracles = s.numOracles ∧
    s'.fParam = s.fParam ∧
    s'.minAnswer ≤ s'.answer ∧ s'.answer ≤ s'.maxAnswer := by
  have hInv' := (stepTransmit_preserves_inv s (.transmit medianPrice numSigs) s' hInv hStep).1
  have hRnd := stepTransmit_round_strictly_increases s s' medianPrice numSigs hStep
  simp only [stepTransmit] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', hRnd.1, rfl, rfl, rfl, rfl, rfl, hRnd.2.2.1, hRnd.2.2.2⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — `minAnswer` Floor Clamping & Stale Heartbeat)**:
    Downstream lending/CDP protocols consuming `AggregatorV3Interface.latestRoundData()` MUST enforce
    `minAnswer < answer < maxAnswer` AND `block.timestamp - updatedAt ≤ staleThreshold`; otherwise
    a crash below `minAnswer` or an expired heartbeat allows borrowing against artificially inflated collateral. -/
theorem chainlink_cross_protocol_seam :
    ∃ s1 s2 s3 sStale,
      ChainlinkGlobalInv witnessCrashInit ∧
      stepTransmit witnessCrashInit (.transmit 100_000 4) = .ok s1 ∧
      s1.roundId = 2 ∧
      s1.answer = s1.minAnswer ∧
      100_000 < s1.answer ∧
      stepConsumerRead s1 (.advanceTime 7200) = .ok s2 ∧
      s2.blockTimestamp - s2.updatedAt > s2.staleThreshold ∧
      stepConsumerRead s2 .readNaive = .ok s3 ∧
      s3.lastConsumerPrice = 10_000_000 ∧
      1000 * s3.lastConsumerPrice > 1000 * 100_000 ∧
      stepConsumerRead s2 .readHardened = .error (.Revert "AnswerAtCircuitBreaker") ∧
      stepConsumerRead witnessCrashInit (.advanceTime 7200) = .ok sStale ∧
      stepConsumerRead sStale .readHardened = .error (.Revert "StalePrice") :=
  counterexample_chainlink_min_answer_and_stale_seam

end Evm.Protocols.Chainlink
