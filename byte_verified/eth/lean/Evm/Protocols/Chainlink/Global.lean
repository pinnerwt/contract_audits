/-
  Evm/Protocols/Chainlink/Global.lean — Formal Verification of Chainlink OCR2 / AggregatorV3Interface Price Feeds
  Audited Solidity (`@chainlink/contracts@2.0.0/src/`):
    `v0.8/shared/ocr2/OCR2Base.sol` (30-34, 73-83, 113-184, 272-338),
    `v0.8/shared/ocr2/OCR2Abstract.sol` (7, 109-120),
    `v0.8/shared/interfaces/AggregatorV3Interface.sol` (5-20),
    `v0.6/data-feeds/AggregatorProxy.sol` (15-26, 163-235, 369-435),
    `v0.6/data-feeds/EACAggregatorProxy.sol` (16-58).
  Composes raw subsystems (`stepTransmit` + `stepConsumerRead`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Chainlink
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Global Chainlink OCR2 / `OffchainAggregator` + `AggregatorV3Interface` feed state. -/
structure ChainlinkWorld where
  roundId           : Nat -- `latestRoundData().roundId` (`AggregatorV3Interface.sol:19`, `AggregatorProxy.sol:217`)
  answer            : Nat -- `latestRoundData().answer` bounded in `[minAnswer, maxAnswer]` (8-dec USD)
  answeredInRound   : Nat -- `latestRoundData().answeredInRound` (`AggregatorV3Interface.sol:19`)
  updatedAt         : Nat -- `latestRoundData().updatedAt` (`AggregatorV3Interface.sol:19`)
  minAnswer         : Nat -- Circuit-breaker lower bound (`OffchainAggregator` `minAnswer`)
  maxAnswer         : Nat -- Circuit-breaker upper bound (`OffchainAggregator` `maxAnswer`)
  numOracles        : Nat -- `s_configInfo.n` (`OCR2Base.sol:33, 78, 81`, `≤ MAX_NUM_ORACLES = 31`)
  fParam            : Nat -- `s_configInfo.f` (`OCR2Base.sol:32, 79, 81`, `n > 3 * f`)
  blockTimestamp    : Nat -- `block.timestamp`
  staleThreshold    : Nat -- Downstream heartbeat staleness threshold (seconds)
  lastConsumerPrice : Nat -- Most recent price accepted by a downstream consumer read
  deriving DecidableEq, Repr

/-- `MAX_NUM_ORACLES = 31` (`OCR2Abstract.sol:7`). -/
def maxNumOracles : Nat := 31

/-- Circuit-breaker answer clamping into `[minAnswer, maxAnswer]`. -/
def clampAnswer (minA maxA p : Nat) : Nat := max minA (min maxA p)

/-- Actions for the OCR2 oracle transmission & configuration subsystem (`OCR2Base.sol:113-184, 272-338`). -/
inductive TransmitAction where
  | transmit (medianPrice numSigs : Nat)
  | setConfig (n f : Nat)
  deriving DecidableEq, Repr

/-- Actions for downstream `AggregatorV3Interface.latestRoundData()` consumers & block time. -/
inductive ConsumerAction where
  | readNaive
  | readHardened
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

/-- Raw OCR2 `transmit` & `setConfig` subsystem (`OCR2Base.sol:73-83, 113-184, 272-338`). -/
def stepTransmit (s : ChainlinkWorld) (act : TransmitAction) : RuntimeResult ChainlinkWorld :=
  match act with
  | .transmit medianPrice numSigs =>
      if s.fParam == 0 then .error (.Revert "f must be positive")
      else if s.numOracles > maxNumOracles then .error (.Revert "too many signers")
      else if s.numOracles ≤ 3 * s.fParam then .error (.Revert "faulty-oracle f too high")
      else if numSigs < s.fParam + 1 then .error (.Revert "wrong number of signatures")
      else if numSigs > s.numOracles then .error (.Revert "too many signatures")
      else if s.minAnswer > s.maxAnswer then .error (.Revert "InvalidBounds")
      else
        let newRound := s.roundId + 1
        let clamped  := clampAnswer s.minAnswer s.maxAnswer medianPrice
        .ok { s with roundId := newRound, answer := clamped,
                     answeredInRound := newRound, updatedAt := s.blockTimestamp }
  | .setConfig n f =>
      if n > maxNumOracles then .error (.Revert "too many signers")
      else if f == 0 then .error (.Revert "f must be positive")
      else if n ≤ 3 * f then .error (.Revert "faulty-oracle f too high")
      else .ok { s with numOracles := n, fParam := f }

/-- Raw downstream consumer read & time-progression subsystem (`AggregatorV3Interface.sol:16-19`,
    `AggregatorProxy.sol:211-235`). -/
def stepConsumerRead (s : ChainlinkWorld) (act : ConsumerAction) : RuntimeResult ChainlinkWorld :=
  match act with
  | .readNaive =>
      -- Naive consumer checks only `answer > 0`, omitting `updatedAt` staleness and `minAnswer`/`maxAnswer` bounds!
      if s.answer == 0 then .error (.Revert "ZeroAnswer")
      else .ok { s with lastConsumerPrice := s.answer }
  | .readHardened =>
      if s.answer == 0 then .error (.Revert "ZeroAnswer")
      else if s.answer ≤ s.minAnswer ∨ s.answer ≥ s.maxAnswer then .error (.Revert "AnswerAtCircuitBreaker")
      else if s.updatedAt == 0 ∨ s.blockTimestamp < s.updatedAt then .error (.Revert "InvalidTimestamp")
      else if s.blockTimestamp - s.updatedAt > s.staleThreshold then .error (.Revert "StalePrice")
      else if s.answeredInRound < s.roundId then .error (.Revert "StaleRound")
      else .ok { s with lastConsumerPrice := s.answer }
  | .advanceTime dt =>
      .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Global Chainlink OCR2 BFT quorum, answer bounds, timestamp, and round completeness invariant. -/
def ChainlinkGlobalInv (s : ChainlinkWorld) : Prop :=
  s.fParam > 0 ∧
  s.numOracles > 3 * s.fParam ∧
  s.numOracles ≤ maxNumOracles ∧
  s.minAnswer ≤ s.maxAnswer ∧
  s.minAnswer ≤ s.answer ∧
  s.answer ≤ s.maxAnswer ∧
  s.updatedAt ≤ s.blockTimestamp ∧
  s.answeredInRound = s.roundId

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {t : RuntimeResult α} {v : α}
    (h : (if c then (Except.error e : RuntimeResult α) else t) = .ok v) :
    ¬ c ∧ t = .ok v := by
  split at h
  · contradiction
  · exact ⟨‹¬ c›, h⟩

private theorem clampAnswer_bounds (minA maxA p : Nat) (h : minA ≤ maxA) :
    minA ≤ clampAnswer minA maxA p ∧ clampAnswer minA maxA p ≤ maxA := by
  unfold clampAnswer
  omega

/-- Every valid `transmit` strictly increments `roundId` (`s'.roundId = s.roundId + 1`)
    and clamps `answer` inside `[minAnswer, maxAnswer]`. -/
theorem stepTransmit_round_strictly_increases (s s' : ChainlinkWorld) (medianPrice numSigs : Nat)
    (hStep : stepTransmit s (.transmit medianPrice numSigs) = .ok s') :
    s'.roundId = s.roundId + 1 ∧
    s.roundId < s'.roundId ∧
    s'.minAnswer ≤ s'.answer ∧
    s'.answer ≤ s'.maxAnswer := by
  simp only [stepTransmit] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hBounds, hStep⟩
  injection hStep with hEq; subst hEq
  have hB : s.minAnswer ≤ s.maxAnswer := by omega
  have hClamp := clampAnswer_bounds s.minAnswer s.maxAnswer medianPrice hB
  dsimp
  exact ⟨rfl, by omega, hClamp.1, hClamp.2⟩

/-- `stepTransmit` preserves `ChainlinkGlobalInv` and monotonicity `s.roundId ≤ s'.roundId`. -/
theorem stepTransmit_preserves_inv (s : ChainlinkWorld) (act : TransmitAction) (s' : ChainlinkWorld)
    (hInv : ChainlinkGlobalInv s) (hStep : stepTransmit s act = .ok s') :
    ChainlinkGlobalInv s' ∧ s.roundId ≤ s'.roundId := by
  rcases hInv with ⟨hf, h3f, hMax, hMinMax, hLo, hHi, hTs, hRnd⟩
  cases act with
  | transmit medianPrice numSigs =>
      simp only [stepTransmit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hClamp := clampAnswer_bounds s.minAnswer s.maxAnswer medianPrice hMinMax
      dsimp [ChainlinkGlobalInv]
      exact ⟨⟨hf, h3f, hMax, hMinMax, hClamp.1, hClamp.2, Nat.le_refl _, rfl⟩, by omega⟩
  | setConfig n f =>
      simp only [stepTransmit] at hStep
      rcases ite_err_eq_ok hStep with ⟨hNMax, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hF0, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hN3F, hStep⟩
      injection hStep with hEq; subst hEq
      have hf' : f > 0 := by
        cases f with
        | zero => simp at hF0
        | succ k => omega
      dsimp [ChainlinkGlobalInv]
      exact ⟨⟨hf', by omega, by omega, hMinMax, hLo, hHi, hTs, hRnd⟩, Nat.le_refl _⟩

/-- `stepConsumerRead` preserves `ChainlinkGlobalInv` and leaves `roundId` unchanged. -/
theorem stepConsumerRead_preserves_inv (s : ChainlinkWorld) (act : ConsumerAction) (s' : ChainlinkWorld)
    (hInv : ChainlinkGlobalInv s) (hStep : stepConsumerRead s act = .ok s') :
    ChainlinkGlobalInv s' ∧ s.roundId ≤ s'.roundId := by
  rcases hInv with ⟨hf, h3f, hMax, hMinMax, hLo, hHi, hTs, hRnd⟩
  cases act with
  | readNaive =>
      simp only [stepConsumerRead] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨⟨hf, h3f, hMax, hMinMax, hLo, hHi, hTs, hRnd⟩, Nat.le_refl _⟩
  | readHardened =>
      simp only [stepConsumerRead] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨⟨hf, h3f, hMax, hMinMax, hLo, hHi, hTs, hRnd⟩, Nat.le_refl _⟩
  | advanceTime dt =>
      simp only [stepConsumerRead] at hStep
      injection hStep with hEq; subst hEq
      dsimp [ChainlinkGlobalInv]
      exact ⟨⟨hf, h3f, hMax, hMinMax, hLo, hHi, by omega, hRnd⟩, Nat.le_refl _⟩

/-- **Theorem 1 (Wrapper-Free Composed Inductive Invariant — Round Completeness & Answer Bounds)**:
    For any initial state satisfying `ChainlinkGlobalInv`, arbitrary interleaving of raw `stepTransmit`
    and `stepConsumerRead` preserves `ChainlinkGlobalInv` (BFT quorum `n > 3f`, `minAnswer ≤ answer ≤ maxAnswer`,
    `updatedAt ≤ blockTimestamp`, `answeredInRound = roundId`) via `compose2_inductive_invariant`. -/
theorem chainlink_round_and_bounds_inductive (init : ChainlinkWorld → Prop)
    (hInit : ∀ s, init s → ChainlinkGlobalInv s) :
    ∀ s, Reachable (compose2 init stepTransmit stepConsumerRead) s → ChainlinkGlobalInv s :=
  compose2_inductive_invariant init ChainlinkGlobalInv stepTransmit stepConsumerRead hInit
    (fun s a s' hInv hStep => (stepTransmit_preserves_inv s a s' hInv hStep).1)
    (fun s a s' hInv hStep => (stepConsumerRead_preserves_inv s a s' hInv hStep).1)

/-- Concrete LUNA/UST-style crash witness: `minAnswer = $0.10` (`10_000_000`), `maxAnswer = $1000`,
    10 oracles with `f = 3` (`10 > 3 * 3`), 1-hour heartbeat (`staleThreshold = 3600`). -/
def witnessCrashInit : ChainlinkWorld :=
  { roundId := 1, answer := 8_000_000_000, answeredInRound := 1, updatedAt := 1000,
    minAnswer := 10_000_000, maxAnswer := 100_000_000_000,
    numOracles := 10, fParam := 3, blockTimestamp := 1000, staleThreshold := 3600,
    lastConsumerPrice := 8_000_000_000 }

/-- **Theorem 2 (Machine-Checked Real Seam Counterexample — `minAnswer` Floor + Stale Heartbeat)**:
    During a real market crash (`truePrice = 100_000` = `$0.001 < minAnswer = $0.10`):
    1. A valid quorum `transmit` (`numSigs = 4 = f + 1`) clamps `answer = minAnswer = 10_000_000` (100x above `truePrice`),
       while `roundId` strictly increases (`1 → 2`).
    2. After `advanceTime 7200` (`blockTimestamp - updatedAt = 7200 > staleThreshold = 3600`),
       a naive lending consumer (`readNaive`) STILL succeeds and accepts `lastConsumerPrice = 10_000_000`
       (both circuit-breaker-clamped AND stale), valuing 1,000 collateral units at 100x true market value!
    3. A hardened consumer (`readHardened`) reverts on both the clamped price (`AnswerAtCircuitBreaker`)
       and a non-clamped stale price (`StalePrice`). -/
theorem counterexample_chainlink_min_answer_and_stale_seam :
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
      stepConsumerRead sStale .readHardened = .error (.Revert "StalePrice") := by
  refine ⟨
    { witnessCrashInit with roundId := 2, answer := 10_000_000, answeredInRound := 2, updatedAt := 1000 },
    { witnessCrashInit with roundId := 2, answer := 10_000_000, answeredInRound := 2, updatedAt := 1000,
                            blockTimestamp := 8200 },
    { witnessCrashInit with roundId := 2, answer := 10_000_000, answeredInRound := 2, updatedAt := 1000,
                            blockTimestamp := 8200, lastConsumerPrice := 10_000_000 },
    { witnessCrashInit with blockTimestamp := 8200 },
    ?_, rfl, rfl, rfl, by decide, rfl, by decide, rfl, rfl, by decide, rfl, rfl, rfl⟩
  simp [ChainlinkGlobalInv, witnessCrashInit, maxNumOracles]

end Evm.Protocols.Chainlink
