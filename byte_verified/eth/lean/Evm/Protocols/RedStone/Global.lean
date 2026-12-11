/-
  Evm/Protocols/RedStone/Global.lean — Formal Verification of RedStone Oracles (Calldata Pull Oracle)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next125/redstone/packages/evm-connector/contracts/`):
    - `core/RedstoneConsumerBase.sol`        (lines 40-67, 87-156, 174-297, 310-331)
    - `core/RedstoneConsumerNumericBase.sol` (lines 26-35, 49-58, 74-81)
    - `core/RedstoneDefaultsLib.sol`         (lines 12-13, 18-38)
    - `libs/NumericArrayLib.sol`             (lines 15-56)

  Composes raw calldata validation (`stepValidate`) and consumer config (`stepConfig`)
  via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.RedStone

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

/-- RedStone default timestamp tolerance constants (`RedstoneDefaultsLib.sol:12-13`). -/
def DEFAULT_MAX_DATA_TIMESTAMP_DELAY_SECONDS : Nat := 180 -- 3 minutes
def DEFAULT_MAX_DATA_TIMESTAMP_AHEAD_SECONDS : Nat := 60  -- 1 minute

/-- Global RedStone Pull-Oracle consumer state (`RedstoneConsumerBase.sol:40-67, 87-156, 310-331`,
    `RedstoneDefaultsLib.sol:12-38`). Timestamps are in seconds (`receivedTimestampMs / 1000`). -/
structure RedStoneWorld where
  uniqueSignersThreshold : Nat
  validSignersCount      : Nat
  dataPackageTimestamp   : Nat
  blockTimestamp         : Nat
  maxDataAgeSec          : Nat
  maxFutureSkewSec       : Nat
  aggregatedPrice        : Nat
  deriving DecidableEq, Repr

/-! ### Verbatim Median Aggregation (`RedstoneDefaultsLib.sol:36-38`, `NumericArrayLib.sol:15-56`) -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortNat xs)

/-- `NumericArrayLib.pickMedian(uint256[] memory arr)` (`NumericArrayLib.sol:15-30`):
    sorts ascending; returns average of middle pair for even lengths, middle element for odd. -/
def aggregateValues (vals : List Nat) : Nat :=
  let sorted := sortNat vals
  let len := sorted.length
  let mid := len / 2
  if len == 0 then 0
  else if len % 2 == 0 then
    let a := sorted[mid - 1]?.getD 0
    let b := sorted[mid]?.getD 0
    (a + b) / 2
  else
    sorted[mid]?.getD 0

/-- `RedstoneDefaultsLib.validateTimestamp` (`RedstoneDefaultsLib.sol:18-34`) predicate in seconds. -/
def timestampInWindow (pkgTsSec blockTs maxAge maxFuture : Nat) : Prop :=
  if blockTs < pkgTsSec then
    pkgTsSec - blockTs ≤ maxFuture
  else
    blockTs - pkgTsSec ≤ maxAge

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive ValidateAction where
  /-- Verbatim `RedstoneConsumerNumericBase.getOracleNumericValueFromTxMsg` (`:26-58`) +
      `RedstoneConsumerBase._securelyExtractOracleValuesAndTimestampFromTxMsg` (`:87-156, 310-331`) +
      `RedstoneDefaultsLib.validateTimestamp` (`:18-34`). -/
  | extractAndValidate (txBlockTs : Nat) (pkgTsMs : Nat) (uniqueSigners : Nat) (values : List Nat)
  deriving DecidableEq, Repr

inductive ConfigAction where
  /-- Consumer contract configuration of `getUniqueSignersThreshold` (`:56`) and
      `validateTimestamp` window bounds (`:48-50`, `RedstoneDefaultsLib.sol:12-13`). -/
  | updateConfig (newThreshold newMaxAge newMaxFuture : Nat)
  deriving DecidableEq, Repr

/-- Raw calldata extraction, signer-threshold, timestamp-window, and median validation. -/
def stepValidate (s : RedStoneWorld) (act : ValidateAction) : RuntimeResult RedStoneWorld :=
  match act with
  | .extractAndValidate txBlockTs pkgTsMs uniqueSigners values =>
      if txBlockTs < s.blockTimestamp then
        .error (.Revert "BlockTimestampNonMonotonic")
      else if pkgTsMs == 0 then
        .error (.Revert "DataTimestampCannotBeZero") -- `RedstoneConsumerBase.sol:130-132`
      else
        let pkgTsSec := pkgTsMs / 1000 -- `RedstoneDefaultsLib.sol:25`
        if pkgTsSec == 0 then
          .error (.Revert "DataTimestampCannotBeZero")
        else if uniqueSigners < s.uniqueSignersThreshold then
          .error (.Revert "InsufficientNumberOfUniqueSigners") -- `RedstoneConsumerBase.sol:318-322`
        else if values.length < s.uniqueSignersThreshold then
          .error (.Revert "CanNotPickMedianOfEmptyArray") -- `NumericArrayLib.sol:19-21`
        else if txBlockTs < pkgTsSec then
          if pkgTsSec - txBlockTs > s.maxFutureSkewSec then
            .error (.Revert "TimestampFromTooLongFuture") -- `RedstoneDefaultsLib.sol:27-30`
          else
            .ok { s with
              blockTimestamp := txBlockTs
              dataPackageTimestamp := pkgTsSec
              validSignersCount := uniqueSigners
              aggregatedPrice := aggregateValues values }
        else if txBlockTs - pkgTsSec > s.maxDataAgeSec then
          .error (.Revert "TimestampIsTooOld") -- `RedstoneDefaultsLib.sol:31-33`
        else
          .ok { s with
            blockTimestamp := txBlockTs
            dataPackageTimestamp := pkgTsSec
            validSignersCount := uniqueSigners
            aggregatedPrice := aggregateValues values }

/-- Raw consumer config update (stateless pull oracle clears transient extraction snapshot). -/
def stepConfig (s : RedStoneWorld) (act : ConfigAction) : RuntimeResult RedStoneWorld :=
  match act with
  | .updateConfig newThreshold newMaxAge newMaxFuture =>
      if newThreshold == 0 || newThreshold > 256 then
        .error (.Revert "InvalidUniqueSignersThreshold") -- `uint8` signer bitmap (`:40, 56`)
      else if newMaxAge == 0 then
        .error (.Revert "InvalidMaxDataAge")
      else
        .ok { s with
          uniqueSignersThreshold := newThreshold
          maxDataAgeSec := newMaxAge
          maxFutureSkewSec := newMaxFuture
          dataPackageTimestamp := 0
          validSignersCount := 0
          aggregatedPrice := 0 }

/-! ### Global Invariant & Wrapper-Free Composition -/

/-- **RedStone Global Invariant**:
    1. `1 ≤ uniqueSignersThreshold ≤ 256` (fits `BitmapLib` 256-bit signer bitmap, `:40, 267`).
    2. `maxDataAgeSec > 0`.
    3. Whenever a calldata package has been validated (`dataPackageTimestamp > 0`),
       `validSignersCount ≥ uniqueSignersThreshold` AND
       `timestampInWindow dataPackageTimestamp blockTimestamp maxDataAgeSec maxFutureSkewSec`. -/
def RedStoneGlobalInv (s : RedStoneWorld) : Prop :=
  1 ≤ s.uniqueSignersThreshold ∧
  s.uniqueSignersThreshold ≤ 256 ∧
  s.maxDataAgeSec > 0 ∧
  (s.dataPackageTimestamp > 0 →
    s.validSignersCount ≥ s.uniqueSignersThreshold ∧
    timestampInWindow s.dataPackageTimestamp s.blockTimestamp s.maxDataAgeSec s.maxFutureSkewSec)

def redstoneSystem (init : RedStoneWorld → Prop) :
    EvmSystem RedStoneWorld (Action2 ValidateAction ConfigAction) :=
  compose2 init stepValidate stepConfig

theorem stepValidate_preserves_inv (s : RedStoneWorld) (act : ValidateAction) (s' : RedStoneWorld)
    (hInv : RedStoneGlobalInv s) (hStep : stepValidate s act = .ok s') : RedStoneGlobalInv s' := by
  rcases hInv with ⟨hLo, hHi, hAge, _⟩
  cases act with
  | extractAndValidate txBlockTs pkgTsMs uniqueSigners values =>
      simp only [stepValidate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSig, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hFut : txBlockTs < pkgTsMs / 1000
      · simp only [hFut, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨hSkew, hStep⟩
        injection hStep with hEq; subst hEq
        refine ⟨hLo, hHi, hAge, fun _ => ⟨by dsimp; omega, ?_⟩⟩
        unfold timestampInWindow; dsimp; simp only [hFut, ↓reduceIte]; omega
      · simp only [hFut, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨hOld, hStep⟩
        injection hStep with hEq; subst hEq
        refine ⟨hLo, hHi, hAge, fun _ => ⟨by dsimp; omega, ?_⟩⟩
        unfold timestampInWindow; dsimp; simp only [hFut, ↓reduceIte]; omega

theorem stepConfig_preserves_inv (s : RedStoneWorld) (act : ConfigAction) (s' : RedStoneWorld)
    (_hInv : RedStoneGlobalInv s) (hStep : stepConfig s act = .ok s') : RedStoneGlobalInv s' := by
  cases act with
  | updateConfig newThreshold newMaxAge newMaxFuture =>
      simp only [stepConfig] at hStep
      rcases ite_err_eq_ok hStep with ⟨hThr, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAge, hStep⟩
      injection hStep with hEq; subst hEq
      have hThrBounds : 1 ≤ newThreshold ∧ newThreshold ≤ 256 := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hThr
        omega
      have hAgePos : newMaxAge > 0 := by
        simp only [beq_iff_eq] at hAge; omega
      exact ⟨hThrBounds.1, hThrBounds.2, hAgePos, fun h0 => by simp at h0⟩

/-- **Signer Threshold & Timestamp Window Conservation Theorem**:
    `RedStoneGlobalInv` holds inductively across all reachable interleavings of
    `stepValidate` and `stepConfig` (zero wrapper guards). -/
theorem redstone_threshold_and_timestamp_inductive (init : RedStoneWorld → Prop)
    (hInit : ∀ s, init s → RedStoneGlobalInv s) :
    ∀ s, Reachable (redstoneSystem init) s → RedStoneGlobalInv s :=
  compose2_inductive_invariant init RedStoneGlobalInv stepValidate stepConfig
    hInit stepValidate_preserves_inv stepConfig_preserves_inv

/-! ### Machine-Checked Counterexample (3-Minute Timestamp Window Cherry-Pick & Replay Seam) -/

def witnessRedStoneInit : RedStoneWorld := {
  uniqueSignersThreshold := 3
  validSignersCount      := 0
  dataPackageTimestamp   := 0
  blockTimestamp         := 1000
  maxDataAgeSec          := DEFAULT_MAX_DATA_TIMESTAMP_DELAY_SECONDS -- 180s (3 min)
  maxFutureSkewSec       := DEFAULT_MAX_DATA_TIMESTAMP_AHEAD_SECONDS -- 60s  (1 min)
  aggregatedPrice        := 0 }

theorem witnessRedStoneInit_valid : RedStoneGlobalInv witnessRedStoneInit :=
  ⟨by decide, by decide, by decide, fun h => by simp [witnessRedStoneInit] at h⟩

/-- **Counterexample — 3-Minute Timestamp Window Cherry-Pick & Non-Monotonic Replay Seam**
    (`RedstoneDefaultsLib.sol:12, 18-34`, `RedstoneConsumerNumericBase.sol:49-58`):
    1. At `blockTimestamp = 1000`, a fresh package (`t = 1000s = 1_000_000 ms`) from 3 signers
       reporting `$2,800` validates cleanly (`sFresh.aggregatedPrice = 2800_00000000`).
    2. Even AFTER `sFresh` is validated, an arbitrageur can selectively replay an older signed
       package from `t = 820s = 820_000 ms` (180s = 3 minutes stale, `$3,000`) at the same
       `blockTimestamp = 1000`: because `(1000 - 820) = 180 ≤ 180` and `RedstoneConsumerBase`
       stores no monotonic `lastTimestamp`, `stepValidate` accepts it (`sStale.aggregatedPrice = 3000_00000000`),
       yielding a `$200` (`7.1%`) latency-arbitrage spread while `RedStoneGlobalInv sStale` still holds.
    3. One second older (`819_000 ms`, 181s stale) reverts with `TimestampIsTooOld`. -/
theorem counterexample_redstone_timestamp_window_cherrypick_seam :
    ∃ sFresh sStale,
      RedStoneGlobalInv witnessRedStoneInit ∧
      stepValidate witnessRedStoneInit
        (.extractAndValidate 1000 1_000_000 3 [2800_00000000, 2800_00000000, 2800_00000000]) = .ok sFresh ∧
      sFresh.dataPackageTimestamp = 1000 ∧
      sFresh.aggregatedPrice = 2800_00000000 ∧
      stepValidate sFresh
        (.extractAndValidate 1000 820_000 3 [3000_00000000, 3000_00000000, 3000_00000000]) = .ok sStale ∧
      RedStoneGlobalInv sStale ∧
      sStale.dataPackageTimestamp < sFresh.dataPackageTimestamp ∧
      sFresh.blockTimestamp - sStale.dataPackageTimestamp = DEFAULT_MAX_DATA_TIMESTAMP_DELAY_SECONDS ∧
      sStale.aggregatedPrice > sFresh.aggregatedPrice ∧
      stepValidate sFresh
        (.extractAndValidate 1000 819_000 3 [3000_00000000, 3000_00000000, 3000_00000000]) =
        .error (.Revert "TimestampIsTooOld") := by
  let sFresh : RedStoneWorld := { witnessRedStoneInit with
    blockTimestamp := 1000, dataPackageTimestamp := 1000
    validSignersCount := 3, aggregatedPrice := 2800_00000000 }
  let sStale : RedStoneWorld := { sFresh with
    blockTimestamp := 1000, dataPackageTimestamp := 820
    validSignersCount := 3, aggregatedPrice := 3000_00000000 }
  refine ⟨sFresh, sStale, witnessRedStoneInit_valid, rfl, rfl, rfl, rfl, ?_,
    by decide, by decide, by decide, rfl⟩
  exact ⟨by decide, by decide, by decide, fun _ => ⟨by decide, by unfold timestampInWindow; decide⟩⟩

end Evm.Protocols.RedStone
