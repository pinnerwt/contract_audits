/-
  Evm/Ecosystem/FrontierLaws.lean — Universal First-Principles EVM DeFi Laws (Laws X–XIV)

  Extends `Evm.Ecosystem.FirstPrinciples` (Laws I–IX) to cover the remaining major
  multi-million-dollar DeFi / smart-contract / VM exploit classes (2020–2026):

    10. **Law X (`AuthorityConfinement`)**:
        No confused-deputy arbitrary `(target, calldata)` execution on contracts holding user
        ERC-20 approvals or custodied funds (`Li.Fi $11.6M`, `Transit Swap $23M`, `ParaSwap/Socket`),
        no `msg.value` reuse inside `multicall` loops, and no ERC-2771 `_msgSender()` suffix
        spoofing via `multicall(delegatecall)` (`Thirdweb`).

    11. **Law XI (`OracleIntegrity`)**:
        Multi-block freshness (`now - updatedAt ≤ maxHeartbeat`), Chainlink circuit-breaker bounds
        (`minAnswer < price < maxAnswer`, LUNA `$0.10` clamp), L2 sequencer uptime + grace period,
        peg-agnostic valuation (no hardcoded `1:1` for depeggable assets like SVB USDC `$0.87`),
        and no borrowing against unrealized thin-market PnL (`Mango Markets $114M`).

    12. **Law XII (`BoundaryAndBitSafety`)**:
        Piecewise / CLMM tick-crossing involution (`crossRight` then `crossLeft` preserves active
        liquidity, `KyberSwap Elastic $48.8M`), zero silent bit-shift / narrowing-cast wrap
        (`Cetus $223M` `checked_shlw`, unsafe `uint256 → uint128`), and empty-state (`totalSupply == 0`)
        first-depositor donation resilience (`Sonne $20M`, `Hundred $7.4M`).

    13. **Law XIII (`RewardAndGovSnapshot`)**:
        Share transfers checkpoint reward indices for both sender and receiver (no infinite
        double-claim), discrete yield/reward distributions resist single-block deposit-harvest-withdraw
        sandwiching (`Penpie $27M`, `Harvest $34M`), governance voting weight strictly uses past-block
        snapshots (`getPastVotes(b - 1)`, `Beanstalk $182M`), and proposal targets are codehash-pinned
        (`Tornado Cash` metamorphic `CREATE2`).

    14. **Law XIV (`VmStorageAndTokenSafety`)**:
        Unified reentrancy-lock storage slot across all critical entry points (`Curve/Vyper $70M`),
        clean transient storage (`EIP-1153` `TSTORE`) reset before exit, no double-entrypoint token
        sweep (`Compound/TrueUSD`), and batch/queue liveness isolated from a single blacklisted
        or reverting recipient (`USDC/USDT` blacklist DoS).
-/

import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.ExtendedLaws

namespace Evm.Ecosystem.FirstPrinciples

open Evm.Vm
open Evm.Runtime

/-! ### Law X: Authority Confinement (Confused Deputy, Calldata Injection & Multicall Safety) -/

structure ExternalCallSpec where
  target             : Address
  selector           : Nat
  isAllowlisted      : Bool
  isCustodiedOrToken : Bool
  deriving DecidableEq, Repr

/-- **Law X.A (`CallTargetSafe`)**: Any contract holding user approvals (`allowance > 0`) or
    custodied vault assets MUST ONLY invoke allowlisted `(target, selector)` pairs and NEVER
    allow user-supplied calls targeting approved ERC-20 tokens / Permit2 / self (`Li.Fi $11.6M`). -/
def CallTargetSafe (calls : List ExternalCallSpec) : Prop :=
  ∀ c ∈ calls, c.isAllowlisted = true ∧ c.isCustodiedOrToken = false

theorem not_callTargetSafe_of_witness {calls : List ExternalCallSpec} {c : ExternalCallSpec}
    (hMem : c ∈ calls) (hBad : c.isAllowlisted = false ∨ c.isCustodiedOrToken = true) :
    ¬ CallTargetSafe calls := by
  intro h
  have ⟨hA, hT⟩ := h c hMem
  rcases hBad with hF | hTr
  · rw [hF] at hA; contradiction
  · rw [hTr] at hT; contradiction

/-- **Law X.B (`MulticallValueConservation`)**: Across `n` subcalls in a `payable multicall`,
    total native `msg.value` credited MUST NOT exceed the single transaction `msgValue`! -/
def MulticallValueConservation (credited : Nat → Nat → Nat) : Prop :=
  ∀ msgValue nSubcalls, credited msgValue nSubcalls ≤ msgValue

theorem not_multicallValueConservation_of_witness {credited : Nat → Nat → Nat}
    (msgValue nSubcalls : Nat) (hDouble : credited msgValue nSubcalls > msgValue) :
    ¬ MulticallValueConservation credited := by
  intro h
  have := h msgValue nSubcalls
  omega

/-- **Law X.C (`NoErc2771MulticallSpoof`)**: A contract parsing ERC-2771 trusted-forwarder
    calldata suffixes MUST NOT expose arbitrary `delegatecall` multicall forwarding raw `msg.data`
    without stripping/preserving the original `_msgSender()`. -/
def NoErc2771MulticallSpoof (hasErc2771 hasRawDelegateMulticall : Bool) : Prop :=
  ¬ (hasErc2771 = true ∧ hasRawDelegateMulticall = true)

/-! ### Law XI: Oracle Integrity (Freshness, Circuit-Breaker Bounds, L2 Sequencer & Peg-Agnosticism) -/

structure EvmOracleSample where
  price           : Nat
  updatedAt       : Nat
  blockTimestamp  : Nat
  minAnswer       : Nat
  maxAnswer       : Nat
  sequencerUp     : Bool
  seqStartedAt    : Nat
  deriving DecidableEq, Repr

/-- **Law XI.A (`OracleFeedSound`)**: Every accepted price feed reading must enforce staleness
    (`blockTimestamp - updatedAt ≤ maxHeartbeat`), Chainlink bounds (`minAnswer < price < maxAnswer`),
    and L2 sequencer liveness + post-restart grace period. -/
def OracleFeedSound (accept : EvmOracleSample → Bool) (maxHeartbeat gracePeriod : Nat) : Prop :=
  ∀ o, accept o = true →
    o.blockTimestamp ≥ o.updatedAt ∧
    o.blockTimestamp - o.updatedAt ≤ maxHeartbeat ∧
    o.minAnswer < o.price ∧ o.price < o.maxAnswer ∧
    o.sequencerUp = true ∧
    o.blockTimestamp ≥ o.seqStartedAt ∧
    o.blockTimestamp - o.seqStartedAt ≥ gracePeriod

theorem not_oracleFeedSound_of_witness {accept : EvmOracleSample → Bool} {maxHeartbeat gracePeriod : Nat}
    (o : EvmOracleSample) (hAcc : accept o = true)
    (hBad : ¬ (o.blockTimestamp ≥ o.updatedAt ∧ o.blockTimestamp - o.updatedAt ≤ maxHeartbeat ∧
               o.minAnswer < o.price ∧ o.price < o.maxAnswer ∧ o.sequencerUp = true ∧
               o.blockTimestamp ≥ o.seqStartedAt ∧ o.blockTimestamp - o.seqStartedAt ≥ gracePeriod)) :
    ¬ OracleFeedSound accept maxHeartbeat gracePeriod := by
  intro h
  exact hBad (h o hAcc)

/-- **Law XI.B (`NoHardcodedPegOvervaluation`)**: Protocol collateral valuation `protocolVal(mktPrice)`
    must not exceed `mktPrice + maxDev` during a stablecoin/LST depeg (`USDC $0.87`). -/
def NoHardcodedPegOvervaluation (protocolVal : Nat → Nat) (maxDev : Nat) : Prop :=
  ∀ mktPrice, protocolVal mktPrice ≤ mktPrice + maxDev

theorem not_noHardcodedPegOvervaluation_of_witness {protocolVal : Nat → Nat} {maxDev : Nat}
    (mktPrice : Nat) (hOver : protocolVal mktPrice > mktPrice + maxDev) :
    ¬ NoHardcodedPegOvervaluation protocolVal maxDev := by
  intro h
  have := h mktPrice
  omega

/-- **Law XI.C (`NoUnrealizedPnlBorrow`)**: Maximum borrowable collateral value cannot exceed
    realized backed collateral value (`Mango Markets $114M`). -/
def NoUnrealizedPnlBorrow {S : Type}
    (borrowLimit : S → Nat) (realizedCollateral : S → Nat) (reachable : S → Prop) : Prop :=
  ∀ s, reachable s → borrowLimit s ≤ realizedCollateral s

/-! ### Law XII: Boundary & Bit-Width Safety (CLMM Tick Involution, Bit-Shift Overflow & Empty-Pool Resilience) -/

/-- **Law XII.A (`TickCrossingInvolution`)**: Crossing a CLMM/piecewise tick boundary in one
    direction and immediately crossing back must restore active liquidity (`KyberSwap Elastic $48.8M`). -/
def TickCrossingInvolution {S : Type}
    (valid : S → Prop) (crossRight crossLeft : S → RuntimeResult S) (activeLiq : S → Nat) : Prop :=
  ∀ s s1 s2, valid s → crossRight s = .ok s1 → crossLeft s1 = .ok s2 → activeLiq s2 = activeLiq s

theorem not_tickCrossingInvolution_of_witness {S : Type}
    {valid : S → Prop} {crossRight crossLeft : S → RuntimeResult S} {activeLiq : S → Nat}
    (s s1 s2 : S) (hVal : valid s) (hR : crossRight s = .ok s1) (hL : crossLeft s1 = .ok s2)
    (hDrift : activeLiq s2 ≠ activeLiq s) :
    ¬ TickCrossingInvolution valid crossRight crossLeft activeLiq := by
  intro h
  exact hDrift (h s s1 s2 hVal hR hL)

/-- **Law XII.B (`BitShiftNoSilentWrap`)**: Any checked bit-shift or narrowing downcast helper
    `checkedOp` with modulus `2^W` MUST NEVER return `.ok y` when the exact value `exactOp x ≥ modulus`
    (`Cetus $223M` `checked_shlw` wrong bitmask, unsafe `uint256 → uint128`). -/
def BitShiftNoSilentWrap (checkedOp : Nat → RuntimeResult Nat) (exactOp : Nat → Nat) (modulus : Nat) : Prop :=
  ∀ x y, checkedOp x = .ok y → exactOp x < modulus ∧ y = exactOp x

theorem not_bitShiftNoSilentWrap_of_witness
    {checkedOp : Nat → RuntimeResult Nat} {exactOp : Nat → Nat} {modulus : Nat}
    (x y : Nat) (hOk : checkedOp x = .ok y) (hBad : exactOp x ≥ modulus ∨ y ≠ exactOp x) :
    ¬ BitShiftNoSilentWrap checkedOp exactOp modulus := by
  intro h
  have ⟨hLt, hEq⟩ := h x y hOk
  rcases hBad with hGe | hNe
  · omega
  · exact hNe hEq

/-- **Law XII.C (`EmptyStateDonationResilient`)**: From an empty pool (`totalSupply = 0`), after
    any initial deposit `d0` and direct donation `don`, an honest deposit `amt ≥ minDeposit` must
    mint strictly positive shares (`> 0`, preventing `Sonne $20M` / `Hundred $7.4M`). -/
def EmptyStateDonationResilient
    (mintAfterDonation : Nat → Nat → Nat → Nat) (minDeposit : Nat) : Prop :=
  ∀ d0 don amt, d0 > 0 → amt ≥ minDeposit → mintAfterDonation d0 don amt > 0

theorem not_emptyStateDonationResilient_of_witness
    {mintAfterDonation : Nat → Nat → Nat → Nat} {minDeposit : Nat}
    (d0 don amt : Nat) (hD0 : d0 > 0) (hMin : amt ≥ minDeposit)
    (hZero : mintAfterDonation d0 don amt = 0) :
    ¬ EmptyStateDonationResilient mintAfterDonation minDeposit := by
  intro h
  have := h d0 don amt hD0 hMin
  omega

/-! ### Law XIII: Reward Index Consistency & Governance Snapshot Integrity -/

/-- **Law XIII.A (`TransferCheckpointsRewards`)**: A zero-time share transfer from `a` to `b`
    MUST NOT increase combined claimable rewards `claimable a + claimable b`. -/
def TransferCheckpointsRewards {S : Type}
    (valid : S → Prop) (transfer : S → Address → Address → Nat → RuntimeResult S)
    (claimable : S → Address → Nat) : Prop :=
  ∀ s a b amt s', valid s → a ≠ b → transfer s a b amt = .ok s' →
    claimable s' a + claimable s' b ≤ claimable s a + claimable s b

theorem not_transferCheckpointsRewards_of_witness {S : Type}
    {valid : S → Prop} {transfer : S → Address → Address → Nat → RuntimeResult S}
    {claimable : S → Address → Nat}
    (s : S) (a b : Address) (amt : Nat) (s' : S)
    (hVal : valid s) (hNe : a ≠ b) (hTx : transfer s a b amt = .ok s')
    (hInflated : claimable s' a + claimable s' b > claimable s a + claimable s b) :
    ¬ TransferCheckpointsRewards valid transfer claimable := by
  intro h
  have := h s a b amt s' hVal hNe hTx
  omega

/-- **Law XIII.B (`NoDiscreteRewardSandwich`)**: Entering with `amt` immediately before a discrete
    yield/reward distribution and exiting in the same block must yield `≤ 0` net capture (`Penpie $27M`). -/
def NoDiscreteRewardSandwich {S : Type}
    (valid : S → Prop) (sandwichNetGain : S → Nat → Int) : Prop :=
  ∀ s amt, valid s → amt > 0 → sandwichNetGain s amt ≤ 0

theorem not_noDiscreteRewardSandwich_of_witness {S : Type}
    {valid : S → Prop} {sandwichNetGain : S → Nat → Int}
    (s : S) (amt : Nat) (hVal : valid s) (hPos : amt > 0) (hGain : sandwichNetGain s amt > 0) :
    ¬ NoDiscreteRewardSandwich valid sandwichNetGain := by
  intro h
  have := h s amt hVal hPos
  omega

/-- **Law XIII.C (`GovSnapshotAndCodehashPinned`)**: Governance voting weight at block `b` must
    use a past block (`snapshotBlock < b`, `Beanstalk $182M`) and proposal execution must assert
    unchanged target `EXTCODEHASH` (`Tornado Cash` metamorphic `CREATE2`). -/
def GovSnapshotAndCodehashPinned
    (voteBlock snapshotBlock proposedCodehash execCodehash : Nat) : Prop :=
  snapshotBlock < voteBlock ∧ execCodehash = proposedCodehash

/-! ### Law XIV: VM, Storage-Slot & Adversarial-Token Safety -/

/-- **Law XIV.A (`ReentrancySlotUnified`)**: All critical-section entry points sharing mutable
    vault state must guard on the exact same storage/transient slot (`Curve/Vyper $70M`). -/
def ReentrancySlotUnified (slotOf : Nat → Nat) (fnIds : List Nat) : Prop :=
  ∀ i ∈ fnIds, ∀ j ∈ fnIds, slotOf i = slotOf j

theorem not_reentrancySlotUnified_of_witness {slotOf : Nat → Nat} {fnIds : List Nat}
    (i j : Nat) (hi : i ∈ fnIds) (hj : j ∈ fnIds) (hNe : slotOf i ≠ slotOf j) :
    ¬ ReentrancySlotUnified slotOf fnIds := by
  intro h
  exact hNe (h i hi j hj)

/-- **Law XIV.B (`NoDoubleEntrypointSweep`)**: Any `sweepToken(t)` helper must reject any token
    address `t` that aliases a core reserve token's underlying balance (`Compound/TrueUSD`). -/
def NoDoubleEntrypointSweep (canSweep : Address → Bool) (aliasesReserve : Address → Bool) : Prop :=
  ∀ t, aliasesReserve t = true → canSweep t = false

theorem not_noDoubleEntrypointSweep_of_witness {canSweep aliasesReserve : Address → Bool}
    (t : Address) (hAlias : aliasesReserve t = true) (hSweep : canSweep t = true) :
    ¬ NoDoubleEntrypointSweep canSweep aliasesReserve := by
  intro h
  have := h t hAlias
  rw [hSweep] at this
  contradiction

/-- **Law XIV.C (`BlacklistIsolatedLiveness`)**: A single blacklisted/reverting address `badUser`
    in a batch or queue must not prevent honest user `goodUser` from settling/claiming. -/
def BlacklistIsolatedLiveness {S : Type}
    (isBlocked : S → Address → Bool) (canGoodUserSettle : S → Address → Prop) : Prop :=
  ∀ s badUser goodUser, isBlocked s badUser = true → isBlocked s goodUser = false →
    canGoodUserSettle s goodUser

end Evm.Ecosystem.FirstPrinciples
