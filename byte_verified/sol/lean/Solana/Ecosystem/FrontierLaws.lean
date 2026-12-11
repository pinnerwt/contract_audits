/-
  Solana/Ecosystem/FrontierLaws.lean — Universal First-Principles Solana DeFi Laws (Laws X–XIV)

  Extends `Solana.Ecosystem.FirstPrinciples` (Laws I–IX) to cover the remaining major
  multi-million-dollar DeFi / smart-contract / VM exploit classes (2020–2026):

    10. **Law X (`AuthorityConfinement`)**:
        No confused-deputy external call / CPI program spoofing (`Cashio $52M`),
        no duplicate-mutable-account balance doubling (`accA == accB`), and no
        arbitrary call with custodied approvals/vault funds (`Li.Fi $11.6M`, `Transit $23M`).

    11. **Law XI (`OracleIntegrity`)**:
        Multi-block freshness (`now - updatedAt ≤ maxHeartbeat`), circuit-breaker bounds
        (`minPrice < price < maxPrice`, LUNA clamp), peg-agnostic valuation (no hardcoded 1:1
        for depeggable assets), and no borrowing against unrealized thin-market PnL (`Mango $114M`).

    12. **Law XII (`BoundaryAndBitSafety`)**:
        Piecewise / CLMM tick-crossing involution (`crossRight` then `crossLeft` preserves active
        liquidity, `KyberSwap Elastic $48.8M`), zero silent bit-shift / narrowing-cast wrap
        (`Cetus $223M` `checked_shlw`), and empty-state (`totalSupply == 0`) first-depositor
        donation resilience (`Sonne $20M`, `Hundred $7.4M`).

    13. **Law XIII (`RewardAndGovSnapshot`)**:
        Share transfers checkpoint reward indices for both sender and receiver (no infinite
        double-claim), discrete yield/reward distributions resist single-slot deposit-harvest-withdraw
        sandwiching (`Penpie $27M`, `Harvest $34M`), and governance voting weight is strictly
        bound to past-slot snapshots (`Beanstalk $182M`) with immutable execution targets.

    14. **Law XIV (`VmStorageAndTokenSafety`)**:
        Account/storage-layout integrity (no closed-account revival without discriminator zeroing,
        unified reentrancy/lock state), no double-entrypoint reserve sweep, batch liveness isolated
        from a single frozen/blacklisted account, and explicit Token-2022 extension safety
        (`PermanentDelegate` / `TransferFee` / `TransferHook`).
-/

import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.ExtendedLaws

namespace Solana.Ecosystem.FirstPrinciples

open Solana.Runtime

/-! ### Law X: Authority Confinement (Confused Deputy, CPI Program Validation & Account Aliasing) -/

/-- External/CPI invocation descriptor: target program/contract, instruction/selector, and touched accounts. -/
structure CpiCallSpec where
  programId    : Pubkey
  isAllowlist  : Bool
  touchesVault : Bool
  deriving DecidableEq, Repr

/-- **Law X.A (`CpiAuthorityConfinement`)**: Any CPI executed with PDA signer seeds or custodied
    user authority MUST target an explicitly allowlisted canonical program ID (`Cashio $52M`). -/
def CpiAuthorityConfinement (calls : List CpiCallSpec) : Prop :=
  ∀ c ∈ calls, c.touchesVault = true → c.isAllowlist = true

theorem not_cpiAuthorityConfinement_of_witness {calls : List CpiCallSpec} {c : CpiCallSpec}
    (hMem : c ∈ calls) (hVault : c.touchesVault = true) (hUnlisted : c.isAllowlist = false) :
    ¬ CpiAuthorityConfinement calls := by
  intro h
  have := h c hMem hVault
  rw [hUnlisted] at this
  contradiction

/-- **Law X.B (`NoMutableAccountAliasing`)**: Any state transition operating on two mutable
    account keys `(src, dst)` MUST either reject `src = dst` or preserve exact sum of balances
    (preventing self-transfer / self-credit balance doubling). -/
def NoMutableAccountAliasing {S : Type}
    (stepPair : S → Pubkey → Pubkey → Nat → RuntimeResult S)
    (totalBal : S → Nat) : Prop :=
  ∀ s k amt s', stepPair s k k amt = .ok s' → totalBal s' = totalBal s

theorem not_noMutableAccountAliasing_of_witness {S : Type}
    {stepPair : S → Pubkey → Pubkey → Nat → RuntimeResult S} {totalBal : S → Nat}
    (s : S) (k : Pubkey) (amt : Nat) (s' : S)
    (hStep : stepPair s k k amt = .ok s') (hNe : totalBal s' ≠ totalBal s) :
    ¬ NoMutableAccountAliasing stepPair totalBal := by
  intro h
  exact hNe (h s k amt s' hStep)

/-! ### Law XI: Oracle Integrity (Freshness, Circuit-Breaker Bounds, Peg-Agnosticism & Realized Collateral) -/

structure OracleSample where
  price         : Nat
  updatedSlot   : Nat
  currentSlot   : Nat
  minBound      : Nat
  maxBound      : Nat
  confidence    : Nat
  deriving DecidableEq, Repr

/-- **Law XI.A (`OracleFeedSound`)**: Every accepted oracle reading must be fresh, strictly within
    circuit-breaker bounds (`minBound < price < maxBound`), and within confidence tolerance. -/
def OracleFeedSound (accept : OracleSample → Bool) (maxAge maxConf : Nat) : Prop :=
  ∀ o, accept o = true →
    o.currentSlot ≥ o.updatedSlot ∧
    o.currentSlot - o.updatedSlot ≤ maxAge ∧
    o.minBound < o.price ∧ o.price < o.maxBound ∧
    o.confidence ≤ maxConf

theorem not_oracleFeedSound_of_witness {accept : OracleSample → Bool} {maxAge maxConf : Nat}
    (o : OracleSample) (hAcc : accept o = true)
    (hBad : ¬ (o.currentSlot ≥ o.updatedSlot ∧ o.currentSlot - o.updatedSlot ≤ maxAge ∧
               o.minBound < o.price ∧ o.price < o.maxBound ∧ o.confidence ≤ maxConf)) :
    ¬ OracleFeedSound accept maxAge maxConf := by
  intro h
  exact hBad (h o hAcc)

/-- **Law XI.B (`NoHardcodedPegOvervaluation`)**: Protocol collateral valuation `val(mktPrice)`
    must not exceed `mktPrice + maxDev` during an asset depeg (`USDC $0.87`, depegged LST). -/
def NoHardcodedPegOvervaluation (protocolVal : Nat → Nat) (maxDev : Nat) : Prop :=
  ∀ mktPrice, protocolVal mktPrice ≤ mktPrice + maxDev

theorem not_noHardcodedPegOvervaluation_of_witness {protocolVal : Nat → Nat} {maxDev : Nat}
    (mktPrice : Nat) (hOver : protocolVal mktPrice > mktPrice + maxDev) :
    ¬ NoHardcodedPegOvervaluation protocolVal maxDev := by
  intro h
  have := h mktPrice
  omega

/-- **Law XI.C (`NoUnrealizedPnlBorrow`)**: Maximum withdrawable/borrowable collateral value
    cannot exceed realized backed collateral value (`Mango Markets $114M`). -/
def NoUnrealizedPnlBorrow {S : Type}
    (borrowLimit : S → Nat) (realizedCollateral : S → Nat) (reachable : S → Prop) : Prop :=
  ∀ s, reachable s → borrowLimit s ≤ realizedCollateral s

theorem not_noUnrealizedPnlBorrow_of_witness {S : Type}
    {borrowLimit realizedCollateral : S → Nat} {reachable : S → Prop}
    (s : S) (hReach : reachable s) (hExceed : borrowLimit s > realizedCollateral s) :
    ¬ NoUnrealizedPnlBorrow borrowLimit realizedCollateral reachable := by
  intro h
  have := h s hReach
  omega

/-! ### Law XII: Boundary & Bit-Width Safety (CLMM Tick Involution, Bit-Shift Overflow & Empty-Pool Resilience) -/

/-- **Law XII.A (`TickCrossingInvolution`)**: Crossing a CLMM/piecewise tick boundary `t` in one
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

/-- **Law XII.B (`BitShiftNoSilentWrap`)**: Any checked bit-shift or narrowing arithmetic helper
    `checkedOp` with modulus `2^W` MUST NEVER return `.ok y` when the exact mathematical value
    `exactOp x ≥ modulus` (`Cetus $223M` `checked_shlw` wrong bitmask). -/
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

/-- **Law XII.C (`EmptyStateDonationResilient`)**: From an empty pool (`supply = 0`), after any
    first deposit `d0` and direct donation `don`, an honest deposit `amt ≥ minDeposit` must mint
    strictly positive shares (`> 0`, preventing `Sonne $20M` / `Hundred $7.4M` inflation theft). -/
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
    MUST NOT increase the combined claimable rewards `claimable a + claimable b`. -/
def TransferCheckpointsRewards {S : Type}
    (valid : S → Prop) (transfer : S → Pubkey → Pubkey → Nat → RuntimeResult S)
    (claimable : S → Pubkey → Nat) : Prop :=
  ∀ s a b amt s', valid s → a ≠ b → transfer s a b amt = .ok s' →
    claimable s' a + claimable s' b ≤ claimable s a + claimable s b

theorem not_transferCheckpointsRewards_of_witness {S : Type}
    {valid : S → Prop} {transfer : S → Pubkey → Pubkey → Nat → RuntimeResult S}
    {claimable : S → Pubkey → Nat}
    (s : S) (a b : Pubkey) (amt : Nat) (s' : S)
    (hVal : valid s) (hNe : a ≠ b) (hTx : transfer s a b amt = .ok s')
    (hInflated : claimable s' a + claimable s' b > claimable s a + claimable s b) :
    ¬ TransferCheckpointsRewards valid transfer claimable := by
  intro h
  have := h s a b amt s' hVal hNe hTx
  omega

/-- **Law XIII.B (`NoDiscreteRewardSandwich`)**: Entering with `amt` immediately before a discrete
    reward/yield distribution and exiting in the same slot must yield `≤ 0` net capture (`Penpie $27M`). -/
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

/-- **Law XIII.C (`GovSnapshotPastSlot`)**: Governance voting weight at slot `t` must be
    determined strictly by a prior snapshot (`snapshotSlot < t`, preventing `Beanstalk $182M`). -/
def GovSnapshotPastSlot (voteSlot snapshotSlot : Nat) : Prop :=
  snapshotSlot < voteSlot

/-! ### Law XIV: VM, Account-Lifecycle & Token-Extension Safety -/

/-- **Law XIV.A (`ClosedAccountZeroed`)**: Closing an account must zero its discriminator/state
    so same-transaction lamport refunding cannot revive stale authority/balances. -/
def ClosedAccountZeroed {S : Type}
    (closeAcc : S → Pubkey → RuntimeResult S) (discriminator : S → Pubkey → Nat) : Prop :=
  ∀ s k s', closeAcc s k = .ok s' → discriminator s' k = 0

/-- **Law XIV.B (`BlacklistIsolatedLiveness`)**: A single frozen/blacklisted account `badUser`
    in a batch or queue must not block honest user `goodUser` from claiming/settling. -/
def BlacklistIsolatedLiveness {S : Type}
    (isFrozen : S → Pubkey → Bool)
    (canGoodUserSettle : S → Pubkey → Prop) : Prop :=
  ∀ s badUser goodUser, isFrozen s badUser = true → isFrozen s goodUser = false →
    canGoodUserSettle s goodUser

/-- **Law XIV.C (`Token2022ExtensionSafe`)**: Vaults onboarding SPL mints must reject unsafe
    Token-2022 extensions (`PermanentDelegate`, unpriced `TransferFee`, arbitrary `TransferHook`). -/
structure MintExtensionFlags where
  hasPermanentDelegate : Bool := false
  hasUnpricedFee       : Bool := false
  hasUnsafeHook        : Bool := false
  deriving DecidableEq, Repr

def Token2022ExtensionSafe (onboardMint : MintExtensionFlags → Bool) : Prop :=
  ∀ f, onboardMint f = true →
    f.hasPermanentDelegate = false ∧ f.hasUnpricedFee = false ∧ f.hasUnsafeHook = false

theorem not_token2022ExtensionSafe_of_witness {onboardMint : MintExtensionFlags → Bool}
    (f : MintExtensionFlags) (hOn : onboardMint f = true)
    (hBad : f.hasPermanentDelegate = true ∨ f.hasUnpricedFee = true ∨ f.hasUnsafeHook = true) :
    ¬ Token2022ExtensionSafe onboardMint := by
  intro h
  have ⟨h1, h2, h3⟩ := h f hOn
  rcases hBad with hPD | hFee | hHook
  · rw [hPD] at h1; contradiction
  · rw [hFee] at h2; contradiction
  · rw [hHook] at h3; contradiction

end Solana.Ecosystem.FirstPrinciples
