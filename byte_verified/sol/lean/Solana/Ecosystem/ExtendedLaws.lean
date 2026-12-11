/-
  Solana/Ecosystem/ExtendedLaws.lean — Universal First-Principles Solana DeFi Laws (Laws V–IX)

  Extends `Solana.Ecosystem.FirstPrinciples` (Laws I–IV) to cover the remaining major
  Immunefi Critical & multi-million-dollar DeFi exploit classes (2024–2026):

    5. **Law V (`CurveMonotonicity` & `NoSplitAmplification`)**:
       Micro-step invariant non-erosion (`D(s') ≥ D(s)`, `K(s') ≥ K(s)`) and split
       subadditivity (`out(a) + out(b) ≤ out(a + b)`) — catches Balancer V2 ($128M),
       Cetus ($223M), Raydium CLMM ($505k), and The Graph rounding attacks.

    6. **Law VI (`NoIntraBlockPriceDistortion`)**:
       Single-block manipulation bounds on protocol-derived internal pricing metrics
       (`globalShortAveragePrice`, `virtualPrice`, `sharePrice`) plus mid-reentrancy
       `view` consistency — catches GMX V1 ($42M) and read-only reentrancy.

    7. **Law VII (`TimelockEnforced` & `BoundedSingleStepBlastRadius`)**:
       All privileged parameter/upgrade entry points (including inherited overloads)
       enforce `minTimelockDelay`, and single-step outflows are rate-limited — catches
       Drift ($285M), Ribbon ($2.7M), and Alchemix/Liminal ACL/timelock bypasses.

    8. **Law VIII (`CrossDomainConservation` & `CanonicalAuthBinding`)**:
       Destination mints never exceed source locks/burns, and cryptographic auth
       binds all economic fields canonically with single-use consumption — catches
       Kelp DAO ($292M), Threshold tBTC malleability, and zkSync proof gaps.

    9. **Law IX (`LiquidationLiveness`, `NoSelfLiquidationProfit`, `BadDebtIsolation`)**:
       Unhealthy positions remain permissionlessly liquidatable with non-negative
       incentive, self-liquidation is non-profitable, and isolated collateral shocks
       cannot corrupt unrelated markets.
-/

import Solana.Runtime.Accounts
import Solana.Runtime.Composition

namespace Solana.Ecosystem.FirstPrinciples

open Solana.Runtime

/-! ### Law V: Curve Monotonicity & No Split Amplification -/

/-- Permissionless reachability helper parameterized by any predicate `isPerm`. -/
inductive PermReachable {S A : Type} (sys : SolanaSystem S A) (isPerm : A → Prop) (s₀ : S) : S → Prop where
  | refl : PermReachable sys isPerm s₀ s₀
  | step {s s' a} :
      PermReachable sys isPerm s₀ s →
      isPerm a →
      sys.step s a = .ok s' →
      PermReachable sys isPerm s₀ s'

structure PoolCurveSystem (State Action : Type) where
  sys              : SolanaSystem State Action
  isPermissionless : Action → Prop
  /-- Core pool invariant metric (e.g. StableSwap `D`, CPMM `K`, scaled share price). -/
  invMetric        : State → Nat

/-- **Law V.A (`CurveMonotonicity`)**: No finite permissionless action sequence erodes `invMetric`. -/
def CurveMonotonicity {S A : Type} (pcs : PoolCurveSystem S A) : Prop :=
  ∀ s₀ s', Reachable pcs.sys s₀ → PermReachable pcs.sys pcs.isPermissionless s₀ s' →
    pcs.invMetric s' ≥ pcs.invMetric s₀

/-- Concrete witness refuting `CurveMonotonicity` (e.g. micro-swap `D` erosion). -/
structure CurveErosionWitness {S A : Type} (pcs : PoolCurveSystem S A) where
  s₀      : S
  s'      : S
  hReach0 : Reachable pcs.sys s₀
  hTrace  : PermReachable pcs.sys pcs.isPermissionless s₀ s'
  hEroded : pcs.invMetric s' < pcs.invMetric s₀

theorem not_curveMonotonicity_of_witness {S A : Type} {pcs : PoolCurveSystem S A}
    (w : CurveErosionWitness pcs) : ¬ CurveMonotonicity pcs := by
  intro hMono
  have hGe := hMono w.s₀ w.s' w.hReach0 w.hTrace
  have hLt := w.hEroded
  omega

theorem curveMonotonicity_of_step {S A : Type} (pcs : PoolCurveSystem S A) (Inv : S → Prop)
    (hInv : ∀ s, Reachable pcs.sys s → Inv s)
    (hStepInv : ∀ s a s', Inv s → pcs.sys.step s a = .ok s' → Inv s')
    (hStepMono : ∀ s a s', Inv s → pcs.isPermissionless a → pcs.sys.step s a = .ok s' →
        pcs.invMetric s' ≥ pcs.invMetric s) :
    CurveMonotonicity pcs := by
  intro s₀ s' hReach hTrace
  have hInv0 : Inv s₀ := hInv s₀ hReach
  suffices h : Inv s' ∧ pcs.invMetric s' ≥ pcs.invMetric s₀ from h.2
  induction hTrace with
  | refl => exact ⟨hInv0, Nat.le_refl _⟩
  | step _ hP hSt ih =>
      exact ⟨hStepInv _ _ _ ih.1 hSt, Nat.le_trans ih.2 (hStepMono _ _ _ ih.1 hP hSt)⟩

/--
  **Law V.B (`NoSplitAmplification` — Subadditivity against Micro-Step Splitting)**:
  Splitting an input `a + b` into sequential steps `a` then `b` never yields strictly more
  output than executing `a + b` in a single step.
-/
def NoSplitAmplification {S : Type} (Inv : S → Prop) (apply : S → Nat → S) (out : S → Nat → Nat) : Prop :=
  ∀ s a b, Inv s → out s a + out (apply s a) b ≤ out s (a + b)

theorem not_noSplitAmplification_of_witness {S : Type} {Inv : S → Prop}
    {apply : S → Nat → S} {out : S → Nat → Nat}
    (s : S) (a b : Nat) (hInv : Inv s) (hGain : out s a + out (apply s a) b > out s (a + b)) :
    ¬ NoSplitAmplification Inv apply out := by
  intro hSub
  have hLe := hSub s a b hInv
  omega

/-! ### Law VI: No Intra-Block Price / Index Distortion & Reentrancy View Consistency -/

/-- Exact integer drift check: `p` stays within `±maxBpsDrift` bps of `base` (denominator `10000`). -/
def withinBpsDrift (base p maxBpsDrift : Nat) : Prop :=
  p * 10000 ≤ base * (10000 + maxBpsDrift) ∧
  base * (10000 - maxBpsDrift) ≤ p * 10000

structure PricedProtocol (State Action : Type) where
  sys               : SolanaSystem State Action
  isSingleBlockPerm : Action → Prop
  inReentrancy      : State → Prop
  internalPrice     : State → Nat
  safeRefPrice      : State → Nat
  maxBpsDrift       : Nat

/--
  **Law VI (`NoIntraBlockPriceDistortion`)**:
    1. Starting from any reachable non-reentrant state `s₀`, no finite sequence of single-block
       permissionless actions can distort `internalPrice` beyond `maxBpsDrift` bps.
    2. In every reachable mid-reentrancy state (`inReentrancy s`), `internalPrice s` agrees
       with `safeRefPrice s` (preventing read-only reentrancy & GMX V1 avg-price distortion).
-/
def NoIntraBlockPriceDistortion {S A : Type} (pp : PricedProtocol S A) : Prop :=
  (∀ s₀ s', Reachable pp.sys s₀ → ¬ pp.inReentrancy s₀ →
      PermReachable pp.sys pp.isSingleBlockPerm s₀ s' →
      withinBpsDrift (pp.internalPrice s₀) (pp.internalPrice s') pp.maxBpsDrift) ∧
  (∀ s, Reachable pp.sys s → pp.inReentrancy s → pp.internalPrice s = pp.safeRefPrice s)

structure PriceDistortionWitness {S A : Type} (pp : PricedProtocol S A) where
  s₀       : S
  s'       : S
  hReach0  : Reachable pp.sys s₀
  hNotReen : ¬ pp.inReentrancy s₀
  hTrace   : PermReachable pp.sys pp.isSingleBlockPerm s₀ s'
  hDistort : ¬ withinBpsDrift (pp.internalPrice s₀) (pp.internalPrice s') pp.maxBpsDrift

theorem not_noIntraBlockPriceDistortion_of_witness {S A : Type} {pp : PricedProtocol S A}
    (w : PriceDistortionWitness pp) : ¬ NoIntraBlockPriceDistortion pp :=
  fun h => w.hDistort (h.1 w.s₀ w.s' w.hReach0 w.hNotReen w.hTrace)

theorem not_noIntraBlockPriceDistortion_of_reentrancy_view {S A : Type} {pp : PricedProtocol S A}
    (s : S) (hReach : Reachable pp.sys s) (hReen : pp.inReentrancy s)
    (hNe : pp.internalPrice s ≠ pp.safeRefPrice s) :
    ¬ NoIntraBlockPriceDistortion pp :=
  fun h => hNe (h.2 s hReach hReen)

theorem noIntraBlockPriceDistortion_of_const {S A : Type} (pp : PricedProtocol S A) (Inv : S → Prop)
    (hInv : ∀ s, Reachable pp.sys s → Inv s)
    (hStepInv : ∀ s a s', Inv s → pp.sys.step s a = .ok s' → Inv s')
    (hPriceConst : ∀ s a s', Inv s → pp.isSingleBlockPerm a → pp.sys.step s a = .ok s' →
        pp.internalPrice s' = pp.internalPrice s)
    (hReenSafe : ∀ s, Inv s → pp.inReentrancy s → pp.internalPrice s = pp.safeRefPrice s) :
    NoIntraBlockPriceDistortion pp := by
  constructor
  · intro s₀ s' hReach _ hTrace
    have hInv0 : Inv s₀ := hInv s₀ hReach
    have hEq : Inv s' ∧ pp.internalPrice s' = pp.internalPrice s₀ := by
      induction hTrace with
      | refl => exact ⟨hInv0, rfl⟩
      | step _ hP hSt ih => exact ⟨hStepInv _ _ _ ih.1 hSt, by rw [hPriceConst _ _ _ ih.1 hP hSt, ih.2]⟩
    rw [hEq.2]
    unfold withinBpsDrift
    constructor
    · exact Nat.mul_le_mul_left _ (Nat.le_add_right 10000 pp.maxBpsDrift)
    · exact Nat.mul_le_mul_left _ (Nat.sub_le 10000 pp.maxBpsDrift)
  · intro s hReach hReen
    exact hReenSafe s (hInv s hReach) hReen

/-! ### Law VII: Bounded Privilege Blast Radius & Complete Timelock Enforcement -/

structure PrivilegedProtocol (State Action : Type) where
  sys                   : SolanaSystem State Action
  /-- Covers ALL entry points (including inherited overloads!) mutating critical parameters. -/
  isCriticalParamAction : Action → Prop
  nowTs                 : State → Nat
  scheduledAt           : State → Action → Option Nat
  minTimelockDelay      : Nat
  totalProtectedFunds   : State → Nat
  maxSingleStepOutflow  : Nat

/-- **Law VII.A (`TimelockEnforced`)**: Every succeeding critical-param action respected `minTimelockDelay`. -/
def TimelockEnforced {S A : Type} (pp : PrivilegedProtocol S A) : Prop :=
  ∀ s a s', Reachable pp.sys s → pp.isCriticalParamAction a → pp.sys.step s a = .ok s' →
    ∃ t, pp.scheduledAt s a = some t ∧ pp.nowTs s ≥ t + pp.minTimelockDelay

/-- **Law VII.B (`BoundedSingleStepBlastRadius`)**: Even privileged steps obey the outflow circuit breaker. -/
def BoundedSingleStepBlastRadius {S A : Type} (pp : PrivilegedProtocol S A) : Prop :=
  ∀ s a s', Reachable pp.sys s → pp.sys.step s a = .ok s' →
    pp.totalProtectedFunds s ≤ pp.totalProtectedFunds s' + pp.maxSingleStepOutflow

theorem timelockEnforced_of_inv {S A : Type} (pp : PrivilegedProtocol S A) (Inv : S → Prop)
    (hInv : ∀ s, Reachable pp.sys s → Inv s)
    (hGuard : ∀ s a s', Inv s → pp.isCriticalParamAction a → pp.sys.step s a = .ok s' →
        ∃ t, pp.scheduledAt s a = some t ∧ pp.nowTs s ≥ t + pp.minTimelockDelay) :
    TimelockEnforced pp :=
  fun s a s' hR hCrit hSt => hGuard s a s' (hInv s hR) hCrit hSt

theorem not_timelockEnforced_of_witness {S A : Type} {pp : PrivilegedProtocol S A}
    (s s' : S) (a : A) (hR : Reachable pp.sys s) (hCrit : pp.isCriticalParamAction a)
    (hSt : pp.sys.step s a = .ok s')
    (hBypass : ∀ t, pp.scheduledAt s a = some t → pp.nowTs s < t + pp.minTimelockDelay) :
    ¬ TimelockEnforced pp := by
  intro hTL
  rcases hTL s a s' hR hCrit hSt with ⟨t, hSch, hGe⟩
  have hLt := hBypass t hSch
  omega

theorem boundedBlastRadius_of_inv {S A : Type} (pp : PrivilegedProtocol S A) (Inv : S → Prop)
    (hInv : ∀ s, Reachable pp.sys s → Inv s)
    (hCap : ∀ s a s', Inv s → pp.sys.step s a = .ok s' →
        pp.totalProtectedFunds s ≤ pp.totalProtectedFunds s' + pp.maxSingleStepOutflow) :
    BoundedSingleStepBlastRadius pp :=
  fun s a s' hR hSt => hCap s a s' (hInv s hR) hSt

theorem not_boundedBlastRadius_of_witness {S A : Type} {pp : PrivilegedProtocol S A}
    (s s' : S) (a : A) (hR : Reachable pp.sys s) (hSt : pp.sys.step s a = .ok s')
    (hExceed : pp.totalProtectedFunds s > pp.totalProtectedFunds s' + pp.maxSingleStepOutflow) :
    ¬ BoundedSingleStepBlastRadius pp := by
  intro hB
  have hLe := hB s a s' hR hSt
  omega

/-! ### Law VIII: Cross-Domain Conservation & Canonical Cryptographic Authentication -/

structure CrossDomainBridge (State Action Msg Proof : Type) where
  sys               : SolanaSystem State Action
  srcLockedOrBurned : State → Nat
  destMinted        : State → Nat
  verify            : Msg → Proof → Prop
  canonicalId       : Msg → Nat
  /-- Equality of ALL economic fields (`chainId`, `nonce`, `amount`, `recipient`, `fee`, `token`). -/
  economicFieldsEq  : Msg → Msg → Prop
  isConsumed        : State → Nat → Prop

/-- **Law VIII.A (`CrossDomainConservation`)**: Destination minted supply never exceeds source locks/burns. -/
def CrossDomainConservation {S A M Pr : Type} (br : CrossDomainBridge S A M Pr) : Prop :=
  ∀ s, Reachable br.sys s → br.destMinted s ≤ br.srcLockedOrBurned s

/--
  **Law VIII.B (`CanonicalAuthBinding`)**:
    1. Valid messages sharing a `canonicalId` MUST agree on all economic fields (no malleability / field omission).
    2. Consumed message IDs remain permanently consumed across all transitions (no replay).
-/
def CanonicalAuthBinding {S A M Pr : Type} (br : CrossDomainBridge S A M Pr) : Prop :=
  (∀ m1 m2 p1 p2, br.verify m1 p1 → br.verify m2 p2 →
      br.canonicalId m1 = br.canonicalId m2 → br.economicFieldsEq m1 m2) ∧
  (∀ s a s' id, Reachable br.sys s → br.isConsumed s id →
      br.sys.step s a = .ok s' → br.isConsumed s' id)

theorem crossDomainConservation_of_inv {S A M Pr : Type} (br : CrossDomainBridge S A M Pr) (Inv : S → Prop)
    (hInit : ∀ s, br.sys.init s → Inv s)
    (hStep : ∀ s a s', Inv s → br.sys.step s a = .ok s' → Inv s')
    (hImpl : ∀ s, Inv s → br.destMinted s ≤ br.srcLockedOrBurned s) :
    CrossDomainConservation br :=
  fun s hR => hImpl s (inductive_invariant br.sys Inv hInit hStep s hR)

theorem not_crossDomainConservation_of_witness {S A M Pr : Type} {br : CrossDomainBridge S A M Pr}
    (s : S) (hR : Reachable br.sys s) (hUnbacked : br.destMinted s > br.srcLockedOrBurned s) :
    ¬ CrossDomainConservation br := by
  intro hC
  have hLe := hC s hR
  omega

theorem not_canonicalAuthBinding_of_malleability {S A M Pr : Type} {br : CrossDomainBridge S A M Pr}
    (m1 m2 : M) (p1 p2 : Pr) (h1 : br.verify m1 p1) (h2 : br.verify m2 p2)
    (hId : br.canonicalId m1 = br.canonicalId m2) (hNe : ¬ br.economicFieldsEq m1 m2) :
    ¬ CanonicalAuthBinding br :=
  fun h => hNe (h.1 m1 m2 p1 p2 h1 h2 hId)

/-! ### Law IX: Liquidation Liveness, Anti-Self-Liquidation & Bad-Debt Isolation -/

structure LendingMarket (State Action MarketId : Type) where
  sys              : SolanaSystem State Action
  isPermissionless : Action → Prop
  unpaused         : State → Prop
  isLiquidatable   : Pubkey → MarketId → State → Prop
  liquidatorProfit : Pubkey → State → State → Int
  userEquity       : Pubkey → State → Int
  marketSolvent    : MarketId → State → Prop
  isIsolatedShock  : MarketId → Action → Prop

/-- **Law IX.A (`LiquidationLiveness`)**: Every liquidatable position has a succeeding, incentive-compatible exit. -/
def LiquidationLiveness {S A M : Type} (lm : LendingMarket S A M) (liquidator : Pubkey) : Prop :=
  ∀ s borrower m, Reachable lm.sys s → lm.unpaused s → lm.isLiquidatable borrower m s →
    ∃ a s', lm.isPermissionless a ∧ lm.sys.step s a = .ok s' ∧
      lm.liquidatorProfit liquidator s s' ≥ 0

/-- **Law IX.B (`NoSelfLiquidationProfit`)**: No permissionless self-liquidation sequence increases user equity. -/
def NoSelfLiquidationProfit {S A M : Type} (lm : LendingMarket S A M) (user : Pubkey) : Prop :=
  ∀ s₀ s', Reachable lm.sys s₀ → PermReachable lm.sys lm.isPermissionless s₀ s' →
    lm.userEquity user s' ≤ lm.userEquity user s₀

/-- **Law IX.C (`BadDebtIsolation`)**: An isolated shock in market `m1` never breaks solvency of `m2 ≠ m1`. -/
def BadDebtIsolation {S A M : Type} (lm : LendingMarket S A M) : Prop :=
  ∀ s a s' m1 m2, Reachable lm.sys s → lm.isIsolatedShock m1 a → m1 ≠ m2 →
    lm.marketSolvent m2 s → lm.sys.step s a = .ok s' → lm.marketSolvent m2 s'

theorem liquidationLiveness_of_inv {S A M : Type} (lm : LendingMarket S A M)
    (Inv : S → Prop) (liquidator : Pubkey)
    (hInv : ∀ s, Reachable lm.sys s → Inv s)
    (hLiq : ∀ s borrower m, Inv s → lm.unpaused s → lm.isLiquidatable borrower m s →
        ∃ a s', lm.isPermissionless a ∧ lm.sys.step s a = .ok s' ∧
          lm.liquidatorProfit liquidator s s' ≥ 0) :
    LiquidationLiveness lm liquidator :=
  fun s b m hR hU hL => hLiq s b m (hInv s hR) hU hL

theorem badDebtIsolation_of_inv {S A M : Type} (lm : LendingMarket S A M) (Inv : S → Prop)
    (hInv : ∀ s, Reachable lm.sys s → Inv s)
    (hIso : ∀ s a s' m1 m2, Inv s → lm.isIsolatedShock m1 a → m1 ≠ m2 →
        lm.marketSolvent m2 s → lm.sys.step s a = .ok s' → lm.marketSolvent m2 s') :
    BadDebtIsolation lm :=
  fun s a s' m1 m2 hR hSh hNe hSol hSt => hIso s a s' m1 m2 (hInv s hR) hSh hNe hSol hSt

end Solana.Ecosystem.FirstPrinciples
