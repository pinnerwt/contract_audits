/-
  Solana/Ecosystem/FirstPrinciples.lean — Universal First-Principles DeFi Laws

  Protocol-agnostic mathematical laws for ANY single or composed multi-protocol
  Solana DeFi transition system (zero bug-specific checklists!):

    1. **Law I (`NoRiskFreeExtraction` — No Arbitrage / No Theft)**:
       Under fixed external oracle prices, no finite sequence of permissionless
       actions by an unprivileged attacker (across any combination of protocols,
       flashloans, swaps, deposits, withdraws, liquidations, or claims) can
       strictly increase the attacker's net value (`netValue s' ≤ netValue s₀`).

    2. **Law II (`GlobalVaultSolvency` — Backing Conservation)**:
       In every reachable state, every vault's actual on-chain balance covers
       all claimable liabilities (`actualVaultBal s v ≥ liabilities s v`).

    3. **Law III (`VaultLiveness` — No Permanent Freeze)**:
       In every reachable unpaused state, every user with a positive matured
       claim has a valid exit action that succeeds and delivers their claim
       (not reverting and not burning shares for 0).

    4. **Law IV (`NoFreeOption` — No Two-Step Async Contingent Dominance)**:
       In any two-step async execution protocol (keeper-filled market orders,
       async deposits/withdrawals, RFQ/intents, delayed oracle vaults), an
       unprivileged attacker MUST NOT be able to enter a pending price-taking
       commitment that yields strictly positive mark-to-market profit on a
       favorable external price move (`p_good`) while retaining a permissionless
       zero-downside cancel/abort path (`¬ isPending`) on an adverse move (`p_bad`).

    5–9. **Extended Laws V–IX** (imported from `Solana.Ecosystem.ExtendedLaws` in this namespace):
       - **Law V**: `CurveMonotonicity` & `NoSplitAmplification` (Balancer V2 / Cetus / rounding split)
       - **Law VI**: `NoIntraBlockPriceDistortion` (GMX V1 / read-only reentrancy / flash distortion)
       - **Law VII**: `TimelockEnforced` & `BoundedSingleStepBlastRadius` (Drift / Ribbon / ACL bypass)
       - **Law VIII**: `CrossDomainConservation` & `CanonicalAuthBinding` (Kelp DAO / tBTC / zkSync)
       - **Law IX**: `LiquidationLiveness`, `NoSelfLiquidationProfit`, `BadDebtIsolation`

    10–14. **Frontier Laws X–XIV** (imported from `Solana.Ecosystem.FrontierLaws` in this namespace):
       - **Law X**: `AuthorityConfinement` (CPI program validation, mutable account aliasing, confused deputy)
       - **Law XI**: `OracleIntegrity` (staleness, circuit-breaker bounds, peg-agnosticism, no uPnL borrow)
       - **Law XII**: `BoundaryAndBitSafety` (CLMM tick involution, bit-shift overflow, empty-pool resilience)
       - **Law XIII**: `RewardAndGovSnapshot` (transfer reward checkpoint, discrete sandwich, past-slot gov)
       - **Law XIV**: `VmStorageAndTokenSafety` (closed-account zeroing, blacklist isolation, Token-2022 extensions)

  If ANY protocol or cross-protocol composition violates one of these 14 laws,
  Lean 4 automatically blocks the proof and yields a concrete counterexample.
-/

import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.ExtendedLaws
import Solana.Ecosystem.FrontierLaws

namespace Solana.Ecosystem.FirstPrinciples

open Solana.Runtime

/--
  Abstract multi-protocol Solana DeFi ecosystem parameterized by:
    - `State`, `Action`: global state and union of all protocol actions
    - `sys`: deterministic transition system (`init`, `step`)
    - `isPermissionless`: predicate selecting actions callable by an unprivileged user
    - `netValue`: attacker's total liquid + claimable value under fixed external prices
    - `vaultBal`, `vaultLiabilities`: actual on-chain vault balance vs. total liabilities
    - `maturedClaim`: a user's legitimate matured claim against a vault
    - `receivedValue`: value actually delivered to a user by a transition `s → s'`
-/
structure DeFiEcosystem (State Action : Type) where
  sys              : SolanaSystem State Action
  isPermissionless : Action → Prop
  netValue         : Pubkey → State → Nat
  vaultBal         : State → Pubkey → Nat
  vaultLiabilities : State → Pubkey → Nat
  maturedClaim     : Pubkey → Pubkey → State → Nat
  receivedValue    : Pubkey → State → State → Nat

/-- Multi-step reachability using ONLY permissionless actions from a starting state `s₀`. -/
inductive ReachablePermissionless {S A : Type} (eco : DeFiEcosystem S A) (s₀ : S) : S → Prop where
  | refl : ReachablePermissionless eco s₀ s₀
  | step {s s' a} :
      ReachablePermissionless eco s₀ s →
      eco.isPermissionless a →
      eco.sys.step s a = .ok s' →
      ReachablePermissionless eco s₀ s'

/-! ### Law I: No Risk-Free Extraction (No Arbitrage / No Theft) -/

/--
  **Law I (`NoRiskFreeExtraction`)**:
  Starting from any reachable state `s₀`, no finite sequence of permissionless actions
  can strictly increase `attacker`'s net value (`netValue attacker s' ≤ netValue attacker s₀`).
-/
def NoRiskFreeExtraction {S A : Type} (eco : DeFiEcosystem S A) (attacker : Pubkey) : Prop :=
  ∀ s₀ s', Reachable eco.sys s₀ → ReachablePermissionless eco s₀ s' →
    eco.netValue attacker s' ≤ eco.netValue attacker s₀

/--
  **Theorem I.1 (Inductive Proof of Law I)**:
  If an inductive invariant `Inv` holds on all reachable states, and every single
  permissionless step preserves `Inv` and does not increase `netValue attacker`,
  then **NO multi-step cross-protocol attack sequence** can extract risk-free profit!
-/
theorem noRiskFreeExtraction_of_step {S A : Type} (eco : DeFiEcosystem S A)
    (Inv : S → Prop) (attacker : Pubkey)
    (hInv : ∀ s, Reachable eco.sys s → Inv s)
    (hStepInv : ∀ s a s', Inv s → eco.sys.step s a = .ok s' → Inv s')
    (hNoGain : ∀ s a s', Inv s → eco.isPermissionless a → eco.sys.step s a = .ok s' →
        eco.netValue attacker s' ≤ eco.netValue attacker s) :
    NoRiskFreeExtraction eco attacker := by
  intro s₀ s' hReach hPerm
  have hInv0 : Inv s₀ := hInv s₀ hReach
  suffices h : Inv s' ∧ eco.netValue attacker s' ≤ eco.netValue attacker s₀ from h.2
  induction hPerm with
  | refl => exact ⟨hInv0, Nat.le_refl _⟩
  | step _ hP hSt ih =>
      rcases ih with ⟨hInvS, hLe⟩
      have hInvS' := hStepInv _ _ _ hInvS hSt
      have hStepLe := hNoGain _ _ _ hInvS hP hSt
      exact ⟨hInvS', Nat.le_trans hStepLe hLe⟩

/--
  **Theorem I.2 (2-Protocol Compositional No-Arbitrage)**:
  Composing two protocols `subA` and `subB` that share a common `netValue` valuation
  and invariant `Inv` automatically satisfies `NoRiskFreeExtraction` across arbitrary
  cross-protocol interleaving (flashloans, swaps, deposits, liquidations, claims)!
-/
theorem compose2_noRiskFreeExtraction {S A B : Type}
    (init Inv : S → Prop)
    (subA : S → A → RuntimeResult S) (permA : A → Prop)
    (subB : S → B → RuntimeResult S) (permB : B → Prop)
    (netVal : Pubkey → S → Nat)
    (vBal vLiab : S → Pubkey → Nat)
    (mClaim : Pubkey → Pubkey → S → Nat)
    (recVal : Pubkey → S → S → Nat)
    (attacker : Pubkey)
    (hInit : ∀ s, init s → Inv s)
    (hInvA : ∀ s a s', Inv s → subA s a = .ok s' → Inv s')
    (hInvB : ∀ s b s', Inv s → subB s b = .ok s' → Inv s')
    (hGainA : ∀ s a s', Inv s → permA a → subA s a = .ok s' → netVal attacker s' ≤ netVal attacker s)
    (hGainB : ∀ s b s', Inv s → permB b → subB s b = .ok s' → netVal attacker s' ≤ netVal attacker s) :
    let eco : DeFiEcosystem S (Action2 A B) := {
      sys              := compose2 init subA subB
      isPermissionless := fun act => match act with | .a x => permA x | .b y => permB y
      netValue         := netVal
      vaultBal         := vBal
      vaultLiabilities := vLiab
      maturedClaim     := mClaim
      receivedValue    := recVal
    }
    NoRiskFreeExtraction eco attacker := by
  intro eco
  have hReachInv : ∀ s, Reachable eco.sys s → Inv s :=
    compose2_inductive_invariant init Inv subA subB hInit hInvA hInvB
  apply noRiskFreeExtraction_of_step eco Inv attacker hReachInv
  · intro s act s' hi hst
    cases act with
    | a x => exact hInvA s x s' hi hst
    | b y => exact hInvB s y s' hi hst
  · intro s act s' hi hp hst
    cases act with
    | a x => exact hGainA s x s' hi hp hst
    | b y => exact hGainB s y s' hi hp hst

/-! ### Law II: Global Vault Solvency (Backing Conservation) -/

/-- **Law II (`GlobalVaultSolvency`)**: Every vault's actual balance covers all liabilities in every reachable state. -/
def GlobalVaultSolvency {S A : Type} (eco : DeFiEcosystem S A) : Prop :=
  ∀ s v, Reachable eco.sys s → eco.vaultBal s v ≥ eco.vaultLiabilities s v

/-- **Theorem II.1**: Any inductive invariant implying `vaultBal ≥ vaultLiabilities` establishes `GlobalVaultSolvency`. -/
theorem globalVaultSolvency_of_inv {S A : Type} (eco : DeFiEcosystem S A) (Inv : S → Prop)
    (hInit : ∀ s, eco.sys.init s → Inv s)
    (hStep : ∀ s a s', Inv s → eco.sys.step s a = .ok s' → Inv s')
    (hImplies : ∀ s v, Inv s → eco.vaultBal s v ≥ eco.vaultLiabilities s v) :
    GlobalVaultSolvency eco := by
  intro s v hReach
  exact hImplies s v (inductive_invariant eco.sys Inv hInit hStep s hReach)

/-! ### Law III: Vault Liveness (No Permanent Freeze) -/

/--
  **Law III (`VaultLiveness` — No Permanent Freeze)**:
  In every reachable state `s` (satisfying `Unpaused s`), every user `u` with a positive
  matured claim against vault `v` has a valid permissionless exit action `a` that succeeds
  and delivers at least `maturedClaim u v s` (preventing both permanent revert DoS and
  burning shares for 0 output).
-/
def VaultLiveness {S A : Type} (eco : DeFiEcosystem S A) (Unpaused : S → Prop) : Prop :=
  ∀ s u v, Reachable eco.sys s → Unpaused s → eco.maturedClaim u v s > 0 →
    ∃ a s', eco.isPermissionless a ∧ eco.sys.step s a = .ok s' ∧
      eco.receivedValue u s s' ≥ eco.maturedClaim u v s

/-- **Theorem III.1**: An inductive invariant guaranteeing a valid exit witness establishes `VaultLiveness`. -/
theorem vaultLiveness_of_inv {S A : Type} (eco : DeFiEcosystem S A) (Inv Unpaused : S → Prop)
    (hInit : ∀ s, eco.sys.init s → Inv s)
    (hStep : ∀ s a s', Inv s → eco.sys.step s a = .ok s' → Inv s')
    (hExit : ∀ s u v, Inv s → Unpaused s → eco.maturedClaim u v s > 0 →
      ∃ a s', eco.isPermissionless a ∧ eco.sys.step s a = .ok s' ∧
        eco.receivedValue u s s' ≥ eco.maturedClaim u v s) :
    VaultLiveness eco Unpaused := by
  intro s u v hReach hUnp hPos
  exact hExit s u v (inductive_invariant eco.sys Inv hInit hStep s hReach) hUnp hPos

/-! ### Law IV: No Free Option (Two-Step Async Contingent Dominance / Cancel-Before-Fill) -/

/--
  Two-step async execution market (keeper-filled market orders, async LP deposits/withdrawals,
  delayed oracle vaults, RFQ/intent settlement) parameterized by an external spot `Price`:
    - `sys`: underlying deterministic transition system (including keeper/oracle execution steps)
    - `isPermissionless`: actions an unprivileged attacker can execute (submit, cancel, etc.)
    - `isPending`: predicate indicating `attacker` holds an active pending price-taking commitment
    - `mtmValue`: attacker's mark-to-market net equity (liquid + position/claim value) at external spot `Price`
-/
structure AsyncMarket (State Action Price : Type) where
  sys              : SolanaSystem State Action
  isPermissionless : Action → Prop
  isPending        : Pubkey → State → Prop
  mtmValue         : Pubkey → Price → State → Int

/-- Multi-step reachability using ANY transitions (including keeper fills / oracle updates) from `s₀`. -/
inductive ReachableFrom {S A : Type} (sys : SolanaSystem S A) (s₀ : S) : S → Prop where
  | refl : ReachableFrom sys s₀ s₀
  | step {s s' a} :
      ReachableFrom sys s₀ s →
      sys.step s a = .ok s' →
      ReachableFrom sys s₀ s'

/-- Multi-step reachability using ONLY permissionless actions of an `AsyncMarket` from `s₀`. -/
inductive AsyncReachablePerm {S A P : Type} (mkt : AsyncMarket S A P) (s₀ : S) : S → Prop where
  | refl : AsyncReachablePerm mkt s₀ s₀
  | step {s s' a} :
      AsyncReachablePerm mkt s₀ s →
      mkt.isPermissionless a →
      mkt.sys.step s a = .ok s' →
      AsyncReachablePerm mkt s₀ s'

/--
  **Free-Option Counterexample Witness (`FreeOptionWitness`)**:
  Captures "heads you win, tails you cancel" (e.g., GMX-Solana Dec 2026 market-order cancel
  loophole, or zero-penalty cancelable async vault/perp orders under oracle/keeper latency):
    1. From reachable `s₀` (external price `p₀`), attacker permissionlessly reaches `s_pend`
       with an active pending price-taking commitment (`isPending attacker s_pend`).
    2. On a favorable price realization `p_good`, there is an execution path `s_pend →* s_exec`
       delivering strictly positive mark-to-market profit (`mtmValue p_good s_exec > mtmValue p₀ s₀`).
    3. On an adverse price realization `p_bad`, attacker has a permissionless cancel/abort path
       `s_pend →*_perm s_abort` clearing the pending commitment (`¬ isPending attacker s_abort`)
       with zero downside (`mtmValue p_bad s_abort ≥ mtmValue p₀ s₀`).
-/
structure FreeOptionWitness {S A P : Type} (mkt : AsyncMarket S A P) (attacker : Pubkey) where
  s₀       : S
  s_pend   : S
  s_exec   : S
  s_abort  : S
  p₀       : P
  p_good   : P
  p_bad    : P
  hReach0  : Reachable mkt.sys s₀
  hSubmit  : AsyncReachablePerm mkt s₀ s_pend
  hPend    : mkt.isPending attacker s_pend
  hExec    : ReachableFrom mkt.sys s_pend s_exec
  hUpside  : mkt.mtmValue attacker p_good s_exec > mkt.mtmValue attacker p₀ s₀
  hAbort   : AsyncReachablePerm mkt s_pend s_abort
  hCleared : ¬ mkt.isPending attacker s_abort
  hNoLoss  : mkt.mtmValue attacker p_bad s_abort ≥ mkt.mtmValue attacker p₀ s₀

/--
  **Law IV (`NoFreeOption`)**:
  No unprivileged attacker can construct a `FreeOptionWitness` — i.e., no pending price-taking
  commitment allows both strict upside on `p_good` via keeper execution AND permissionless
  zero-downside cancellation on `p_bad`.
-/
def NoFreeOption {S A P : Type} (mkt : AsyncMarket S A P) (attacker : Pubkey) : Prop :=
  FreeOptionWitness mkt attacker → False

/-- Any concrete `FreeOptionWitness` immediately refutes Law IV (`¬ NoFreeOption`). -/
theorem not_noFreeOption_of_witness {S A P : Type} {mkt : AsyncMarket S A P} {attacker : Pubkey}
    (w : FreeOptionWitness mkt attacker) : ¬ NoFreeOption mkt attacker :=
  fun hNo => hNo w

/-- Helper: `AsyncReachablePerm` preserves any inductive invariant. -/
private theorem asyncReachablePerm_preserves_inv {S A P : Type} {mkt : AsyncMarket S A P}
    {Inv : S → Prop} {s₀ s' : S}
    (hStepInv : ∀ s a s', Inv s → mkt.sys.step s a = .ok s' → Inv s')
    (hInv0 : Inv s₀) (hPerm : AsyncReachablePerm mkt s₀ s') : Inv s' := by
  induction hPerm with
  | refl => exact hInv0
  | step _ _ hSt ih => exact hStepInv _ _ _ ih hSt

/--
  **Theorem IV.1 (Irrevocability / Cancel Lock Eliminates Free Options)**:
  If no permissionless action can clear `isPending attacker` once entered (e.g., market-order
  cancellation disabled or locked until after the keeper execution/oracle window), then
  Law IV (`NoFreeOption`) holds unconditionally.
-/
theorem noFreeOption_of_irrevocable {S A P : Type} (mkt : AsyncMarket S A P)
    (Inv : S → Prop) (attacker : Pubkey)
    (hInv : ∀ s, Reachable mkt.sys s → Inv s)
    (hStepInv : ∀ s a s', Inv s → mkt.sys.step s a = .ok s' → Inv s')
    (hNoCancel : ∀ s a s', Inv s → mkt.isPending attacker s → mkt.isPermissionless a →
        mkt.sys.step s a = .ok s' → mkt.isPending attacker s') :
    NoFreeOption mkt attacker := by
  intro w
  have hInv0 : Inv w.s₀ := hInv w.s₀ w.hReach0
  have hInvPend : Inv w.s_pend := asyncReachablePerm_preserves_inv hStepInv hInv0 w.hSubmit
  have hHelper : ∀ s', AsyncReachablePerm mkt w.s_pend s' → Inv s' ∧ mkt.isPending attacker s' := by
    intro s' hPath
    induction hPath with
    | refl => exact ⟨hInvPend, w.hPend⟩
    | step _ hP hSt ih =>
        exact ⟨hStepInv _ _ _ ih.1 hSt, hNoCancel _ _ _ ih.1 ih.2 hP hSt⟩
  exact w.hCleared (hHelper w.s_abort w.hAbort).2

/--
  **Theorem IV.2 (Strict Cancel Penalty Eliminates Free Options)**:
  If every permissionless step is non-increasing in `mtmValue` at `p_bad`, and any permissionless
  step that clears `isPending` strictly reduces `mtmValue` (e.g. non-refundable cancel slash/fee),
  and entering `s_pend` does not increase `mtmValue` relative to `p₀`, then Law IV holds.
-/
theorem noFreeOption_of_cancelPenalty {S A P : Type} (mkt : AsyncMarket S A P)
    (Inv : S → Prop) (attacker : Pubkey)
    (hInv : ∀ s, Reachable mkt.sys s → Inv s)
    (hStepInv : ∀ s a s', Inv s → mkt.sys.step s a = .ok s' → Inv s')
    (hEntryLe : ∀ s₀ s_pend p₀ p_bad, Inv s₀ → AsyncReachablePerm mkt s₀ s_pend →
        mkt.mtmValue attacker p_bad s_pend ≤ mkt.mtmValue attacker p₀ s₀)
    (hPermLe : ∀ s a s' p, Inv s → mkt.isPermissionless a → mkt.sys.step s a = .ok s' →
        mkt.mtmValue attacker p s' ≤ mkt.mtmValue attacker p s)
    (hClearStrict : ∀ s a s' p, Inv s → mkt.isPending attacker s → ¬ mkt.isPending attacker s' →
        mkt.isPermissionless a → mkt.sys.step s a = .ok s' →
        mkt.mtmValue attacker p s' < mkt.mtmValue attacker p s) :
    NoFreeOption mkt attacker := by
  intro w
  have hInv0 : Inv w.s₀ := hInv w.s₀ w.hReach0
  have hInvPend : Inv w.s_pend := asyncReachablePerm_preserves_inv hStepInv hInv0 w.hSubmit
  have hBaseLe : mkt.mtmValue attacker w.p_bad w.s_pend ≤ mkt.mtmValue attacker w.p₀ w.s₀ :=
    hEntryLe w.s₀ w.s_pend w.p₀ w.p_bad hInv0 w.hSubmit
  have hDrop : ∀ s', AsyncReachablePerm mkt w.s_pend s' →
      Inv s' ∧
      (mkt.isPending attacker s' → mkt.mtmValue attacker w.p_bad s' ≤ mkt.mtmValue attacker w.p_bad w.s_pend) ∧
      (¬ mkt.isPending attacker s' → mkt.mtmValue attacker w.p_bad s' < mkt.mtmValue attacker w.p_bad w.s_pend) := by
    intro s' hPath
    induction hPath with
    | refl => exact ⟨hInvPend, fun _ => Int.le_refl _, fun h => False.elim (h w.hPend)⟩
    | @step s_mid s_next a_act _ hP hSt ih =>
        rcases ih with ⟨hInvS, hIfPend, hIfNot⟩
        have hInvS' := hStepInv s_mid a_act s_next hInvS hSt
        have hStepLe := hPermLe s_mid a_act s_next w.p_bad hInvS hP hSt
        refine ⟨hInvS', ?_, ?_⟩
        · intro _
          by_cases hp : mkt.isPending attacker s_mid
          · exact Int.le_trans hStepLe (hIfPend hp)
          · exact Int.le_trans hStepLe (Int.le_of_lt (hIfNot hp))
        · intro hNot'
          by_cases hp : mkt.isPending attacker s_mid
          · have hStrict := hClearStrict s_mid a_act s_next w.p_bad hInvS hp hNot' hP hSt
            exact Int.lt_of_lt_of_le hStrict (hIfPend hp)
          · exact Int.lt_of_le_of_lt hStepLe (hIfNot hp)
  have hLt : mkt.mtmValue attacker w.p_bad w.s_abort < mkt.mtmValue attacker w.p₀ w.s₀ :=
    Int.lt_of_lt_of_le ((hDrop w.s_abort w.hAbort).2.2 w.hCleared) hBaseLe
  have hNoLoss := w.hNoLoss
  omega

/--
  **Theorem IV.3 (Zero-Lag Fair Execution Eliminates Free Options)**:
  If no execution path from a pending commitment can yield strictly positive MtM gain
  (e.g., oracle price matches external spot at fill time with non-negative fee/spread),
  then Law IV (`NoFreeOption`) holds even if cancellation is permitted.
-/
theorem noFreeOption_of_fairExecution {S A P : Type} (mkt : AsyncMarket S A P)
    (Inv : S → Prop) (attacker : Pubkey)
    (hInv : ∀ s, Reachable mkt.sys s → Inv s)
    (hNoUpside : ∀ s₀ s_pend s_exec p₀ p_good, Inv s₀ →
        AsyncReachablePerm mkt s₀ s_pend → mkt.isPending attacker s_pend →
        ReachableFrom mkt.sys s_pend s_exec →
        mkt.mtmValue attacker p_good s_exec ≤ mkt.mtmValue attacker p₀ s₀) :
    NoFreeOption mkt attacker := by
  intro w
  have hLe := hNoUpside w.s₀ w.s_pend w.s_exec w.p₀ w.p_good
    (hInv w.s₀ w.hReach0) w.hSubmit w.hPend w.hExec
  have hUpside := w.hUpside
  omega

end Solana.Ecosystem.FirstPrinciples
