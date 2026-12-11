/-
  Solana/Protocols/DriftJitProxy/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols/bots invoking
  Drift JIT Proxy (`jit_proxy`, `J1TnP8zvVxbtF5KFp5xRmWuvG9McnhzmBd9XGfCyuxFP`).

  Exports:
    - Pinned `FeatureSet.v2` (`DRIFT_JIT_PROXY_FEATURES`)
    - Caller-facing CPI Hoare-triple for `jit` / `jit_signed_msg` (`cpi_jit_spec`):
      * `ProxyInv` & `GlobalVaultSolvency` preservation
      * Maker authority authentication (`caller = s.userAuthority maker`)
      * Self-trade prevention (`maker ≠ taker`)
      * Frame condition on unrelated users (`u ≠ maker`, `u ≠ taker`)
    - Caller-facing CPI Hoare-triple for `check_order_constraints` (`cpi_check_order_constraints_spec`):
      * Read-only state preservation (`s' = s`)
      * Exact `minPos ≤ currentPos + openAsks` and `currentPos + openBids ≤ maxPos` postconditions
    - Caller-facing CPI Hoare-triple for `arb_perp` (`cpi_arb_perp_spec`):
      * `ProxyInv` preservation, authority authentication, `bestBid ≥ bestAsk`, frame condition
    - `TokenRiskProfile` classification for Drift JIT Proxy (stateless Drift v2 proxy;
      inherits Drift spot/quote SPL Token risk profile, no direct SPL token custody)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.DriftJitProxy.Global

namespace Solana.Protocols.DriftJitProxy.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.DriftJitProxy

/--
  **CPI Spec 1 (`cpi::jit` / `cpi::jit_signed_msg`)**:
  Invoking `jit` or `jit_signed_msg` from a state satisfying `ProxyInv`:
    1. Preserves `ProxyInv` (vault solvency);
    2. Enforces `caller = s.userAuthority maker` (signer authorization) and `maker ≠ taker`;
    3. Leaves `vaultBal` and `totalLiabilities` unchanged (stateless proxy);
    4. **Frame Condition**: leaves every unrelated user `u` (`u ≠ maker`, `u ≠ taker`) untouched.
-/
theorem cpi_jit_spec
    {s s' : JitProxyState} {caller maker taker u : Pubkey}
    {mt : MarketType} {pt : PriceType} {td : PositionDirection}
    {bid ask op maxP minP : Int} {tp ab aa mos fill : Nat} {sm : Bool}
    (hInv     : ProxyInv s)
    (hNeMaker : u ≠ maker)
    (hNeTaker : u ≠ taker)
    (hOk      : stepJit s (.jit caller maker taker mt pt td bid ask op maxP minP tp ab aa mos fill sm) = .ok s') :
    ProxyInv s' ∧
    caller = s.userAuthority maker ∧
    maker ≠ taker ∧
    s'.vaultBal = s.vaultBal ∧
    s'.userPos u = s.userPos u ∧
    s'.orderUnfilled u = s.orderUnfilled u ∧
    s'.userEquity u = s.userEquity u := by
  have hInv' := stepJit_preserves_inv hInv hOk
  simp only [stepJit] at hOk
  have ⟨hAuth, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hNeMT, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hpl : checkPositionLimits maxP minP td.opposite (Nat.max (s.orderUnfilled taker) mos)
                (s.userPos maker) mos with
  | error e => simp [hpl] at hOk
  | ok maxFill =>
    simp only [hpl] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk
    subst hOk
    have hAuthEq : caller = s.userAuthority maker := Classical.byContradiction hAuth
    refine ⟨hInv', hAuthEq, hNeMT, rfl, ?_, ?_, rfl⟩
    · simp [updateMap, hNeMaker]
    · simp [updateMap, hNeTaker]

/--
  **CPI Spec 2 (`cpi::check_order_constraints`)**:
  Read-only assertion instruction:
    1. Mutates ZERO state (`s' = s`);
    2. Guarantees `s.userPos user + openBids ≤ maxPos` and `s.userPos user + openAsks ≥ minPos`.
-/
theorem cpi_check_order_constraints_spec
    {s s' : JitProxyState} {user : Pubkey} {maxPos minPos openBids openAsks : Int}
    (hOk : stepJit s (.checkOrderConstraints user maxPos minPos openBids openAsks) = .ok s') :
    s' = s ∧
    s.userPos user + openBids ≤ maxPos ∧
    s.userPos user + openAsks ≥ minPos := by
  simp only [stepJit] at hOk
  cases hc : checkOrderConstraint maxPos minPos (s.userPos user) openBids openAsks with
  | error e => simp [hc] at hOk
  | ok u =>
    simp only [hc, Except.ok.injEq] at hOk
    unfold checkOrderConstraint at hc
    have ⟨hNotGt, hc⟩ := ite_err_eq_ok hc
    have ⟨hNotLt, _⟩ := ite_err_eq_ok hc
    exact ⟨hOk.symm, by omega, by omega⟩

/--
  **CPI Spec 3 (`cpi::arb_perp`)**:
  Invoking `arb_perp` from a state satisfying `ProxyInv`:
    1. Preserves `ProxyInv`;
    2. Enforces `caller = s.userAuthority user` and `bestBid ≥ bestAsk`;
    3. Guarantees `s'.userQuote user > s.userQuote user`;
    4. **Frame Condition**: leaves every unrelated user `u ≠ user` untouched.
-/
theorem cpi_arb_perp_spec
    {s s' : JitProxyState} {caller user u : Pubkey}
    {bestBid bestAsk : Nat} {arbPnl settledFunding : Int}
    (hInv : ProxyInv s)
    (hNe  : u ≠ user)
    (hOk  : stepArb s (.arbPerp caller user bestBid bestAsk arbPnl settledFunding) = .ok s') :
    ProxyInv s' ∧
    caller = s.userAuthority user ∧
    bestBid ≥ bestAsk ∧
    s'.userQuote user > s.userQuote user ∧
    s'.userQuote u = s.userQuote u ∧
    s'.userEquity u = s.userEquity u := by
  have hInv' := stepArb_preserves_inv hInv hOk
  simp only [stepArb] at hOk
  have ⟨hAuth, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hBidGeAsk, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hQuoteGt, hOk⟩ := ite_err_eq_ok hOk
  simp only [Except.ok.injEq] at hOk
  subst hOk
  have hAuthEq : caller = s.userAuthority user := Classical.byContradiction hAuth
  refine ⟨hInv', hAuthEq, by omega, ?_, ?_, rfl⟩
  · simp only [updateMap, ite_true]; omega
  · simp [updateMap, hNe]

/-! ### Token Risk Classification (`Solana.Protocols.TokenRiskProfile`) -/

/-- Drift JIT Proxy holds zero SPL token vaults directly (all token transfers occur inside
    Drift v2). Only `tier0Safe` mints (legacy SPL Token or extension-free Token-2022 without
    TransferFee/TransferHook/PermanentDelegate) are safe for underlying Drift spot markets. -/
def isJitProxySafeMint (m : Mint) : Bool :=
  RiskTier.ofProfile (classifyMint m) == .tier0Safe

theorem jitProxySafeMint_implies_isSafeMint (m : Mint) (h : isJitProxySafeMint m = true) :
    SplToken.isSafeMint m := by
  unfold isJitProxySafeMint at h
  simp only [beq_iff_eq] at h
  unfold RiskTier.ofProfile at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hPD hTH hNF hTF
          have hNT : (classifyMint m).isNonTransferable = false := by
            cases h1 : (classifyMint m).isNonTransferable
            · rfl
            · simp [h1] at hNF
          exact cleanProfile_implies_isSafeMint m (by simpa using hTF) (by simpa using hTH)
            (by simpa using hPD) hNT

end Solana.Protocols.DriftJitProxy.CpiSpec
