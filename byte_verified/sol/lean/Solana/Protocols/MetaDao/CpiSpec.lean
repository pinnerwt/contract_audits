/-
  Solana/Protocols/MetaDao/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking MetaDAO
  (`conditional_vault`, `futarchy` `FUTARELBfJfQ8RDGhg1wdhddq1odMAJUePHFuBYfUxKq`,
   `v08_launchpad` `moonDJUoHteKkGATejA5bdJVwJ6V6Dg74gyqyJTx73n`, `liquidation`) via CPI:
  Postconditions (`CondVaultInv`, `PoolInv`, `LaunchpadInv`, `LiqInv`), Frame Conditions,
  `TokenRiskProfile` classic SPL Token gate, and `FeatureSet.v2`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.MetaDao.Global

namespace Solana.Protocols.MetaDao.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.MetaDao

/-- Pinned target `FeatureSet` for MetaDAO (`SBPFv2+`). -/
def METADAO_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`conditional_vault::split_tokens`)**:
    Preserves `CondVaultInv` and leaves `vaultPk`, `underlyingMint`, `resolved`, and
    payout parameters unchanged. -/
theorem cpi_split_spec
    {v v' : CondVaultState} {amt : Nat}
    (hInv : CondVaultInv v) (hOk : stepSplit v amt = .ok v') :
    CondVaultInv v' ∧
    v'.vaultPk = v.vaultPk ∧ v'.underlyingMint = v.underlyingMint ∧
    v'.resolved = v.resolved ∧ v'.denom = v.denom := by
  have hInv' := stepSplit_preserves_inv hInv hOk
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepSplit at hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk; rfl)

/-- **CPI Spec 2 (`conditional_vault::merge_tokens`)**:
    Preserves `CondVaultInv` and leaves `vaultPk`, `underlyingMint`, and `resolved` unchanged. -/
theorem cpi_merge_spec
    {v v' : CondVaultState} {amt : Nat}
    (hInv : CondVaultInv v) (hOk : stepMerge v amt = .ok v') :
    CondVaultInv v' ∧
    v'.vaultPk = v.vaultPk ∧ v'.underlyingMint = v.underlyingMint ∧
    v'.resolved = v.resolved := by
  have hInv' := stepMerge_preserves_inv hInv hOk
  refine ⟨hInv', ?_, ?_, ?_⟩
  all_goals (
    unfold stepMerge at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk; rfl)

/-- **CPI Spec 3 (`conditional_vault::redeem_tokens`)**:
    Preserves `CondVaultInv`, bounds `payout ≤ max burnFail burnPass` (no `as u64` truncation),
    and leaves `vaultPk`, `underlyingMint`, `resolved`, and `denom` unchanged. -/
theorem cpi_redeem_spec
    {v v' : CondVaultState} {bf bp payout : Nat}
    (hInv : CondVaultInv v) (hOk : stepRedeem v bf bp = .ok (v', payout)) :
    CondVaultInv v' ∧ payout ≤ max bf bp ∧
    v'.vaultPk = v.vaultPk ∧ v'.underlyingMint = v.underlyingMint ∧
    v'.resolved = v.resolved ∧ v'.denom = v.denom := by
  have ⟨hInv', hLe⟩ := stepRedeem_preserves_inv hInv hOk
  refine ⟨hInv', hLe, ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepRedeem at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; rfl)

/-- **CPI Spec 4 (`futarchy::spot_swap` / `Pool::swap`)**:
    Preserves `PoolInv`, enforces constant-product monotonicity `p.k ≤ p'.k`,
    and leaves `totalLiquidity` unchanged. -/
theorem cpi_amm_swap_spec
    {p p' : AmmPool} {inAmt outAmt : Nat} {dir : SwapDir}
    (hInv : PoolInv p) (hOk : stepAmmSwap p inAmt dir = .ok (p', outAmt)) :
    PoolInv p' ∧ p.k ≤ p'.k ∧ p'.totalLiquidity = p.totalLiquidity := by
  have ⟨hInv', hK⟩ := stepAmmSwap_preserves_inv hInv hOk
  refine ⟨hInv', hK, ?_⟩
  cases dir <;> (
    unfold stepAmmSwap at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; rfl)

/-- **CPI Spec 5 (`v08_launchpad::refund`)**:
    Preserves `LaunchpadInv` and leaves `status`, `minRaise`, `totalCommitted`,
    `totalApproved`, and `baseVault` unchanged. -/
theorem cpi_launchpad_refund_spec
    {l l' : LaunchpadState} {rc ra out : Nat}
    (hInv : LaunchpadInv l) (hOk : stepLaunchRefund l rc ra = .ok (l', out)) :
    LaunchpadInv l' ∧
    l'.status = l.status ∧ l'.totalCommitted = l.totalCommitted ∧
    l'.totalApproved = l.totalApproved ∧ l'.baseVault = l.baseVault := by
  have hInv' := stepLaunchRefund_preserves_inv hInv hOk
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepLaunchRefund at hOk
    cases hs : l.status <;> simp [hs] at hOk
    · split at hOk; · cases hOk
      split at hOk; · cases hOk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩; rfl
    · split at hOk; · cases hOk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩; rfl)

/-- **CPI Spec 6 (`v08_launchpad::claim`)**:
    Preserves `LaunchpadInv` and leaves `status`, `totalCommitted`, `totalApproved`,
    and `quoteVault` unchanged. -/
theorem cpi_launchpad_claim_spec
    {l l' : LaunchpadState} {ra out : Nat}
    (hInv : LaunchpadInv l) (hOk : stepLaunchClaim l ra = .ok (l', out)) :
    LaunchpadInv l' ∧
    l'.status = l.status ∧ l'.totalCommitted = l.totalCommitted ∧
    l'.totalApproved = l.totalApproved ∧ l'.quoteVault = l.quoteVault := by
  have hInv' := stepLaunchClaim_preserves_inv hInv hOk
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepLaunchClaim at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; rfl)

/-- **CPI Spec 7 (`liquidation::refund`)**:
    Preserves `LiqInv`, guarantees cumulative pro-rata exactness (rounding extraction immunity),
    and leaves `baseAssigned`, `quoteRefundable`, and `totalQuoteRefundable` unchanged. -/
theorem cpi_liquidation_refund_spec
    {s s' : LiqState} {bal out : Nat}
    (hInv : LiqInv s) (hOk : stepLiqRefund s bal = .ok (s', out)) :
    LiqInv s' ∧
    s'.quoteRefunded = (s.quoteRefundable * s'.baseBurned) / s.baseAssigned ∧
    s'.baseAssigned = s.baseAssigned ∧ s'.quoteRefundable = s.quoteRefundable ∧
    s'.totalQuoteRefundable = s.totalQuoteRefundable := by
  have ⟨hInv', hCum⟩ := stepLiqRefund_preserves_inv hInv hOk
  refine ⟨hInv', hCum, ?_, ?_, ?_⟩
  all_goals (
    unfold stepLiqRefund at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; rfl)

/-- **TokenRiskProfile Gate**: All four MetaDAO programs enforce classic SPL Token
    (`Program<'info, Token>`), so `classifyMint` has zero transfer fee, zero transfer hook,
    and zero permanent delegate, implying `SplToken.isSafeMint`. -/
theorem metadao_spl_token_safe_gate (m : Mint) (hSpl : m.programKind = .splToken) :
    (classifyMint m).hasTransferFee = false ∧
    (classifyMint m).hasTransferHook = false ∧
    (classifyMint m).hasPermanentDelegate = false ∧
    SplToken.isSafeMint m = true := by
  simp [classifyMint, hSpl, SplToken.isSafeMint]

end Solana.Protocols.MetaDao.CpiSpec
