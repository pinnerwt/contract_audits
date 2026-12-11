/-
  Solana/Protocols/PhoenixV1/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking Phoenix v1
  (`PhoeNiXZ8ByJGLkxNfZRnkUfjvmuYqLR89jjFHGqdXY`) via CPI:
  Postconditions (`MarketInv` / base & quote vault solvency), Frame Conditions,
  `TokenRiskProfile` SPL-Token-only gate, and `FeatureSet.v2`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.PhoenixV1.Global

namespace Solana.Protocols.PhoenixV1.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.PhoenixV1

/-- Pinned target `FeatureSet` for Phoenix v1 (`SBPFv2+`). -/
def PHOENIX_V1_FEATURES : FeatureSet := FeatureSet.v2

/-- **Frame Helper**: `SplToken.transferChecked` (used by Phoenix v1 under `Tokenkeg`)
    never modifies any token account `pk` distinct from `srcPk` and `dstPk`. -/
theorem spl_transfer_frame
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ srcPk) (hNeDst : pk ≠ dstPk)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

/-- **CPI Spec 1 (`DepositFunds`)**:
    Invoking `DepositFunds` preserves `MarketInv`, both vault solvency bounds, and leaves
    `marketAuthority`, `baseVaultPk`, `quoteVaultPk`, `feeRecipient`, and `unclaimedFees` unchanged. -/
theorem cpi_deposit_spec
    {s s' : PhoenixState} {baseLots quoteLots : Nat}
    (hInv : MarketInv s)
    (hOk : stepDeposit s baseLots quoteLots = .ok s') :
    MarketInv s' ∧
    s'.totalBaseFree + s'.totalBaseLocked ≤ s'.baseVaultLots ∧
    s'.totalQuoteFree + s'.totalQuoteLocked + s'.unclaimedFees ≤ s'.quoteVaultLots ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feeRecipient = s.feeRecipient ∧
    s'.unclaimedFees = s.unclaimedFees := by
  have hInv' := stepDeposit_preserves_inv hInv hOk
  unfold stepDeposit at hOk; split at hOk; · cases hOk
  simp only [Except.ok.injEq] at hOk; subst hOk
  exact ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`WithdrawFunds`)**:
    Invoking `WithdrawFunds` preserves `MarketInv`, both vault solvency bounds, and leaves
    `marketAuthority`, `baseVaultPk`, `quoteVaultPk`, `feeRecipient`, and `unclaimedFees` unchanged. -/
theorem cpi_withdraw_spec
    {s s' : PhoenixState} {reqBase reqQuote : Nat}
    (hInv : MarketInv s)
    (hOk : stepWithdraw s reqBase reqQuote = .ok s') :
    MarketInv s' ∧
    s'.totalBaseFree + s'.totalBaseLocked ≤ s'.baseVaultLots ∧
    s'.totalQuoteFree + s'.totalQuoteLocked + s'.unclaimedFees ≤ s'.quoteVaultLots ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feeRecipient = s.feeRecipient ∧
    s'.unclaimedFees = s.unclaimedFees := by
  have hInv' := stepWithdraw_preserves_inv hInv hOk
  unfold stepWithdraw at hOk; split at hOk; · cases hOk
  simp only [Except.ok.injEq] at hOk; subst hOk
  exact ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`Swap` / `PlaceLimitOrder` / `PlaceLimitOrderWithFreeFunds`)**:
    Invoking `place_order` preserves `MarketInv`, both vault solvency bounds, and leaves
    `marketAuthority`, `baseVaultPk`, `quoteVaultPk`, and `feeRecipient` unchanged. -/
theorem cpi_place_order_spec
    {s s' : PhoenixState} {side : Side} {mB mQ pB pQ fU : Nat} {uof : Bool}
    (hInv : MarketInv s)
    (hOk : stepPlaceOrder s side mB mQ pB pQ fU uof = .ok s') :
    MarketInv s' ∧
    s'.totalBaseFree + s'.totalBaseLocked ≤ s'.baseVaultLots ∧
    s'.totalQuoteFree + s'.totalQuoteLocked + s'.unclaimedFees ≤ s'.quoteVaultLots ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feeRecipient = s.feeRecipient := by
  have hInv' := stepPlaceOrder_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepPlaceOrder at hOk; dsimp only at hOk
    cases side with
    | bid =>
      dsimp only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk <;> (simp only [Except.ok.injEq] at hOk; subst hOk; rfl)
    | ask =>
      dsimp only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk <;> (simp only [Except.ok.injEq] at hOk; subst hOk; rfl))

/-- **CPI Spec 4 (`ReduceOrder` / `CancelOrders`)**:
    Cancelling or reducing an order preserves `MarketInv`, both vault solvency bounds, and leaves
    `marketAuthority`, `baseVaultPk`, `quoteVaultPk`, `feeRecipient`, and `unclaimedFees` unchanged. -/
theorem cpi_reduce_or_cancel_spec
    {s s' : PhoenixState} {side : Side} {lots : Nat} {cf : Bool}
    (hInv : MarketInv s)
    (hOk : stepReduceOrCancel s side lots cf = .ok s') :
    MarketInv s' ∧
    s'.totalBaseFree + s'.totalBaseLocked ≤ s'.baseVaultLots ∧
    s'.totalQuoteFree + s'.totalQuoteLocked + s'.unclaimedFees ≤ s'.quoteVaultLots ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feeRecipient = s.feeRecipient ∧
    s'.unclaimedFees = s.unclaimedFees := by
  have hInv' := stepReduceOrCancel_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepReduceOrCancel at hOk
    cases side <;> (dsimp only at hOk; split at hOk; · cases hOk
                    split at hOk <;> (simp only [Except.ok.injEq] at hOk; subst hOk; rfl)))

/-- **CPI Spec 5 (`CollectFees`)**:
    Permissionless `CollectFees` preserves `MarketInv`, zeros `unclaimedFees`, preserves
    `baseVaultLots`, and leaves `marketAuthority`, `baseVaultPk`, `quoteVaultPk`, `feeRecipient` unchanged. -/
theorem cpi_collect_fees_spec
    {s : PhoenixState} (hInv : MarketInv s) :
    let s' := stepCollectFees s
    MarketInv s' ∧
    s'.unclaimedFees = 0 ∧
    s'.baseVaultLots = s.baseVaultLots ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feeRecipient = s.feeRecipient := by
  have hInv' := stepCollectFees_preserves_inv hInv
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 6 (SPL-Token-Only Mint Safety Gate)**:
    Any mint accepted by Phoenix v1 (`spl_token::id()`) satisfies `isSafeMint` and has zero
    Token-2022 transfer-fee, hook, or permanent-delegate exposure. -/
theorem cpi_mint_safety_gate (m : Mint) (hLegacy : m.programKind = .splToken) :
    isSafeMint m ∧
    (classifyMint m).hasTransferFee = false ∧
    (classifyMint m).hasTransferHook = false ∧
    (classifyMint m).hasPermanentDelegate = false := by
  refine ⟨phoenixV1_splToken_only_isSafeMint m hLegacy, ?_, ?_, ?_⟩
  all_goals simp [classifyMint, hLegacy]

end Solana.Protocols.PhoenixV1.CpiSpec
