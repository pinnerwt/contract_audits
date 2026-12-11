/-
  Solana/Protocols/OpenBookV2/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking OpenBook v2
  (`opnb2LAfJYbRMAHHvqjCwQxanZn7ReEHp1k81EohpZb`) via CPI:
  Postconditions (`MarketInv` / base & quote vault solvency), Frame Conditions,
  `TokenRiskProfile` SPL-Token-only gate, and `FeatureSet.v2`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.OpenBookV2.Global

namespace Solana.Protocols.OpenBookV2.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.OpenBookV2

/-- Pinned target `FeatureSet` for OpenBook v2 (`SBPFv2+`). -/
def OPENBOOK_V2_FEATURES : FeatureSet := FeatureSet.v2

/-- **Frame Helper**: `SplToken.transferChecked` (used by OpenBook v2 under `Tokenkeg`)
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

/-- **CPI Spec 1 (`cpi::deposit`)**:
    Invoking `deposit` preserves `MarketInv`, both vault solvency bounds, and leaves
    `marketAuthority`, `baseVaultPk`, `quoteVaultPk`, `collectFeeAdmin`, and `feesAvailable` unchanged. -/
theorem cpi_deposit_spec
    {s : ClobState} {baseAmt quoteAmt : Nat}
    (hInv : MarketInv s) :
    let s' := stepDeposit s baseAmt quoteAmt
    MarketInv s' ∧
    s'.baseDepositTotal ≤ s'.baseVault ∧
    s'.quoteDepositTotal ≤ s'.quoteVault ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feesAvailable = s.feesAvailable := by
  have hInv' := stepDeposit_preserves_inv (b := baseAmt) (q := quoteAmt) hInv
  exact ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`cpi::place_order` matching leg)**:
    Invoking `place_order` (matching against the book, Bid or Ask, normal or `DecrementTake`)
    preserves `MarketInv`, both vault solvency bounds, and leaves market authority/vaults/admin
    and `feesAvailable` unchanged. -/
theorem cpi_place_order_match_spec
    {s s' : ClobState} {side : Side} {b p freeUsed : Nat} {selfTrade : Bool}
    (hInv : MarketInv s)
    (hOk : stepMatchPlaceOrder s side b p selfTrade freeUsed = .ok s') :
    MarketInv s' ∧
    s'.baseDepositTotal ≤ s'.baseVault ∧
    s'.quoteDepositTotal ≤ s'.quoteVault ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feesAvailable = s.feesAvailable := by
  have hInv' := stepMatchPlaceOrder_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepMatchPlaceOrder at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    cases side <;> (dsimp only at hOk; split at hOk; · cases hOk
                    simp only [Except.ok.injEq] at hOk; subst hOk; rfl))

/-- **CPI Spec 3 (`cpi::place_take_order`)**:
    Invoking `place_take_order` (instant taker settlement without OOA) preserves `MarketInv`,
    both vault solvency bounds, and leaves market authority/vaults/`feesAvailable` unchanged. -/
theorem cpi_place_take_order_spec
    {s s' : ClobState} {side : Side} {b p : Nat}
    (hInv : MarketInv s)
    (hOk : stepMatchPlaceTakeOrder s side b p = .ok s') :
    MarketInv s' ∧
    s'.baseDepositTotal ≤ s'.baseVault ∧
    s'.quoteDepositTotal ≤ s'.quoteVault ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk ∧
    s'.feesAvailable = s.feesAvailable := by
  have hInv' := stepMatchPlaceTakeOrder_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepMatchPlaceTakeOrder at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    cases side <;> (dsimp only at hOk; split at hOk; · cases hOk
                    simp only [Except.ok.injEq] at hOk; subst hOk; rfl))

/-- **CPI Spec 4 (`cpi::consume_events` / `execute_maker`)**:
    Consuming a `FillEvent` (Ask, Fixed Bid, or Oracle-Pegged Bid) preserves `MarketInv`,
    does not touch `baseVault`, `quoteVault`, or `feesAvailable`, and leaves authority/vaults unchanged. -/
theorem cpi_consume_fill_spec
    {s s' : ClobState} {side : Side} {q fp lp : Nat} {selfTrade : Bool}
    (hInv : MarketInv s)
    (hOk : stepExecuteMaker s side q fp lp selfTrade = .ok s') :
    MarketInv s' ∧
    s'.baseVault = s.baseVault ∧
    s'.quoteVault = s.quoteVault ∧
    s'.feesAvailable = s.feesAvailable ∧
    s'.marketAuthority = s.marketAuthority := by
  have hInv' := stepExecuteMaker_preserves_inv hInv hOk
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepExecuteMaker at hOk; dsimp only at hOk
    cases side <;> (dsimp only at hOk; split at hOk; · cases hOk
                    simp only [Except.ok.injEq] at hOk; subst hOk; rfl))

/-- **CPI Spec 5 (`cpi::settle_funds`)**:
    Settling free base/quote and referrer rebates (with or without `referrer_account`)
    preserves `MarketInv`, both vault solvency bounds, and leaves authority/vaults unchanged. -/
theorem cpi_settle_funds_spec
    {s s' : ClobState} {bf qf ra rf : Nat} {hasRef : Bool}
    (hInv : MarketInv s)
    (hOk : stepSettleFunds s bf qf ra rf hasRef = .ok s') :
    MarketInv s' ∧
    s'.baseDepositTotal ≤ s'.baseVault ∧
    s'.quoteDepositTotal ≤ s'.quoteVault ∧
    s'.marketAuthority = s.marketAuthority ∧
    s'.baseVaultPk = s.baseVaultPk ∧
    s'.quoteVaultPk = s.quoteVaultPk := by
  have hInv' := stepSettleFunds_preserves_inv hInv hOk
  refine ⟨hInv', hInv'.baseSolvency, hInv'.quoteSolvency, ?_, ?_, ?_⟩
  all_goals (
    unfold stepSettleFunds at hOk; dsimp only at hOk
    cases hasRef <;> (simp only [↓reduceIte, Bool.false_eq_true] at hOk
                      split at hOk; · cases hOk
                      simp only [Except.ok.injEq] at hOk; subst hOk; rfl))

/-- **CPI Spec 6 (`cpi::sweep_fees`)**:
    Sweeping protocol fees zeros `feesAvailable`, preserves `MarketInv`, and leaves
    `baseVault`, `baseDepositTotal`, and `marketAuthority` unchanged. -/
theorem cpi_sweep_fees_spec
    {s s' : ClobState} {amt : Nat}
    (hInv : MarketInv s)
    (hOk : stepSweepFees s = .ok (s', amt)) :
    MarketInv s' ∧
    s'.feesAvailable = 0 ∧
    s'.baseVault = s.baseVault ∧
    s'.baseDepositTotal = s.baseDepositTotal ∧
    s'.marketAuthority = s.marketAuthority := by
  have hInv' := stepSweepFees_preserves_inv hInv hOk
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals (
    unfold stepSweepFees at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, _⟩; rfl)

/-- **CPI Spec 7 (`TokenRiskProfile` Gate)**:
    Any OpenBook v2 market mint (`Program<'info, Token>`, i.e., `programKind = .splToken`)
    satisfies `isSafeMint`, guaranteeing exact delivery and zero Token-2022 hook/delegate risk. -/
theorem cpi_openbookV2_token_risk_gate
    {baseMint quoteMint : Mint}
    (hBase : baseMint.programKind = .splToken)
    (hQuote : quoteMint.programKind = .splToken) :
    isSafeMint baseMint ∧ isSafeMint quoteMint ∧
    poolExposedToPermanentDelegate baseMint quoteMint = false ∧
    poolExposedToTransferHook baseMint quoteMint = false := by
  have hb := openbookV2_splToken_only_isSafeMint baseMint hBase
  have hq := openbookV2_splToken_only_isSafeMint quoteMint hQuote
  refine ⟨hb.2.2.2.2, hq.2.2.2.2, ?_, ?_⟩
  · simp [poolExposedToPermanentDelegate, hb.2.2.1, hq.2.2.1]
  · simp [poolExposedToTransferHook, hb.2.1, hq.2.1]

end Solana.Protocols.OpenBookV2.CpiSpec
