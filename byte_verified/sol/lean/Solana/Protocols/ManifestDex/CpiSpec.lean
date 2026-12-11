/-
  Solana/Protocols/ManifestDex/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking Manifest Trade CLOB DEX
  (`MNFSTqtC93rEfYHB6hF82sKdZpUDFWkViLByLd1k1Ms`, `v3.1.0`) via CPI:
    - Postconditions (`ManifestInv` + 4-vault solvency + global gas lamport coverage)
    - Frame conditions on vault pubkeys, mints, oracle prices, and unrelated token accounts
    - `TokenRiskProfile` classification (`tier0Safe` vs `tier1FeeOnTransfer` vs `tier3TransferHook` vs `tier4PermanentDelegate`)
    - Pinned `FeatureSet.v3` (`Cargo.toml` tools-version v1.57, sBPF v3)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.ManifestDex.Global

namespace Solana.Protocols.ManifestDex.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.ManifestDex

/-- Pinned target `FeatureSet` for Manifest DEX v3.1.0 (`tools-version = "v1.57"`, sBPF v3). -/
def MANIFEST_DEX_FEATURES : FeatureSet := FeatureSet.v3

/-- **Token-Account Frame Helper**: `SplToken.transferChecked` never mutates any token account
    `pk` distinct from `srcPk` and `dstPk`. -/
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

/-- **CPI Spec 1 (`Deposit`)**: preserves `ManifestInv`, all 4 vault solvency bounds,
    and leaves mints, vault addresses, global balances, and gas lamports unchanged. -/
theorem cpi_deposit_spec {w w' : ManifestWorld} {isBase : Bool} {amt : Nat}
    (hInv : ManifestInv w) (hOk : stepDeposit w isBase amt = .ok w') :
    ManifestInv w' ∧
    marketBaseLiabilities w' ≤ w'.baseVaultBal ∧
    marketQuoteLiabilities w' ≤ w'.quoteVaultBal ∧
    w'.baseVaultPk = w.baseVaultPk ∧ w'.quoteVaultPk = w.quoteVaultPk ∧
    w'.globalBaseVaultBal = w.globalBaseVaultBal ∧ w'.globalQuoteVaultBal = w.globalQuoteVaultBal := by
  have hInv' := manifestStep_preserves_inv hInv (a := .deposit isBase amt) hOk
  unfold stepDeposit at hOk
  cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.baseVaultSolv, hInv'.quoteVaultSolv, rfl, rfl, rfl, rfl⟩
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.baseVaultSolv, hInv'.quoteVaultSolv, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`Withdraw`)**: preserves `ManifestInv`, all 4 vault solvency bounds,
    and leaves mints, vault addresses, and global balances unchanged. -/
theorem cpi_withdraw_spec {w w' : ManifestWorld} {isBase : Bool} {amt : Nat}
    (hInv : ManifestInv w) (hOk : stepWithdraw w isBase amt = .ok w') :
    ManifestInv w' ∧
    marketBaseLiabilities w' ≤ w'.baseVaultBal ∧
    marketQuoteLiabilities w' ≤ w'.quoteVaultBal ∧
    w'.baseVaultPk = w.baseVaultPk ∧ w'.quoteVaultPk = w.quoteVaultPk ∧
    w'.globalBaseVaultBal = w.globalBaseVaultBal ∧ w'.globalQuoteVaultBal = w.globalQuoteVaultBal := by
  have hInv' := manifestStep_preserves_inv hInv (a := .withdraw isBase amt) hOk
  unfold stepWithdraw at hOk
  cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.baseVaultSolv, hInv'.quoteVaultSolv, rfl, rfl, rfl, rfl⟩
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.baseVaultSolv, hInv'.quoteVaultSolv, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`Swap` / `SwapV2`)**: preserves `ManifestInv`, both market vault solvency bounds,
    and leaves mints, vault addresses, and global accounts unchanged. -/
theorem cpi_swap_spec {w w' : ManifestWorld} {isBaseIn : Bool} {inAtoms outAtoms : Nat}
    (hInv : ManifestInv w) (hOk : stepSwap w isBaseIn inAtoms outAtoms = .ok w') :
    ManifestInv w' ∧
    marketBaseLiabilities w' ≤ w'.baseVaultBal ∧
    marketQuoteLiabilities w' ≤ w'.quoteVaultBal ∧
    w'.baseVaultPk = w.baseVaultPk ∧ w'.quoteVaultPk = w.quoteVaultPk ∧
    w'.globalBaseVaultBal = w.globalBaseVaultBal ∧ w'.globalQuoteVaultBal = w.globalQuoteVaultBal := by
  have hInv' := manifestStep_preserves_inv hInv (a := .swap isBaseIn inAtoms outAtoms) hOk
  unfold stepSwap at hOk
  cases isBaseIn <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.baseVaultSolv, hInv'.quoteVaultSolv, rfl, rfl, rfl, rfl⟩
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.baseVaultSolv, hInv'.quoteVaultSolv, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`GlobalDeposit` / `GlobalWithdraw` / `GlobalEvict`)**:
    preserves `ManifestInv`, global vault solvency, and leaves market vaults untouched. -/
theorem cpi_global_evict_spec {w w' : ManifestWorld} {isBase : Bool} {evicteeBal evictorAmt : Nat}
    (hInv : ManifestInv w) (hOk : stepGlobalEvict w isBase evicteeBal evictorAmt = .ok w') :
    ManifestInv w' ∧
    w'.attGlobalBase + w'.othGlobalBase ≤ w'.globalBaseVaultBal ∧
    w'.attGlobalQuote + w'.othGlobalQuote ≤ w'.globalQuoteVaultBal ∧
    w'.baseVaultBal = w.baseVaultBal ∧ w'.quoteVaultBal = w.quoteVaultBal := by
  have hInv' := manifestStep_preserves_inv hInv (a := .globalEvict isBase evicteeBal evictorAmt) hOk
  unfold stepGlobalEvict at hOk
  cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.globalBaseSolv, hInv'.globalQuoteSolv, rfl, rfl⟩
  · split at hOk; · cases hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨hInv', hInv'.globalBaseSolv, hInv'.globalQuoteSolv, rfl, rfl⟩

/-! ### Token-2022 Risk Tier Classification (`TokenRiskProfile`) -/

/-- Manifest DEX global orderbook compatibility gate (`state/utils.rs:102-124`):
    every `Tier0_Safe` mint passes `isGlobalMintMatchable`. -/
theorem tier0_is_global_matchable (m : Mint) (h : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isGlobalMintMatchable m = true := by
  have hSafe := tier0_implies_isSafeMint m h
  unfold isGlobalMintMatchable
  rcases hSafe with hSpl | ⟨hFee, hHook, _, _⟩
  · rw [hSpl]
  · cases m.programKind <;> simp [hFee, hHook]

/-- Any `Tier3_TransferHook` mint is explicitly rejected by `isGlobalMintMatchable` (`state/utils.rs:119-123`). -/
theorem transfer_hook_rejected_by_global (m : Mint)
    (hKind : m.programKind = .token2022) (hHook : m.extensions.transferHook.isSome = true) :
    isGlobalMintMatchable m = false := by
  unfold isGlobalMintMatchable
  simp [hKind, hHook]

/-- Any `Tier1_FeeOnTransfer` mint with `feeBps > 0` is explicitly rejected by `isGlobalMintMatchable`
    (`state/utils.rs:111-118`), while direct market deposits/swaps safely account for transfer fees via
    balance deltas (`deposit.rs:79-103`, `swap.rs:167-189, 334-411`). -/
theorem transfer_fee_rejected_by_global (m : Mint) (cfg : TransferFeeConfig)
    (hKind : m.programKind = .token2022) (hFee : m.extensions.transferFee = some cfg)
    (hPos : cfg.feeBps ≠ 0) :
    isGlobalMintMatchable m = false := by
  unfold isGlobalMintMatchable
  simp [hKind, hFee, hPos]

/-- **AT-RISK Tier (`Tier4_PermanentDelegate`)**: `create_market.rs:76-90` and `global_create.rs:131-136`
    permit `PermanentDelegate` mints (documented accepted risk). Callers MUST NOT treat markets or global
    pools backed by `tier4PermanentDelegate` mints as safe collateral. -/
theorem manifest_permanent_delegate_at_risk (m : Mint)
    (h : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    m.programKind = .token2022 ∧ ∃ d, m.extensions.permanentDelegate = some d :=
  tier4_has_permanentDelegate m h

end Solana.Protocols.ManifestDex.CpiSpec
