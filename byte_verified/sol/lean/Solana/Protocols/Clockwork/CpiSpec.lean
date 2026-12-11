/-
  Solana/Protocols/Clockwork/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Clockwork Thread Automation (`CLoCKyJ6...`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.Clockwork.Global

namespace Solana.Protocols.Clockwork.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.Clockwork

/-- Pinned target `FeatureSet` for Clockwork Thread Program (`anchor-lang 0.29.0`, SBPFv0). -/
def CLOCKWORK_CPI_FEATURES : FeatureSet := CLOCKWORK_FEATURES

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- Clockwork Thread Program settles native SOL lamports only (no SPL token custody);
    however, threads executing SPL CPIs with `PAYER_PUBKEY` expose any SPL tokens owned by
    the worker's `signatory` (CW-1). Classic SPL mints without freeze authority are `Tier0_Safe`
    for downstream target programs invoked by hardened threads. -/
theorem clockwork_classic_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- Any Token-2022 mint with transfer hooks (`Tier3`) or permanent delegate (`Tier4`) is
    **AT RISK** when invoked inside `thread_exec` CPIs (reentrancy surface on `thread` PDA). -/
theorem clockwork_token2022_hook_at_risk (m : Mint)
    (hKind : m.programKind = .token2022) (hHook : m.extensions.transferHook.isSome = true) :
    RiskTier.ofProfile (classifyMint m) ≠ .tier0Safe := by
  intro h
  simp only [RiskTier.ofProfile, classifyMint, hKind, hHook] at h
  split at h <;> cases h

/-! ### 2. Caller-Facing CPI Hoare Specifications (Hardened Protocol) -/

/-- **CPI Spec 1 (`threadCreate`)**: Initializes `tPk` with `amount + MIN_RENT` lamports,
    conserves `payer + thread` lamports, preserves `HardenedInv`, and frames all unrelated accounts. -/
theorem cpi_threadCreate_spec {w w' : ClockworkWorld} {tPk auth payer : Pubkey}
    {amount : Nat} {hasIxs : Bool} {ix : InnerIx} {trig : Trigger} {signers : List Pubkey}
    (hInv : HardenedInv w)
    (hOk : stepHardened w (.threadCreate tPk auth payer amount hasIxs ix trig signers) = .ok w') :
    HardenedInv w' ∧
    (w'.threads tPk).exists_ = true ∧
    (w'.threads tPk).authority = auth ∧
    (w'.threads tPk).lamports = amount + MIN_RENT ∧
    (w'.wallets payer).lamports + (w'.threads tPk).lamports = (w.wallets payer).lamports ∧
    (∀ k, k ≠ tPk → w'.threads k = w.threads k) ∧
    (∀ k, k ≠ payer → w'.wallets k = w.wallets k) := by
  have hInv' := stepHardened_preserves hInv hOk
  unfold stepHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk
  have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  injection hOk with hw'; subst hw'
  refine ⟨hInv', by simp [ClockworkWorld.setThread], by simp [ClockworkWorld.setThread],
          by simp [ClockworkWorld.setThread],
          by simp [ClockworkWorld.setThread, ClockworkWorld.setWallet]; omega,
          fun k hne => by simp [ClockworkWorld.setThread, ClockworkWorld.setWallet, hne],
          fun k hne => by simp [ClockworkWorld.setThread, ClockworkWorld.setWallet, hne]⟩

/-- **CPI Spec 2 (`threadKickoff`)**: Verifies `worker.signatory = sig`, enforces once-only trigger
    and non-empty instructions, conserves `thread + sig` lamports, and frames unrelated accounts. -/
theorem cpi_threadKickoff_spec {w w' : ClockworkWorld} {tPk sig workerPk : Pubkey} {signers : List Pubkey}
    (hInv : HardenedInv w)
    (hOk : stepHardened w (.threadKickoff tPk sig workerPk signers) = .ok w') :
    HardenedInv w' ∧
    (w.workers workerPk).signatory = sig ∧
    (w'.threads tPk).hasExecCtx = true ∧
    (w'.threads tPk).lamports + (w'.wallets sig).lamports =
      (w.threads tPk).lamports + (w.wallets sig).lamports ∧
    (∀ k, k ≠ tPk → w'.threads k = w.threads k) ∧
    (∀ k, k ≠ sig → w'.wallets k = w.wallets k) := by
  have hInv' := stepHardened_preserves hInv hOk
  unfold stepHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk
  have hSig : (w.workers workerPk).signatory = sig := Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  injection hOk with hw'; subst hw'
  refine ⟨hInv', hSig, by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread],
          by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread]; omega,
          fun k hne => by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread, hne],
          fun k hne => by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread, hne]⟩

/-- **CPI Spec 3 (`threadWithdraw`)**: Preserves `HardenedInv`, maintains `lamports ≥ MIN_RENT`,
    conserves `thread + payTo` lamports, and frames all unrelated accounts. -/
theorem cpi_threadWithdraw_spec {w w' : ClockworkWorld} {tPk auth payTo : Pubkey}
    {amount : Nat} {signers : List Pubkey}
    (hInv : HardenedInv w)
    (hOk : stepHardened w (.threadWithdraw tPk auth payTo amount signers) = .ok w') :
    HardenedInv w' ∧
    auth ∈ signers ∧
    (w'.threads tPk).lamports ≥ MIN_RENT ∧
    (w'.threads tPk).lamports + (w'.wallets payTo).lamports =
      (w.threads tPk).lamports + (w.wallets payTo).lamports ∧
    (∀ k, k ≠ tPk → w'.threads k = w.threads k) ∧
    (∀ k, k ≠ payTo → w'.wallets k = w.wallets k) := by
  have hInv' := stepHardened_preserves hInv hOk
  unfold stepHardened at hOk; dsimp only at hOk
  have hSig : auth ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk
  have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  injection hOk with hw'; subst hw'
  refine ⟨hInv', hSig, by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread]; omega,
          by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread]; omega,
          fun k hne => by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread, hne],
          fun k hne => by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread, hne]⟩

/-- **CPI Spec 4 (`threadDelete`)**: Closes `tPk` (`exists_ = false`, `lamports = 0`),
    delivers full `t.lamports` to `closeTo`, preserves `HardenedInv`, and frames unrelated accounts. -/
theorem cpi_threadDelete_spec {w w' : ClockworkWorld} {tPk auth closeTo : Pubkey} {signers : List Pubkey}
    (hInv : HardenedInv w)
    (hOk : stepHardened w (.threadDelete tPk auth closeTo signers) = .ok w') :
    HardenedInv w' ∧
    auth ∈ signers ∧
    (w'.threads tPk).exists_ = false ∧
    (w'.threads tPk).lamports = 0 ∧
    (w'.wallets closeTo).lamports = (w.wallets closeTo).lamports + (w.threads tPk).lamports ∧
    (∀ k, k ≠ tPk → w'.threads k = w.threads k) ∧
    (∀ k, k ≠ closeTo → w'.wallets k = w.wallets k) := by
  have hInv' := stepHardened_preserves hInv hOk
  unfold stepHardened at hOk; dsimp only at hOk
  have hSig : auth ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; injection hOk with hw'; subst hw'
  exact ⟨hInv', hSig, by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread],
         by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread],
         by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread],
         fun k hne => by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread, hne],
         fun k hne => by simp [ClockworkWorld.setWallet, ClockworkWorld.setThread, hne]⟩

end Solana.Protocols.Clockwork.CpiSpec
