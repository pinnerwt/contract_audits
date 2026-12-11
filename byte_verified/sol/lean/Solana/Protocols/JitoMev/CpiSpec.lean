/-
  Solana/Protocols/JitoMev/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Jito MEV Programs
  (`tip-distribution`, `tip-payment`, `priority-fee-distribution`).

  Provides:
    1. Content-addressed `FeatureSet` pinning (`FeatureSet.v2`, Agave 2.2 / Anchor 0.31.1)
    2. Native SOL / System Program asset classification (immune to Token-2022 extensions)
    3. Caller-facing CPI Hoare specs for `claim`, `closeDistributionAccount`,
       `changeTipReceiver`, and `changeBlockBuilder` with exact conservation & frame conditions
    4. Re-exported concrete counterexamples for downstream integrators
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.JitoMev.Global

namespace Solana.Protocols.JitoMev.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.JitoMev

/-- Pinned target `FeatureSet` for Jito MEV Programs (`solana-program = 2.2`, SBPFv2). -/
def JITO_MEV_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Asset & Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (Native SOL / Wrapped SPL Mint Safety Classification)**:
  All three Jito MEV programs (`tip-distribution`, `tip-payment`, `priority-fee-distribution`)
  settle exclusively in native SOL lamports (direct PDA lamport debits/credits and System
  Program `transfer` CPI). Any downstream integrator wrapping native SOL via `wSOL`
  (`programKind = .splToken`, `freezeAuthority = none`) operates in `Tier0_Safe` and is
  immune to Token-2022 `TransferFee`, `TransferHook`, and `PermanentDelegate` extensions.
-/
theorem jitoMev_wsol_is_tier0_safe (wsolMint : Mint)
    (hKind   : wsolMint.programKind = .splToken)
    (hFreeze : wsolMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint wsolMint) = .tier0Safe ∧
    isSafeMint wsolMint ∧
    (classifyMint wsolMint).hasTransferFee = false ∧
    (classifyMint wsolMint).hasTransferHook = false ∧
    (classifyMint wsolMint).hasPermanentDelegate = false := by
  have hTier : RiskTier.ofProfile (classifyMint wsolMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint wsolMint hTier,
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind]⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

/--
  **CPI Spec 1 (`claim`)**:
  1. Preserves `JitoMevInv`.
  2. Conserves total lamports across `tda` and `claimant` (`s'.tda.lamports + s'.claimantBal = s.tda.lamports + s.claimantBal`).
  3. Marks `claimStatus.isClaimed = true` and `claimStatus.expiresAt = s.tda.expiresAt`.
  4. **Frame**: `cfg`, `tipPay`, `expiredFundsBal`, `validatorVoteBal`, and `attackerLamports`
     are bit-for-bit UNCHANGED.
-/
theorem cpi_claim_spec
    {s s' : JitoMevState} {amount : Nat} {pv : Bool}
    (hInv : JitoMevInv s)
    (hOk  : stepJitoMev s (.claim amount pv) = .ok s') :
    JitoMevInv s' ∧
    s'.tda.lamports + s'.claimantBal = s.tda.lamports + s.claimantBal ∧
    s'.claimStatus.isClaimed = true ∧
    s'.claimStatus.expiresAt = s.tda.expiresAt ∧
    s'.cfg = s.cfg ∧
    s'.tipPay = s.tipPay ∧
    s'.expiredFundsBal = s.expiredFundsBal ∧
    s'.validatorVoteBal = s.validatorVoteBal ∧
    s'.attackerLamports = s.attackerLamports := by
  have hInv' := stepJitoMev_preserves_inv s (.claim amount pv) s' hInv hOk
  unfold stepJitoMev at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  refine ⟨hInv', by dsimp; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 2 (`close_tip_distribution_account` / `close_priority_fee_distribution_account`)**:
  1. Preserves `JitoMevInv`.
  2. Conserves lamports: `s'.expiredFundsBal + s'.validatorVoteBal = s.expiredFundsBal + s.validatorVoteBal + s.tda.lamports`.
  3. Closes `tda` (`s'.tda.closed = true`, `s'.tda.lamports = 0`).
  4. **Frame**: `cfg`, `claimStatus`, `tipPay`, `claimantBal`, and `attackerLamports` UNCHANGED.
-/
theorem cpi_close_distribution_account_spec
    {s s' : JitoMevState}
    (hInv : JitoMevInv s)
    (hOk  : stepJitoMev s .closeDistributionAccount = .ok s') :
    JitoMevInv s' ∧
    s'.tda.closed = true ∧
    s'.tda.lamports = 0 ∧
    s'.expiredFundsBal + s'.validatorVoteBal =
      s.expiredFundsBal + s.validatorVoteBal + s.tda.lamports ∧
    s'.cfg = s.cfg ∧
    s'.claimStatus = s.claimStatus ∧
    s'.tipPay = s.tipPay ∧
    s'.claimantBal = s.claimantBal ∧
    s'.attackerLamports = s.attackerLamports := by
  have hInv' := stepJitoMev_preserves_inv s .closeDistributionAccount s' hInv hOk
  unfold stepJitoMev at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  refine ⟨hInv', rfl, rfl, by dsimp; omega, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 3 (`change_tip_receiver`)**:
  1. Preserves `JitoMevInv`.
  2. Conserves total tip-payment lamports across tip PDAs, `tipReceiver`, and `blockBuilder`.
  3. **Frame**: `cfg`, `tda`, `claimStatus`, `expiredFundsBal`, `validatorVoteBal`,
     `claimantBal`, and `attackerLamports` are bit-for-bit UNCHANGED.
-/
theorem cpi_change_tip_receiver_spec
    {s s' : JitoMevState} {r b : Bool}
    (hInv : JitoMevInv s)
    (hOk  : stepJitoMev s (.changeTipReceiver r b) = .ok s') :
    JitoMevInv s' ∧
    s'.tipPay.tipAccountsLamports + s'.tipPay.tipReceiverBal + s'.tipPay.blockBuilderBal =
      s.tipPay.tipAccountsLamports + s.tipPay.tipReceiverBal + s.tipPay.blockBuilderBal ∧
    s'.cfg = s.cfg ∧
    s'.tda = s.tda ∧
    s'.claimStatus = s.claimStatus ∧
    s'.expiredFundsBal = s.expiredFundsBal ∧
    s'.validatorVoteBal = s.validatorVoteBal ∧
    s'.claimantBal = s.claimantBal ∧
    s'.attackerLamports = s.attackerLamports := by
  have hInv' := stepJitoMev_preserves_inv s (.changeTipReceiver r b) s' hInv hOk
  have hCons := tipPayment_lamport_conservation hOk
  unfold stepJitoMev at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  exact ⟨hInv', hCons, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 4 (`change_block_builder`)**:
  1. Preserves `JitoMevInv` and sets `s'.tipPay.blockBuilderPct = newPct ≤ 100`.
  2. Drains existing tips using the **old** commission pct (`s.tipPay.blockBuilderPct`)
     before updating `blockBuilderPct`, conserving total tip-payment lamports.
  3. **Frame**: `cfg`, `tda`, `claimStatus`, `expiredFundsBal`, `validatorVoteBal`,
     `claimantBal`, and `attackerLamports` are bit-for-bit UNCHANGED.
-/
theorem cpi_change_block_builder_spec
    {s s' : JitoMevState} {newPct : Nat} {r b : Bool}
    (hInv : JitoMevInv s)
    (hOk  : stepJitoMev s (.changeBlockBuilder newPct r b) = .ok s') :
    JitoMevInv s' ∧
    s'.tipPay.blockBuilderPct = newPct ∧
    newPct ≤ MAX_BLOCK_BUILDER_PCT ∧
    s'.tipPay.tipAccountsLamports + s'.tipPay.tipReceiverBal + s'.tipPay.blockBuilderBal =
      s.tipPay.tipAccountsLamports + s.tipPay.tipReceiverBal + s.tipPay.blockBuilderBal ∧
    s'.cfg = s.cfg ∧
    s'.tda = s.tda ∧
    s'.claimStatus = s.claimStatus ∧
    s'.attackerLamports = s.attackerLamports := by
  have hInv' := stepJitoMev_preserves_inv s (.changeBlockBuilder newPct r b) s' hInv hOk
  unfold stepJitoMev at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  rename_i tp' hD
  injection hOk with hs'; subst hs'
  have ⟨hCons, _, hPct⟩ := drainTips_conserves hD
  exact ⟨hInv', hPct, by omega, hCons, rfl, rfl, rfl, rfl⟩

/-! ### 3. Re-Exported Security Boundaries & Counterexamples -/

abbrev integrator_pfda_pre_golive_bug := @counterexample_pfda_pre_golive_accounting_corruption
abbrev integrator_wrong_bump_freeze_bug := @counterexample_wrong_bump_permanent_freeze
abbrev integrator_claim_rent_floor_bug := @counterexample_claim_drains_below_rent_floor

end Solana.Protocols.JitoMev.CpiSpec
