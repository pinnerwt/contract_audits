/-
  Solana/Protocols/MeteoraDbc/Global.lean — Universal First-Principles Laws & Counterexamples

  Instantiates all 3 Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`)
  for Meteora Dynamic Bonding Curve (`dbcij3LWUppWqq96dh6gJWwBifmcGfLSB5D4DuSMaqN`):
    1. Law I (`NoRiskFreeExtraction`) — PROVED for standard permissionless pools;
       REFUTED for `TransferHookPool` configs with `*AndMintAuthority`.
    2. Law II (`GlobalVaultSolvency`) — PROVED for both `base_vault` and `quote_vault`;
       REFUTED if an operator-badged Token-2022 quote mint has `PermanentDelegate`.
    3. Law III (`VaultLiveness`) — PROVED for unblocked pools;
       REFUTED when an active `transfer_hook_program` reverts on `transfer_checked`.
-/

import Solana.Protocols.MeteoraDbc.Shared

namespace Solana.Protocols.MeteoraDbc

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples

/-! ### Core Invariant & First-Principles Ecosystem -/

def DbcInv (s : DbcState) : Prop :=
  s.migFeePct ≤ MAX_MIGRATION_FEE_PERCENTAGE ∧ s.creatorTradingFeePct ≤ 100 ∧
  s.creatorMigFeePct ≤ 100 ∧ (s.isMigrated = true → s.quoteReserve ≥ s.migQuoteThreshold) ∧
  s.baseVaultBal ≥ s.pendingBaseObligations ∧ s.quoteVaultBal ≥ s.pendingQuoteObligations

def isUnprivilegedAct (attacker : Pubkey) : DbcAction → Prop
  | .swap a => a.user = attacker ∧ a.referral ≠ some attacker
  | .migrateDammV2 => True
  | .withdrawLeftover => True
  | _ => False

def dbcNetValue (u : Pubkey) (s : DbcState) : Nat := s.userBase u + s.userQuote u

def dbcVaultBal (s : DbcState) (v : Pubkey) : Nat :=
  if v = BASE_VAULT_KEY then s.baseVaultBal else if v = QUOTE_VAULT_KEY then s.quoteVaultBal else 0

def dbcVaultLiabilities (s : DbcState) (v : Pubkey) : Nat :=
  if v = BASE_VAULT_KEY then s.pendingBaseObligations
  else if v = QUOTE_VAULT_KEY then s.pendingQuoteObligations else 0

def dbcMaturedClaim (u v : Pubkey) (s : DbcState) : Nat :=
  if v = BASE_VAULT_KEY then
    if u = s.partner then s.partnerBaseFee else if u = s.creator then s.creatorBaseFee else 0
  else if v = QUOTE_VAULT_KEY then
    if u = s.partner then s.partnerQuoteFee else if u = s.creator then s.creatorQuoteFee else 0
  else 0

def dbcReceivedValue (u : Pubkey) (s s' : DbcState) : Nat :=
  (s'.userBase u - s.userBase u) + (s'.userQuote u - s.userQuote u)

def dbcEcoSafe (attacker : Pubkey) : DeFiEcosystem DbcState DbcAction :=
  { sys := {
      init := fun s => DbcInv s ∧ s.partner ≠ attacker ∧ s.creator ≠ attacker ∧
        s.leftoverReceiver ≠ attacker ∧ !s.transferHookBlocked
      step := stepDbcSafe }
    isPermissionless := isUnprivilegedAct attacker
    netValue := dbcNetValue
    vaultBal := dbcVaultBal
    vaultLiabilities := dbcVaultLiabilities
    maturedClaim := dbcMaturedClaim
    receivedValue := dbcReceivedValue }

/-! ### Inductive Preservation & No-Gain Proofs -/

private theorem pendingQuote_le_reserve_plus_fees (s : DbcState)
    (hmf : s.migFeePct ≤ MAX_MIGRATION_FEE_PERCENTAGE)
    (hctf : s.creatorTradingFeePct ≤ 100) (hcmf : s.creatorMigFeePct ≤ 100) :
    s.pendingQuoteObligations ≤ s.quoteReserve + s.totalQuoteFees := by
  unfold DbcState.pendingQuoteObligations; dsimp
  by_cases hlt : s.quoteReserve < s.migQuoteThreshold
  · simp [hlt]
  · simp [hlt]
    have h1 := migrationQuoteAmount_sum s.migQuoteThreshold s.migFeePct hmf
    have h2 := migrationFeeDistribution_sum (getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).2 s.creatorMigFeePct hcmf
    have h3 := surplusSplit_sum (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct hctf
    have := ite_zero_le s.isMigrated (getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).1
    have := ite_zero_le s.partnerMigFeeClaimed (getMigrationFeeDistribution (getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).2 s.creatorMigFeePct).1
    have := ite_zero_le s.creatorMigFeeClaimed (getMigrationFeeDistribution (getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).2 s.creatorMigFeePct).2
    have := ite_zero_le s.partnerSurplusClaimed (getSurplusSplit (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct).1
    have := ite_zero_le s.creatorSurplusClaimed (getSurplusSplit (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct).2.1
    have := ite_zero_le s.protocolSurplusClaimed (getSurplusSplit (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct).2.2
    omega

theorem stepSwap_preserves {s s' : DbcState} {a : SwapArgs} (attacker : Pubkey)
    (hInv : DbcInv s) (hOk : stepSwap s a = .ok s') :
    DbcInv s' ∧
    (a.user = attacker ∧ a.referral ≠ some attacker → dbcNetValue attacker s' ≤ dbcNetValue attacker s) := by
  rcases hInv with ⟨hmf, hctf, hcmf, hMigComp, hBase, hQuote⟩; unfold stepSwap at hOk
  have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hNotComp, hOk⟩ := ite_err_ok hOk
  have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk
  have hQlt : s.quoteReserve < s.migQuoteThreshold := Nat.lt_of_not_le hNotComp
  have hNotMig : s.isMigrated = false := by
    cases hm : s.isMigrated
    · rfl
    · exact absurd (hMigComp hm) hNotComp
  have hQinv : s.quoteVaultBal ≥ s.quoteReserve + s.totalQuoteFees := by
    unfold DbcState.pendingQuoteObligations at hQuote; simp [hQlt] at hQuote; exact hQuote
  have hBinv : s.baseVaultBal ≥ s.baseReserve + s.totalBaseFees := by
    unfold DbcState.pendingBaseObligations at hBase; simp [hNotMig] at hBase; exact hBase
  have hExEq : ∀ n amt x f, getExcludedFeeAmount n amt = some (x, f) → x + f = amt := by
    intro n amt x f h; unfold getExcludedFeeAmount at h
    split at h
    · cases h
    · dsimp at h; split at h
      · cases h
      · cases h; omega
  by_cases hFoi : a.feesOnInput <;> simp [hFoi] at hOk
  · cases hEx : getExcludedFeeAmount a.feeNum a.amountIn with
    | none => simp [hEx] at hOk
    | some pair =>
      rcases pair with ⟨actualIn, feeAmt⟩; simp [hEx] at hOk
      have hExSum := hExEq _ _ _ _ hEx; have hSF := splitFees_sum feeAmt a.referral.isSome
      have hPC := splitPartnerCreator_sum (splitFees feeAmt a.referral.isSome).1 s.creatorTradingFeePct hctf
      by_cases hDir : a.quoteToBase <;> simp [hDir] at hOk
      · have ⟨hUq, hOk⟩ := ite_err_ok hOk; have ⟨hBr, hOk⟩ := ite_err_ok hOk; have ⟨hCLe, hOk⟩ := ite_err_ok hOk; cases hOk
        refine ⟨⟨hmf, hctf, hcmf, fun hm => by simp [hNotMig] at hm, ?_, ?_⟩, fun ⟨hU, hNR⟩ => ?_⟩
        · unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; simp [hNotMig]; omega
        · refine Nat.le_trans (pendingQuote_le_reserve_plus_fees _ hmf hctf hcmf) ?_
          unfold DbcState.totalQuoteFees at *; dsimp at *; omega
        · unfold dbcNetValue updateFn; dsimp; rw [hU] at hUq
          cases hRef : a.referral with
          | none => simp [hU]; omega
          | some r => have hne : attacker ≠ r := fun heq => hNR (by rw [hRef, heq]); simp [hU, hne]; omega
      · have ⟨hUb, hOk⟩ := ite_err_ok hOk; have ⟨hQr, hOk⟩ := ite_err_ok hOk; have ⟨hCLe, hOk⟩ := ite_err_ok hOk; cases hOk
        refine ⟨⟨hmf, hctf, hcmf, fun hm => by simp [hNotMig] at hm, ?_, ?_⟩, fun ⟨hU, hNR⟩ => ?_⟩
        · unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; simp [hNotMig]; omega
        · unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *
          have hlt' : s.quoteReserve - a.curveOut < s.migQuoteThreshold := by omega
          simp [hlt']; omega
        · unfold dbcNetValue updateFn; dsimp; rw [hU] at hUb
          cases hRef : a.referral with
          | none => simp [hU]; omega
          | some r => have hne : attacker ≠ r := fun heq => hNR (by rw [hRef, heq]); simp [hU, hne]; omega
  · cases hEx : getExcludedFeeAmount a.feeNum a.curveOut with
    | none => simp [hEx] at hOk
    | some pair =>
      rcases pair with ⟨actualOut, feeAmt⟩; simp [hEx] at hOk
      have hExSum := hExEq _ _ _ _ hEx; have hSF := splitFees_sum feeAmt a.referral.isSome
      have hPC := splitPartnerCreator_sum (splitFees feeAmt a.referral.isSome).1 s.creatorTradingFeePct hctf
      have hCurve := a.hCurveLeIn
      by_cases hDir : a.quoteToBase <;> simp [hDir] at hOk
      · have ⟨hUq, hOk⟩ := ite_err_ok hOk; have ⟨hBr, hOk⟩ := ite_err_ok hOk; cases hOk
        refine ⟨⟨hmf, hctf, hcmf, fun hm => by simp [hNotMig] at hm, ?_, ?_⟩, fun ⟨hU, hNR⟩ => ?_⟩
        · unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; simp [hNotMig]; omega
        · refine Nat.le_trans (pendingQuote_le_reserve_plus_fees _ hmf hctf hcmf) ?_
          unfold DbcState.totalQuoteFees at *; dsimp at *; omega
        · unfold dbcNetValue updateFn; dsimp; rw [hU] at hUq
          cases hRef : a.referral with
          | none => simp [hU]; omega
          | some r => have hne : attacker ≠ r := fun heq => hNR (by rw [hRef, heq]); simp [hU, hne]; omega
      · have ⟨hUb, hOk⟩ := ite_err_ok hOk; have ⟨hQr, hOk⟩ := ite_err_ok hOk; cases hOk
        refine ⟨⟨hmf, hctf, hcmf, fun hm => by simp [hNotMig] at hm, ?_, ?_⟩, fun ⟨hU, hNR⟩ => ?_⟩
        · unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; simp [hNotMig]; omega
        · unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *
          have hlt' : s.quoteReserve - a.curveOut < s.migQuoteThreshold := by omega
          simp [hlt']; omega
        · unfold dbcNetValue updateFn; dsimp; rw [hU] at hUb
          cases hRef : a.referral with
          | none => simp [hU]; omega
          | some r => have hne : attacker ≠ r := fun heq => hNR (by rw [hRef, heq]); simp [hU, hne]; omega

theorem stepDbcSafe_preserves {s s' : DbcState} {act : DbcAction}
    (hInv : DbcInv s) (hOk : stepDbcSafe s act = .ok s') :
    DbcInv s' ∧ s'.partner = s.partner ∧ s'.creator = s.creator ∧
    s'.leftoverReceiver = s.leftoverReceiver ∧ s'.transferHookBlocked = s.transferHookBlocked := by
  rcases hInv with ⟨hmf, hctf, hcmf, hMigComp, hBase, hQuote⟩
  cases act with
  | swap a =>
    have hP := (stepSwap_preserves 0 ⟨hmf, hctf, hcmf, hMigComp, hBase, hQuote⟩ hOk).1
    unfold stepDbcSafe stepSwap at hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk
    by_cases hf : a.feesOnInput <;> simp [hf] at hOk
    · cases hE : getExcludedFeeAmount a.feeNum a.amountIn with
      | none => simp [hE] at hOk
      | some p => simp [hE] at hOk; by_cases hd : a.quoteToBase <;> simp [hd] at hOk <;>
        (have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk; exact ⟨hP, rfl, rfl, rfl, rfl⟩)
    · cases hE : getExcludedFeeAmount a.feeNum a.curveOut with
      | none => simp [hE] at hOk
      | some p => simp [hE] at hOk; by_cases hd : a.quoteToBase <;> simp [hd] at hOk <;>
        (have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk; exact ⟨hP, rfl, rfl, rfl, rfl⟩)
  | claimPartnerFee sig mb mq =>
    unfold stepDbcSafe stepClaimPartnerFee at hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
    refine ⟨⟨hmf, hctf, hcmf, hMigComp, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; omega
    · unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *
      by_cases hlt : s.quoteReserve < s.migQuoteThreshold <;> simp [hlt] at hQuote ⊢ <;> omega
  | claimCreatorFee sig mb mq =>
    unfold stepDbcSafe stepClaimCreatorFee at hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
    refine ⟨⟨hmf, hctf, hcmf, hMigComp, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; omega
    · unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *
      by_cases hlt : s.quoteReserve < s.migQuoteThreshold <;> simp [hlt] at hQuote ⊢ <;> omega
  | claimProtocolFee cb m =>
    unfold stepDbcSafe stepClaimProtocolFee at hOk
    by_cases hcb : cb <;> simp [hcb] at hOk
    · have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
      refine ⟨⟨hmf, hctf, hcmf, hMigComp, ?_, hQuote⟩, rfl, rfl, rfl, rfl⟩
      unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; omega
    · have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
      refine ⟨⟨hmf, hctf, hcmf, hMigComp, hBase, ?_⟩, rfl, rfl, rfl, rfl⟩
      unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *
      by_cases hlt : s.quoteReserve < s.migQuoteThreshold
      · have hge : ¬ (s.quoteReserve ≥ s.migQuoteThreshold) := by omega
        simp [hlt, hge] at hQuote ⊢; omega
      · have hge : s.quoteReserve ≥ s.migQuoteThreshold := by omega
        cases hps : s.protocolSurplusClaimed <;> simp [hlt, hge, hps] at hQuote ⊢ <;> omega
  | withdrawPartnerSurplus sig =>
    unfold stepDbcSafe stepWithdrawPartnerSurplus at hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hge, hOk⟩ := ite_err_ok hOk
    have ⟨hnc, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
    have hnc' : s.partnerSurplusClaimed = false := by cases h : s.partnerSurplusClaimed <;> simp_all
    refine ⟨⟨hmf, hctf, hcmf, hMigComp, hBase, ?_⟩, rfl, rfl, rfl, rfl⟩
    unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *; simp [hge, hnc'] at hQuote ⊢; omega
  | withdrawCreatorSurplus sig =>
    unfold stepDbcSafe stepWithdrawCreatorSurplus at hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hge, hOk⟩ := ite_err_ok hOk
    have ⟨hnc, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
    have hnc' : s.creatorSurplusClaimed = false := by cases h : s.creatorSurplusClaimed <;> simp_all
    refine ⟨⟨hmf, hctf, hcmf, hMigComp, hBase, ?_⟩, rfl, rfl, rfl, rfl⟩
    unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *; simp [hge, hnc'] at hQuote ⊢; omega
  | withdrawMigrationFee sig ic =>
    unfold stepDbcSafe stepWithdrawMigrationFee at hOk; have ⟨hge, hOk⟩ := ite_err_ok hOk
    cases ic
    · dsimp at hOk
      have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hnc, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
      have hnc' : s.partnerMigFeeClaimed = false := by cases h : s.partnerMigFeeClaimed <;> simp_all
      refine ⟨⟨hmf, hctf, hcmf, hMigComp, hBase, ?_⟩, rfl, rfl, rfl, rfl⟩
      unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *; simp [hge, hnc'] at hQuote ⊢; omega
    · dsimp at hOk
      have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨hnc, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
      have hnc' : s.creatorMigFeeClaimed = false := by cases h : s.creatorMigFeeClaimed <;> simp_all
      refine ⟨⟨hmf, hctf, hcmf, hMigComp, hBase, ?_⟩, rfl, rfl, rfl, rfl⟩
      unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *; simp [hge, hnc'] at hQuote ⊢; omega
  | migrateDammV2 =>
    unfold stepDbcSafe stepMigrateDammV2 at hOk
    have ⟨hnm, hOk⟩ := ite_err_ok hOk; have ⟨hge, hOk⟩ := ite_err_ok hOk
    have ⟨hbr, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
    have hnm' : s.isMigrated = false := by cases h : s.isMigrated <;> simp_all
    have hpb : (s.migBaseThreshold * PROTOCOL_LIQUIDITY_MIGRATION_FEE_BPS) / BASIS_POINT_MAX ≤ s.migBaseThreshold := by
      unfold PROTOCOL_LIQUIDITY_MIGRATION_FEE_BPS BASIS_POINT_MAX; omega
    have hpq : ((getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).1 * PROTOCOL_LIQUIDITY_MIGRATION_FEE_BPS) / BASIS_POINT_MAX ≤
        (getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).1 := by
      unfold PROTOCOL_LIQUIDITY_MIGRATION_FEE_BPS BASIS_POINT_MAX; omega
    refine ⟨⟨hmf, hctf, hcmf, fun _ => Nat.le_of_not_lt hge, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; simp [hnm'] at hBase ⊢; omega
    · unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at *; dsimp at *; simp [hge, hnm'] at hQuote ⊢; omega
  | withdrawLeftover =>
    unfold stepDbcSafe stepWithdrawLeftover at hOk
    have ⟨hCond, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
    have hMig : s.isMigrated = true := by cases h : s.isMigrated <;> simp_all
    refine ⟨⟨hmf, hctf, hcmf, hMigComp, ?_, hQuote⟩, rfl, rfl, rfl, rfl⟩
    unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at *; dsimp at *; simp [hMig] at hBase ⊢; omega
  | privilegedMintBase _ _ => simp [stepDbcSafe] at hOk
  | permanentDelegateBurn _ => simp [stepDbcSafe] at hOk

/-! ### Universal First-Principles Laws (Proved for Standard Permissionless Pools) -/

theorem dbc_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction (dbcEcoSafe attacker) attacker := by
  let Inv := fun s : DbcState => DbcInv s ∧ s.partner ≠ attacker ∧ s.creator ≠ attacker ∧
    s.leftoverReceiver ≠ attacker ∧ !s.transferHookBlocked
  have hStepInv : ∀ s act s', Inv s → stepDbcSafe s act = .ok s' → Inv s' := by
    intro s act s' ⟨hi, hp, hc, hl, htb⟩ hOk
    have ⟨hi', ep, ec, el, etb⟩ := stepDbcSafe_preserves hi hOk
    exact ⟨hi', ep.symm ▸ hp, ec.symm ▸ hc, el.symm ▸ hl, etb.symm ▸ htb⟩
  apply noRiskFreeExtraction_of_step (dbcEcoSafe attacker) Inv attacker
    (inductive_invariant (dbcEcoSafe attacker).sys Inv (fun _ h => h) hStepInv) hStepInv
  intro s act s' ⟨hi, _, _, hl, _⟩ hPerm hOk
  cases act with
  | swap a => exact (stepSwap_preserves attacker hi hOk).2 hPerm
  | migrateDammV2 =>
    change stepMigrateDammV2 s = .ok s' at hOk; unfold stepMigrateDammV2 at hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk; exact Nat.le_refl _
  | withdrawLeftover =>
    change stepWithdrawLeftover s = .ok s' at hOk; unfold stepWithdrawLeftover at hOk
    have ⟨_, hOk⟩ := ite_err_ok hOk; have ⟨_, hOk⟩ := ite_err_ok hOk; cases hOk
    unfold dbcEcoSafe dbcNetValue updateFn; dsimp; simp [Ne.symm hl]
  | _ => exact False.elim hPerm

theorem dbc_global_vault_solvency (attacker : Pubkey) :
    GlobalVaultSolvency (dbcEcoSafe attacker) := by
  apply globalVaultSolvency_of_inv (dbcEcoSafe attacker) DbcInv (fun _ h => h.1)
    (fun _ _ _ hi hOk => (stepDbcSafe_preserves hi hOk).1)
  intro s v hi; unfold dbcEcoSafe dbcVaultBal dbcVaultLiabilities; dsimp
  by_cases hb : v = BASE_VAULT_KEY
  · simp [hb]; exact hi.2.2.2.2.1
  · by_cases hq : v = QUOTE_VAULT_KEY <;> simp [hb, hq]; exact hi.2.2.2.2.2

theorem dbc_vault_liveness (s : DbcState) (u v : Pubkey)
    (hInv : DbcInv s) (hUnblocked : s.transferHookBlocked = false)
    (hPos : dbcMaturedClaim u v s > 0) :
    ∃ act s', stepDbcSafe s act = .ok s' ∧ dbcReceivedValue u s s' ≥ dbcMaturedClaim u v s := by
  rcases hInv with ⟨_, _, _, _, hBase, hQuote⟩
  have hBge : s.baseVaultBal ≥ s.partnerBaseFee ∧ s.baseVaultBal ≥ s.creatorBaseFee := by
    unfold DbcState.pendingBaseObligations DbcState.totalBaseFees at hBase; omega
  have hQge : s.quoteVaultBal ≥ s.partnerQuoteFee ∧ s.quoteVaultBal ≥ s.creatorQuoteFee := by
    unfold DbcState.pendingQuoteObligations DbcState.totalQuoteFees at hQuote
    by_cases hlt : s.quoteReserve < s.migQuoteThreshold <;> simp [hlt] at hQuote <;> omega
  unfold dbcMaturedClaim at hPos ⊢
  by_cases hvB : v = BASE_VAULT_KEY
  · simp [hvB] at hPos ⊢
    by_cases hup : u = s.partner
    · subst hup; simp at hPos ⊢
      let s' : DbcState := { s with
        baseVaultBal := s.baseVaultBal - s.partnerBaseFee, partnerBaseFee := 0
        userBase := updateFn s.userBase s.partner (s.userBase s.partner + s.partnerBaseFee)
        userQuote := updateFn s.userQuote s.partner (s.userQuote s.partner + 0) }
      refine ⟨.claimPartnerFee s.partner s.partnerBaseFee 0, s', ?_, ?_⟩
      · unfold stepDbcSafe stepClaimPartnerFee; simp [s', hUnblocked, Nat.not_lt.mpr hBge.1]
      · unfold dbcReceivedValue; dsimp [s']; simp [updateFn]
    · by_cases huc : u = s.creator
      · subst huc; simp [hup] at hPos ⊢
        let s' : DbcState := { s with
          baseVaultBal := s.baseVaultBal - s.creatorBaseFee, creatorBaseFee := 0
          userBase := updateFn s.userBase s.creator (s.userBase s.creator + s.creatorBaseFee)
          userQuote := updateFn s.userQuote s.creator (s.userQuote s.creator + 0) }
        refine ⟨.claimCreatorFee s.creator s.creatorBaseFee 0, s', ?_, ?_⟩
        · unfold stepDbcSafe stepClaimCreatorFee; simp [s', hUnblocked, Nat.not_lt.mpr hBge.2]
        · unfold dbcReceivedValue; dsimp [s']; simp [updateFn]
      · simp [hup, huc] at hPos
  · by_cases hvQ : v = QUOTE_VAULT_KEY
    · subst hvQ; simp [BASE_VAULT_KEY, QUOTE_VAULT_KEY] at hPos ⊢
      by_cases hup : u = s.partner
      · subst hup; simp at hPos ⊢
        let s' : DbcState := { s with
          quoteVaultBal := s.quoteVaultBal - s.partnerQuoteFee, partnerQuoteFee := 0
          userBase := updateFn s.userBase s.partner (s.userBase s.partner + 0)
          userQuote := updateFn s.userQuote s.partner (s.userQuote s.partner + s.partnerQuoteFee) }
        refine ⟨.claimPartnerFee s.partner 0 s.partnerQuoteFee, s', ?_, ?_⟩
        · unfold stepDbcSafe stepClaimPartnerFee; simp [s', hUnblocked, Nat.not_lt.mpr hQge.1]
        · unfold dbcReceivedValue; dsimp [s']; simp [updateFn]
      · by_cases huc : u = s.creator
        · subst huc; simp [hup] at hPos ⊢
          let s' : DbcState := { s with
            quoteVaultBal := s.quoteVaultBal - s.creatorQuoteFee, creatorQuoteFee := 0
            userBase := updateFn s.userBase s.creator (s.userBase s.creator + 0)
            userQuote := updateFn s.userQuote s.creator (s.userQuote s.creator + s.creatorQuoteFee) }
          refine ⟨.claimCreatorFee s.creator 0 s.creatorQuoteFee, s', ?_, ?_⟩
          · unfold stepDbcSafe stepClaimCreatorFee; simp [s', hUnblocked, Nat.not_lt.mpr hQge.2]
          · unfold dbcReceivedValue; dsimp [s']; simp [updateFn]
        · simp [hup, huc] at hPos
    · simp [hvB, hvQ] at hPos

/-! ### Concrete Counterexamples (Findings 1–2) -/

def sampleState (mintAuth hookBlocked : Bool) (qTier : RiskTier) : DbcState :=
  { baseVaultBal := 1000, quoteVaultBal := 500, baseReserve := 900, quoteReserve := 500
    protocolBaseFee := 0, protocolQuoteFee := 0, partnerBaseFee := 100, partnerQuoteFee := 0
    creatorBaseFee := 0, creatorQuoteFee := 0, protocolMigBaseFee := 0, protocolMigQuoteFee := 0
    migQuoteThreshold := 1000, migBaseThreshold := 500, migFeePct := 0
    creatorTradingFeePct := 50, creatorMigFeePct := 0
    isFixedSupply := true, isMigrated := false, partnerSurplusClaimed := false
    creatorSurplusClaimed := false, protocolSurplusClaimed := false
    partnerMigFeeClaimed := false, creatorMigFeeClaimed := false, leftoverClaimed := false
    partner := 1, creator := 2, leftoverReceiver := 3
    baseMintHasAuthority := mintAuth, transferHookBlocked := hookBlocked, quoteMintTier := qTier
    userBase := fun _ => 0, userQuote := fun _ => 0 }

/-- **Counterexample 1 (`process_initialize_virtual_pool_with_token2022.rs:145-167`)**:
    `TransferHookPool` with `CreatorUpdateAndMintAuthority` mints 400 base and drains quote (`0 → 400`). -/
theorem counterexample_transfer_hook_mint_authority_extraction :
    let s₀ := sampleState true false .tier0Safe
    ∃ s₁ s₂, DbcInv s₀ ∧ stepDbcRaw s₀ (.privilegedMintBase 2 400) = .ok s₁ ∧
      stepDbcRaw s₁ (.swap ⟨2, none, false, false, 400, 400, 0, Nat.le_refl 400⟩) = .ok s₂ ∧
      dbcNetValue 2 s₂ > dbcNetValue 2 s₀ := by
  let s₀ := sampleState true false .tier0Safe
  let s₁ := { s₀ with userBase := updateFn s₀.userBase 2 400 }
  let s₂ := { s₁ with
    baseVaultBal := 1400, quoteVaultBal := 100, baseReserve := 1300, quoteReserve := 100
    userBase := updateFn s₁.userBase 2 0, userQuote := updateFn s₁.userQuote 2 400 }
  refine ⟨s₁, s₂, ?_, ?_, ?_, ?_⟩
  · unfold DbcInv DbcState.pendingBaseObligations DbcState.pendingQuoteObligations
      DbcState.totalBaseFees DbcState.totalQuoteFees sampleState MAX_MIGRATION_FEE_PERCENTAGE; simp
  · unfold stepDbcRaw s₁ s₀ sampleState; simp
  · unfold stepDbcRaw stepDbcSafe stepSwap getExcludedFeeAmount divCeil splitFees splitPartnerCreator
      PROTOCOL_FEE_PERCENT HOST_FEE_PERCENT MAX_FEE_NUMERATOR s₂ s₁ s₀ sampleState updateFn
    simp
  · unfold dbcNetValue s₂ s₁ s₀ sampleState updateFn; simp

/-- **Counterexample 2 (`utils/token.rs:361-371`)**:
    Badged Token-2022 quote mint with `PermanentDelegate` burns from `quote_vault`, breaking Law II. -/
theorem counterexample_badged_permanent_delegate_insolvency :
    let s₀ := sampleState false false .tier4PermanentDelegate
    ∃ s₁, DbcInv s₀ ∧ stepDbcRaw s₀ (.permanentDelegateBurn 100) = .ok s₁ ∧
      dbcVaultBal s₁ QUOTE_VAULT_KEY < dbcVaultLiabilities s₁ QUOTE_VAULT_KEY := by
  refine ⟨_, ?_, rfl, by decide⟩
  unfold DbcInv DbcState.pendingBaseObligations DbcState.pendingQuoteObligations
    DbcState.totalBaseFees DbcState.totalQuoteFees sampleState MAX_MIGRATION_FEE_PERCENTAGE; simp

/-- **Counterexample 3 (`process_swap.rs:292-311`, `ix_claim_partner_trading_fee.rs:118-128`)**:
    Active reverting `transfer_hook_program` freezes matured base fee claim (`100 > 0`), breaking Law III. -/
theorem counterexample_transfer_hook_freeze_liveness :
    let s₀ := sampleState false true .tier0Safe
    DbcInv s₀ ∧ dbcMaturedClaim 1 BASE_VAULT_KEY s₀ = 100 ∧
      stepDbcSafe s₀ (.claimPartnerFee 1 100 0) = .error (.ProgramError 3) := by
  refine ⟨?_, rfl, rfl⟩
  unfold DbcInv DbcState.pendingBaseObligations DbcState.pendingQuoteObligations
    DbcState.totalBaseFees DbcState.totalQuoteFees sampleState MAX_MIGRATION_FEE_PERCENTAGE; simp

end Solana.Protocols.MeteoraDbc
