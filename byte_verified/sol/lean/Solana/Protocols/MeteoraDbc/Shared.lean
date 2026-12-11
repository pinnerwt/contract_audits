/-
  Solana/Protocols/MeteoraDbc/Shared.lean — Shared State, Math & Raw Step Semantics

  1:1 Rust-faithful model of Meteora Dynamic Bonding Curve (`dbcij3LWUppWqq96dh6gJWwBifmcGfLSB5D4DuSMaqN`):
    - Exact constants (`constants.rs`)
    - Exact fee, migration quote, and surplus splitting (`state/config.rs`, `state/virtual_pool.rs`)
    - Multi-account state (`DbcState`) and raw instruction transitions (`stepSwap`, `stepClaim*`,
      `stepWithdraw*`, `stepMigrateDammV2`, `stepWithdrawLeftover`, `stepDbcSafe`, `stepDbcRaw`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MeteoraDbc

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk

def FEE_DENOMINATOR : Nat := 1_000_000_000
def MAX_FEE_NUMERATOR : Nat := 990_000_000
def PROTOCOL_FEE_PERCENT : Nat := 20
def HOST_FEE_PERCENT : Nat := 20
def PARTNER_AND_CREATOR_SURPLUS_SHARE : Nat := 80
def BASIS_POINT_MAX : Nat := 10_000
def PROTOCOL_LIQUIDITY_MIGRATION_FEE_BPS : Nat := 20
def MAX_MIGRATION_FEE_PERCENTAGE : Nat := 99
def BASE_VAULT_KEY : Pubkey := 101
def QUOTE_VAULT_KEY : Pubkey := 102

def divCeil (n d : Nat) : Nat := if n = 0 then 0 else (n + d - 1) / d

def getExcludedFeeAmount (feeNum amount : Nat) : Option (Nat × Nat) :=
  if feeNum > MAX_FEE_NUMERATOR then none
  else
    let fee := divCeil (amount * feeNum) FEE_DENOMINATOR
    if fee > amount then none else some (amount - fee, fee)

def splitFees (feeAmount : Nat) (hasReferral : Bool) : Nat × Nat × Nat :=
  let protoRaw := (feeAmount * PROTOCOL_FEE_PERCENT) / 100
  let tradingFee := feeAmount - protoRaw
  let refFee := if hasReferral then (protoRaw * HOST_FEE_PERCENT) / 100 else 0
  (tradingFee, protoRaw - refFee, refFee)

def splitPartnerCreator (fee creatorPct : Nat) : Nat × Nat :=
  if creatorPct == 0 then (fee, 0) else let c := (fee * creatorPct) / 100; (fee - c, c)

def getMigrationQuoteAmount (thr migFeePct : Nat) : Nat × Nat :=
  let q := divCeil (thr * (100 - migFeePct)) 100; (q, thr - q)

def getMigrationFeeDistribution (migFee creatorMigFeePct : Nat) : Nat × Nat :=
  let c := (migFee * creatorMigFeePct) / 100; (migFee - c, c)

def getSurplusSplit (totalSurplus creatorTradingFeePct : Nat) : Nat × Nat × Nat :=
  let pc := (totalSurplus * PARTNER_AND_CREATOR_SURPLUS_SHARE) / 100
  let (p, c) := splitPartnerCreator pc creatorTradingFeePct
  (p, c, totalSurplus - pc)

theorem ite_zero_le (b : Bool) (n : Nat) : (if b then 0 else n) ≤ n := by cases b <;> simp

theorem ite_err_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {r : RuntimeResult α} {v : α} (h : (if c then .error e else r) = .ok v) : ¬ c ∧ r = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem splitFees_sum (fee : Nat) (hasRef : Bool) :
    (splitFees fee hasRef).1 + (splitFees fee hasRef).2.1 + (splitFees fee hasRef).2.2 = fee := by
  unfold splitFees PROTOCOL_FEE_PERCENT HOST_FEE_PERCENT; cases hasRef <;> dsimp <;> omega

theorem splitPartnerCreator_sum (fee pct : Nat) (hPct : pct ≤ 100) :
    (splitPartnerCreator fee pct).1 + (splitPartnerCreator fee pct).2 = fee := by
  unfold splitPartnerCreator
  by_cases h0 : pct = 0
  · simp [h0]
  · simp [h0]; have hm : fee * pct ≤ fee * 100 := Nat.mul_le_mul_left fee hPct; omega

theorem migrationQuoteAmount_sum (thr pct : Nat) (hPct : pct ≤ MAX_MIGRATION_FEE_PERCENTAGE) :
    (getMigrationQuoteAmount thr pct).1 + (getMigrationQuoteAmount thr pct).2 = thr := by
  unfold getMigrationQuoteAmount divCeil MAX_MIGRATION_FEE_PERCENTAGE at *; dsimp
  by_cases hz : thr * (100 - pct) = 0
  · simp [hz]
  · simp [hz]; have h1 : thr * (100 - pct) ≤ thr * 100 := Nat.mul_le_mul_left thr (by omega); omega

theorem migrationFeeDistribution_sum (fee pct : Nat) (hPct : pct ≤ 100) :
    (getMigrationFeeDistribution fee pct).1 + (getMigrationFeeDistribution fee pct).2 = fee := by
  unfold getMigrationFeeDistribution; dsimp
  have hm : fee * pct ≤ fee * 100 := Nat.mul_le_mul_left fee hPct; omega

theorem surplusSplit_sum (surplus pct : Nat) (hPct : pct ≤ 100) :
    (getSurplusSplit surplus pct).1 + (getSurplusSplit surplus pct).2.1 + (getSurplusSplit surplus pct).2.2 = surplus := by
  unfold getSurplusSplit; dsimp
  have hpc : (surplus * PARTNER_AND_CREATOR_SURPLUS_SHARE) / 100 ≤ surplus := by
    unfold PARTNER_AND_CREATOR_SURPLUS_SHARE; omega
  have hsp := splitPartnerCreator_sum ((surplus * PARTNER_AND_CREATOR_SURPLUS_SHARE) / 100) pct hPct
  omega

def updateFn (f : Pubkey → Nat) (k : Pubkey) (v : Nat) : Pubkey → Nat :=
  fun x => if x = k then v else f x

structure DbcState where
  baseVaultBal           : Nat
  quoteVaultBal          : Nat
  baseReserve            : Nat
  quoteReserve           : Nat
  protocolBaseFee        : Nat
  protocolQuoteFee       : Nat
  partnerBaseFee         : Nat
  partnerQuoteFee        : Nat
  creatorBaseFee         : Nat
  creatorQuoteFee        : Nat
  protocolMigBaseFee     : Nat
  protocolMigQuoteFee    : Nat
  migQuoteThreshold      : Nat
  migBaseThreshold       : Nat
  migFeePct              : Nat
  creatorTradingFeePct   : Nat
  creatorMigFeePct       : Nat
  isFixedSupply          : Bool
  isMigrated             : Bool
  partnerSurplusClaimed  : Bool
  creatorSurplusClaimed  : Bool
  protocolSurplusClaimed : Bool
  partnerMigFeeClaimed   : Bool
  creatorMigFeeClaimed   : Bool
  leftoverClaimed        : Bool
  partner                : Pubkey
  creator                : Pubkey
  leftoverReceiver       : Pubkey
  baseMintHasAuthority   : Bool
  transferHookBlocked    : Bool
  quoteMintTier          : RiskTier
  userBase               : Pubkey → Nat
  userQuote              : Pubkey → Nat

def DbcState.totalBaseFees (s : DbcState) : Nat :=
  s.protocolBaseFee + s.partnerBaseFee + s.creatorBaseFee + s.protocolMigBaseFee

def DbcState.totalQuoteFees (s : DbcState) : Nat :=
  s.protocolQuoteFee + s.partnerQuoteFee + s.creatorQuoteFee + s.protocolMigQuoteFee

def DbcState.pendingQuoteObligations (s : DbcState) : Nat :=
  let mq := getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct
  let md := getMigrationFeeDistribution mq.2 s.creatorMigFeePct
  let ss := getSurplusSplit (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct
  if s.quoteReserve < s.migQuoteThreshold then s.quoteReserve + s.totalQuoteFees
  else
    (if s.isMigrated then 0 else mq.1) +
    (if s.partnerMigFeeClaimed then 0 else md.1) + (if s.creatorMigFeeClaimed then 0 else md.2) +
    (if s.partnerSurplusClaimed then 0 else ss.1) + (if s.creatorSurplusClaimed then 0 else ss.2.1) +
    (if s.protocolSurplusClaimed then 0 else ss.2.2) + s.totalQuoteFees

def DbcState.pendingBaseObligations (s : DbcState) : Nat :=
  (if s.isMigrated then 0 else s.baseReserve) + s.totalBaseFees

structure SwapArgs where
  user        : Pubkey
  referral    : Option Pubkey
  quoteToBase : Bool
  feesOnInput : Bool
  amountIn    : Nat
  curveOut    : Nat
  feeNum      : Nat
  hCurveLeIn  : curveOut ≤ amountIn

inductive DbcAction where
  | swap (a : SwapArgs)
  | claimPartnerFee (signer : Pubkey) (maxBase maxQuote : Nat)
  | claimCreatorFee (signer : Pubkey) (maxBase maxQuote : Nat)
  | claimProtocolFee (claimBase : Bool) (maxAmt : Nat)
  | withdrawPartnerSurplus (signer : Pubkey)
  | withdrawCreatorSurplus (signer : Pubkey)
  | withdrawMigrationFee (signer : Pubkey) (isCreator : Bool)
  | migrateDammV2
  | withdrawLeftover
  | privilegedMintBase (signer : Pubkey) (amount : Nat)
  | permanentDelegateBurn (amount : Nat)

/-- `process_swap` (`process_swap.rs:90-391`) + `apply_swap_result` (`virtual_pool.rs:938-998`). -/
def stepSwap (s : DbcState) (a : SwapArgs) : RuntimeResult DbcState :=
  if a.amountIn = 0 then .error (.ProgramError 1)
  else if s.quoteReserve ≥ s.migQuoteThreshold then .error (.ProgramError 2)
  else if s.transferHookBlocked then .error (.ProgramError 3)
  else if a.feeNum > MAX_FEE_NUMERATOR then .error (.ProgramError 4)
  else if a.feesOnInput then
    match getExcludedFeeAmount a.feeNum a.amountIn with
    | none => .error (.ProgramError 5)
    | some (actualIn, feeAmt) =>
      let sf := splitFees feeAmt a.referral.isSome
      let pc := splitPartnerCreator sf.1 s.creatorTradingFeePct
      if a.quoteToBase then
        if s.userQuote a.user < a.amountIn then .error (.ProgramError 6)
        else if s.baseReserve < a.curveOut then .error (.ProgramError 7)
        else if a.curveOut > actualIn then .error (.ProgramError 8)
        else
          let uq := updateFn s.userQuote a.user (s.userQuote a.user - a.amountIn)
          let uq := match a.referral with | some r => updateFn uq r (uq r + sf.2.2) | none => uq
          .ok { s with
            quoteVaultBal := s.quoteVaultBal + a.amountIn - sf.2.2
            baseVaultBal := s.baseVaultBal - a.curveOut
            quoteReserve := s.quoteReserve + actualIn
            baseReserve := s.baseReserve - a.curveOut
            partnerQuoteFee := s.partnerQuoteFee + pc.1
            creatorQuoteFee := s.creatorQuoteFee + pc.2
            protocolQuoteFee := s.protocolQuoteFee + sf.2.1
            userQuote := uq
            userBase := updateFn s.userBase a.user (s.userBase a.user + a.curveOut) }
      else
        if s.userBase a.user < a.amountIn then .error (.ProgramError 6)
        else if s.quoteReserve < a.curveOut then .error (.ProgramError 7)
        else if a.curveOut > actualIn then .error (.ProgramError 8)
        else
          let ub := updateFn s.userBase a.user (s.userBase a.user - a.amountIn)
          let ub := match a.referral with | some r => updateFn ub r (ub r + sf.2.2) | none => ub
          .ok { s with
            baseVaultBal := s.baseVaultBal + a.amountIn - sf.2.2
            quoteVaultBal := s.quoteVaultBal - a.curveOut
            baseReserve := s.baseReserve + actualIn
            quoteReserve := s.quoteReserve - a.curveOut
            partnerBaseFee := s.partnerBaseFee + pc.1
            creatorBaseFee := s.creatorBaseFee + pc.2
            protocolBaseFee := s.protocolBaseFee + sf.2.1
            userBase := ub
            userQuote := updateFn s.userQuote a.user (s.userQuote a.user + a.curveOut) }
  else
    match getExcludedFeeAmount a.feeNum a.curveOut with
    | none => .error (.ProgramError 5)
    | some (actualOut, feeAmt) =>
      let sf := splitFees feeAmt a.referral.isSome
      let pc := splitPartnerCreator sf.1 s.creatorTradingFeePct
      if a.quoteToBase then
        if s.userQuote a.user < a.amountIn then .error (.ProgramError 6)
        else if s.baseReserve < a.curveOut then .error (.ProgramError 7)
        else
          let ub := updateFn s.userBase a.user (s.userBase a.user + actualOut)
          let ub := match a.referral with | some r => updateFn ub r (ub r + sf.2.2) | none => ub
          .ok { s with
            quoteVaultBal := s.quoteVaultBal + a.amountIn
            baseVaultBal := s.baseVaultBal - actualOut - sf.2.2
            quoteReserve := s.quoteReserve + a.amountIn
            baseReserve := s.baseReserve - a.curveOut
            partnerBaseFee := s.partnerBaseFee + pc.1
            creatorBaseFee := s.creatorBaseFee + pc.2
            protocolBaseFee := s.protocolBaseFee + sf.2.1
            userQuote := updateFn s.userQuote a.user (s.userQuote a.user - a.amountIn)
            userBase := ub }
      else
        if s.userBase a.user < a.amountIn then .error (.ProgramError 6)
        else if s.quoteReserve < a.curveOut then .error (.ProgramError 7)
        else
          let uq := updateFn s.userQuote a.user (s.userQuote a.user + actualOut)
          let uq := match a.referral with | some r => updateFn uq r (uq r + sf.2.2) | none => uq
          .ok { s with
            baseVaultBal := s.baseVaultBal + a.amountIn
            quoteVaultBal := s.quoteVaultBal - actualOut - sf.2.2
            baseReserve := s.baseReserve + a.amountIn
            quoteReserve := s.quoteReserve - a.curveOut
            partnerQuoteFee := s.partnerQuoteFee + pc.1
            creatorQuoteFee := s.creatorQuoteFee + pc.2
            protocolQuoteFee := s.protocolQuoteFee + sf.2.1
            userBase := updateFn s.userBase a.user (s.userBase a.user - a.amountIn)
            userQuote := uq }

def stepClaimPartnerFee (s : DbcState) (signer : Pubkey) (maxBase maxQuote : Nat) : RuntimeResult DbcState :=
  if signer ≠ s.partner then .error (.MissingRequiredSignature signer)
  else if s.transferHookBlocked ∧ min s.partnerBaseFee maxBase > 0 then .error (.ProgramError 3)
  else
    let bAmt := min s.partnerBaseFee maxBase
    let qAmt := min s.partnerQuoteFee maxQuote
    if s.baseVaultBal < bAmt ∨ s.quoteVaultBal < qAmt then .error (.ProgramError 9)
    else .ok { s with
      baseVaultBal := s.baseVaultBal - bAmt
      quoteVaultBal := s.quoteVaultBal - qAmt
      partnerBaseFee := s.partnerBaseFee - bAmt
      partnerQuoteFee := s.partnerQuoteFee - qAmt
      userBase := updateFn s.userBase signer (s.userBase signer + bAmt)
      userQuote := updateFn s.userQuote signer (s.userQuote signer + qAmt) }

def stepClaimCreatorFee (s : DbcState) (signer : Pubkey) (maxBase maxQuote : Nat) : RuntimeResult DbcState :=
  if signer ≠ s.creator then .error (.MissingRequiredSignature signer)
  else if s.transferHookBlocked ∧ min s.creatorBaseFee maxBase > 0 then .error (.ProgramError 3)
  else
    let bAmt := min s.creatorBaseFee maxBase
    let qAmt := min s.creatorQuoteFee maxQuote
    if s.baseVaultBal < bAmt ∨ s.quoteVaultBal < qAmt then .error (.ProgramError 9)
    else .ok { s with
      baseVaultBal := s.baseVaultBal - bAmt
      quoteVaultBal := s.quoteVaultBal - qAmt
      creatorBaseFee := s.creatorBaseFee - bAmt
      creatorQuoteFee := s.creatorQuoteFee - qAmt
      userBase := updateFn s.userBase signer (s.userBase signer + bAmt)
      userQuote := updateFn s.userQuote signer (s.userQuote signer + qAmt) }

def stepClaimProtocolFee (s : DbcState) (claimBase : Bool) (maxAmt : Nat) : RuntimeResult DbcState :=
  if claimBase then
    let tr := min s.protocolBaseFee maxAmt
    let mig := min s.protocolMigBaseFee (maxAmt - tr)
    if s.transferHookBlocked ∧ tr + mig > 0 then .error (.ProgramError 3)
    else if s.baseVaultBal < tr + mig then .error (.ProgramError 9)
    else .ok { s with
      baseVaultBal := s.baseVaultBal - (tr + mig)
      protocolBaseFee := s.protocolBaseFee - tr
      protocolMigBaseFee := s.protocolMigBaseFee - mig }
  else
    let tr := min s.protocolQuoteFee maxAmt
    let mig := min s.protocolMigQuoteFee (maxAmt - tr)
    let cs := !s.protocolSurplusClaimed && decide (s.quoteReserve ≥ s.migQuoteThreshold)
    let ps := (getSurplusSplit (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct).2.2
    let tot := tr + mig + (if cs then ps else 0)
    if s.quoteVaultBal < tot then .error (.ProgramError 9)
    else .ok { s with
      quoteVaultBal := s.quoteVaultBal - tot
      protocolQuoteFee := s.protocolQuoteFee - tr
      protocolMigQuoteFee := s.protocolMigQuoteFee - mig
      protocolSurplusClaimed := s.protocolSurplusClaimed || cs }

def stepWithdrawPartnerSurplus (s : DbcState) (signer : Pubkey) : RuntimeResult DbcState :=
  if signer ≠ s.partner then .error (.MissingRequiredSignature signer)
  else if s.quoteReserve < s.migQuoteThreshold then .error (.ProgramError 10)
  else if s.partnerSurplusClaimed then .error (.ProgramError 11)
  else
    let pS := (getSurplusSplit (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct).1
    if s.quoteVaultBal < pS then .error (.ProgramError 9)
    else .ok { s with
      quoteVaultBal := s.quoteVaultBal - pS
      partnerSurplusClaimed := true
      userQuote := updateFn s.userQuote signer (s.userQuote signer + pS) }

def stepWithdrawCreatorSurplus (s : DbcState) (signer : Pubkey) : RuntimeResult DbcState :=
  if signer ≠ s.creator then .error (.MissingRequiredSignature signer)
  else if s.quoteReserve < s.migQuoteThreshold then .error (.ProgramError 10)
  else if s.creatorSurplusClaimed then .error (.ProgramError 11)
  else
    let cS := (getSurplusSplit (s.quoteReserve - s.migQuoteThreshold) s.creatorTradingFeePct).2.1
    if s.quoteVaultBal < cS then .error (.ProgramError 9)
    else .ok { s with
      quoteVaultBal := s.quoteVaultBal - cS
      creatorSurplusClaimed := true
      userQuote := updateFn s.userQuote signer (s.userQuote signer + cS) }

def stepWithdrawMigrationFee (s : DbcState) (signer : Pubkey) (isCreator : Bool) : RuntimeResult DbcState :=
  if s.quoteReserve < s.migQuoteThreshold then .error (.ProgramError 10)
  else
    let md := getMigrationFeeDistribution (getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).2 s.creatorMigFeePct
    if isCreator then
      if signer ≠ s.creator then .error (.MissingRequiredSignature signer)
      else if s.creatorMigFeeClaimed then .error (.ProgramError 12)
      else if s.quoteVaultBal < md.2 then .error (.ProgramError 9)
      else .ok { s with
        quoteVaultBal := s.quoteVaultBal - md.2
        creatorMigFeeClaimed := true
        userQuote := updateFn s.userQuote signer (s.userQuote signer + md.2) }
    else
      if signer ≠ s.partner then .error (.MissingRequiredSignature signer)
      else if s.partnerMigFeeClaimed then .error (.ProgramError 12)
      else if s.quoteVaultBal < md.1 then .error (.ProgramError 9)
      else .ok { s with
        quoteVaultBal := s.quoteVaultBal - md.1
        partnerMigFeeClaimed := true
        userQuote := updateFn s.userQuote signer (s.userQuote signer + md.1) }

def stepMigrateDammV2 (s : DbcState) : RuntimeResult DbcState :=
  if s.isMigrated then .error (.ProgramError 13)
  else if s.quoteReserve < s.migQuoteThreshold then .error (.ProgramError 14)
  else if s.baseReserve < s.migBaseThreshold then .error (.ProgramError 15)
  else
    let mq := (getMigrationQuoteAmount s.migQuoteThreshold s.migFeePct).1
    let pb := (s.migBaseThreshold * PROTOCOL_LIQUIDITY_MIGRATION_FEE_BPS) / BASIS_POINT_MAX
    let pq := (mq * PROTOCOL_LIQUIDITY_MIGRATION_FEE_BPS) / BASIS_POINT_MAX
    if s.baseVaultBal < s.migBaseThreshold - pb ∨ s.quoteVaultBal < mq - pq then .error (.ProgramError 9)
    else .ok { s with
      baseVaultBal := s.baseVaultBal - (s.migBaseThreshold - pb)
      quoteVaultBal := s.quoteVaultBal - (mq - pq)
      protocolMigBaseFee := s.protocolMigBaseFee + pb
      protocolMigQuoteFee := s.protocolMigQuoteFee + pq
      isMigrated := true }

def stepWithdrawLeftover (s : DbcState) : RuntimeResult DbcState :=
  if !s.isMigrated ∨ !s.isFixedSupply ∨ s.leftoverClaimed then .error (.ProgramError 16)
  else if s.baseVaultBal < s.totalBaseFees then .error (.ProgramError 9)
  else
    let lo := s.baseVaultBal - s.totalBaseFees
    .ok { s with
      baseVaultBal := s.baseVaultBal - lo
      leftoverClaimed := true
      userBase := updateFn s.userBase s.leftoverReceiver (s.userBase s.leftoverReceiver + lo) }

def stepDbcSafe (s : DbcState) : DbcAction → RuntimeResult DbcState
  | .swap a => stepSwap s a
  | .claimPartnerFee sig mb mq => stepClaimPartnerFee s sig mb mq
  | .claimCreatorFee sig mb mq => stepClaimCreatorFee s sig mb mq
  | .claimProtocolFee cb m => stepClaimProtocolFee s cb m
  | .withdrawPartnerSurplus sig => stepWithdrawPartnerSurplus s sig
  | .withdrawCreatorSurplus sig => stepWithdrawCreatorSurplus s sig
  | .withdrawMigrationFee sig ic => stepWithdrawMigrationFee s sig ic
  | .migrateDammV2 => stepMigrateDammV2 s
  | .withdrawLeftover => stepWithdrawLeftover s
  | .privilegedMintBase sig _ => .error (.MissingRequiredSignature sig)
  | .permanentDelegateBurn _ => .error (.ProgramError 99)

def stepDbcRaw (s : DbcState) : DbcAction → RuntimeResult DbcState
  | .privilegedMintBase sig amt =>
      if !s.baseMintHasAuthority then .error (.MissingRequiredSignature sig)
      else if sig ≠ s.creator ∧ sig ≠ s.partner then .error (.MissingRequiredSignature sig)
      else .ok { s with userBase := updateFn s.userBase sig (s.userBase sig + amt) }
  | .permanentDelegateBurn amt =>
      if s.quoteMintTier ≠ .tier4PermanentDelegate then .error (.ProgramError 99)
      else if s.quoteVaultBal < amt then .error (.ProgramError 9)
      else .ok { s with quoteVaultBal := s.quoteVaultBal - amt }
  | act => stepDbcSafe s act

end Solana.Protocols.MeteoraDbc
