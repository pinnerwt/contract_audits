/-
  Solana/Protocols/MetaDao/Global.lean — MetaDAO Formal Verification & Security Audit
  Source: `/home/pgi/trading/audits/metadao-programs/programs/` (`overflow-checks = true`)
    1. [PROVED] Conditional Vault (`CondVaultInv`): `split_tokens`, `merge_tokens`, `redeem_tokens`
       preserve collateralization & `payout ≤ max(burnFail, burnPass)` (no `as u64` truncation).
    2. [PROVED] Futarchy AMM (`PoolInv`), `k' ≥ k`, TWAP `±maxChange` clamping, single finalization.
    3. [PROVED] v08 Launchpad (`LaunchpadInv`): `fund`, `refund`, `claim` conservation.
    4. [PROVED] Liquidation (`LiqInv`): cumulative pro-rata exactness & rounding-extraction immunity.
    5. [COUNTEREXAMPLE — LOW/BOUNDARY] `arbitrage_after_{spot,conditional}_swap` (`futarchy_amm.rs:664,768`)
       casts `u64 as i64`, wrapping negative when `conditional_output > i64::MAX` (`2^63 - 1`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.MetaDao
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk

def MAX_BPS : Nat := 10000
def PROTOCOL_TAKER_FEE_BPS : Nat := 50
def LP_TAKER_FEE_BPS : Nat := 0
def TOKENS_TO_PARTICIPANTS : Nat := 10000000000000
def U64_MAX : Nat := 18446744073709551615
def I64_MAX : Nat := 9223372036854775807

/-! ### 1. Conditional Vault (`conditional_vault/src/`) -/
structure CondVaultState where
  vaultPk : Pubkey
  underlyingMint : Pubkey
  vaultUnderlying : Nat
  failSupply : Nat
  passSupply : Nat
  resolved : Bool
  numFail : Nat
  numPass : Nat
  denom : Nat
  deriving DecidableEq, Repr

structure CondVaultInv (v : CondVaultState) : Prop where
  unresolved_backing : v.resolved = false → v.failSupply ≤ v.vaultUnderlying ∧ v.passSupply ≤ v.vaultUnderlying
  resolved_denom_pos : v.resolved = true → v.denom > 0 ∧ v.numFail + v.numPass = v.denom
  resolved_backing : v.resolved = true → v.failSupply * v.numFail + v.passSupply * v.numPass ≤ v.vaultUnderlying * v.denom

def stepSplit (v : CondVaultState) (amount : Nat) : Except String CondVaultState :=
  if v.resolved then .error "QuestionAlreadyResolved"
  else .ok { v with vaultUnderlying := v.vaultUnderlying + amount, failSupply := v.failSupply + amount, passSupply := v.passSupply + amount }

def stepMerge (v : CondVaultState) (amount : Nat) : Except String CondVaultState :=
  if v.resolved then .error "QuestionAlreadyResolved"
  else if v.failSupply < amount ∨ v.passSupply < amount ∨ v.vaultUnderlying < amount then .error "InsufficientConditionalTokens"
  else .ok { v with vaultUnderlying := v.vaultUnderlying - amount, failSupply := v.failSupply - amount, passSupply := v.passSupply - amount }

def stepResolve (v : CondVaultState) (numFail numPass : Nat) : Except String CondVaultState :=
  if v.resolved then .error "QuestionAlreadyResolved"
  else if numFail + numPass = 0 then .error "PayoutZero"
  else .ok { v with resolved := true, numFail := numFail, numPass := numPass, denom := numFail + numPass }

def stepRedeem (v : CondVaultState) (burnFail burnPass : Nat) : Except String (CondVaultState × Nat) :=
  if !v.resolved then .error "CantRedeemConditionalTokens"
  else if burnFail > v.failSupply ∨ burnPass > v.passSupply then .error "InsufficientSupply"
  else if v.denom = 0 then .error "PayoutZero"
  else if (burnFail * v.numFail + burnPass * v.numPass) / v.denom > v.vaultUnderlying then .error "AssertFailed"
  else .ok ({ v with vaultUnderlying := v.vaultUnderlying - (burnFail * v.numFail + burnPass * v.numPass) / v.denom,
                     failSupply := v.failSupply - burnFail, passSupply := v.passSupply - burnPass },
            (burnFail * v.numFail + burnPass * v.numPass) / v.denom)

theorem stepSplit_preserves_inv {v v' : CondVaultState} {amt : Nat}
    (hInv : CondVaultInv v) (hOk : stepSplit v amt = .ok v') : CondVaultInv v' := by
  unfold stepSplit at hOk; split at hOk; · cases hOk
  rename_i hRes; simp only [Bool.not_eq_true] at hRes; simp only [Except.ok.injEq] at hOk; subst hOk
  have ⟨hf, hp⟩ := hInv.unresolved_backing hRes
  exact ⟨fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by simp [hRes] at h, fun h => by simp [hRes] at h⟩

theorem stepMerge_preserves_inv {v v' : CondVaultState} {amt : Nat}
    (hInv : CondVaultInv v) (hOk : stepMerge v amt = .ok v') : CondVaultInv v' := by
  unfold stepMerge at hOk; split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hRes hGe; simp only [Bool.not_eq_true] at hRes; simp only [Except.ok.injEq] at hOk; subst hOk
  have ⟨hf, hp⟩ := hInv.unresolved_backing hRes
  exact ⟨fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by simp [hRes] at h, fun h => by simp [hRes] at h⟩

theorem stepResolve_preserves_inv {v v' : CondVaultState} {nf np : Nat}
    (hInv : CondVaultInv v) (hOk : stepResolve v nf np = .ok v') : CondVaultInv v' := by
  unfold stepResolve at hOk; split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hRes hPos; simp only [Bool.not_eq_true] at hRes; simp only [Except.ok.injEq] at hOk; subst hOk
  have ⟨hf, hp⟩ := hInv.unresolved_backing hRes
  refine ⟨fun h => by simp at h, fun _ => ⟨by dsimp only; omega, rfl⟩, fun _ => ?_⟩
  dsimp only; have h1 := Nat.mul_le_mul_right nf hf; have h2 := Nat.mul_le_mul_right np hp
  have h3 := Nat.mul_add v.vaultUnderlying nf np; omega

theorem stepRedeem_preserves_inv {v v' : CondVaultState} {bf bp payout : Nat}
    (hInv : CondVaultInv v) (hOk : stepRedeem v bf bp = .ok (v', payout)) :
    CondVaultInv v' ∧ payout ≤ max bf bp := by
  unfold stepRedeem at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hRes hLe hDen hPay
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hRes
  simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
  have ⟨hDenPos, hSum⟩ := hInv.resolved_denom_pos hRes
  have hBack := hInv.resolved_backing hRes
  have hBf : bf ≤ v.failSupply := by omega
  have hBp : bp ≤ v.passSupply := by omega
  have hPayMul := Nat.div_mul_le_self (bf * v.numFail + bp * v.numPass) v.denom
  have hSubF : (v.failSupply - bf) * v.numFail + bf * v.numFail = v.failSupply * v.numFail := by rw [← Nat.add_mul, Nat.sub_add_cancel hBf]
  have hSubP : (v.passSupply - bp) * v.numPass + bp * v.numPass = v.passSupply * v.numPass := by rw [← Nat.add_mul, Nat.sub_add_cancel hBp]
  have hSubU : (v.vaultUnderlying - (bf * v.numFail + bp * v.numPass) / v.denom) * v.denom +
      ((bf * v.numFail + bp * v.numPass) / v.denom) * v.denom = v.vaultUnderlying * v.denom := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hMaxNum : bf * v.numFail + bp * v.numPass ≤ max bf bp * v.denom := by
    have hm1 := Nat.mul_le_mul_right v.numFail (Nat.le_max_left bf bp)
    have hm2 := Nat.mul_le_mul_right v.numPass (Nat.le_max_right bf bp)
    rw [← hSum, Nat.mul_add]; omega
  have hPayoutLe : (bf * v.numFail + bp * v.numPass) / v.denom ≤ max bf bp := by
    rw [Nat.div_le_iff_le_mul_add_pred hDenPos, Nat.mul_comm v.denom]; omega
  exact ⟨⟨fun h => by simp [hRes] at h, fun _ => ⟨hDenPos, hSum⟩, fun _ => by dsimp only; omega⟩, hPayoutLe⟩

/-! ### 2. Futarchy AMM, TWAP & Proposal Finalization (`futarchy/src/`) -/
inductive SwapDir where | buy | sell deriving DecidableEq, Repr

structure AmmPool where
  baseReserves : Nat
  quoteReserves : Nat
  baseProtocolFee : Nat
  quoteProtocolFee : Nat
  totalLiquidity : Nat
  vaultBase : Nat
  vaultQuote : Nat
  deriving DecidableEq, Repr

def AmmPool.k (p : AmmPool) : Nat := p.baseReserves * p.quoteReserves

structure PoolInv (p : AmmPool) : Prop where
  base_pos : p.baseReserves > 0
  quote_pos : p.quoteReserves > 0
  base_solvency : p.baseReserves + p.baseProtocolFee ≤ p.vaultBase
  quote_solvency : p.quoteReserves + p.quoteProtocolFee ≤ p.vaultQuote

def netSwapIn (inputAmount : Nat) : Nat := (inputAmount * (MAX_BPS - PROTOCOL_TAKER_FEE_BPS)) / MAX_BPS

def stepAmmSwap (p : AmmPool) (inputAmount : Nat) (dir : SwapDir) : Except String (AmmPool × Nat) :=
  match dir with
  | .buy =>
    if p.quoteReserves = 0 ∨ p.baseReserves = 0 then .error "ZeroReserve"
    else if (netSwapIn inputAmount * p.baseReserves) / (p.quoteReserves + netSwapIn inputAmount) ≥ p.baseReserves then .error "ZeroReserve"
    else .ok ({ p with quoteReserves := p.quoteReserves + netSwapIn inputAmount,
                       baseReserves := p.baseReserves - (netSwapIn inputAmount * p.baseReserves) / (p.quoteReserves + netSwapIn inputAmount),
                       quoteProtocolFee := p.quoteProtocolFee + (inputAmount - netSwapIn inputAmount),
                       vaultQuote := p.vaultQuote + inputAmount,
                       vaultBase := p.vaultBase - (netSwapIn inputAmount * p.baseReserves) / (p.quoteReserves + netSwapIn inputAmount) },
              (netSwapIn inputAmount * p.baseReserves) / (p.quoteReserves + netSwapIn inputAmount))
  | .sell =>
    if p.baseReserves = 0 ∨ p.quoteReserves = 0 then .error "ZeroReserve"
    else if (netSwapIn inputAmount * p.quoteReserves) / (p.baseReserves + netSwapIn inputAmount) ≥ p.quoteReserves then .error "ZeroReserve"
    else .ok ({ p with baseReserves := p.baseReserves + netSwapIn inputAmount,
                       quoteReserves := p.quoteReserves - (netSwapIn inputAmount * p.quoteReserves) / (p.baseReserves + netSwapIn inputAmount),
                       baseProtocolFee := p.baseProtocolFee + (inputAmount - netSwapIn inputAmount),
                       vaultBase := p.vaultBase + inputAmount,
                       vaultQuote := p.vaultQuote - (netSwapIn inputAmount * p.quoteReserves) / (p.baseReserves + netSwapIn inputAmount) },
              (netSwapIn inputAmount * p.quoteReserves) / (p.baseReserves + netSwapIn inputAmount))

private theorem cpmm_k_ge (x y a : Nat) (hDen : x + a > 0) : x * y ≤ (x + a) * (y - (a * y) / (x + a)) := by
  have hOutLe : (a * y) / (x + a) ≤ y := by
    have h1 : a * y ≤ (x + a) * y := Nat.mul_le_mul_right y (Nat.le_add_left a x)
    exact (Nat.div_le_iff_le_mul_add_pred hDen).mpr (by omega)
  have hDiv := Nat.div_mul_le_self (a * y) (x + a)
  have hSub : (x + a) * (y - (a * y) / (x + a)) + (x + a) * ((a * y) / (x + a)) = (x + a) * y := by rw [← Nat.mul_add, Nat.sub_add_cancel hOutLe]
  have hExp := Nat.add_mul x a y; rw [Nat.mul_comm (x + a) ((a * y) / (x + a))] at hSub; omega

theorem stepAmmSwap_preserves_inv {p p' : AmmPool} {inAmt outAmt : Nat} {dir : SwapDir}
    (hInv : PoolInv p) (hOk : stepAmmSwap p inAmt dir = .ok (p', outAmt)) : PoolInv p' ∧ p.k ≤ p'.k := by
  have hNetLe : netSwapIn inAmt ≤ inAmt := by
    unfold netSwapIn
    have h1 : inAmt * (MAX_BPS - PROTOCOL_TAKER_FEE_BPS) ≤ MAX_BPS * inAmt := by rw [Nat.mul_comm MAX_BPS]; exact Nat.mul_le_mul_left inAmt (by decide)
    exact (Nat.div_le_iff_le_mul_add_pred (by decide : MAX_BPS > 0)).mpr (by omega)
  cases dir with
  | buy =>
    unfold stepAmmSwap at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    rename_i hNz hOutLt; simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
    have hK := cpmm_k_ge p.quoteReserves p.baseReserves (netSwapIn inAmt) (by have := hInv.quote_pos; omega)
    refine ⟨⟨by dsimp only; omega, by dsimp only; have := hInv.quote_pos; omega,
             by dsimp only; have := hInv.base_solvency; omega, by dsimp only; have := hInv.quote_solvency; omega⟩, ?_⟩
    simp only [AmmPool.k]; rw [Nat.mul_comm p.baseReserves p.quoteReserves, Nat.mul_comm (p.baseReserves - _) (p.quoteReserves + _)]; exact hK
  | sell =>
    unfold stepAmmSwap at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    rename_i hNz hOutLt; simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
    have hK := cpmm_k_ge p.baseReserves p.quoteReserves (netSwapIn inAmt) (by have := hInv.base_pos; omega)
    refine ⟨⟨by dsimp only; have := hInv.base_pos; omega, by dsimp only; omega,
             by dsimp only; have := hInv.base_solvency; omega, by dsimp only; have := hInv.quote_solvency; omega⟩, ?_⟩
    simp only [AmmPool.k]; exact hK

structure TwapState where
  aggregator : Nat
  lastUpdatedTs : Nat
  createdAtTs : Nat
  lastObservation : Nat
  maxChange : Nat
  startDelay : Nat
  deriving DecidableEq, Repr

def stepUpdateTwap (t : TwapState) (now price : Nat) : TwapState :=
  if now < t.lastUpdatedTs + 60 then t
  else
    let newObs := if price > t.lastObservation then min price (t.lastObservation + t.maxChange) else max price (t.lastObservation - t.maxChange)
    let startTs := t.createdAtTs + t.startDelay
    let newAgg := if now ≤ startTs then t.aggregator else t.aggregator + t.lastObservation * (now - max t.lastUpdatedTs startTs)
    { t with lastUpdatedTs := now, lastObservation := newObs, aggregator := newAgg }

theorem twap_update_clamped (t : TwapState) (now price : Nat) :
    (stepUpdateTwap t now price).lastObservation ≤ t.lastObservation + t.maxChange ∧
    t.lastObservation ≤ (stepUpdateTwap t now price).lastObservation + t.maxChange := by
  unfold stepUpdateTwap; split
  · exact ⟨by omega, by omega⟩
  · dsimp only; split <;> omega

inductive PropStatus where | pending | passed | failed deriving DecidableEq, Repr

def stepFinalizeProposal (st : PropStatus) (enqueued duration now passTwap failTwap threshBps : Nat) : Except String PropStatus :=
  if now < enqueued + duration then .error "ProposalTooYoung"
  else if st ≠ .pending then .error "ProposalAlreadyFinalized"
  else .ok (if passTwap > (failTwap * threshBps) / MAX_BPS then .passed else .failed)

theorem finalize_no_double_finalize {st st1 : PropStatus} {enq dur now1 now2 p1 f1 p2 f2 tb : Nat}
    (h1 : stepFinalizeProposal st enq dur now1 p1 f1 tb = .ok st1) :
    ∀ st2, stepFinalizeProposal st1 enq dur now2 p2 f2 tb ≠ .ok st2 := by
  intro st2 h2; unfold stepFinalizeProposal at h1 h2
  split at h1; · cases h1
  split at h1; · cases h1
  simp only [Except.ok.injEq] at h1
  split at h2; · cases h2
  split at h2; · cases h2
  rename_i hPend; cases h1; split at hPend <;> exact hPend (by decide)

/-! ### 3. v08 Launchpad Conservation (`v08_launchpad/src/`) -/
inductive LaunchStatus where | live | closed | complete | refunding deriving DecidableEq, Repr

structure LaunchpadState where
  status : LaunchStatus
  minRaise : Nat
  totalCommitted : Nat
  totalApproved : Nat
  totalRefunded : Nat
  totalBaseClaimed : Nat
  additionalTokens : Nat
  quoteVault : Nat
  baseVault : Nat
  deriving DecidableEq, Repr

structure LaunchpadInv (l : LaunchpadState) : Prop where
  approved_le_committed : l.totalApproved ≤ l.totalCommitted
  live_or_closed_vault : (l.status = .live ∨ l.status = .closed) → l.totalCommitted ≤ l.quoteVault ∧ l.totalRefunded = 0
  refunding_vault : l.status = .refunding → l.totalRefunded ≤ l.totalCommitted ∧ l.totalCommitted - l.totalRefunded ≤ l.quoteVault
  complete_vault : l.status = .complete →
    l.totalApproved > 0 ∧ l.totalRefunded ≤ l.totalCommitted - l.totalApproved ∧
    (l.totalCommitted - l.totalApproved) - l.totalRefunded ≤ l.quoteVault ∧
    l.totalBaseClaimed ≤ TOKENS_TO_PARTICIPANTS ∧ (TOKENS_TO_PARTICIPANTS - l.totalBaseClaimed) + l.additionalTokens ≤ l.baseVault

def stepLaunchFund (l : LaunchpadState) (amt : Nat) : Except String LaunchpadState :=
  if l.status ≠ .live ∨ amt = 0 then .error "InvalidLaunchState"
  else .ok { l with totalCommitted := l.totalCommitted + amt, quoteVault := l.quoteVault + amt }

def stepLaunchRefund (l : LaunchpadState) (recCommitted recApproved : Nat) : Except String (LaunchpadState × Nat) :=
  match l.status with
  | .refunding =>
    if l.totalRefunded + recCommitted > l.totalCommitted ∨ recCommitted > l.quoteVault then .error "InvariantViolated"
    else .ok ({ l with totalRefunded := l.totalRefunded + recCommitted, quoteVault := l.quoteVault - recCommitted }, recCommitted)
  | .complete =>
    if recApproved > recCommitted then .error "InvalidRecord"
    else if l.totalRefunded + (recCommitted - recApproved) > l.totalCommitted - l.totalApproved ∨
        recCommitted - recApproved > l.quoteVault then .error "InvariantViolated"
    else .ok ({ l with totalRefunded := l.totalRefunded + (recCommitted - recApproved),
                       quoteVault := l.quoteVault - (recCommitted - recApproved) }, recCommitted - recApproved)
  | _ => .error "LaunchNotRefunding"

def stepLaunchClaim (l : LaunchpadState) (recApproved : Nat) : Except String (LaunchpadState × Nat) :=
  if l.status ≠ .complete ∨ l.totalApproved = 0 then .error "InvalidLaunchState"
  else if l.totalBaseClaimed + (recApproved * TOKENS_TO_PARTICIPANTS) / l.totalApproved > TOKENS_TO_PARTICIPANTS ∨
      (recApproved * TOKENS_TO_PARTICIPANTS) / l.totalApproved > l.baseVault then .error "InvariantViolated"
  else .ok ({ l with totalBaseClaimed := l.totalBaseClaimed + (recApproved * TOKENS_TO_PARTICIPANTS) / l.totalApproved,
                     baseVault := l.baseVault - (recApproved * TOKENS_TO_PARTICIPANTS) / l.totalApproved },
            (recApproved * TOKENS_TO_PARTICIPANTS) / l.totalApproved)

theorem stepLaunchFund_preserves_inv {l l' : LaunchpadState} {amt : Nat}
    (hInv : LaunchpadInv l) (hOk : stepLaunchFund l amt = .ok l') : LaunchpadInv l' := by
  unfold stepLaunchFund at hOk; split at hOk; · cases hOk
  rename_i hCond; have hLive : l.status = .live := by cases hs : l.status <;> simp [hs] at hCond ⊢
  simp only [Except.ok.injEq] at hOk; subst hOk; have ⟨hq, hr⟩ := hInv.live_or_closed_vault (Or.inl hLive)
  exact ⟨by dsimp only; have := hInv.approved_le_committed; omega, fun _ => ⟨by dsimp only; omega, hr⟩,
         fun h => by simp [hLive] at h, fun h => by simp [hLive] at h⟩

theorem stepLaunchRefund_preserves_inv {l l' : LaunchpadState} {rc ra out : Nat}
    (hInv : LaunchpadInv l) (hOk : stepLaunchRefund l rc ra = .ok (l', out)) : LaunchpadInv l' := by
  unfold stepLaunchRefund at hOk
  cases hs : l.status with
  | live | closed => simp [hs] at hOk
  | refunding =>
    simp only [hs] at hOk; split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, _⟩
    have ⟨hR, hV⟩ := hInv.refunding_vault hs
    exact ⟨hInv.approved_le_committed, fun h => by rcases h with h | h <;> simp at h,
           fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by simp at h⟩
  | complete =>
    simp only [hs] at hOk; split at hOk; · cases hOk
    split at hOk; · cases hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, _⟩
    have ⟨hAp, hR, hV, hBc, hBv⟩ := hInv.complete_vault hs
    exact ⟨hInv.approved_le_committed, fun h => by rcases h with h | h <;> simp at h,
           fun h => by simp at h, fun _ => ⟨hAp, by dsimp only; omega, by dsimp only; omega, hBc, hBv⟩⟩

theorem stepLaunchClaim_preserves_inv {l l' : LaunchpadState} {ra out : Nat}
    (hInv : LaunchpadInv l) (hOk : stepLaunchClaim l ra = .ok (l', out)) : LaunchpadInv l' := by
  unfold stepLaunchClaim at hOk; split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hCond hLim; have hComp : l.status = .complete := by cases hs : l.status <;> simp [hs] at hCond ⊢
  simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, _⟩
  have ⟨hAp, hR, hV, hBc, hBv⟩ := hInv.complete_vault hComp
  exact ⟨hInv.approved_le_committed, fun h => by rcases h with h | h <;> simp [hComp] at h,
         fun h => by simp [hComp] at h, fun _ => ⟨hAp, hR, hV, by dsimp only; omega, by dsimp only; omega⟩⟩

/-! ### 4. Liquidation Pro-Rata Cumulative Refund (`liquidation/src/`) -/
structure LiqState where
  isRefunding : Bool
  baseAssigned : Nat
  baseBurned : Nat
  quoteRefundable : Nat
  quoteRefunded : Nat
  totalQuoteRefundable : Nat
  totalQuoteRefunded : Nat
  vaultQuote : Nat
  deriving DecidableEq, Repr

structure LiqInv (s : LiqState) : Prop where
  assigned_pos : s.quoteRefundable > 0 → s.baseAssigned > 0
  burned_le : s.baseBurned ≤ s.baseAssigned
  refunded_exact : s.baseAssigned > 0 → s.quoteRefunded = (s.quoteRefundable * s.baseBurned) / s.baseAssigned
  refunded_le : s.quoteRefunded ≤ s.quoteRefundable
  total_le : s.totalQuoteRefunded ≤ s.totalQuoteRefundable
  vault_covers : s.totalQuoteRefundable - s.totalQuoteRefunded ≤ s.vaultQuote
  record_le_tot : s.quoteRefundable - s.quoteRefunded ≤ s.totalQuoteRefundable - s.totalQuoteRefunded

def stepLiqRefund (s : LiqState) (userBaseBal : Nat) : Except String (LiqState × Nat) :=
  if !s.isRefunding then .error "RefundingNotEnabled"
  else if min (s.baseAssigned - s.baseBurned) userBaseBal = 0 then .error "NothingToRefund"
  else if (s.quoteRefundable * (s.baseBurned + min (s.baseAssigned - s.baseBurned) userBaseBal)) / s.baseAssigned < s.quoteRefunded then .error "Underflow"
  else if (s.quoteRefundable * (s.baseBurned + min (s.baseAssigned - s.baseBurned) userBaseBal)) / s.baseAssigned - s.quoteRefunded > s.vaultQuote then .error "InsufficientVault"
  else
    let newBurned := s.baseBurned + min (s.baseAssigned - s.baseBurned) userBaseBal
    let qt := (s.quoteRefundable * newBurned) / s.baseAssigned - s.quoteRefunded
    .ok ({ s with baseBurned := newBurned, quoteRefunded := s.quoteRefunded + qt,
                  totalQuoteRefunded := s.totalQuoteRefunded + qt, vaultQuote := s.vaultQuote - qt }, qt)

theorem stepLiqRefund_preserves_inv {s s' : LiqState} {bal out : Nat}
    (hInv : LiqInv s) (hOk : stepLiqRefund s bal = .ok (s', out)) :
    LiqInv s' ∧ s'.quoteRefunded = (s.quoteRefundable * s'.baseBurned) / s.baseAssigned := by
  unfold stepLiqRefund at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hRef hEffNz hMono hVault; simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
  have hBurnLe : s.baseBurned + min (s.baseAssigned - s.baseBurned) bal ≤ s.baseAssigned := by have := hInv.burned_le; omega
  have hAssPos : s.baseAssigned > 0 := by omega
  have hOwedLe : (s.quoteRefundable * (s.baseBurned + min (s.baseAssigned - s.baseBurned) bal)) / s.baseAssigned ≤ s.quoteRefundable := by
    have h1 : s.quoteRefundable * (s.baseBurned + min (s.baseAssigned - s.baseBurned) bal) ≤ s.baseAssigned * s.quoteRefundable := by
      rw [Nat.mul_comm s.baseAssigned]; exact Nat.mul_le_mul_left s.quoteRefundable hBurnLe
    exact (Nat.div_le_iff_le_mul_add_pred hAssPos).mpr (by omega)
  have hRefEq : s.quoteRefunded + ((s.quoteRefundable * (s.baseBurned + min (s.baseAssigned - s.baseBurned) bal)) / s.baseAssigned - s.quoteRefunded) =
      (s.quoteRefundable * (s.baseBurned + min (s.baseAssigned - s.baseBurned) bal)) / s.baseAssigned := by omega
  refine ⟨⟨hInv.assigned_pos, hBurnLe, fun _ => by dsimp only; exact hRefEq, by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; exact hRefEq⟩
  · dsimp only; have := hInv.total_le; have := hInv.record_le_tot; omega
  · dsimp only; have := hInv.vault_covers; have := hInv.record_le_tot; have := hInv.total_le; omega
  · dsimp only; have := hInv.record_le_tot; have := hInv.total_le; omega

/-! ### 5. Counterexample (`futarchy_amm.rs:664, 768`) & Global Composition -/
def rustU64AsI64 (x : Nat) : Int :=
  if x ≤ I64_MAX then Int.ofNat x else Int.ofNat x - Int.ofNat (U64_MAX + 1)

theorem counterexample_arb_u64_as_i64_wrap :
    let condOut : Nat := I64_MAX + 1
    let inAmt : Nat := 1
    condOut > inAmt ∧ rustU64AsI64 condOut < 0 := by decide

structure MetaDaoState where
  vault : CondVaultState
  amm : AmmPool
  lp : LaunchpadState
  liq : LiqState

structure MetaDaoInv (s : MetaDaoState) : Prop where
  vault : CondVaultInv s.vault
  amm : PoolInv s.amm
  lp : LaunchpadInv s.lp
  liq : LiqInv s.liq

inductive MetaDaoStep : MetaDaoState → MetaDaoState → Prop where
  | split  {s v'} {amt : Nat} (h : stepSplit s.vault amt = .ok v') : MetaDaoStep s { s with vault := v' }
  | merge  {s v'} {amt : Nat} (h : stepMerge s.vault amt = .ok v') : MetaDaoStep s { s with vault := v' }
  | redeem {s v'} {bf bp p : Nat} (h : stepRedeem s.vault bf bp = .ok (v', p)) : MetaDaoStep s { s with vault := v' }
  | swap   {s a'} {amt out : Nat} {d : SwapDir} (h : stepAmmSwap s.amm amt d = .ok (a', out)) : MetaDaoStep s { s with amm := a' }
  | fund   {s l'} {amt : Nat} (h : stepLaunchFund s.lp amt = .ok l') : MetaDaoStep s { s with lp := l' }
  | refund {s l'} {rc ra out : Nat} (h : stepLaunchRefund s.lp rc ra = .ok (l', out)) : MetaDaoStep s { s with lp := l' }
  | claim  {s l'} {ra out : Nat} (h : stepLaunchClaim s.lp ra = .ok (l', out)) : MetaDaoStep s { s with lp := l' }
  | liqRef {s q'} {bal out : Nat} (h : stepLiqRefund s.liq bal = .ok (q', out)) : MetaDaoStep s { s with liq := q' }

theorem metaDao_inductive_invariant {s s' : MetaDaoState}
    (hInv : MetaDaoInv s) (hStep : MetaDaoStep s s') : MetaDaoInv s' := by
  cases hStep with
  | split h  => exact ⟨stepSplit_preserves_inv hInv.vault h, hInv.amm, hInv.lp, hInv.liq⟩
  | merge h  => exact ⟨stepMerge_preserves_inv hInv.vault h, hInv.amm, hInv.lp, hInv.liq⟩
  | redeem h => exact ⟨(stepRedeem_preserves_inv hInv.vault h).1, hInv.amm, hInv.lp, hInv.liq⟩
  | swap h   => exact ⟨hInv.vault, (stepAmmSwap_preserves_inv hInv.amm h).1, hInv.lp, hInv.liq⟩
  | fund h   => exact ⟨hInv.vault, hInv.amm, stepLaunchFund_preserves_inv hInv.lp h, hInv.liq⟩
  | refund h => exact ⟨hInv.vault, hInv.amm, stepLaunchRefund_preserves_inv hInv.lp h, hInv.liq⟩
  | claim h  => exact ⟨hInv.vault, hInv.amm, stepLaunchClaim_preserves_inv hInv.lp h, hInv.liq⟩
  | liqRef h => exact ⟨hInv.vault, hInv.amm, hInv.lp, (stepLiqRefund_preserves_inv hInv.liq h).1⟩

end Solana.Protocols.MetaDao
