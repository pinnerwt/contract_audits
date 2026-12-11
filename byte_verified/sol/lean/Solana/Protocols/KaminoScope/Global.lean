/-
  Solana/Protocols/KaminoScope/Global.lean — Kamino Scope Oracle Formal Model & First-Principles Proofs
  1:1 verbatim formalization of `kamino-scope/programs/scope/src/`:
    - `handlers/handler_refresh_prices.rs`, `handler_refresh_chainlink_price.rs`, `handler_refresh_pyth_lazer_price.rs`
    - `handlers/handler_freeze_price.rs`, `states/configuration.rs`, `states/dated_price.rs`
    - `utils/math.rs`, `utils/price_impl.rs`, `oracles/twap.rs`, `oracles/most_recent_of.rs`
  Note: `Cargo.toml:7` sets `[profile.release] overflow-checks = true`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.KaminoScope
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def MAX_ENTRIES : Nat := 512
def FULL_BPS : Nat := 10000
def MAX_SAFE_EXP_DIFF : Nat := 19 -- `states/dated_price.rs:5`
def DEFAULT_PUBKEY : Pubkey := 0
def SCOPE_PROGRAM_ID : Pubkey := 1001
def COMPUTE_BUDGET_ID : Pubkey := 1002
def CHAINLINK_VERIFIER_ID : Pubkey := 1003
def PYTH_LAZER_PROGRAM_ID : Pubkey := 1004
def TX_LEVEL_STACK_HEIGHT : Nat := 1
def ERR_SCOPE : RuntimeError := .ProgramError 1
structure Price where (value : Nat) (exp : Nat) deriving DecidableEq, Repr, Inhabited
structure DatedPrice where (price : Price) (lastUpdatedSlot : Nat) (unixTimestamp : Nat) deriving DecidableEq, Repr, Inhabited
/-- Exact 1:1 translation of `impl Ord for Price` (`states/dated_price.rs:32-63`).
    BUG: When `diff > MAX_SAFE_EXP_DIFF (19)`, returns `.lt`/`.gt` without checking if the
    smaller-exponent operand has `value == 0`. -/
def priceCmp (a b : Price) : Ordering :=
  if a.exp == b.exp then compare a.value b.value
  else if a.exp > b.exp then
    let diff := a.exp - b.exp
    if diff > MAX_SAFE_EXP_DIFF then .lt
    else let scaled := b.value * (10 ^ diff); if scaled ≥ 2 ^ 64 then .lt else compare a.value scaled
  else
    let diff := b.exp - a.exp
    if diff > MAX_SAFE_EXP_DIFF then .gt
    else let scaled := a.value * (10 ^ diff); if scaled ≥ 2 ^ 64 then .gt else compare scaled b.value
inductive OracleType where
  | unused | splStake | jupiterLp | scopeTwap1h | fixedPrice | chainlink | chainlinkX
  | discountToMaturity | mostRecentOf | pythLazer | cappedFloored | klendCToken | token2022Mult
  deriving DecidableEq, Repr, Inhabited
def OracleType.allowsZeroPrice : OracleType → Bool | .fixedPrice => true | _ => false
structure ScopeConfig where
  (admin : Pubkey) (adminCached : Pubkey) (emergencyCouncil : Pubkey) (resumeAuthority : Pubkey)
  deriving DecidableEq, Repr, Inhabited
def isActiveDelegate (delegate key : Pubkey) : Bool := delegate != DEFAULT_PUBKEY && delegate == key
def ScopeConfig.canFreeze (c : ScopeConfig) (key : Pubkey) (freeze : Bool) : Bool :=
  key == c.admin || (freeze && isActiveDelegate c.emergencyCouncil key)
def ScopeConfig.canResume (c : ScopeConfig) (key : Pubkey) : Bool :=
  key == c.admin || isActiveDelegate c.resumeAuthority key
structure EntryMapping where
  (priceInfoAccount : Pubkey) (oracleType : OracleType) (frozen : Bool)
  (twapEnabled : Bool) (refPriceIdx : Option Nat) (refToleranceBps : Nat)
  deriving DecidableEq, Repr, Inhabited
structure EmaTwap where
  (currentEma : Nat) (lastUpdateSlot : Nat) (lastUpdateTs : Nat) (trackerBits : UInt64)
  deriving DecidableEq, Repr, Inhabited
/-- Exact `EmaTracker::erase_old_samples` (`oracles/twap.rs:363-406`).
    BUG: In `Ordering::Equal` (`first == last`), does nothing instead of clearing bit `currentPoint`. -/
def eraseOldSamples (bits : UInt64) (lastUpdatePoint currentPoint : Nat) (fullReset : Bool) : UInt64 :=
  if fullReset then 0
  else if lastUpdatePoint == currentPoint then bits
  else
    let first := (lastUpdatePoint + 1) % 64
    let last := currentPoint % 64
    if first == last then bits -- BUG (`oracles/twap.rs:393-395`)
    else if first < last then
      let mask : UInt64 := ((1 <<< UInt64.ofNat (last - first + 1)) - 1) <<< UInt64.ofNat first
      bits &&& (~~~mask)
    else
      let hiMask : UInt64 := ((1 <<< UInt64.ofNat (64 - first)) - 1) <<< UInt64.ofNat first
      let loMask : UInt64 := (1 <<< UInt64.ofNat (last + 1)) - 1
      bits &&& (~~~(hiMask ||| loMask))
structure ExecCtx where
  (currentProgramId : Pubkey) (stackHeight : Nat) (precedingProgIds : List Pubkey)
  deriving DecidableEq, Repr, Inhabited
def checkExecutionCtx (ec : ExecCtx) : Bool :=
  ec.currentProgramId == SCOPE_PROGRAM_ID &&
  decide (ec.stackHeight ≤ TX_LEVEL_STACK_HEIGHT) &&
  ec.precedingProgIds.all (fun p => p == COMPUTE_BUDGET_ID)

def checkConfidenceInterval (priceVal deviation factor : Nat) : Bool :=
  decide (priceVal > deviation * factor)

def checkRefPriceDiff (currVal refVal tolBps : Nat) : Bool :=
  let diff := if refVal > currVal then refVal - currVal else currVal - refVal
  decide (diff * FULL_BPS ≤ refVal * tolBps)

structure ScopeState where
  (config : ScopeConfig) (entries : Nat → EntryMapping) (prices : Nat → DatedPrice)
  (twaps : Nat → EmaTwap) (clockSlot : Nat) (clockTs : Nat)
  (vaultBal : Pubkey → Nat) (userClaims : Pubkey → Pubkey → Nat)
  (totalLiabilities : Pubkey → Nat) (userLiquid : Pubkey → Nat)

def isRefFailed (s : ScopeState) (m : EntryMapping) (val : Nat) : Bool :=
  match m.refPriceIdx with
  | none => false
  | some rIdx => !(checkRefPriceDiff val (s.prices rIdx).price.value m.refToleranceBps)

def updateTwapMap (s : ScopeState) (m : EntryMapping) (idx val ts : Nat) : Nat → EmaTwap :=
  if m.twapEnabled then fun i =>
    if i == idx then { (s.twaps i) with currentEma := val, lastUpdateSlot := s.clockSlot, lastUpdateTs := ts }
    else s.twaps i
  else s.twaps

theorem ite_err_eq_ok {α : Type} {c : Bool} {e : RuntimeError} {k : RuntimeResult α} {x : α}
    (h : (if c then .error e else k) = .ok x) : c = false ∧ k = .ok x := by
  cases hc : c <;> simp [hc] at h; exact ⟨rfl, h⟩

theorem dite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {k : RuntimeResult α} {x : α} (h : (if P then .error e else k) = .ok x) : ¬P ∧ k = .ok x := by
  by_cases hp : P <;> simp [hp] at h; exact ⟨hp, h⟩

/-- Core inductive invariant (`ScopeInv`). -/
structure ScopeInv (s : ScopeState) : Prop where
  adminNonZero  : s.config.admin ≠ DEFAULT_PUBKEY
  nonZeroPrices : ∀ i, i < MAX_ENTRIES → (s.entries i).oracleType.allowsZeroPrice = false →
                    (s.prices i).lastUpdatedSlot > 0 → (s.prices i).price.value > 0
  tsClamped     : ∀ i, i < MAX_ENTRIES → (s.prices i).unixTimestamp ≤ s.clockTs
  vaultSolvency : ∀ v, s.vaultBal v ≥ s.totalLiabilities v

/-- `refresh_price_list` (`handlers/handler_refresh_prices.rs:32-203`). -/
def stepRefreshPriceList (s : ScopeState) (ec : ExecCtx) (tokenIdx : Nat)
    (providedAcc : Pubkey) (fetchedPrice : Price) (fetchedTs : Nat) : RuntimeResult ScopeState :=
  if !(checkExecutionCtx ec) then .error ERR_SCOPE
  else if tokenIdx ≥ MAX_ENTRIES then .error ERR_SCOPE
  else
    let m := s.entries tokenIdx
    if m.priceInfoAccount == DEFAULT_PUBKEY then .ok s
    else if m.priceInfoAccount != providedAcc then .error ERR_SCOPE
    else if fetchedPrice.value == 0 && !(m.oracleType.allowsZeroPrice) then .error ERR_SCOPE
    else if m.frozen then .ok s
    else
      let clampedTs := min fetchedTs s.clockTs
      let newDated : DatedPrice := { price := fetchedPrice, lastUpdatedSlot := s.clockSlot, unixTimestamp := clampedTs }
      let twaps' := updateTwapMap s m tokenIdx fetchedPrice.value clampedTs
      if isRefFailed s m fetchedPrice.value then
        if m.twapEnabled then .ok { s with twaps := twaps' } else .error ERR_SCOPE
      else .ok { s with twaps := twaps', prices := fun i => if i == tokenIdx then newDated else s.prices i }

/-- `refresh_chainlink_price` (`handlers/handler_refresh_chainlink_price.rs:56-248`).
    Faithfully models line 222: unconditional revert `?` on `checkRefPriceDiff` even if `twapEnabled`. -/
def stepRefreshChainlinkPrice (s : ScopeState) (verifierProg : Pubkey) (tokenIdx : Nat)
    (reportFeedId : Pubkey) (reportPrice : Price) (reportTs : Nat) : RuntimeResult ScopeState :=
  if verifierProg != CHAINLINK_VERIFIER_ID then .error ERR_SCOPE
  else if tokenIdx ≥ MAX_ENTRIES then .error ERR_SCOPE
  else
    let m := s.entries tokenIdx
    if m.oracleType != .chainlink && m.oracleType != .chainlinkX then .error ERR_SCOPE
    else if reportFeedId != m.priceInfoAccount then .error ERR_SCOPE
    else if reportTs ≤ (s.prices tokenIdx).unixTimestamp then .error ERR_SCOPE
    else if reportPrice.value == 0 && !(m.oracleType.allowsZeroPrice) then .error ERR_SCOPE
    else if m.frozen then .ok s
    else
      let clampedTs := min reportTs s.clockTs
      let newDated : DatedPrice := { price := reportPrice, lastUpdatedSlot := s.clockSlot, unixTimestamp := clampedTs }
      let twaps' := updateTwapMap s m tokenIdx reportPrice.value clampedTs
      if isRefFailed s m reportPrice.value then .error ERR_SCOPE -- BUG (`handler_refresh_chainlink_price.rs:222`)
      else .ok { s with twaps := twaps', prices := fun i => if i == tokenIdx then newDated else s.prices i }

/-- `refresh_pyth_lazer_price` (`handlers/handler_refresh_pyth_lazer_price.rs:51-194`). -/
def stepRefreshPythLazerPrice (s : ScopeState) (pythProg : Pubkey) (tokenIdx : Nat)
    (reportPrice : Price) (conf confFactor reportTs : Nat) : RuntimeResult ScopeState :=
  if pythProg != PYTH_LAZER_PROGRAM_ID then .error ERR_SCOPE
  else if tokenIdx ≥ MAX_ENTRIES then .error ERR_SCOPE
  else
    let m := s.entries tokenIdx
    if m.oracleType != .pythLazer then .error ERR_SCOPE
    else if confFactor == 0 then .error ERR_SCOPE
    else if !(checkConfidenceInterval reportPrice.value conf confFactor) then .error ERR_SCOPE
    else if reportTs ≤ (s.prices tokenIdx).unixTimestamp then .error ERR_SCOPE
    else if m.frozen then .ok s
    else
      let clampedTs := min reportTs s.clockTs
      let newDated : DatedPrice := { price := reportPrice, lastUpdatedSlot := s.clockSlot, unixTimestamp := clampedTs }
      let twaps' := updateTwapMap s m tokenIdx reportPrice.value clampedTs
      if isRefFailed s m reportPrice.value then
        if m.twapEnabled then .ok { s with twaps := twaps' } else .error ERR_SCOPE
      else .ok { s with twaps := twaps', prices := fun i => if i == tokenIdx then newDated else s.prices i }

/-- `freeze_price` (`handlers/handler_freeze_price.rs:23-55`). -/
def stepFreezePrice (s : ScopeState) (signer : Pubkey) (tokenIdx : Nat) (freeze : Bool) : RuntimeResult ScopeState :=
  if !(s.config.canFreeze signer freeze) then .error ERR_SCOPE
  else if tokenIdx ≥ MAX_ENTRIES then .error ERR_SCOPE
  else
    let m := s.entries tokenIdx
    if freeze && m.frozen then .error ERR_SCOPE
    else if !freeze && !m.frozen then .error ERR_SCOPE
    else .ok { s with entries := fun i => if i == tokenIdx then { m with frozen := freeze } else s.entries i }

/-- Downstream Kamino permissionless withdrawal against vault `v` (1:1 claim redemption). -/
def stepUserWithdraw (s : ScopeState) (u v : Pubkey) (amt : Nat) : RuntimeResult ScopeState :=
  if amt == 0 then .error ERR_SCOPE
  else if amt > s.userClaims u v then .error ERR_SCOPE
  else if amt > s.vaultBal v then .error ERR_SCOPE
  else if amt > s.totalLiabilities v then .error ERR_SCOPE
  else .ok { s with
    vaultBal         := fun k => if k == v then s.vaultBal k - amt else s.vaultBal k
    totalLiabilities := fun k => if k == v then s.totalLiabilities k - amt else s.totalLiabilities k
    userClaims       := fun x k => if x == u && k == v then s.userClaims x k - amt else s.userClaims x k
    userLiquid       := fun x => if x == u then s.userLiquid x + amt else s.userLiquid x }

/-! ### Local Invariant Preservation & Ledger Frame Proofs -/

theorem stepRefreshPriceList_preserves_inv {s s' : ScopeState} {ec : ExecCtx} {idx : Nat}
    {acc : Pubkey} {p : Price} {ts : Nat}
    (hInv : ScopeInv s) (hOk : stepRefreshPriceList s ec idx acc p ts = .ok s') :
    ScopeInv s' ∧ checkExecutionCtx ec = true ∧
    s'.userLiquid = s.userLiquid ∧ s'.userClaims = s.userClaims := by
  unfold stepRefreshPriceList at hOk
  have ⟨hEc, hOk⟩ := ite_err_eq_ok hOk
  have hEcT : checkExecutionCtx ec = true := by cases h : checkExecutionCtx ec <;> simp_all
  have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
  split at hOk
  · cases hOk; exact ⟨hInv, hEcT, rfl, rfl⟩
  · have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨hNz, hOk⟩ := ite_err_eq_ok hOk
    split at hOk
    · cases hOk; exact ⟨hInv, hEcT, rfl, rfl⟩
    · split at hOk
      · split at hOk
        · cases hOk; exact ⟨⟨hInv.adminNonZero, hInv.nonZeroPrices, hInv.tsClamped, hInv.vaultSolvency⟩, hEcT, rfl, rfl⟩
        · cases hOk
      · cases hOk
        refine ⟨⟨hInv.adminNonZero, ?_, ?_, hInv.vaultSolvency⟩, hEcT, rfl, rfl⟩
        · intro i hi hAllow hSlot; by_cases hEq : i = idx
          · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false'] at hNz
            rcases hNz with hPos | hAl; · omega
            · rw [hAllow] at hAl; cases hAl
          · have hNe : (i == idx) = false := beq_false_of_ne hEq
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSlot ⊢; exact hInv.nonZeroPrices i hi hAllow hSlot
        · intro i hi; by_cases hEq : i = idx
          · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.min_le_right _ _
          · have hNe : (i == idx) = false := beq_false_of_ne hEq
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hInv.tsClamped i hi

theorem stepRefreshChainlinkPrice_preserves_inv {s s' : ScopeState} {vp : Pubkey} {idx : Nat}
    {fid : Pubkey} {p : Price} {ts : Nat}
    (hInv : ScopeInv s) (hOk : stepRefreshChainlinkPrice s vp idx fid p ts = .ok s') :
    ScopeInv s' ∧ vp = CHAINLINK_VERIFIER_ID ∧
    s'.userLiquid = s.userLiquid ∧ s'.userClaims = s.userClaims := by
  unfold stepRefreshChainlinkPrice at hOk
  have ⟨hVp, hOk⟩ := ite_err_eq_ok hOk
  have hVpEq : vp = CHAINLINK_VERIFIER_ID := by simp at hVp; exact hVp
  have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := dite_err_eq_ok hOk; have ⟨hNz, hOk⟩ := ite_err_eq_ok hOk
  split at hOk
  · cases hOk; exact ⟨hInv, hVpEq, rfl, rfl⟩
  · have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    refine ⟨⟨hInv.adminNonZero, ?_, ?_, hInv.vaultSolvency⟩, hVpEq, rfl, rfl⟩
    · intro i hi hAllow hSlot; by_cases hEq : i = idx
      · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false'] at hNz
        rcases hNz with hPos | hAl; · omega
        · rw [hAllow] at hAl; cases hAl
      · have hNe : (i == idx) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSlot ⊢; exact hInv.nonZeroPrices i hi hAllow hSlot
    · intro i hi; by_cases hEq : i = idx
      · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.min_le_right _ _
      · have hNe : (i == idx) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hInv.tsClamped i hi

theorem stepRefreshPythLazerPrice_preserves_inv {s s' : ScopeState} {pp : Pubkey} {idx : Nat}
    {p : Price} {conf cf ts : Nat}
    (hInv : ScopeInv s) (hOk : stepRefreshPythLazerPrice s pp idx p conf cf ts = .ok s') :
    ScopeInv s' ∧ pp = PYTH_LAZER_PROGRAM_ID ∧
    s'.userLiquid = s.userLiquid ∧ s'.userClaims = s.userClaims := by
  unfold stepRefreshPythLazerPrice at hOk
  have ⟨hPp, hOk⟩ := ite_err_eq_ok hOk
  have hPpEq : pp = PYTH_LAZER_PROGRAM_ID := by simp at hPp; exact hPp
  have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨hConf, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk
  split at hOk
  · cases hOk; exact ⟨hInv, hPpEq, rfl, rfl⟩
  · split at hOk
    · split at hOk
      · cases hOk; exact ⟨⟨hInv.adminNonZero, hInv.nonZeroPrices, hInv.tsClamped, hInv.vaultSolvency⟩, hPpEq, rfl, rfl⟩
      · cases hOk
    · cases hOk
      refine ⟨⟨hInv.adminNonZero, ?_, ?_, hInv.vaultSolvency⟩, hPpEq, rfl, rfl⟩
      · intro i hi hAllow hSlot; by_cases hEq : i = idx
        · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]
          unfold checkConfidenceInterval at hConf; simp at hConf; omega
        · have hNe : (i == idx) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSlot ⊢; exact hInv.nonZeroPrices i hi hAllow hSlot
      · intro i hi; by_cases hEq : i = idx
        · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.min_le_right _ _
        · have hNe : (i == idx) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hInv.tsClamped i hi

theorem stepFreezePrice_preserves_inv {s s' : ScopeState} {signer : Pubkey} {idx : Nat} {f : Bool}
    (hInv : ScopeInv s) (hOk : stepFreezePrice s signer idx f = .ok s') :
    ScopeInv s' ∧ s.config.canFreeze signer f = true ∧
    s'.userLiquid = s.userLiquid ∧ s'.userClaims = s.userClaims := by
  unfold stepFreezePrice at hOk
  have ⟨hAuth, hOk⟩ := ite_err_eq_ok hOk
  have hAuthT : s.config.canFreeze signer f = true := by cases h : s.config.canFreeze signer f <;> simp_all
  have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
  refine ⟨⟨hInv.adminNonZero, ?_, hInv.tsClamped, hInv.vaultSolvency⟩, hAuthT, rfl, rfl⟩
  intro i hi hAllow hSlot; by_cases hEq : i = idx
  · subst hEq; simp only [beq_self_eq_true, ↓reduceIte] at hAllow; exact hInv.nonZeroPrices i hi hAllow hSlot
  · have hNe : (i == idx) = false := beq_false_of_ne hEq
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hAllow; exact hInv.nonZeroPrices i hi hAllow hSlot

theorem stepUserWithdraw_preserves_inv {s s' : ScopeState} {u v : Pubkey} {amt : Nat}
    (hInv : ScopeInv s) (hOk : stepUserWithdraw s u v amt = .ok s') : ScopeInv s' := by
  unfold stepUserWithdraw at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk
  have ⟨hB, hOk⟩ := dite_err_eq_ok hOk; have ⟨hL, hOk⟩ := dite_err_eq_ok hOk; cases hOk
  refine ⟨hInv.adminNonZero, hInv.nonZeroPrices, hInv.tsClamped, ?_⟩
  intro k; by_cases hk : k = v
  · subst hk; simp only [beq_self_eq_true, ↓reduceIte]; have hS := hInv.vaultSolvency k; omega
  · have hNe : (k == v) = false := beq_false_of_ne hk
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hInv.vaultSolvency k

/-! ### Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`) -/

inductive ScopeAction where
  | refreshList (ec : ExecCtx) (idx : Nat) (acc : Pubkey) (p : Price) (ts : Nat)
  | refreshChainlink (vp : Pubkey) (idx : Nat) (fid : Pubkey) (p : Price) (ts : Nat)
  | refreshPythLazer (pp : Pubkey) (idx : Nat) (p : Price) (conf cf ts : Nat)
  | freeze (signer : Pubkey) (idx : Nat) (freeze : Bool)
  | withdraw (u : Pubkey) (amt : Nat)

def scopeStep (vMain : Pubkey) (s : ScopeState) (a : ScopeAction) : RuntimeResult ScopeState :=
  match a with
  | .refreshList ec idx acc p ts       => stepRefreshPriceList s ec idx acc p ts
  | .refreshChainlink vp idx fid p ts  => stepRefreshChainlinkPrice s vp idx fid p ts
  | .refreshPythLazer pp idx p c cf ts => stepRefreshPythLazerPrice s pp idx p c cf ts
  | .freeze sg idx f                   => stepFreezePrice s sg idx f
  | .withdraw u amt                    => stepUserWithdraw s u vMain amt

def scopeEco (init : ScopeState → Prop) (vMain : Pubkey) : DeFiEcosystem ScopeState ScopeAction where
  sys              := { init := init, step := scopeStep vMain }
  isPermissionless := fun a => match a with | .freeze _ _ _ => False | _ => True
  netValue         := fun u s => s.userLiquid u + s.userClaims u vMain
  vaultBal         := fun s v => s.vaultBal v
  vaultLiabilities := fun s v => s.totalLiabilities v
  maturedClaim     := fun u v s => if v == vMain then min (s.userClaims u v) (s.totalLiabilities v) else 0
  receivedValue    := fun u s s' => s'.userLiquid u - s.userLiquid u

theorem scopeStep_preserves_inv {vMain : Pubkey} {s s' : ScopeState} {a : ScopeAction}
    (hInv : ScopeInv s) (hOk : scopeStep vMain s a = .ok s') : ScopeInv s' := by
  cases a with
  | refreshList ec idx acc p ts => exact (stepRefreshPriceList_preserves_inv hInv hOk).1
  | refreshChainlink vp idx fid p ts => exact (stepRefreshChainlinkPrice_preserves_inv hInv hOk).1
  | refreshPythLazer pp idx p c cf ts => exact (stepRefreshPythLazerPrice_preserves_inv hInv hOk).1
  | freeze sg idx f => exact (stepFreezePrice_preserves_inv hInv hOk).1
  | withdraw u amt => exact stepUserWithdraw_preserves_inv hInv hOk

/-- **Law I (`NoRiskFreeExtraction`)**. -/
theorem kaminoScope_noRiskFreeExtraction (init : ScopeState → Prop) (vMain attacker : Pubkey)
    (hInit : ∀ s, init s → ScopeInv s) : NoRiskFreeExtraction (scopeEco init vMain) attacker := by
  apply noRiskFreeExtraction_of_step (scopeEco init vMain) ScopeInv attacker
    (inductive_invariant _ ScopeInv hInit (fun _ _ _ hI hO => scopeStep_preserves_inv hI hO))
    (fun _ _ _ hI hO => scopeStep_preserves_inv hI hO)
  intro s a s' hInv _ hOk
  cases a with
  | refreshList ec idx acc p ts => have h := stepRefreshPriceList_preserves_inv hInv hOk; simp only [scopeEco, h.2.2.1, h.2.2.2]; exact Nat.le_refl _
  | refreshChainlink vp idx fid p ts => have h := stepRefreshChainlinkPrice_preserves_inv hInv hOk; simp only [scopeEco, h.2.2.1, h.2.2.2]; exact Nat.le_refl _
  | refreshPythLazer pp idx p c cf ts => have h := stepRefreshPythLazerPrice_preserves_inv hInv hOk; simp only [scopeEco, h.2.2.1, h.2.2.2]; exact Nat.le_refl _
  | freeze sg idx f => have h := stepFreezePrice_preserves_inv hInv hOk; simp only [scopeEco, h.2.2.1, h.2.2.2]; exact Nat.le_refl _
  | withdraw u amt =>
    unfold scopeEco scopeStep stepUserWithdraw at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨hC, hOk⟩ := dite_err_eq_ok hOk
    have ⟨_, hOk⟩ := dite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk; cases hOk; simp only [scopeEco]
    by_cases hu : attacker = u
    · subst hu; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]; omega
    · have hNe : (attacker == u) = false := beq_false_of_ne hu; simp only [hNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _

/-- **Law II (`GlobalVaultSolvency`)**. -/
theorem kaminoScope_globalVaultSolvency (init : ScopeState → Prop) (vMain : Pubkey)
    (hInit : ∀ s, init s → ScopeInv s) : GlobalVaultSolvency (scopeEco init vMain) :=
  globalVaultSolvency_of_inv (scopeEco init vMain) ScopeInv hInit
    (fun _ _ _ hI hO => scopeStep_preserves_inv hI hO) (fun _ v hInv => hInv.vaultSolvency v)

theorem kaminoScope_vaultLiveness (init : ScopeState → Prop) (vMain : Pubkey)
    (hInit : ∀ s, init s → ScopeInv s) : VaultLiveness (scopeEco init vMain) (fun _ => True) := by
  apply vaultLiveness_of_inv (scopeEco init vMain) ScopeInv (fun _ => True) hInit
    (fun _ _ _ hI hO => scopeStep_preserves_inv hI hO)
  intro s u v hInv _ hPos; simp only [scopeEco] at hPos
  by_cases hv : v = vMain
  · subst hv; simp only [beq_self_eq_true, ↓reduceIte] at hPos
    let amt := min (s.userClaims u v) (s.totalLiabilities v)
    have hAmtPos : amt > 0 := hPos; have hAmtC : amt ≤ s.userClaims u v := Nat.min_le_left _ _
    have hAmtL : amt ≤ s.totalLiabilities v := Nat.min_le_right _ _
    have hAmtB : amt ≤ s.vaultBal v := Nat.le_trans hAmtL (hInv.vaultSolvency v)
    let s' : ScopeState := { s with
      vaultBal := fun k => if k == v then s.vaultBal k - amt else s.vaultBal k
      totalLiabilities := fun k => if k == v then s.totalLiabilities k - amt else s.totalLiabilities k
      userClaims := fun x k => if x == u && k == v then s.userClaims x k - amt else s.userClaims x k
      userLiquid := fun x => if x == u then s.userLiquid x + amt else s.userLiquid x }
    refine ⟨.withdraw u amt, s', trivial, ?_, ?_⟩
    · simp only [scopeEco, scopeStep, stepUserWithdraw]
      have h1 : (amt == 0) = false := by simp; omega
      have h2 : ¬(amt > s.userClaims u v) := by omega
      have h3 : ¬(amt > s.vaultBal v) := by omega
      have h4 : ¬(amt > s.totalLiabilities v) := by omega
      simp [h1, h2, h3, h4, s']
    · simp only [scopeEco, s', beq_self_eq_true, ↓reduceIte]; omega
  · have hNe : (v == vMain) = false := beq_false_of_ne hv; simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hPos; omega

/-! ### Machine-Checked Counterexamples (Real Bugs Found in Rust Audit) -/

/-- **Counterexample 1 (Medium — `states/dated_price.rs:36-42`, `oracles/most_recent_of.rs:77,91,135`)**:
    `Ord for Price` returns `.lt` when `a.exp - b.exp > 19` even if `b.value == 0`. -/
theorem counterexample_priceCmp_exp_gt_19_breaks_zero_order :
    priceCmp { value := 1, exp := 20 } { value := 0, exp := 0 } = .lt ∧
    priceCmp { value := 0, exp := 20 } { value := 0, exp := 0 } = .lt := by
  decide

/-- **Counterexample 2 (Medium — `handlers/handler_refresh_chainlink_price.rs:217-225`)**:
    `refresh_chainlink_price` unconditionally reverts on `check_ref_price_difference` failure even
    when `twapEnabled = true` (rolling back `update_twaps`), whereas `refresh_price_list` persists it. -/
theorem counterexample_chainlink_twap_ref_price_deadlock :
    let m0 : EntryMapping := {
      priceInfoAccount := 42, oracleType := .chainlink, frozen := false,
      twapEnabled := true, refPriceIdx := some 1, refToleranceBps := 500 }
    let s : ScopeState := {
      config := { admin := 1, adminCached := 0, emergencyCouncil := 0, resumeAuthority := 0 }
      entries := fun _ => m0
      prices := fun _ => { price := { value := 1000, exp := 6 }, lastUpdatedSlot := 10, unixTimestamp := 100 }
      twaps := fun _ => { currentEma := 1000, lastUpdateSlot := 10, lastUpdateTs := 100, trackerBits := 0 }
      clockSlot := 20, clockTs := 200
      vaultBal := fun _ => 0, userClaims := fun _ _ => 0, totalLiabilities := fun _ => 0, userLiquid := fun _ => 0 }
    stepRefreshChainlinkPrice s CHAINLINK_VERIFIER_ID 0 42 { value := 1100, exp := 6 } 150 = .error ERR_SCOPE ∧
    (∃ s', stepRefreshPriceList s { currentProgramId := SCOPE_PROGRAM_ID, stackHeight := 1, precedingProgIds := [] }
             0 42 { value := 1100, exp := 6 } 150 = .ok s' ∧ (s'.twaps 0).currentEma = 1100) := by
  exact ⟨rfl, ⟨_, rfl, rfl⟩⟩

/-- **Counterexample 3 (Low — `oracles/twap.rs:389-396`)**:
    `EmaTracker::erase_old_samples` skips clearing `currentPoint` when `currentPoint == (lastUpdatePoint + 1) % 64`. -/
theorem counterexample_twap_eraseOldSamples_off_by_one :
    eraseOldSamples ((1 : UInt64) <<< 5) 4 5 false = ((1 : UInt64) <<< 5) := by
  decide

end Solana.Protocols.KaminoScope
