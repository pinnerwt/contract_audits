/-
  Solana/Protocols/SerumV3/Global.lean — Serum DEX v3 (`serum_dex v0.5.6`, `9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin`)
  Source: `/home/pgi/trading/audits/serum-dex/dex/src/` (`dex/Cargo.toml:47-55` omits `overflow-checks = true` in `[profile.release]`).
  Instantiates `Solana.Ecosystem.FirstPrinciples`:
    - [PROVED] Fee Math (`fees.rs:45-156`), Law I (`NoRiskFreeExtraction`), Law II (`GlobalVaultSolvency`), Law III (`VaultLiveness` for open accounts).
    - [COUNTEREXAMPLES] `SendTake` rebate freeze (`matching.rs:547,869`), `CloseOpenOrders` rebate freeze (`state.rs:2400-2416`), `DisableMarket` fee freeze (`state.rs:2348`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SerumV3
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
/-! ### 1. Fee Arithmetic (`fees.rs:29-156`) -/
def TWO64 : Nat := 18446744073709551616
theorem two64_pos : 0 < TWO64 := by unfold TWO64; omega
inductive FeeTier where | base | srm2 | srm3 | srm4 | srm5 | srm6 | msrm | stable deriving DecidableEq, Repr
@[inline] def takerTenthOfBps : FeeTier → Nat
  | .base => 40 | .srm2 => 39 | .srm3 => 38 | .srm4 => 36 | .srm5 => 34 | .srm6 => 32 | .msrm => 30 | .stable => 10
@[inline] def feeRateQ64 (tier : FeeTier) : Nat := (takerTenthOfBps tier * TWO64) / 100000
@[inline] def makerRebate (pcQty : Nat) : Nat := (1 * pcQty) / TWO64
@[inline] def ceilDiv (num den : Nat) : Nat := num / den + if num % den = 0 then 0 else 1
@[inline] def takerFee (tier : FeeTier) (pcQty : Nat) : Nat := ceilDiv (feeRateQ64 tier * pcQty) TWO64
@[inline] def removeTakerFee (tier : FeeTier) (pcQtyInclFee : Nat) : Nat := (pcQtyInclFee * TWO64) / (TWO64 + feeRateQ64 tier)
@[inline] def referrerRebate (fee : Nat) : Nat := fee / 5
theorem feeRateQ64_pos (tier : FeeTier) : 0 < feeRateQ64 tier := by
  unfold feeRateQ64 TWO64
  have hBps : 10 ≤ takerTenthOfBps tier := by cases tier <;> simp [takerTenthOfBps]
  exact Nat.div_pos (by omega : 100000 ≤ takerTenthOfBps tier * 18446744073709551616) (by omega)
theorem serum_maker_rebate_zero (pcQty : Nat) (hU64 : pcQty < TWO64) : makerRebate pcQty = 0 := by
  unfold makerRebate; rw [Nat.one_mul]; exact Nat.div_eq_of_lt hU64
private theorem ceilDiv_pos {num den : Nat} (hNum : 0 < num) : 0 < ceilDiv num den := by
  unfold ceilDiv; by_cases hRem : num % den = 0
  · simp only [hRem, ↓reduceIte, Nat.add_zero]; have hMod := Nat.div_add_mod num den
    apply Nat.pos_of_ne_zero; intro hZ; rw [hZ, Nat.mul_zero, hRem] at hMod; omega
  · simp only [hRem, ↓reduceIte]; exact Nat.add_pos_right _ (by decide)
theorem serum_taker_fee_pos (tier : FeeTier) (pcQty : Nat) (hPos : 0 < pcQty) : 0 < takerFee tier pcQty :=
  ceilDiv_pos (Nat.mul_pos (feeRateQ64_pos tier) hPos)
theorem serum_net_fee_positive (tier : FeeTier) (pcQty : Nat) (hPos : 0 < pcQty) (hU64 : pcQty < TWO64) :
    makerRebate pcQty + referrerRebate (takerFee tier pcQty) < takerFee tier pcQty := by
  rw [serum_maker_rebate_zero pcQty hU64, Nat.zero_add]; unfold referrerRebate
  have hFeePos := serum_taker_fee_pos tier pcQty hPos; omega
private theorem remove_fee_sound_gen (rate d total : Nat) (hD : 0 < d) :
    let q := (total * d) / (d + rate); q + ceilDiv (rate * q) d ≤ total := by
  intro q
  have hMulLe : q * (d + rate) ≤ total * d := Nat.div_mul_le_self (total * d) (d + rate)
  have hQLe : q ≤ total := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) hMulLe) hD
  have hProdLe : rate * q ≤ (total - q) * d := by
    have hDist : q * d + q * rate ≤ total * d := by simpa [Nat.mul_add] using hMulLe
    rw [Nat.sub_mul, Nat.mul_comm rate q]; omega
  unfold ceilDiv; have hDivMod := Nat.div_add_mod (rate * q) d
  by_cases hRem : (rate * q) % d = 0
  · simp only [hRem, ↓reduceIte, Nat.add_zero]
    have hDivLe : (rate * q) / d ≤ total - q :=
      (Nat.div_le_iff_le_mul_add_pred hD).mpr (Nat.le_trans (by simpa [Nat.mul_comm] using hProdLe) (Nat.le_add_right _ _))
    omega
  · simp only [hRem, ↓reduceIte]; have hModPos : 0 < (rate * q) % d := Nat.pos_of_ne_zero hRem
    have hStrict : (rate * q) / d * d < (total - q) * d := by
      have : (rate * q) / d * d + (rate * q) % d = rate * q := by simpa [Nat.mul_comm] using hDivMod
      omega
    have hDivLt : (rate * q) / d < total - q := Nat.lt_of_mul_lt_mul_right hStrict; omega
theorem serum_remove_taker_fee_sound (tier : FeeTier) (pcQtyInclFee : Nat) :
    let q := removeTakerFee tier pcQtyInclFee; q + takerFee tier q ≤ pcQtyInclFee :=
  remove_fee_sound_gen (feeRateQ64 tier) TWO64 pcQtyInclFee two64_pos
/-! ### 2. SPL-Token-Only Gate (`state.rs:1464-1487`) & World State -/
@[inline] def isSerumAllowedMint (m : Mint) : Bool := match m.programKind with | .splToken => true | .token2022 => false
theorem serum_allowed_mint_is_safe (m : Mint) (h : isSerumAllowedMint m = true) : isSafeMint m := by
  unfold isSerumAllowedMint at h; cases hk : m.programKind with | splToken => exact Or.inl hk | token2022 => simp [hk] at h
structure OpenOrdersState where
  isOpen : Bool
  coinFree : Nat
  coinTotal : Nat
  pcFree : Nat
  pcTotal : Nat
  refRebates : Nat
  openSlots : Nat
  deriving Repr
structure SerumWorld where
  coinMint : Mint
  pcMint : Mint
  coinVaultPk : Pubkey
  pcVaultPk : Pubkey
  disabled : Bool
  coinVaultBal : Nat
  pcVaultBal : Nat
  coinDepositsTotal : Nat
  pcDepositsTotal : Nat
  pcFeesAccrued : Nat
  referrerRebatesAccrued : Nat
  att : OpenOrdersState
  oth : OpenOrdersState
  pendOthCoinCr : Nat
  pendOthCoinDb : Nat
  pendOthPcCr : Nat
  pendOthPcDb : Nat
  pendAttRef : Nat
  pendOthRef : Nat
  attWalletCoin : Nat
  attWalletPc : Nat
  oracleCoinPrice : Nat
  oraclePcPrice : Nat
  deriving Repr
@[inline] def totalCoinLiabilities (w : SerumWorld) : Nat := w.coinDepositsTotal
@[inline] def totalPcLiabilities (w : SerumWorld) : Nat := w.pcDepositsTotal + w.pcFeesAccrued + w.referrerRebatesAccrued
@[inline] def claimableRefRebates (w : SerumWorld) : Nat :=
  (if w.att.isOpen then w.att.refRebates else 0) + (if w.oth.isOpen then w.oth.refRebates else 0) + w.pendAttRef + w.pendOthRef
@[inline] def strandedRefRebates (w : SerumWorld) : Nat := w.referrerRebatesAccrued - claimableRefRebates w
@[inline] def attackerNetValue (w : SerumWorld) : Nat :=
  (w.attWalletCoin + w.att.coinTotal) * w.oracleCoinPrice +
  (w.attWalletPc + w.att.pcTotal + (if w.att.isOpen then w.att.refRebates else 0) + w.pendAttRef) * w.oraclePcPrice
structure SerumInv (w : SerumWorld) : Prop where
  coinMintSpl    : isSerumAllowedMint w.coinMint = true
  pcMintSpl      : isSerumAllowedMint w.pcMint = true
  distinctVaults : w.coinVaultPk ≠ w.pcVaultPk
  attCoinLe      : w.att.coinFree ≤ w.att.coinTotal
  attPcLe        : w.att.pcFree ≤ w.att.pcTotal
  othCoinLe      : w.oth.coinFree ≤ w.oth.coinTotal
  othPcLe        : w.oth.pcFree ≤ w.oth.pcTotal
  othCoinPendLe  : w.pendOthCoinDb ≤ w.oth.coinTotal - w.oth.coinFree
  othPcPendLe    : w.pendOthPcDb ≤ w.oth.pcTotal - w.oth.pcFree
  coinAcctExact  : w.coinDepositsTotal + w.pendOthCoinDb = w.att.coinTotal + w.oth.coinTotal + w.pendOthCoinCr
  pcAcctExact    : w.pcDepositsTotal + w.pendOthPcDb = w.att.pcTotal + w.oth.pcTotal + w.pendOthPcCr
  refRebateBound : claimableRefRebates w ≤ w.referrerRebatesAccrued
  coinVaultSolv  : totalCoinLiabilities w ≤ w.coinVaultBal
  pcVaultSolv    : totalPcLiabilities w ≤ w.pcVaultBal
/-! ### 3. Instruction Transitions (`state.rs` & `matching.rs`) -/
inductive SerumAction where
  | newOrderV3 (isBid : Bool) (depositAmt coinQty pcQty : Nat) (tier : FeeTier) | cancelOrderV2 (isBid : Bool) (unlockAmt : Nat)
  | consumeEvents | settleFunds (forAttacker : Bool) (hasReferrer : Bool) | closeOpenOrders (forAttacker : Bool)
  | sendTake (isBid : Bool) (coinQty pcQty : Nat) (tier : FeeTier) | sweepFees | disableMarket deriving Repr
def stepNewOrderV3 (w : SerumWorld) (isBid : Bool) (d c p : Nat) (t : FeeTier) : RuntimeResult SerumWorld :=
  if w.disabled then .error (.ProgramError 52) else if !w.att.isOpen then .error (.ProgramError 45)
  else if p ≥ TWO64 then .error (.ProgramError 1) else
    let fee := takerFee t p; let refReb := referrerRebate fee; let netFee := fee - refReb
    if isBid then
      if d > w.attWalletPc then .error (.ProgramError 34) else if p + fee > w.att.pcFree + d then .error (.ProgramError 34)
      else if c > (w.oth.coinTotal - w.oth.coinFree) - w.pendOthCoinDb then .error (.ProgramError 1)
      else if c * w.oracleCoinPrice > p * w.oraclePcPrice then .error (.ProgramError 1)
      else .ok { w with
        pcVaultBal := w.pcVaultBal + d, pcDepositsTotal := w.pcDepositsTotal + d - fee, pcFeesAccrued := w.pcFeesAccrued + netFee,
        referrerRebatesAccrued := w.referrerRebatesAccrued + refReb, attWalletPc := w.attWalletPc - d,
        att := { w.att with coinFree := w.att.coinFree + c, coinTotal := w.att.coinTotal + c, pcFree := w.att.pcFree + d - (p + fee), pcTotal := w.att.pcTotal + d - (p + fee) },
        pendOthCoinDb := w.pendOthCoinDb + c, pendOthPcCr := w.pendOthPcCr + p, pendAttRef := w.pendAttRef + refReb }
    else
      if d > w.attWalletCoin then .error (.ProgramError 34) else if c > w.att.coinFree + d then .error (.ProgramError 34)
      else if fee > p then .error (.ProgramError 1) else if p > (w.oth.pcTotal - w.oth.pcFree) - w.pendOthPcDb then .error (.ProgramError 1)
      else if p * w.oraclePcPrice > c * w.oracleCoinPrice then .error (.ProgramError 1)
      else .ok { w with
        coinVaultBal := w.coinVaultBal + d, coinDepositsTotal := w.coinDepositsTotal + d, pcDepositsTotal := w.pcDepositsTotal - fee,
        pcFeesAccrued := w.pcFeesAccrued + netFee, referrerRebatesAccrued := w.referrerRebatesAccrued + refReb, attWalletCoin := w.attWalletCoin - d,
        att := { w.att with coinFree := w.att.coinFree + d - c, coinTotal := w.att.coinTotal + d - c, pcFree := w.att.pcFree + (p - fee), pcTotal := w.att.pcTotal + (p - fee) },
        pendOthCoinCr := w.pendOthCoinCr + c, pendOthPcDb := w.pendOthPcDb + p, pendAttRef := w.pendAttRef + refReb }
def stepCancelOrderV2 (w : SerumWorld) (isBid : Bool) (u : Nat) : RuntimeResult SerumWorld :=
  if !w.att.isOpen then .error (.ProgramError 45)
  else if isBid then if w.att.pcFree + u > w.att.pcTotal then .error (.ProgramError 1) else .ok { w with att := { w.att with pcFree := w.att.pcFree + u } }
  else if w.att.coinFree + u > w.att.coinTotal then .error (.ProgramError 1) else .ok { w with att := { w.att with coinFree := w.att.coinFree + u } }
def stepConsumeEvents (w : SerumWorld) : RuntimeResult SerumWorld :=
  if !w.oth.isOpen then .error (.ProgramError 45) else if w.pendAttRef > 0 && !w.att.isOpen then .error (.ProgramError 45)
  else .ok { w with
    att := { w.att with refRebates := w.att.refRebates + w.pendAttRef },
    oth := { w.oth with coinTotal := w.oth.coinTotal - w.pendOthCoinDb + w.pendOthCoinCr, coinFree := w.oth.coinFree + w.pendOthCoinCr, pcTotal := w.oth.pcTotal - w.pendOthPcDb + w.pendOthPcCr, pcFree := w.oth.pcFree + w.pendOthPcCr, refRebates := w.oth.refRebates + w.pendOthRef },
    pendOthCoinCr := 0, pendOthCoinDb := 0, pendOthPcCr := 0, pendOthPcDb := 0, pendAttRef := 0, pendOthRef := 0 }
def stepSettleFunds (w : SerumWorld) (forAtt hasRef : Bool) : RuntimeResult SerumWorld :=
  let oo := if forAtt then w.att else w.oth
  if !oo.isOpen then .error (.ProgramError 45) else if oo.coinFree > w.coinVaultBal || oo.pcFree + oo.refRebates > w.pcVaultBal then .error (.ProgramError 34)
  else
    let oo' := { oo with coinFree := 0, coinTotal := oo.coinTotal - oo.coinFree, pcFree := 0, pcTotal := oo.pcTotal - oo.pcFree, refRebates := 0 }
    let refOut := if hasRef then oo.refRebates else 0; let refFee := if hasRef then 0 else oo.refRebates
    .ok { w with
      coinVaultBal := w.coinVaultBal - oo.coinFree, pcVaultBal := w.pcVaultBal - oo.pcFree - refOut, coinDepositsTotal := w.coinDepositsTotal - oo.coinFree,
      pcDepositsTotal := w.pcDepositsTotal - oo.pcFree, pcFeesAccrued := w.pcFeesAccrued + refFee, referrerRebatesAccrued := w.referrerRebatesAccrued - oo.refRebates,
      attWalletCoin := w.attWalletCoin + (if forAtt then oo.coinFree else 0), attWalletPc := w.attWalletPc + (if forAtt then oo.pcFree + refOut else 0),
      att := if forAtt then oo' else w.att, oth := if forAtt then w.oth else oo' }
def stepCloseOpenOrders (w : SerumWorld) (forAtt : Bool) : RuntimeResult SerumWorld :=
  let oo := if forAtt then w.att else w.oth
  if !oo.isOpen then .error (.ProgramError 45) else if oo.openSlots != 0 || oo.coinTotal != 0 || oo.pcTotal != 0 then .error (.ProgramError 42)
  else let oo' := { oo with isOpen := false }; .ok { w with att := if forAtt then oo' else w.att, oth := if forAtt then w.oth else oo' }
def stepSendTake (w : SerumWorld) (isBid : Bool) (c p : Nat) (t : FeeTier) : RuntimeResult SerumWorld :=
  if w.disabled then .error (.ProgramError 52) else if p ≥ TWO64 then .error (.ProgramError 1) else
    let fee := takerFee t p; let refReb := referrerRebate fee; let netFee := fee - refReb
    if isBid then
      if p + fee > w.attWalletPc then .error (.ProgramError 34) else if c > (w.oth.coinTotal - w.oth.coinFree) - w.pendOthCoinDb then .error (.ProgramError 1)
      else if c > w.coinDepositsTotal || c > w.coinVaultBal then .error (.ProgramError 34) else if c * w.oracleCoinPrice > p * w.oraclePcPrice then .error (.ProgramError 1)
      else .ok { w with
        coinVaultBal := w.coinVaultBal - c, pcVaultBal := w.pcVaultBal + (p + fee), coinDepositsTotal := w.coinDepositsTotal - c,
        pcDepositsTotal := w.pcDepositsTotal + p, pcFeesAccrued := w.pcFeesAccrued + netFee, referrerRebatesAccrued := w.referrerRebatesAccrued + refReb,
        attWalletCoin := w.attWalletCoin + c, attWalletPc := w.attWalletPc - (p + fee), pendOthCoinDb := w.pendOthCoinDb + c, pendOthPcCr := w.pendOthPcCr + p }
    else
      if c > w.attWalletCoin then .error (.ProgramError 34) else if fee > p then .error (.ProgramError 1)
      else if p > (w.oth.pcTotal - w.oth.pcFree) - w.pendOthPcDb then .error (.ProgramError 1) else if p - fee > w.pcVaultBal then .error (.ProgramError 34)
      else if p * w.oraclePcPrice > c * w.oracleCoinPrice then .error (.ProgramError 1)
      else .ok { w with
        coinVaultBal := w.coinVaultBal + c, pcVaultBal := w.pcVaultBal - (p - fee), coinDepositsTotal := w.coinDepositsTotal + c,
        pcDepositsTotal := w.pcDepositsTotal - p, pcFeesAccrued := w.pcFeesAccrued + netFee, referrerRebatesAccrued := w.referrerRebatesAccrued + refReb,
        attWalletCoin := w.attWalletCoin - c, attWalletPc := w.attWalletPc + (p - fee), pendOthCoinCr := w.pendOthCoinCr + c, pendOthPcDb := w.pendOthPcDb + p }
def stepSweepFees (w : SerumWorld) : RuntimeResult SerumWorld :=
  if w.disabled then .error (.ProgramError 0) else if w.pcFeesAccrued > w.pcVaultBal then .error (.ProgramError 34)
  else .ok { w with pcVaultBal := w.pcVaultBal - w.pcFeesAccrued, pcFeesAccrued := 0 }
def stepDisableMarket (w : SerumWorld) : RuntimeResult SerumWorld := if w.disabled then .error (.ProgramError 0) else .ok { w with disabled := true }
def serumStep (w : SerumWorld) : SerumAction → RuntimeResult SerumWorld
  | .newOrderV3 isBid d c p t => stepNewOrderV3 w isBid d c p t | .cancelOrderV2 isBid u => stepCancelOrderV2 w isBid u
  | .consumeEvents => stepConsumeEvents w | .settleFunds forAtt hRef => stepSettleFunds w forAtt hRef
  | .closeOpenOrders forAtt => stepCloseOpenOrders w forAtt | .sendTake isBid c p t => stepSendTake w isBid c p t
  | .sweepFees => stepSweepFees w | .disableMarket => stepDisableMarket w
def isPermissionlessSerum : SerumAction → Prop | .sweepFees => False | .disableMarket => False | _ => True
/-! ### 4. Inductive Invariant Preservation & Universal Laws I, II, III -/
private theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {x : α}
    (h : (if c then .error e else t) = .ok x) : ¬ c ∧ t = .ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem serumStep_preserves_inv {w w' : SerumWorld} {a : SerumAction}
    (hInv : SerumInv w) (hOk : serumStep w a = .ok w') : SerumInv w' := by
  cases a with
  | newOrderV3 isBid d c p t =>
    unfold serumStep stepNewOrderV3 at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have hRefLe : referrerRebate (takerFee t p) ≤ takerFee t p := by unfold referrerRebate; omega
    cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hD, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hFee, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hOthP, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      exact { hInv with
        attCoinLe := by dsimp only; have := hInv.attCoinLe; omega, attPcLe := by dsimp only; have := hInv.attPcLe; omega,
        othPcPendLe := by dsimp only; have := hInv.othPcPendLe; omega, coinAcctExact := by dsimp only; have := hInv.coinAcctExact; have := hInv.attCoinLe; omega,
        pcAcctExact := by dsimp only; have := hInv.pcAcctExact; have := hInv.othPcLe; have := hInv.othPcPendLe; omega,
        refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; omega,
        coinVaultSolv := by have hS := hInv.coinVaultSolv; unfold totalCoinLiabilities at *; dsimp only; omega,
        pcVaultSolv := by have hS := hInv.pcVaultSolv; unfold totalPcLiabilities at *; dsimp only; have := hInv.pcAcctExact; have := hInv.othPcLe; have := hInv.othPcPendLe; omega }
    · obtain ⟨hD, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPc, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hOthC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      exact { hInv with
        attCoinLe := by dsimp only; have := hInv.attCoinLe; omega, attPcLe := by dsimp only; have := hInv.attPcLe; omega,
        othCoinPendLe := by dsimp only; have := hInv.othCoinPendLe; omega, coinAcctExact := by dsimp only; have := hInv.coinAcctExact; omega,
        pcAcctExact := by dsimp only; have := hInv.pcAcctExact; have := hInv.attPcLe; have := hInv.othPcLe; have := hInv.othPcPendLe; omega,
        refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; omega,
        pcVaultSolv := by have hS := hInv.pcVaultSolv; unfold totalPcLiabilities at *; dsimp only; have := hInv.pcAcctExact; have := hInv.attPcLe; have := hInv.othPcLe; have := hInv.othPcPendLe; omega }
  | cancelOrderV2 isBid u =>
    unfold serumStep stepCancelOrderV2 at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk <;> (obtain ⟨hU, hOk⟩ := ite_err_eq_ok hOk; cases hOk)
    · exact { hInv with attCoinLe := by dsimp only; omega }
    · exact { hInv with attPcLe := by dsimp only; omega }
  | consumeEvents =>
    unfold serumStep stepConsumeEvents at hOk; obtain ⟨hOthOpen, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hAttPend, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    have hOthT : w.oth.isOpen = true := by cases h : w.oth.isOpen <;> simp_all
    exact { hInv with
      othCoinLe := by dsimp only; have := hInv.othCoinLe; have := hInv.othCoinPendLe; omega,
      othPcLe := by dsimp only; have := hInv.othPcLe; have := hInv.othPcPendLe; omega, othCoinPendLe := Nat.zero_le _, othPcPendLe := Nat.zero_le _,
      coinAcctExact := by dsimp only; have := hInv.coinAcctExact; have := hInv.othCoinPendLe; have := hInv.othCoinLe; omega,
      pcAcctExact := by dsimp only; have := hInv.pcAcctExact; have := hInv.othPcPendLe; have := hInv.othPcLe; omega,
      refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; cases ha : w.att.isOpen <;> simp_all <;> omega }
  | settleFunds forAtt hasRef =>
    unfold serumStep stepSettleFunds at hOk
    cases forAtt <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hOthOpen, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      have hOthT : w.oth.isOpen = true := by cases h : w.oth.isOpen <;> simp_all
      have hBal' : w.oth.coinFree ≤ w.coinVaultBal ∧ w.oth.pcFree + w.oth.refRebates ≤ w.pcVaultBal := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hBal; omega
      exact { hInv with
        othCoinLe := Nat.zero_le _, othPcLe := Nat.zero_le _, othCoinPendLe := by dsimp only; have := hInv.othCoinPendLe; omega,
        othPcPendLe := by dsimp only; have := hInv.othPcPendLe; omega, coinAcctExact := by dsimp only; have := hInv.coinAcctExact; have := hInv.othCoinLe; have := hInv.othCoinPendLe; omega,
        pcAcctExact := by dsimp only; have := hInv.pcAcctExact; have := hInv.othPcLe; have := hInv.othPcPendLe; omega,
        refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; simp [hOthT] at hB ⊢; omega,
        coinVaultSolv := by have hS := hInv.coinVaultSolv; unfold totalCoinLiabilities at *; dsimp only; omega,
        pcVaultSolv := by have hS := hInv.pcVaultSolv; have hB := hInv.refRebateBound; unfold totalPcLiabilities claimableRefRebates at *; dsimp only; simp [hOthT] at hB; have := hInv.pcAcctExact; have := hInv.othPcLe; have := hInv.othPcPendLe; cases hasRef <;> simp <;> omega }
    · obtain ⟨hAttOpen, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      have hAttT : w.att.isOpen = true := by cases h : w.att.isOpen <;> simp_all
      have hBal' : w.att.coinFree ≤ w.coinVaultBal ∧ w.att.pcFree + w.att.refRebates ≤ w.pcVaultBal := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hBal; omega
      exact { hInv with
        attCoinLe := Nat.zero_le _, attPcLe := Nat.zero_le _,
        coinAcctExact := by dsimp only; have := hInv.coinAcctExact; have := hInv.attCoinLe; have := hInv.othCoinLe; have := hInv.othCoinPendLe; omega,
        pcAcctExact := by dsimp only; have := hInv.pcAcctExact; have := hInv.attPcLe; have := hInv.othPcLe; have := hInv.othPcPendLe; omega,
        refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; simp [hAttT] at hB ⊢; omega,
        coinVaultSolv := by have hS := hInv.coinVaultSolv; unfold totalCoinLiabilities at *; dsimp only; omega,
        pcVaultSolv := by have hS := hInv.pcVaultSolv; have hB := hInv.refRebateBound; unfold totalPcLiabilities claimableRefRebates at *; dsimp only; simp [hAttT] at hB; have := hInv.pcAcctExact; have := hInv.attPcLe; have := hInv.othPcLe; have := hInv.othPcPendLe; cases hasRef <;> simp <;> omega }
  | closeOpenOrders forAtt =>
    unfold serumStep stepCloseOpenOrders at hOk
    cases forAtt <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk <;> (obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk)
    · exact { hInv with refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; cases ho : w.oth.isOpen <;> simp_all <;> omega }
    · exact { hInv with refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; cases ha : w.att.isOpen <;> simp_all <;> omega }
  | sendTake isBid c p t =>
    unfold serumStep stepSendTake at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have hRefLe : referrerRebate (takerFee t p) ≤ takerFee t p := by unfold referrerRebate; omega
    cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hFee, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hOthP, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      exact { hInv with
        othPcPendLe := by dsimp only; have := hInv.othPcPendLe; omega, coinAcctExact := by dsimp only; have := hInv.coinAcctExact; omega,
        pcAcctExact := by dsimp only; have := hInv.pcAcctExact; have := hInv.othPcLe; have := hInv.othPcPendLe; omega,
        refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; omega,
        coinVaultSolv := by have hS := hInv.coinVaultSolv; unfold totalCoinLiabilities at *; dsimp only; omega,
        pcVaultSolv := by have hS := hInv.pcVaultSolv; unfold totalPcLiabilities at *; dsimp only; have := hInv.pcAcctExact; have := hInv.othPcLe; have := hInv.othPcPendLe; omega }
    · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hOthC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      have hBal' : c ≤ w.coinDepositsTotal ∧ c ≤ w.coinVaultBal := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hBal; omega
      exact { hInv with
        othCoinPendLe := by dsimp only; have := hInv.othCoinPendLe; omega, coinAcctExact := by dsimp only; have := hInv.coinAcctExact; omega,
        pcAcctExact := by dsimp only; have := hInv.pcAcctExact; omega, refRebateBound := by have hB := hInv.refRebateBound; unfold claimableRefRebates at *; dsimp only; omega,
        coinVaultSolv := by have hS := hInv.coinVaultSolv; unfold totalCoinLiabilities at *; dsimp only; omega,
        pcVaultSolv := by have hS := hInv.pcVaultSolv; unfold totalPcLiabilities at *; dsimp only; omega }
  | sweepFees =>
    unfold serumStep stepSweepFees at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    exact { hInv with pcVaultSolv := by have hS := hInv.pcVaultSolv; unfold totalPcLiabilities at *; dsimp only; omega }
  | disableMarket =>
    unfold serumStep stepDisableMarket at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk; exact { hInv with }
theorem serumStep_no_attacker_gain {w w' : SerumWorld} {a : SerumAction}
    (hInv : SerumInv w) (hPerm : isPermissionlessSerum a) (hOk : serumStep w a = .ok w') :
    attackerNetValue w' ≤ attackerNetValue w := by
  cases a with
  | sweepFees => cases hPerm | disableMarket => cases hPerm
  | cancelOrderV2 isBid u =>
    unfold serumStep stepCancelOrderV2 at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk <;> (obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk; exact Nat.le_refl _)
  | consumeEvents =>
    unfold serumStep stepConsumeEvents at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hAtt, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    unfold attackerNetValue; dsimp only; cases ha : w.att.isOpen
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, decide_eq_true_eq] at hAtt ⊢
      have h0 : w.pendAttRef = 0 := by omega
      rw [h0]; exact Nat.le_refl _
    · simp only [↓reduceIte]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  | closeOpenOrders forAtt =>
    unfold serumStep stepCloseOpenOrders at hOk
    cases forAtt <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk <;> (obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk)
    · exact Nat.le_refl _
    · unfold attackerNetValue; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by cases w.att.isOpen <;> simp <;> omega)) _
  | settleFunds forAtt hasRef =>
    unfold serumStep stepSettleFunds at hOk
    cases forAtt <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk; exact Nat.le_refl _
    · obtain ⟨hAtt, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      have hAttT : w.att.isOpen = true := by cases h : w.att.isOpen <;> simp_all
      unfold attackerNetValue; dsimp only; simp [hAttT]; have hC := hInv.attCoinLe; have hP := hInv.attPcLe
      cases hasRef <;> simp
      · have h1 : w.attWalletCoin + w.att.coinFree + (w.att.coinTotal - w.att.coinFree) = w.attWalletCoin + w.att.coinTotal := by omega
        rw [h1]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      · have h1 : w.attWalletCoin + w.att.coinFree + (w.att.coinTotal - w.att.coinFree) = w.attWalletCoin + w.att.coinTotal := by omega
        have h2 : w.attWalletPc + (w.att.pcFree + w.att.refRebates) + (w.att.pcTotal - w.att.pcFree) + w.pendAttRef = w.attWalletPc + w.att.pcTotal + w.att.refRebates + w.pendAttRef := by omega
        rw [h1, h2]; exact Nat.le_refl _
  | newOrderV3 isBid d c p t =>
    unfold serumStep stepNewOrderV3 at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have hRefLe : referrerRebate (takerFee t p) ≤ takerFee t p := by unfold referrerRebate; omega
    cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hD, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hFee, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPx, hOk⟩ := ite_err_eq_ok hOk; cases hOk; unfold attackerNetValue; dsimp only
      have h1 : (w.attWalletCoin - d + (w.att.coinTotal + d - c)) * w.oracleCoinPrice + c * w.oracleCoinPrice = (w.attWalletCoin + w.att.coinTotal) * w.oracleCoinPrice := by rw [← Nat.add_mul]; congr 1; have := hInv.attCoinLe; omega
      have h2 : (w.attWalletPc + (w.att.pcTotal + (p - takerFee t p)) + (if w.att.isOpen then w.att.refRebates else 0) + (w.pendAttRef + referrerRebate (takerFee t p))) * w.oraclePcPrice ≤ (w.attWalletPc + w.att.pcTotal + (if w.att.isOpen then w.att.refRebates else 0) + w.pendAttRef) * w.oraclePcPrice + p * w.oraclePcPrice := by rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega
    · obtain ⟨hD, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPc, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPx, hOk⟩ := ite_err_eq_ok hOk; cases hOk; unfold attackerNetValue; dsimp only
      have h1 : (w.attWalletCoin + (w.att.coinTotal + c)) * w.oracleCoinPrice = (w.attWalletCoin + w.att.coinTotal) * w.oracleCoinPrice + c * w.oracleCoinPrice := by rw [← Nat.add_mul]; congr 1; omega
      have h2 : (w.attWalletPc - d + (w.att.pcTotal + d - (p + takerFee t p)) + (if w.att.isOpen then w.att.refRebates else 0) + (w.pendAttRef + referrerRebate (takerFee t p))) * w.oraclePcPrice + p * w.oraclePcPrice ≤ (w.attWalletPc + w.att.pcTotal + (if w.att.isOpen then w.att.refRebates else 0) + w.pendAttRef) * w.oraclePcPrice := by rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; have := hInv.attPcLe; omega
      omega
  | sendTake isBid c p t =>
    unfold serumStep stepSendTake at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hFee, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPx, hOk⟩ := ite_err_eq_ok hOk; cases hOk; unfold attackerNetValue; dsimp only
      have h1 : (w.attWalletCoin - c + w.att.coinTotal) * w.oracleCoinPrice + c * w.oracleCoinPrice = (w.attWalletCoin + w.att.coinTotal) * w.oracleCoinPrice := by rw [← Nat.add_mul]; congr 1; omega
      have h2 : (w.attWalletPc + (p - takerFee t p) + w.att.pcTotal + (if w.att.isOpen then w.att.refRebates else 0) + w.pendAttRef) * w.oraclePcPrice ≤ (w.attWalletPc + w.att.pcTotal + (if w.att.isOpen then w.att.refRebates else 0) + w.pendAttRef) * w.oraclePcPrice + p * w.oraclePcPrice := by rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega
    · obtain ⟨hP, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hPx, hOk⟩ := ite_err_eq_ok hOk; cases hOk; unfold attackerNetValue; dsimp only
      have h1 : (w.attWalletCoin + c + w.att.coinTotal) * w.oracleCoinPrice = (w.attWalletCoin + w.att.coinTotal) * w.oracleCoinPrice + c * w.oracleCoinPrice := by rw [← Nat.add_mul]; congr 1; omega
      have h2 : (w.attWalletPc - (p + takerFee t p) + w.att.pcTotal + (if w.att.isOpen then w.att.refRebates else 0) + w.pendAttRef) * w.oraclePcPrice + p * w.oraclePcPrice ≤ (w.attWalletPc + w.att.pcTotal + (if w.att.isOpen then w.att.refRebates else 0) + w.pendAttRef) * w.oraclePcPrice := by rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega
def serumEcosystem (attacker : Pubkey) : DeFiEcosystem SerumWorld SerumAction where
  sys := { init := SerumInv, step := serumStep }; isPermissionless := isPermissionlessSerum
  netValue := fun u w => if u = attacker then attackerNetValue w else 0
  vaultBal := fun w v => if v = w.coinVaultPk then w.coinVaultBal else if v = w.pcVaultPk then w.pcVaultBal else 0
  vaultLiabilities := fun w v => if v = w.coinVaultPk then totalCoinLiabilities w else if v = w.pcVaultPk then totalPcLiabilities w else 0
  maturedClaim := fun u v w => if u = attacker && w.att.isOpen then (if v = w.coinVaultPk then w.att.coinFree else if v = w.pcVaultPk then w.att.pcFree else 0) else 0
  receivedValue := fun u w w' => if u = attacker then (w'.attWalletCoin - w.attWalletCoin) + (w'.attWalletPc - w.attWalletPc) else 0
theorem serum_law1_no_risk_free_extraction (attacker : Pubkey) : NoRiskFreeExtraction (serumEcosystem attacker) attacker := by
  apply noRiskFreeExtraction_of_step (serumEcosystem attacker) SerumInv attacker
  · exact inductive_invariant (serumEcosystem attacker).sys SerumInv (fun _ h => h) (fun _ _ _ => serumStep_preserves_inv)
  · exact fun _ _ _ => serumStep_preserves_inv
  · intro s a s' hInv hPerm hOk; simp only [serumEcosystem, ↓reduceIte]; exact serumStep_no_attacker_gain hInv hPerm hOk
theorem serum_law2_global_vault_solvency (attacker : Pubkey) : GlobalVaultSolvency (serumEcosystem attacker) := by
  apply globalVaultSolvency_of_inv (serumEcosystem attacker) SerumInv (fun _ h => h) (fun _ _ _ => serumStep_preserves_inv)
  intro w v hInv; simp only [serumEcosystem]; split; · exact hInv.coinVaultSolv
  · split; · exact hInv.pcVaultSolv
    · exact Nat.le_refl 0
theorem serum_law3_user_vault_liveness (attacker : Pubkey) : VaultLiveness (serumEcosystem attacker) (fun _ => True) := by
  apply vaultLiveness_of_inv (serumEcosystem attacker) SerumInv (fun _ => True) (fun _ h => h) (fun _ _ _ => serumStep_preserves_inv)
  intro w u v hInv _ hClaim; simp only [serumEcosystem] at hClaim ⊢
  by_cases hU : u = attacker
  · subst hU; simp only [↓reduceIte] at hClaim ⊢
    by_cases hOpen : w.att.isOpen = true
    · simp only [hOpen, decide_true, Bool.and_true, ↓reduceIte] at hClaim ⊢
      let oo' := { w.att with coinFree := 0, coinTotal := w.att.coinTotal - w.att.coinFree, pcFree := 0, pcTotal := w.att.pcTotal - w.att.pcFree, refRebates := 0 }
      let w' := { w with
        coinVaultBal := w.coinVaultBal - w.att.coinFree, pcVaultBal := w.pcVaultBal - w.att.pcFree - w.att.refRebates,
        coinDepositsTotal := w.coinDepositsTotal - w.att.coinFree, pcDepositsTotal := w.pcDepositsTotal - w.att.pcFree,
        referrerRebatesAccrued := w.referrerRebatesAccrued - w.att.refRebates, attWalletCoin := w.attWalletCoin + w.att.coinFree,
        attWalletPc := w.attWalletPc + (w.att.pcFree + w.att.refRebates), att := oo' }
      refine ⟨.settleFunds true true, w', trivial, ?_, ?_⟩
      · unfold serumStep stepSettleFunds
        have hCoinLe : w.att.coinFree ≤ w.coinVaultBal := by have := hInv.coinVaultSolv; unfold totalCoinLiabilities at this; have := hInv.coinAcctExact; have := hInv.attCoinLe; have := hInv.othCoinPendLe; have := hInv.othCoinLe; omega
        have hPcLe : w.att.pcFree + w.att.refRebates ≤ w.pcVaultBal := by have := hInv.pcVaultSolv; unfold totalPcLiabilities at this; have hB := hInv.refRebateBound; unfold claimableRefRebates at hB; simp [hOpen] at hB; have := hInv.pcAcctExact; have := hInv.attPcLe; have := hInv.othPcPendLe; have := hInv.othPcLe; omega
        have hNotGt : ¬ (w.att.coinFree > w.coinVaultBal || w.att.pcFree + w.att.refRebates > w.pcVaultBal) := by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        simp [w', oo', hOpen, hNotGt]
      · dsimp only [w']; split <;> (try split) <;> omega
    · simp [hOpen] at hClaim
  · simp [hU] at hClaim
/-! ### 5. Machine-Checked Counterexamples (Law III Violations — Permanent Fund Freeze) -/
def baseSplMint : Mint := { programKind := .splToken, mintAuthority := none, freezeAuthority := none, supply := 1000, decimals := 6, isInitialized := true }
def sampleWorld (attRef pcFees : Nat) : SerumWorld :=
  { coinMint := baseSplMint, pcMint := baseSplMint, coinVaultPk := 10, pcVaultPk := 20, disabled := false, coinVaultBal := 1000, pcVaultBal := 10000 + attRef + pcFees,
    coinDepositsTotal := 1000, pcDepositsTotal := 10000, pcFeesAccrued := pcFees, referrerRebatesAccrued := attRef,
    att := { isOpen := true, coinFree := 0, coinTotal := 0, pcFree := 0, pcTotal := 0, refRebates := attRef, openSlots := 0 },
    oth := { isOpen := true, coinFree := 0, coinTotal := 1000, pcFree := 0, pcTotal := 10000, refRebates := 0, openSlots := 1 },
    pendOthCoinCr := 0, pendOthCoinDb := 0, pendOthPcCr := 0, pendOthPcDb := 0, pendAttRef := 0, pendOthRef := 0,
    attWalletCoin := 1000, attWalletPc := 100000, oracleCoinPrice := 10, oraclePcPrice := 1 }
theorem sampleWorld_inv (attRef pcFees : Nat) : SerumInv (sampleWorld attRef pcFees) :=
  { coinMintSpl := rfl, pcMintSpl := rfl, distinctVaults := by simp [sampleWorld], attCoinLe := Nat.le_refl _, attPcLe := Nat.le_refl _, othCoinLe := Nat.zero_le _, othPcLe := Nat.zero_le _,
    othCoinPendLe := Nat.zero_le _, othPcPendLe := Nat.zero_le _, coinAcctExact := by simp [sampleWorld], pcAcctExact := by simp [sampleWorld],
    refRebateBound := by unfold sampleWorld claimableRefRebates; simp, coinVaultSolv := by unfold sampleWorld totalCoinLiabilities; exact Nat.le_refl _,
    pcVaultSolv := by unfold sampleWorld totalPcLiabilities; dsimp; omega }
private theorem takerFee_base_20000 : takerFee .base 20000 = 8 := by
  unfold takerFee ceilDiv feeRateQ64 takerTenthOfBps TWO64
  have h1 : 40 * 18446744073709551616 = 100000 * 7378697629483820 + 64640 := rfl
  have h1d : (40 * 18446744073709551616) / 100000 = 7378697629483820 := by rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  rw [h1d]
  have h2 : 7378697629483820 * 20000 = 18446744073709551616 * 7 + 18446744073709538688 := rfl
  have h2d : (7378697629483820 * 20000) / 18446744073709551616 = 7 := by rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  have h2m : (7378697629483820 * 20000) % 18446744073709551616 = 18446744073709538688 := by rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h2d, h2m]; simp
/-- **COUNTEREXAMPLE 1 (`SendTake` Permanent Referrer-Rebate Freeze)**: `matching.rs:524,547,846,869`. -/
theorem counterexample_send_take_freezes_referrer_rebates :
    ∃ w w', SerumInv w ∧ strandedRefRebates w = 0 ∧ serumStep w (.sendTake true 100 20000 .base) = .ok w' ∧ strandedRefRebates w' > 0 := by
  let w0 := sampleWorld 0 0
  let w1 := { w0 with coinVaultBal := 900, pcVaultBal := 30008, coinDepositsTotal := 900, pcDepositsTotal := 30000, pcFeesAccrued := 7, referrerRebatesAccrued := 1, attWalletCoin := 1100, attWalletPc := 79992, pendOthCoinDb := 100, pendOthPcCr := 20000 }
  have hLt : ¬ (20000 ≥ TWO64) := by unfold TWO64; omega
  refine ⟨w0, w1, sampleWorld_inv 0 0, ?_, ?_, ?_⟩
  · unfold w0 sampleWorld strandedRefRebates claimableRefRebates; rfl
  · simp [serumStep, stepSendTake, hLt, takerFee_base_20000, w0, w1, sampleWorld, referrerRebate]
  · unfold w1 w0 sampleWorld strandedRefRebates claimableRefRebates; decide
/-- **COUNTEREXAMPLE 2 (`CloseOpenOrders` Permanent Referrer-Rebate Freeze)**: `state.rs:2400-2416, 2896-2915`. -/
theorem counterexample_close_open_orders_freezes_rebates :
    ∃ w w', SerumInv w ∧ strandedRefRebates w = 0 ∧ serumStep w (.closeOpenOrders true) = .ok w' ∧ strandedRefRebates w' = 500 ∧ (∀ hasRef, (serumStep w' (.settleFunds true hasRef)).isOk = false) := by
  let w0 := sampleWorld 500 0; let w1 := { w0 with att := { w0.att with isOpen := false } }
  refine ⟨w0, w1, sampleWorld_inv 500 0, ?_, ?_, ?_, ?_⟩
  · unfold w0 sampleWorld strandedRefRebates claimableRefRebates; simp
  · unfold serumStep stepCloseOpenOrders w0 w1 sampleWorld; rfl
  · unfold w1 w0 sampleWorld strandedRefRebates claimableRefRebates; simp
  · intro hasRef; unfold serumStep stepSettleFunds w1 w0 sampleWorld; rfl
/-- **COUNTEREXAMPLE 3 (`DisableMarket` Permanently Freezes `SweepFees`)**: `state.rs:2348, 3442-3449`. -/
theorem counterexample_disable_market_freezes_sweep_fees :
    ∃ w w', SerumInv w ∧ w.pcFeesAccrued = 1000 ∧ serumStep w .disableMarket = .ok w' ∧ (serumStep w' .sweepFees).isOk = false := by
  let w0 := sampleWorld 0 1000; let w1 := { w0 with disabled := true }
  refine ⟨w0, w1, sampleWorld_inv 0 1000, rfl, ?_, ?_⟩
  · unfold serumStep stepDisableMarket w0 w1 sampleWorld; rfl
  · unfold serumStep stepSweepFees w1 w0 sampleWorld; rfl
end Solana.Protocols.SerumV3
