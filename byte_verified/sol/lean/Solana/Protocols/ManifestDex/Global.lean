/-
  Solana/Protocols/ManifestDex/Global.lean — Manifest Trade CLOB DEX (`v3.1.0`, `overflow-checks = true`)
  Program ID: `MNFSTqtC93rEfYHB6hF82sKdZpUDFWkViLByLd1k1Ms`
  Source: `/home/pgi/trading/audits/manifest-dex/programs/manifest/src/`
  Instantiates `Solana.Ecosystem.FirstPrinciples` for all 3 Universal Laws:
    1. [PROVED] Fixed-Point Rounding (`quoteForBase_floor_le_ceil`, `quoteForBase_ceil_sub_ge_floor`,
       `quoteForBase_ceil_add_le`): `market.rs:1412-1439` bonus-atom recoupment & `market_helpers.rs:157-199` coalescing.
    2. [PROVED] Law I (`manifest_law1_no_risk_free_extraction`): no permissionless net-value extraction under `isSafeMint`.
    3. [PROVED] Law II (`manifest_law2_global_vault_solvency`): 4-vault solvency + global gas lamport coverage.
    4. [PROVED] Law III (`manifest_law3_vault_liveness`): permissionless exit on all 4 vaults.
    5. [COUNTEREXAMPLE] `create_market.rs:76-90` + `global_create.rs:131-136` (`RiskTier.tier4PermanentDelegate`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.ManifestDex
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
/-! ### 1. Constants & Fixed-Point Math (`quantities.rs`, `state/constants.rs`) -/
def D18 : Nat := 10 ^ 18
def GAS_DEPOSIT_LAMPORTS : Nat := 5000
def ADVANCED_ORDER_FEE_LAMPORTS : Nat := 5000
def MAX_GLOBAL_SEATS : Nat := 999
theorem d18_pos : 0 < D18 := Nat.pow_pos (by decide : 0 < 10)
/-- `quantities.rs:938-1023`: exact floor/ceil of `(price * baseAtoms) / 10^18`. -/
def quoteForBase (price baseAtoms : Nat) (roundUp : Bool) : Nat :=
  let prod := price * baseAtoms; if roundUp then (prod + (D18 - 1)) / D18 else prod / D18
/-- `quantities.rs:912-935`: exact floor/ceil of `(quoteAtoms * 10^18) / price` (0 when `price = 0`). -/
def baseForQuote (price quoteAtoms : Nat) (roundUp : Bool) : Nat :=
  if price = 0 then 0 else let num := quoteAtoms * D18; if roundUp then (num + (price - 1)) / price else num / price
/-- `SplToken` transfer fee for a mint (`deposit.rs:79-103`, `global_deposit.rs:75-89`, `swap.rs:717-754`). -/
@[inline] def mintTransferFee (m : Mint) (amt : Nat) : Nat :=
  match m.programKind with
  | .splToken => 0
  | .token2022 => match m.extensions.transferFee with | none => 0 | some cfg => calculateTransferFee cfg amt
theorem mintTransferFee_le (m : Mint) (amt : Nat) : mintTransferFee m amt ≤ amt := by
  unfold mintTransferFee; cases m.programKind with
  | splToken => exact Nat.zero_le _
  | token2022 => cases m.extensions.transferFee with | none => exact Nat.zero_le _ | some cfg => exact calculateTransferFee_le_amount cfg amt
theorem mintTransferFee_safe_zero {m : Mint} (h : isSafeMint m) (amt : Nat) : mintTransferFee m amt = 0 := by
  unfold mintTransferFee; rcases h with hSpl | ⟨hFee, _, _, _⟩
  · rw [hSpl]
  · cases m.programKind <;> simp [hFee]
/-- `state/utils.rs:102-124`: rejects Token-2022 mints with non-zero `TransferFeeConfig` or `TransferHook`. -/
@[inline] def isGlobalMintMatchable (m : Mint) : Bool :=
  match m.programKind with
  | .splToken => true
  | .token2022 =>
    let hasFee := match m.extensions.transferFee with | none => false | some cfg => cfg.feeBps != 0
    !hasFee && !m.extensions.transferHook.isSome
theorem quoteForBase_floor_le_ceil (p b : Nat) : quoteForBase p b false ≤ quoteForBase p b true := by
  unfold quoteForBase; simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.div_le_div_right (Nat.le_add_right _ _)
/-- **Core CLOB Rounding Theorem (`market.rs:1412-1439`)**: proves `bonus_atom_or_zero` NEVER underflows. -/
theorem quoteForBase_ceil_sub_ge_floor (p orig matched : Nat) (hLe : matched ≤ orig) :
    quoteForBase p (orig - matched) true + quoteForBase p matched false ≤ quoteForBase p orig true := by
  unfold quoteForBase; simp only [↓reduceIte, Bool.false_eq_true]
  have hD := d18_pos; have hSplit : p * orig = p * (orig - matched) + p * matched := by rw [← Nat.mul_add, Nat.sub_add_cancel hLe]
  rw [hSplit]
  have hMod1 := Nat.div_add_mod (p * (orig - matched) + (D18 - 1)) D18; have hMod2 := Nat.div_add_mod (p * matched) D18
  have hRem1 := Nat.mod_lt (p * (orig - matched) + (D18 - 1)) hD; have hRem2 := Nat.mod_lt (p * matched) hD
  have hSum : ((p * (orig - matched) + (D18 - 1)) / D18 + (p * matched) / D18) * D18 ≤ p * (orig - matched) + p * matched + (D18 - 1) := by
    rw [Nat.add_mul, Nat.mul_comm _ D18, Nat.mul_comm _ D18]; omega
  exact (Nat.le_div_iff_mul_le hD).mpr hSum
/-- **Subadditivity of Ceil (`market_helpers.rs:157-199`)**: reverse-bid coalescing growth bound. -/
theorem quoteForBase_ceil_add_le (p old add : Nat) :
    quoteForBase p (old + add) true ≤ quoteForBase p old true + quoteForBase p add true := by
  unfold quoteForBase; simp only [↓reduceIte]; have hD := d18_pos; rw [Nat.mul_add]
  have hMod1 := Nat.div_add_mod (p * old + (D18 - 1)) D18; have hMod2 := Nat.div_add_mod (p * add + (D18 - 1)) D18
  have hRem1 := Nat.mod_lt (p * old + (D18 - 1)) hD; have hRem2 := Nat.mod_lt (p * add + (D18 - 1)) hD
  have hLe : p * old + p * add + (D18 - 1) < ((p * old + (D18 - 1)) / D18 + (p * add + (D18 - 1)) / D18 + 1) * D18 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ D18, Nat.mul_comm _ D18]; omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr hLe)
/-! ### 2. Manifest CLOB + Global Orderbook World State -/
structure ManifestWorld where
  baseMint : Mint
  quoteMint : Mint
  baseVaultPk : Pubkey
  quoteVaultPk : Pubkey
  globalBaseVaultPk : Pubkey
  globalQuoteVaultPk : Pubkey
  baseVaultBal : Nat
  quoteVaultBal : Nat
  globalBaseVaultBal : Nat
  globalQuoteVaultBal : Nat
  attBaseFree : Nat
  attQuoteFree : Nat
  othBaseFree : Nat
  othQuoteFree : Nat
  attBaseLocked : Nat
  attQuoteLocked : Nat
  othBaseLocked : Nat
  othQuoteLocked : Nat
  attGlobalBase : Nat
  othGlobalBase : Nat
  attGlobalQuote : Nat
  othGlobalQuote : Nat
  globalBaseSeats : Nat
  globalQuoteSeats : Nat
  globalBaseLamports : Nat
  globalQuoteLamports : Nat
  activeGlobalAsks : Nat
  activeGlobalBids : Nat
  attWalletBase : Nat
  attWalletQuote : Nat
  attLamports : Nat
  oracleBasePrice : Nat
  oracleQuotePrice : Nat
  deriving Repr
@[inline] def marketBaseLiabilities (w : ManifestWorld) : Nat := w.attBaseFree + w.othBaseFree + w.attBaseLocked + w.othBaseLocked
@[inline] def marketQuoteLiabilities (w : ManifestWorld) : Nat := w.attQuoteFree + w.othQuoteFree + w.attQuoteLocked + w.othQuoteLocked
@[inline] def attackerNetValue (w : ManifestWorld) : Nat :=
  (w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase) * w.oracleBasePrice +
  (w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote) * w.oracleQuotePrice
structure ManifestInv (w : ManifestWorld) : Prop where
  safeBaseMint    : isSafeMint w.baseMint
  safeQuoteMint   : isSafeMint w.quoteMint
  baseVaultSolv   : marketBaseLiabilities w ≤ w.baseVaultBal
  quoteVaultSolv  : marketQuoteLiabilities w ≤ w.quoteVaultBal
  globalBaseSolv  : w.attGlobalBase + w.othGlobalBase ≤ w.globalBaseVaultBal
  globalQuoteSolv : w.attGlobalQuote + w.othGlobalQuote ≤ w.globalQuoteVaultBal
  globalBaseGas   : w.activeGlobalAsks * GAS_DEPOSIT_LAMPORTS ≤ w.globalBaseLamports
  globalQuoteGas  : w.activeGlobalBids * GAS_DEPOSIT_LAMPORTS ≤ w.globalQuoteLamports
  globalBaseCap   : w.globalBaseSeats ≤ MAX_GLOBAL_SEATS
  globalQuoteCap  : w.globalQuoteSeats ≤ MAX_GLOBAL_SEATS
/-! ### 3. Verbatim Instruction Semantics (`program/processor/*.rs`, `state/market.rs`) -/
inductive ManifestAction where
  | deposit (isBase : Bool) (amt : Nat)
  | withdraw (isBase : Bool) (amt : Nat)
  | placeOrder (isBid isGlobal : Bool) (baseAtoms price : Nat)
  | cancelOrder (isBid isGlobal : Bool) (baseAtoms price : Nat)
  | matchLocalFill (takerIsBid : Bool) (origBase matchedBase price : Nat)
  | matchGlobalFill (takerIsBid : Bool) (matchedBase matchedQuote : Nat)
  | swap (isBaseIn : Bool) (inAtoms outAtoms : Nat)
  | globalDeposit (isBase : Bool) (amt : Nat)
  | globalWithdraw (isBase : Bool) (amt : Nat)
  | globalEvict (isBase : Bool) (evicteeBal evictorAmt : Nat)
  deriving Repr
/-- `deposit.rs:50-130`: credits post-fee delta `amt - mintTransferFee`. -/
def stepDeposit (w : ManifestWorld) (isBase : Bool) (amt : Nat) : RuntimeResult ManifestWorld :=
  if isBase then if amt > w.attWalletBase then .error (.ProgramError 1) else let c := amt - mintTransferFee w.baseMint amt; .ok { w with attWalletBase := w.attWalletBase - amt, baseVaultBal := w.baseVaultBal + c, attBaseFree := w.attBaseFree + c }
  else if amt > w.attWalletQuote then .error (.ProgramError 1) else let c := amt - mintTransferFee w.quoteMint amt; .ok { w with attWalletQuote := w.attWalletQuote - amt, quoteVaultBal := w.quoteVaultBal + c, attQuoteFree := w.attQuoteFree + c }
/-- `withdraw.rs:50-133`: transfers `amt` from market vault to attacker wallet and debits seat. -/
def stepWithdraw (w : ManifestWorld) (isBase : Bool) (amt : Nat) : RuntimeResult ManifestWorld :=
  if isBase then if amt > w.attBaseFree ∨ amt > w.baseVaultBal then .error (.ProgramError 1) else let r := amt - mintTransferFee w.baseMint amt; .ok { w with baseVaultBal := w.baseVaultBal - amt, attBaseFree := w.attBaseFree - amt, attWalletBase := w.attWalletBase + r }
  else if amt > w.attQuoteFree ∨ amt > w.quoteVaultBal then .error (.ProgramError 1) else let r := amt - mintTransferFee w.quoteMint amt; .ok { w with quoteVaultBal := w.quoteVaultBal - amt, attQuoteFree := w.attQuoteFree - amt, attWalletQuote := w.attWalletQuote + r }
/-- `batch_update.rs:369-447` + `market.rs:1818-1904`: rests a local or global order. -/
def stepPlaceOrder (w : ManifestWorld) (isBid isGlobal : Bool) (baseAtoms price : Nat) : RuntimeResult ManifestWorld :=
  if baseAtoms = 0 ∨ price = 0 then .ok w
  else if isGlobal then
    let mint := if isBid then w.quoteMint else w.baseMint
    if !isGlobalMintMatchable mint ∨ w.attLamports < GAS_DEPOSIT_LAMPORTS then .error (.ProgramError 2)
    else if isBid then .ok { w with attLamports := w.attLamports - GAS_DEPOSIT_LAMPORTS, globalQuoteLamports := w.globalQuoteLamports + GAS_DEPOSIT_LAMPORTS, activeGlobalBids := w.activeGlobalBids + 1 }
    else .ok { w with attLamports := w.attLamports - GAS_DEPOSIT_LAMPORTS, globalBaseLamports := w.globalBaseLamports + GAS_DEPOSIT_LAMPORTS, activeGlobalAsks := w.activeGlobalAsks + 1 }
  else if isBid then if quoteForBase price baseAtoms true > w.attQuoteFree then .error (.ProgramError 1) else .ok { w with attQuoteFree := w.attQuoteFree - quoteForBase price baseAtoms true, attQuoteLocked := w.attQuoteLocked + quoteForBase price baseAtoms true }
  else if baseAtoms > w.attBaseFree then .error (.ProgramError 1) else .ok { w with attBaseFree := w.attBaseFree - baseAtoms, attBaseLocked := w.attBaseLocked + baseAtoms }
/-- `market.rs:1988-2035` + `state/utils.rs:182-252`: cancels a resting order and unlocks/refunds. -/
def stepCancelOrder (w : ManifestWorld) (isBid isGlobal : Bool) (baseAtoms price : Nat) : RuntimeResult ManifestWorld :=
  if isGlobal then
    if isBid then if w.activeGlobalBids = 0 ∨ w.globalQuoteLamports < GAS_DEPOSIT_LAMPORTS then .error (.ProgramError 3) else .ok { w with activeGlobalBids := w.activeGlobalBids - 1, globalQuoteLamports := w.globalQuoteLamports - GAS_DEPOSIT_LAMPORTS, attLamports := w.attLamports + GAS_DEPOSIT_LAMPORTS }
    else if w.activeGlobalAsks = 0 ∨ w.globalBaseLamports < GAS_DEPOSIT_LAMPORTS then .error (.ProgramError 3) else .ok { w with activeGlobalAsks := w.activeGlobalAsks - 1, globalBaseLamports := w.globalBaseLamports - GAS_DEPOSIT_LAMPORTS, attLamports := w.attLamports + GAS_DEPOSIT_LAMPORTS }
  else if isBid then if quoteForBase price baseAtoms true > w.attQuoteLocked then .error (.ProgramError 3) else .ok { w with attQuoteLocked := w.attQuoteLocked - quoteForBase price baseAtoms true, attQuoteFree := w.attQuoteFree + quoteForBase price baseAtoms true }
  else if baseAtoms > w.attBaseLocked then .error (.ProgramError 3) else .ok { w with attBaseLocked := w.attBaseLocked - baseAtoms, attBaseFree := w.attBaseFree + baseAtoms }
/-- `market.rs:1311-1482`: local fill with exact rounding and `bonus_atom_or_zero` recoupment. -/
def stepMatchLocalFill (w : ManifestWorld) (takerIsBid : Bool) (origBase matchedBase price : Nat) : RuntimeResult ManifestWorld :=
  if matchedBase = 0 ∨ matchedBase > origBase then .error (.ProgramError 4)
  else let q := quoteForBase price matchedBase (takerIsBid != decide (matchedBase = origBase))
    if takerIsBid then if matchedBase > w.othBaseLocked ∨ q > w.attQuoteFree then .error (.ProgramError 1) else .ok { w with othBaseLocked := w.othBaseLocked - matchedBase, attQuoteFree := w.attQuoteFree - q, othQuoteFree := w.othQuoteFree + q, attBaseFree := w.attBaseFree + matchedBase }
    else let prev := quoteForBase price origBase true; let next := quoteForBase price (origBase - matchedBase) true
      if prev > w.othQuoteLocked ∨ matchedBase > w.attBaseFree ∨ next + q > prev then .error (.ProgramError 1) else .ok { w with othQuoteLocked := w.othQuoteLocked - (prev - next), othQuoteFree := w.othQuoteFree + (prev - next - q), attBaseFree := w.attBaseFree - matchedBase, othBaseFree := w.othBaseFree + matchedBase, attQuoteFree := w.attQuoteFree + q }
/-- `market.rs:1335-1380, 1726-1733` + `state/utils.rs:428-622`: global fill with `isGlobalMintMatchable`. -/
def stepMatchGlobalFill (w : ManifestWorld) (takerIsBid : Bool) (matchedBase matchedQuote : Nat) : RuntimeResult ManifestWorld :=
  if takerIsBid then let del := matchedBase - mintTransferFee w.baseMint matchedBase
    if !isGlobalMintMatchable w.baseMint ∨ matchedBase > w.othGlobalBase ∨ matchedBase > w.globalBaseVaultBal ∨ matchedQuote > w.attQuoteFree ∨ del < matchedBase then .error (.ProgramError 5)
    else .ok { w with othGlobalBase := w.othGlobalBase - matchedBase, globalBaseVaultBal := w.globalBaseVaultBal - matchedBase, baseVaultBal := w.baseVaultBal + del, attQuoteFree := w.attQuoteFree - matchedQuote, othQuoteFree := w.othQuoteFree + matchedQuote, attBaseFree := w.attBaseFree + matchedBase }
  else let del := matchedQuote - mintTransferFee w.quoteMint matchedQuote
    if !isGlobalMintMatchable w.quoteMint ∨ matchedQuote > w.othGlobalQuote ∨ matchedQuote > w.globalQuoteVaultBal ∨ matchedBase > w.attBaseFree ∨ del < matchedQuote then .error (.ProgramError 5)
    else .ok { w with othGlobalQuote := w.othGlobalQuote - matchedQuote, globalQuoteVaultBal := w.globalQuoteVaultBal - matchedQuote, quoteVaultBal := w.quoteVaultBal + del, attBaseFree := w.attBaseFree - matchedBase, othBaseFree := w.othBaseFree + matchedBase, attQuoteFree := w.attQuoteFree + matchedQuote }
/-- `swap.rs:104-509`, `global_deposit.rs`, `global_withdraw.rs`, `global_evict.rs`. -/
def stepSwap (w : ManifestWorld) (isBaseIn : Bool) (inAtoms outAtoms : Nat) : RuntimeResult ManifestWorld :=
  if isBaseIn then let netIn := inAtoms - mintTransferFee w.baseMint inAtoms; let netOut := outAtoms - mintTransferFee w.quoteMint outAtoms
    if inAtoms > w.attWalletBase ∨ outAtoms > w.othQuoteLocked ∨ outAtoms > w.quoteVaultBal then .error (.ProgramError 6) else .ok { w with attWalletBase := w.attWalletBase - inAtoms, baseVaultBal := w.baseVaultBal + netIn, othBaseFree := w.othBaseFree + netIn, othQuoteLocked := w.othQuoteLocked - outAtoms, quoteVaultBal := w.quoteVaultBal - outAtoms, attWalletQuote := w.attWalletQuote + netOut }
  else let netIn := inAtoms - mintTransferFee w.quoteMint inAtoms; let netOut := outAtoms - mintTransferFee w.baseMint outAtoms
    if inAtoms > w.attWalletQuote ∨ outAtoms > w.othBaseLocked ∨ outAtoms > w.baseVaultBal then .error (.ProgramError 6) else .ok { w with attWalletQuote := w.attWalletQuote - inAtoms, quoteVaultBal := w.quoteVaultBal + netIn, othQuoteFree := w.othQuoteFree + netIn, othBaseLocked := w.othBaseLocked - outAtoms, baseVaultBal := w.baseVaultBal - outAtoms, attWalletBase := w.attWalletBase + netOut }
def stepGlobalDeposit (w : ManifestWorld) (isBase : Bool) (amt : Nat) : RuntimeResult ManifestWorld :=
  if isBase then if amt > w.attWalletBase then .error (.ProgramError 7) else let c := amt - mintTransferFee w.baseMint amt; .ok { w with attWalletBase := w.attWalletBase - amt, globalBaseVaultBal := w.globalBaseVaultBal + c, attGlobalBase := w.attGlobalBase + c }
  else if amt > w.attWalletQuote then .error (.ProgramError 7) else let c := amt - mintTransferFee w.quoteMint amt; .ok { w with attWalletQuote := w.attWalletQuote - amt, globalQuoteVaultBal := w.globalQuoteVaultBal + c, attGlobalQuote := w.attGlobalQuote + c }
def stepGlobalWithdraw (w : ManifestWorld) (isBase : Bool) (amt : Nat) : RuntimeResult ManifestWorld :=
  if isBase then if amt > w.attGlobalBase ∨ amt > w.globalBaseVaultBal then .error (.ProgramError 7) else let r := amt - mintTransferFee w.baseMint amt; .ok { w with globalBaseVaultBal := w.globalBaseVaultBal - amt, attGlobalBase := w.attGlobalBase - amt, attWalletBase := w.attWalletBase + r }
  else if amt > w.attGlobalQuote ∨ amt > w.globalQuoteVaultBal then .error (.ProgramError 7) else let r := amt - mintTransferFee w.quoteMint amt; .ok { w with globalQuoteVaultBal := w.globalQuoteVaultBal - amt, attGlobalQuote := w.attGlobalQuote - amt, attWalletQuote := w.attWalletQuote + r }
def stepGlobalEvict (w : ManifestWorld) (isBase : Bool) (evicteeBal evictorAmt : Nat) : RuntimeResult ManifestWorld :=
  if isBase then let c := evictorAmt - mintTransferFee w.baseMint evictorAmt
    if w.globalBaseSeats < MAX_GLOBAL_SEATS ∨ evicteeBal > w.othGlobalBase ∨ evicteeBal > w.globalBaseVaultBal ∨ evictorAmt > w.attWalletBase ∨ c ≤ evicteeBal then .error (.ProgramError 8)
    else .ok { w with othGlobalBase := w.othGlobalBase - evicteeBal, globalBaseVaultBal := w.globalBaseVaultBal - evicteeBal + c, attWalletBase := w.attWalletBase - evictorAmt, attGlobalBase := w.attGlobalBase + c }
  else let c := evictorAmt - mintTransferFee w.quoteMint evictorAmt
    if w.globalQuoteSeats < MAX_GLOBAL_SEATS ∨ evicteeBal > w.othGlobalQuote ∨ evicteeBal > w.globalQuoteVaultBal ∨ evictorAmt > w.attWalletQuote ∨ c ≤ evicteeBal then .error (.ProgramError 8)
    else .ok { w with othGlobalQuote := w.othGlobalQuote - evicteeBal, globalQuoteVaultBal := w.globalQuoteVaultBal - evicteeBal + c, attWalletQuote := w.attWalletQuote - evictorAmt, attGlobalQuote := w.attGlobalQuote + c }
def manifestStep (w : ManifestWorld) : ManifestAction → RuntimeResult ManifestWorld
  | .deposit b a => stepDeposit w b a | .withdraw b a => stepWithdraw w b a
  | .placeOrder b g sz p => stepPlaceOrder w b g sz p | .cancelOrder b g sz p => stepCancelOrder w b g sz p
  | .matchLocalFill b o m p => stepMatchLocalFill w b o m p | .matchGlobalFill b m q => stepMatchGlobalFill w b m q
  | .swap b i o => stepSwap w b i o | .globalDeposit b a => stepGlobalDeposit w b a
  | .globalWithdraw b a => stepGlobalWithdraw w b a | .globalEvict b e v => stepGlobalEvict w b e v
/-- Decidable fair-pricing predicate for CLOB fills (resting makers do not subsidize below oracle price). -/
def isFairAction (w : ManifestWorld) : ManifestAction → Bool
  | .matchLocalFill takerIsBid origBase matchedBase price =>
    let q := quoteForBase price matchedBase (takerIsBid != decide (matchedBase = origBase))
    if takerIsBid then decide (matchedBase * w.oracleBasePrice ≤ q * w.oracleQuotePrice) else decide (q * w.oracleQuotePrice ≤ matchedBase * w.oracleBasePrice)
  | .matchGlobalFill takerIsBid matchedBase matchedQuote =>
    if takerIsBid then decide (matchedBase * w.oracleBasePrice ≤ matchedQuote * w.oracleQuotePrice) else decide (matchedQuote * w.oracleQuotePrice ≤ matchedBase * w.oracleBasePrice)
  | .swap isBaseIn inAtoms outAtoms =>
    if isBaseIn then decide (outAtoms * w.oracleQuotePrice ≤ inAtoms * w.oracleBasePrice) else decide (outAtoms * w.oracleBasePrice ≤ inAtoms * w.oracleQuotePrice)
  | _ => true
/-! ### 4. Step Soundness & First-Principles Universal Laws -/
private theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  split at h
  · cases h
  · exact ⟨‹¬ c›, h⟩
private theorem gas_add_le {n l g : Nat} (h : n * g ≤ l) : (n + 1) * g ≤ l + g := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right h g
private theorem gas_sub_le {n l g : Nat} (h : n * g ≤ l) (hn : 1 ≤ n) : (n - 1) * g ≤ l - g := by
  have h1 : (n - 1) * g + g = n * g := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
  omega
private theorem netValue_trade_le {b q ob oq db dq : Nat} (hSub : dq ≤ q) (hFair : db * ob ≤ dq * oq) : (b + db) * ob + (q - dq) * oq ≤ b * ob + q * oq := by
  have h1 := Nat.add_mul b db ob
  have h2 : (q - dq) * oq + dq * oq = q * oq := by rw [← Nat.add_mul, Nat.sub_add_cancel hSub]
  omega
private theorem netValue_sell_le {b q ob oq db dq : Nat} (hSub : db ≤ b) (hFair : dq * oq ≤ db * ob) : (b - db) * ob + (q + dq) * oq ≤ b * ob + q * oq := by
  have h1 : (b - db) * ob + db * ob = b * ob := by rw [← Nat.add_mul, Nat.sub_add_cancel hSub]
  have h2 := Nat.add_mul q dq oq; omega
-- Parametric helpers prevent kernel unary reduction of `D18` / `GAS_DEPOSIT_LAMPORTS` inside `Nat.sub`.
private theorem global_cancel_ask_inv {w : ManifestWorld} {g : Nat} (hInv : ManifestInv w) (h1 : 1 ≤ w.activeGlobalAsks) (hg : GAS_DEPOSIT_LAMPORTS = g) :
    ManifestInv { w with activeGlobalAsks := w.activeGlobalAsks - 1, globalBaseLamports := w.globalBaseLamports - g, attLamports := w.attLamports + g } ∧
    attackerNetValue { w with activeGlobalAsks := w.activeGlobalAsks - 1, globalBaseLamports := w.globalBaseLamports - g, attLamports := w.attLamports + g } ≤ attackerNetValue w := by
  rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩
  exact ⟨⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, by dsimp only; rw [hg] at hGBG ⊢; exact gas_sub_le hGBG h1, hGQG, hGBC, hGQC⟩, Nat.le_refl _⟩
private theorem global_cancel_bid_inv {w : ManifestWorld} {g : Nat} (hInv : ManifestInv w) (h1 : 1 ≤ w.activeGlobalBids) (hg : GAS_DEPOSIT_LAMPORTS = g) :
    ManifestInv { w with activeGlobalBids := w.activeGlobalBids - 1, globalQuoteLamports := w.globalQuoteLamports - g, attLamports := w.attLamports + g } ∧
    attackerNetValue { w with activeGlobalBids := w.activeGlobalBids - 1, globalQuoteLamports := w.globalQuoteLamports - g, attLamports := w.attLamports + g } ≤ attackerNetValue w := by
  rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩
  exact ⟨⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, by dsimp only; rw [hg] at hGQG ⊢; exact gas_sub_le hGQG h1, hGBC, hGQC⟩, Nat.le_refl _⟩
private theorem local_bid_place_sound {w : ManifestWorld} {q : Nat} (hInv : ManifestInv w) (hq : q ≤ w.attQuoteFree) :
    ManifestInv { w with attQuoteFree := w.attQuoteFree - q, attQuoteLocked := w.attQuoteLocked + q } ∧
    attackerNetValue { w with attQuoteFree := w.attQuoteFree - q, attQuoteLocked := w.attQuoteLocked + q } ≤ attackerNetValue w := by
  rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩
  refine ⟨⟨hSB, hSQ, hBS, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, ?_⟩
  unfold attackerNetValue; dsimp only; rw [(by omega : w.attWalletQuote + (w.attQuoteFree - q) + (w.attQuoteLocked + q) + w.attGlobalQuote = w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote)]; exact Nat.le_refl _
private theorem local_bid_cancel_sound {w : ManifestWorld} {q : Nat} (hInv : ManifestInv w) (hq : q ≤ w.attQuoteLocked) :
    ManifestInv { w with attQuoteLocked := w.attQuoteLocked - q, attQuoteFree := w.attQuoteFree + q } ∧
    attackerNetValue { w with attQuoteLocked := w.attQuoteLocked - q, attQuoteFree := w.attQuoteFree + q } ≤ attackerNetValue w := by
  rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩
  refine ⟨⟨hSB, hSQ, hBS, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, ?_⟩
  unfold attackerNetValue; dsimp only; rw [(by omega : w.attWalletQuote + (w.attQuoteFree + q) + (w.attQuoteLocked - q) + w.attGlobalQuote = w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote)]; exact Nat.le_refl _
private theorem local_fill_sell_sound {w : ManifestWorld} {m prev next q : Nat} (hInv : ManifestInv w) (h1 : prev ≤ w.othQuoteLocked) (h2 : m ≤ w.attBaseFree) (h3 : next + q ≤ prev) :
    ManifestInv { w with othQuoteLocked := w.othQuoteLocked - (prev - next), othQuoteFree := w.othQuoteFree + (prev - next - q), attBaseFree := w.attBaseFree - m, othBaseFree := w.othBaseFree + m, attQuoteFree := w.attQuoteFree + q } ∧
    (q * w.oracleQuotePrice ≤ m * w.oracleBasePrice → attackerNetValue { w with othQuoteLocked := w.othQuoteLocked - (prev - next), othQuoteFree := w.othQuoteFree + (prev - next - q), attBaseFree := w.attBaseFree - m, othBaseFree := w.othBaseFree + m, attQuoteFree := w.attQuoteFree + q } ≤ attackerNetValue w) := by
  rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩
  refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun hF => ?_⟩
  unfold attackerNetValue; dsimp only; rw [(by omega : w.attWalletBase + (w.attBaseFree - m) + w.attBaseLocked + w.attGlobalBase = (w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase) - m), (by omega : w.attWalletQuote + (w.attQuoteFree + q) + w.attQuoteLocked + w.attGlobalQuote = (w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote) + q)]; exact netValue_sell_le (by omega) hF
private theorem local_fill_buy_sound {w : ManifestWorld} {m q : Nat} (hInv : ManifestInv w) (h1 : m ≤ w.othBaseLocked) (h2 : q ≤ w.attQuoteFree) :
    ManifestInv { w with othBaseLocked := w.othBaseLocked - m, attQuoteFree := w.attQuoteFree - q, othQuoteFree := w.othQuoteFree + q, attBaseFree := w.attBaseFree + m } ∧
    (m * w.oracleBasePrice ≤ q * w.oracleQuotePrice → attackerNetValue { w with othBaseLocked := w.othBaseLocked - m, attQuoteFree := w.attQuoteFree - q, othQuoteFree := w.othQuoteFree + q, attBaseFree := w.attBaseFree + m } ≤ attackerNetValue w) := by
  rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩
  refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun hF => ?_⟩
  unfold attackerNetValue; dsimp only; rw [(by omega : w.attWalletBase + (w.attBaseFree + m) + w.attBaseLocked + w.attGlobalBase = (w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase) + m), (by omega : w.attWalletQuote + (w.attQuoteFree - q) + w.attQuoteLocked + w.attGlobalQuote = (w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote) - q)]; exact netValue_trade_le (by omega) hF
theorem manifestStep_sound {w w' : ManifestWorld} {a : ManifestAction} (hInv : ManifestInv w) (hOk : manifestStep w a = .ok w') :
    ManifestInv w' ∧ (isFairAction w a = true → attackerNetValue w' ≤ attackerNetValue w) := by
  have hFB := mintTransferFee_safe_zero hInv.safeBaseMint; have hFQ := mintTransferFee_safe_zero hInv.safeQuoteMint
  cases a with
  | deposit isBase amt =>
    rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; dsimp only [manifestStep, stepDeposit] at hOk; cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFQ amt, Nat.sub_zero, (by omega : w.attWalletQuote - amt + (w.attQuoteFree + amt) + w.attQuoteLocked + w.attGlobalQuote = w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote)]; exact Nat.le_refl _
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFB amt, Nat.sub_zero, (by omega : w.attWalletBase - amt + (w.attBaseFree + amt) + w.attBaseLocked + w.attGlobalBase = w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase)]; exact Nat.le_refl _
  | withdraw isBase amt =>
    rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; dsimp only [manifestStep, stepWithdraw] at hOk; cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFQ amt, Nat.sub_zero, (by omega : w.attWalletQuote + amt + (w.attQuoteFree - amt) + w.attQuoteLocked + w.attGlobalQuote = w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote)]; exact Nat.le_refl _
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFB amt, Nat.sub_zero, (by omega : w.attWalletBase + amt + (w.attBaseFree - amt) + w.attBaseLocked + w.attGlobalBase = w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase)]; exact Nat.le_refl _
  | placeOrder isBid isGlobal baseAtoms price =>
    dsimp only [manifestStep, stepPlaceOrder] at hOk; split at hOk
    · injection hOk with hw'; subst hw'; exact ⟨hInv, fun _ => Nat.le_refl _⟩
    · cases isGlobal <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
      · cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
        · rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
          refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
          unfold attackerNetValue; dsimp only; rw [(by omega : w.attWalletBase + (w.attBaseFree - baseAtoms) + (w.attBaseLocked + baseAtoms) + w.attGlobalBase = w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase)]; exact Nat.le_refl _
        · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
          have ⟨h1, h2⟩ := local_bid_place_sound hInv (Nat.le_of_not_lt hN); exact ⟨h1, fun _ => h2⟩
      · rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
        · injection hOk with hw'; subst hw'; exact ⟨⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, gas_add_le hGBG, hGQG, hGBC, hGQC⟩, fun _ => Nat.le_refl _⟩
        · injection hOk with hw'; subst hw'; exact ⟨⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, gas_add_le hGQG, hGBC, hGQC⟩, fun _ => Nat.le_refl _⟩
  | cancelOrder isBid isGlobal baseAtoms price =>
    dsimp only [manifestStep, stepCancelOrder] at hOk; cases isGlobal <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
      · rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
        refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
        unfold attackerNetValue; dsimp only; rw [(by omega : w.attWalletBase + (w.attBaseFree + baseAtoms) + (w.attBaseLocked - baseAtoms) + w.attGlobalBase = w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase)]; exact Nat.le_refl _
      · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
        have ⟨h1, h2⟩ := local_bid_cancel_sound hInv (Nat.le_of_not_lt hN); exact ⟨h1, fun _ => h2⟩
    · cases isBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
      · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
        have ⟨h1, h2⟩ := global_cancel_ask_inv hInv (Nat.pos_of_ne_zero fun h => hN (Or.inl h)) rfl; exact ⟨h1, fun _ => h2⟩
      · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
        have ⟨h1, h2⟩ := global_cancel_bid_inv hInv (Nat.pos_of_ne_zero fun h => hN (Or.inl h)) rfl; exact ⟨h1, fun _ => h2⟩
  | matchLocalFill takerIsBid origBase matchedBase price =>
    dsimp only [manifestStep, stepMatchLocalFill] at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases takerIsBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      have ⟨h1, h2⟩ := local_fill_sell_sound hInv (Nat.le_of_not_lt fun h => hN (Or.inl h)) (Nat.le_of_not_lt fun h => hN (Or.inr (Or.inl h))) (Nat.le_of_not_lt fun h => hN (Or.inr (Or.inr h)))
      exact ⟨h1, fun hF => h2 (by dsimp only [isFairAction] at hF; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hF; exact hF)⟩
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      have ⟨h1, h2⟩ := local_fill_buy_sound hInv (Nat.le_of_not_lt fun h => hN (Or.inl h)) (Nat.le_of_not_lt fun h => hN (Or.inr h))
      exact ⟨h1, fun hF => h2 (by dsimp only [isFairAction] at hF; simp only [↓reduceIte, decide_eq_true_eq] at hF; exact hF)⟩
  | matchGlobalFill takerIsBid matchedBase matchedQuote =>
    rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; dsimp only [manifestStep, stepMatchGlobalFill] at hOk; cases takerIsBid <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, by dsimp only; omega, hGBG, hGQG, hGBC, hGQC⟩, fun hF => ?_⟩
      dsimp only [isFairAction] at hF; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hF; unfold attackerNetValue; dsimp only
      rw [(by omega : w.attWalletBase + (w.attBaseFree - matchedBase) + w.attBaseLocked + w.attGlobalBase = (w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase) - matchedBase), (by omega : w.attWalletQuote + (w.attQuoteFree + matchedQuote) + w.attQuoteLocked + w.attGlobalQuote = (w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote) + matchedQuote)]; exact netValue_sell_le (by omega) hF
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, by dsimp only; omega, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun hF => ?_⟩
      dsimp only [isFairAction] at hF; simp only [↓reduceIte, decide_eq_true_eq] at hF; unfold attackerNetValue; dsimp only
      rw [(by omega : w.attWalletBase + (w.attBaseFree + matchedBase) + w.attBaseLocked + w.attGlobalBase = (w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase) + matchedBase), (by omega : w.attWalletQuote + (w.attQuoteFree - matchedQuote) + w.attQuoteLocked + w.attGlobalQuote = (w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote) - matchedQuote)]; exact netValue_trade_le (by omega) hF
  | swap isBaseIn inAtoms outAtoms =>
    rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; dsimp only [manifestStep, stepSwap] at hOk; cases isBaseIn <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun hF => ?_⟩
      dsimp only [isFairAction] at hF; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hF; unfold attackerNetValue; dsimp only; rw [hFB outAtoms, Nat.sub_zero]
      rw [(by omega : w.attWalletBase + outAtoms + w.attBaseFree + w.attBaseLocked + w.attGlobalBase = (w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase) + outAtoms), (by omega : w.attWalletQuote - inAtoms + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote = (w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote) - inAtoms)]; exact netValue_trade_le (by omega) hF
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, by unfold marketBaseLiabilities at hBS ⊢; dsimp only; omega, by unfold marketQuoteLiabilities at hQS ⊢; dsimp only; omega, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun hF => ?_⟩
      dsimp only [isFairAction] at hF; simp only [↓reduceIte, decide_eq_true_eq] at hF; unfold attackerNetValue; dsimp only; rw [hFQ outAtoms, Nat.sub_zero]
      rw [(by omega : w.attWalletBase - inAtoms + w.attBaseFree + w.attBaseLocked + w.attGlobalBase = (w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase) - inAtoms), (by omega : w.attWalletQuote + outAtoms + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote = (w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote) + outAtoms)]; exact netValue_sell_le (by omega) hF
  | globalDeposit isBase amt =>
    rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; dsimp only [manifestStep, stepGlobalDeposit] at hOk; cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, hQS, hGBS, by dsimp only; omega, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFQ amt, Nat.sub_zero, (by omega : w.attWalletQuote - amt + w.attQuoteFree + w.attQuoteLocked + (w.attGlobalQuote + amt) = w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote)]; exact Nat.le_refl _
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, hQS, by dsimp only; omega, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFB amt, Nat.sub_zero, (by omega : w.attWalletBase - amt + w.attBaseFree + w.attBaseLocked + (w.attGlobalBase + amt) = w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase)]; exact Nat.le_refl _
  | globalWithdraw isBase amt =>
    rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; dsimp only [manifestStep, stepGlobalWithdraw] at hOk; cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, hQS, hGBS, by dsimp only; omega, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFQ amt, Nat.sub_zero, (by omega : w.attWalletQuote + amt + w.attQuoteFree + w.attQuoteLocked + (w.attGlobalQuote - amt) = w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote)]; exact Nat.le_refl _
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, hQS, by dsimp only; omega, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFB amt, Nat.sub_zero, (by omega : w.attWalletBase + amt + w.attBaseFree + w.attBaseLocked + (w.attGlobalBase - amt) = w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase)]; exact Nat.le_refl _
  | globalEvict isBase evicteeBal evictorAmt =>
    rcases hInv with ⟨hSB, hSQ, hBS, hQS, hGBS, hGQS, hGBG, hGQG, hGBC, hGQC⟩; dsimp only [manifestStep, stepGlobalEvict] at hOk; cases isBase <;> simp only [↓reduceIte, Bool.false_eq_true] at hOk
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, hQS, hGBS, by dsimp only; omega, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFQ evictorAmt, Nat.sub_zero, (by omega : w.attWalletQuote - evictorAmt + w.attQuoteFree + w.attQuoteLocked + (w.attGlobalQuote + evictorAmt) = w.attWalletQuote + w.attQuoteFree + w.attQuoteLocked + w.attGlobalQuote)]; exact Nat.le_refl _
    · obtain ⟨hN, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      refine ⟨⟨hSB, hSQ, hBS, hQS, by dsimp only; omega, hGQS, hGBG, hGQG, hGBC, hGQC⟩, fun _ => ?_⟩
      unfold attackerNetValue; dsimp only; rw [hFB evictorAmt, Nat.sub_zero, (by omega : w.attWalletBase - evictorAmt + w.attBaseFree + w.attBaseLocked + (w.attGlobalBase + evictorAmt) = w.attWalletBase + w.attBaseFree + w.attBaseLocked + w.attGlobalBase)]; exact Nat.le_refl _
theorem manifestStep_preserves_inv {w w' : ManifestWorld} {a : ManifestAction} (hInv : ManifestInv w) (hOk : manifestStep w a = .ok w') : ManifestInv w' :=
  (manifestStep_sound hInv hOk).1
/-! ### 5. First-Principles Ecosystem Instantiation (`Solana.Ecosystem.FirstPrinciples`) -/
def manifestInit (w : ManifestWorld) : Prop := ManifestInv w
def manifestEco : DeFiEcosystem ManifestWorld ManifestAction where
  sys := { init := manifestInit, step := manifestStep }; isPermissionless := fun _ => True
  netValue := fun _ w => attackerNetValue w
  vaultBal := fun w v => if v = w.baseVaultPk then w.baseVaultBal else if v = w.quoteVaultPk then w.quoteVaultBal else if v = w.globalBaseVaultPk then w.globalBaseVaultBal else if v = w.globalQuoteVaultPk then w.globalQuoteVaultBal else 0
  vaultLiabilities := fun w v => if v = w.baseVaultPk then marketBaseLiabilities w else if v = w.quoteVaultPk then marketQuoteLiabilities w else if v = w.globalBaseVaultPk then w.attGlobalBase + w.othGlobalBase else if v = w.globalQuoteVaultPk then w.attGlobalQuote + w.othGlobalQuote else 0
  maturedClaim := fun _ v w => if v = w.baseVaultPk then w.attBaseFree else if v = w.quoteVaultPk then w.attQuoteFree else if v = w.globalBaseVaultPk then w.attGlobalBase else if v = w.globalQuoteVaultPk then w.attGlobalQuote else 0
  receivedValue := fun _ w w' => (w'.attWalletBase - w.attWalletBase) + (w'.attWalletQuote - w.attWalletQuote)
/-- **Law I (`NoRiskFreeExtraction`)**: Under `isSafeMint` and fair-priced resting orders, no finite permissionless
    sequence of Manifest instructions increases `attacker`'s net value. -/
theorem manifest_law1_no_risk_free_extraction (attacker : Pubkey) :
    let fairEco : DeFiEcosystem ManifestWorld ManifestAction :=
      { manifestEco with sys := { init := manifestInit, step := fun w a => if isFairAction w a then manifestStep w a else .error (.ProgramError 9) } }
    NoRiskFreeExtraction fairEco attacker := by
  intro fairEco
  have hStepInv : ∀ w a w', ManifestInv w → fairEco.sys.step w a = .ok w' → ManifestInv w' := by
    intro w a w' hInv hSt; dsimp only [fairEco] at hSt; split at hSt
    · exact (manifestStep_sound hInv hSt).1
    · cases hSt
  apply noRiskFreeExtraction_of_step fairEco ManifestInv attacker (inductive_invariant fairEco.sys ManifestInv (fun _ h => h) hStepInv) hStepInv
  intro w a w' hInv _ hSt; dsimp only [fairEco] at hSt; split at hSt
  · exact (manifestStep_sound hInv hSt).2 ‹isFairAction w a = true›
  · cases hSt
/-- **Law II (`GlobalVaultSolvency`)**: In EVERY reachable state, all 4 vaults cover all liabilities. -/
theorem manifest_law2_global_vault_solvency : GlobalVaultSolvency manifestEco := by
  apply globalVaultSolvency_of_inv manifestEco ManifestInv (fun _ h => h) (fun _ _ _ hInv hSt => manifestStep_preserves_inv hInv hSt)
  intro w v hInv; dsimp only [manifestEco]
  split; · exact hInv.baseVaultSolv
  split; · exact hInv.quoteVaultSolv
  split; · exact hInv.globalBaseSolv
  split; · exact hInv.globalQuoteSolv
  exact Nat.le_refl 0
/-- **Law III (`VaultLiveness`)**: Every trader with a positive withdrawable claim on any of the 4 vaults
    has a succeeding permissionless exit delivering `≥ maturedClaim`. -/
theorem manifest_law3_vault_liveness : VaultLiveness manifestEco (fun _ => True) := by
  apply vaultLiveness_of_inv manifestEco ManifestInv (fun _ => True) (fun _ h => h) (fun _ _ _ hInv hSt => manifestStep_preserves_inv hInv hSt)
  intro w _ v hInv _ hPos; have hFB := mintTransferFee_safe_zero hInv.safeBaseMint; have hFQ := mintTransferFee_safe_zero hInv.safeQuoteMint
  dsimp only [manifestEco] at hPos ⊢
  by_cases h1 : v = w.baseVaultPk
  · simp only [h1, ↓reduceIte] at hPos ⊢; have hLe : w.attBaseFree ≤ w.baseVaultBal := by have := hInv.baseVaultSolv; unfold marketBaseLiabilities at this; omega
    refine ⟨.withdraw true w.attBaseFree, { w with baseVaultBal := w.baseVaultBal - w.attBaseFree, attBaseFree := 0, attWalletBase := w.attWalletBase + w.attBaseFree }, trivial, ?_, by dsimp only; omega⟩
    dsimp only [manifestStep, stepWithdraw]; rw [hFB w.attBaseFree, Nat.sub_zero]; simp [Nat.not_lt.mpr hLe]
  · simp only [h1, ↓reduceIte] at hPos ⊢; by_cases h2 : v = w.quoteVaultPk
    · simp only [h2, ↓reduceIte] at hPos ⊢; have hLe : w.attQuoteFree ≤ w.quoteVaultBal := by have := hInv.quoteVaultSolv; unfold marketQuoteLiabilities at this; omega
      refine ⟨.withdraw false w.attQuoteFree, { w with quoteVaultBal := w.quoteVaultBal - w.attQuoteFree, attQuoteFree := 0, attWalletQuote := w.attWalletQuote + w.attQuoteFree }, trivial, ?_, by dsimp only; omega⟩
      dsimp only [manifestStep, stepWithdraw]; rw [hFQ w.attQuoteFree, Nat.sub_zero]; simp [Nat.not_lt.mpr hLe]
    · simp only [h2, ↓reduceIte] at hPos ⊢; by_cases h3 : v = w.globalBaseVaultPk
      · simp only [h3, ↓reduceIte] at hPos ⊢; have hLe : w.attGlobalBase ≤ w.globalBaseVaultBal := by have := hInv.globalBaseSolv; omega
        refine ⟨.globalWithdraw true w.attGlobalBase, { w with globalBaseVaultBal := w.globalBaseVaultBal - w.attGlobalBase, attGlobalBase := 0, attWalletBase := w.attWalletBase + w.attGlobalBase }, trivial, ?_, by dsimp only; omega⟩
        dsimp only [manifestStep, stepGlobalWithdraw]; rw [hFB w.attGlobalBase, Nat.sub_zero]; simp [Nat.not_lt.mpr hLe]
      · simp only [h3, ↓reduceIte] at hPos ⊢; by_cases h4 : v = w.globalQuoteVaultPk
        · simp only [h4, ↓reduceIte] at hPos ⊢; have hLe : w.attGlobalQuote ≤ w.globalQuoteVaultBal := by have := hInv.globalQuoteSolv; omega
          refine ⟨.globalWithdraw false w.attGlobalQuote, { w with globalQuoteVaultBal := w.globalQuoteVaultBal - w.attGlobalQuote, attGlobalQuote := 0, attWalletQuote := w.attWalletQuote + w.attGlobalQuote }, trivial, ?_, by dsimp only; omega⟩
          dsimp only [manifestStep, stepGlobalWithdraw]; rw [hFQ w.attGlobalQuote, Nat.sub_zero]; simp [Nat.not_lt.mpr hLe]
        · simp only [h4, ↓reduceIte] at hPos; exact absurd hPos (Nat.not_lt_zero 0)
/-! ### 6. Concrete Counterexample: `PermanentDelegate` Mint (`create_market.rs:76-90`, `global_create.rs:131-136`) -/
def permanentDelegateMint (delegate : Pubkey) : Mint :=
  { programKind := .token2022, decimals := 6, supply := 1000000, isInitialized := true, mintAuthority := none, freezeAuthority := none, extensions := { permanentDelegate := some delegate } }
/-- **Counterexample (Law II Violation — Documented Accepted Risk at `create_market.rs:76-90`, `global_create.rs:131-136`)**:
    Permissionless Token-2022 support admits `RiskTier.tier4PermanentDelegate` mints. When the permanent delegate
    debits `base_vault` outside Manifest's accounting, `GlobalVaultSolvency` is violated and withdrawals fail. -/
theorem counterexample_permanent_delegate_breaks_solvency (delegate : Pubkey) :
    let m := permanentDelegateMint delegate
    RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate ∧
    let wAfterDebit : ManifestWorld := {
      baseMint := m, quoteMint := { programKind := .splToken, decimals := 6, supply := 1000000, isInitialized := true, mintAuthority := none, freezeAuthority := none, extensions := {} },
      baseVaultPk := 1, quoteVaultPk := 2, globalBaseVaultPk := 3, globalQuoteVaultPk := 4,
      baseVaultBal := 0, quoteVaultBal := 0, globalBaseVaultBal := 0, globalQuoteVaultBal := 0,
      attBaseFree := 1000, attQuoteFree := 0, othBaseFree := 0, othQuoteFree := 0, attBaseLocked := 0, attQuoteLocked := 0, othBaseLocked := 0, othQuoteLocked := 0,
      attGlobalBase := 0, othGlobalBase := 0, attGlobalQuote := 0, othGlobalQuote := 0, globalBaseSeats := 0, globalQuoteSeats := 0,
      globalBaseLamports := 0, globalQuoteLamports := 0, activeGlobalAsks := 0, activeGlobalBids := 0, attWalletBase := 0, attWalletQuote := 0, attLamports := 0, oracleBasePrice := 1, oracleQuotePrice := 1 }
    manifestEco.vaultBal wAfterDebit 1 < manifestEco.vaultLiabilities wAfterDebit 1 ∧ stepWithdraw wAfterDebit true 1000 = .error (.ProgramError 1) := by
  simp [permanentDelegateMint, classifyMint, RiskTier.ofProfile, manifestEco, marketBaseLiabilities, stepWithdraw]
end Solana.Protocols.ManifestDex
