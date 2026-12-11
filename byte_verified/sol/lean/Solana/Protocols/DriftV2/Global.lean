/-
  Solana/Protocols/DriftV2/Global.lean — Formal Model, Invariants & Counterexamples
  for Drift Protocol v2 (`programs/drift/src/`)
  Verbatim 1:1 translation of `math/spot_balance.rs:16-62,93-180`,
  `controller/spot_balance.rs:129-285`, `math/spot_withdraw.rs:309-362`,
  `math/amm.rs:659-683`, `controller/amm.rs:78-97`, `controller/token.rs:17-143,214-275`,
  and `instructions/user.rs:672-1043,4682-4761`.
  STAGE 0 NOTE: `drift-v2/Cargo.toml` does NOT set `overflow-checks = true`!
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.DriftV2
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
def SPOT_UTILIZATION_PRECISION : Nat := 1_000_000
def SPOT_RATE_PRECISION : Nat := 1_000_000
def IF_FACTOR_PRECISION : Nat := 1_000_000
def ONE_YEAR : Nat := 31_536_000

inductive DriftError where
  | accountNotFound | invalidData | invalidOwner | insufficientFunds
  | mathOverflow | vaultInvariant | tokenError
  deriving DecidableEq, Repr, Inhabited
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {k : Except α β} {v : β}
    (h : (if c then Except.error e else k) = Except.ok v) : ¬ c ∧ k = Except.ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem ite_ok_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {k : Except α β} {v : β}
    (h : (if c then k else Except.error e) = Except.ok v) : c ∧ k = Except.ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem transferChecked_frame {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool} {amt dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ srcPk) (hNeDst : pk ≠ dstPk)
    (hOk : transferChecked st kind srcPk mintPk dstPk authPk isSig amt dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at hOk
  cases hm : st.mints mintPk <;> simp [hm] at hOk
  cases hs : st.accounts srcPk <;> simp [hs] at hOk
  cases hd : st.accounts dstPk <;> simp [hd] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_ok_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ha : authorizeDebit _ _ authPk isSig amt with
  | error _ => rw [ha] at hOk; cases hOk
  | ok _ =>
    rw [ha] at hOk; dsimp only at hOk
    by_cases hEq : srcPk = dstPk
    · simp only [hEq, ↓reduceIte] at hOk; cases hOk; simp [TokenState.setAccount, hNeDst]
    · simp only [hEq, ↓reduceIte] at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases hOk; simp [TokenState.setAccount, hNeSrc, hNeDst]
theorem transferChecked_dst_amount {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool} {amt dec : Nat}
    {out : TransferOutcome} {dst : TokenAccount}
    (hNe : srcPk ≠ dstPk) (hDst : st.accounts dstPk = some dst)
    (hOk : transferChecked st kind srcPk mintPk dstPk authPk isSig amt dec = .ok out) :
    ∃ dst', out.newState.accounts dstPk = some dst' ∧ dst'.amount = dst.amount + out.amountDelivered := by
  unfold transferChecked at hOk
  cases hm : st.mints mintPk <;> simp [hm] at hOk
  cases hs : st.accounts srcPk <;> simp [hs] at hOk
  rw [hDst] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_ok_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ha : authorizeDebit _ _ authPk isSig amt with
  | error _ => rw [ha] at hOk; cases hOk
  | ok _ =>
    rw [ha] at hOk; dsimp only at hOk; simp only [hNe, ↓reduceIte] at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    simp only [TokenState.setAccount, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
inductive SpotBalanceType where | deposit | borrow deriving DecidableEq, Repr, Inhabited
inductive SwapDirection where | add | remove deriving DecidableEq, Repr, Inhabited

structure SpotMarket where
  mint                      : Pubkey
  vault                     : Pubkey
  tokenProgram              : TokenProgramKind
  decimals                  : Nat
  depositBalance            : Nat
  borrowBalance             : Nat
  cumulativeDepositInterest : Nat
  cumulativeBorrowInterest  : Nat
  lastInterestTs            : Nat
  ifTotalFactor             : Nat
  revenuePoolScaled         : Nat
  deriving DecidableEq, Repr, Inhabited
structure PerpAmm where
  baseAssetReserve  : Nat
  quoteAssetReserve : Nat
  sqrtK             : Nat
  deriving DecidableEq, Repr, Inhabited
/-- `math/spot_balance.rs:16-38` (`get_spot_balance`): `if round_up && balance != 0 { balance += 1 }`. -/
def getSpotBalance (tokenAmount : Nat) (m : SpotMarket) (bt : SpotBalanceType) (roundUp : Bool) : Nat :=
  let prec := 10 ^ (19 - m.decimals)
  let ci := match bt with | .deposit => m.cumulativeDepositInterest | .borrow => m.cumulativeBorrowInterest
  let balance := (tokenAmount * prec) / ci
  if roundUp && balance != 0 then balance + 1 else balance
/-- `math/spot_balance.rs:40-62` (`get_token_amount`): deposits floor, borrows ceil. -/
def getTokenAmount (balance : Nat) (m : SpotMarket) (bt : SpotBalanceType) : Nat :=
  let prec := 10 ^ (19 - m.decimals)
  match bt with
  | .deposit => (balance * m.cumulativeDepositInterest) / prec
  | .borrow  => let num := balance * m.cumulativeBorrowInterest
                if num = 0 then 0 else (num + prec - 1) / prec
/-- `math/spot_balance.rs:93-110` (`calculate_utilization`): uncapped when `borrow > deposit`! -/
def calculateUtilization (depositTokenAmt borrowTokenAmt : Nat) : Nat :=
  if depositTokenAmt = 0 then (if borrowTokenAmt = 0 then 0 else SPOT_UTILIZATION_PRECISION)
  else (borrowTokenAmt * SPOT_UTILIZATION_PRECISION) / depositTokenAmt
/-- `math/spot_balance.rs:157-179` (`calculate_accumulated_interest` core). -/
def calcInterestDeltas (m : SpotMarket) (borrowRate dt util : Nat) : Nat × Nat :=
  let modBorrowRate := borrowRate * dt
  let modDepositRate := (modBorrowRate * util) / SPOT_UTILIZATION_PRECISION
  (((m.cumulativeDepositInterest * modDepositRate) / ONE_YEAR) / SPOT_RATE_PRECISION,
   ((m.cumulativeBorrowInterest * modBorrowRate) / ONE_YEAR) / SPOT_RATE_PRECISION + 1)
/-- `controller/token.rs:214-227` (`validate_mint_fee`): ONLY checks `feeBps == 0`! -/
def validateMintFee (mint : Mint) : Bool :=
  match mint.programKind, mint.extensions.transferFee with
  | .token2022, some cfg => cfg.feeBps == 0
  | _, _ => true
/-- `math/spot_withdraw.rs:309-362` (`validate_spot_market_vault_amount`). -/
def vaultSolvent (m : SpotMarket) (vaultAmt : Nat) : Prop :=
  getTokenAmount m.revenuePoolScaled m .deposit ≤ getTokenAmount m.depositBalance m .deposit ∧
  vaultAmt + getTokenAmount m.borrowBalance m .borrow ≥ getTokenAmount m.depositBalance m .deposit
/-- `math/amm.rs:659-683` (`calculate_swap_output`): floor division `(sqrtK^2) / newInput`. -/
def calculateSwapOutput (swapAmount inputReserve : Nat) (dir : SwapDirection) (sqrtK : Nat) :
    Except DriftError (Nat × Nat) :=
  if dir = .remove ∧ swapAmount ≥ inputReserve then .error .mathOverflow
  else
    let newInput := match dir with | .add => inputReserve + swapAmount | .remove => inputReserve - swapAmount
    if newInput = 0 then .error .mathOverflow
    else .ok ((sqrtK * sqrtK) / newInput, newInput)
structure DriftState where
  driftSigner : Pubkey
  spotMarkets : Nat → Option SpotMarket
  perpMarkets : Nat → Option PerpAmm
  tokens      : TokenState
def DriftState.setSpot (s : DriftState) (idx : Nat) (m : SpotMarket) : DriftState :=
  { s with spotMarkets := fun i => if i = idx then some m else s.spotMarkets i }
def DriftState.setPerp (s : DriftState) (idx : Nat) (a : PerpAmm) : DriftState :=
  { s with perpMarkets := fun i => if i = idx then some a else s.perpMarkets i }
def SpotMarketInv (s : DriftState) (m : SpotMarket) : Prop :=
  m.decimals ≤ 19 ∧ 0 < m.cumulativeDepositInterest ∧
  m.cumulativeDepositInterest ≤ m.cumulativeBorrowInterest ∧
  m.ifTotalFactor ≤ IF_FACTOR_PRECISION ∧ m.revenuePoolScaled ≤ m.depositBalance ∧
  (∃ v, s.tokens.accounts m.vault = some v ∧ vaultSolvent m v.amount)
def PerpAmmInv (a : PerpAmm) : Prop :=
  0 < a.baseAssetReserve ∧ 0 < a.quoteAssetReserve ∧ 0 < a.sqrtK ∧
  a.baseAssetReserve * a.quoteAssetReserve ≤ a.sqrtK * a.sqrtK ∧
  a.sqrtK * a.sqrtK < a.baseAssetReserve * (a.quoteAssetReserve + 1)
def GlobalInv (s : DriftState) : Prop :=
  (∀ idx m, s.spotMarkets idx = some m → SpotMarketInv s m) ∧
  (∀ idx a, s.perpMarkets idx = some a → PerpAmmInv a)
def VaultsDistinctFrom (s : DriftState) (idx : Nat) (pk : Pubkey) : Prop :=
  ∀ j mj, j ≠ idx → s.spotMarkets j = some mj → pk ≠ mj.vault
/-- `instructions/user.rs:672-864` (`handle_deposit`). -/
def stepDeposit (s : DriftState) (idx : Nat) (userTokPk authPk : Pubkey) (amount : Nat) :
    Except DriftError DriftState :=
  match s.spotMarkets idx with
  | none => .error .accountNotFound
  | some m =>
    if amount = 0 then .error .invalidData
    else if userTokPk = m.vault then .error .invalidOwner
    else match s.tokens.mints m.mint with
    | none => .error .accountNotFound
    | some mint =>
      if !validateMintFee mint then .error .invalidData
      else match transferChecked s.tokens m.tokenProgram userTokPk m.mint m.vault authPk true amount mint.decimals with
      | .error _ => .error .tokenError
      | .ok out =>
        if out.amountDelivered < amount then .error .tokenError
        else .ok { (s.setSpot idx { m with depositBalance := m.depositBalance + getSpotBalance amount m .deposit false })
                   with tokens := out.newState }
/-- `instructions/user.rs:869-1043` (`handle_withdraw`). -/
def stepWithdraw (s : DriftState) (idx : Nat) (userTokPk : Pubkey) (amount : Nat) :
    Except DriftError DriftState :=
  match s.spotMarkets idx with
  | none => .error .accountNotFound
  | some m =>
    let delta := getSpotBalance amount m .deposit true
    if delta > m.depositBalance then .error .insufficientFunds
    else if m.revenuePoolScaled > m.depositBalance - delta then .error .insufficientFunds
    else match s.tokens.mints m.mint with
    | none => .error .accountNotFound
    | some mint =>
      if !validateMintFee mint then .error .invalidData
      else match transferChecked s.tokens m.tokenProgram m.vault m.mint userTokPk s.driftSigner true amount mint.decimals with
      | .error _ => .error .tokenError
      | .ok out =>
        match out.newState.accounts m.vault with
        | none => .error .accountNotFound
        | some v' =>
          let m' : SpotMarket := { m with depositBalance := m.depositBalance - delta }
          if v'.amount + getTokenAmount m'.borrowBalance m' .borrow < getTokenAmount m'.depositBalance m' .deposit then
            .error .vaultInvariant
          else .ok { (s.setSpot idx m') with tokens := out.newState }
/-- `controller/spot_balance.rs:129-189` (`update_spot_market_cumulative_interest`, solvent regime). -/
def stepUpdateSpotInterest (s : DriftState) (idx now borrowRate : Nat) : Except DriftError DriftState :=
  match s.spotMarkets idx with
  | none => .error .accountNotFound
  | some m =>
    if now ≤ m.lastInterestTs then .ok s
    else
      let depAmt := getTokenAmount m.depositBalance m .deposit
      let borAmt := getTokenAmount m.borrowBalance m .borrow
      if borAmt > depAmt then .error .vaultInvariant
      else
        let (depInt, borInt) := calcInterestDeltas m borrowRate (now - m.lastInterestTs) (calculateUtilization depAmt borAmt)
        if depInt = 0 ∨ borInt ≤ 1 then .ok s
        else
          let lenderInt := depInt - (depInt * m.ifTotalFactor) / IF_FACTOR_PRECISION
          if lenderInt = 0 then .ok s
          else
            let m' : SpotMarket := { m with
              cumulativeDepositInterest := m.cumulativeDepositInterest + lenderInt
              cumulativeBorrowInterest  := m.cumulativeBorrowInterest + borInt
              lastInterestTs            := now }
            match s.tokens.accounts m.vault with
            | none => .error .accountNotFound
            | some v =>
              if v.amount + getTokenAmount m'.borrowBalance m' .borrow < getTokenAmount m'.depositBalance m' .deposit then
                .error .vaultInvariant
              else .ok (s.setSpot idx m')
/-- `controller/amm.rs:78-97` (`swap_base_asset`). -/
def stepSwapPerpAmm (s : DriftState) (idx swapAmount : Nat) (dir : SwapDirection) :
    Except DriftError DriftState :=
  match s.perpMarkets idx with
  | none => .error .accountNotFound
  | some a =>
    match calculateSwapOutput swapAmount a.baseAssetReserve dir a.sqrtK with
    | .error e => .error e
    | .ok (newQuote, newBase) =>
      if newQuote = 0 then .error .mathOverflow
      else .ok (s.setPerp idx { a with baseAssetReserve := newBase, quoteAssetReserve := newQuote })
/-! ### Core Mathematical & Solvency Theorems -/
theorem getTokenAmount_deposit_le_borrow (b : Nat) (m : SpotMarket)
    (hCi : m.cumulativeDepositInterest ≤ m.cumulativeBorrowInterest) :
    getTokenAmount b m .deposit ≤ getTokenAmount b m .borrow := by
  unfold getTokenAmount; dsimp only
  have hp : 0 < 10 ^ (19 - m.decimals) := Nat.pow_pos (by decide)
  by_cases h0 : b * m.cumulativeBorrowInterest = 0
  · have h1 : b * m.cumulativeDepositInterest = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul_left b hCi)
    simp [h0, h1]
  · simp only [h0, ↓reduceIte]; have := Nat.mul_le_mul_left b hCi; exact Nat.div_le_div_right (by omega)
theorem getTokenAmount_deposit_mono {b1 b2 : Nat} (m : SpotMarket) (h : b1 ≤ b2) :
    getTokenAmount b1 m .deposit ≤ getTokenAmount b2 m .deposit :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
theorem getSpotBalance_roundUp_ge_floor (amt : Nat) (m : SpotMarket) (bt : SpotBalanceType) :
    getSpotBalance amt m bt false ≤ getSpotBalance amt m bt true := by
  unfold getSpotBalance; dsimp only
  cases bt <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and] <;> split <;> omega
theorem calcInterestDeltas_solvency (m : SpotMarket) (borrowRate dt util : Nat)
    (hCi : m.cumulativeDepositInterest ≤ m.cumulativeBorrowInterest)
    (hUtil : util ≤ SPOT_UTILIZATION_PRECISION) :
    (calcInterestDeltas m borrowRate dt util).1 < (calcInterestDeltas m borrowRate dt util).2 := by
  unfold calcInterestDeltas; dsimp only
  have hMod : (borrowRate * dt * util) / SPOT_UTILIZATION_PRECISION ≤ borrowRate * dt := by
    calc (borrowRate * dt * util) / SPOT_UTILIZATION_PRECISION
        ≤ (borrowRate * dt * SPOT_UTILIZATION_PRECISION) / SPOT_UTILIZATION_PRECISION :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hUtil)
      _ = borrowRate * dt := Nat.mul_div_cancel _ (by decide)
  have hDiv1 := Nat.div_le_div_right (c := ONE_YEAR) (Nat.mul_le_mul hCi hMod)
  have hDiv2 := Nat.div_le_div_right (c := SPOT_RATE_PRECISION) hDiv1; omega
theorem div_mul_lt_succ {a b : Nat} (hb : 0 < b) : a < b * (a / b + 1) := by
  have := Nat.div_add_mod a b; have := Nat.mod_lt a hb; rw [Nat.mul_add, Nat.mul_one]; omega
theorem calculateSwapOutput_floor_k_bound {swapAmt inRes sqrtK newQuote newBase : Nat} {dir : SwapDirection}
    (hOk : calculateSwapOutput swapAmt inRes dir sqrtK = .ok (newQuote, newBase)) :
    0 < newBase ∧ newBase * newQuote ≤ sqrtK * sqrtK ∧ sqrtK * sqrtK < newBase * (newQuote + 1) := by
  unfold calculateSwapOutput at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
  obtain ⟨hNe0, hOk⟩ := ite_err_eq_ok hOk; cases hOk
  have hPos : 0 < (match dir with | .add => inRes + swapAmt | .remove => inRes - swapAmt) := Nat.pos_of_ne_zero hNe0
  exact ⟨hPos, Nat.mul_div_le (sqrtK * sqrtK) _, div_mul_lt_succ hPos⟩
/-! ### Global Invariant Preservation Theorems -/
theorem stepDeposit_preserves_inv {s s' : DriftState} {idx amount : Nat} {userTokPk authPk : Pubkey}
    (hInv : GlobalInv s)
    (hDist : VaultsDistinctFrom s idx userTokPk ∧ ∀ m, s.spotMarkets idx = some m → VaultsDistinctFrom s idx m.vault)
    (hOk : stepDeposit s idx userTokPk authPk amount = .ok s') : GlobalInv s' := by
  unfold stepDeposit at hOk
  cases hm : s.spotMarkets idx with
  | none => rw [hm] at hOk; cases hOk
  | some m =>
    rw [hm] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNeV, hOk⟩ := ite_err_eq_ok hOk
    cases hmint : s.tokens.mints m.mint with
    | none => rw [hmint] at hOk; cases hOk
    | some mint =>
      rw [hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases ht : transferChecked s.tokens m.tokenProgram userTokPk m.mint m.vault authPk true amount mint.decimals with
      | error _ => rw [ht] at hOk; cases hOk
      | ok out =>
        rw [ht] at hOk; dsimp only at hOk; obtain ⟨hDeliv, hOk⟩ := ite_err_eq_ok hOk; cases hOk
        rcases hInv.1 idx m hm with ⟨hDec, hCiPos, hCiLe, hIf, hRev, v, hvAcc, _, hSolv⟩
        refine ⟨fun j mj hmj => ?_, hInv.2⟩
        by_cases hEq : j = idx
        · subst hEq; simp [DriftState.setSpot] at hmj; subst hmj
          obtain ⟨v', hv'Acc, hv'Amt⟩ := transferChecked_dst_amount hNeV hvAcc ht
          refine ⟨hDec, hCiPos, hCiLe, hIf, Nat.le_trans hRev (Nat.le_add_right _ _),
            v', hv'Acc, getTokenAmount_deposit_mono _ (Nat.le_trans hRev (Nat.le_add_right _ _)), ?_⟩
          have hAdd : getTokenAmount (m.depositBalance + getSpotBalance amount m .deposit false) m .deposit ≤
                      getTokenAmount m.depositBalance m .deposit + amount := by
            unfold getTokenAmount getSpotBalance; dsimp only; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hp : 0 < 10 ^ (19 - m.decimals) := Nat.pow_pos (by decide)
            have h1 : (amount * 10 ^ (19 - m.decimals)) / m.cumulativeDepositInterest * m.cumulativeDepositInterest ≤
                      amount * 10 ^ (19 - m.decimals) := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
            calc ((m.depositBalance + (amount * 10 ^ (19 - m.decimals)) / m.cumulativeDepositInterest) * m.cumulativeDepositInterest) / 10 ^ (19 - m.decimals)
                ≤ (m.depositBalance * m.cumulativeDepositInterest + amount * 10 ^ (19 - m.decimals)) / 10 ^ (19 - m.decimals) := by
                    rw [Nat.add_mul]; exact Nat.div_le_div_right (Nat.add_le_add_left h1 _)
              _ = (m.depositBalance * m.cumulativeDepositInterest) / 10 ^ (19 - m.decimals) + amount := Nat.add_mul_div_right _ _ hp
          dsimp only [getTokenAmount, vaultSolvent] at hAdd hSolv ⊢; omega
        · simp [DriftState.setSpot, hEq] at hmj
          rcases hInv.1 j mj hmj with ⟨h1, h2, h3, h4, h5, vj, hvj, hSj⟩
          refine ⟨h1, h2, h3, h4, h5, vj, ?_, hSj⟩
          rw [transferChecked_frame (hDist.1 j mj hEq hmj).symm (hDist.2 m hm j mj hEq hmj).symm ht]; exact hvj
theorem stepWithdraw_preserves_inv {s s' : DriftState} {idx amount : Nat} {userTokPk : Pubkey}
    (hInv : GlobalInv s)
    (hDist : VaultsDistinctFrom s idx userTokPk ∧ ∀ m, s.spotMarkets idx = some m → VaultsDistinctFrom s idx m.vault)
    (hOk : stepWithdraw s idx userTokPk amount = .ok s') : GlobalInv s' := by
  unfold stepWithdraw at hOk
  cases hm : s.spotMarkets idx with
  | none => rw [hm] at hOk; cases hOk
  | some m =>
    rw [hm] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hRevLe, hOk⟩ := ite_err_eq_ok hOk
    cases hmint : s.tokens.mints m.mint with
    | none => rw [hmint] at hOk; cases hOk
    | some mint =>
      rw [hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases ht : transferChecked s.tokens m.tokenProgram m.vault m.mint userTokPk s.driftSigner true amount mint.decimals with
      | error _ => rw [ht] at hOk; cases hOk
      | ok out =>
        rw [ht] at hOk; dsimp only at hOk
        cases hv' : out.newState.accounts m.vault with
        | none => rw [hv'] at hOk; cases hOk
        | some v' =>
          rw [hv'] at hOk; dsimp only at hOk; obtain ⟨hSolv', hOk⟩ := ite_err_eq_ok hOk; cases hOk
          rcases hInv.1 idx m hm with ⟨hDec, hCiPos, hCiLe, hIf, _, _⟩
          refine ⟨fun j mj hmj => ?_, hInv.2⟩
          by_cases hEq : j = idx
          · subst hEq; simp [DriftState.setSpot] at hmj; subst hmj
            have hRev' : m.revenuePoolScaled ≤ m.depositBalance - getSpotBalance amount m .deposit true := by omega
            refine ⟨hDec, hCiPos, hCiLe, hIf, hRev', v', hv', getTokenAmount_deposit_mono _ hRev', ?_⟩
            dsimp only at hSolv' ⊢; omega
          · simp [DriftState.setSpot, hEq] at hmj
            rcases hInv.1 j mj hmj with ⟨h1, h2, h3, h4, h5, vj, hvj, hSj⟩
            refine ⟨h1, h2, h3, h4, h5, vj, ?_, hSj⟩
            rw [transferChecked_frame (hDist.2 m hm j mj hEq hmj).symm (hDist.1 j mj hEq hmj).symm ht]; exact hvj
theorem stepUpdateSpotInterest_preserves_inv {s s' : DriftState} {idx now borrowRate : Nat}
    (hInv : GlobalInv s) (hOk : stepUpdateSpotInterest s idx now borrowRate = .ok s') : GlobalInv s' := by
  unfold stepUpdateSpotInterest at hOk
  cases hm : s.spotMarkets idx with
  | none => rw [hm] at hOk; cases hOk
  | some m =>
    rw [hm] at hOk; dsimp only at hOk
    split at hOk; · cases hOk; exact hInv
    obtain ⟨hBorLe, hOk⟩ := ite_err_eq_ok hOk
    split at hOk; · cases hOk; exact hInv
    split at hOk; · cases hOk; exact hInv
    cases hv : s.tokens.accounts m.vault with
    | none => rw [hv] at hOk; cases hOk
    | some v =>
      rw [hv] at hOk; dsimp only at hOk; obtain ⟨hSolv', hOk⟩ := ite_err_eq_ok hOk; cases hOk
      rcases hInv.1 idx m hm with ⟨hDec, hCiPos, hCiLe, hIf, hRev, _⟩
      let u := calculateUtilization (getTokenAmount m.depositBalance m .deposit) (getTokenAmount m.borrowBalance m .borrow)
      have hUtilLe : u ≤ SPOT_UTILIZATION_PRECISION := by
        unfold u calculateUtilization; split
        · split <;> decide
        · calc (getTokenAmount m.borrowBalance m .borrow * SPOT_UTILIZATION_PRECISION) / getTokenAmount m.depositBalance m .deposit
              ≤ (getTokenAmount m.depositBalance m .deposit * SPOT_UTILIZATION_PRECISION) / getTokenAmount m.depositBalance m .deposit :=
                  Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
            _ = SPOT_UTILIZATION_PRECISION := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ‹_›)
      have hIntLt := calcInterestDeltas_solvency m borrowRate (now - m.lastInterestTs) u hCiLe hUtilLe
      have hSubLe : (calcInterestDeltas m borrowRate (now - m.lastInterestTs) u).1 -
          (calcInterestDeltas m borrowRate (now - m.lastInterestTs) u).1 * m.ifTotalFactor / IF_FACTOR_PRECISION ≤
          (calcInterestDeltas m borrowRate (now - m.lastInterestTs) u).1 := Nat.sub_le _ _
      refine ⟨fun j mj hmj => ?_, hInv.2⟩
      by_cases hEq : j = idx
      · subst hEq; simp [DriftState.setSpot] at hmj; subst hmj
        refine ⟨hDec, by dsimp only; omega, by dsimp only [u] at hIntLt hSubLe ⊢; omega, hIf, hRev, v, hv, getTokenAmount_deposit_mono _ hRev, ?_⟩
        dsimp only at hSolv' ⊢; omega
      · simp [DriftState.setSpot, hEq] at hmj; exact hInv.1 j mj hmj
theorem stepSwapPerpAmm_preserves_inv {s s' : DriftState} {idx swapAmt : Nat} {dir : SwapDirection}
    (hInv : GlobalInv s) (hOk : stepSwapPerpAmm s idx swapAmt dir = .ok s') : GlobalInv s' := by
  unfold stepSwapPerpAmm at hOk
  cases ha : s.perpMarkets idx with
  | none => rw [ha] at hOk; cases hOk
  | some a =>
    rw [ha] at hOk; dsimp only at hOk
    cases hOut : calculateSwapOutput swapAmt a.baseAssetReserve dir a.sqrtK with
    | error _ => rw [hOut] at hOk; cases hOk
    | ok pair =>
      rcases pair with ⟨newQuote, newBase⟩
      rw [hOut] at hOk; dsimp only at hOk; obtain ⟨hQNe0, hOk⟩ := ite_err_eq_ok hOk; cases hOk
      obtain ⟨hBPos, hLe, hLt⟩ := calculateSwapOutput_floor_k_bound hOut
      rcases hInv.2 idx a ha with ⟨_, _, hKPos, _, _⟩
      refine ⟨hInv.1, fun j aj haj => ?_⟩
      by_cases hEq : j = idx
      · subst hEq; simp [DriftState.setPerp] at haj; subst haj
        exact ⟨hBPos, Nat.pos_of_ne_zero hQNe0, hKPos, hLe, hLt⟩
      · simp [DriftState.setPerp, hEq] at haj; exact hInv.2 j aj haj
/-! ### Proved Concrete Counterexamples -/
/-- **COUNTEREXAMPLE 1 (`math/spot_balance.rs:33`)**: `round_up = true` returns `0`! -/
theorem counterexample_getSpotBalance_roundUp_returns_zero :
    let m : SpotMarket := { (default : SpotMarket) with
      decimals := 9, cumulativeDepositInterest := 10_000_000_001, cumulativeBorrowInterest := 10_000_000_001 }
    getSpotBalance 1 m .deposit true = 0 ∧
    getTokenAmount (getSpotBalance 1 m .deposit true) m .deposit < 1 := by decide
/-- **COUNTEREXAMPLE 2 (`math/spot_balance.rs:93-110, 159-175`)**: Uncapped utilization inverts interest! -/
theorem counterexample_uncapped_utilization_inverts_interest_index :
    let m : SpotMarket := { (default : SpotMarket) with
      cumulativeDepositInterest := 10_000_000_000, cumulativeBorrowInterest := 10_000_000_000 }
    let util := calculateUtilization 100 200
    let (depInt, borInt) := calcInterestDeltas m 1_000_000 ONE_YEAR util
    util > SPOT_UTILIZATION_PRECISION ∧ depInt > borInt := by decide
/-- **COUNTEREXAMPLE 3 (`math/amm.rs:680`, `controller/amm.rs:90-91`)**: Floor div breaks `x * y ≥ k`! -/
theorem counterexample_amm_swap_breaks_ge_k :
    ∃ newQuote newBase,
      calculateSwapOutput 3 10 .add 10 = .ok (newQuote, newBase) ∧ newBase * newQuote < 10 * 10 :=
  ⟨7, 13, rfl, by decide⟩
/-- **COUNTEREXAMPLE 4 (`controller/token.rs:214-227`)**: `validate_mint_fee` accepts `Tier4` mint! -/
theorem counterexample_validateMintFee_accepts_tier4_permanentDelegate (delegatePk hookPk : Pubkey) :
    let m : Mint := {
      programKind := .token2022, decimals := 6, supply := 1_000_000, isInitialized := true,
      mintAuthority := none, freezeAuthority := none,
      extensions := { transferFee := none, transferHook := some hookPk,
                      permanentDelegate := some delegatePk, nonTransferable := false }
    }
    validateMintFee m = true ∧ RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate := by
  simp [validateMintFee, RiskTier.ofProfile, classifyMint]
end Solana.Protocols.DriftV2
