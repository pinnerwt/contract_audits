/-
  Solana/Protocols/KaminoVaults/Global.lean — Kamino Vaults (`kvault`) Formal Model
  Program ID: `KvauGMspG5k6rtzrqqn7WNn3oZdyKqLKwK2XWQ8FLjd` (`program_id.rs:16-17`)
  Profile: `Cargo.toml:5-12` (`overflow-checks = true`, `fixed` debug-assertions = true).
  Instantiates `Solana.Ecosystem.FirstPrinciples` for all 3 Universal Laws:
    1. `NoRiskFreeExtraction`  2. `GlobalVaultSolvency`  3. `VaultLiveness`
  Plus 2 concrete Token-2022 TransferFee counterexamples (`handler_init_vault.rs:63-75`,
  `vault_checks.rs:124-128`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.KaminoVaults
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
abbrev INITIAL_DEPOSIT_AMOUNT : Nat := 1000         -- `utils/consts.rs:27`
abbrev FULL_BPS : Nat := 10000                      -- `kamino_lending::utils::FULL_BPS`
abbrev MAX_MGMT_FEE_BPS : Nat := 1000               -- `utils/consts.rs:17`
abbrev SECONDS_PER_YEAR_CEIL : Nat := 31556926      -- `utils/consts.rs:19`
theorem ite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError} {k : RuntimeResult α} {v : α} (h : (if P then Except.error e else k) = Except.ok v) : ¬P ∧ k = Except.ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩
def divCeil (num den : Nat) : Nat := if den = 0 then 0 else (num + den - 1) / den
theorem divCeil_mul_ge {num den : Nat} (hDen : den > 0) : divCeil num den * den ≥ num := by
  have hne : den ≠ 0 := Nat.ne_of_gt hDen; simp only [divCeil, hne, ↓reduceIte]; have h1 := Nat.div_add_mod (num + den - 1) den; have h2 := Nat.mod_lt (num + den - 1) hDen
  rw [Nat.mul_comm] at h1; omega
def mintTransferFee (m : Mint) (amt : Nat) : Nat :=
  match m.programKind, m.extensions.transferFee with
  | .token2022, some cfg => Nat.min ((amt * cfg.feeBps) / FULL_BPS) cfg.maxFee
  | _, _ => 0
theorem mintTransferFee_safe_zero {m : Mint} (h : isSafeMint m) (amt : Nat) : mintTransferFee m amt = 0 := by
  unfold mintTransferFee; rcases h with hSpl | ⟨hFee, _, _, _⟩
  · simp [hSpl]
  · cases m.programKind <;> simp [hFee]

/-! ### 1. Vault State & Verbatim Math (`state/vault_state.rs`, `operations/vault_operations.rs`) -/
structure KvaultWorld where
  vaultTokenMint : Mint
  tokenAvailable : Nat
  availableCrankFunds : Nat
  rewardsAvailable : Nat
  actualTokenVaultBal : Nat
  sharesIssued : Nat
  attackerShares : Nat
  attackerTokens : Nat
  otherShares : Nat
  pendingFees : Nat
  prevAum : Nat
  mgmtFeeBps : Nat
  perfFeeBps : Nat
  lastFeeTs : Nat
  investedCtokens : Nat
  actualCtokenVaultBal : Nat
  exchangeRateNum : Nat
  exchangeRateDen : Nat
  minWithdrawAmount : Nat
  withdrawalPenaltyBps : Nat
  withdrawalPenaltyLamports : Nat
  deriving Repr
def investedLiquidity (w : KvaultWorld) : Nat := (w.investedCtokens * w.exchangeRateNum) / w.exchangeRateDen
def totalHoldings (w : KvaultWorld) : Nat := w.tokenAvailable + investedLiquidity w
def currentAum (w : KvaultWorld) : Nat := totalHoldings w - w.pendingFees
def computeAum (w : KvaultWorld) : Option Nat :=
  if totalHoldings w < w.pendingFees then none else some (totalHoldings w - w.pendingFees)
/-- `vault_operations.rs:847-913`: `charge_fees` fee delta, capped at `new_aum`. -/
def feeDelta (w : KvaultWorld) (ts : Nat) : Nat :=
  if w.lastFeeTs = 0 then 0
  else
    let secs := ts - w.lastFeeTs; let newAum := (computeAum w).getD 0; let mgmt := if secs = 0 then 0 else (w.prevAum * w.mgmtFeeBps * secs) / (FULL_BPS * SECONDS_PER_YEAR_CEIL); let perf := ((newAum - w.prevAum) * w.perfFeeBps) / FULL_BPS
    Nat.min (mgmt + perf) newAum
def applyChargeFees (w : KvaultWorld) (ts : Nat) : KvaultWorld :=
  { w with
    pendingFees := w.pendingFees + feeDelta w ts
    prevAum := if w.lastFeeTs = 0 then w.prevAum else (computeAum w).getD 0 - feeDelta w ts
    lastFeeTs := ts }
theorem feeDelta_le_aum (w : KvaultWorld) (ts : Nat) (h : totalHoldings w ≥ w.pendingFees) : feeDelta w ts ≤ currentAum w := by
  unfold feeDelta; split
  · exact Nat.zero_le _
  · have hGet : (computeAum w).getD 0 = currentAum w := by unfold computeAum currentAum; simp [Nat.not_lt.mpr h]
    rw [hGet]; exact Nat.min_le_right _ _
theorem computeAum_applyChargeFees (w : KvaultWorld) (ts : Nat) (h : totalHoldings w ≥ w.pendingFees) : computeAum (applyChargeFees w ts) = some (totalHoldings w - (w.pendingFees + feeDelta w ts)) := by
  have hFd := feeDelta_le_aum w ts h
  have hLe : w.pendingFees + feeDelta w ts ≤ totalHoldings w := by unfold currentAum at hFd; omega
  unfold computeAum; have hEq : totalHoldings (applyChargeFees w ts) = totalHoldings w := rfl
  rw [hEq]; dsimp only [applyChargeFees]; simp [Nat.not_lt.mpr hLe]
def getSharesToMint (aum maxTokens sharesIssued : Nat) : Nat :=
  if sharesIssued = 0 then maxTokens else if aum = 0 then 0 else (sharesIssued * maxTokens) / aum
def computeDepositTokens (sharesIssued aum sharesToMint : Nat) : Nat :=
  if sharesIssued = 0 then sharesToMint else divCeil (aum * sharesToMint) sharesIssued
def computeWithdrawGross (sharesIssued aum shares : Nat) : Nat :=
  if sharesIssued = 0 then 0 else if sharesIssued = shares then aum else (aum * shares) / sharesIssued
def calculateSharesToBurn (amount sharesIssued aum maxShares : Nat) : Nat :=
  if aum = 0 then 0 else Nat.min (divCeil (amount * sharesIssued) aum) maxShares

/-! ### 2. Verbatim Instruction Transitions -/
/-- `handler_init_vault.rs:17-76`: NO post-transfer balance check on `token_vault`! -/
def stepInitVault (m : Mint) (initTs : Nat) : KvaultWorld :=
  { vaultTokenMint := m, tokenAvailable := INITIAL_DEPOSIT_AMOUNT, availableCrankFunds := 0, rewardsAvailable := 0, actualTokenVaultBal := INITIAL_DEPOSIT_AMOUNT - mintTransferFee m INITIAL_DEPOSIT_AMOUNT, sharesIssued := INITIAL_DEPOSIT_AMOUNT, attackerShares := 0, attackerTokens := 1000000, otherShares := INITIAL_DEPOSIT_AMOUNT, pendingFees := 0, prevAum := INITIAL_DEPOSIT_AMOUNT, mgmtFeeBps := 0, perfFeeBps := 0, lastFeeTs := initTs, investedCtokens := 0, actualCtokenVaultBal := 0, exchangeRateNum := 1, exchangeRateDen := 1, minWithdrawAmount := 0, withdrawalPenaltyBps := 0, withdrawalPenaltyLamports := 0 }
/-- `handler_deposit.rs:18-121` + `vault_operations.rs:50-140`. -/
def stepDeposit (w : KvaultWorld) (maxAmount minSharesOut crankFunds ts : Nat) (reservesMatched : Bool) : RuntimeResult KvaultWorld :=
  if maxAmount = 0 ∨ !reservesMatched ∨ maxAmount < crankFunds then .error (.ProgramError 6000)
  else
    let w1 := applyChargeFees w ts
    match computeAum w1 with
    | none => .error (.ProgramError 6001)
    | some aum =>
      if aum = 0 then .error (.ProgramError 6002)
      else
        let sh := getSharesToMint aum (maxAmount - crankFunds) w1.sharesIssued; let tok := computeDepositTokens w1.sharesIssued aum sh; let tot := tok + crankFunds
        if sh = 0 ∨ sh < minSharesOut ∨ tot > maxAmount ∨ tot > w1.attackerTokens then .error (.ProgramError 6003)
        else
          let rcvd := tot - mintTransferFee w1.vaultTokenMint tot
          if rcvd ≠ tot then .error (.ProgramError 6005)
          else .ok { w1 with tokenAvailable := w1.tokenAvailable + tok, availableCrankFunds := w1.availableCrankFunds + crankFunds, actualTokenVaultBal := w1.actualTokenVaultBal + rcvd, sharesIssued := w1.sharesIssued + sh, attackerShares := w1.attackerShares + sh, attackerTokens := w1.attackerTokens - tot, prevAum := aum + tok }
/-- `handler_withdraw.rs:180-405` + `vault_operations.rs:180-357`. -/
def stepWithdrawAvailable (w : KvaultWorld) (reqShares ts : Nat) (reservesMatched : Bool) : RuntimeResult KvaultWorld :=
  let shAmt := Nat.min reqShares w.attackerShares
  if !reservesMatched ∨ shAmt = 0 then .error (.ProgramError 6010)
  else
    let w1 := applyChargeFees w ts
    match computeAum w1 with
    | none => .error (.ProgramError 6001)
    | some aum =>
      let gross := computeWithdrawGross w1.sharesIssued aum shAmt; let pen := Nat.max (divCeil (gross * w1.withdrawalPenaltyBps) FULL_BPS) w1.withdrawalPenaltyLamports
      if aum = 0 ∨ gross = 0 ∨ pen ≥ gross then .error (.ProgramError 6012)
      else
        let avail := Nat.min w1.tokenAvailable (gross - pen); let burn := calculateSharesToBurn (avail + pen) w1.sharesIssued aum shAmt
        if avail ≤ w1.minWithdrawAmount ∨ burn = 0 ∨ w1.actualTokenVaultBal < avail then .error (.ProgramError 6013)
        else
          let uRec := avail - mintTransferFee w1.vaultTokenMint avail
          if uRec ≠ avail then .error (.ProgramError 6015)
          else .ok { w1 with tokenAvailable := w1.tokenAvailable - avail, actualTokenVaultBal := w1.actualTokenVaultBal - avail, sharesIssued := w1.sharesIssued - burn, attackerShares := w1.attackerShares - burn, attackerTokens := w1.attackerTokens + uRec, prevAum := aum - avail }
/-- `handler_invest.rs:29-184` + `vault_operations.rs:538-693` (Add with rounding-loss cover). -/
def stepInvestAdd (w : KvaultWorld) (ctokensMinted ts : Nat) (reservesMatched : Bool) : RuntimeResult KvaultWorld :=
  if !reservesMatched ∨ ctokensMinted = 0 then .error (.ProgramError 6020)
  else
    let w1 := applyChargeFees w ts
    match computeAum w1 with
    | none => .error (.ProgramError 6001)
    | some aumBefore =>
      let lf := (ctokensMinted * w1.exchangeRateNum) / w1.exchangeRateDen; let lc := divCeil (ctokensMinted * w1.exchangeRateNum) w1.exchangeRateDen; let rl := lc - lf
      if w1.tokenAvailable < lf ∨ w1.attackerTokens < rl ∨ w1.actualTokenVaultBal + rl < lc
          ∨ mintTransferFee w1.vaultTokenMint rl ≠ 0 then .error (.ProgramError 6021)
      else
        let w2 : KvaultWorld := { w1 with tokenAvailable := w1.tokenAvailable - lf, actualTokenVaultBal := w1.actualTokenVaultBal + rl - lc, investedCtokens := w1.investedCtokens + ctokensMinted, actualCtokenVaultBal := w1.actualCtokenVaultBal + ctokensMinted, attackerTokens := w1.attackerTokens - rl }
        if totalHoldings w2 < totalHoldings w1 ∨ currentAum w2 < aumBefore then .error (.ProgramError 6022)
        else .ok w2
/-- `handler_withdraw_pending_fees.rs:21-138` (admin-only). -/
def stepWithdrawPendingFees (w : KvaultWorld) (ts : Nat) (isAdmin reservesMatched : Bool) : RuntimeResult KvaultWorld :=
  if !isAdmin ∨ !reservesMatched then .error (.ProgramError 6030)
  else
    let w1 := applyChargeFees w ts; let amt := Nat.min w1.tokenAvailable w1.pendingFees
    if w1.actualTokenVaultBal < amt ∨ mintTransferFee w1.vaultTokenMint amt ≠ 0 then .error (.ProgramError 6031)
    else .ok { w1 with tokenAvailable := w1.tokenAvailable - amt, actualTokenVaultBal := w1.actualTokenVaultBal - amt, pendingFees := w1.pendingFees - amt }
/-- `handler_topup_rewards.rs:9-54` (permissionless). -/
def stepTopupRewards (w : KvaultWorld) (amt : Nat) : RuntimeResult KvaultWorld :=
  if amt = 0 ∨ w.attackerTokens < amt ∨ mintTransferFee w.vaultTokenMint amt ≠ 0 then .error (.ProgramError 6040)
  else .ok { w with rewardsAvailable := w.rewardsAvailable + amt, actualTokenVaultBal := w.actualTokenVaultBal + amt, attackerTokens := w.attackerTokens - amt }
inductive KvaultAction where
  | deposit (maxAmount minSharesOut crankFunds ts : Nat) (reservesMatched : Bool)
  | withdrawAvail (reqShares ts : Nat) (reservesMatched : Bool)
  | investAdd (ctokensMinted ts : Nat) (reservesMatched : Bool)
  | withdrawFees (ts : Nat) (isAdmin reservesMatched : Bool)
  | topupRewards (amt : Nat)
def kvaultStep (w : KvaultWorld) : KvaultAction → RuntimeResult KvaultWorld
  | .deposit m ms c ts r   => stepDeposit w m ms c ts r
  | .withdrawAvail s ts r  => stepWithdrawAvailable w s ts r
  | .investAdd c ts r      => stepInvestAdd w c ts r
  | .withdrawFees ts adm r => stepWithdrawPendingFees w ts adm r
  | .topupRewards amt      => stepTopupRewards w amt
def kvaultIsPermissionless : KvaultAction → Prop
  | .withdrawFees _ _ _ => False
  | _                   => True

/-! ### 3. Inductive Invariant & Core Share-Valuation Theorems -/
def GlobalInv (w : KvaultWorld) : Prop :=
  isSafeMint w.vaultTokenMint ∧ w.exchangeRateDen > 0 ∧
  w.sharesIssued = w.attackerShares + w.otherShares ∧ w.otherShares ≥ 1000 ∧
  w.actualTokenVaultBal ≥ w.tokenAvailable + w.availableCrankFunds + w.rewardsAvailable ∧
  w.actualCtokenVaultBal ≥ w.investedCtokens ∧ totalHoldings w ≥ w.pendingFees ∧
  w.mgmtFeeBps ≤ MAX_MGMT_FEE_BPS ∧ w.perfFeeBps ≤ FULL_BPS
def kvaultInit (w : KvaultWorld) : Prop := ∃ m ts, isSafeMint m ∧ w = stepInitVault m ts
def attackerNetValue (w : KvaultWorld) : Nat := w.attackerTokens + (w.attackerShares * currentAum w) / w.sharesIssued
theorem deposit_share_value_no_gain {aum S a ds dt : Nat} (hS : S > 0) (ha : a ≤ S) (hCeil : dt * S ≥ aum * ds) : ((a + ds) * (aum + dt)) / (S + ds) ≤ (a * aum) / S + dt := by
  have hDen : S + ds > 0 := by omega
  have hDiff : (S - a) * (aum * ds) ≤ (S - a) * (dt * S) := Nat.mul_le_mul_left _ hCeil
  have hSa : S = (S - a) + a := by omega
  have hCross : (a + ds) * (aum + dt) * S ≤ (a * aum + dt * S) * (S + ds) := by
    have hL1 : ds * aum * S = (S - a) * (aum * ds) + a * (aum * ds) := by
      calc ds * aum * S = ((S - a) + a) * (aum * ds) := by rw [← hSa, Nat.mul_comm ds aum, Nat.mul_comm]
        _ = (S - a) * (aum * ds) + a * (aum * ds) := Nat.add_mul _ _ _
    have hL2 : (a + ds) * (aum + dt) * S = a * aum * S + a * dt * S + ds * aum * S + ds * dt * S := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    have hR1 : dt * S * S = (S - a) * (dt * S) + a * (dt * S) := by
      calc dt * S * S = ((S - a) + a) * (dt * S) := by rw [← hSa, Nat.mul_comm]
        _ = (S - a) * (dt * S) + a * (dt * S) := Nat.add_mul _ _ _
    have hR2 : (a * aum + dt * S) * (S + ds) = a * aum * S + a * aum * ds + dt * S * S + dt * S * ds := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    have h3 : ds * dt * S = dt * S * ds := by rw [Nat.mul_comm ds dt, Nat.mul_assoc, Nat.mul_comm ds S, ← Nat.mul_assoc]
    have h4 : a * (dt * S) = a * dt * S := (Nat.mul_assoc a dt S).symm; have h5 : a * (aum * ds) = a * aum * ds := (Nat.mul_assoc a aum ds).symm
    omega
  rw [Nat.div_le_iff_le_mul_add_pred hDen, Nat.mul_comm (S + ds)]
  have hMod := Nat.div_add_mod (a * aum) S; have hRem := Nat.mod_lt (a * aum) hS
  have hQ : ((a * aum) / S) * S + (S - 1) ≥ a * aum := by rw [Nat.mul_comm] at hMod; omega
  have hMul := Nat.mul_le_mul_right (S + ds) hQ
  have h5 : (S - 1) * (S + ds) ≤ (S + ds - 1) * S := by
    calc (S - 1) * (S + ds) = S * (S + ds) - (S + ds) := by rw [Nat.sub_mul, Nat.one_mul]
      _ ≤ S * (S + ds) - S := Nat.sub_le_sub_left (by omega) _
      _ = (S + ds - 1) * S := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
  have hStep : (((a * aum) / S + dt) * (S + ds) + (S + ds - 1)) * S ≥ (a * aum + dt * S) * (S + ds) := by
    have hA : (a * aum + dt * S) * (S + ds) = (a * aum) * (S + ds) + dt * S * (S + ds) := Nat.add_mul _ _ _
    have hB : (((a * aum) / S + dt) * (S + ds) + (S + ds - 1)) * S = ((a * aum) / S) * S * (S + ds) + dt * S * (S + ds) + (S + ds - 1) * S := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    rw [Nat.add_mul] at hMul; omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hCross hStep) hS
theorem withdraw_share_value_no_gain {aum S a avail pen amt burn : Nat} (hS : S > 0) (hAum : aum > 0) (ha : a ≤ S) (hAmt : amt ≤ a) (hGross : avail + pen ≤ (aum * amt) / S) (hBurnDef : burn = Nat.min (divCeil ((avail + pen) * S) aum) amt) (hRemPos : S - burn > 0) : avail + ((a - burn) * (aum - avail)) / (S - burn) ≤ (a * aum) / S := by
  have hBurnLeA : burn ≤ a := Nat.le_trans (by rw [hBurnDef]; exact Nat.min_le_right _ _) hAmt
  have hAvailLeAum : avail ≤ aum := by
    have h1 := Nat.div_le_div_right (c := S) (Nat.mul_le_mul_left aum (Nat.le_trans hAmt ha))
    rw [Nat.mul_div_cancel aum hS] at h1; omega
  have hBurnCeil : burn * aum ≥ (avail + pen) * S := by
    rw [hBurnDef]; by_cases hle : divCeil ((avail + pen) * S) aum ≤ amt
    · simp only [Nat.min_def, hle, ↓reduceIte]; exact divCeil_mul_ge hAum
    · simp only [Nat.min_def, hle, ↓reduceIte]
      have h1 : (aum * amt) / S * S ≤ aum * amt := Nat.div_mul_le_self (aum * amt) S; have h2 := Nat.mul_le_mul_right S hGross; rw [Nat.mul_comm amt aum]; omega
  have hDiff : burn * aum ≥ avail * S := by rw [Nat.add_mul] at hBurnCeil; omega
  have hNum : (avail * (S - burn) + (a - burn) * (aum - avail)) * S ≤ a * aum * (S - burn) := by
    have h1 := Nat.mul_le_mul_left (S - a) hDiff
    have hSa : S = (S - a) + a := by omega
    have hSb : S - burn = (S - a) + (a - burn) := by omega
    rw [hSb]
    calc (avail * ((S - a) + (a - burn)) + (a - burn) * (aum - avail)) * S
        = (avail * (S - a) + (a - burn) * aum) * S := by
            have : avail * ((S - a) + (a - burn)) + (a - burn) * (aum - avail) = avail * (S - a) + (a - burn) * aum := by rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm avail (a - burn), ← Nat.mul_add, Nat.add_comm avail (aum - avail), Nat.sub_add_cancel hAvailLeAum]
            rw [this]
      _ = (S - a) * (avail * S) + (a - burn) * aum * S := by rw [Nat.add_mul, Nat.mul_comm avail (S - a), Nat.mul_assoc]
      _ ≤ (S - a) * (burn * aum) + (a - burn) * aum * S := Nat.add_le_add_right h1 _
      _ = (S - a) * (burn * aum) + (a - burn) * aum * ((S - a) + a) := by rw [← hSa]
      _ = a * aum * ((S - a) + (a - burn)) := by
            have hAb : burn + (a - burn) = a := by omega
            calc (S - a) * (burn * aum) + (a - burn) * aum * ((S - a) + a)
                = ((S - a) * (burn + (a - burn)) + (a - burn) * a) * aum := by
                    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega
              _ = a * aum * ((S - a) + (a - burn)) := by rw [hAb]; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
  have hDiv : avail + ((a - burn) * (aum - avail)) / (S - burn) = (avail * (S - burn) + (a - burn) * (aum - avail)) / (S - burn) := by rw [Nat.add_comm (avail * (S - burn)), Nat.add_mul_div_right _ _ hRemPos, Nat.add_comm]
  rw [hDiv]; have hTarget := Nat.div_le_div_right (c := S * (S - burn)) hNum
  have hQ1 : (avail * (S - burn) + (a - burn) * (aum - avail)) * S / (S * (S - burn)) = (avail * (S - burn) + (a - burn) * (aum - avail)) / (S - burn) := by rw [Nat.mul_comm S (S - burn)]; exact Nat.mul_div_mul_right _ _ hS
  have hQ2 : a * aum * (S - burn) / (S * (S - burn)) = (a * aum) / S := Nat.mul_div_mul_right _ _ hRemPos
  omega
/-- Single-pass soundness: every `kvaultStep` preserves `GlobalInv`, and every permissionless step preserves `attackerNetValue w' ≤ attackerNetValue w`. -/
theorem kvaultStep_sound {w w' : KvaultWorld} {a : KvaultAction} (hInv : GlobalInv w) (hStep : kvaultStep w a = .ok w') : GlobalInv w' ∧ (kvaultIsPermissionless a → attackerNetValue w' ≤ attackerNetValue w) := by
  rcases hInv with ⟨hM, hDen, hSh, hOth, hTok, hCtok, hPend, hMgmt, hPerf⟩
  cases a with
  | deposit maxAmt minSh crank ts r =>
    have hFd := feeDelta_le_aum w ts hPend; have hAum := computeAum_applyChargeFees w ts hPend
    dsimp only [kvaultStep, stepDeposit] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    rw [hAum] at hStep; dsimp only [applyChargeFees] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hTotLe, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hw'; subst hw'
    let aum1 := totalHoldings w - (w.pendingFees + feeDelta w ts); let sh := getSharesToMint aum1 (maxAmt - crank) w.sharesIssued; let tok := computeDepositTokens w.sharesIssued aum1 sh
    have hSpos : w.sharesIssued > 0 := by omega
    have hF := mintTransferFee_safe_zero hM (tok + crank); have hTotB : tok + crank ≤ w.attackerTokens := Nat.le_of_not_lt (fun h => hTotLe (Or.inr (Or.inr (Or.inr h))))
    refine ⟨⟨hM, hDen, by dsimp only; omega, hOth, by dsimp only; rw [hF]; omega, hCtok,
      by simp only [totalHoldings, investedLiquidity, currentAum] at hFd hPend ⊢; omega, hMgmt, hPerf⟩, fun _ => ?_⟩
    have hCeil : tok * w.sharesIssued ≥ aum1 * sh := by dsimp only [tok, computeDepositTokens]; simp [Nat.ne_of_gt hSpos]; exact divCeil_mul_ge hSpos
    have hNoGain := deposit_share_value_no_gain hSpos (by omega : w.attackerShares ≤ w.sharesIssued) hCeil; have hFeeMono := Nat.div_le_div_right (c := w.sharesIssued) (Nat.mul_le_mul_left w.attackerShares (by unfold currentAum; omega : aum1 ≤ currentAum w))
    unfold attackerNetValue; dsimp only
    have hAumAfter : currentAum { w with tokenAvailable := w.tokenAvailable + tok, availableCrankFunds := w.availableCrankFunds + crank, actualTokenVaultBal := w.actualTokenVaultBal + (tok + crank - mintTransferFee w.vaultTokenMint (tok + crank)), sharesIssued := w.sharesIssued + sh, attackerShares := w.attackerShares + sh, attackerTokens := w.attackerTokens - (tok + crank), pendingFees := w.pendingFees + feeDelta w ts, prevAum := aum1 + tok, lastFeeTs := ts } = aum1 + tok := by simp only [currentAum, totalHoldings, investedLiquidity, aum1] at hFd hPend ⊢; omega
    dsimp only [aum1, sh, tok] at hAumAfter hNoGain hFeeMono hTotB; rw [hAumAfter]; omega
  | withdrawAvail reqSh ts r =>
    have hFd := feeDelta_le_aum w ts hPend; have hAum := computeAum_applyChargeFees w ts hPend
    dsimp only [kvaultStep, stepWithdrawAvailable] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    rw [hAum] at hStep; dsimp only [applyChargeFees] at hStep
    obtain ⟨hCond1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hw'; subst hw'
    let aum1 := totalHoldings w - (w.pendingFees + feeDelta w ts); let shAmt := Nat.min reqSh w.attackerShares; let gross := computeWithdrawGross w.sharesIssued aum1 shAmt
    let pen := Nat.max (divCeil (gross * w.withdrawalPenaltyBps) FULL_BPS) w.withdrawalPenaltyLamports; let avail := Nat.min w.tokenAvailable (gross - pen); let burn := calculateSharesToBurn (avail + pen) w.sharesIssued aum1 shAmt
    have hSpos : w.sharesIssued > 0 := by omega
    have hAumPos : aum1 > 0 := by have : aum1 ≠ 0 := fun h => hCond1 (Or.inl h); omega
    have hPenLt : pen < gross := Nat.lt_of_not_ge (fun h => hCond1 (Or.inr (Or.inr h))); have hShLeAtt : shAmt ≤ w.attackerShares := Nat.min_le_right reqSh w.attackerShares
    have hBurnLe : burn ≤ w.attackerShares := by
      dsimp only [burn, calculateSharesToBurn]; split; · omega
      exact Nat.le_trans (Nat.min_le_right _ _) hShLeAtt
    have hGrossLe : gross ≤ aum1 := by
      dsimp only [gross, computeWithdrawGross]; split; · omega
      split; · omega
      have h1 := Nat.div_le_div_right (c := w.sharesIssued) (Nat.mul_le_mul_left aum1 (by omega : shAmt ≤ w.sharesIssued))
      rw [Nat.mul_div_cancel _ hSpos] at h1; exact h1
    have hAvailLeT : avail ≤ w.tokenAvailable := Nat.min_le_left _ _; have hAvailLeGP : avail ≤ gross - pen := Nat.min_le_right _ _; have hF := mintTransferFee_safe_zero hM avail
    refine ⟨⟨hM, hDen, by dsimp only; dsimp only [aum1, shAmt, gross, pen, avail, burn] at hBurnLe; omega, hOth,
      by dsimp only; dsimp only [aum1, shAmt, gross, pen, avail, burn] at hAvailLeT; omega, hCtok,
      by simp only [totalHoldings, investedLiquidity, currentAum, aum1, shAmt, gross, pen, avail] at hFd hPend hGrossLe hAvailLeGP hPenLt ⊢; omega, hMgmt, hPerf⟩, fun _ => ?_⟩
    have hGrossBound : avail + pen ≤ (aum1 * shAmt) / w.sharesIssued := by
      have hG : gross ≤ (aum1 * shAmt) / w.sharesIssued := by
        dsimp only [gross, computeWithdrawGross]; simp only [Nat.ne_of_gt hSpos, ↓reduceIte]
        by_cases heq : w.sharesIssued = shAmt
        · simp only [heq, ↓reduceIte]; rw [← heq, Nat.mul_div_cancel _ hSpos]; exact Nat.le_refl _
        · simp [heq]
      omega
    have hBurnEq : burn = Nat.min (divCeil ((avail + pen) * w.sharesIssued) aum1) shAmt := by dsimp only [burn, calculateSharesToBurn]; simp [Nat.ne_of_gt hAumPos]
    have hRemPos : w.sharesIssued - burn > 0 := by omega
    have hNoGain := withdraw_share_value_no_gain hSpos hAumPos (by omega) hShLeAtt hGrossBound hBurnEq hRemPos
    have hFeeMono := Nat.div_le_div_right (c := w.sharesIssued) (Nat.mul_le_mul_left w.attackerShares (by unfold currentAum; omega : aum1 ≤ currentAum w))
    unfold attackerNetValue; dsimp only
    have hAumAfter : currentAum { w with tokenAvailable := w.tokenAvailable - avail, actualTokenVaultBal := w.actualTokenVaultBal - avail, sharesIssued := w.sharesIssued - burn, attackerShares := w.attackerShares - burn, attackerTokens := w.attackerTokens + (avail - mintTransferFee w.vaultTokenMint avail), pendingFees := w.pendingFees + feeDelta w ts, prevAum := aum1 - avail, lastFeeTs := ts } = aum1 - avail := by simp only [currentAum, totalHoldings, investedLiquidity, aum1] at hFd hPend hGrossLe hAvailLeGP hPenLt ⊢; omega
    dsimp only [aum1, shAmt, gross, pen, avail, burn] at hAumAfter hNoGain hFeeMono hF hBurnLe; rw [hAumAfter, hF]; omega
  | investAdd ct ts r =>
    have hFd := feeDelta_le_aum w ts hPend; have hAum := computeAum_applyChargeFees w ts hPend
    dsimp only [kvaultStep, stepInvestAdd] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    rw [hAum] at hStep; dsimp only [applyChargeFees] at hStep
    obtain ⟨hN1, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hN4, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hw'; subst hw'
    let lf := (ct * w.exchangeRateNum) / w.exchangeRateDen; let lc := divCeil (ct * w.exchangeRateNum) w.exchangeRateDen; let rl := lc - lf
    have hFL : lf ≤ lc := by dsimp only [lf, lc, divCeil]; simp [Nat.ne_of_gt hDen]; exact Nat.div_le_div_right (by omega)
    have hLfLeT : lf ≤ w.tokenAvailable := Nat.le_of_not_lt (fun h => hN1 (Or.inl h)); have hRlLeA : rl ≤ w.attackerTokens := Nat.le_of_not_lt (fun h => hN1 (Or.inr (Or.inl h)))
    have hPend2 : totalHoldings { w with tokenAvailable := w.tokenAvailable - lf, actualTokenVaultBal := w.actualTokenVaultBal + rl - lc, investedCtokens := w.investedCtokens + ct, actualCtokenVaultBal := w.actualCtokenVaultBal + ct, attackerTokens := w.attackerTokens - rl, pendingFees := w.pendingFees + feeDelta w ts, prevAum := if w.lastFeeTs = 0 then w.prevAum else (computeAum w).getD 0 - feeDelta w ts, lastFeeTs := ts } ≥ w.pendingFees + feeDelta w ts := by
      have hH := Nat.le_of_not_lt (fun h => hN4 (Or.inl h))
      have hP1 : totalHoldings w ≥ w.pendingFees + feeDelta w ts := by unfold currentAum at hFd; omega
      exact Nat.le_trans hP1 hH
    refine ⟨⟨hM, hDen, hSh, hOth, by dsimp only; dsimp only [lf, lc, rl] at hFL hLfLeT; omega, by dsimp only; omega, hPend2, hMgmt, hPerf⟩, fun _ => ?_⟩
    have hSpos : w.sharesIssued > 0 := by omega
    have hInvBound : ((w.investedCtokens + ct) * w.exchangeRateNum) / w.exchangeRateDen ≤ investedLiquidity w + lc := by
      unfold investedLiquidity; rw [Nat.add_mul, Nat.div_le_iff_le_mul_add_pred hDen]
      have hMod1 := Nat.div_add_mod (w.investedCtokens * w.exchangeRateNum) w.exchangeRateDen; have hRem1 := Nat.mod_lt (w.investedCtokens * w.exchangeRateNum) hDen; have hCeil := divCeil_mul_ge (num := ct * w.exchangeRateNum) hDen
      have hMul : w.exchangeRateDen * ((w.investedCtokens * w.exchangeRateNum) / w.exchangeRateDen + lc) = w.exchangeRateDen * ((w.investedCtokens * w.exchangeRateNum) / w.exchangeRateDen) + lc * w.exchangeRateDen := by rw [Nat.mul_add, Nat.mul_comm w.exchangeRateDen lc]
      rw [hMul]; dsimp only [lc]; omega
    have hDeltaAum : currentAum { w with tokenAvailable := w.tokenAvailable - lf, actualTokenVaultBal := w.actualTokenVaultBal + rl - lc, investedCtokens := w.investedCtokens + ct, actualCtokenVaultBal := w.actualCtokenVaultBal + ct, attackerTokens := w.attackerTokens - rl, pendingFees := w.pendingFees + feeDelta w ts, prevAum := if w.lastFeeTs = 0 then w.prevAum else (computeAum w).getD 0 - feeDelta w ts, lastFeeTs := ts } ≤ currentAum w + rl := by simp only [currentAum, totalHoldings, investedLiquidity, rl] at hInvBound hPend hFL hLfLeT ⊢; omega
    have hShareGain : (w.attackerShares * (currentAum w + rl)) / w.sharesIssued ≤ (w.attackerShares * currentAum w) / w.sharesIssued + rl := by
      rw [Nat.div_le_iff_le_mul_add_pred hSpos, Nat.mul_comm w.sharesIssued]
      have hMod := Nat.div_add_mod (w.attackerShares * currentAum w) w.sharesIssued; have hRem := Nat.mod_lt (w.attackerShares * currentAum w) hSpos; have hMul := Nat.mul_le_mul_right rl (by omega : w.attackerShares ≤ w.sharesIssued)
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm rl w.sharesIssued]; rw [Nat.mul_comm] at hMod; omega
    have hShareMono := Nat.div_le_div_right (c := w.sharesIssued) (Nat.mul_le_mul_left w.attackerShares hDeltaAum)
    unfold attackerNetValue; dsimp only; dsimp only [lf, lc, rl] at hDeltaAum hShareMono hShareGain hRlLeA; omega
  | withdrawFees ts adm r =>
    have hFd := feeDelta_le_aum w ts hPend
    dsimp only [kvaultStep, stepWithdrawPendingFees] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only [applyChargeFees] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hw'; subst hw'
    refine ⟨⟨hM, hDen, hSh, hOth, by dsimp only; simp only [Nat.min_def]; split <;> omega, hCtok,
      by simp only [totalHoldings, investedLiquidity, currentAum, Nat.min_def] at hFd hPend ⊢; split <;> omega, hMgmt, hPerf⟩, fun h => False.elim h⟩
  | topupRewards amt =>
    dsimp only [kvaultStep, stepTopupRewards] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hw'; subst hw'
    exact ⟨⟨hM, hDen, hSh, hOth, by dsimp only; omega, hCtok, hPend, hMgmt, hPerf⟩,
      fun _ => by unfold attackerNetValue currentAum totalHoldings investedLiquidity; dsimp only; omega⟩

/-! ### 4. First-Principles Ecosystem Instantiation & 3 Universal Laws -/
def kvaultEco : DeFiEcosystem KvaultWorld KvaultAction where
  sys              := { init := kvaultInit, step := kvaultStep }
  isPermissionless := kvaultIsPermissionless
  netValue         := fun _ w => attackerNetValue w
  vaultBal         := fun w _ => w.actualTokenVaultBal + (w.actualCtokenVaultBal * w.exchangeRateNum) / w.exchangeRateDen
  vaultLiabilities := fun w _ => currentAum w + w.pendingFees + w.availableCrankFunds + w.rewardsAvailable
  maturedClaim     := fun _ _ w =>
    if w.attackerShares > 0 ∧ w.tokenAvailable ≥ (w.attackerShares * currentAum w) / w.sharesIssued
    then (w.attackerShares * currentAum w) / w.sharesIssued else 0
  receivedValue    := fun _ w w' => w'.attackerTokens - w.attackerTokens
theorem kvaultInit_implies_inv (w : KvaultWorld) (h : kvaultInit w) : GlobalInv w := by
  rcases h with ⟨m, ts, hSafe, rfl⟩; have hFee := mintTransferFee_safe_zero hSafe INITIAL_DEPOSIT_AMOUNT
  refine ⟨hSafe, Nat.zero_lt_one, rfl, Nat.le_refl _, ?_, Nat.le_refl _, ?_, Nat.zero_le _, Nat.zero_le _⟩
  · simp [stepInitVault, hFee]
  · simp [totalHoldings, investedLiquidity, stepInitVault]
/-- **Law I (`NoRiskFreeExtraction`)**: Under `isSafeMint`, NO finite sequence of permissionless actions can strictly increase the attacker's net value. -/
theorem kvault_law1_no_risk_free_extraction (attacker : Pubkey) : NoRiskFreeExtraction kvaultEco attacker :=
  noRiskFreeExtraction_of_step kvaultEco GlobalInv attacker
    (inductive_invariant kvaultEco.sys GlobalInv kvaultInit_implies_inv (fun _ _ _ hi hs => (kvaultStep_sound hi hs).1))
    (fun _ _ _ hi hs => (kvaultStep_sound hi hs).1) (fun _ _ _ hi hp hs => (kvaultStep_sound hi hs).2 hp)
/-- **Law II (`GlobalVaultSolvency`)**: Under `isSafeMint`, actual on-chain token + cToken balances ALWAYS cover `currentAum + pendingFees + availableCrankFunds + rewardsAvailable`. -/
theorem kvault_law2_global_vault_solvency : GlobalVaultSolvency kvaultEco := by
  apply globalVaultSolvency_of_inv kvaultEco GlobalInv kvaultInit_implies_inv (fun _ _ _ hi hs => (kvaultStep_sound hi hs).1)
  intro w _ ⟨_, _, _, _, hTok, hCtok, hPend, _, _⟩
  dsimp only [kvaultEco]; unfold currentAum; unfold totalHoldings investedLiquidity at hPend ⊢
  have hCtokLiq := Nat.div_le_div_right (c := w.exchangeRateDen) (Nat.mul_le_mul_right w.exchangeRateNum hCtok)
  omega
/-- **Law III (`VaultLiveness`)**: Under `isSafeMint`, zero penalty / min-withdraw, and settled fees, any shareholder with a positive liquid claim can permissionlessly exit. -/
def UnpausedZeroPenalty (w : KvaultWorld) : Prop :=
  w.withdrawalPenaltyBps = 0 ∧ w.withdrawalPenaltyLamports = 0 ∧ w.minWithdrawAmount = 0 ∧ w.prevAum ≥ currentAum w
theorem kvault_law3_vault_liveness : VaultLiveness kvaultEco UnpausedZeroPenalty := by
  apply vaultLiveness_of_inv kvaultEco GlobalInv UnpausedZeroPenalty kvaultInit_implies_inv (fun _ _ _ hi hs => (kvaultStep_sound hi hs).1)
  intro w _ _ ⟨hM, hDen, hSh, hOth, hTok, hCtok, hPend, hMgmt, hPerf⟩ ⟨hPBps, hPLamp, hMinW, hSettled⟩ hClaimPos
  dsimp only [kvaultEco] at hClaimPos ⊢
  by_cases hCond : w.attackerShares > 0 ∧ w.tokenAvailable ≥ (w.attackerShares * currentAum w) / w.sharesIssued
  · have hIte : (if w.attackerShares > 0 ∧ w.tokenAvailable ≥ (w.attackerShares * currentAum w) / w.sharesIssued
        then (w.attackerShares * currentAum w) / w.sharesIssued else 0) = (w.attackerShares * currentAum w) / w.sharesIssued := by simp [hCond]
    rw [hIte] at hClaimPos ⊢; rcases hCond with ⟨hAttPos, hAvailGe⟩
    have hSpos : w.sharesIssued > 0 := by omega
    have hAumPos : currentAum w > 0 := by cases hA : currentAum w with | zero => simp [hA] at hClaimPos | succ _ => exact Nat.succ_pos _
    let claim := (w.attackerShares * currentAum w) / w.sharesIssued
    have hAumOpt : computeAum w = some (currentAum w) := by unfold computeAum currentAum; simp [Nat.not_lt.mpr hPend]
    have hFd0 : feeDelta w w.lastFeeTs = 0 := by
      unfold feeDelta; split; · rfl
      simp only [Nat.sub_self, ↓reduceIte, hAumOpt, Option.getD_some, (by omega : currentAum w - w.prevAum = 0), Nat.zero_mul, Nat.zero_div, Nat.add_zero]
      exact Nat.min_eq_left (Nat.zero_le _)
    have hAumCf : computeAum (applyChargeFees w w.lastFeeTs) = some (currentAum w) := by rw [computeAum_applyChargeFees w w.lastFeeTs hPend, hFd0]; rfl
    have hNeSh : w.sharesIssued ≠ w.attackerShares := by omega
    have hGross : computeWithdrawGross w.sharesIssued (currentAum w) w.attackerShares = claim := by unfold computeWithdrawGross; simp [Nat.ne_of_gt hSpos, hNeSh, Nat.mul_comm, claim]
    have hFeeZero := mintTransferFee_safe_zero hM claim
    have hBurnPos : calculateSharesToBurn claim w.sharesIssued (currentAum w) w.attackerShares > 0 := by
      unfold calculateSharesToBurn; simp only [Nat.ne_of_gt hAumPos, ↓reduceIte]
      have hCeil := divCeil_mul_ge (num := claim * w.sharesIssued) hAumPos; have hProd : claim * w.sharesIssued > 0 := Nat.mul_pos hClaimPos hSpos
      have hCPos : divCeil (claim * w.sharesIssued) (currentAum w) > 0 := by
        cases hC : divCeil (claim * w.sharesIssued) (currentAum w) with | zero => rw [hC] at hCeil; omega | succ _ => exact Nat.succ_pos _
      exact Nat.lt_min.mpr ⟨hCPos, hAttPos⟩
    have hAvailBal : w.actualTokenVaultBal ≥ claim := Nat.le_trans hAvailGe (by omega)
    refine ⟨.withdrawAvail w.attackerShares w.lastFeeTs true,
      { applyChargeFees w w.lastFeeTs with tokenAvailable := w.tokenAvailable - claim, actualTokenVaultBal := w.actualTokenVaultBal - claim, sharesIssued := w.sharesIssued - calculateSharesToBurn claim w.sharesIssued (currentAum w) w.attackerShares, attackerShares := w.attackerShares - calculateSharesToBurn claim w.sharesIssued (currentAum w) w.attackerShares, attackerTokens := w.attackerTokens + claim, prevAum := currentAum w - claim },
      trivial, ?_, by dsimp only [applyChargeFees]; omega⟩
    unfold kvaultStep stepWithdrawAvailable
    have hMinS : Nat.min w.attackerShares w.attackerShares = w.attackerShares := Nat.min_eq_left (Nat.le_refl _)
    have hC0 : ¬((!true) = true ∨ Nat.min w.attackerShares w.attackerShares = 0) := by simp [hMinS, Nat.ne_of_gt hAttPos]
    dsimp only; simp only [hC0, ↓reduceIte, hAumCf]
    have hShEq : (applyChargeFees w w.lastFeeTs).sharesIssued = w.sharesIssued := rfl; have hPBps' : (applyChargeFees w w.lastFeeTs).withdrawalPenaltyBps = 0 := hPBps; have hPLamp' : (applyChargeFees w w.lastFeeTs).withdrawalPenaltyLamports = 0 := hPLamp
    have hMinW' : (applyChargeFees w w.lastFeeTs).minWithdrawAmount = 0 := hMinW; have hTokEq : (applyChargeFees w w.lastFeeTs).tokenAvailable = w.tokenAvailable := rfl
    have hBalEq : (applyChargeFees w w.lastFeeTs).actualTokenVaultBal = w.actualTokenVaultBal := rfl; have hMintEq : (applyChargeFees w w.lastFeeTs).vaultTokenMint = w.vaultTokenMint := rfl
    have hAttEq : (applyChargeFees w w.lastFeeTs).attackerShares = w.attackerShares := rfl; have hATokEq : (applyChargeFees w w.lastFeeTs).attackerTokens = w.attackerTokens := rfl
    rw [hMinS, hShEq, hGross, hPBps', hPLamp', hMinW', hTokEq, hBalEq, hMintEq, hAttEq, hATokEq]
    have hPen0 : Nat.max (divCeil (claim * 0) FULL_BPS) 0 = 0 := by simp [divCeil]
    have hMinC : Nat.min w.tokenAvailable claim = claim := by simp only [Nat.min_def]; split <;> omega
    rw [hPen0, Nat.sub_zero, Nat.add_zero, hMinC, hFeeZero, Nat.sub_zero]
    have hN1 : ¬(currentAum w = 0 ∨ claim = 0 ∨ 0 ≥ claim) := by omega
    have hN2 : ¬(claim ≤ 0 ∨ calculateSharesToBurn claim w.sharesIssued (currentAum w) w.attackerShares = 0 ∨ w.actualTokenVaultBal < claim) := by omega
    have hN3 : ¬(claim ≠ claim) := by omega
    simp only [hN1, hN2, hN3, ↓reduceIte]
  · simp [hCond] at hClaimPos

/-! ### 5. Concrete Token-2022 TransferFee Counterexamples -/
def feeBearingMint : Mint :=
  { programKind := .token2022, decimals := 6, supply := 1000000000, isInitialized := true, mintAuthority := none, freezeAuthority := none, extensions := { transferFee := some { feeBps := 100, maxFee := 100000 } } }
/-- **Counterexample 1 (Law II Violation on Token-2022 TransferFee at `InitVault`)**: `handler_init_vault.rs:63-75` lacks a post-transfer `token_vault.amount` check. -/
theorem counterexample_init_vault_token2022_fee_breaks_solvency :
    let w := stepInitVault feeBearingMint 100
    w.actualTokenVaultBal < w.tokenAvailable ∧ kvaultEco.vaultBal w 0 < kvaultEco.vaultLiabilities w 0 := by
  decide
/-- **Counterexample 2 (Law III Violation on Token-2022 TransferFee at `Withdraw`)**:
    `vault_checks.rs:124-128` enforces `user_ata_increase == total_amount_sent_to_user`,
    reverting with `UserReceivedAmountDoesNotMatch` (6015) on any fee-bearing Token-2022 mint. -/
theorem counterexample_withdraw_token2022_fee_breaks_liveness :
    let w : KvaultWorld := { stepInitVault feeBearingMint 100 with actualTokenVaultBal := 2000, tokenAvailable := 2000, sharesIssued := 2000, attackerShares := 1000, otherShares := 1000, prevAum := 2000 }
    kvaultEco.maturedClaim 0 0 w = 1000 ∧ stepWithdrawAvailable w 1000 100 true = .error (.ProgramError 6015) := by
  simp [kvaultEco, stepInitVault, feeBearingMint, stepWithdrawAvailable, applyChargeFees, feeDelta,
    computeAum, currentAum, totalHoldings, investedLiquidity, computeWithdrawGross, calculateSharesToBurn,
    divCeil, mintTransferFee, INITIAL_DEPOSIT_AMOUNT, FULL_BPS]
end Solana.Protocols.KaminoVaults
