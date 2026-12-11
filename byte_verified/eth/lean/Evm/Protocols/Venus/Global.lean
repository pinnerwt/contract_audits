/-
  Evm/Protocols/Venus/Global.lean — Formal Model & Verification of Venus Core Pool (Compound V2 Fork)
  Verbatim Solidity 0.8.25 (`audits/evm-next20/venus/contracts/`):
    - `Tokens/VTokens/VToken.sol:61-66` (`nonReentrant`), `L571-655` (`accrueInterest`),
      `L890-956` (`mintFresh`), `L1113-1230` (`redeemFresh`), `L1265-1330` (`borrowFresh`),
      `L1372-1444` (`repayBorrowFresh`), `L1485-1639` (`liquidateBorrowFresh`, `seizeInternal`),
      `L1846-1885` (`exchangeRateStoredInternal`, `_getCashPriorWithFlashLoan`).
    - `Tokens/VTokens/VBep20.sol:221-271` (`doTransferIn/Out`, `internalCash`, `sweepTokenAndSync`),
      `Tokens/VTokens/VBNB.sol:159-163` (`getCashPrior` reads raw `address(this).balance - msg.value`).
    - `Comptroller/Diamond/facets/PolicyFacet.sol:33-120, 229-315` (`mint/redeem/borrow/liquidateBorrowAllowed`).
    - `Utils/Exponential.sol:20-32, 67-74, 123-130` (`getExp`, `mulScalarTruncate`, `divScalarByExpTruncate`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Venus
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def EXP_SCALE  : Nat     := 1000000000000000000 -- `MANTISSA_ONE` / `expScale` (1e18, `Exponential.sol:10`)
def VBNB_ADDR  : Address := addr 0xA07c         -- Canonical Venus Core Pool `vBNB` market

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### Multi-Account State (`VTokenInterfaces.sol`, `VToken.sol`) & Verbatim Views -/

structure VenusWorld where
  totalCash             : Nat           -- `_getCashPriorWithFlashLoan()` (`VToken.sol:1860, 1883`)
  totalBorrows          : Nat           -- `totalBorrows` (`VToken.sol:583, 1311, 1435`)
  totalReserves         : Nat           -- `totalReserves` (`VToken.sol:584, 640`)
  totalSupply           : Nat           -- `totalSupply` (`VToken.sol:945, 1189`)
  initialExchangeRate   : Nat           -- `initialExchangeRateMantissa` (`VToken.sol:1853`)
  reserveFactorMantissa : Nat           -- `reserveFactorMantissa` (`VToken.sol:641`, ≤ `EXP_SCALE`)
  userVTokens           : Address → Nat -- `accountTokens[u]` (`VToken.sol:946, 1190, 1629-1630`)
  userBorrows           : Address → Nat -- `accountBorrows[u].principal` (`VToken.sol:1309, 1433`)
  token                 : TokenSpec     -- Underlying BEP-20 / native BNB asset

/-- `VToken.sol:1846-1877`: `(totalCash + totalBorrows - totalReserves) * 1e18 / totalSupply`. -/
def exchangeRateStoredInternal (s : VenusWorld) : Nat :=
  if s.totalSupply == 0 then s.initialExchangeRate
  else ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply

/-- `VToken.sol:928-931`, `Exponential.sol:123-130`: `divScalarByExpTruncate(actualMintAmount, exchangeRate)`. -/
def calcMintTokens (s : VenusWorld) (actualMintAmount : Nat) : Nat :=
  let er := exchangeRateStoredInternal s
  if er == 0 then 0 else (actualMintAmount * EXP_SCALE) / er

/-- `VToken.sol:1136-1139`, `Exponential.sol:67-74`: `mulScalarTruncate(exchangeRate, redeemTokens)`. -/
def calcRedeemAmount (s : VenusWorld) (redeemTokens : Nat) : Nat :=
  (redeemTokens * exchangeRateStoredInternal s) / EXP_SCALE

/-! ### Raw Subsystems (`stepMintRedeem`, `stepBorrowLiquidate`) — Zero Wrapper Guards -/

inductive MintRedeemAction where
  | mintFresh    (minter : Address) (mintAmount : Nat)
  | redeemFresh  (redeemer : Address) (redeemTokens : Nat)
  | donateDirect (amount : Nat) -- Raw BNB force-feed (`VBNB.sol:159-163`) or `sweepTokenAndSync(0)` (`VBep20.sol:260-271`)

inductive BorrowLiquidateAction where
  | accrueInterest       (interestAccumulated : Nat)
  | borrowFresh          (borrower : Address) (borrowAmount : Nat)
  | repayBorrowFresh     (payer borrower : Address) (repayAmount : Nat)
  | liquidateBorrowFresh (liquidator borrower : Address) (repayAmount seizeTokens : Nat)

def stepMintRedeem (s : VenusWorld) (act : MintRedeemAction) : RuntimeResult VenusWorld := match act with
  | .mintFresh minter mintAmount => -- `VToken.sol:890-956` (no `mintTokens > 0` check!)
    if s.totalCash + s.totalBorrows < s.totalReserves then .error (.Revert "MATH_ERROR")
    else
      let er := exchangeRateStoredInternal s
      if er == 0 then .error (.Revert "DIVISION_BY_ZERO")
      else
        let actualMint := deliveredAmount s.token mintAmount
        let mintTokens := (actualMint * EXP_SCALE) / er
        .ok { s with totalCash := s.totalCash + actualMint, totalSupply := s.totalSupply + mintTokens,
                     userVTokens := updMap s.userVTokens minter (s.userVTokens minter + mintTokens) }
  | .redeemFresh redeemer redeemTokens => -- `VToken.sol:1113-1230`
    if s.totalCash + s.totalBorrows < s.totalReserves then .error (.Revert "MATH_ERROR")
    else
      let redeemAmount := calcRedeemAmount s redeemTokens
      if redeemTokens > s.totalSupply || redeemTokens > s.userVTokens redeemer then .error .InsufficientBalance
      else if redeemAmount > s.totalCash then .error (.Revert "INSUFFICIENT_CASH")
      else .ok { s with totalCash := s.totalCash - redeemAmount, totalSupply := s.totalSupply - redeemTokens,
                        userVTokens := updMap s.userVTokens redeemer (s.userVTokens redeemer - redeemTokens) }
  | .donateDirect amount => .ok { s with totalCash := s.totalCash + amount }

def stepBorrowLiquidate (s : VenusWorld) (act : BorrowLiquidateAction) : RuntimeResult VenusWorld := match act with
  | .accrueInterest interestAccumulated => -- `VToken.sol:571-655`
    let reservesAdded := (interestAccumulated * s.reserveFactorMantissa) / EXP_SCALE
    .ok { s with totalBorrows := s.totalBorrows + interestAccumulated, totalReserves := s.totalReserves + reservesAdded }
  | .borrowFresh borrower borrowAmount => -- `VToken.sol:1265-1330`
    if borrowAmount > s.totalCash then .error (.Revert "INSUFFICIENT_CASH")
    else .ok { s with totalCash := s.totalCash - borrowAmount, totalBorrows := s.totalBorrows + borrowAmount,
                      userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower + borrowAmount) }
  | .repayBorrowFresh _ borrower repayAmount => -- `VToken.sol:1372-1444`
    let actualRepay := deliveredAmount s.token (min repayAmount (s.userBorrows borrower))
    if actualRepay > s.userBorrows borrower || actualRepay > s.totalBorrows then .error (.Revert "MATH_ERROR")
    else .ok { s with totalCash := s.totalCash + actualRepay, totalBorrows := s.totalBorrows - actualRepay,
                      userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower - actualRepay) }
  | .liquidateBorrowFresh liquidator borrower repayAmount seizeTokens => -- `VToken.sol:1485-1639`
    if borrower == liquidator || repayAmount == 0 then .error (.Revert "INVALID_LIQUIDATION")
    else
      let actualRepay := deliveredAmount s.token (min repayAmount (s.userBorrows borrower))
      if actualRepay > s.userBorrows borrower || actualRepay > s.totalBorrows then .error (.Revert "MATH_ERROR")
      else if seizeTokens > s.userVTokens borrower then .error (.Revert "LIQUIDATE_SEIZE_TOO_MUCH")
      else
        let vTok1 := updMap s.userVTokens borrower (s.userVTokens borrower - seizeTokens)
        .ok { s with totalCash := s.totalCash + actualRepay, totalBorrows := s.totalBorrows - actualRepay,
                     userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower - actualRepay),
                     userVTokens := updMap vTok1 liquidator (vTok1 liquidator + seizeTokens) }

/-! ### Initial State, Global Invariant & Wrapper-Free Composition -/

def GlobalInv (s : VenusWorld) : Prop :=
  isSafeErc20 s.token ∧
  s.initialExchangeRate > 0 ∧
  s.reserveFactorMantissa ≤ EXP_SCALE ∧
  s.totalCash + s.totalBorrows ≥ s.totalReserves

abbrev initVenus : VenusWorld → Prop := GlobalInv

def venusSystem : EvmSystem VenusWorld (Action2 MintRedeemAction BorrowLiquidateAction) :=
  compose2 initVenus stepMintRedeem stepBorrowLiquidate

private theorem ite_err_eq_ok {α : Type} {c : Bool} {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : c = false ∧ t = .ok v := by
  cases hc : c with
  | true => simp [hc] at h
  | false => simp [hc] at h; exact ⟨rfl, h⟩

private theorem ite_prop_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {t : RuntimeResult α} {v : α}
    (h : (if P then .error e else t) = .ok v) : ¬ P ∧ t = .ok v := by
  by_cases hP : P
  · simp [hP] at h
  · simp [hP] at h; exact ⟨hP, h⟩

/-- Verbatim arithmetic bound: redeeming `redeemTokens ≤ totalSupply` never exceeds net equity. -/
private theorem redeemAmount_le_equity (s : VenusWorld) (redeemTokens : Nat)
    (hle : redeemTokens ≤ s.totalSupply) :
    calcRedeemAmount s redeemTokens ≤ s.totalCash + s.totalBorrows - s.totalReserves := by
  unfold calcRedeemAmount exchangeRateStoredInternal
  by_cases h0 : s.totalSupply = 0
  · have hrt : redeemTokens = 0 := by omega
    simp [hrt]
  · have hbeq : (s.totalSupply == 0) = false := by
      cases hs : s.totalSupply with
      | zero => exact False.elim (h0 hs)
      | succ _ => rfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have h1 : redeemTokens * (((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply) ≤
              s.totalSupply * (((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply) :=
      Nat.mul_le_mul_right _ hle
    have h2 : s.totalSupply * (((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply) ≤
              (s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE :=
      Nat.mul_div_le _ s.totalSupply
    have h4 := Nat.div_le_div_right (c := EXP_SCALE) (Nat.le_trans h1 h2)
    have h5 : ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / EXP_SCALE =
              s.totalCash + s.totalBorrows - s.totalReserves := Nat.mul_div_cancel _ (by decide)
    omega

theorem stepMintRedeem_preserves (s : VenusWorld) (x : MintRedeemAction) (s' : VenusWorld)
    (hInv : GlobalInv s) (hStep : stepMintRedeem s x = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hInitEr, hRf, hSolv⟩
  cases x with
  | mintFresh _ _ =>
    unfold stepMintRedeem at hStep
    have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | redeemFresh _ rTok =>
    unfold stepMintRedeem at hStep
    have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep
    have ⟨hG1, hStep⟩ := ite_err_eq_ok hStep; have ⟨hG2, hStep⟩ := ite_prop_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    have hLeSup : rTok ≤ s.totalSupply := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG1; omega
    have hLeEq := redeemAmount_le_equity s rTok hLeSup
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | donateDirect _ =>
    unfold stepMintRedeem at hStep
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩

theorem stepBorrowLiquidate_preserves (s : VenusWorld) (x : BorrowLiquidateAction) (s' : VenusWorld)
    (hInv : GlobalInv s) (hStep : stepBorrowLiquidate s x = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hInitEr, hRf, hSolv⟩
  cases x with
  | accrueInterest interest =>
    unfold stepBorrowLiquidate at hStep
    injection hStep with hEq; subst hEq
    have hDiv := Nat.div_le_div_right (c := EXP_SCALE) (Nat.mul_le_mul_left interest hRf)
    have hCan : (interest * EXP_SCALE) / EXP_SCALE = interest := Nat.mul_div_cancel interest (by decide)
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | borrowFresh _ _ =>
    unfold stepBorrowLiquidate at hStep
    have ⟨hLeCash, hStep⟩ := ite_prop_err_eq_ok hStep
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | repayBorrowFresh _ _ _ =>
    unfold stepBorrowLiquidate at hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | liquidateBorrowFresh _ _ _ _ =>
    unfold stepBorrowLiquidate at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩

/-- **(a) Reserve & Cash Solvency**: Under `isSafeErc20`, every reachable state of Venus Core Pool
    satisfies `totalCash + totalBorrows ≥ totalReserves` (wrapper-free `compose2_inductive_invariant`). -/
theorem venus_solvency_inductive :
    ∀ s, Reachable venusSystem s →
      isSafeErc20 s.token ∧ s.totalCash + s.totalBorrows ≥ s.totalReserves := by
  intro s hR
  have hG := compose2_inductive_invariant initVenus GlobalInv
    stepMintRedeem stepBorrowLiquidate (fun _ h => h)
    stepMintRedeem_preserves stepBorrowLiquidate_preserves s hR
  exact ⟨hG.1, hG.2.2.2⟩

/-! ### (b) Real Seam: Compound-V2 Empty-Market Donation Inflation (`VToken.sol:928-955, 1846-1877`) -/

private def ceAttacker : Address := addr 0xA11CE
private def ceVictim   : Address := addr 0xB0B
private def ceS0 : VenusWorld := ⟨0, 0, 0, 0, EXP_SCALE, 0, fun _ => 0, fun _ => 0, specWeth⟩
private def ceS1 : VenusWorld := ⟨1, 0, 0, 1, EXP_SCALE, 0, updMap (fun _ => 0) ceAttacker 1, fun _ => 0, specWeth⟩
private def ceS2 : VenusWorld := ⟨1000001, 0, 0, 1, EXP_SCALE, 0, ceS1.userVTokens, fun _ => 0, specWeth⟩
private def ceS3 : VenusWorld := ⟨2000001, 0, 0, 1, EXP_SCALE, 0, updMap ceS2.userVTokens ceVictim 0, fun _ => 0, specWeth⟩

/-- **Counterexample Theorem**: When `totalSupply = 1`, a direct underlying donation (`VBNB.sol:159-163` /
    `VBep20.sol:260-271`) inflates `exchangeRateStoredInternal` so a victim's `1_000_000` deposit rounds to `0`
    vTokens (`VToken.sol:928-955`) without reverting, letting the attacker redeem all `2_000_001`. -/
theorem counterexample_venus_empty_market_donation_inflation :
    ∃ s2 s3, Reachable venusSystem s2 ∧
      venusSystem.step s2 (.a (.mintFresh (addr 0xB0B) 1000000)) = .ok s3 ∧
      s2.totalSupply = 1 ∧ calcMintTokens s2 1000000 = 0 ∧
      s3.userVTokens (addr 0xB0B) = 0 ∧ s3.totalCash = s2.totalCash + 1000000 ∧
      calcRedeemAmount s3 1 = 2000001 := by
  have hNe : (ceVictim == ceAttacker) = false := by decide
  have hExpPos : 0 < EXP_SCALE := by unfold EXP_SCALE; omega
  have hExpNe0 : EXP_SCALE ≠ 0 := Nat.ne_of_gt hExpPos
  have hEr2Ne0 : 1000001 * EXP_SCALE ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) hExpPos)
  have hDiv0 : 1000000 * EXP_SCALE / (1000001 * EXP_SCALE) = 0 :=
    Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hExpPos)
  have hR0 : Reachable venusSystem ceS0 := .init ⟨⟨rfl, rfl, rfl, rfl⟩, hExpPos, Nat.zero_le _, Nat.zero_le _⟩
  have hR1 : Reachable venusSystem ceS1 := .step (a := .a (.mintFresh ceAttacker 1)) hR0 (by
    simp [venusSystem, compose2, stepMintRedeem, exchangeRateStoredInternal, deliveredAmount, specWeth, ceS0, ceS1, hExpNe0, Nat.div_self hExpPos])
  have hR2 : Reachable venusSystem ceS2 := .step (a := .a (.donateDirect 1000000)) hR1 (by
    simp [venusSystem, compose2, stepMintRedeem, ceS1, ceS2])
  have hVic0 : ceS1.userVTokens ceVictim = 0 := by simp [ceS1, updMap, hNe]
  have hStep3 : venusSystem.step ceS2 (.a (.mintFresh ceVictim 1000000)) = .ok ceS3 := by
    simp [venusSystem, compose2, stepMintRedeem, exchangeRateStoredInternal, deliveredAmount, specWeth, ceS2, ceS3, hVic0, hEr2Ne0, hDiv0]
  refine ⟨ceS2, ceS3, hR2, hStep3, rfl, ?_, by simp [ceS3, updMap, ceVictim], rfl, ?_⟩
  · simp [calcMintTokens, exchangeRateStoredInternal, ceS2, hEr2Ne0, hDiv0]
  · simp [calcRedeemAmount, exchangeRateStoredInternal, ceS3, Nat.mul_div_cancel 2000001 hExpPos]

end Evm.Protocols.Venus
