/-
  Evm/Protocols/CompoundV2/Global.lean — Formal Model & Verification of Compound V2 (`CToken` + `Comptroller`)
  Verbatim Solidity 0.8.10 (`audits/evm-next105/compound-v2/contracts/`):
    - `CToken.sol:293-312` (`exchangeRateStoredInternal`), `L327-379` (`accrueInterest`),
      `L398-449` (`mintFresh`), `L480-549` (`redeemFresh`), `L565-613` (`borrowFresh`),
      `L643-691` (`repayBorrowFresh`), `L721-776` (`liquidateBorrowFresh`),
      `L802-840` (`seizeInternal`), `L1150-1155` (`nonReentrant`).
    - `CErc20.sol:147-187` (`getCashPrior` reads `token.balanceOf(this)`, `doTransferIn` fee-adjusted),
      `CEther.sol:131-133` (`getCashPrior` reads `address(this).balance - msg.value`).
    - `Comptroller.sol:234-345` (`mintAllowed`, `mintVerify` unused, `redeemAllowed`, `redeemVerify`, `borrowAllowed`).
    - `ExponentialNoError.sol:12, 37-48, 120-122, 148-150` (`expScale`, `mul_ScalarTruncate`, `div_`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CompoundV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def EXP_SCALE  : Nat     := 1000000000000000000 -- `expScale` (1e18, `ExponentialNoError.sol:12`)
def CETH_ADDR  : Address := addr 0x4Ddc         -- Canonical Compound V2 `cETH` market (`0x4Ddc...`)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### Multi-Account State (`CTokenInterfaces.sol`, `CToken.sol`) & Verbatim Views -/

structure CompoundV2World where
  totalCash             : Nat           -- `getCashPrior()` (`CErc20.sol:147-150`, `CEther.sol:131-133`)
  totalBorrows          : Nat           -- `totalBorrows` (`CToken.sol:339, 601, 685`)
  totalReserves         : Nat           -- `totalReserves` (`CToken.sol:340, 373, 831`)
  totalSupply           : Nat           -- `totalSupply` (`CToken.sol:439, 532, 832`)
  initialExchangeRate   : Nat           -- `initialExchangeRateMantissa` (`CToken.sol:300`)
  reserveFactorMantissa : Nat           -- `reserveFactorMantissa` (`CToken.sol:362`, ≤ `EXP_SCALE`)
  userCTokens           : Address → Nat -- `accountTokens[u]` (`CToken.sol:440, 533, 833-834`)
  userBorrows           : Address → Nat -- `accountBorrows[u].principal` (`CToken.sol:599, 683`)
  token                 : TokenSpec     -- Underlying ERC-20 / native ETH asset

/-- `CToken.sol:293-312`: `(totalCash + totalBorrows - totalReserves) * 1e18 / totalSupply`. -/
def exchangeRateStoredInternal (s : CompoundV2World) : Nat :=
  if s.totalSupply == 0 then s.initialExchangeRate
  else ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply

/-- `CToken.sol:431`, `ExponentialNoError.sol:148-150`: `div_(actualMintAmount, exchangeRate)`. -/
def calcMintTokens (s : CompoundV2World) (actualMintAmount : Nat) : Nat :=
  let er := exchangeRateStoredInternal s
  if er == 0 then 0 else (actualMintAmount * EXP_SCALE) / er

/-- `CToken.sol:496`, `ExponentialNoError.sol:37-40`: `mul_ScalarTruncate(exchangeRate, redeemTokens)`. -/
def calcRedeemAmount (s : CompoundV2World) (redeemTokens : Nat) : Nat :=
  (redeemTokens * exchangeRateStoredInternal s) / EXP_SCALE

/-! ### Raw Subsystems (`stepMintRedeem`, `stepBorrowLiq`) — Zero Wrapper Guards -/

inductive MintRedeemAction where
  | mintFresh    (minter : Address) (mintAmount : Nat)
  | redeemFresh  (redeemer : Address) (redeemTokens : Nat)
  | donateDirect (amount : Nat) -- Direct ERC-20 `transfer(cToken, amt)` (`CErc20.sol:149`) or ETH force-feed

inductive BorrowLiqAction where
  | accrueInterest       (interestAccumulated : Nat)
  | borrowFresh          (borrower : Address) (borrowAmount : Nat)
  | repayBorrowFresh     (payer borrower : Address) (repayAmount : Nat)
  | liquidateBorrowFresh (liquidator borrower : Address) (repayAmount seizeTokens : Nat)

def stepMintRedeem (s : CompoundV2World) (act : MintRedeemAction) : RuntimeResult CompoundV2World := match act with
  | .mintFresh minter mintAmount => -- `CToken.sol:398-449` (no `mintTokens > 0` check; `mintVerify` unused!)
    if s.totalCash + s.totalBorrows < s.totalReserves then .error (.Revert "UNDERFLOW")
    else
      let er := exchangeRateStoredInternal s
      if er == 0 then .error (.Revert "DIVISION_BY_ZERO")
      else
        let actualMint := deliveredAmount s.token mintAmount
        let mintTokens := (actualMint * EXP_SCALE) / er
        .ok { s with totalCash := s.totalCash + actualMint, totalSupply := s.totalSupply + mintTokens,
                     userCTokens := updMap s.userCTokens minter (s.userCTokens minter + mintTokens) }
  | .redeemFresh redeemer redeemTokens => -- `CToken.sol:480-549`
    if s.totalCash + s.totalBorrows < s.totalReserves then .error (.Revert "UNDERFLOW")
    else
      let redeemAmount := calcRedeemAmount s redeemTokens
      if redeemTokens > s.totalSupply || redeemTokens > s.userCTokens redeemer then .error .InsufficientBalance
      else if redeemAmount > s.totalCash then .error (.Revert "REDEEM_TRANSFER_OUT_NOT_POSSIBLE")
      else .ok { s with totalCash := s.totalCash - redeemAmount, totalSupply := s.totalSupply - redeemTokens,
                        userCTokens := updMap s.userCTokens redeemer (s.userCTokens redeemer - redeemTokens) }
  | .donateDirect amount => .ok { s with totalCash := s.totalCash + amount }

def stepBorrowLiq (s : CompoundV2World) (act : BorrowLiqAction) : RuntimeResult CompoundV2World := match act with
  | .accrueInterest interestAccumulated => -- `CToken.sol:327-379`
    let reservesAdded := (interestAccumulated * s.reserveFactorMantissa) / EXP_SCALE
    .ok { s with totalBorrows := s.totalBorrows + interestAccumulated, totalReserves := s.totalReserves + reservesAdded }
  | .borrowFresh borrower borrowAmount => -- `CToken.sol:565-613`
    if borrowAmount > s.totalCash then .error (.Revert "BORROW_CASH_NOT_AVAILABLE")
    else .ok { s with totalCash := s.totalCash - borrowAmount, totalBorrows := s.totalBorrows + borrowAmount,
                      userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower + borrowAmount) }
  | .repayBorrowFresh _ borrower repayAmount => -- `CToken.sol:643-691`
    let actualRepay := deliveredAmount s.token (min repayAmount (s.userBorrows borrower))
    if actualRepay > s.userBorrows borrower || actualRepay > s.totalBorrows then .error (.Revert "UNDERFLOW")
    else .ok { s with totalCash := s.totalCash + actualRepay, totalBorrows := s.totalBorrows - actualRepay,
                      userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower - actualRepay) }
  | .liquidateBorrowFresh liquidator borrower repayAmount seizeTokens => -- `CToken.sol:721-776, 802-840`
    if borrower == liquidator || repayAmount == 0 then .error (.Revert "INVALID_LIQUIDATION")
    else
      let actualRepay := deliveredAmount s.token (min repayAmount (s.userBorrows borrower))
      if actualRepay > s.userBorrows borrower || actualRepay > s.totalBorrows then .error (.Revert "UNDERFLOW")
      else if seizeTokens > s.userCTokens borrower then .error (.Revert "LIQUIDATE_SEIZE_TOO_MUCH")
      else
        let cTok1 := updMap s.userCTokens borrower (s.userCTokens borrower - seizeTokens)
        .ok { s with totalCash := s.totalCash + actualRepay, totalBorrows := s.totalBorrows - actualRepay,
                     userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower - actualRepay),
                     userCTokens := updMap cTok1 liquidator (cTok1 liquidator + seizeTokens) }

/-! ### Initial State, Global Invariant & Wrapper-Free Composition -/

def GlobalInv (s : CompoundV2World) : Prop :=
  isSafeErc20 s.token ∧
  s.initialExchangeRate > 0 ∧
  s.reserveFactorMantissa ≤ EXP_SCALE ∧
  s.totalCash + s.totalBorrows ≥ s.totalReserves

abbrev initCompoundV2 : CompoundV2World → Prop := GlobalInv

def compoundV2System : EvmSystem CompoundV2World (Action2 MintRedeemAction BorrowLiqAction) :=
  compose2 initCompoundV2 stepMintRedeem stepBorrowLiq

private theorem ite_err_eq_ok {α : Type} {c : Bool} {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : c = false ∧ t = .ok v := by
  cases hc : c <;> simp [hc] at h; exact ⟨rfl, h⟩

private theorem ite_prop_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {t : RuntimeResult α} {v : α} (h : (if P then .error e else t) = .ok v) : ¬ P ∧ t = .ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

/-- Verbatim arithmetic bound: redeeming `redeemTokens ≤ totalSupply` never exceeds net equity. -/
private theorem redeemAmount_le_equity (s : CompoundV2World) (redeemTokens : Nat)
    (hle : redeemTokens ≤ s.totalSupply) :
    calcRedeemAmount s redeemTokens ≤ s.totalCash + s.totalBorrows - s.totalReserves := by
  unfold calcRedeemAmount exchangeRateStoredInternal
  by_cases h0 : s.totalSupply = 0
  · have hrt : redeemTokens = 0 := by omega
    simp [hrt]
  · have hbeq : (s.totalSupply == 0) = false := by cases hs : s.totalSupply with | zero => exact False.elim (h0 hs) | succ _ => rfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have h1 := Nat.mul_le_mul_right (((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply) hle
    have h2 := Nat.mul_div_le ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) s.totalSupply
    have h4 := Nat.div_le_div_right (c := EXP_SCALE) (Nat.le_trans h1 h2)
    have h5 : ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / EXP_SCALE =
              s.totalCash + s.totalBorrows - s.totalReserves := Nat.mul_div_cancel _ (by decide)
    omega

theorem stepMintRedeem_preserves (s : CompoundV2World) (x : MintRedeemAction) (s' : CompoundV2World)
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
    have ⟨hG1, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    have hLeSup : rTok ≤ s.totalSupply := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG1; omega
    have hLeEq := redeemAmount_le_equity s rTok hLeSup
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | donateDirect _ =>
    unfold stepMintRedeem at hStep
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩

theorem stepBorrowLiq_preserves (s : CompoundV2World) (x : BorrowLiqAction) (s' : CompoundV2World)
    (hInv : GlobalInv s) (hStep : stepBorrowLiq s x = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hInitEr, hRf, hSolv⟩
  cases x with
  | accrueInterest interest =>
    unfold stepBorrowLiq at hStep
    injection hStep with hEq; subst hEq
    have hDiv := Nat.div_le_div_right (c := EXP_SCALE) (Nat.mul_le_mul_left interest hRf)
    have hCan : (interest * EXP_SCALE) / EXP_SCALE = interest := Nat.mul_div_cancel interest (by decide)
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | borrowFresh _ _ =>
    unfold stepBorrowLiq at hStep
    have ⟨hLeCash, hStep⟩ := ite_prop_err_eq_ok hStep
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | repayBorrowFresh _ _ _ =>
    unfold stepBorrowLiq at hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩
  | liquidateBorrowFresh _ _ _ _ =>
    unfold stepBorrowLiq at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_prop_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    exact ⟨hSafe, hInitEr, hRf, by dsimp only; omega⟩

/-- **(a) Cash & Reserve Solvency**: Under `isSafeErc20`, every reachable state of Compound V2
    satisfies `totalCash + totalBorrows ≥ totalReserves` (wrapper-free `compose2_inductive_invariant`). -/
theorem compoundv2_solvency_inductive :
    ∀ s, Reachable compoundV2System s →
      isSafeErc20 s.token ∧ s.totalCash + s.totalBorrows ≥ s.totalReserves := by
  intro s hR
  have hG := compose2_inductive_invariant initCompoundV2 GlobalInv
    stepMintRedeem stepBorrowLiq (fun _ h => h)
    stepMintRedeem_preserves stepBorrowLiq_preserves s hR
  exact ⟨hG.1, hG.2.2.2⟩

/-! ### (b) Real Seam: Empty-Market 1-Wei Mint + Donation Inflation (`CToken.sol:293-312, 398-449`) -/

private def ceAttacker : Address := addr 0xA11CE
private def ceVictim   : Address := addr 0xB0B
private def ceS0 : CompoundV2World := ⟨0, 0, 0, 0, EXP_SCALE, 0, fun _ => 0, fun _ => 0, specWeth⟩
private def ceS1 : CompoundV2World := ⟨1, 0, 0, 1, EXP_SCALE, 0, updMap (fun _ => 0) ceAttacker 1, fun _ => 0, specWeth⟩
private def ceS2 : CompoundV2World := ⟨1000001, 0, 0, 1, EXP_SCALE, 0, ceS1.userCTokens, fun _ => 0, specWeth⟩
private def ceS3 : CompoundV2World := ⟨2000001, 0, 0, 1, EXP_SCALE, 0, updMap ceS2.userCTokens ceVictim 0, fun _ => 0, specWeth⟩

/-- **Counterexample Theorem**: When `totalSupply = 1`, a direct underlying transfer (`CErc20.sol:149`)
    inflates `exchangeRateStoredInternal` (`CToken.sol:308`) so a victim's `1_000_000` deposit rounds to `0`
    cTokens (`CToken.sol:431`) without reverting (`mintVerify` unused, `CToken.sol:448`), letting the
    first-depositor attacker redeem all `2_000_001` underlying. -/
theorem counterexample_compoundv2_empty_market_inflation_seam :
    ∃ s2 s3, Reachable compoundV2System s2 ∧
      compoundV2System.step s2 (.a (.mintFresh (addr 0xB0B) 1000000)) = .ok s3 ∧
      s2.totalSupply = 1 ∧ calcMintTokens s2 1000000 = 0 ∧
      s3.userCTokens (addr 0xB0B) = 0 ∧ s3.totalCash = s2.totalCash + 1000000 ∧
      calcRedeemAmount s3 1 = 2000001 := by
  have hNe : (ceVictim == ceAttacker) = false := by decide
  have hExpPos : 0 < EXP_SCALE := by unfold EXP_SCALE; omega
  have hExpNe0 : EXP_SCALE ≠ 0 := Nat.ne_of_gt hExpPos
  have hEr2Ne0 : 1000001 * EXP_SCALE ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) hExpPos)
  have hDiv0 : 1000000 * EXP_SCALE / (1000001 * EXP_SCALE) = 0 :=
    Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hExpPos)
  have hR0 : Reachable compoundV2System ceS0 := .init ⟨⟨rfl, rfl, rfl, rfl⟩, hExpPos, Nat.zero_le _, Nat.zero_le _⟩
  have hR1 : Reachable compoundV2System ceS1 := .step (a := .a (.mintFresh ceAttacker 1)) hR0 (by
    simp [compoundV2System, compose2, stepMintRedeem, exchangeRateStoredInternal, deliveredAmount, specWeth, ceS0, ceS1, hExpNe0, Nat.div_self hExpPos])
  have hR2 : Reachable compoundV2System ceS2 := .step (a := .a (.donateDirect 1000000)) hR1 (by
    simp [compoundV2System, compose2, stepMintRedeem, ceS1, ceS2])
  have hVic0 : ceS1.userCTokens ceVictim = 0 := by simp [ceS1, updMap, hNe]
  have hStep3 : compoundV2System.step ceS2 (.a (.mintFresh ceVictim 1000000)) = .ok ceS3 := by
    simp [compoundV2System, compose2, stepMintRedeem, exchangeRateStoredInternal, deliveredAmount, specWeth, ceS2, ceS3, hVic0, hEr2Ne0, hDiv0]
  refine ⟨ceS2, ceS3, hR2, hStep3, rfl, ?_, by simp [ceS3, updMap, ceVictim], rfl, ?_⟩
  · simp [calcMintTokens, exchangeRateStoredInternal, ceS2, hEr2Ne0, hDiv0]
  · simp [calcRedeemAmount, exchangeRateStoredInternal, ceS3, Nat.mul_div_cancel 2000001 hExpPos]

end Evm.Protocols.CompoundV2
