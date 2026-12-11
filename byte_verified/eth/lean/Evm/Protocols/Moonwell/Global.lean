/-
  Evm/Protocols/Moonwell/Global.lean — Formal Model & Verification of Moonwell V2 (`MToken` + `Comptroller`)
  Verbatim Solidity 0.8.19 (`audits/evm-next105/moonwell/src/`):
    - `MToken.sol:438-480` (`exchangeRateStoredInternal`), `L495-610` (`accrueInterest`, timestamp-based),
      `L675-785` (`mintFresh`: `mintVerify` unused at `L780-782`, no `mintTokens > 0` check),
      `L843-1028` (`redeemFresh`), `L1060-1173` (`borrowFresh`),
      `L1241-1358` (`repayBorrowFresh`), `L1416-1565` (`liquidateBorrowFresh`),
      `L1609-1715` (`seizeInternal`), `L2216-2221` (`nonReentrant`).
    - `MErc20.sol:205-256` (`getCashPrior` reads `token.balanceOf(this)`, `doTransferIn` fee-adjusted).
    - `Comptroller.sol:268-302` (`mintAllowed` with `supplyCap` check), `L311-379` (`redeemAllowed`, `redeemVerify`),
      `L388-446` (`borrowAllowed`), `L485-572` (`liquidateBorrowAllowed`, `seizeAllowed`).
    - `Exponential.sol:21-25, 80-95, 132-149` (`getExp`, `mulScalarTruncate`, `divScalarByExpTruncate`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Moonwell
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def EXP_SCALE  : Nat     := 1000000000000000000 -- `expScale` (1e18, `Exponential.sol:25`)
def MWETH_ADDR : Address := addr 0x628f         -- Canonical Moonwell V2 `mWETH` market (`0x628f...`)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### Multi-Account State (`MTokenInterfaces.sol`, `MToken.sol`) & Verbatim Views -/

structure MoonwellWorld where
  totalCash             : Nat           -- `getCashPrior()` (`MErc20.sol:205-208`)
  totalBorrows          : Nat           -- `totalBorrows` (`MToken.sol:507, 1150, 1342`)
  totalReserves         : Nat           -- `totalReserves` (`MToken.sol:508, 586, 1702`)
  totalSupply           : Nat           -- `totalSupply` (`MToken.sol:773, 1004, 1703`)
  initialExchangeRate   : Nat           -- `initialExchangeRateMantissa` (`MToken.sol:450`)
  reserveFactorMantissa : Nat           -- `reserveFactorMantissa` (`MToken.sol:587`, ≤ `EXP_SCALE`)
  userMTokens           : Address → Nat -- `accountTokens[u]` (`MToken.sol:774, 1005, 1704-1705`)
  userBorrows           : Address → Nat -- `accountBorrows[u].principal` (`MToken.sol:1148, 1340`)
  token                 : TokenSpec     -- Underlying ERC-20 asset

/-- `MToken.sol:438-480`: `(totalCash + totalBorrows - totalReserves) * 1e18 / totalSupply`. -/
def exchangeRateStoredInternal (s : MoonwellWorld) : Nat :=
  if s.totalSupply == 0 then s.initialExchangeRate
  else ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply

/-- `MToken.sol:740-743`, `Exponential.sol:149`: `divScalarByExpTruncate(actualMintAmount, exchangeRate)`. -/
def calcMintTokens (s : MoonwellWorld) (actualMintAmount : Nat) : Nat :=
  let er := exchangeRateStoredInternal s
  if er == 0 then 0 else (actualMintAmount * EXP_SCALE) / er

/-- `MToken.sol:882-885`, `Exponential.sol:80`: `mulScalarTruncate(exchangeRate, redeemTokens)`. -/
def calcRedeemAmount (s : MoonwellWorld) (redeemTokens : Nat) : Nat :=
  (redeemTokens * exchangeRateStoredInternal s) / EXP_SCALE

/-! ### Raw Subsystems (`stepMintRedeem`, `stepBorrowLiq`) — Zero Wrapper Guards -/

inductive MintRedeemAction where
  | mintFresh    (minter : Address) (mintAmount : Nat)
  | redeemFresh  (redeemer : Address) (redeemTokens : Nat)
  | donateDirect (amount : Nat) -- Direct ERC-20 `transfer(mToken, amt)` (`MErc20.sol:207`)

inductive BorrowLiqAction where
  | accrueInterest       (interestAccumulated : Nat)
  | borrowFresh          (borrower : Address) (borrowAmount : Nat)
  | repayBorrowFresh     (payer borrower : Address) (repayAmount : Nat)
  | liquidateBorrowFresh (liquidator borrower : Address) (repayAmount seizeTokens : Nat)

def stepMintRedeem (s : MoonwellWorld) (act : MintRedeemAction) : RuntimeResult MoonwellWorld := match act with
  | .mintFresh minter mintAmount => -- `MToken.sol:675-785` (no `mintTokens > 0` check; `mintVerify` unused!)
    if s.totalCash + s.totalBorrows < s.totalReserves then .error (.Revert "UNDERFLOW")
    else
      let er := exchangeRateStoredInternal s
      if er == 0 then .error (.Revert "DIVISION_BY_ZERO")
      else
        let actualMint := deliveredAmount s.token mintAmount
        let mintTokens := (actualMint * EXP_SCALE) / er
        .ok { s with totalCash := s.totalCash + actualMint, totalSupply := s.totalSupply + mintTokens,
                     userMTokens := updMap s.userMTokens minter (s.userMTokens minter + mintTokens) }
  | .redeemFresh redeemer redeemTokens => -- `MToken.sol:843-1028`
    if s.totalCash + s.totalBorrows < s.totalReserves then .error (.Revert "UNDERFLOW")
    else
      let redeemAmount := calcRedeemAmount s redeemTokens
      if redeemTokens > s.totalSupply || redeemTokens > s.userMTokens redeemer then .error .InsufficientBalance
      else if redeemAmount > s.totalCash then .error (.Revert "REDEEM_TRANSFER_OUT_NOT_POSSIBLE")
      else .ok { s with totalCash := s.totalCash - redeemAmount, totalSupply := s.totalSupply - redeemTokens,
                        userMTokens := updMap s.userMTokens redeemer (s.userMTokens redeemer - redeemTokens) }
  | .donateDirect amount => .ok { s with totalCash := s.totalCash + amount }

def stepBorrowLiq (s : MoonwellWorld) (act : BorrowLiqAction) : RuntimeResult MoonwellWorld := match act with
  | .accrueInterest interestAccumulated => -- `MToken.sol:495-610`
    let reservesAdded := (interestAccumulated * s.reserveFactorMantissa) / EXP_SCALE
    .ok { s with totalBorrows := s.totalBorrows + interestAccumulated, totalReserves := s.totalReserves + reservesAdded }
  | .borrowFresh borrower borrowAmount => -- `MToken.sol:1060-1173`
    if borrowAmount > s.totalCash then .error (.Revert "BORROW_CASH_NOT_AVAILABLE")
    else .ok { s with totalCash := s.totalCash - borrowAmount, totalBorrows := s.totalBorrows + borrowAmount,
                      userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower + borrowAmount) }
  | .repayBorrowFresh _ borrower repayAmount => -- `MToken.sol:1241-1358`
    let actualRepay := deliveredAmount s.token (min repayAmount (s.userBorrows borrower))
    if actualRepay > s.userBorrows borrower || actualRepay > s.totalBorrows then .error (.Revert "UNDERFLOW")
    else .ok { s with totalCash := s.totalCash + actualRepay, totalBorrows := s.totalBorrows - actualRepay,
                      userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower - actualRepay) }
  | .liquidateBorrowFresh liquidator borrower repayAmount seizeTokens => -- `MToken.sol:1416-1565, 1609-1715`
    if borrower == liquidator || repayAmount == 0 then .error (.Revert "INVALID_LIQUIDATION")
    else
      let actualRepay := deliveredAmount s.token (min repayAmount (s.userBorrows borrower))
      if actualRepay > s.userBorrows borrower || actualRepay > s.totalBorrows then .error (.Revert "UNDERFLOW")
      else if seizeTokens > s.userMTokens borrower then .error (.Revert "LIQUIDATE_SEIZE_TOO_MUCH")
      else
        let mTok1 := updMap s.userMTokens borrower (s.userMTokens borrower - seizeTokens)
        .ok { s with totalCash := s.totalCash + actualRepay, totalBorrows := s.totalBorrows - actualRepay,
                     userBorrows := updMap s.userBorrows borrower (s.userBorrows borrower - actualRepay),
                     userMTokens := updMap mTok1 liquidator (mTok1 liquidator + seizeTokens) }

/-! ### Initial State, Global Invariant & Wrapper-Free Composition -/

def GlobalInv (s : MoonwellWorld) : Prop :=
  isSafeErc20 s.token ∧
  s.initialExchangeRate > 0 ∧
  s.reserveFactorMantissa ≤ EXP_SCALE ∧
  s.totalCash + s.totalBorrows ≥ s.totalReserves

abbrev initMoonwell : MoonwellWorld → Prop := GlobalInv

def moonwellSystem : EvmSystem MoonwellWorld (Action2 MintRedeemAction BorrowLiqAction) :=
  compose2 initMoonwell stepMintRedeem stepBorrowLiq

private theorem ite_err_eq_ok {α : Type} {c : Bool} {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : c = false ∧ t = .ok v := by
  cases hc : c <;> simp [hc] at h; exact ⟨rfl, h⟩

private theorem ite_prop_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {t : RuntimeResult α} {v : α} (h : (if P then .error e else t) = .ok v) : ¬ P ∧ t = .ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

/-- Verbatim arithmetic bound: redeeming `redeemTokens ≤ totalSupply` never exceeds net equity. -/
private theorem redeemAmount_le_equity (s : MoonwellWorld) (redeemTokens : Nat)
    (hle : redeemTokens ≤ s.totalSupply) :
    calcRedeemAmount s redeemTokens ≤ s.totalCash + s.totalBorrows - s.totalReserves := by
  unfold calcRedeemAmount exchangeRateStoredInternal
  by_cases h0 : s.totalSupply = 0
  · have hrt : redeemTokens = 0 := by omega
    simp [hrt]
  · have hbeq : (s.totalSupply == 0) = false := by
      cases hs : s.totalSupply with | zero => exact False.elim (h0 hs) | succ _ => rfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have h1 := Nat.mul_le_mul_right (((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / s.totalSupply) hle
    have h2 := Nat.mul_div_le ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) s.totalSupply
    have h4 := Nat.div_le_div_right (c := EXP_SCALE) (Nat.le_trans h1 h2)
    have h5 : ((s.totalCash + s.totalBorrows - s.totalReserves) * EXP_SCALE) / EXP_SCALE =
              s.totalCash + s.totalBorrows - s.totalReserves := Nat.mul_div_cancel _ (by decide)
    omega

theorem stepMintRedeem_preserves (s : MoonwellWorld) (x : MintRedeemAction) (s' : MoonwellWorld)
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

theorem stepBorrowLiq_preserves (s : MoonwellWorld) (x : BorrowLiqAction) (s' : MoonwellWorld)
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

/-- **(a) MToken Reserve Solvency**: Under `isSafeErc20`, every reachable state of Moonwell V2
    satisfies `totalCash + totalBorrows ≥ totalReserves` (wrapper-free `compose2_inductive_invariant`). -/
theorem moonwell_solvency_inductive :
    ∀ s, Reachable moonwellSystem s →
      isSafeErc20 s.token ∧ s.totalCash + s.totalBorrows ≥ s.totalReserves := by
  intro s hR
  have hG := compose2_inductive_invariant initMoonwell GlobalInv
    stepMintRedeem stepBorrowLiq (fun _ h => h)
    stepMintRedeem_preserves stepBorrowLiq_preserves s hR
  exact ⟨hG.1, hG.2.2.2⟩

/-! ### (b) Real Seam: Empty-Market 1-Wei Mint + Donation Inflation (`MToken.sol:438-480, 675-785`) -/

private def mwAttacker : Address := addr 0xA11CE
private def mwVictim   : Address := addr 0xB0B
private def mwS0 : MoonwellWorld := ⟨0, 0, 0, 0, EXP_SCALE, 0, fun _ => 0, fun _ => 0, specWeth⟩
private def mwS1 : MoonwellWorld := ⟨1, 0, 0, 1, EXP_SCALE, 0, updMap (fun _ => 0) mwAttacker 1, fun _ => 0, specWeth⟩
private def mwS2 : MoonwellWorld := ⟨1000001, 0, 0, 1, EXP_SCALE, 0, mwS1.userMTokens, fun _ => 0, specWeth⟩
private def mwS3 : MoonwellWorld := ⟨2000001, 0, 0, 1, EXP_SCALE, 0, updMap mwS2.userMTokens mwVictim 0, fun _ => 0, specWeth⟩

/-- **Counterexample Theorem**: Compound-V2 inherited empty-market inflation seam in Moonwell V2.
    When `totalSupply = 1`, a direct underlying ERC-20 transfer (`MErc20.sol:207`) inflates
    `exchangeRateStoredInternal` (`MToken.sol:470-478`) so a victim's `1_000_000` deposit rounds to `0`
    mTokens (`MToken.sol:740-743`) without reverting (`mintVerify` unused, `MToken.sol:780-782`),
    letting the first-depositor attacker redeem all `2_000_001` underlying. -/
theorem counterexample_moonwell_empty_market_inflation_seam :
    ∃ s2 s3, Reachable moonwellSystem s2 ∧
      moonwellSystem.step s2 (.a (.mintFresh (addr 0xB0B) 1000000)) = .ok s3 ∧
      s2.totalSupply = 1 ∧ calcMintTokens s2 1000000 = 0 ∧
      s3.userMTokens (addr 0xB0B) = 0 ∧ s3.totalCash = s2.totalCash + 1000000 ∧
      calcRedeemAmount s3 1 = 2000001 := by
  have hNe : (mwVictim == mwAttacker) = false := by decide
  have hExpPos : 0 < EXP_SCALE := by unfold EXP_SCALE; omega
  have hExpNe0 : EXP_SCALE ≠ 0 := Nat.ne_of_gt hExpPos
  have hEr2Ne0 : 1000001 * EXP_SCALE ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) hExpPos)
  have hDiv0 : 1000000 * EXP_SCALE / (1000001 * EXP_SCALE) = 0 :=
    Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hExpPos)
  have hR0 : Reachable moonwellSystem mwS0 := .init ⟨⟨rfl, rfl, rfl, rfl⟩, hExpPos, Nat.zero_le _, Nat.zero_le _⟩
  have hR1 : Reachable moonwellSystem mwS1 := .step (a := .a (.mintFresh mwAttacker 1)) hR0 (by
    simp [moonwellSystem, compose2, stepMintRedeem, exchangeRateStoredInternal, deliveredAmount, specWeth, mwS0, mwS1, hExpNe0, Nat.div_self hExpPos])
  have hR2 : Reachable moonwellSystem mwS2 := .step (a := .a (.donateDirect 1000000)) hR1 (by
    simp [moonwellSystem, compose2, stepMintRedeem, mwS1, mwS2])
  have hVic0 : mwS1.userMTokens mwVictim = 0 := by simp [mwS1, updMap, hNe]
  have hStep3 : moonwellSystem.step mwS2 (.a (.mintFresh mwVictim 1000000)) = .ok mwS3 := by
    simp [moonwellSystem, compose2, stepMintRedeem, exchangeRateStoredInternal, deliveredAmount, specWeth, mwS2, mwS3, hVic0, hEr2Ne0, hDiv0]
  refine ⟨mwS2, mwS3, hR2, hStep3, rfl, ?_, by simp [mwS3, updMap, mwVictim], rfl, ?_⟩
  · simp [calcMintTokens, exchangeRateStoredInternal, mwS2, hEr2Ne0, hDiv0]
  · simp [calcRedeemAmount, exchangeRateStoredInternal, mwS3, Nat.mul_div_cancel 2000001 hExpPos]

end Evm.Protocols.Moonwell
