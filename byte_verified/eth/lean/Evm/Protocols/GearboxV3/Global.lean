/-
  Evm/Protocols/GearboxV3/Global.lean — Formal Model & Verification of Gearbox V3
  Verbatim Solidity 0.8.17 (`audits/evm-next85/gearbox/contracts/`):
    - `pool/PoolV3.sol:178-191, 206-292, 344-399, 444-525` (`availableLiquidity`, `expectedLiquidity`,
      `deposit`, `withdraw`, `redeem`, `_convertToShares`/`_convertToAssets`, `lendCreditAccount`, `repayCreditAccount`).
    - `credit/CreditManagerV3.sol:306-374, 385-420, 670-804` (`liquidateCreditAccount`, `manageDebt`, `calcDebtAndCollateral`).
    - `credit/CreditFacadeV3.sol:347-406` (`liquidateCreditAccount`, `nonReentrant`, `ILossPolicy`).
    - `libraries/CreditLogic.sol:67-101` (`calcLiquidationPayments`, `profit`/`loss` split).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.GearboxV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BPS          : Nat     := 10000      -- `PERCENTAGE_FACTOR` (`libraries/Constants.sol`)
def POOL_V3_ADDR : Address := addr 0x6E4B -- Canonical Gearbox V3 `PoolV3` (Diesel ERC-4626)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### Multi-Account State (`PoolV3.sol`, `CreditManagerV3.sol`) & Verbatim Views -/

structure GearboxWorld where
  availableLiquidity : Nat           -- `PoolV3.availableLiquidity()` (`PoolV3.sol:178-180`)
  totalBorrowed      : Nat           -- `PoolV3._totalDebt.borrowed` (`PoolV3.sol:406-408`)
  totalDieselShares  : Nat           -- `PoolV3.totalSupply()` (`PoolV3.sol:391, 397`)
  treasuryShares     : Nat           -- `PoolV3.balanceOf(treasury)` (`PoolV3.sol:501`)
  userDieselShares   : Address → Nat -- `PoolV3.balanceOf(lp)` (`PoolV3.sol:354, 372`)
  creditAccountColl  : Nat           -- Credit account collateral balance (`CreditManagerV3.sol:768-783`)
  creditAccountDebt  : Nat           -- `creditAccountInfo[ca].debt` (`CreditManagerV3.sol:717`)
  ltBps              : Nat           -- Liquidation threshold in bps (`CreditLogic.sol:111-126`, ≤ `BPS`)
  collPrice          : Nat           -- Collateral price in bps of underlying (`10000` = 1.0)
  asset              : TokenSpec     -- Pool underlying ERC-20 (`PoolV3.sol:173-175`)

def expectedLiquidity (s : GearboxWorld) : Nat := s.availableLiquidity + s.totalBorrowed
def convertToShares (s : GearboxWorld) (assets : Nat) : Nat := -- `PoolV3.sol:390-393`
  if assets == 0 || s.totalDieselShares == 0 then assets else (assets * s.totalDieselShares) / expectedLiquidity s
def convertToAssets (s : GearboxWorld) (shares : Nat) : Nat := -- `PoolV3.sol:396-399`
  if s.totalDieselShares == 0 then shares else (shares * expectedLiquidity s) / s.totalDieselShares
def collTotalValue (s : GearboxWorld) : Nat := (s.creditAccountColl * s.collPrice) / BPS
def collTwv (s : GearboxWorld) : Nat := (collTotalValue s * s.ltBps) / BPS
def treasuryBuffer (s : GearboxWorld) : Nat := convertToAssets s s.treasuryShares

/-! ### Raw Subsystems (`stepPool`, `stepCreditAccount`) — Zero Wrapper Guards -/

inductive PoolAction where
  | deposit (lp : Address) (assets : Nat) | withdraw (lp : Address) (shares : Nat) | mintTreasurySeed (assets : Nat)

inductive CreditAccountAction where
  | lendCreditAccount (borrowedAmount : Nat) | repayCreditAccount (repaidAmount profit : Nat)
  | addCollateral (amount : Nat) | updateCollPrice (newPrice : Nat) | liquidateCreditAccount (discountBps : Nat)

def stepPool (s : GearboxWorld) (act : PoolAction) : RuntimeResult GearboxWorld := match act with
  | .deposit lp assets => -- `PoolV3.sol:206-217, 344-356`
    let assetsRec := deliveredAmount s.asset assets
    if s.totalDieselShares > 0 && expectedLiquidity s == 0 then .error (.Revert "DIVISION_BY_ZERO")
    else let shares := convertToShares s assetsRec
      if assetsRec == 0 || shares == 0 then .error (.Revert "AmountCantBeZeroException")
      else .ok { s with availableLiquidity := s.availableLiquidity + assetsRec, totalDieselShares := s.totalDieselShares + shares,
                        userDieselShares := updMap s.userDieselShares lp (s.userDieselShares lp + shares) }
  | .withdraw lp shares => -- `PoolV3.sol:280-292, 362-387`
    let assetsSent := convertToAssets s shares
    if shares == 0 || assetsSent == 0 then .error (.Revert "AmountCantBeZeroException")
    else if shares > s.userDieselShares lp || shares + s.treasuryShares > s.totalDieselShares then .error .InsufficientBalance
    else if assetsSent > s.availableLiquidity then .error (.Revert "INSUFFICIENT_LIQUIDITY")
    else .ok { s with availableLiquidity := s.availableLiquidity - assetsSent, totalDieselShares := s.totalDieselShares - shares,
                      userDieselShares := updMap s.userDieselShares lp (s.userDieselShares lp - shares) }
  | .mintTreasurySeed assets =>
    let assetsRec := deliveredAmount s.asset assets
    if s.totalDieselShares > 0 && expectedLiquidity s == 0 then .error (.Revert "DIVISION_BY_ZERO")
    else let shares := convertToShares s assetsRec
      if assetsRec == 0 || shares == 0 then .error (.Revert "AmountCantBeZeroException")
      else .ok { s with availableLiquidity := s.availableLiquidity + assetsRec, totalDieselShares := s.totalDieselShares + shares,
                        treasuryShares := s.treasuryShares + shares }

def stepCreditAccount (s : GearboxWorld) (act : CreditAccountAction) : RuntimeResult GearboxWorld := match act with
  | .lendCreditAccount b => -- `PoolV3.sol:444-469`, `CreditManagerV3.sol:411-419`
    if b == 0 || b > s.availableLiquidity then .error (.Revert "CreditManagerCantBorrowException")
    else .ok { s with availableLiquidity := s.availableLiquidity - b, totalBorrowed := s.totalBorrowed + b, creditAccountDebt := s.creditAccountDebt + b }
  | .repayCreditAccount r p => -- `PoolV3.sol:484-525` (`loss = 0`)
    if r > s.creditAccountDebt || r > s.totalBorrowed then .error (.Revert "INVALID_REPAY")
    else if p > 0 && s.totalDieselShares > 0 && expectedLiquidity s == 0 then .error (.Revert "DIVISION_BY_ZERO")
    else let minted := if p > 0 then convertToShares s p else 0
      .ok { s with availableLiquidity := s.availableLiquidity + r + p, totalBorrowed := s.totalBorrowed - r,
                   creditAccountDebt := s.creditAccountDebt - r, totalDieselShares := s.totalDieselShares + minted, treasuryShares := s.treasuryShares + minted }
  | .addCollateral amount => .ok { s with creditAccountColl := s.creditAccountColl + amount }
  | .updateCollPrice newPrice => .ok { s with collPrice := newPrice }
  | .liquidateCreditAccount disc => -- `CreditManagerV3.sol:306-374`, `CreditLogic.sol:67-101`, `PoolV3.sol:499-525`
    if s.creditAccountDebt == 0 || collTwv s ≥ s.creditAccountDebt || disc > BPS || s.creditAccountDebt > s.totalBorrowed then
      .error (.Revert "NOT_LIQUIDATABLE")
    else let amountToPool := min ((collTotalValue s * disc) / BPS) s.creditAccountDebt
      let loss := s.creditAccountDebt - amountToPool
      let sharesToBurn := if loss > 0 then min (convertToShares s loss) s.treasuryShares else 0
      .ok { s with availableLiquidity := s.availableLiquidity + amountToPool, totalBorrowed := s.totalBorrowed - s.creditAccountDebt,
                   totalDieselShares := s.totalDieselShares - sharesToBurn, treasuryShares := s.treasuryShares - sharesToBurn,
                   creditAccountDebt := 0, creditAccountColl := 0 }

/-! ### Initial State, Global Invariant & Wrapper-Free Composition -/

def GlobalInv (s : GearboxWorld) : Prop :=
  isSafeErc20 s.asset ∧ s.ltBps ≤ BPS ∧ s.creditAccountDebt ≤ s.totalBorrowed ∧
  s.treasuryShares ≤ s.totalDieselShares ∧ (s.totalDieselShares = 0 → expectedLiquidity s = 0)

abbrev initGearbox : GearboxWorld → Prop := GlobalInv
def gearboxSystem : EvmSystem GearboxWorld (Action2 PoolAction CreditAccountAction) :=
  compose2 initGearbox stepPool stepCreditAccount

private theorem ite_err_eq_ok {α : Type} {c : Bool} {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : c = false ∧ t = .ok v := by
  cases hc : c with | true => simp [hc] at h | false => simp [hc] at h; exact ⟨rfl, h⟩

private theorem ite_prop_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {t : RuntimeResult α} {v : α} (h : (if P then .error e else t) = .ok v) : ¬ P ∧ t = .ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

theorem stepPool_preserves (s : GearboxWorld) (x : PoolAction) (s' : GearboxWorld)
    (hInv : GlobalInv s) (hStep : stepPool s x = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hLt, hDebt, hTreas, hZero⟩
  cases x with
  | deposit _ _ | mintTreasurySeed _ =>
    unfold stepPool at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hNZ, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNZ
    exact ⟨hSafe, hLt, hDebt, by dsimp only; omega, fun h0 => by dsimp only at h0; omega⟩
  | withdraw _ shares =>
    unfold stepPool at hStep
    have ⟨hNZ, hStep⟩ := ite_err_eq_ok hStep; have ⟨hBal, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hLiq, hStep⟩ := ite_prop_err_eq_ok hStep; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hNZ hBal
    refine ⟨hSafe, hLt, hDebt, by dsimp only; omega, fun h0 => ?_⟩
    dsimp only [expectedLiquidity] at h0 ⊢
    have hEqSup : shares = s.totalDieselShares := by omega
    have hPosSup : 0 < s.totalDieselShares := by omega
    have hCA : convertToAssets s shares = expectedLiquidity s := by
      unfold convertToAssets
      have hB : (s.totalDieselShares == 0) = false := by
        cases hs : s.totalDieselShares with | zero => omega | succ _ => rfl
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hEqSup]; rw [Nat.mul_div_right _ hPosSup]
    unfold expectedLiquidity at hCA; omega

theorem stepCreditAccount_preserves (s : GearboxWorld) (x : CreditAccountAction) (s' : GearboxWorld)
    (hInv : GlobalInv s) (hStep : stepCreditAccount s x = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hLt, hDebt, hTreas, hZero⟩
  cases x with
  | lendCreditAccount _ =>
    unfold stepCreditAccount at hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hG
    exact ⟨hSafe, hLt, by dsimp only; omega, hTreas, fun h0 => by
      have := hZero h0; unfold expectedLiquidity at this ⊢; dsimp only; omega⟩
  | repayCreditAccount _ p =>
    unfold stepCreditAccount at hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG
    refine ⟨hSafe, hLt, by dsimp only; omega, by dsimp only; omega, fun h0 => ?_⟩
    dsimp only at h0
    have hSup0 : s.totalDieselShares = 0 := by omega
    have hMint0 : (if p > 0 then convertToShares s p else 0) = 0 := by omega
    have hP0 : p = 0 := by
      by_cases hp : p > 0
      · simp only [hp, ↓reduceIte, convertToShares, hSup0, beq_self_eq_true, Bool.or_true] at hMint0; omega
      · omega
    have hE0 := hZero hSup0; unfold expectedLiquidity at hE0 ⊢; dsimp only; omega
  | addCollateral _ | updateCollPrice _ =>
    unfold stepCreditAccount at hStep; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hLt, hDebt, hTreas, hZero⟩
  | liquidateCreditAccount disc =>
    unfold stepCreditAccount at hStep
    have ⟨hG, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hG
    refine ⟨hSafe, hLt, by dsimp only; omega, by dsimp only; omega, fun h0 => ?_⟩
    dsimp only [expectedLiquidity] at h0 ⊢
    have hExpPos : 0 < expectedLiquidity s := by unfold expectedLiquidity; omega
    have hSupPos : 0 < s.totalDieselShares := by
      by_cases hS0 : s.totalDieselShares = 0
      · have := hZero hS0; omega
      · omega
    let amt := min ((collTotalValue s * disc) / BPS) s.creditAccountDebt
    let loss := s.creditAccountDebt - amt
    have hLossPos : 0 < loss := by
      by_cases hL0 : loss = 0
      · change s.totalDieselShares - (if loss > 0 then min (convertToShares s loss) s.treasuryShares else 0) = 0 at h0
        simp [hL0] at h0; omega
      · omega
    have hLeConv : s.totalDieselShares ≤ convertToShares s loss := by
      change s.totalDieselShares - (if loss > 0 then min (convertToShares s loss) s.treasuryShares else 0) = 0 at h0
      simp only [hLossPos, ↓reduceIte] at h0; omega
    have hConvEq : convertToShares s loss = (loss * s.totalDieselShares) / expectedLiquidity s := by
      unfold convertToShares
      have h1 : (loss == 0) = false := by cases hl : loss with | zero => omega | succ _ => rfl
      have h2 : (s.totalDieselShares == 0) = false := by
        cases hs : s.totalDieselShares with | zero => omega | succ _ => rfl
      simp [h1, h2]
    rw [hConvEq] at hLeConv
    have hMul : s.totalDieselShares * expectedLiquidity s ≤ s.totalDieselShares * loss := by
      rw [Nat.mul_comm s.totalDieselShares loss]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hLeConv) (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _)
    have hExpLeLoss : s.availableLiquidity + s.totalBorrowed ≤ s.creditAccountDebt - amt :=
      Nat.le_of_mul_le_mul_left hMul hSupPos
    have hClose : ∀ a, a ≤ s.creditAccountDebt →
        s.availableLiquidity + s.totalBorrowed ≤ s.creditAccountDebt - a →
        s.availableLiquidity + a + (s.totalBorrowed - s.creditAccountDebt) = 0 := by intros; omega
    exact hClose amt (Nat.min_le_right _ _) hExpLeLoss

/-- **(a) Pool Liquidity & Diesel Share Conservation**: Every reachable state of Gearbox V3 preserves
    `isSafeErc20`, `creditAccountDebt ≤ totalBorrowed`, `treasuryShares ≤ totalDieselShares`, and
    zero-share conservation (`totalDieselShares = 0 → expectedLiquidity = 0`). -/
theorem gearbox_solvency_inductive :
    ∀ s, Reachable gearboxSystem s →
      isSafeErc20 s.asset ∧ s.creditAccountDebt ≤ s.totalBorrowed ∧
      s.treasuryShares ≤ s.totalDieselShares ∧ (s.totalDieselShares = 0 → expectedLiquidity s = 0) := by
  intro s hR
  have hG := compose2_inductive_invariant initGearbox GlobalInv
    stepPool stepCreditAccount (fun _ h => h) stepPool_preserves stepCreditAccount_preserves s hR
  exact ⟨hG.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2⟩

/-! ### (b) Real Seam: Bad-Debt Loss Socialization onto Passive LP Diesel Holders (`PoolV3.sol:499-525`) -/

private def ceLp : Address := addr 0xB0B
private def ceS0 : GearboxWorld := ⟨0, 0, 0, 0, fun _ => 0, 0, 0, 9000, 10000, specWeth⟩
private def ceS1 : GearboxWorld := ⟨1000, 0, 1000, 0, updMap (fun _ => 0) ceLp 1000, 0, 0, 9000, 10000, specWeth⟩
private def ceS2 : GearboxWorld := ⟨1050, 0, 1050, 50, ceS1.userDieselShares, 0, 0, 9000, 10000, specWeth⟩
private def ceS3 : GearboxWorld := ⟨1050, 0, 1050, 50, ceS1.userDieselShares, 1000, 0, 9000, 10000, specWeth⟩
private def ceS4 : GearboxWorld := ⟨250, 800, 1050, 50, ceS1.userDieselShares, 1000, 800, 9000, 10000, specWeth⟩
private def ceS5 : GearboxWorld := ⟨250, 800, 1050, 50, ceS1.userDieselShares, 1000, 800, 9000, 4000, specWeth⟩
private def ceS6 : GearboxWorld := ⟨630, 0, 1000, 0, ceS1.userDieselShares, 0, 0, 9000, 4000, specWeth⟩

/-- **Counterexample Theorem**: Undercollateralized Credit Account liquidation (`loss = 420 > treasuryBuffer = 50`)
    exhausts treasury Diesel shares (`PoolV3.sol:503-512`) and socializes `370` bad debt onto passive LPs (`1000 → 630`). -/
theorem counterexample_gearbox_credit_loss_socialization_seam :
    ∃ s5 s6, Reachable gearboxSystem s5 ∧ gearboxSystem.step s5 (.b (.liquidateCreditAccount 9500)) = .ok s6 ∧
      s5.treasuryShares = 50 ∧ treasuryBuffer s5 = 50 ∧
      convertToAssets s5 (s5.userDieselShares ceLp) = 1000 ∧ s6.treasuryShares = 0 ∧
      convertToAssets s6 (s6.userDieselShares ceLp) = 630 ∧
      convertToAssets s6 (s6.userDieselShares ceLp) < convertToAssets s5 (s5.userDieselShares ceLp) := by
  have hR0 : Reachable gearboxSystem ceS0 :=
    .init ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, Nat.zero_le _, Nat.zero_le _, fun _ => rfl⟩
  have hR1 : Reachable gearboxSystem ceS1 := .step (a := .a (.deposit ceLp 1000)) hR0 (by
    simp [gearboxSystem, compose2, stepPool, deliveredAmount, specWeth, convertToShares, ceS0, ceS1])
  have hR2 : Reachable gearboxSystem ceS2 := .step (a := .a (.mintTreasurySeed 50)) hR1 (by
    simp [gearboxSystem, compose2, stepPool, deliveredAmount, specWeth, expectedLiquidity, convertToShares, ceS1, ceS2])
  have hR3 : Reachable gearboxSystem ceS3 := .step (a := .b (.addCollateral 1000)) hR2 (by simp [gearboxSystem, compose2, stepCreditAccount, ceS2, ceS3])
  have hR4 : Reachable gearboxSystem ceS4 := .step (a := .b (.lendCreditAccount 800)) hR3 (by simp [gearboxSystem, compose2, stepCreditAccount, ceS3, ceS4])
  have hR5 : Reachable gearboxSystem ceS5 := .step (a := .b (.updateCollPrice 4000)) hR4 (by simp [gearboxSystem, compose2, stepCreditAccount, ceS4, ceS5])
  have hStep : gearboxSystem.step ceS5 (.b (.liquidateCreditAccount 9500)) = .ok ceS6 := by
    simp [gearboxSystem, compose2, stepCreditAccount, collTwv, collTotalValue, expectedLiquidity, convertToShares, BPS, ceS5, ceS6]
  refine ⟨ceS5, ceS6, hR5, hStep, rfl, by decide, ?_, rfl, ?_, ?_⟩ <;> simp [convertToAssets, expectedLiquidity, updMap, ceS5, ceS6, ceS1]

end Evm.Protocols.GearboxV3
