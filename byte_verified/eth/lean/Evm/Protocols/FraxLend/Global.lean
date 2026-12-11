/-
  Evm/Protocols/FraxLend/Global.lean — Formal Verification of FraxLend V3 (Isolated Pair Lending)
  Audited Solidity (`/home/pgi/trading/audits/evm-next125/fraxlend/src/contracts/`):
    `FraxlendPairCore.sol` (43-1277), `FraxlendPair.sol` (44-648), `FraxlendPairConstants.sol` (31-59),
    `FraxlendPairAccessControl.sol` (31-218), `libraries/VaultAccount.sol` (4-39), `VariableInterestRate.sol` (30-182).
  Composes raw subsystems (`stepLender` + `stepBorrowerLiq`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.FraxLend
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def LTV_PRECISION : Nat := 100_000                        -- `FraxlendPairConstants.sol:37` (`1e5`)
def LIQ_PRECISION : Nat := 100_000                        -- `FraxlendPairConstants.sol:38` (`1e5`)
def FEE_PRECISION : Nat := 100_000                        -- `FraxlendPairConstants.sol:40` (`1e5`)
def EXCHANGE_PRECISION : Nat := 1_000_000_000_000_000_000 -- `FraxlendPairConstants.sol:41` (`1e18`)
def MAX_PROTOCOL_FEE : Nat := 50_000                      -- `FraxlendPairConstants.sol:46` (50%)
/-- `VaultAccount` (`libraries/VaultAccount.sol:4-7`) with verbatim `toShares` (`16-25`) & `toAmount` (`29-38`). -/
structure VaultAccount where
  amount : Nat
  shares : Nat
  deriving DecidableEq, Repr, Inhabited
def VaultAccount.toShares (total : VaultAccount) (amt : Nat) (roundUp : Bool) : Nat :=
  if total.amount == 0 then amt else
    let sh := (amt * total.shares) / total.amount
    if roundUp && total.shares > 0 && (sh * total.amount) / total.shares < amt then sh + 1 else sh
def VaultAccount.toAmount (total : VaultAccount) (sh : Nat) (roundUp : Bool) : Nat :=
  if total.shares == 0 then sh else
    let amt := (sh * total.amount) / total.shares
    if roundUp && total.amount > 0 && (amt * total.shares) / total.amount < sh then amt + 1 else amt
inductive FraxLendAccount where | alice | bob | liquidator | protocol deriving DecidableEq, Repr, Inhabited
def updBal (f : FraxLendAccount → Nat) (a : FraxLendAccount) (v : Nat) : FraxLendAccount → Nat :=
  fun x => if x == a then v else f x
def sumAcc (f : FraxLendAccount → Nat) : Nat := f .alice + f .bob + f .liquidator + f .protocol

/-- Global FraxLend V3 isolated lending pair state (`FraxlendPairCore.sol:59-128`, `FraxlendPairAccessControl.sol:45-55`). -/
structure FraxLendWorld where
  totalAsset             : VaultAccount          -- `FraxlendPairCore.sol:118`
  totalBorrow            : VaultAccount          -- `FraxlendPairCore.sol:119`
  totalCollateral        : Nat                   -- `FraxlendPairCore.sol:120`
  userAssetShares        : FraxLendAccount → Nat -- fToken `balanceOf` (`FraxlendPairCore.sol:128`)
  userBorrowShares       : FraxLendAccount → Nat -- `userBorrowShares` (`FraxlendPairCore.sol:126`)
  userCollateral         : FraxLendAccount → Nat -- `userCollateralBalance` (`FraxlendPairCore.sol:124`)
  lowExchangeRate        : Nat                   -- `lowExchangeRate` (`FraxlendPairCore.sol:113`)
  highExchangeRate       : Nat                   -- `highExchangeRate` (`FraxlendPairCore.sol:114`)
  maxLTV                 : Nat                   -- `maxLTV` (`FraxlendPairCore.sol:65`)
  cleanLiquidationFee    : Nat                   -- `cleanLiquidationFee` (`FraxlendPairCore.sol:70`)
  dirtyLiquidationFee    : Nat                   -- `dirtyLiquidationFee` (`FraxlendPairCore.sol:73`)
  protocolLiquidationFee : Nat                   -- `protocolLiquidationFee` (`FraxlendPairCore.sol:76`)
  feeToProtocolRate      : Nat                   -- `feeToProtocolRate` (`FraxlendPairCore.sol:99`)
  isPaused               : Bool                  -- `FraxlendPairAccessControl.sol:45-51`
  asset                  : TokenSpec             -- `assetContract` (`FraxlendPairCore.sol:59`)
  collateral             : TokenSpec             -- `collateralContract` (`FraxlendPairCore.sol:60`)
def totalAssetAvailable (ta tb : VaultAccount) : Nat := ta.amount - tb.amount -- `FraxlendPairCore.sol:208-213`
/-- `_isSolvent` (`FraxlendPairCore.sol:219-228`) & liquidation helpers (`1018-1055`). -/
def isSolvent (s : FraxLendWorld) (b : FraxLendAccount) (rate : Nat) : Bool :=
  if s.maxLTV == 0 then true else
    let bAmt := s.totalBorrow.toAmount (s.userBorrowShares b) true
    if bAmt == 0 then true else if s.userCollateral b == 0 then false
    else decide (((((bAmt * rate) / EXCHANGE_PRECISION) * LTV_PRECISION) / s.userCollateral b) ≤ s.maxLTV)
def liqCollatUnits (s : FraxLendWorld) (sh : Nat) : Nat :=
  (s.totalBorrow.toAmount sh false * s.lowExchangeRate) / EXCHANGE_PRECISION
def liqIsClean (s : FraxLendWorld) (b : FraxLendAccount) (sh : Nat) : Bool :=
  decide (s.userCollateral b ≤ (liqCollatUnits s sh * (LIQ_PRECISION + s.cleanLiquidationFee)) / LIQ_PRECISION)
def liqRawCollat (s : FraxLendWorld) (b : FraxLendAccount) (sh : Nat) : Nat :=
  if liqIsClean s b sh then s.userCollateral b
  else (liqCollatUnits s sh * (LIQ_PRECISION + s.dirtyLiquidationFee)) / LIQ_PRECISION
def liqSharesAdj (s : FraxLendWorld) (b : FraxLendAccount) (sh : Nat) : Nat :=
  if liqIsClean s b sh then s.userBorrowShares b - sh else 0
inductive LendAction where
  | deposit (u : FraxLendAccount) (amt : Nat) | mint (u : FraxLendAccount) (sh : Nat)
  | redeem (u : FraxLendAccount) (sh : Nat)   | withdraw (u : FraxLendAccount) (amt : Nat) deriving DecidableEq, Repr
inductive BorrowLiqAction where
  | addCollateral (u : FraxLendAccount) (amt : Nat) | borrowAsset (b : FraxLendAccount) (bAmt cAmt : Nat)
  | repayAsset (b : FraxLendAccount) (sh : Nat)     | addInterest (earned : Nat)
  | updateExchangeRate (lo hi : Nat)                | liquidate (b : FraxLendAccount) (shLiq : Nat) deriving DecidableEq, Repr

/-- Raw lender deposit/mint/redeem/withdraw subsystem (`FraxlendPairCore.sol:547-735`). -/
def stepLender (s : FraxLendWorld) (act : LendAction) : RuntimeResult FraxLendWorld :=
  match act with
  | .deposit u amt => -- `FraxlendPairCore.sol:571-588`
      let sh := s.totalAsset.toShares amt false
      .ok { s with totalAsset := { amount := s.totalAsset.amount + amt, shares := s.totalAsset.shares + sh }
                   userAssetShares := updBal s.userAssetShares u (s.userAssetShares u + sh) }
  | .mint u sh => -- `FraxlendPairCore.sol:595-612` (verbatim `toAmount(sh, false)` rounds DOWN!)
      let amt := s.totalAsset.toAmount sh false
      .ok { s with totalAsset := { amount := s.totalAsset.amount + amt, shares := s.totalAsset.shares + sh }
                   userAssetShares := updBal s.userAssetShares u (s.userAssetShares u + sh) }
  | .redeem u sh => -- `FraxlendPairCore.sol:678-699`
      if s.isPaused then .error (.Revert "WithdrawPaused") else if s.userAssetShares u < sh then .error .InsufficientBalance
      else let amtOut := s.totalAsset.toAmount sh false
        if totalAssetAvailable s.totalAsset s.totalBorrow < amtOut then .error (.Revert "InsufficientAssetsInContract")
        else .ok { s with totalAsset := { amount := s.totalAsset.amount - amtOut, shares := s.totalAsset.shares - sh }
                          userAssetShares := updBal s.userAssetShares u (s.userAssetShares u - sh) }
  | .withdraw u amt => -- `FraxlendPairCore.sol:714-735`
      if s.isPaused then .error (.Revert "WithdrawPaused") else let sh := s.totalAsset.toShares amt true
        if s.userAssetShares u < sh then .error .InsufficientBalance
        else if totalAssetAvailable s.totalAsset s.totalBorrow < amt then .error (.Revert "InsufficientAssetsInContract")
        else .ok { s with totalAsset := { amount := s.totalAsset.amount - amt, shares := s.totalAsset.shares - sh }
                          userAssetShares := updBal s.userAssetShares u (s.userAssetShares u - sh) }

/-- Raw borrower, interest-accrual, oracle-update, and liquidation subsystem (`FraxlendPairCore.sol:380-528, 757-1091`). -/
def stepBorrowerLiq (s : FraxLendWorld) (act : BorrowLiqAction) : RuntimeResult FraxLendWorld :=
  match act with
  | .addCollateral u amt => -- `FraxlendPairCore.sol:828-849`
      .ok { s with totalCollateral := s.totalCollateral + amt, userCollateral := updBal s.userCollateral u (s.userCollateral u + amt) }
  | .borrowAsset b bAmt cAmt => -- `FraxlendPairCore.sol:757-816`
      if totalAssetAvailable s.totalAsset s.totalBorrow < bAmt then .error (.Revert "InsufficientAssetsInContract")
      else let sh := s.totalBorrow.toShares bAmt true
        let s1 : FraxLendWorld := { s with
          totalBorrow := { amount := s.totalBorrow.amount + bAmt, shares := s.totalBorrow.shares + sh }
          totalCollateral := s.totalCollateral + cAmt, userBorrowShares := updBal s.userBorrowShares b (s.userBorrowShares b + sh)
          userCollateral := updBal s.userCollateral b (s.userCollateral b + cAmt) }
        if !isSolvent s1 b s1.highExchangeRate then .error (.Revert "Insolvent") else .ok s1
  | .repayAsset b sh => -- `FraxlendPairCore.sol:913-955`
      if s.isPaused then .error (.Revert "RepayPaused") else if s.userBorrowShares b < sh then .error .InsufficientBalance
      else let amtRepay := s.totalBorrow.toAmount sh true
        if s.totalBorrow.amount < amtRepay then .error (.Revert "Underflow")
        else .ok { s with totalBorrow := { amount := s.totalBorrow.amount - amtRepay, shares := s.totalBorrow.shares - sh }
                          userBorrowShares := updBal s.userBorrowShares b (s.userBorrowShares b - sh) }
  | .addInterest earned => -- `FraxlendPairCore.sol:384-459`
      let taAmt := s.totalAsset.amount + earned; let feesAmt := (earned * s.feeToProtocolRate) / FEE_PRECISION
      let feesSh := if s.feeToProtocolRate > 0 && taAmt - feesAmt > 0 then (feesAmt * s.totalAsset.shares) / (taAmt - feesAmt) else 0
      .ok { s with totalAsset := { amount := taAmt, shares := s.totalAsset.shares + feesSh }
                   totalBorrow := { s.totalBorrow with amount := s.totalBorrow.amount + earned }
                   userAssetShares := updBal s.userAssetShares .protocol (s.userAssetShares .protocol + feesSh) }
  | .updateExchangeRate lo hi => .ok { s with lowExchangeRate := lo, highExchangeRate := hi }
  | .liquidate b shLiq => -- `FraxlendPairCore.sol:983-1091`
      if s.isPaused then .error (.Revert "LiquidatePaused") else if isSolvent s b s.lowExchangeRate then .error (.Revert "BorrowerSolvent")
      else if s.userBorrowShares b < shLiq then .error (.Revert "Underflow")
      else let rawCollat := liqRawCollat s b shLiq
        if s.userCollateral b < rawCollat then .error (.Revert "Underflow")
        else let feesAmt := (s.protocolLiquidationFee * rawCollat) / LIQ_PRECISION
          let amtRepay := s.totalBorrow.toAmount shLiq true; let shAdj := liqSharesAdj s b shLiq
          let amtAdj := if liqIsClean s b shLiq && shAdj > 0 then s.totalBorrow.toAmount shAdj false else 0
          if s.totalBorrow.amount < amtAdj + amtRepay then .error (.Revert "Underflow")
          else let c1 := updBal s.userCollateral b (s.userCollateral b - rawCollat)
            .ok { s with totalAsset := { s.totalAsset with amount := s.totalAsset.amount - amtAdj }
                         totalBorrow := { amount := s.totalBorrow.amount - amtAdj - amtRepay, shares := s.totalBorrow.shares - (shLiq + shAdj) }
                         totalCollateral := s.totalCollateral - (rawCollat - feesAmt)
                         userBorrowShares := updBal s.userBorrowShares b (s.userBorrowShares b - (shLiq + shAdj))
                         userCollateral := updBal c1 .protocol (c1 .protocol + feesAmt) }

/-- **FraxLend Global Accounting & Solvency Invariant**: exact conservation of fToken shares, borrow shares,
    and collateral; pool solvency (`totalBorrow.amount ≤ totalAsset.amount`); bounded fees; 0-fee tokens. -/
def FraxLendGlobalInv (s : FraxLendWorld) : Prop :=
  sumAcc s.userAssetShares = s.totalAsset.shares ∧ sumAcc s.userBorrowShares = s.totalBorrow.shares ∧
  sumAcc s.userCollateral = s.totalCollateral ∧ s.totalBorrow.amount ≤ s.totalAsset.amount ∧
  s.protocolLiquidationFee ≤ LIQ_PRECISION ∧ s.feeToProtocolRate ≤ MAX_PROTOCOL_FEE ∧
  s.asset.flags.feeBps = 0 ∧ s.collateral.flags.feeBps = 0
def fraxlendSystem (init : FraxLendWorld → Prop) : EvmSystem FraxLendWorld (Action2 LendAction BorrowLiqAction) :=
  compose2 init stepLender stepBorrowerLiq
private theorem sum_upd (f : FraxLendAccount → Nat) (a : FraxLendAccount) (v : Nat) :
    sumAcc (updBal f a v) + f a = sumAcc f + v ∧ f a ≤ sumAcc f := by cases a <;> simp [sumAcc, updBal] <;> omega
theorem stepLender_preserves_inv (s : FraxLendWorld) (act : LendAction) (s' : FraxLendWorld)
    (hInv : FraxLendGlobalInv s) (hStep : stepLender s act = .ok s') : FraxLendGlobalInv s' := by
  rcases hInv with ⟨hA, hB, hC, hSolv, hPlf, hFee, hAF, hCF⟩; cases act with
  | deposit u amt =>
      simp only [stepLender] at hStep; injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.userAssetShares u (s.userAssetShares u + s.totalAsset.toShares amt false); exact ⟨by omega, hB, hC, by omega, hPlf, hFee, hAF, hCF⟩
  | mint u sh =>
      simp only [stepLender] at hStep; injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.userAssetShares u (s.userAssetShares u + sh); exact ⟨by omega, hB, hC, by omega, hPlf, hFee, hAF, hCF⟩
  | redeem u sh =>
      simp only [stepLender] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAvail, hStep⟩; injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv, totalAssetAvailable] at *
      have ⟨h1, hLe⟩ := sum_upd s.userAssetShares u (s.userAssetShares u - sh); exact ⟨by omega, hB, hC, by omega, hPlf, hFee, hAF, hCF⟩
  | withdraw u amt =>
      simp only [stepLender] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAvail, hStep⟩; injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv, totalAssetAvailable] at *
      have ⟨h1, hLe⟩ := sum_upd s.userAssetShares u (s.userAssetShares u - s.totalAsset.toShares amt true); exact ⟨by omega, hB, hC, by omega, hPlf, hFee, hAF, hCF⟩
theorem stepBorrowerLiq_preserves_inv (s : FraxLendWorld) (act : BorrowLiqAction) (s' : FraxLendWorld)
    (hInv : FraxLendGlobalInv s) (hStep : stepBorrowerLiq s act = .ok s') : FraxLendGlobalInv s' := by
  rcases hInv with ⟨hA, hB, hC, hSolv, hPlf, hFee, hAF, hCF⟩; cases act with
  | addCollateral u amt =>
      simp only [stepBorrowerLiq] at hStep; injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.userCollateral u (s.userCollateral u + amt); exact ⟨hA, hB, by omega, hSolv, hPlf, hFee, hAF, hCF⟩
  | borrowAsset b bAmt cAmt =>
      simp only [stepBorrowerLiq] at hStep; rcases ite_err_eq_ok hStep with ⟨hAvail, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv, totalAssetAvailable] at *
      have ⟨h1, _⟩ := sum_upd s.userBorrowShares b (s.userBorrowShares b + s.totalBorrow.toShares bAmt true)
      have ⟨h2, _⟩ := sum_upd s.userCollateral b (s.userCollateral b + cAmt); exact ⟨hA, by omega, by omega, by omega, hPlf, hFee, hAF, hCF⟩
  | repayAsset b sh =>
      simp only [stepBorrowerLiq] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩; injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userBorrowShares b (s.userBorrowShares b - sh); exact ⟨hA, by omega, hC, by omega, hPlf, hFee, hAF, hCF⟩
  | addInterest earned =>
      simp only [stepBorrowerLiq] at hStep; injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.userAssetShares .protocol (s.userAssetShares .protocol +
        if s.feeToProtocolRate > 0 && s.totalAsset.amount + earned - (earned * s.feeToProtocolRate) / FEE_PRECISION > 0
        then ((earned * s.feeToProtocolRate) / FEE_PRECISION * s.totalAsset.shares) /
             (s.totalAsset.amount + earned - (earned * s.feeToProtocolRate) / FEE_PRECISION) else 0)
      exact ⟨by omega, hB, hC, by omega, hPlf, hFee, hAF, hCF⟩
  | updateExchangeRate _ _ => simp only [stepBorrowerLiq] at hStep; injection hStep with hEq; subst hEq; exact ⟨hA, hB, hC, hSolv, hPlf, hFee, hAF, hCF⟩
  | liquidate b shLiq =>
      simp only [stepBorrowerLiq] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSh, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCol, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩
      injection hStep with hEq; subst hEq; simp only [FraxLendGlobalInv]
      have hFeeLe : (s.protocolLiquidationFee * liqRawCollat s b shLiq) / LIQ_PRECISION ≤ liqRawCollat s b shLiq := by
        have h1 := Nat.div_le_div_right (c := LIQ_PRECISION) (Nat.mul_le_mul_right (liqRawCollat s b shLiq) hPlf)
        have h2 : (LIQ_PRECISION * liqRawCollat s b shLiq) / LIQ_PRECISION = liqRawCollat s b shLiq := Nat.mul_div_right _ (by decide)
        omega
      have hAdjLe : shLiq + liqSharesAdj s b shLiq ≤ s.userBorrowShares b := by simp only [liqSharesAdj]; split <;> omega
      have ⟨hB1, hBLe⟩ := sum_upd s.userBorrowShares b (s.userBorrowShares b - (shLiq + liqSharesAdj s b shLiq))
      have ⟨hC1, hCLe⟩ := sum_upd s.userCollateral b (s.userCollateral b - liqRawCollat s b shLiq)
      have ⟨hC2, _⟩ := sum_upd (updBal s.userCollateral b (s.userCollateral b - liqRawCollat s b shLiq)) .protocol
        (updBal s.userCollateral b (s.userCollateral b - liqRawCollat s b shLiq) .protocol + (s.protocolLiquidationFee * liqRawCollat s b shLiq) / LIQ_PRECISION)
      exact ⟨hA, by omega, by omega, by omega, hPlf, hFee, hAF, hCF⟩
/-- **Inductive FraxLend V3 Pair Accounting & Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem fraxlend_accounting_inductive (init : FraxLendWorld → Prop) (hInit : ∀ s, init s → FraxLendGlobalInv s) :
    ∀ s, Reachable (fraxlendSystem init) s → FraxLendGlobalInv s :=
  compose2_inductive_invariant init FraxLendGlobalInv stepLender stepBorrowerLiq hInit stepLender_preserves_inv stepBorrowerLiq_preserves_inv

def witnessFraxState : FraxLendWorld := {
  totalAsset := { amount := 1_000, shares := 1_000 }, totalBorrow := { amount := 800, shares := 800 }, totalCollateral := 1_000,
  userAssetShares := fun a => match a with | .alice => 1_000 | _ => 0,
  userBorrowShares := fun a => match a with | .bob => 800 | _ => 0, userCollateral := fun a => match a with | .bob => 1_000 | _ => 0,
  lowExchangeRate := EXCHANGE_PRECISION, highExchangeRate := EXCHANGE_PRECISION, maxLTV := 80_000,
  cleanLiquidationFee := 10_000, dirtyLiquidationFee := 9_000, protocolLiquidationFee := 0, feeToProtocolRate := 0,
  isPaused := false, asset := specUsdc, collateral := specWeth }
def witnessCrash : FraxLendWorld := { witnessFraxState with lowExchangeRate := 4 * EXCHANGE_PRECISION, highExchangeRate := 4 * EXCHANGE_PRECISION }
def witnessBadDebt : FraxLendWorld := { witnessCrash with
  totalAsset := { amount := 450, shares := 1_000 }, totalBorrow := { amount := 0, shares := 0 }, totalCollateral := 0,
  userBorrowShares := updBal witnessCrash.userBorrowShares .bob 0, userCollateral := updBal (updBal witnessCrash.userCollateral .bob 0) .protocol 0 }
def witnessDiluted : FraxLendWorld := { witnessBadDebt with
  totalAsset := { amount := 450, shares := 1_002 }, userAssetShares := updBal witnessBadDebt.userAssetShares .liquidator 2 }
theorem witnessFraxState_valid : FraxLendGlobalInv witnessFraxState := by refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

/-- **Real Seam / Counterexample Theorem (Bad-Debt Socialization + `mint()` Round-Down Zero-Cost Dilution)**
    (`FraxlendPairCore.sol:595-612, 983-1091`, `libraries/VaultAccount.sol:29-38`):
    After a 4x collateral crash (`exchangeRate = 4e18`), `liquidate .bob 250` writes off `550` bad debt from
    `totalAsset.amount` without burning `totalAsset.shares` (`450 < 1000`). Then `mint .liquidator 2` calls
    `totalAsset.toAmount(2, false) = (2 * 450) / 1000 = 0`, minting `2` fToken shares for **0** underlying cost! -/
theorem counterexample_fraxlend_bad_debt_mint_rounddown_seam :
    FraxLendGlobalInv witnessFraxState ∧
    (∃ s1 s2 s3,
      stepBorrowerLiq witnessFraxState (.updateExchangeRate (4 * EXCHANGE_PRECISION) (4 * EXCHANGE_PRECISION)) = .ok s1 ∧
      stepBorrowerLiq s1 (.liquidate .bob 250) = .ok s2 ∧ FraxLendGlobalInv s2 ∧
      s2.totalAsset.amount = 450 ∧ s2.totalAsset.shares = 1_000 ∧ s2.totalAsset.amount < s2.totalAsset.shares ∧
      stepLender s2 (.mint .liquidator 2) = .ok s3 ∧ FraxLendGlobalInv s3 ∧
      s3.totalAsset.amount = s2.totalAsset.amount ∧ s3.userAssetShares .liquidator = 2 ∧ s3.totalAsset.shares = 1_002) := by
  have h1 : stepBorrowerLiq witnessFraxState (.updateExchangeRate (4 * EXCHANGE_PRECISION) (4 * EXCHANGE_PRECISION)) = .ok witnessCrash := rfl
  have hInv1 := stepBorrowerLiq_preserves_inv _ _ _ witnessFraxState_valid h1
  have h2 : stepBorrowerLiq witnessCrash (.liquidate .bob 250) = .ok witnessBadDebt := by
    simp [stepBorrowerLiq, isSolvent, liqRawCollat, liqSharesAdj, liqIsClean, liqCollatUnits,
          VaultAccount.toAmount, witnessCrash, witnessBadDebt, witnessFraxState, EXCHANGE_PRECISION, LTV_PRECISION, LIQ_PRECISION]
    funext a; cases a <;> rfl
  have hInv2 := stepBorrowerLiq_preserves_inv _ _ _ hInv1 h2
  have h3 : stepLender witnessBadDebt (.mint .liquidator 2) = .ok witnessDiluted := by
    simp [stepLender, VaultAccount.toAmount, witnessBadDebt, witnessDiluted, witnessCrash, witnessFraxState]
  have hInv3 := stepLender_preserves_inv _ _ _ hInv2 h3
  exact ⟨witnessFraxState_valid, witnessCrash, witnessBadDebt, witnessDiluted, h1, h2, hInv2, rfl, rfl, by decide, h3, hInv3, rfl, rfl, rfl⟩

end Evm.Protocols.FraxLend
