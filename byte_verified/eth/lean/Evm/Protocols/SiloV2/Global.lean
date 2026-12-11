/-
  Evm/Protocols/SiloV2/Global.lean — Formal Verification of Silo V2 (`Silo.sol` — Isolated Dual-Vault Lending)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/silo-v2/silo-core/contracts/`):
    `Silo.sol` (36-827), `lib/Actions.sol` (65-228), `lib/SiloERC4626Lib.sol` (43-141: `ProtectedProtection`),
    `lib/SiloLendingLib.sol` (43-212), `lib/SiloMathLib.sol` (15-197: `liquidity`, `_DECIMALS_OFFSET_POW`),
    `lib/SiloSolvencyLib.sol` (31-238: `isSolvent`, `isBelowMaxLtv`),
    `hooks/liquidation/lib/PartialLiquidationExecLib.sol` (12-167), `utils/CrossReentrancyGuard.sol` (6-40).
  Composes raw subsystems (`stepUser` + `stepLiquidate`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.SiloV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BPS : Nat := 10_000
def PRICE_SCALE : Nat := 10_000
def DECIMALS_OFFSET_POW : Nat := 1_000 -- `SiloMathLib.sol:15-18` (`10 ** 3` ERC-4626 virtual offset)

/-- Global state of one Silo V2 isolated dual-vault market (`Silo.sol:118-131`, `ISiloConfig.sol:97-115`). -/
structure SiloV2World where
  collateralAssets : Nat           -- `$.totalAssets[AssetType.Collateral]` (`Silo.sol:126`)
  protectedAssets  : Nat           -- `$.totalAssets[AssetType.Protected]` (`Silo.sol:125`)
  debtAssets       : Nat           -- `$.totalAssets[AssetType.Debt]` (`Silo.sol:127`)
  actualBal        : Nat           -- `IERC20(asset).balanceOf(address(this))` (`SiloERC4626Lib.sol:134`)
  totalCollShares  : Nat           -- `ShareCollateralToken.totalSupply()`
  totalProtShares  : Nat           -- `ShareProtectedCollateralToken.totalSupply()`
  totalDebtShares  : Nat           -- `ShareDebtToken.totalSupply()`
  maxLtvBps        : Nat           -- `ISiloConfig.ConfigData.maxLtv` (`ISiloConfig.sol:108`)
  ltBps            : Nat           -- `ISiloConfig.ConfigData.lt` (`ISiloConfig.sol:109`)
  collPrice        : Nat           -- Paired-silo solvency oracle price (`PRICE_SCALE` = 1.0)
  asset            : TokenSpec     -- Underlying ERC-20 token
  userCollShares   : Address → Nat -- Per-account borrowable collateral shares
  userProtShares   : Address → Nat -- Per-account non-borrowable protected shares
  userDebtShares   : Address → Nat -- Per-account debt shares
  userPairedColl   : Address → Nat -- Per-account collateral posted in the paired silo

def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
def siloLiquidity (collAssets debtAssets : Nat) : Nat := if debtAssets > collAssets then 0 else collAssets - debtAssets -- `SiloMathLib.sol:24-29`
def convertToSharesColl (assets totalAssets totalShares : Nat) : Nat := (assets * (totalShares + DECIMALS_OFFSET_POW)) / (totalAssets + 1)
def convertToAssetsColl (shares totalAssets totalShares : Nat) : Nat := (shares * (totalAssets + 1)) / (totalShares + DECIMALS_OFFSET_POW)
def convertToSharesDebt (assets totalAssets totalShares : Nat) : Nat := if totalShares == 0 || totalAssets == 0 then assets else (assets * totalShares) / totalAssets
def convertToAssetsDebt (shares totalAssets totalShares : Nat) : Nat := if totalShares == 0 then shares else (shares * totalAssets) / totalShares
def isSolventBorrower (s : SiloV2World) (borrower : Address) : Bool := -- `SiloSolvencyLib.sol:31-49`
  decide (convertToAssetsDebt (s.userDebtShares borrower) s.debtAssets s.totalDebtShares * BPS ≤ ((s.userPairedColl borrower * s.collPrice) / PRICE_SCALE) * s.ltBps)
def isBelowMaxLtv (s : SiloV2World) (borrower : Address) : Bool := -- `SiloSolvencyLib.sol:57-76`
  decide (convertToAssetsDebt (s.userDebtShares borrower) s.debtAssets s.totalDebtShares * BPS ≤ ((s.userPairedColl borrower * s.collPrice) / PRICE_SCALE) * s.maxLtvBps)

inductive UserAction where
  | depositCollateral (user : Address) (assets : Nat) | depositProtected (user : Address) (assets : Nat)
  | withdrawCollateral (user : Address) (assets : Nat) | withdrawProtected (user : Address) (assets : Nat)
  | borrow (borrower : Address) (assets : Nat) | repay (borrower : Address) (assets : Nat) deriving DecidableEq, Repr

inductive LiquidateAction where
  | oracleUpdate (newCollPrice : Nat) | liquidate (borrower : Address) (repayAssets seizePairedColl : Nat)
  | realizeBadDebt (borrower : Address) (badDebtAssets : Nat) deriving DecidableEq, Repr

/-- Raw user deposit/withdraw/borrow/repay subsystem (`Silo.sol:208-572`, `Actions.sol:65-228`,
    `SiloERC4626Lib.sol:43-141`, `SiloLendingLib.sol:43-212`). -/
def stepUser (s : SiloV2World) (act : UserAction) : RuntimeResult SiloV2World :=
  match act with
  | .depositCollateral user assets => -- `Silo.sol:208-214`, `SiloERC4626Lib.sol:43-79`
      if assets == 0 then .error (.Revert "ZeroAmount")
      else let shares := convertToSharesColl assets s.collateralAssets s.totalCollShares
      if shares == 0 then .error (.Revert "ReturnZeroShares")
      else let delivered := assets - (assets * s.asset.flags.feeBps) / BPS
      .ok { s with collateralAssets := s.collateralAssets + assets, actualBal := s.actualBal + delivered,
                   totalCollShares := s.totalCollShares + shares, userCollShares := updMap s.userCollShares user (s.userCollShares user + shares) }
  | .depositProtected user assets => -- `Silo.sol:309-320`, `SiloERC4626Lib.sol:43-79`
      if assets == 0 then .error (.Revert "ZeroAmount")
      else let shares := convertToSharesColl assets s.protectedAssets s.totalProtShares
      if shares == 0 then .error (.Revert "ReturnZeroShares")
      else let delivered := assets - (assets * s.asset.flags.feeBps) / BPS
      .ok { s with protectedAssets := s.protectedAssets + assets, actualBal := s.actualBal + delivered,
                   totalProtShares := s.totalProtShares + shares, userProtShares := updMap s.userProtShares user (s.userProtShares user + shares) }
  | .withdrawCollateral user assets => -- `Silo.sol:247-260`, `SiloERC4626Lib.sol:89-141`
      if assets == 0 || s.totalCollShares == 0 then .error (.Revert "NothingToWithdraw")
      else if assets > siloLiquidity s.collateralAssets s.debtAssets then .error (.Revert "NotEnoughLiquidity")
      else if assets > s.actualBal || (s.protectedAssets != 0 && s.actualBal - assets < s.protectedAssets) then .error (.Revert "ProtectedProtection")
      else let shares := convertToSharesColl assets s.collateralAssets s.totalCollShares
      if shares == 0 || shares > s.userCollShares user || shares > s.totalCollShares then .error .InsufficientBalance
      else .ok { s with collateralAssets := s.collateralAssets - assets, actualBal := s.actualBal - assets,
                        totalCollShares := s.totalCollShares - shares, userCollShares := updMap s.userCollShares user (s.userCollShares user - shares) }
  | .withdrawProtected user assets => -- `Silo.sol:367-380`, `SiloERC4626Lib.sol:89-141`
      if assets == 0 || s.totalProtShares == 0 then .error (.Revert "NothingToWithdraw")
      else if assets > s.protectedAssets then .error (.Revert "NotEnoughLiquidity")
      else if assets > s.actualBal then .error (.Revert "ProtectedProtection")
      else let shares := convertToSharesColl assets s.protectedAssets s.totalProtShares
      if shares == 0 || shares > s.userProtShares user || shares > s.totalProtShares then .error .InsufficientBalance
      else .ok { s with protectedAssets := s.protectedAssets - assets, actualBal := s.actualBal - assets,
                        totalProtShares := s.totalProtShares - shares, userProtShares := updMap s.userProtShares user (s.userProtShares user - shares) }
  | .borrow borrower assets => -- `Silo.sol:435-455`, `Actions.sol:155-186`, `SiloLendingLib.sol:172-212`
      if assets == 0 then .error (.Revert "ZeroAmount")
      else if assets > siloLiquidity s.collateralAssets s.debtAssets then .error (.Revert "NotEnoughLiquidity")
      else if assets > s.actualBal then .error .InsufficientBalance
      else let shares := convertToSharesDebt assets s.debtAssets s.totalDebtShares
      if shares == 0 then .error (.Revert "ReturnZeroShares")
      else let s' := { s with debtAssets := s.debtAssets + assets, actualBal := s.actualBal - assets,
                              totalDebtShares := s.totalDebtShares + shares, userDebtShares := updMap s.userDebtShares borrower (s.userDebtShares borrower + shares) }
      if !isBelowMaxLtv s' borrower then .error (.Revert "AboveMaxLtv") else .ok s'
  | .repay borrower assets => -- `Silo.sol:557-572`, `SiloLendingLib.sol:43-92`
      if assets == 0 then .error (.Revert "ZeroAmount")
      else if assets > s.debtAssets then .error (.Revert "RepayTooHigh")
      else let shares := convertToSharesDebt assets s.debtAssets s.totalDebtShares
      if shares > s.userDebtShares borrower || shares > s.totalDebtShares then .error .InsufficientBalance
      else let delivered := assets - (assets * s.asset.flags.feeBps) / BPS
      .ok { s with debtAssets := s.debtAssets - assets, actualBal := s.actualBal + delivered,
                   totalDebtShares := s.totalDebtShares - shares, userDebtShares := updMap s.userDebtShares borrower (s.userDebtShares borrower - shares) }

/-- Raw oracle, liquidation, and isolated bad-debt subsystem (`PartialLiquidationExecLib.sol:12-167`, `SiloMathLib.sol:117`). -/
def stepLiquidate (s : SiloV2World) (act : LiquidateAction) : RuntimeResult SiloV2World :=
  match act with
  | .oracleUpdate newCollPrice =>
      if newCollPrice == 0 then .error (.Revert "InvalidOraclePrice") else .ok { s with collPrice := newCollPrice }
  | .liquidate borrower repayAssets seizePairedColl => -- `PartialLiquidationExecLib.sol:122-166`
      if isSolventBorrower s borrower then .error (.Revert "UserIsSolvent")
      else if repayAssets == 0 || repayAssets > s.debtAssets then .error (.Revert "RepayTooHigh")
      else if seizePairedColl > s.userPairedColl borrower then .error .InsufficientBalance
      else let burnShares := convertToSharesDebt repayAssets s.debtAssets s.totalDebtShares
      if burnShares > s.userDebtShares borrower || burnShares > s.totalDebtShares then .error .InsufficientBalance
      else let delivered := repayAssets - (repayAssets * s.asset.flags.feeBps) / BPS
      .ok { s with debtAssets := s.debtAssets - repayAssets, actualBal := s.actualBal + delivered, totalDebtShares := s.totalDebtShares - burnShares,
                   userDebtShares := updMap s.userDebtShares borrower (s.userDebtShares borrower - burnShares),
                   userPairedColl := updMap s.userPairedColl borrower (s.userPairedColl borrower - seizePairedColl) }
  | .realizeBadDebt borrower badDebtAssets => -- `SiloMathLib.sol:117`, `PartialLiquidationExecLib.sol:136-144`
      if s.userPairedColl borrower != 0 then .error (.Revert "CollateralRemaining")
      else if badDebtAssets == 0 || badDebtAssets > s.debtAssets || badDebtAssets > s.collateralAssets then .error (.Revert "InvalidBadDebt")
      else let burnShares := convertToSharesDebt badDebtAssets s.debtAssets s.totalDebtShares
      if burnShares > s.userDebtShares borrower || burnShares > s.totalDebtShares then .error .InsufficientBalance
      else .ok { s with collateralAssets := s.collateralAssets - badDebtAssets, debtAssets := s.debtAssets - badDebtAssets,
                        totalDebtShares := s.totalDebtShares - burnShares, userDebtShares := updMap s.userDebtShares borrower (s.userDebtShares borrower - burnShares) }

/-- **Silo V2 Isolated Dual-Vault Solvency Invariant**: `actualBal + debtAssets ≥ collateralAssets + protectedAssets`
    and non-borrowable `actualBal ≥ protectedAssets` (`ProtectedProtection`), with valid LTV config and zero-fee ERC-20. -/
def GlobalInv (s : SiloV2World) : Prop :=
  s.actualBal + s.debtAssets ≥ s.collateralAssets + s.protectedAssets ∧
  s.actualBal ≥ s.protectedAssets ∧ s.maxLtvBps ≤ s.ltBps ∧ s.ltBps ≤ BPS ∧ s.asset.flags.feeBps = 0

/-- Wrapper-free composed Silo V2 system (`stepUser` + `stepLiquidate`). -/
def silov2System (init : SiloV2World → Prop) : EvmSystem SiloV2World (Action2 UserAction LiquidateAction) :=
  compose2 init stepUser stepLiquidate

theorem stepUser_preserves_inv (s : SiloV2World) (act : UserAction) (s' : SiloV2World)
    (hInv : GlobalInv s) (hStep : stepUser s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSolv, hProt, hLtv, hLt, hFee0⟩
  cases act with
  | depositCollateral _ _ | depositProtected _ _ =>
      simp only [stepUser, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]; exact ⟨by omega, by omega, hLtv, hLt, hFee0⟩
  | withdrawCollateral _ _ =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      simp only [siloLiquidity] at hLiq; split at hLiq <;> exact ⟨by omega, by omega, hLtv, hLt, hFee0⟩
  | withdrawProtected _ _ =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hP, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]; exact ⟨by omega, by omega, hLtv, hLt, hFee0⟩
  | borrow _ _ =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      simp only [siloLiquidity] at hLiq; split at hLiq <;> exact ⟨by omega, by omega, hLtv, hLt, hFee0⟩
  | repay _ _ =>
      simp only [stepUser, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDebt, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]; exact ⟨by omega, by omega, hLtv, hLt, hFee0⟩

theorem stepLiquidate_preserves_inv (s : SiloV2World) (act : LiquidateAction) (s' : SiloV2World)
    (hInv : GlobalInv s) (hStep : stepLiquidate s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSolv, hProt, hLtv, hLt, hFee0⟩
  cases act with
  | oracleUpdate _ =>
      simp only [stepLiquidate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSolv, hProt, hLtv, hLt, hFee0⟩
  | liquidate _ repayAssets _ =>
      simp only [stepLiquidate, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDebt, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      have hR : repayAssets ≤ s.debtAssets := by simp at hDebt; omega
      exact ⟨by omega, by omega, hLtv, hLt, hFee0⟩
  | realizeBadDebt _ badDebtAssets =>
      simp only [stepLiquidate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBad, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      have hB : badDebtAssets ≤ s.debtAssets ∧ badDebtAssets ≤ s.collateralAssets := by simp at hBad; omega
      exact ⟨by omega, hProt, hLtv, hLt, hFee0⟩

/-- **Inductive Isolated Vault Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem silov2_solvency_inductive (init : SiloV2World → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (silov2System init) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepUser stepLiquidate hInit stepUser_preserves_inv stepLiquidate_preserves_inv

def aliceAddr : Address := addr 0xA11CE
def bobAddr : Address := addr 0xB0B
def charlieAddr : Address := addr 0xC4A1
def witnessSiloState : SiloV2World := {
  collateralAssets := 1_000, protectedAssets := 500, debtAssets := 0, actualBal := 1_500,
  totalCollShares := 1_000_000, totalProtShares := 500_000, totalDebtShares := 0,
  maxLtvBps := 8_000, ltBps := 8_500, collPrice := 10_000, asset := specWeth,
  userCollShares := updMap (fun _ => 0) aliceAddr 1_000_000, userProtShares := updMap (fun _ => 0) bobAddr 500_000,
  userDebtShares := fun _ => 0, userPairedColl := updMap (fun _ => 0) charlieAddr 1_000 }
private def wS1 : SiloV2World := { witnessSiloState with debtAssets := 800, actualBal := 700, totalDebtShares := 800, userDebtShares := updMap (fun _ => 0) charlieAddr 800 }
private def wS2 : SiloV2World := { wS1 with collPrice := 3_000 }
private def wS3 : SiloV2World := { wS2 with debtAssets := 500, actualBal := 1_000, totalDebtShares := 500, userDebtShares := updMap wS2.userDebtShares charlieAddr 500, userPairedColl := updMap wS2.userPairedColl charlieAddr 0 }
private def wS4 : SiloV2World := { wS3 with collateralAssets := 500, debtAssets := 0, totalDebtShares := 0, userDebtShares := updMap wS3.userDebtShares charlieAddr 0 }
private def wS5 : SiloV2World := { wS4 with protectedAssets := 0, actualBal := 500, totalProtShares := 0, userProtShares := updMap wS4.userProtShares bobAddr 0 }

/-- **Real Seam / Counterexample Theorem (Isolated Pair Bad-Debt Collateral Dilution vs Protected Isolation)**
    (`Silo.sol:125-127`, `SiloERC4626Lib.sol:114-136`, `SiloMathLib.sol:24-29, 117`, `PartialLiquidationExecLib.sol:136-144`). -/
theorem counterexample_silov2_isolated_bad_debt_seam :
    ∃ s1 s2 s3 s4 s5, GlobalInv witnessSiloState ∧ stepUser witnessSiloState (.borrow charlieAddr 800) = .ok s1 ∧
      stepLiquidate s1 (.oracleUpdate 3_000) = .ok s2 ∧ isSolventBorrower s2 charlieAddr = false ∧
      stepLiquidate s2 (.liquidate charlieAddr 300 1_000) = .ok s3 ∧
      stepLiquidate s3 (.realizeBadDebt charlieAddr 500) = .ok s4 ∧
      Reachable (silov2System (· = witnessSiloState)) s4 ∧ GlobalInv s4 ∧
      convertToAssetsColl (witnessSiloState.userCollShares aliceAddr)
        witnessSiloState.collateralAssets witnessSiloState.totalCollShares = 1_000 ∧
      convertToAssetsColl (s4.userCollShares aliceAddr) s4.collateralAssets s4.totalCollShares = 500 ∧
      stepUser s4 (.withdrawCollateral aliceAddr 1_000) = .error (.Revert "NotEnoughLiquidity") ∧
      s4.protectedAssets = 500 ∧ stepUser s4 (.withdrawProtected bobAddr 500) = .ok s5 ∧ s5.protectedAssets = 0 := by
  have hInv0 : GlobalInv witnessSiloState := ⟨by decide, by decide, by decide, by decide, rfl⟩
  have h1 : stepUser witnessSiloState (.borrow charlieAddr 800) = .ok wS1 := by
    simp [stepUser, siloLiquidity, convertToSharesDebt, isBelowMaxLtv, convertToAssetsDebt, updMap, witnessSiloState, wS1, charlieAddr, BPS, PRICE_SCALE]
  have h2 : stepLiquidate wS1 (.oracleUpdate 3_000) = .ok wS2 := by simp [stepLiquidate, wS2]
  have hIns : isSolventBorrower wS2 charlieAddr = false := by
    simp [isSolventBorrower, convertToAssetsDebt, updMap, wS2, wS1, witnessSiloState, charlieAddr, BPS, PRICE_SCALE]
  have h3 : stepLiquidate wS2 (.liquidate charlieAddr 300 1_000) = .ok wS3 := by
    simp only [stepLiquidate, hIns]; simp [convertToSharesDebt, updMap, wS2, wS1, wS3, witnessSiloState, charlieAddr, specWeth, BPS]
  have h4 : stepLiquidate wS3 (.realizeBadDebt charlieAddr 500) = .ok wS4 := by
    simp [stepLiquidate, convertToSharesDebt, updMap, wS3, wS4, wS2, wS1, witnessSiloState, charlieAddr]
  have hReach4 : Reachable (silov2System (· = witnessSiloState)) wS4 :=
    .step (.step (.step (.step (.init rfl) (a := .a (.borrow charlieAddr 800)) h1) (a := .b (.oracleUpdate 3_000)) h2)
      (a := .b (.liquidate charlieAddr 300 1_000)) h3) (a := .b (.realizeBadDebt charlieAddr 500)) h4
  have hInv4 := silov2_solvency_inductive (· = witnessSiloState) (fun _ h => h ▸ hInv0) wS4 hReach4
  have h5 : stepUser wS4 (.withdrawProtected bobAddr 500) = .ok wS5 := by
    simp [stepUser, convertToSharesColl, updMap, wS4, wS5, wS3, wS2, wS1, witnessSiloState, bobAddr, DECIMALS_OFFSET_POW]
  refine ⟨wS1, wS2, wS3, wS4, wS5, hInv0, h1, h2, hIns, h3, h4, hReach4, hInv4, ?_, ?_, ?_, rfl, h5, rfl⟩
  · simp [convertToAssetsColl, updMap, witnessSiloState, aliceAddr, DECIMALS_OFFSET_POW]
  · simp [convertToAssetsColl, updMap, wS4, wS3, wS2, wS1, witnessSiloState, aliceAddr, DECIMALS_OFFSET_POW]
  · simp [stepUser, siloLiquidity, wS4, wS3, wS2, wS1, witnessSiloState]

end Evm.Protocols.SiloV2
