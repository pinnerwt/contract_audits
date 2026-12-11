/-
  Evm/Protocols/TermFinance/Global.lean — Formal Verification of Term Finance (Fixed-Rate Repo Auctions)
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/term/contracts/`):
    `TermAuction.sol` (209-354, 1199-1254), `TermRepoLocker.sol` (53-160),
    `TermRepoServicer.sol` (218-253, 392-529, 662-692, 720-754, 931-1104),
    `TermRepoCollateralManager.sol` (468-618, 676-683, 778-829, 866-910, 1143-1293),
    `TermRepoToken.sol` (25-58, 165-276, 312-338).
  Composes raw subsystems (`stepRepoLifecycle` + `stepDefaultAdmin`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.TermFinance
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def EXP_SCALE : Nat := 1_000_000_000_000_000_000 -- `ExponentialNoError.sol` (`1e18`)
def PAR_DUST_TOLERANCE : Nat := 10_000           -- `TermRepoServicer.sol:407` (`10 ** 4`)
inductive TermAccount where | alice | bob | liquidator | treasury deriving DecidableEq, Repr, Inhabited

/-- Global Term Finance fixed-rate repo state (`TermAuction`, `TermRepoToken`, `TermRepoServicer`,
    `TermRepoCollateralManager`, `TermRepoLocker`). -/
structure TermWorld where
  totalRepoSupply          : Nat               -- `TermRepoToken.totalSupply()` (`TermRepoToken.sol:168`)
  repoBalances             : TermAccount → Nat -- `TermRepoToken.balanceOf` (`TermRepoToken.sol:25-36`)
  repurchaseDebt           : TermAccount → Nat -- `TermRepoServicer.repurchaseExposureLedger` (`TermRepoServicer.sol:107`)
  totalOutstandingExposure : Nat               -- `TermRepoServicer.totalOutstandingRepurchaseExposure` (`TermRepoServicer.sol:61`)
  totalRepurchaseCollected : Nat               -- `TermRepoServicer.totalRepurchaseCollected` (`TermRepoServicer.sol:64`)
  shortfallHaircutMantissa : Nat               -- `TermRepoServicer.shortfallHaircutMantissa` (`TermRepoServicer.sol:79, 1049-1057`)
  lockedCollateral         : TermAccount → Nat -- `TermRepoCollateralManager.lockedCollateralLedger` (`TermRepoCollateralManager.sol:112-113`)
  encumberedCollateral     : Nat               -- `TermRepoCollateralManager.encumberedCollateralBalances` (`TermRepoCollateralManager.sol:99`)
  liquidationsPaused       : Bool              -- `TermRepoCollateralManager.liquidationsPaused` (`TermRepoCollateralManager.sol:60, 866-874`)
  transfersPaused          : Bool              -- `TermRepoLocker.transfersPaused` (`TermRepoLocker.sol:43, 144-152`)
  matured                  : Bool              -- `block.timestamp > redemptionTimestamp` / `endOfRepurchaseWindow`
  purchaseToken            : TokenSpec         -- `TermRepoServicer.purchaseToken` (`TermRepoServicer.sol:85`)

def updAcc (f : TermAccount → Nat) (a : TermAccount) (v : Nat) : TermAccount → Nat := fun x => if x == a then v else f x
def sumAcc (f : TermAccount → Nat) : Nat := f .alice + f .bob + f .liquidator + f .treasury
inductive RepoLifecycleAction where
  | clearAuction (lender borrower : TermAccount) (repurchasePrice collateralAmt : Nat)
  | submitRepurchase (borrower : TermAccount) (amount : Nat)
  | redeemTermRepoTokens (redeemer : TermAccount) (amount : Nat) deriving DecidableEq, Repr
inductive DefaultAdminAction where
  | batchDefault (borrower liq : TermAccount) (closureAmount seizureAmount : Nat)
  | advanceToMaturity | setLiquidationsPaused (paused : Bool) | setTransfersPaused (paused : Bool) deriving DecidableEq, Repr

/-- Raw auction clearing, borrower repurchase, and lender par/pro-rata redemption subsystem
    (`TermAuction.sol:209-290`, `TermRepoServicer.sol:392-529, 720-754, 985-1104`,
     `TermRepoCollateralManager.sol:778-829`, `TermRepoLocker.sol:110-138`). -/
def stepRepoLifecycle (s : TermWorld) (act : RepoLifecycleAction) : RuntimeResult TermWorld :=
  match act with
  | .clearAuction lender borrower repurchasePrice collateralAmt =>
      if s.matured then .error (.Revert "AfterMaturity")
      else if s.transfersPaused then .error (.Revert "TermRepoLockerTransfersPaused")
      else if repurchasePrice == 0 || collateralAmt == 0 then .error (.Revert "InvalidParameters")
      else if s.shortfallHaircutMantissa != 0 then .error (.Revert "TermRepoNotBalanced")
      else .ok { s with
        totalRepoSupply := s.totalRepoSupply + repurchasePrice,
        totalOutstandingExposure := s.totalOutstandingExposure + repurchasePrice,
        encumberedCollateral := s.encumberedCollateral + collateralAmt,
        repoBalances := updAcc s.repoBalances lender (s.repoBalances lender + repurchasePrice),
        repurchaseDebt := updAcc s.repurchaseDebt borrower (s.repurchaseDebt borrower + repurchasePrice),
        lockedCollateral := updAcc s.lockedCollateral borrower (s.lockedCollateral borrower + collateralAmt) }
  | .submitRepurchase borrower amount =>
      if s.transfersPaused then .error (.Revert "TermRepoLockerTransfersPaused")
      else if amount == 0 then .error (.Revert "InvalidParameters")
      else if s.repurchaseDebt borrower == 0 then .error (.Revert "ZeroBorrowerRepurchaseObligation")
      else if amount > s.repurchaseDebt borrower then .error (.Revert "RepurchaseAmountTooHigh")
      else
        let newDebt := s.repurchaseDebt borrower - amount
        let unlocked := if newDebt == 0 then s.lockedCollateral borrower else 0
        .ok { s with
          totalOutstandingExposure := s.totalOutstandingExposure - amount,
          totalRepurchaseCollected := s.totalRepurchaseCollected + amount,
          encumberedCollateral := s.encumberedCollateral - unlocked,
          repurchaseDebt := updAcc s.repurchaseDebt borrower newDebt,
          lockedCollateral := updAcc s.lockedCollateral borrower (s.lockedCollateral borrower - unlocked) }
  | .redeemTermRepoTokens redeemer amount =>
      if !s.matured then .error (.Revert "RedemptionPeriodNotOpen")
      else if s.transfersPaused then .error (.Revert "TermRepoLockerTransfersPaused")
      else if s.repoBalances redeemer == 0 || amount == 0 then .error (.Revert "ZeroTermRepoTokenBalance")
      else if amount > s.repoBalances redeemer then .error .InsufficientBalance
      else if s.totalRepoSupply ≤ s.totalRepurchaseCollected + PAR_DUST_TOLERANCE then
        let payout := min amount s.totalRepurchaseCollected -- `_parRedemption` (`TermRepoServicer.sol:405-409, 1006-1046`)
        .ok { s with
          totalRepoSupply := s.totalRepoSupply - amount, totalRepurchaseCollected := s.totalRepurchaseCollected - payout,
          repoBalances := updAcc s.repoBalances redeemer (s.repoBalances redeemer - amount) }
      else if s.encumberedCollateral == 0 then
        let denom := s.totalRepurchaseCollected + s.totalOutstandingExposure -- `_proRataRedemption` (`TermRepoServicer.sol:1048-1104`)
        let haircut := if s.shortfallHaircutMantissa == 0 then
            if denom == 0 then 0 else (s.totalRepurchaseCollected * EXP_SCALE) / denom else s.shortfallHaircutMantissa
        let payout := min ((haircut * amount) / EXP_SCALE) s.totalRepurchaseCollected
        .ok { s with
          totalRepoSupply := s.totalRepoSupply - amount, totalRepurchaseCollected := s.totalRepurchaseCollected - payout,
          repoBalances := updAcc s.repoBalances redeemer (s.repoBalances redeemer - amount), shortfallHaircutMantissa := haircut }
      else .error (.Revert "EncumberedCollateralRemaining") -- `TermRepoServicer.sol:412-414`

/-- Raw post-window default liquidation and admin pause subsystem
    (`TermRepoCollateralManager.sol:468-543, 866-874, 1143-1151, 1244-1293`,
     `TermRepoServicer.sol:662-668`, `TermRepoLocker.sol:144-152`). -/
def stepDefaultAdmin (s : TermWorld) (act : DefaultAdminAction) : RuntimeResult TermWorld :=
  match act with
  | .batchDefault borrower liq closureAmount seizureAmount =>
      if s.liquidationsPaused then .error (.Revert "LiquidationsPaused")
      else if s.transfersPaused then .error (.Revert "TermRepoLockerTransfersPaused")
      else if !s.matured then .error (.Revert "DefaultsClosed")
      else if liq == borrower then .error (.Revert "SelfLiquidationNotPermitted")
      else if s.repurchaseDebt borrower == 0 then .error (.Revert "ZeroBorrowerRepurchaseObligation")
      else if closureAmount == 0 then .error (.Revert "ZeroLiquidationNotPermitted")
      else if closureAmount > s.repurchaseDebt borrower then
        .error (.Revert "TotalRepaymentGreaterThanBorrowerRepurchaseObligation")
      else if seizureAmount > s.lockedCollateral borrower then
        .error (.Revert "InsufficientCollateralForLiquidationRepayment")
      else
        let newDebt := s.repurchaseDebt borrower - closureAmount
        let remColl := s.lockedCollateral borrower - seizureAmount
        let unencumbered := if newDebt == 0 then remColl else 0
        .ok { s with
          repurchaseDebt := updAcc s.repurchaseDebt borrower newDebt,
          totalOutstandingExposure := s.totalOutstandingExposure - closureAmount,
          totalRepurchaseCollected := s.totalRepurchaseCollected + closureAmount,
          lockedCollateral := updAcc s.lockedCollateral borrower (remColl - unencumbered),
          encumberedCollateral := s.encumberedCollateral - seizureAmount - unencumbered }
  | .advanceToMaturity => .ok { s with matured := true }
  | .setLiquidationsPaused p => .ok { s with liquidationsPaused := p }
  | .setTransfersPaused p => .ok { s with transfersPaused := p }

/-- **Term Finance Global Repo & Collateral Conservation Invariant**: exact `TermRepoToken`, debt, and collateral conservation. -/
def TermGlobalInv (s : TermWorld) : Prop :=
  sumAcc s.repoBalances = s.totalRepoSupply ∧ sumAcc s.repurchaseDebt = s.totalOutstandingExposure ∧
  sumAcc s.lockedCollateral = s.encumberedCollateral ∧ s.purchaseToken.flags.feeBps = 0

/-- Wrapper-free composed Term Finance repo system (`stepRepoLifecycle` + `stepDefaultAdmin`). -/
def termFinanceSystem (init : TermWorld → Prop) : EvmSystem TermWorld (Action2 RepoLifecycleAction DefaultAdminAction) :=
  compose2 init stepRepoLifecycle stepDefaultAdmin

private theorem sum_upd (f : TermAccount → Nat) (a : TermAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v ∧ f a ≤ sumAcc f := by
  cases a <;> simp [sumAcc, updAcc] <;> omega

theorem stepRepoLifecycle_preserves_inv (s : TermWorld) (act : RepoLifecycleAction) (s' : TermWorld)
    (hInv : TermGlobalInv s) (hStep : stepRepoLifecycle s act = .ok s') : TermGlobalInv s' := by
  rcases hInv with ⟨hRepo, hDebt, hColl, hFee0⟩
  cases act with
  | clearAuction lender borrower repurchasePrice collateralAmt =>
      simp only [stepRepoLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [TermGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.repoBalances lender (s.repoBalances lender + repurchasePrice)
      have ⟨h2, _⟩ := sum_upd s.repurchaseDebt borrower (s.repurchaseDebt borrower + repurchasePrice)
      have ⟨h3, _⟩ := sum_upd s.lockedCollateral borrower (s.lockedCollateral borrower + collateralAmt)
      exact ⟨by omega, by omega, by omega, hFee0⟩
  | submitRepurchase borrower amount =>
      simp only [stepRepoLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩
      injection hStep with hEq; subst hEq; simp only [TermGlobalInv]
      have ⟨h2, hLe2⟩ := sum_upd s.repurchaseDebt borrower (s.repurchaseDebt borrower - amount)
      have ⟨h3, hLe3⟩ := sum_upd s.lockedCollateral borrower
        (s.lockedCollateral borrower - if (s.repurchaseDebt borrower - amount == 0) then s.lockedCollateral borrower else 0)
      split at h3 <;> simp_all <;> omega
  | redeemTermRepoTokens redeemer amount =>
      simp only [stepRepoLifecycle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      have ⟨h1, hLe1⟩ := sum_upd s.repoBalances redeemer (s.repoBalances redeemer - amount)
      by_cases hPar : s.totalRepoSupply ≤ s.totalRepurchaseCollected + PAR_DUST_TOLERANCE
      · simp only [hPar, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        simp only [TermGlobalInv]; exact ⟨by omega, hDebt, hColl, hFee0⟩
      · simp only [hPar, ↓reduceIte] at hStep
        by_cases hEnc : s.encumberedCollateral = 0
        · simp only [hEnc, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
          simp only [TermGlobalInv]; exact ⟨by omega, hDebt, by omega, hFee0⟩
        · have hNe : (s.encumberedCollateral == 0) = false := by simp [hEnc]
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep

theorem stepDefaultAdmin_preserves_inv (s : TermWorld) (act : DefaultAdminAction) (s' : TermWorld)
    (hInv : TermGlobalInv s) (hStep : stepDefaultAdmin s act = .ok s') : TermGlobalInv s' := by
  rcases hInv with ⟨hRepo, hDebt, hColl, hFee0⟩
  cases act with
  | batchDefault borrower liq closureAmount seizureAmount =>
      simp only [stepDefaultAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hClos, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSeiz, hStep⟩
      injection hStep with hEq; subst hEq; simp only [TermGlobalInv]
      have ⟨h2, hLe2⟩ := sum_upd s.repurchaseDebt borrower (s.repurchaseDebt borrower - closureAmount)
      have ⟨h3, hLe3⟩ := sum_upd s.lockedCollateral borrower
        (s.lockedCollateral borrower - seizureAmount -
          if (s.repurchaseDebt borrower - closureAmount == 0) then s.lockedCollateral borrower - seizureAmount else 0)
      split at h3 <;> simp_all <;> omega
  | advanceToMaturity | setLiquidationsPaused _ | setTransfersPaused _ =>
      simp only [stepDefaultAdmin] at hStep; injection hStep with hEq; subst hEq; exact ⟨hRepo, hDebt, hColl, hFee0⟩

/-- **Inductive Repo-Token, Debt & Collateral Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem term_finance_conservation_inductive (init : TermWorld → Prop) (hInit : ∀ s, init s → TermGlobalInv s) :
    ∀ s, Reachable (termFinanceSystem init) s → TermGlobalInv s :=
  compose2_inductive_invariant init TermGlobalInv stepRepoLifecycle stepDefaultAdmin
    hInit stepRepoLifecycle_preserves_inv stepDefaultAdmin_preserves_inv

def witnessTermInit : TermWorld := {
  totalRepoSupply := 0, repoBalances := fun _ => 0, repurchaseDebt := fun _ => 0, totalOutstandingExposure := 0,
  totalRepurchaseCollected := 0, shortfallHaircutMantissa := 0, lockedCollateral := fun _ => 0, encumberedCollateral := 0,
  liquidationsPaused := false, transfersPaused := false, matured := false, purchaseToken := specUsdc }
def witnessCleared : TermWorld := { witnessTermInit with
  totalRepoSupply := 1_050_000, totalOutstandingExposure := 1_050_000, encumberedCollateral := 500_000,
  repoBalances := fun a => if a == .alice then 1_050_000 else 0,
  repurchaseDebt := fun a => if a == .bob then 1_050_000 else 0,
  lockedCollateral := fun a => if a == .bob then 500_000 else 0 }
def witnessMatured : TermWorld := { witnessCleared with matured := true }
def witnessUnderwaterDefaulted : TermWorld := { witnessMatured with
  totalOutstandingExposure := 420_000, totalRepurchaseCollected := 630_000, encumberedCollateral := 0,
  repurchaseDebt := fun a => if a == .bob then 420_000 else 0, lockedCollateral := fun _ => 0 }
def witnessHaircutRedeemed : TermWorld := { witnessUnderwaterDefaulted with
  totalRepoSupply := 0, repoBalances := fun _ => 0,
  totalRepurchaseCollected := 0, shortfallHaircutMantissa := 600_000_000_000_000_000 }

theorem witnessTermInit_valid : TermGlobalInv witnessTermInit := ⟨rfl, rfl, rfl, rfl⟩

/-- **Real Seam / Counterexample Theorem (Underwater Default Pro-Rata Shortfall Socialization & Redemption Lock)**
    (`TermRepoServicer.sol:392-415, 1048-1104`, `TermRepoCollateralManager.sol:468-543, 1244-1293`):
    Auction clears `1_050_000` repo tokens to Alice backed by Bob's `500_000` collateral. After maturity,
    Bob defaults; while collateral is encumbered, `redeemTermRepoTokens` reverts (`"EncumberedCollateralRemaining"`).
    Underwater `batchDefault` covers only `630_000` (60%) while seizing all `500_000` collateral, leaving `420_000`
    bad debt. Alice then redeems via `_proRataRedemption`, locking `shortfallHaircutMantissa = 0.6e18` (40% loss). -/
theorem counterexample_term_finance_underwater_default_shortfall_seam :
    TermGlobalInv witnessTermInit ∧
    (∃ s1 s2 s3 s4,
      stepRepoLifecycle witnessTermInit (.clearAuction .alice .bob 1_050_000 500_000) = .ok s1 ∧ TermGlobalInv s1 ∧
      stepDefaultAdmin s1 .advanceToMaturity = .ok s2 ∧ TermGlobalInv s2 ∧
      stepRepoLifecycle s2 (.redeemTermRepoTokens .alice 1_050_000) = .error (.Revert "EncumberedCollateralRemaining") ∧
      stepDefaultAdmin s2 (.batchDefault .bob .liquidator 630_000 500_000) = .ok s3 ∧ TermGlobalInv s3 ∧
      s3.encumberedCollateral = 0 ∧ s3.totalOutstandingExposure = 420_000 ∧ s3.totalRepurchaseCollected = 630_000 ∧
      stepRepoLifecycle s3 (.redeemTermRepoTokens .alice 1_050_000) = .ok s4 ∧ TermGlobalInv s4 ∧
      s4.totalRepoSupply = 0 ∧ s4.shortfallHaircutMantissa = 600_000_000_000_000_000 ∧
      s3.totalRepurchaseCollected - s4.totalRepurchaseCollected < 1_050_000) := by
  have h1 : stepRepoLifecycle witnessTermInit (.clearAuction .alice .bob 1_050_000 500_000) = .ok witnessCleared := by
    simp [stepRepoLifecycle, witnessTermInit, witnessCleared]; refine ⟨?_, ?_, ?_⟩ <;> (funext a; cases a <;> rfl)
  have h2 : stepDefaultAdmin witnessCleared .advanceToMaturity = .ok witnessMatured := rfl
  have h3 : stepDefaultAdmin witnessMatured (.batchDefault .bob .liquidator 630_000 500_000) = .ok witnessUnderwaterDefaulted := by
    simp [stepDefaultAdmin, witnessMatured, witnessCleared, witnessTermInit, witnessUnderwaterDefaulted]
    refine ⟨?_, ?_⟩ <;> (funext a; cases a <;> rfl)
  have h4 : stepRepoLifecycle witnessUnderwaterDefaulted (.redeemTermRepoTokens .alice 1_050_000) = .ok witnessHaircutRedeemed := by
    simp [stepRepoLifecycle, witnessUnderwaterDefaulted, witnessMatured, witnessCleared, witnessTermInit,
          witnessHaircutRedeemed, PAR_DUST_TOLERANCE, EXP_SCALE]
    funext a; cases a <;> rfl
  have hInv1 := stepRepoLifecycle_preserves_inv _ _ _ witnessTermInit_valid h1
  have hInv2 := stepDefaultAdmin_preserves_inv _ _ _ hInv1 h2
  have hInv3 := stepDefaultAdmin_preserves_inv _ _ _ hInv2 h3
  have hInv4 := stepRepoLifecycle_preserves_inv _ _ _ hInv3 h4
  refine ⟨witnessTermInit_valid, witnessCleared, witnessMatured, witnessUnderwaterDefaulted, witnessHaircutRedeemed,
    h1, hInv1, h2, hInv2, by simp [stepRepoLifecycle, witnessMatured, witnessCleared, witnessTermInit, PAR_DUST_TOLERANCE],
    h3, hInv3, rfl, rfl, rfl, h4, hInv4, rfl, rfl, by decide⟩

end Evm.Protocols.TermFinance
