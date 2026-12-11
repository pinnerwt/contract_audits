/-
  Evm/Protocols/BadgerEbtc/Global.lean — Formal Verification of Badger DAO (`eBTC`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next105/ebtc/packages/contracts/contracts/`):
    - `CdpManager.sol`           (lines 64-116, 123-233, 324-525: `liquidate`, `redeemCollateral`)
    - `CdpManagerStorage.sol`    (lines 477-538: `syncGlobalAccountingAndGracePeriod`, `_syncStEthIndex`)
    - `LiquidationLibrary.sol`   (lines 40-131, 295-389: `liquidate`, Recovery Mode liquidation)
    - `ActivePool.sol`           (lines 82-157, 270-338: `getSystemCollShares`, `flashLoan`)
    - `Dependencies/EbtcBase.sol`(lines 19-31, 85-146: `MCR=110%`, `CCR=125%`, `LIQUIDATOR_REWARD=0.2e18`)
    - `Dependencies/EbtcMath.sol`(lines 120-135: `_computeCR`)

  Composes raw CDP operations (`stepCdp`) and liquidation / stETH rebase / oracle transitions
  (`stepLiquidateRebase`) via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.BadgerEbtc
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive EbtcAccount where | alice | bob | liquidator | feeRecipient deriving DecidableEq, Repr, Inhabited
def EbtcAccount.toAddr : EbtcAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .liquidator => addr 0x1101 | .feeRecipient => addr 0xFEE5

def WAD : Nat := 10 ^ 18
def BPS : Nat := 10000
def MCR_BPS : Nat := 11000 -- `EbtcBase.sol:22` (`MCR = 1.10e18`)
def CCR_BPS : Nat := 12500 -- `EbtcBase.sol:25` (`CCR = 1.25e18`)
def LIQUIDATOR_REWARD : Nat := 2 * 10 ^ 17 -- `EbtcBase.sol:28` (`0.2e18` stETH gas stipend)
def MAX_CR_BPS : Nat := 10 ^ 18 -- sentinel for `debt == 0` (`EbtcMath.sol:133`)
def specEbtc : TokenSpec := { tokenAddr := addr 0x661c, flags := {} }

/-- Global Badger eBTC CDP & ActivePool state (`ActivePool.sol:41-44`, `CdpManagerStorage.sol`). -/
structure EbtcWorld where
  activeCollShares   : Nat               -- `ActivePool.systemCollShares` (`ActivePool.sol:41`)
  totalEbtcDebt      : Nat               -- `ActivePool.systemDebt` (`ActivePool.sol:42`)
  stEthShareRate     : Nat               -- `getPooledEthByShares(1e18)` (`CdpManagerStorage.sol:503`)
  btcEthPrice        : Nat               -- BTC/ETH price in WAD (ETH per 1 BTC)
  cdpCollShares      : EbtcAccount → Nat -- per-CDP `Cdps[id].coll` shares (`CdpManager.sol:140`)
  cdpDebt            : EbtcAccount → Nat -- per-CDP `Cdps[id].debt` eBTC (`CdpManager.sol:139`)
  tcrBps             : Nat               -- cached system TCR in bps (`EbtcBase.sol:92`)
  mcrBps             : Nat               -- `MCR_BPS = 11000` (`EbtcBase.sol:22`)
  ccrBps             : Nat               -- `CCR_BPS = 12500` (`EbtcBase.sol:25`)
  gracePeriodElapsed : Bool              -- `block.timestamp > lastGracePeriodStartTimestamp + dur`

def updNat (f : EbtcAccount → Nat) (a : EbtcAccount) (v : Nat) : EbtcAccount → Nat := fun x => if x == a then v else f x
def sumAccts (f : EbtcAccount → Nat) : Nat := f .alice + f .bob + f .liquidator + f .feeRecipient
def computeCrBps (collShares debt stEthShareRate btcEthPrice : Nat) : Nat :=
  if debt == 0 then MAX_CR_BPS else (collShares * stEthShareRate * BPS) / (debt * btcEthPrice)
def isLiquidatable (icrBps tcrBps mcrBps ccrBps : Nat) (graceElapsed : Bool) : Bool :=
  (icrBps < mcrBps) || (tcrBps < ccrBps && icrBps ≤ tcrBps && graceElapsed)

inductive CdpAction where
  | openOrAddCdp (user : EbtcAccount) (collShares debt : Nat)
  | repayCdp (user : EbtcAccount) (collWithdraw debtRepay : Nat)
  | redeemCollateral (target : EbtcAccount) (debtToRedeem : Nat)
  | flashLoan (amount : Nat) deriving DecidableEq, Repr

inductive LiquidateRebaseAction where
  | syncRebaseAndPrice (newStEthShareRate newBtcEthPrice : Nat) (graceElapsed : Bool)
  | liquidate (target : EbtcAccount) deriving DecidableEq, Repr

/-- Raw CDP operations (`BorrowerOperations.sol`, `CdpManager.sol:324-450`, `ActivePool.sol:289-338`). -/
def stepCdp (s : EbtcWorld) (act : CdpAction) : RuntimeResult EbtcWorld :=
  match act with
  | .openOrAddCdp user collShares debt =>
      if collShares == 0 && debt == 0 then .error (.Revert "ZeroAdjustment")
      else
        let newUserColl := s.cdpCollShares user + collShares; let newUserDebt := s.cdpDebt user + debt
        let newActiveColl := s.activeCollShares + collShares; let newTotalDebt := s.totalEbtcDebt + debt
        let newIcr := computeCrBps newUserColl newUserDebt s.stEthShareRate s.btcEthPrice
        let newTcr := computeCrBps newActiveColl newTotalDebt s.stEthShareRate s.btcEthPrice
        if newIcr < s.mcrBps then .error (.Revert "ICRBelowMCR")
        else if s.tcrBps < s.ccrBps && newTcr < s.ccrBps then .error (.Revert "RecoveryModeTCR")
        else .ok { s with
          activeCollShares := newActiveColl, totalEbtcDebt := newTotalDebt
          cdpCollShares := updNat s.cdpCollShares user newUserColl
          cdpDebt := updNat s.cdpDebt user newUserDebt, tcrBps := newTcr }
  | .repayCdp user collWithdraw debtRepay =>
      if collWithdraw > s.cdpCollShares user then .error (.Revert "InsufficientCollShares")
      else if debtRepay > s.cdpDebt user then .error (.Revert "InsufficientDebt")
      else
        let newUserColl := s.cdpCollShares user - collWithdraw; let newUserDebt := s.cdpDebt user - debtRepay
        let newActiveColl := s.activeCollShares - collWithdraw; let newTotalDebt := s.totalEbtcDebt - debtRepay
        let newIcr := computeCrBps newUserColl newUserDebt s.stEthShareRate s.btcEthPrice
        let newTcr := computeCrBps newActiveColl newTotalDebt s.stEthShareRate s.btcEthPrice
        if newUserDebt > 0 && newIcr < s.mcrBps then .error (.Revert "ICRBelowMCR")
        else .ok { s with
          activeCollShares := newActiveColl, totalEbtcDebt := newTotalDebt
          cdpCollShares := updNat s.cdpCollShares user newUserColl
          cdpDebt := updNat s.cdpDebt user newUserDebt, tcrBps := newTcr }
  | .redeemCollateral target debtToRedeem => -- `CdpManager.sol:324-450`
      if s.tcrBps < s.mcrBps then .error (.Revert "TCRBelowMCR")
      else if debtToRedeem == 0 || debtToRedeem > s.cdpDebt target then .error (.Revert "InvalidRedeemDebt")
      else
        let collDrawn := (debtToRedeem * s.btcEthPrice) / s.stEthShareRate
        if collDrawn > s.cdpCollShares target then .error (.Revert "InsufficientCollForRedeem")
        else
          let newActiveColl := s.activeCollShares - collDrawn; let newTotalDebt := s.totalEbtcDebt - debtToRedeem
          .ok { s with
            activeCollShares := newActiveColl, totalEbtcDebt := newTotalDebt
            cdpCollShares := updNat s.cdpCollShares target (s.cdpCollShares target - collDrawn)
            cdpDebt := updNat s.cdpDebt target (s.cdpDebt target - debtToRedeem)
            tcrBps := computeCrBps newActiveColl newTotalDebt s.stEthShareRate s.btcEthPrice }
  | .flashLoan amount => -- `ActivePool.sol:289-338`: enforces shares & stETH rate invariance
      let maxLoan := (s.activeCollShares * s.stEthShareRate) / WAD
      if amount == 0 || amount > maxLoan then .error (.Revert "InvalidFlashLoan") else .ok s

/-- Raw Liquidation & stETH Rebase / Oracle Sync (`CdpManagerStorage.sol:495-512`, `LiquidationLibrary.sol:40-131`). -/
def stepLiquidateRebase (s : EbtcWorld) (act : LiquidateRebaseAction) : RuntimeResult EbtcWorld :=
  match act with
  | .syncRebaseAndPrice newRate newPrice graceElapsed =>
      if newRate == 0 || newPrice == 0 then .error (.Revert "ZeroOracleRate")
      else .ok { s with
        stEthShareRate := newRate, btcEthPrice := newPrice, gracePeriodElapsed := graceElapsed
        tcrBps := computeCrBps s.activeCollShares s.totalEbtcDebt newRate newPrice }
  | .liquidate target =>
      let debt := s.cdpDebt target; let coll := s.cdpCollShares target
      if debt == 0 then .error (.Revert "CdpNotActive")
      else
        let icr := computeCrBps coll debt s.stEthShareRate s.btcEthPrice
        if !isLiquidatable icr s.tcrBps s.mcrBps s.ccrBps s.gracePeriodElapsed then
          .error (.Revert "ICRNotBelowLiqThreshold")
        else
          let newActiveColl := s.activeCollShares - coll; let newTotalDebt := s.totalEbtcDebt - debt
          .ok { s with
            activeCollShares := newActiveColl, totalEbtcDebt := newTotalDebt
            cdpCollShares := updNat s.cdpCollShares target 0, cdpDebt := updNat s.cdpDebt target 0
            tcrBps := computeCrBps newActiveColl newTotalDebt s.stEthShareRate s.btcEthPrice }

/-! ### Global Invariant & Wrapper-Free Composition -/

def EbtcGlobalInv (s : EbtcWorld) : Prop :=
  sumAccts s.cdpCollShares = s.activeCollShares ∧ sumAccts s.cdpDebt = s.totalEbtcDebt ∧
  s.tcrBps = computeCrBps s.activeCollShares s.totalEbtcDebt s.stEthShareRate s.btcEthPrice ∧
  s.mcrBps = MCR_BPS ∧ s.ccrBps = CCR_BPS ∧ s.stEthShareRate > 0 ∧ s.btcEthPrice > 0

def ebtcSystem (init : EbtcWorld → Prop) : EvmSystem EbtcWorld (Action2 CdpAction LiquidateRebaseAction) :=
  compose2 init stepCdp stepLiquidateRebase

private theorem sum_upd_add (f : EbtcAccount → Nat) (a : EbtcAccount) (d : Nat) :
    sumAccts (updNat f a (f a + d)) = sumAccts f + d := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem sum_upd_sub (f : EbtcAccount → Nat) (a : EbtcAccount) (d : Nat) (h : d ≤ f a) :
    sumAccts (updNat f a (f a - d)) + d = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem sum_upd_zero (f : EbtcAccount → Nat) (a : EbtcAccount) :
    sumAccts (updNat f a 0) + f a = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem acct_le_sum (f : EbtcAccount → Nat) (a : EbtcAccount) :
    f a ≤ sumAccts f := by cases a <;> simp [sumAccts] <;> omega

theorem stepCdp_preserves_inv (s : EbtcWorld) (act : CdpAction) (s' : EbtcWorld)
    (hInv : EbtcGlobalInv s) (hStep : stepCdp s act = .ok s') : EbtcGlobalInv s' := by
  rcases hInv with ⟨hColl, hDebt, hTcr, hMcr, hCcr, hRate, hPrice⟩
  cases act with
  | openOrAddCdp user collShares debt =>
      simp only [stepCdp] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hC := sum_upd_add s.cdpCollShares user collShares; have hD := sum_upd_add s.cdpDebt user debt
      exact ⟨by dsimp; omega, by dsimp; omega, rfl, hMcr, hCcr, hRate, hPrice⟩
  | repayCdp user collWithdraw debtRepay =>
      simp only [stepCdp] at hStep
      rcases ite_err_eq_ok hStep with ⟨hCLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hC := sum_upd_sub s.cdpCollShares user collWithdraw (by omega)
      have hD := sum_upd_sub s.cdpDebt user debtRepay (by omega)
      have hCa := acct_le_sum s.cdpCollShares user; have hDa := acct_le_sum s.cdpDebt user
      exact ⟨by dsimp; omega, by dsimp; omega, rfl, hMcr, hCcr, hRate, hPrice⟩
  | redeemCollateral target debtToRedeem =>
      simp only [stepCdp] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hCLe, hStep⟩; injection hStep with hEq; subst hEq
      have hDebtLe : debtToRedeem ≤ s.cdpDebt target := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hDLe; omega
      have hC := sum_upd_sub s.cdpCollShares target ((debtToRedeem * s.btcEthPrice) / s.stEthShareRate) (by omega)
      have hD := sum_upd_sub s.cdpDebt target debtToRedeem hDebtLe
      have hCa := acct_le_sum s.cdpCollShares target; have hDa := acct_le_sum s.cdpDebt target
      exact ⟨by dsimp; omega, by dsimp; omega, rfl, hMcr, hCcr, hRate, hPrice⟩
  | flashLoan amount =>
      simp only [stepCdp] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hColl, hDebt, hTcr, hMcr, hCcr, hRate, hPrice⟩

theorem stepLiquidateRebase_preserves_inv (s : EbtcWorld) (act : LiquidateRebaseAction) (s' : EbtcWorld)
    (hInv : EbtcGlobalInv s) (hStep : stepLiquidateRebase s act = .ok s') : EbtcGlobalInv s' := by
  rcases hInv with ⟨hColl, hDebt, _, hMcr, hCcr, hRate, hPrice⟩
  cases act with
  | syncRebaseAndPrice newRate newPrice graceElapsed =>
      simp only [stepLiquidateRebase] at hStep; rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩
      injection hStep with hEq; subst hEq; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNz
      exact ⟨hColl, hDebt, rfl, hMcr, hCcr, by dsimp; omega, by dsimp; omega⟩
  | liquidate target =>
      simp only [stepLiquidateRebase] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hC := sum_upd_zero s.cdpCollShares target; have hD := sum_upd_zero s.cdpDebt target
      have hCa := acct_le_sum s.cdpCollShares target; have hDa := acct_le_sum s.cdpDebt target
      exact ⟨by dsimp; omega, by dsimp; omega, rfl, hMcr, hCcr, hRate, hPrice⟩

/-- **stETH-Share CDP Accounting Conservation Theorem**:
    `sumAccts cdpCollShares = activeCollShares` and `sumAccts cdpDebt = totalEbtcDebt`
    hold inductively across arbitrary interleavings of `stepCdp` and `stepLiquidateRebase`. -/
theorem ebtc_share_solvency_inductive (init : EbtcWorld → Prop)
    (hInit : ∀ s, init s → EbtcGlobalInv s) :
    ∀ s, Reachable (ebtcSystem init) s → EbtcGlobalInv s :=
  compose2_inductive_invariant init EbtcGlobalInv stepCdp stepLiquidateRebase
    hInit stepCdp_preserves_inv stepLiquidateRebase_preserves_inv

/-! ### Machine-Checked Counterexample (Recovery Mode + stETH Negative Rebase / BTC-ETH Spike Seam) -/

def witnessEbtcState : EbtcWorld := {
  activeCollShares := 42 * WAD, totalEbtcDebt := 2 * WAD, stEthShareRate := WAD, btcEthPrice := 16 * WAD
  cdpCollShares := fun a => if a == .alice then 22 * WAD else if a == .bob then 20 * WAD else 0
  cdpDebt       := fun a => if a == .alice then WAD else if a == .bob then WAD else 0
  tcrBps := 13125, mcrBps := MCR_BPS, ccrBps := CCR_BPS, gracePeriodElapsed := false }

theorem witnessEbtcState_valid : EbtcGlobalInv witnessEbtcState :=
  ⟨by decide, by decide, by decide, rfl, rfl, by decide, by decide⟩

/-- **Counterexample — Recovery Mode Liquidation of Healthy CDPs Above `MCR = 110%`**
    (`EbtcBase.sol:22-25, 126-146`, `LiquidationLibrary.sol:80-97`):
    A 5% stETH negative rebase (`1.00 → 0.95 WAD`) + BTC/ETH spike (`16 → 17 ETH/BTC`) drops
    `TCR` from `131.25%` to `117.35% < CCR = 125%` (Recovery Mode), enabling liquidation of
    Bob's healthy CDP (`ICR = 111.76% >= MCR = 110%`). -/
theorem counterexample_ebtc_recovery_mode_and_steth_slash_seam :
    ∃ s1 s2,
      stepLiquidateRebase witnessEbtcState (.syncRebaseAndPrice (95 * 10 ^ 16) (17 * WAD) true) = .ok s1 ∧
      EbtcGlobalInv s1 ∧ s1.tcrBps < s1.ccrBps ∧
      computeCrBps (s1.cdpCollShares .bob) (s1.cdpDebt .bob) s1.stEthShareRate s1.btcEthPrice ≥ s1.mcrBps ∧
      stepLiquidateRebase s1 (.liquidate .bob) = .ok s2 ∧
      EbtcGlobalInv s2 ∧ s2.cdpCollShares .bob = 0 ∧ s2.cdpDebt .bob = 0 := by
  let s1 : EbtcWorld := { witnessEbtcState with
    stEthShareRate := 95 * 10 ^ 16, btcEthPrice := 17 * WAD, tcrBps := 11735, gracePeriodElapsed := true }
  let s2 : EbtcWorld := { s1 with
    activeCollShares := 22 * WAD, totalEbtcDebt := WAD
    cdpCollShares := updNat s1.cdpCollShares .bob 0, cdpDebt := updNat s1.cdpDebt .bob 0, tcrBps := 12294 }
  refine ⟨s1, s2, ?_, ⟨by decide, by decide, by decide, rfl, rfl, by decide, by decide⟩,
    by decide, by decide, ?_, ⟨by decide, by decide, by decide, rfl, rfl, by decide, by decide⟩, rfl, rfl⟩
  · have hTcr : computeCrBps (42 * WAD) (2 * WAD) (95 * 10 ^ 16) (17 * WAD) = 11735 := by decide
    simp only [stepLiquidateRebase, witnessEbtcState, s1, hTcr,
               show (95 * 10 ^ 16 == 0) = false by decide, show (17 * WAD == 0) = false by decide,
               Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · have hIcr : computeCrBps (20 * WAD) WAD (95 * 10 ^ 16) (17 * WAD) = 11176 := by decide
    have hTcr2 : computeCrBps (22 * WAD) WAD (95 * 10 ^ 16) (17 * WAD) = 12294 := by decide
    have hLiq : isLiquidatable 11176 11735 MCR_BPS CCR_BPS true = true := by decide
    have hSubC : 42 * WAD - 20 * WAD = 22 * WAD := by decide
    have hSubD : 2 * WAD - WAD = WAD := by decide
    simp only [stepLiquidateRebase, s1, s2, witnessEbtcState,
               show (EbtcAccount.bob == .alice) = false by decide, show (EbtcAccount.bob == .bob) = true by decide,
               show (WAD == 0) = false by decide, ↓reduceIte, Bool.false_eq_true,
               hIcr, hLiq, Bool.not_true, hSubC, hSubD, hTcr2]

end Evm.Protocols.BadgerEbtc
