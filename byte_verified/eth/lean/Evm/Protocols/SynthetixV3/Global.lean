/-
  Evm/Protocols/SynthetixV3/Global.lean — Formal Verification of Synthetix V3
  (`VaultModule.sol` + `LiquidationModule.sol` + `IssueUSDModule.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/synthetix-v3/protocol/synthetix/contracts/`):
    - `modules/core/VaultModule.sol`: `delegateCollateral` (`L44-155`, `L64`, `_updatePosition` `L374-412`,
      `_verifyPoolCratio` `L424-435`), `getPositionCollateral` (`L290-296`), `getPositionDebt` (`L329-337`)
    - `modules/core/IssueUSDModule.sol`: `mintUsd` (`L60-118`, `L93-108`), `burnUsd` (`L123-177`)
    - `modules/core/LiquidationModule.sol`: `liquidate` (`L53-148`, `L95-105`), `liquidateVault` (`L258-356`),
      `_isLiquidatable` (`L361-372`), `isVaultLiquidatable` (`L391-399`)
    - `storage/VaultEpoch.sol`: `distributeDebtToAccounts` (`L83-89`), `updateAccountPosition` (`L130-146`)
    - `storage/CollateralConfiguration.sol`: `issuanceRatioD18`, `liquidationRatioD18` (`L75-80`)
  Composes raw `stepDelegateMint` + `stepLiquidate` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.SynthetixV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive SnxAccount where | alice | bob | liquidator deriving DecidableEq, Repr, Inhabited
def BPS        : Nat := 10000
def PRICE_UNIT : Nat := 10 ^ 18  -- `DecimalMath.UNIT = 1e18` (`VaultModule.sol:64`)

/-- Global Synthetix V3 vault epoch state (`VaultEpoch.sol:28-73`, `CollateralConfiguration.sol:66-99`). -/
structure SnxV3World where
  vaultCollateral : Nat               -- `epoch.collateralAmounts.totalAmount()` (`VaultEpoch.sol:59`)
  vaultDebt       : Nat               -- `pool.currentVaultDebt(collateralType)` (`VaultEpoch.sol:152-154`)
  totalShares     : Nat               -- `epoch.accountsDebtDistribution.totalSharesD18` (`VaultEpoch.sol:49`)
  userShares      : SnxAccount → Nat  -- per-account shares (`VaultEpoch.sol:142-145`)
  userDebt        : SnxAccount → Nat  -- per-account consolidated + socialized debt (`VaultEpoch.sol:66, 83-122`)
  cRatioMinBps    : Nat               -- `liquidationRatioD18` in bps (`CollateralConfiguration.sol:80`)
  collPrice       : Nat               -- collateral oracle price in `PRICE_UNIT` (`VaultModule.sol:109, 411`)
  collToken       : TokenSpec         -- collateral ERC-20 (`CollateralConfiguration.sol:92`)

def sumAcc (f : SnxAccount → Nat) : Nat := f .alice + f .bob + f .liquidator
def updAcc (f : SnxAccount → Nat) (a : SnxAccount) (v : Nat) : SnxAccount → Nat :=
  fun x => if x == a then v else f x
def collValue (amt price : Nat) : Nat := (amt * price) / PRICE_UNIT
def positionCollateral (s : SnxV3World) (u : SnxAccount) : Nat :=
  if s.totalShares == 0 then 0 else (s.vaultCollateral * s.userShares u) / s.totalShares
/-- `_isLiquidatable` (`LiquidationModule.sol:361-372`). -/
def isLiquidatable (collAmt debt price cRatioMinBps : Nat) : Bool :=
  decide (debt > 0 ∧ collValue collAmt price * BPS < debt * cRatioMinBps)
def isVaultLiquidatable (s : SnxV3World) : Bool :=
  isLiquidatable s.vaultCollateral s.vaultDebt s.collPrice s.cRatioMinBps

inductive DelegateMintAction where
  | delegateCollateral (u : SnxAccount) (newColl : Nat)  -- `VaultModule.sol:44-155`
  | mintUsd (u : SnxAccount) (amount : Nat)              -- `IssueUSDModule.sol:60-118`
  | burnUsd (u : SnxAccount) (amount : Nat)              -- `IssueUSDModule.sol:123-177`
  deriving DecidableEq, Repr

inductive LiquidateAction where
  | socializeMarketDebt (deltaDebt : Nat)                -- `VaultEpoch.sol:83-89`
  | liquidatePosition (u : SnxAccount) (reward : Nat)    -- `LiquidationModule.sol:53-148`
  | liquidateVault (maxUsd : Nat)                        -- `LiquidationModule.sol:258-356`
  deriving DecidableEq, Repr

/-- Subsystem A: raw `delegateCollateral` (`VaultModule.sol:44-155`), `mintUsd`/`burnUsd` (`IssueUSDModule.sol`). -/
def stepDelegateMint (s : SnxV3World) (act : DelegateMintAction) : RuntimeResult SnxV3World :=
  match act with
  | .delegateCollateral u newColl =>
      let cur := s.userShares u
      if newColl == cur then .error (.Revert "InvalidCollateralAmount")  -- `VaultModule.sol:74-76`
      else if newColl > cur then
        let delta := deliveredAmount s.collToken (newColl - cur)
        if delta == 0 then .error (.Revert "InvalidCollateralAmount")
        else if isLiquidatable (s.vaultCollateral + delta) s.vaultDebt s.collPrice s.cRatioMinBps then
          .error (.Revert "InsufficientVaultCollateralRatio")  -- `VaultModule.sol:118, 424-435`
        else .ok { s with vaultCollateral := s.vaultCollateral + delta, totalShares := s.totalShares + delta,
                          userShares := updAcc s.userShares u (cur + delta) }
      else
        let delta := cur - newColl
        if s.totalShares == 0 then .error (.Revert "InvalidCollateralAmount")
        else
          let nextColl := s.vaultCollateral - (s.vaultCollateral * delta) / s.totalShares
          let nextUserColl := if s.totalShares == delta then 0 else (nextColl * newColl) / (s.totalShares - delta)
          if isLiquidatable nextColl s.vaultDebt s.collPrice s.cRatioMinBps then
            .error (.Revert "InsufficientVaultCollateralRatio")  -- `VaultModule.sol:118`
          else if isLiquidatable nextUserColl (s.userDebt u) s.collPrice s.cRatioMinBps then
            .error (.Revert "InsufficientCollateralRatio")  -- `VaultModule.sol:133-137`
          else .ok { s with vaultCollateral := nextColl, totalShares := s.totalShares - delta,
                            userShares := updAcc s.userShares u newColl }
  | .mintUsd u amount =>
      if amount == 0 then .error (.Revert "InvalidParameter: newDebt")  -- `IssueUSDModule.sol:82-87`
      else if isLiquidatable (positionCollateral s u) (s.userDebt u + amount) s.collPrice s.cRatioMinBps then
        .error (.Revert "InsufficientCollateralRatio")  -- `IssueUSDModule.sol:93-97`
      else if isLiquidatable s.vaultCollateral (s.vaultDebt + amount) s.collPrice s.cRatioMinBps then
        .error (.Revert "InsufficientCollateralRatio")  -- `IssueUSDModule.sol:108`
      else .ok { s with vaultDebt := s.vaultDebt + amount, userDebt := updAcc s.userDebt u (s.userDebt u + amount) }
  | .burnUsd u amount =>
      let curDebt := s.userDebt u
      if curDebt == 0 then .error (.Revert "InsufficientDebt")  -- `IssueUSDModule.sol:142-144`
      else
        let burned := if amount > curDebt then curDebt else amount  -- `IssueUSDModule.sol:147-149`
        .ok { s with vaultDebt := s.vaultDebt - burned, userDebt := updAcc s.userDebt u (curDebt - burned) }

/-- Subsystem B: raw market PnL debt socialization (`VaultEpoch.sol:83-89`), `liquidate`, `liquidateVault`. -/
def stepLiquidate (s : SnxV3World) (act : LiquidateAction) : RuntimeResult SnxV3World :=
  match act with
  | .socializeMarketDebt deltaDebt =>
      if s.totalShares == 0 then .error (.Revert "NoActiveShares")
      else if deltaDebt == 0 then .error (.Revert "ZeroDebtChange")
      else .ok { s with vaultDebt := s.vaultDebt + deltaDebt,
                        userDebt := fun x => s.userDebt x + (deltaDebt * s.userShares x) / s.totalShares }
  | .liquidatePosition u reward =>
      if !isLiquidatable (positionCollateral s u) (s.userDebt u) s.collPrice s.cRatioMinBps then
        .error (.Revert "IneligibleForLiquidation")  -- `LiquidationModule.sol:81-88`
      else if s.totalShares ≤ s.userShares u then
        .error (.Revert "MustBeVaultLiquidated")  -- `LiquidationModule.sol:95-98`
      else if reward ≥ s.vaultCollateral then
        .error (.Revert "MustBeVaultLiquidated")  -- `LiquidationModule.sol:102-105`
      else .ok { s with vaultCollateral := s.vaultCollateral - reward, totalShares := s.totalShares - s.userShares u,
                        userShares := updAcc s.userShares u 0, userDebt := updAcc s.userDebt u 0 }
  | .liquidateVault maxUsd =>
      if maxUsd == 0 then .error (.Revert "InvalidParameter: maxUsd")  -- `LiquidationModule.sol:275-277`
      else if !isVaultLiquidatable s then
        .error (.Revert "IneligibleForLiquidation")  -- `LiquidationModule.sol:290-297`
      else if s.vaultDebt ≤ maxUsd then  -- Full reset (`LiquidationModule.sol:301-318`)
        .ok { s with vaultCollateral := 0, vaultDebt := 0, totalShares := 0,
                     userShares := fun _ => 0, userDebt := fun _ => 0 }
      else  -- Partial liquidation (`LiquidationModule.sol:319-341`)
        let collLiq := (s.vaultCollateral * maxUsd) / s.vaultDebt
        .ok { s with vaultCollateral := s.vaultCollateral - collLiq, vaultDebt := s.vaultDebt - maxUsd }

/-- Global Synthetix V3 Vault Collateral & Share Conservation invariant:
    (1) `totalShares = sumAcc userShares`;
    (2) no stranded collateral when vault shares reach zero (`LiquidationModule.sol:95, 318`). -/
def SnxGlobalInv (s : SnxV3World) : Prop :=
  s.totalShares = sumAcc s.userShares ∧ (s.totalShares = 0 → s.vaultCollateral = 0)

private theorem sumAcc_updAcc (f : SnxAccount → Nat) (a : SnxAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by
  cases a <;> simp [sumAcc, updAcc] <;> omega

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

theorem stepDelegateMint_preserves_inv (s : SnxV3World) (act : DelegateMintAction) (s' : SnxV3World)
    (hInv : SnxGlobalInv s) (hStep : stepDelegateMint s act = .ok s') : SnxGlobalInv s' := by
  cases act with
  | delegateCollateral u newColl =>
      simp only [stepDelegateMint] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hGt : newColl > s.userShares u
      · simp only [hGt, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨hDel, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq
        have hU := sumAcc_updAcc s.userShares u (s.userShares u + deliveredAmount s.collToken (newColl - s.userShares u))
        dsimp only [SnxGlobalInv] at hInv ⊢
        exact ⟨by omega, fun hZ => by simp only [beq_iff_eq] at hDel; omega⟩
      · simp only [hGt, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨hTs, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
        have hU := sumAcc_updAcc s.userShares u newColl
        dsimp only [SnxGlobalInv] at hInv ⊢; refine ⟨by omega, fun hZ => ?_⟩
        have hEqD : s.userShares u - newColl = s.totalShares := by omega
        have hPos : s.totalShares > 0 := by simp only [beq_iff_eq] at hTs; omega
        rw [hEqD, Nat.mul_div_cancel s.vaultCollateral hPos, Nat.sub_self]
  | mintUsd u amount =>
      simp only [stepDelegateMint] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact hInv
  | burnUsd u amount =>
      simp only [stepDelegateMint] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact hInv

theorem stepLiquidate_preserves_inv (s : SnxV3World) (act : LiquidateAction) (s' : SnxV3World)
    (hInv : SnxGlobalInv s) (hStep : stepLiquidate s act = .ok s') : SnxGlobalInv s' := by
  cases act with
  | socializeMarketDebt deltaDebt =>
      simp only [stepLiquidate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | liquidatePosition u reward =>
      simp only [stepLiquidate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNotLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hU := sumAcc_updAcc s.userShares u 0
      dsimp only [SnxGlobalInv] at hInv ⊢; exact ⟨by omega, fun hZ => by omega⟩
  | liquidateVault maxUsd =>
      simp only [stepLiquidate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hFull : s.vaultDebt ≤ maxUsd
      · simp only [hFull, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        exact ⟨by simp [sumAcc], fun _ => rfl⟩
      · simp only [hFull, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        exact ⟨hInv.1, fun hZ => by have h0 := hInv.2 hZ; simp [h0]⟩

def snxV3System (init : SnxV3World → Prop) :
    EvmSystem SnxV3World (Action2 DelegateMintAction LiquidateAction) :=
  compose2 init stepDelegateMint stepLiquidate

/-- **Theorem 1 (Vault Collateral & Share Conservation — Wrapper-Free Inductive Composition)**. -/
theorem snxv3_vault_conservation_inductive (init : SnxV3World → Prop)
    (hInit : ∀ s, init s → SnxGlobalInv s) :
    ∀ s, Reachable (snxV3System init) s → SnxGlobalInv s :=
  compose2_inductive_invariant init SnxGlobalInv stepDelegateMint stepLiquidate
    hInit stepDelegateMint_preserves_inv stepLiquidate_preserves_inv

/-- Concrete witness: Synthetix V3 WETH vault (`120%` liquidation ratio, `$2,000` ETH). -/
def initSnxVault : SnxV3World :=
  { vaultCollateral := 0, vaultDebt := 0, totalShares := 0, userShares := fun _ => 0,
    userDebt := fun _ => 0, cRatioMinBps := 12000, collPrice := 2000 * PRICE_UNIT,
    collToken := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Real Seam / Counterexample — Market PnL Debt Socialization -> `liquidateVault`)**:
    Alice & Bob each delegate `10 WETH` (`$40,000` total). Alice mints `10,000 snxUSD` (vault c-ratio `400%`,
    Bob debt `0`). Connected market PnL socializes `+25,000 snxUSD` debt across LPs (`VaultEpoch.sol:83-89`),
    dropping vault c-ratio to `40000/35000 ≈ 114.28% < 120%` and enabling `liquidateVault(35000e18)`
    (`LiquidationModule.sol:258-318`) to seize ALL `20 WETH` — wiping out Bob's zero-mint collateral. -/
theorem counterexample_snxv3_debt_socialization_liquidation_seam :
    ∃ s1 s2 s3 s4 s5,
      SnxGlobalInv initSnxVault ∧
      stepDelegateMint initSnxVault (.delegateCollateral .alice (10 * PRICE_UNIT)) = .ok s1 ∧
      stepDelegateMint s1 (.delegateCollateral .bob (10 * PRICE_UNIT)) = .ok s2 ∧
      stepDelegateMint s2 (.mintUsd .alice (10000 * PRICE_UNIT)) = .ok s3 ∧
      isVaultLiquidatable s3 = false ∧ s3.userDebt .bob = 0 ∧
      stepLiquidate s3 (.socializeMarketDebt (25000 * PRICE_UNIT)) = .ok s4 ∧
      isVaultLiquidatable s4 = true ∧ s4.userDebt .bob = 12500 * PRICE_UNIT ∧
      stepLiquidate s4 (.liquidateVault (35000 * PRICE_UNIT)) = .ok s5 ∧
      SnxGlobalInv s5 ∧ s5.vaultCollateral = 0 ∧ s5.totalShares = 0 := by
  let s1 : SnxV3World := { initSnxVault with vaultCollateral := 10 * PRICE_UNIT, totalShares := 10 * PRICE_UNIT, userShares := updAcc (fun _ => 0) .alice (10 * PRICE_UNIT) }
  let s2 : SnxV3World := { initSnxVault with vaultCollateral := 20 * PRICE_UNIT, totalShares := 20 * PRICE_UNIT, userShares := updAcc (updAcc (fun _ => 0) .alice (10 * PRICE_UNIT)) .bob (10 * PRICE_UNIT) }
  let s3 : SnxV3World := { initSnxVault with vaultCollateral := 20 * PRICE_UNIT, vaultDebt := 10000 * PRICE_UNIT, totalShares := 20 * PRICE_UNIT, userShares := s2.userShares, userDebt := updAcc (fun _ => 0) .alice (10000 * PRICE_UNIT) }
  let s4 : SnxV3World := { initSnxVault with vaultCollateral := 20 * PRICE_UNIT, vaultDebt := 35000 * PRICE_UNIT, totalShares := 20 * PRICE_UNIT, userShares := s2.userShares, userDebt := fun x => s3.userDebt x + (25000 * PRICE_UNIT * s3.userShares x) / (20 * PRICE_UNIT) }
  have hP : PRICE_UNIT > 0 := by decide
  have hDel : deliveredAmount Evm.Protocols.TokenRisk.specWeth (10 * PRICE_UNIT) = 10 * PRICE_UNIT := by
    simp [deliveredAmount, Evm.Protocols.TokenRisk.specWeth]
  have hL1 : isLiquidatable (10 * PRICE_UNIT) 0 (2000 * PRICE_UNIT) 12000 = false := by decide
  have hL2 : isLiquidatable (20 * PRICE_UNIT) 0 (2000 * PRICE_UNIT) 12000 = false := by decide
  have hL3 : isLiquidatable (10 * PRICE_UNIT) (10000 * PRICE_UNIT) (2000 * PRICE_UNIT) 12000 = false := by decide
  have hL4 : isLiquidatable (20 * PRICE_UNIT) (10000 * PRICE_UNIT) (2000 * PRICE_UNIT) 12000 = false := by decide
  have hL5 : isLiquidatable (20 * PRICE_UNIT) (35000 * PRICE_UNIT) (2000 * PRICE_UNIT) 12000 = true := by decide
  have hPos : positionCollateral s2 .alice = 10 * PRICE_UNIT := by decide
  refine ⟨s1, s2, s3, s4, initSnxVault, ⟨rfl, fun _ => rfl⟩, ?_, ?_, ?_, hL4, rfl, ?_, hL5, by decide, ?_,
          ⟨rfl, fun _ => rfl⟩, rfl, rfl⟩
  · have hNe : (10 * PRICE_UNIT == 0) = false := by decide
    simp [s1, stepDelegateMint, initSnxVault, hNe, show 10 * PRICE_UNIT > 0 by omega, hDel, hL1]
  · have hNe : (10 * PRICE_UNIT == 0) = false := by decide
    simp [s2, s1, stepDelegateMint, initSnxVault, updAcc, hNe, show 10 * PRICE_UNIT > 0 by omega,
          hDel, show 10 * PRICE_UNIT + 10 * PRICE_UNIT = 20 * PRICE_UNIT by omega, hL2]
  · have hNe : (10000 * PRICE_UNIT == 0) = false := by decide
    simp only [stepDelegateMint, hNe, Bool.false_eq_true, ↓reduceIte, hPos]
    simp [s3, s2, initSnxVault, hL3, hL4]
  · have hNe1 : (20 * PRICE_UNIT == 0) = false := by decide
    have hNe2 : (25000 * PRICE_UNIT == 0) = false := by decide
    simp [s4, s3, stepLiquidate, hNe1, hNe2, show 10000 * PRICE_UNIT + 25000 * PRICE_UNIT = 35000 * PRICE_UNIT by omega]
  · have hNe : (35000 * PRICE_UNIT == 0) = false := by decide
    simp [s4, initSnxVault, stepLiquidate, isVaultLiquidatable, hNe, hL5]

end Evm.Protocols.SynthetixV3
