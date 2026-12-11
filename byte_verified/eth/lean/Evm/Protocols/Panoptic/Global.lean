/-
  Evm/Protocols/Panoptic/Global.lean — Formal Verification of Panoptic (Perpetual Options on Uniswap V3)
  Audited Solidity (`/home/pgi/trading/audits/evm-next125/panoptic/contracts/`):
    `CollateralTracker.sol` (37-1578), `PanopticPool.sol` (26-1953), `SemiFungiblePositionManager.sol` (74-1535).
  Composes raw subsystems (`stepVault` + `stepPool`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Panoptic
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def DECIMALS : Nat := 10_000                 -- `CollateralTracker.sol:77` (1 bps)
def VIRTUAL_SHARES_INIT : Nat := 1_000_000   -- `CollateralTracker.sol:217` (`10 ** 6`)
def MAX_OPEN_LEGS : Nat := 25                -- `PanopticPool.sol:137`
def MAX_DEPOSIT : Nat := 2 ^ 104 - 1         -- `CollateralTracker.sol:370, 395`
def mulDivDown (a b c : Nat) : Nat := if c == 0 then 0 else (a * b) / c
def mulDivUp (a b c : Nat) : Nat := if c == 0 then 0 else (a * b + c - 1) / c

inductive PanopticAccount where | alice | bob | liquidator | treasury deriving DecidableEq, Repr, Inhabited
def updBal (f : PanopticAccount → Nat) (a : PanopticAccount) (v : Nat) : PanopticAccount → Nat := fun x => if x == a then v else f x
def sumAcc (f : PanopticAccount → Nat) : Nat := f .alice + f .bob + f .liquidator + f .treasury

/-- Global Panoptic ERC-4626 `CollateralTracker` + `PanopticPool` state (`CollateralTracker.sol:89-155`, `PanopticPool.sol:193-237`). -/
structure PanopticWorld where
  poolAssets      : Nat                   -- `s_poolAssets` (`CollateralTracker.sol:111`)
  inAMM           : Nat                   -- `s_inAMM` (`CollateralTracker.sol:114`)
  totalSupply     : Nat                   -- `ERC20Minimal.totalSupply` (`CollateralTracker.sol:217`)
  virtualShares   : Nat                   -- dead virtual shares (`10**6`, `CollateralTracker.sol:217`)
  userShares      : PanopticAccount → Nat -- `balanceOf` (`CollateralTracker.sol:409, 520`)
  userOpenLegs    : PanopticAccount → Nat -- `s_panopticPool.numberOfLegs` (`PanopticPool.sol:1364`)
  commissionFee   : Nat                   -- `COMMISSION_FEE` in bps (`CollateralTracker.sol:130`)
  underlyingToken : TokenSpec             -- `s_underlyingToken` (`CollateralTracker.sol:89`)

def totalAssets (s : PanopticWorld) : Nat := s.poolAssets + s.inAMM -- `CollateralTracker.sol:347-351`
def convertToShares (s : PanopticWorld) (assets : Nat) : Nat := mulDivDown assets s.totalSupply (totalAssets s)
def convertToAssets (s : PanopticWorld) (shares : Nat) : Nat := mulDivDown shares (totalAssets s) s.totalSupply
def previewDeposit (s : PanopticWorld) (assets : Nat) : Nat :=
  mulDivDown (assets * (DECIMALS - s.commissionFee)) s.totalSupply (totalAssets s * DECIMALS) -- `CollateralTracker.sol:376-385`
def previewWithdraw (s : PanopticWorld) (assets : Nat) : Nat := mulDivUp assets s.totalSupply (totalAssets s)
def maxWithdraw (s : PanopticWorld) (owner : PanopticAccount) : Nat := -- `CollateralTracker.sol:478-485`
  if s.userOpenLegs owner != 0 then 0 else min (if s.poolAssets > 0 then s.poolAssets - 1 else 0) (convertToAssets s (s.userShares owner))
def maxRedeem (s : PanopticWorld) (owner : PanopticAccount) : Nat := -- `CollateralTracker.sol:585-592`
  if s.userOpenLegs owner != 0 then 0 else min (convertToShares s (if s.poolAssets > 0 then s.poolAssets - 1 else 0)) (s.userShares owner)

inductive VaultAction where
  | deposit (user : PanopticAccount) (assets : Nat) | withdraw (owner : PanopticAccount) (assets : Nat)
  | redeem (owner : PanopticAccount) (shares : Nat) | transfer (fromAcc toAcc : PanopticAccount) (shares : Nat) deriving DecidableEq, Repr

inductive PoolAction where
  | mintShortOption (seller : PanopticAccount) (shortAmt legs : Nat)
  | burnShortOption (seller : PanopticAccount) (shortAmt legs : Nat)
  | settleLiquidationLoss (liq liqee : PanopticAccount) (bonusAssets : Nat) deriving DecidableEq, Repr

/-- Raw ERC-4626 `CollateralTracker` vault subsystem (`CollateralTracker.sol:300-640`). -/
def stepVault (s : PanopticWorld) (act : VaultAction) : RuntimeResult PanopticWorld :=
  match act with
  | .deposit user assets => -- `CollateralTracker.sol:394-415`
      if assets > MAX_DEPOSIT then .error (.Revert "DepositTooLarge")
      else
        let shares := previewDeposit s assets
        .ok { s with poolAssets := s.poolAssets + assets, totalSupply := s.totalSupply + shares
                     userShares := updBal s.userShares user (s.userShares user + shares) }
  | .withdraw owner assets => -- `CollateralTracker.sol:503-536`
      if assets > maxWithdraw s owner then .error (.Revert "ExceedsMaximumRedemption")
      else
        let shares := previewWithdraw s assets
        if s.userShares owner < shares then .error .InsufficientBalance
        else if s.poolAssets ≤ assets then .error (.Revert "Underflow")
        else .ok { s with poolAssets := s.poolAssets - assets, totalSupply := s.totalSupply - shares
                          userShares := updBal s.userShares owner (s.userShares owner - shares) }
  | .redeem owner shares => -- `CollateralTracker.sol:607-640`
      if shares > maxRedeem s owner then .error (.Revert "ExceedsMaximumRedemption")
      else if s.userShares owner < shares then .error .InsufficientBalance
      else
        let assets := convertToAssets s shares
        if s.poolAssets ≤ assets then .error (.Revert "Underflow")
        else .ok { s with poolAssets := s.poolAssets - assets, totalSupply := s.totalSupply - shares
                          userShares := updBal s.userShares owner (s.userShares owner - shares) }
  | .transfer fromAcc toAcc shares => -- `CollateralTracker.sol:300-311`
      if s.userOpenLegs fromAcc != 0 then .error (.Revert "PositionCountNotZero")
      else if s.userShares fromAcc < shares then .error .InsufficientBalance
      else
        let b1 := updBal s.userShares fromAcc (s.userShares fromAcc - shares)
        .ok { s with userShares := updBal b1 toAcc (b1 toAcc + shares) }

/-- Raw `PanopticPool` option mint/burn & liquidation settlement (`CollateralTracker.sol:881-1084`, `PanopticPool.sol:478-536, 925-1063`). -/
def stepPool (s : PanopticWorld) (act : PoolAction) : RuntimeResult PanopticWorld :=
  match act with
  | .mintShortOption seller shortAmt legs => -- `CollateralTracker.sol:993-1036`, `PanopticPool.sol:549-715`
      if s.userOpenLegs seller + legs > MAX_OPEN_LEGS then .error (.Revert "TooManyLegsOpen")
      else if s.poolAssets ≤ shortAmt then .error (.Revert "NotEnoughLiquidity")
      else
        let comm := mulDivUp (shortAmt * s.commissionFee) 1 DECIMALS
        let sharesToBurn := mulDivUp comm s.totalSupply (totalAssets s)
        if s.userShares seller < sharesToBurn then .error .InsufficientBalance
        else .ok { s with
          poolAssets := s.poolAssets - shortAmt, inAMM := s.inAMM + shortAmt
          totalSupply := s.totalSupply - sharesToBurn
          userShares := updBal s.userShares seller (s.userShares seller - sharesToBurn)
          userOpenLegs := updBal s.userOpenLegs seller (s.userOpenLegs seller + legs) }
  | .burnShortOption seller shortAmt legs => -- `CollateralTracker.sol:1046-1084`, `PanopticPool.sol:499-536`
      if s.inAMM < shortAmt then .error (.Revert "Underflow")
      else if s.userOpenLegs seller < legs then .error (.Revert "Underflow")
      else .ok { s with poolAssets := s.poolAssets + shortAmt, inAMM := s.inAMM - shortAmt
                        userOpenLegs := updBal s.userOpenLegs seller (s.userOpenLegs seller - legs) }
  | .settleLiquidationLoss liq liqee bonusAssets => -- `CollateralTracker.sol:927-963`
      if liq == liqee then .error (.Revert "SelfLiquidation")
      else
        let liqBal := s.userShares liqee
        let bonusShares := convertToShares s bonusAssets
        if bonusShares > liqBal then
          let denom := if totalAssets s > bonusAssets then totalAssets s - bonusAssets else 1
          let rawN := mulDivDown bonusAssets (s.totalSupply - liqBal) denom
          let minted := min (rawN - liqBal) (s.totalSupply * DECIMALS)
          let b1 := updBal s.userShares liqee 0
          .ok { s with totalSupply := s.totalSupply + minted
                       userShares := updBal b1 liq (b1 liq + liqBal + minted)
                       userOpenLegs := updBal s.userOpenLegs liqee 0 }
        else
          let b1 := updBal s.userShares liqee (liqBal - bonusShares)
          .ok { s with userShares := updBal b1 liq (b1 liq + bonusShares)
                       userOpenLegs := updBal s.userOpenLegs liqee 0 }

def PanopticGlobalInv (s : PanopticWorld) : Prop :=
  sumAcc s.userShares + s.virtualShares = s.totalSupply ∧
  s.poolAssets ≥ 1 ∧ s.virtualShares ≥ VIRTUAL_SHARES_INIT ∧
  s.commissionFee < DECIMALS ∧ s.underlyingToken.flags.feeBps = 0
def panopticSystem (init : PanopticWorld → Prop) : EvmSystem PanopticWorld (Action2 VaultAction PoolAction) :=
  compose2 init stepVault stepPool
private theorem sum_upd (f : PanopticAccount → Nat) (a : PanopticAccount) (v : Nat) :
    sumAcc (updBal f a v) + f a = sumAcc f + v ∧ f a ≤ sumAcc f := by cases a <;> simp [sumAcc, updBal] <;> omega

theorem stepVault_preserves_inv (s : PanopticWorld) (act : VaultAction) (s' : PanopticWorld)
    (hInv : PanopticGlobalInv s) (hStep : stepVault s act = .ok s') : PanopticGlobalInv s' := by
  rcases hInv with ⟨hSup, hPool, hVirt, hComm, hFee⟩
  cases act with
  | deposit user assets =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.userShares user (s.userShares user + previewDeposit s assets)
      exact ⟨by omega, by omega, hVirt, hComm, hFee⟩
  | withdraw owner assets =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPoolGt, hStep⟩
      injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userShares owner (s.userShares owner - previewWithdraw s assets)
      exact ⟨by omega, by omega, hVirt, hComm, hFee⟩
  | redeem owner shares =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPoolGt, hStep⟩
      injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userShares owner (s.userShares owner - shares)
      exact ⟨by omega, by omega, hVirt, hComm, hFee⟩
  | transfer fromAcc toAcc shares =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userShares fromAcc (s.userShares fromAcc - shares)
      have ⟨h2, _⟩ := sum_upd (updBal s.userShares fromAcc (s.userShares fromAcc - shares)) toAcc
        (updBal s.userShares fromAcc (s.userShares fromAcc - shares) toAcc + shares)
      exact ⟨by omega, hPool, hVirt, hComm, hFee⟩

theorem stepPool_preserves_inv (s : PanopticWorld) (act : PoolAction) (s' : PanopticWorld)
    (hInv : PanopticGlobalInv s) (hStep : stepPool s act = .ok s') : PanopticGlobalInv s' := by
  rcases hInv with ⟨hSup, hPool, hVirt, hComm, hFee⟩
  cases act with
  | mintShortOption seller shortAmt legs =>
      simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hPoolGt, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userShares seller
        (s.userShares seller - mulDivUp (mulDivUp (shortAmt * s.commissionFee) 1 DECIMALS) s.totalSupply (totalAssets s))
      exact ⟨by omega, by omega, hVirt, hComm, hFee⟩
  | burnShortOption seller shortAmt legs =>
      simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
      exact ⟨hSup, by omega, hVirt, hComm, hFee⟩
  | settleLiquidationLoss liq liqee bonusAssets =>
      simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      split at hStep
      · injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
        have ⟨h1, hLe⟩ := sum_upd s.userShares liqee 0
        have ⟨h2, _⟩ := sum_upd (updBal s.userShares liqee 0) liq
          (updBal s.userShares liqee 0 liq + s.userShares liqee +
            min (mulDivDown bonusAssets (s.totalSupply - s.userShares liqee)
              (if totalAssets s > bonusAssets then totalAssets s - bonusAssets else 1) - s.userShares liqee)
              (s.totalSupply * DECIMALS))
        exact ⟨by omega, hPool, hVirt, hComm, hFee⟩
      · injection hStep with hEq; subst hEq; simp only [PanopticGlobalInv]
        have ⟨h1, hLe⟩ := sum_upd s.userShares liqee (s.userShares liqee - convertToShares s bonusAssets)
        have ⟨h2, _⟩ := sum_upd (updBal s.userShares liqee (s.userShares liqee - convertToShares s bonusAssets))
          liq (updBal s.userShares liqee (s.userShares liqee - convertToShares s bonusAssets) liq + convertToShares s bonusAssets)
        exact ⟨by omega, hPool, hVirt, hComm, hFee⟩

theorem panoptic_global_invariant (init : PanopticWorld → Prop) (hInit : ∀ s, init s → PanopticGlobalInv s) :
    ∀ s, Reachable (panopticSystem init) s → PanopticGlobalInv s :=
  compose2_inductive_invariant init PanopticGlobalInv stepVault stepPool hInit stepVault_preserves_inv stepPool_preserves_inv

def witnessPanopticState : PanopticWorld :=
  { poolAssets := 1_200_000, inAMM := 0, totalSupply := 2_200_000, virtualShares := VIRTUAL_SHARES_INIT
    userShares := fun a => match a with | .alice => 1_000_000 | .bob => 200_000 | _ => 0
    userOpenLegs := fun _ => 0, commissionFee := 10, underlyingToken := specUsdc }
def witnessShorted : PanopticWorld :=
  let burn := mulDivUp (mulDivUp (1_150_000 * witnessPanopticState.commissionFee) 1 DECIMALS)
                witnessPanopticState.totalSupply (totalAssets witnessPanopticState)
  { witnessPanopticState with
    poolAssets := witnessPanopticState.poolAssets - 1_150_000, inAMM := 1_150_000, totalSupply := witnessPanopticState.totalSupply - burn
    userShares := updBal witnessPanopticState.userShares .bob (witnessPanopticState.userShares .bob - burn)
    userOpenLegs := updBal witnessPanopticState.userOpenLegs .bob 1 }
def witnessLiquidated : PanopticWorld :=
  let liqBal := witnessShorted.userShares .bob
  let minted := min (mulDivDown 300_000 (witnessShorted.totalSupply - liqBal)
                      (if totalAssets witnessShorted > 300_000 then totalAssets witnessShorted - 300_000 else 1) - liqBal)
                    (witnessShorted.totalSupply * DECIMALS)
  let b1 := updBal witnessShorted.userShares .bob 0
  { witnessShorted with
    totalSupply := witnessShorted.totalSupply + minted
    userShares := updBal b1 .liquidator (b1 .liquidator + liqBal + minted)
    userOpenLegs := updBal witnessShorted.userOpenLegs .bob 0 }
theorem witnessPanopticState_valid : PanopticGlobalInv witnessPanopticState := ⟨rfl, by decide, by decide, by decide, rfl⟩

/-- **Machine-Checked Counterexample Seam (`inAMM` Bank-Run Illiquidity DoS + Liquidation Loss Dilution)**:
    1. `bob` sells a short option moving `1_150_000` USDC from `s_poolAssets` into Uniswap V3 (`s_inAMM = 1_150_000`).
    2. Even though LP `alice` has `0` open legs and `convertToAssets` ≥ `500_000`, `alice` CANNOT withdraw
       `100_000` USDC (`ExceedsMaximumRedemption`) because `maxWithdraw` is capped at `s_poolAssets - 1 = 49_999`
       (`CollateralTracker.sol:481-483, 508`).
    3. When `bob` is liquidated with `bonusAssets = 300_000` > `bob`'s collateral, `settleLiquidation` mints
       protocol-loss dilution shares to `liquidator` (`CollateralTracker.sol:948-958`), preserving
       `PanopticGlobalInv` while strictly diluting `alice`'s redeemable assets (`convertToAssets`). -/
theorem counterexample_panoptic_inamm_illiquidity_and_dilution :
    PanopticGlobalInv witnessPanopticState ∧
    ∃ s1 s2,
      stepPool witnessPanopticState (.mintShortOption .bob 1_150_000 1) = .ok s1 ∧ PanopticGlobalInv s1 ∧
      s1.userOpenLegs .alice = 0 ∧ s1.poolAssets = 50_000 ∧ s1.inAMM = 1_150_000 ∧
      convertToAssets s1 (s1.userShares .alice) ≥ 500_000 ∧
      stepVault s1 (.withdraw .alice 100_000) = .error (.Revert "ExceedsMaximumRedemption") ∧
      stepPool s1 (.settleLiquidationLoss .liquidator .bob 300_000) = .ok s2 ∧ PanopticGlobalInv s2 ∧
      convertToAssets s2 (s2.userShares .alice) < convertToAssets s1 (s1.userShares .alice) := by
  have h1 : stepPool witnessPanopticState (.mintShortOption .bob 1_150_000 1) = .ok witnessShorted := by
    simp only [stepPool]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
  have hInv1 := stepPool_preserves_inv _ _ _ witnessPanopticState_valid h1
  have hDos : stepVault witnessShorted (.withdraw .alice 100_000) = .error (.Revert "ExceedsMaximumRedemption") := by
    simp only [stepVault]; rw [ite_eq_left (by decide)]
  have h2 : stepPool witnessShorted (.settleLiquidationLoss .liquidator .bob 300_000) = .ok witnessLiquidated := by
    simp only [stepPool]; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
  have hInv2 := stepPool_preserves_inv _ _ _ hInv1 h2
  exact ⟨witnessPanopticState_valid, witnessShorted, witnessLiquidated,
    h1, hInv1, rfl, rfl, rfl, by decide, hDos, h2, hInv2, by decide⟩

end Evm.Protocols.Panoptic
