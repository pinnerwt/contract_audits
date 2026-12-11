/-
  Evm/Protocols/Swell/Global.lean — Formal Verification of Swell (`swETH` / `rswETH`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next105/swell/contracts/`):
    - `lst/contracts/implementations/swETH.sol`           (lines 37-49, 82-159, 161-202, 204-390)
    - `lst/contracts/implementations/RepricingOracle.sol` (lines 100-172, 233-304, 345-436)
    - `lst/contracts/libraries/Repricing.sol`             (lines 8-79)
    - `lrt/contracts/implementations/RswETH.sol`          (lines 161-280)

  Composes raw user deposit/burn/transfer actions (`stepUser`) and repricing oracle / admin
  actions (`stepReprice`) via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Swell

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive SwellAccount where | alice | bob | treasury | lendingConsumer deriving DecidableEq, Repr, Inhabited

def SwellAccount.toAddr : SwellAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .treasury => addr 0x7BEA5 | .lendingConsumer => addr 0x1E4D

def WAD : Nat := 10 ^ 18
def BPS : Nat := 10000

/-- Canonical `swETH` ERC-20 token profile (`swETH.sol:27-33`, upgradeable proxy). -/
def specSwEth : TokenSpec := { tokenAddr := addr 0xf951, flags := { isUpgradeable := true } }

/-- Global Swell `swETH` + `RepricingOracle` state (`swETH.sol:37-49`, `RepricingOracle.sol:126-128`). -/
structure SwellWorld where
  totalEthBacking      : Nat
  totalSwEthSupply     : Nat
  swEthToEthRate       : Nat
  maxRepriceDiffBps    : Nat
  minRepriceTime       : Nat
  lastRepriceTimestamp : Nat
  paused               : Bool
  userSwEth            : SwellAccount → Nat

def updNat (f : SwellAccount → Nat) (a : SwellAccount) (v : Nat) : SwellAccount → Nat :=
  fun x => if x == a then v else f x

def sumAccts (f : SwellAccount → Nat) : Nat := f .alice + f .bob + f .treasury + f .lendingConsumer

/-! ### Verbatim Swell Math (`swETH.sol:170-173, 230-266, 371-390`) -/

def effectiveRate (rate : Nat) : Nat := if rate == 0 then WAD else rate
def absDiff (a b : Nat) : Nat := if a < b then b - a else a - b
def depositSwEthAmount (ethAmount rate : Nat) : Nat := (ethAmount * WAD) / effectiveRate rate

/-- `reprice` reward & rate math (`swETH.sol:230-248`). -/
def computeReprice (preRewardEthReserves newEthRewards supplySnapshot rewardFeeBps : Nat) : Nat × Nat × Nat :=
  let totalReserves := preRewardEthReserves + newEthRewards
  let rewardsInEth  := (newEthRewards * rewardFeeBps) / BPS
  let rewardsInSwEth :=
    if totalReserves ≤ rewardsInEth then 0
    else (supplySnapshot * rewardsInEth) / (totalReserves - rewardsInEth)
  let updatedRate := (totalReserves * WAD) / (supplySnapshot + rewardsInSwEth)
  (totalReserves, rewardsInSwEth, updatedRate)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | deposit (user : SwellAccount) (ethAmount : Nat)
  | burn (user : SwellAccount) (swEthAmount : Nat)
  | transfer (from_ to : SwellAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive RepriceAction where
  | reprice (preRewardEthReserves newEthRewards supplySnapshot rewardFeeBps now : Nat)
  | setPaused (p : Bool)
  | setMaxRepriceDiffBps (bps : Nat)
  deriving DecidableEq, Repr

/-- User deposit / burn / transfer transitions (`swETH.sol:161-202, 348-354`). -/
def stepUser (s : SwellWorld) (act : UserAction) : RuntimeResult SwellWorld :=
  match act with
  | .deposit user ethAmount => -- `swETH.sol:161-195`
      if s.paused then .error (.Revert "CoreMethodsPaused")
      else if ethAmount == 0 then .error (.Revert "InvalidETHDeposit")
      else
        let minted := depositSwEthAmount ethAmount s.swEthToEthRate
        .ok { s with
          totalEthBacking  := s.totalEthBacking + ethAmount
          totalSwEthSupply := s.totalSwEthSupply + minted
          userSwEth        := updNat s.userSwEth user (s.userSwEth user + minted) }
  | .burn user swEthAmount => -- `swETH.sol:348-354`
      if swEthAmount == 0 then .error (.Revert "CannotBurnZeroSwETH")
      else if swEthAmount > s.userSwEth user then .error (.Revert "InsufficientBalance")
      else
        .ok { s with
          totalSwEthSupply := s.totalSwEthSupply - swEthAmount
          userSwEth        := updNat s.userSwEth user (s.userSwEth user - swEthAmount) }
  | .transfer from_ to amount => -- `ERC20Upgradeable._transfer` (`swETH.sol:32`)
      if amount > s.userSwEth from_ then .error (.Revert "InsufficientBalance")
      else if from_ == to then .ok s
      else
        let bal1 := updNat s.userSwEth from_ (s.userSwEth from_ - amount)
        .ok { s with userSwEth := updNat bal1 to (bal1 to + amount) }

/-- Repricing Oracle & admin transitions (`swETH.sol:137-146, 204-346`, `RepricingOracle.sol:126-128`). -/
def stepReprice (s : SwellWorld) (act : RepriceAction) : RuntimeResult SwellWorld :=
  match act with
  | .reprice preRewardEthReserves newEthRewards supplySnapshot rewardFeeBps now =>
      if supplySnapshot == 0 || s.totalSwEthSupply == 0 then .error (.Revert "CannotRepriceWithZeroSwETHSupply")
      else if preRewardEthReserves == 0 then .error (.Revert "InvalidPreRewardETHReserves")
      else if now < s.lastRepriceTimestamp || now - s.lastRepriceTimestamp < s.minRepriceTime then
        .error (.Revert "NotEnoughTimeElapsedForReprice")
      else if rewardFeeBps > BPS then .error (.Revert "RewardPercentageTotalOverflow")
      else
        let res := computeReprice preRewardEthReserves newEthRewards supplySnapshot rewardFeeBps
        let repriceDiff := absDiff res.2.2 s.swEthToEthRate
        let maxRepriceDiff := (s.swEthToEthRate * s.maxRepriceDiffBps) / BPS
        if s.lastRepriceTimestamp != 0 && repriceDiff > maxRepriceDiff then
          .error (.Revert "RepriceDifferenceTooLarge")
        else
          .ok { s with
            totalEthBacking      := res.1
            totalSwEthSupply     := s.totalSwEthSupply + res.2.1
            swEthToEthRate       := res.2.2
            lastRepriceTimestamp := now
            userSwEth            := updNat s.userSwEth .treasury (s.userSwEth .treasury + res.2.1) }
  | .setPaused p => .ok { s with paused := p }
  | .setMaxRepriceDiffBps bps => .ok { s with maxRepriceDiffBps := bps }

/-! ### Global Invariant & Wrapper-Free Composition -/

def SwellGlobalInv (s : SwellWorld) : Prop :=
  sumAccts s.userSwEth = s.totalSwEthSupply ∧ s.minRepriceTime > 0

def swellSystem (init : SwellWorld → Prop) : EvmSystem SwellWorld (Action2 UserAction RepriceAction) :=
  compose2 init stepUser stepReprice

/-! ### Pure Lean 4 Arithmetic & Conservation Lemmas -/

private theorem sum_upd_add (f : SwellAccount → Nat) (a : SwellAccount) (d : Nat) :
    sumAccts (updNat f a (f a + d)) = sumAccts f + d := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem sum_upd_sub (f : SwellAccount → Nat) (a : SwellAccount) (d : Nat) (h : d ≤ f a) :
    sumAccts (updNat f a (f a - d)) + d = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem acct_le_sum (f : SwellAccount → Nat) (a : SwellAccount) :
    f a ≤ sumAccts f := by cases a <;> simp [sumAccts] <;> omega
private theorem sum_upd_transfer (f : SwellAccount → Nat) (from_ to : SwellAccount) (d : Nat)
    (hNe : from_ ≠ to) (hLe : d ≤ f from_) :
    let bal1 := updNat f from_ (f from_ - d)
    sumAccts (updNat bal1 to (bal1 to + d)) = sumAccts f := by
  cases from_ <;> cases to <;> simp_all [sumAccts, updNat] <;> omega

theorem stepUser_preserves_inv (s : SwellWorld) (act : UserAction) (s' : SwellWorld)
    (hInv : SwellGlobalInv s) (hStep : stepUser s act = .ok s') : SwellGlobalInv s' := by
  rcases hInv with ⟨hSum, hMinTime⟩
  cases act with
  | deposit user ethAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userSwEth user (depositSwEthAmount ethAmount s.swEthToEthRate)
      exact ⟨by dsimp; omega, hMinTime⟩
  | burn user swEthAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userSwEth user swEthAmount (by omega)
      have hAcct := acct_le_sum s.userSwEth user
      exact ⟨by dsimp; omega, hMinTime⟩
  | transfer from_ to amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
      by_cases hEqAcc : (from_ == to) = true
      · simp only [hEqAcc, ite_true] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSum, hMinTime⟩
      · simp only [hEqAcc] at hStep; injection hStep with hEq; subst hEq
        have hNe : from_ ≠ to := by intro h; subst h; exact hEqAcc (beq_self_eq_true _)
        exact ⟨by dsimp; exact (sum_upd_transfer s.userSwEth from_ to amount hNe (by omega)).trans hSum, hMinTime⟩

theorem stepReprice_preserves_inv (s : SwellWorld) (act : RepriceAction) (s' : SwellWorld)
    (hInv : SwellGlobalInv s) (hStep : stepReprice s act = .ok s') : SwellGlobalInv s' := by
  rcases hInv with ⟨hSum, hMinTime⟩
  cases act with
  | reprice preRewardEthReserves newEthRewards supplySnapshot rewardFeeBps now =>
      simp only [stepReprice] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userSwEth .treasury
        (computeReprice preRewardEthReserves newEthRewards supplySnapshot rewardFeeBps).2.1
      exact ⟨by dsimp only at hAdd ⊢; omega, hMinTime⟩
  | setPaused p =>
      simp only [stepReprice] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSum, hMinTime⟩
  | setMaxRepriceDiffBps bps =>
      simp only [stepReprice] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSum, hMinTime⟩

/-- **swETH Supply Conservation Theorem**:
    `sumAccts userSwEth = totalSwEthSupply` holds inductively across all arbitrary
    interleavings of `stepUser` (deposit, burn, transfer) and `stepReprice` (reprice, admin). -/
theorem swell_supply_conservation_inductive (init : SwellWorld → Prop)
    (hInit : ∀ s, init s → SwellGlobalInv s) :
    ∀ s, Reachable (swellSystem init) s → SwellGlobalInv s :=
  compose2_inductive_invariant init SwellGlobalInv stepUser stepReprice
    hInit stepUser_preserves_inv stepReprice_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Real Swell Reprice Bound / Stale Oracle Seam) -/

def witnessSwellState : SwellWorld := {
  totalEthBacking := 100 * WAD, totalSwEthSupply := 100 * WAD, swEthToEthRate := WAD
  maxRepriceDiffBps := 500, minRepriceTime := 3600, lastRepriceTimestamp := 1000, paused := false
  userSwEth := fun a => if a == .lendingConsumer then 60 * WAD else if a == .alice then 40 * WAD else 0 }

theorem witnessSwellState_valid : SwellGlobalInv witnessSwellState := ⟨by decide, by decide⟩

/-- **Counterexample — Slashing Rate Drop & `RepriceDifferenceTooLarge` Stale Oracle Freeze**
    (`swETH.sol:251-266`, `RepricingOracle.sol:117-128`):
    1. A 2% slashing (`100 → 98 WAD`) is within `maxRepriceDiffBps` (5%), so `reprice` succeeds
       and strictly reduces `swEthToEthRate` (`1.00 → 0.98 WAD`) while preserving `SwellGlobalInv`.
    2. A severe 10% slashing (`98 → 88 WAD`) exceeds `maxRepriceDiffBps` (5%), reverting `reprice`
       with `RepriceDifferenceTooLarge` (`swETH.sol:264`) and freezing `swEthToEthRate` at the stale
       pre-slashing rate (`0.98 WAD`), never reaching `RepricingOracle.lockdown()`. -/
theorem counterexample_swell_reprice_bound_stale_oracle_seam :
    ∃ s1,
      stepReprice witnessSwellState (.reprice (98 * WAD) 0 (100 * WAD) 1000 5000) = .ok s1 ∧
      SwellGlobalInv s1 ∧
      s1.swEthToEthRate < witnessSwellState.swEthToEthRate ∧
      stepReprice s1 (.reprice (88 * WAD) 0 (100 * WAD) 1000 9000) =
        .error (.Revert "RepriceDifferenceTooLarge") := by
  let s1 : SwellWorld := { witnessSwellState with
    totalEthBacking := 98 * WAD, swEthToEthRate := 98 * 10 ^ 16, lastRepriceTimestamp := 5000
    userSwEth := updNat witnessSwellState.userSwEth .treasury 0 }
  refine ⟨s1, ?_, ⟨by decide, by decide⟩, by decide, ?_⟩
  · have hC : computeReprice (98 * WAD) 0 (100 * WAD) 1000 = (98 * WAD, 0, 98 * 10 ^ 16) := by decide
    have hD : absDiff (98 * 10 ^ 16) WAD = 2 * 10 ^ 16 := by decide
    have hM : (WAD * 500) / BPS = 5 * 10 ^ 16 := by decide
    simp only [stepReprice, witnessSwellState, s1, hC, hD, hM,
               show (100 * WAD == 0) = false by decide, show (98 * WAD == 0) = false by decide,
               show ¬(5000 < 1000) by decide, show ¬(5000 - 1000 < 3600) by decide,
               show ¬(1000 > BPS) by decide, show (1000 != 0) = true by decide,
               show ¬(2 * 10 ^ 16 > 5 * 10 ^ 16) by decide,
               decide_false, Bool.false_or, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
    rfl
  · have hC : computeReprice (88 * WAD) 0 (100 * WAD) 1000 = (88 * WAD, 0, 88 * 10 ^ 16) := by decide
    have hD : absDiff (88 * 10 ^ 16) (98 * 10 ^ 16) = 10 * 10 ^ 16 := by decide
    have hM : (98 * 10 ^ 16 * 500) / BPS = 49 * 10 ^ 15 := by decide
    simp only [stepReprice, s1, witnessSwellState, hC, hD, hM,
               show (100 * WAD == 0) = false by decide, show (88 * WAD == 0) = false by decide,
               show ¬(9000 < 5000) by decide, show ¬(9000 - 5000 < 3600) by decide,
               show ¬(1000 > BPS) by decide, show (5000 != 0) = true by decide,
               show 10 * 10 ^ 16 > 49 * 10 ^ 15 by decide,
               decide_false, decide_true, Bool.false_or, Bool.true_and, ↓reduceIte, Bool.false_eq_true]

end Evm.Protocols.Swell
