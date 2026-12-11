/-
  Evm/Protocols/RocketPool/Global.lean — Formal Verification of Rocket Pool (rETH + RocketDepositPool)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next20/rocket-pool/contracts/contract/`):
    - `token/RocketTokenRETH.sol`         (lines 39-75, 94-133, 157-172)
    - `deposit/RocketDepositPool.sol`     (lines 96-108, 114-157, 215-230, 349-448, 462-471)
    - `network/RocketNetworkBalances.sol` (lines 81-166)

  Composes raw user actions (`deposit` / `burn` / `transfer`) and Beacon Chain oracle/assignment
  actions (`updateNetworkBalancesReward` / `updateNetworkBalancesSlash` / `assignToMinipool`)
  via `Evm.Runtime.compose2_inductive_invariant` (zero artificial wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.RocketPool

open Evm.Vm Evm.Runtime

inductive RocketAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def RocketAccount.toAddr : RocketAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def ONE_ETH  : Nat := 10 ^ 18  -- `RocketTokenRETH.sol:67`
def BPS_BASE : Nat := 10000    -- Fee basis points denominator (`RocketDepositPool.sol:148`)

/-- Global Rocket Pool state (`RocketTokenRETH` + `RocketDepositPool` + `RocketNetworkBalances`). -/
structure RocketPoolWorld where
  totalEth        : Nat                  -- `RocketNetworkBalances.getTotalETHBalance()` (liquid + staked)
  rethSupply      : Nat                  -- `RocketTokenRETH.totalSupply()` / `getTotalRETHSupply()`
  rethContractEth : Nat                  -- `address(rocketTokenRETH).balance`
  depositPoolEth  : Nat                  -- `RocketDepositPool.getExcessBalance()`
  depositFeeBps   : Nat                  -- Protocol deposit fee in bps (`< 10000`)
  userReth        : RocketAccount → Nat  -- Per-account rETH balances

def sumUserReth (s : RocketPoolWorld) : Nat :=
  s.userReth .alice + s.userReth .bob + s.userReth .attacker + s.userReth .treasury

def updReth (f : RocketAccount → Nat) (a : RocketAccount) (v : Nat) : RocketAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Exchange-Rate & Collateral Math (`RocketTokenRETH.sol:39-75`) -/

def getEthValue (s : RocketPoolWorld) (rethAmount : Nat) : Nat := -- `RocketTokenRETH.sol:39-48`
  if s.rethSupply == 0 then rethAmount else (rethAmount * s.totalEth) / s.rethSupply

def getRethValue (s : RocketPoolWorld) (ethAmount : Nat) : Nat := -- `RocketTokenRETH.sol:51-62`
  if s.rethSupply == 0 then ethAmount else (ethAmount * s.rethSupply) / s.totalEth

def getExchangeRate (s : RocketPoolWorld) : Nat := getEthValue s ONE_ETH -- `RocketTokenRETH.sol:66-68`

def getTotalCollateral (s : RocketPoolWorld) : Nat := s.rethContractEth + s.depositPoolEth -- `RocketTokenRETH.sol:72-75`

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | deposit  (caller : RocketAccount) (ethAmount : Nat)
  | burn     (caller : RocketAccount) (rethAmount : Nat)
  | transfer (sender recipient : RocketAccount) (rethAmount : Nat)
  deriving DecidableEq, Repr

inductive BeaconAction where
  | updateNetworkBalancesReward (rewardEth : Nat)
  | updateNetworkBalancesSlash  (slashEth : Nat)
  | assignToMinipool            (ethAmount : Nat)
  deriving DecidableEq, Repr

def stepUser (s : RocketPoolWorld) (act : UserAction) : RuntimeResult RocketPoolWorld :=
  match act with
  | .deposit caller ethAmount => -- `RocketDepositPool.sol:114-157`, `RocketTokenRETH.sol:94-103`
      if ethAmount == 0 then .error (.Revert "ZERO_DEPOSIT")
      else if s.rethSupply > 0 && s.totalEth == 0 then
        .error (.Revert "Cannot calculate rETH token amount while total network balance is zero")
      else
        let depositNet := ethAmount - (ethAmount * s.depositFeeBps) / BPS_BASE
        let rethOut := getRethValue s depositNet
        if rethOut == 0 then .error (.Revert "Invalid token mint amount")
        else
          .ok { s with
            totalEth := s.totalEth + ethAmount, rethSupply := s.rethSupply + rethOut
            depositPoolEth := s.depositPoolEth + ethAmount
            userReth := updReth s.userReth caller (s.userReth caller + rethOut) }
  | .burn caller rethAmount => -- `RocketTokenRETH.sol:106-133`, `RocketDepositPool.sol:462-471`
      if rethAmount == 0 then .error (.Revert "Invalid token burn amount")
      else if rethAmount > s.userReth caller then .error (.Revert "Insufficient rETH balance")
      else
        let ethOut := getEthValue s rethAmount
        if ethOut > getTotalCollateral s then .error (.Revert "Insufficient ETH balance for exchange")
        else
          let newRethEth := if s.rethContractEth ≥ ethOut then s.rethContractEth - ethOut else 0
          let newPoolEth := if s.rethContractEth ≥ ethOut then s.depositPoolEth
                            else s.depositPoolEth - (ethOut - s.rethContractEth)
          .ok { s with
            totalEth := s.totalEth - ethOut, rethSupply := s.rethSupply - rethAmount
            rethContractEth := newRethEth, depositPoolEth := newPoolEth
            userReth := updReth s.userReth caller (s.userReth caller - rethAmount) }
  | .transfer sender recipient rethAmount => -- `RocketTokenRETH.sol:157-172`
      if rethAmount > s.userReth sender then .error .InsufficientBalance
      else
        let afterSub := updReth s.userReth sender (s.userReth sender - rethAmount)
        .ok { s with userReth := updReth afterSub recipient (afterSub recipient + rethAmount) }

def stepBeacon (s : RocketPoolWorld) (act : BeaconAction) : RuntimeResult RocketPoolWorld :=
  match act with
  | .updateNetworkBalancesReward rewardEth => -- `RocketNetworkBalances.sol:135-166`
      .ok { s with totalEth := s.totalEth + rewardEth }
  | .updateNetworkBalancesSlash slashEth => -- `RocketNetworkBalances.sol:90, 123, 146-163`
      if slashEth > s.totalEth - getTotalCollateral s then .error (.Revert "Invalid network balances")
      else if s.rethSupply > 0 && slashEth ≥ s.totalEth then .error (.Revert "Change exceeds maximum")
      else .ok { s with totalEth := s.totalEth - slashEth }
  | .assignToMinipool ethAmount => -- `RocketDepositPool.sol:349-448`
      if ethAmount > s.depositPoolEth then .error .InsufficientBalance
      else .ok { s with depositPoolEth := s.depositPoolEth - ethAmount }

/-! ### Global Invariant & Wrapper-Free Composition -/

def RocketPoolGlobalInv (s : RocketPoolWorld) : Prop :=
  s.depositFeeBps < BPS_BASE ∧ sumUserReth s = s.rethSupply ∧
  getTotalCollateral s ≤ s.totalEth ∧ (s.rethSupply > 0 → s.totalEth > 0)

def rocketPoolSystem (init : RocketPoolWorld → Prop) :
    EvmSystem RocketPoolWorld (Action2 UserAction BeaconAction) :=
  compose2 init stepUser stepBeacon

private theorem sum_upd_add (f : RocketAccount → Nat) (a : RocketAccount) (d : Nat) :
    (updReth f a (f a + d) .alice + updReth f a (f a + d) .bob +
     updReth f a (f a + d) .attacker + updReth f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by cases a <;> simp [updReth] <;> omega

private theorem sum_upd_sub (f : RocketAccount → Nat) (a : RocketAccount) (d : Nat) (h : d ≤ f a) :
    (updReth f a (f a - d) .alice + updReth f a (f a - d) .bob +
     updReth f a (f a - d) .attacker + updReth f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by cases a <;> simp [updReth] <;> omega

private theorem bal_le_sum (f : RocketAccount → Nat) (a : RocketAccount) :
    f a ≤ f .alice + f .bob + f .attacker + f .treasury := by cases a <;> omega

private theorem burn_partial_leaves_eth_pos (r supply tot : Nat)
    (hLt : r < supply) (hTot : tot > 0) : (r * tot) / supply < tot := by
  have hSupPos : supply > 0 := by omega
  have hMulLt : r * tot < supply * tot := Nat.mul_lt_mul_of_pos_right hLt hTot
  rw [Nat.div_lt_iff_lt_mul hSupPos]; simpa [Nat.mul_comm] using hMulLt

theorem stepUser_preserves_inv (s : RocketPoolWorld) (act : UserAction) (s' : RocketPoolWorld)
    (hInv : RocketPoolGlobalInv s) (hStep : stepUser s act = .ok s') : RocketPoolGlobalInv s' := by
  rcases hInv with ⟨hFee, hSum, hCol, hPos⟩
  cases act with
  | deposit caller ethAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userReth caller (getRethValue s (ethAmount - (ethAmount * s.depositFeeBps) / BPS_BASE))
      have hEthPos : ethAmount > 0 := by cases ethAmount with | zero => simp at hNz | succ _ => omega
      simp only [RocketPoolGlobalInv, sumUserReth, getTotalCollateral] at *
      exact ⟨hFee, by omega, by omega, fun _ => by omega⟩
  | burn caller rethAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩
      injection hStep with hEq; subst hEq
      have hLeSup : rethAmount ≤ s.rethSupply := by
        have hb := bal_le_sum s.userReth caller; unfold sumUserReth at hSum; omega
      have hSub := sum_upd_sub s.userReth caller rethAmount (by omega)
      have hCol' : (if s.rethContractEth ≥ getEthValue s rethAmount
                    then s.rethContractEth - getEthValue s rethAmount else 0) +
                   (if s.rethContractEth ≥ getEthValue s rethAmount
                    then s.depositPoolEth else s.depositPoolEth - (getEthValue s rethAmount - s.rethContractEth))
                   ≤ s.totalEth - getEthValue s rethAmount := by
        unfold getTotalCollateral at hLiq hCol; split <;> omega
      have hPos' : s.rethSupply - rethAmount > 0 → s.totalEth - getEthValue s rethAmount > 0 := by
        intro hRem
        have hTotPos : s.totalEth > 0 := hPos (by omega)
        have hNe : (s.rethSupply == 0) = false := by
          cases h : (s.rethSupply == 0) with
          | false => rfl | true => have : s.rethSupply = 0 := beq_iff_eq.mp h; omega
        have hEthLt : getEthValue s rethAmount < s.totalEth := by
          unfold getEthValue; simp [hNe]
          exact burn_partial_leaves_eth_pos rethAmount s.rethSupply s.totalEth (by omega) hTotPos
        omega
      simp only [RocketPoolGlobalInv, sumUserReth, getTotalCollateral] at *
      exact ⟨hFee, by omega, by simpa using hCol', hPos'⟩
  | transfer sender recipient rethAmount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userReth sender rethAmount (by omega)
      have hAdd := sum_upd_add (updReth s.userReth sender (s.userReth sender - rethAmount)) recipient rethAmount
      simp only [RocketPoolGlobalInv, sumUserReth, getTotalCollateral] at *
      exact ⟨hFee, by omega, hCol, hPos⟩

theorem stepBeacon_preserves_inv (s : RocketPoolWorld) (act : BeaconAction) (s' : RocketPoolWorld)
    (hInv : RocketPoolGlobalInv s) (hStep : stepBeacon s act = .ok s') : RocketPoolGlobalInv s' := by
  rcases hInv with ⟨hFee, hSum, hCol, hPos⟩
  cases act with
  | updateNetworkBalancesReward rewardEth =>
      simp only [stepBeacon] at hStep; injection hStep with hEq; subst hEq
      simp only [RocketPoolGlobalInv, sumUserReth, getTotalCollateral] at *
      exact ⟨hFee, hSum, by omega, fun h => by have := hPos h; omega⟩
  | updateNetworkBalancesSlash slashEth =>
      simp only [stepBeacon] at hStep
      rcases ite_err_eq_ok hStep with ⟨hStaked, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hRem, hStep⟩
      injection hStep with hEq; subst hEq
      simp only [RocketPoolGlobalInv, sumUserReth, getTotalCollateral] at *
      refine ⟨hFee, hSum, by omega, fun hSup => ?_⟩
      by_cases hGe : slashEth ≥ s.totalEth
      · simp [hSup, hGe] at hRem
      · omega
  | assignToMinipool ethAmount =>
      simp only [stepBeacon] at hStep; rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩
      injection hStep with hEq; subst hEq
      simp only [RocketPoolGlobalInv, sumUserReth, getTotalCollateral] at *
      exact ⟨hFee, hSum, by omega, hPos⟩

/-- **Inductive rETH Supply & Collateral Accounting Conservation Theorem**. -/
theorem rocketpool_supply_conservation_inductive (init : RocketPoolWorld → Prop)
    (hInit : ∀ s, init s → RocketPoolGlobalInv s) :
    ∀ s, Reachable (rocketPoolSystem init) s → RocketPoolGlobalInv s :=
  compose2_inductive_invariant init RocketPoolGlobalInv stepUser stepBeacon
    hInit stepUser_preserves_inv stepBeacon_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real Rocket Pool Seams) -/

def witnessRocketState : RocketPoolWorld := {
  totalEth := 120 * ONE_ETH, rethSupply := 100 * ONE_ETH
  rethContractEth := 3 * ONE_ETH, depositPoolEth := 2 * ONE_ETH, depositFeeBps := 5
  userReth := fun a => if a == .alice then 50 * ONE_ETH else if a == .bob then 50 * ONE_ETH else 0 }

theorem witnessRocketState_valid : RocketPoolGlobalInv witnessRocketState :=
  ⟨by decide, by decide, by decide, fun _ => by decide⟩

/-- **Counterexample 1 — rETH Burn Liquidity Liveness Seam (Law III)**
    (`RocketTokenRETH.sol:72-75, 106-115`): Burning 10 rETH (12 ETH value) reverts
    (`Insufficient ETH balance for exchange`) because only 5 ETH is liquid (`115 ETH` staked). -/
theorem counterexample_rocketpool_burn_liquidity_block :
    RocketPoolGlobalInv witnessRocketState ∧
    10 * ONE_ETH ≤ witnessRocketState.userReth .alice ∧
    getEthValue witnessRocketState (10 * ONE_ETH) ≤ witnessRocketState.totalEth ∧
    getTotalCollateral witnessRocketState < getEthValue witnessRocketState (10 * ONE_ETH) ∧
    stepUser witnessRocketState (.burn .alice (10 * ONE_ETH)) =
      .error (.Revert "Insufficient ETH balance for exchange") :=
  ⟨witnessRocketState_valid, by decide, by decide, by decide, rfl⟩

/-- **Counterexample 2 — Beacon Slashing `rETH` Exchange-Rate Drop Seam**
    (`RocketNetworkBalances.sol:135-166`, `RocketTokenRETH.sol:39-48, 66-68`):
    A 10 ETH slashing report preserves `RocketPoolGlobalInv` and `userReth`, yet strictly drops
    `getExchangeRate()` (`1.10e18 < 1.20e18`), cascading into Aave V3 / Morpho Blue bad debt. -/
theorem counterexample_rocketpool_slashing_rate_drop :
    ∃ s', stepBeacon witnessRocketState (.updateNetworkBalancesSlash (10 * ONE_ETH)) = .ok s' ∧
      RocketPoolGlobalInv s' ∧ s'.userReth .alice = witnessRocketState.userReth .alice ∧
      getExchangeRate s' < getExchangeRate witnessRocketState :=
  ⟨{ witnessRocketState with totalEth := 110 * ONE_ETH }, rfl,
   ⟨by decide, by decide, by decide, fun _ => by decide⟩, rfl, by decide⟩

end Evm.Protocols.RocketPool
