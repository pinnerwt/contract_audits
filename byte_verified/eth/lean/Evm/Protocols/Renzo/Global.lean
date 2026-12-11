/-
  Evm/Protocols/Renzo/Global.lean — Formal Verification of Renzo (`ezETH` + `RestakeManager`)
  Audited Ethereum Mainnet Solidity (`/home/pgi/trading/audits/evm-next65/renzo/`):
    - `RestakeManager.sol:26-128` (roles, `notPaused`, `riskOracleMiddleware`, `setPaused`)
    - `RestakeManager.sol:296-383` (`calculateTVLs`), `498-613` (`deposit`), `619-648` (`depositETH`)
    - `RestakeManager.sol:679-700` (`depositTokenRewardsFromProtocol`)
    - `ezETH.sol:13-64` (`EzEthToken`: `ERC20Upgradeable`, `onlyMinterBurner` `mint`/`burn`)
  Composes raw `stepDeposit` + `stepEigenAdmin` via `Evm.Runtime.compose2_inductive_invariant` (zero wrappers).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Renzo

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive RenzoAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def RenzoAccount.toAddr : RenzoAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def WAD : Nat := 10 ^ 18  -- 18-decimal precision (`RestakeManager.sol:241`, `ezETH.sol:13`)

/-- Global Renzo (`RestakeManager` + `EzEthToken`) state. -/
structure RenzoWorld where
  totalTvlEth         : Nat                -- `RestakeManager.sol:296-383` (`calculateTVLs().totalTVL`)
  totalEzEthSupply    : Nat                -- `ezETH.sol:13, 41-48` (`ERC20Upgradeable._totalSupply`)
  paused              : Bool               -- `RestakeManager.sol:93, 126-128` (`paused`)
  riskOraclePaused    : Bool               -- `RestakeManager.sol:93` (`riskOracleMiddleware.depositPaused()`)
  withdrawQueueLocked : Bool               -- `RestakeManager.sol:301, 376-380, 575` (async `WithdrawQueue`)
  userEzEth           : RenzoAccount → Nat -- `ezETH.sol:13` (`ERC20Upgradeable._balances`)
  collateralToken     : TokenSpec          -- Collateral ERC-20 risk profile (e.g. `stETH`, `wBETH`)

def sumUserEzEth (s : RenzoWorld) : Nat :=
  s.userEzEth .alice + s.userEzEth .bob + s.userEzEth .attacker + s.userEzEth .treasury

def updBal (f : RenzoAccount → Nat) (a : RenzoAccount) (v : Nat) : RenzoAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Renzo Mint & Exchange-Rate Math -/

/-- Verbatim `renzoOracle.calculateMintAmount(totalTVL, newValueAdded, ezETH.totalSupply())`
    (`RestakeManager.sol:602-606, 637-641`). -/
def calculateMintAmount (totalTvl newValue totalSupply : Nat) : Nat :=
  if totalSupply == 0 || totalTvl == 0 then newValue
  else (newValue * totalSupply) / totalTvl

/-- ETH backing per `1 ezETH` in WAD (`1e18`). -/
def backingPerEzEthWad (s : RenzoWorld) : Nat :=
  if s.totalEzEthSupply == 0 then WAD
  else (s.totalTvlEth * WAD) / s.totalEzEthSupply

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive DepositAction where
  | depositETH           (caller : RenzoAccount) (ethAmount : Nat)
  | depositCollateral    (caller : RenzoAccount) (amount : Nat)
  | transferEzEth        (fromAcc toAcc : RenzoAccount) (amount : Nat)
  | attemptImmediateExit (caller : RenzoAccount) (ezEthAmount : Nat)
  deriving DecidableEq, Repr

inductive EigenAdminAction where
  | accrueRewards          (rewardEth : Nat)
  | eigenLayerSlash        (slashEth : Nat)
  | setPaused              (flag : Bool)
  | setRiskOraclePaused    (flag : Bool)
  | setWithdrawQueueLocked (flag : Bool)
  | minterBurn             (fromAcc : RenzoAccount) (amount : Nat)
  deriving DecidableEq, Repr

def stepDeposit (s : RenzoWorld) (act : DepositAction) : RuntimeResult RenzoWorld :=
  match act with
  | .depositETH caller ethAmount => -- `RestakeManager.sol:619-648` (`nonReentrant notPaused`)
      if s.paused || s.riskOraclePaused then .error (.Revert "ContractPaused")
      else if ethAmount == 0 then .error (.Revert "InvalidTokenAmount")
      else
        let minted := calculateMintAmount s.totalTvlEth ethAmount s.totalEzEthSupply
        .ok { s with
          totalTvlEth      := s.totalTvlEth + ethAmount
          totalEzEthSupply := s.totalEzEthSupply + minted
          userEzEth        := updBal s.userEzEth caller (s.userEzEth caller + minted) }
  | .depositCollateral caller amount => -- `RestakeManager.sol:498-613` (`safeTransferFrom` + `calculateMintAmount`)
      if s.paused || s.riskOraclePaused then .error (.Revert "ContractPaused")
      else if amount == 0 then .error (.Revert "InvalidTokenAmount")
      else
        let received := deliveredAmount s.collateralToken amount
        let minted   := calculateMintAmount s.totalTvlEth amount s.totalEzEthSupply
        .ok { s with
          totalTvlEth      := s.totalTvlEth + received
          totalEzEthSupply := s.totalEzEthSupply + minted
          userEzEth        := updBal s.userEzEth caller (s.userEzEth caller + minted) }
  | .transferEzEth fromAcc toAcc amount => -- `ezETH.sol:13` (`ERC20Upgradeable._transfer`)
      if amount > s.userEzEth fromAcc then .error .InsufficientBalance
      else if fromAcc == toAcc then .ok s
      else
        let afterSub := updBal s.userEzEth fromAcc (s.userEzEth fromAcc - amount)
        .ok { s with userEzEth := updBal afterSub toAcc (afterSub toAcc + amount) }
  | .attemptImmediateExit caller ezEthAmount => -- `RestakeManager.sol:92-95, 301, 575` (pause / async WithdrawQueue)
      if s.paused || s.riskOraclePaused then .error (.Revert "ContractPaused")
      else if s.withdrawQueueLocked then .error (.Revert "WithdrawQueueDelay")
      else if ezEthAmount == 0 then .error (.Revert "InvalidTokenAmount")
      else if ezEthAmount > s.userEzEth caller then .error .InsufficientBalance
      else
        let payout := if s.totalEzEthSupply == 0 then 0
                      else (ezEthAmount * s.totalTvlEth) / s.totalEzEthSupply
        if payout > s.totalTvlEth then .error (.Revert "InsufficientTVL")
        else
          .ok { s with
            totalTvlEth      := s.totalTvlEth - payout
            totalEzEthSupply := s.totalEzEthSupply - ezEthAmount
            userEzEth        := updBal s.userEzEth caller (s.userEzEth caller - ezEthAmount) }

def stepEigenAdmin (s : RenzoWorld) (act : EigenAdminAction) : RuntimeResult RenzoWorld :=
  match act with
  | .accrueRewards rewardEth => -- `RestakeManager.sol:679-700` (`depositTokenRewardsFromProtocol`)
      .ok { s with totalTvlEth := s.totalTvlEth + rewardEth }
  | .eigenLayerSlash slashEth => -- EigenLayer slashing / strategy TVL drop (`RestakeManager.sol:327-363`)
      if slashEth > s.totalTvlEth then .error (.Revert "TVLUnderflow")
      else .ok { s with totalTvlEth := s.totalTvlEth - slashEth }
  | .setPaused flag => -- `RestakeManager.sol:126-128` (`onlyDepositWithdrawPauserAdmin`)
      .ok { s with paused := flag }
  | .setRiskOraclePaused flag => -- `RestakeManager.sol:93` (`riskOracleMiddleware.depositPaused()`)
      .ok { s with riskOraclePaused := flag }
  | .setWithdrawQueueLocked flag => -- `WithdrawQueue` / EigenLayer unbonding lock
      .ok { s with withdrawQueueLocked := flag }
  | .minterBurn fromAcc amount => -- `ezETH.sol:46-48` (`onlyMinterBurner` `burn`)
      if amount > s.userEzEth fromAcc then .error .InsufficientBalance
      else
        .ok { s with
          totalEzEthSupply := s.totalEzEthSupply - amount
          userEzEth        := updBal s.userEzEth fromAcc (s.userEzEth fromAcc - amount) }

/-! ### Global Invariant & Wrapper-Free Composition -/

def RenzoGlobalInv (s : RenzoWorld) : Prop :=
  sumUserEzEth s = s.totalEzEthSupply

def renzoSystem (init : RenzoWorld → Prop) :
    EvmSystem RenzoWorld (Action2 DepositAction EigenAdminAction) :=
  compose2 init stepDeposit stepEigenAdmin

private theorem sum_upd_add (f : RenzoAccount → Nat) (a : RenzoAccount) (d : Nat) :
    (updBal f a (f a + d) .alice + updBal f a (f a + d) .bob +
     updBal f a (f a + d) .attacker + updBal f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by
  cases a <;> simp [updBal] <;> omega

private theorem sum_upd_sub (f : RenzoAccount → Nat) (a : RenzoAccount) (d : Nat) (h : d ≤ f a) :
    (updBal f a (f a - d) .alice + updBal f a (f a - d) .bob +
     updBal f a (f a - d) .attacker + updBal f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by
  cases a <;> simp [updBal] <;> omega

theorem stepDeposit_preserves_inv (s : RenzoWorld) (act : DepositAction) (s' : RenzoWorld)
    (hInv : RenzoGlobalInv s) (hStep : stepDeposit s act = .ok s') : RenzoGlobalInv s' := by
  cases act with
  | depositETH caller ethAmount =>
      simp only [stepDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userEzEth caller (calculateMintAmount s.totalTvlEth ethAmount s.totalEzEthSupply)
      simp only [RenzoGlobalInv, sumUserEzEth] at *; omega
  | depositCollateral caller amount =>
      simp only [stepDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userEzEth caller (calculateMintAmount s.totalTvlEth amount s.totalEzEthSupply)
      simp only [RenzoGlobalInv, sumUserEzEth] at *; omega
  | transferEzEth fromAcc toAcc amount =>
      simp only [stepDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : fromAcc = toAcc
      · simp [hEqAcc] at hStep; subst hStep; exact hInv
      · simp only [beq_false_of_ne hEqAcc] at hStep; injection hStep with hEq; subst hEq
        have hSub := sum_upd_sub s.userEzEth fromAcc amount (by omega)
        have hAdd := sum_upd_add (updBal s.userEzEth fromAcc (s.userEzEth fromAcc - amount)) toAcc amount
        simp only [RenzoGlobalInv, sumUserEzEth] at *; omega
  | attemptImmediateExit caller ezEthAmount =>
      simp only [stepDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userEzEth caller ezEthAmount (by omega)
      simp only [RenzoGlobalInv, sumUserEzEth] at *; omega

theorem stepEigenAdmin_preserves_inv (s : RenzoWorld) (act : EigenAdminAction) (s' : RenzoWorld)
    (hInv : RenzoGlobalInv s) (hStep : stepEigenAdmin s act = .ok s') : RenzoGlobalInv s' := by
  cases act with
  | accrueRewards _ => simp only [stepEigenAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | eigenLayerSlash _ =>
      simp only [stepEigenAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | setPaused _ => simp only [stepEigenAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | setRiskOraclePaused _ => simp only [stepEigenAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | setWithdrawQueueLocked _ => simp only [stepEigenAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | minterBurn fromAcc amount =>
      simp only [stepEigenAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userEzEth fromAcc amount (by omega)
      simp only [RenzoGlobalInv, sumUserEzEth] at *; omega

/-- **Inductive ezETH Supply Conservation Theorem**: `sumUserEzEth s = s.totalEzEthSupply`
    across all reachable states of the composed raw Deposit + EigenAdmin system (zero wrapper guards). -/
theorem renzo_supply_conservation_inductive (init : RenzoWorld → Prop)
    (hInit : ∀ s, init s → RenzoGlobalInv s) :
    ∀ s, Reachable (renzoSystem init) s → RenzoGlobalInv s :=
  compose2_inductive_invariant init RenzoGlobalInv stepDeposit stepEigenAdmin
    hInit stepDeposit_preserves_inv stepEigenAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (EigenLayer Slashing + Pause / WithdrawQueue Seam) -/

def witnessRenzoState : RenzoWorld := {
  totalTvlEth         := 200 * WAD
  totalEzEthSupply    := 200 * WAD
  paused              := false
  riskOraclePaused    := false
  withdrawQueueLocked := true
  userEzEth           := fun a => if a == .alice || a == .bob then 100 * WAD else 0
  collateralToken     := specStEth }

def witnessSlashed : RenzoWorld := { witnessRenzoState with totalTvlEth := 160 * WAD }
def witnessPaused  : RenzoWorld := { witnessSlashed with paused := true }

theorem witnessRenzoState_valid : RenzoGlobalInv witnessRenzoState := rfl

/-- **Real Seam / Counterexample Theorem** (`RestakeManager.sol:92-95, 126-128, 296-383, 629-648`):
    1. EigenLayer slashing (`40 ETH`) drops `totalTvlEth` from `200 ETH` to `160 ETH` while
       `totalEzEthSupply` stays `200 ezETH`, strictly lowering `backingPerEzEthWad` (`0.8e18 < 1.0e18`).
    2. Renzo's asynchronous `WithdrawQueue` / unbonding lock blocks immediate exit (`"WithdrawQueueDelay"`).
    3. `onlyDepositWithdrawPauserAdmin` setting `paused = true` preserves `RenzoGlobalInv` while
       blocking both `depositETH` and `attemptImmediateExit` (`"ContractPaused"`). -/
theorem counterexample_renzo_slashing_and_pause_seam :
    RenzoGlobalInv witnessRenzoState ∧
    (∃ sSlashed sPaused,
      stepEigenAdmin witnessRenzoState (.eigenLayerSlash (40 * WAD)) = .ok sSlashed ∧
      RenzoGlobalInv sSlashed ∧
      backingPerEzEthWad sSlashed < backingPerEzEthWad witnessRenzoState ∧
      stepDeposit sSlashed (.attemptImmediateExit .alice (100 * WAD)) =
        .error (.Revert "WithdrawQueueDelay") ∧
      stepEigenAdmin sSlashed (.setPaused true) = .ok sPaused ∧
      RenzoGlobalInv sPaused ∧
      stepDeposit sPaused (.depositETH .bob (10 * WAD)) = .error (.Revert "ContractPaused") ∧
      stepDeposit sPaused (.attemptImmediateExit .alice (100 * WAD)) =
        .error (.Revert "ContractPaused")) :=
  ⟨witnessRenzoState_valid,
   ⟨witnessSlashed, witnessPaused,
    rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩⟩

end Evm.Protocols.Renzo
