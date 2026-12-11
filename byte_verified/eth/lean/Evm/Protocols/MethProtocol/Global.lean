/-
  Evm/Protocols/MethProtocol/Global.lean — Formal Verification of mETH Protocol (Mantle LSP)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next45/meth/src/`):
    - `Staking.sol`                (lines 186-194, 319-409, 431-459, 553-611, 635-644)
    - `METH.sol`                   (lines 21, 67-94, 107-126)
    - `UnstakeRequestsManager.sol` (lines 104-122, 157-221, 291-293, 359-364, 383-385)

  Composes raw `stepUser` and `stepOracle` via `Evm.Runtime.compose2_inductive_invariant` (zero wrappers).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.MethProtocol

open Evm.Vm
open Evm.Runtime

inductive MethAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def MethAccount.toAddr : MethAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def ONE_ETH            : Nat := 10 ^ 18
def BASIS_POINTS_DENOM : Nat := 10000 -- `Staking.sol:191`
def MAX_EXCHANGE_ADJ   : Nat := 1000  -- `Staking.sol:194` (10%)

/-- Global mETH Protocol state (`Staking` + `METH` + `UnstakeRequestsManager` + `Oracle`). -/
structure MethWorld where
  totalControlledEth : Nat -- `Staking.totalControlled()` (`Staking.sol:598-611`)
  totalMethSupply    : Nat -- `METH.totalSupply()` (`METH.sol:21`)
  unallocatedEth     : Nat -- `Staking.unallocatedETH` (`Staking.sol:145`)
  pendingUnstakeEth  : Nat -- pending unstake ETH requested (`UnstakeRequestsManager.sol:119, 162`)
  lockedUnstakeMeth  : Nat -- mETH locked in `UnstakeRequestsManager` until claim (`UnstakeRequestsManager.sol:218`)
  allocatedForClaims : Nat -- `UnstakeRequestsManager.allocatedETHForClaims` (`UnstakeRequestsManager.sol:104`)
  oracleUpdateBlock  : Nat -- `oracle.latestRecord().updateEndBlock` (`UnstakeRequestsManager.sol:384`)
  currentBlock       : Nat -- `block.number` (`UnstakeRequestsManager.sol:170`)
  blocksToFinalize   : Nat -- `numberOfBlocksToFinalize` (`UnstakeRequestsManager.sol:111`)
  pendingReqBlock    : Nat -- creation `blockNumber` of latest unstake request (`UnstakeRequestsManager.sol:170`)
  exchangeAdjBps     : Nat -- `Staking.exchangeAdjustmentRate` (`Staking.sol:186`)
  userMeth           : MethAccount → Nat
  paused             : Bool

def sumUserMeth (s : MethWorld) : Nat :=
  s.userMeth .alice + s.userMeth .bob + s.userMeth .attacker + s.userMeth .treasury

def updMeth (f : MethAccount → Nat) (a : MethAccount) (v : Nat) : MethAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Exchange Rate Math (`Staking.sol:553-594`) -/

/-- Verbatim `Staking.ethToMETH` (`Staking.sol:553-574`). -/
def ethToMETH (s : MethWorld) (ethAmount : Nat) : Nat :=
  if s.totalMethSupply == 0 then ethAmount
  else (ethAmount * (s.totalMethSupply * (BASIS_POINTS_DENOM - s.exchangeAdjBps))) /
       (s.totalControlledEth * BASIS_POINTS_DENOM)

/-- Verbatim `Staking.mETHToETH` (`Staking.sol:578-594`). -/
def mETHToETH (s : MethWorld) (methAmount : Nat) : Nat :=
  if s.totalMethSupply == 0 then methAmount
  else (methAmount * s.totalControlledEth) / s.totalMethSupply

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | stake (caller : MethAccount) (ethAmount minMethAmount : Nat)
  | transfer (sender recipient : MethAccount) (methAmount : Nat)
  | unstakeRequest (caller : MethAccount) (methAmount minEthAmount : Nat)
  | claimUnstake (methLocked ethRequested : Nat)
  deriving DecidableEq, Repr

inductive OracleAction where
  | oracleReportReward (rewardEth newEndBlock : Nat)
  | oracleReportSlash (slashEth newEndBlock : Nat)
  | receiveReturnsFromLiquidityBuffer (ethAmount : Nat)
  | allocateToUnstakeManager (ethAmount : Nat)
  deriving DecidableEq, Repr

def stepUser (s : MethWorld) (act : UserAction) : RuntimeResult MethWorld :=
  match act with
  | .stake caller ethAmount minMethAmount => -- `Staking.sol:319-346`, `METH.sol:67-73`
      if s.paused then .error .Paused
      else if ethAmount == 0 then .error (.Revert "MinimumStakeBoundNotSatisfied")
      else if s.totalMethSupply > 0 && s.totalControlledEth == 0 then .error (.Revert "DIV_BY_ZERO")
      else
        let mOut := ethToMETH s ethAmount
        if mOut < minMethAmount then .error (.Revert "StakeBelowMinimumMETHAmount")
        else
          .ok { s with totalControlledEth := s.totalControlledEth + ethAmount,
                       unallocatedEth     := s.unallocatedEth + ethAmount,
                       totalMethSupply    := s.totalMethSupply + mOut,
                       userMeth           := updMeth s.userMeth caller (s.userMeth caller + mOut) }
  | .transfer sender recipient methAmount => -- `METH.sol:124-126`
      if methAmount > s.userMeth sender then .error .InsufficientBalance
      else
        let afterSub := updMeth s.userMeth sender (s.userMeth sender - methAmount)
        .ok { s with userMeth := updMeth afterSub recipient (afterSub recipient + methAmount) }
  | .unstakeRequest caller methAmount minEthAmount => -- `Staking.sol:378-399`, `UnstakeRequestsManager.sol:157-179`
      if s.paused then .error .Paused
      else if methAmount == 0 then .error (.Revert "MinimumUnstakeBoundNotSatisfied")
      else if methAmount > s.userMeth caller then .error .InsufficientBalance
      else
        let ethOut := mETHToETH s methAmount
        if ethOut < minEthAmount then .error (.Revert "UnstakeBelowMinimumETHAmount")
        else
          .ok { s with pendingUnstakeEth := s.pendingUnstakeEth + ethOut,
                       lockedUnstakeMeth := s.lockedUnstakeMeth + methAmount,
                       pendingReqBlock   := s.currentBlock,
                       userMeth          := updMeth s.userMeth caller (s.userMeth caller - methAmount) }
  | .claimUnstake methLocked ethRequested => -- `Staking.sol:403-409`, `UnstakeRequestsManager.sol:184-221, 383-385`
      if s.paused then .error .Paused
      else if s.pendingReqBlock + s.blocksToFinalize > s.oracleUpdateBlock then .error (.Revert "NotFinalized")
      else if ethRequested > s.allocatedForClaims then .error (.Revert "NotEnoughFunds")
      else if methLocked > s.lockedUnstakeMeth then .error .InsufficientBalance
      else if ethRequested > s.pendingUnstakeEth then .error .InsufficientBalance
      else if ethRequested > s.totalControlledEth then .error .InsufficientBalance
      else
        .ok { s with totalControlledEth := s.totalControlledEth - ethRequested,
                     totalMethSupply    := s.totalMethSupply - methLocked,
                     pendingUnstakeEth  := s.pendingUnstakeEth - ethRequested,
                     lockedUnstakeMeth  := s.lockedUnstakeMeth - methLocked,
                     allocatedForClaims := s.allocatedForClaims - ethRequested }

def stepOracle (s : MethWorld) (act : OracleAction) : RuntimeResult MethWorld :=
  match act with
  | .oracleReportReward rewardEth newEndBlock => -- `Staking.sol:606`
      .ok { s with totalControlledEth := s.totalControlledEth + rewardEth,
                   oracleUpdateBlock  := max s.oracleUpdateBlock newEndBlock }
  | .oracleReportSlash slashEth newEndBlock => -- `Staking.sol:606`
      if slashEth > s.totalControlledEth then .error (.Revert "SLASH_UNDERFLOW")
      else .ok { s with totalControlledEth := s.totalControlledEth - slashEth,
                        oracleUpdateBlock  := max s.oracleUpdateBlock newEndBlock }
  | .receiveReturnsFromLiquidityBuffer ethAmount => -- `Staking.sol:641-644`
      .ok { s with totalControlledEth := s.totalControlledEth + ethAmount,
                   unallocatedEth     := s.unallocatedEth + ethAmount }
  | .allocateToUnstakeManager ethAmount => -- `Staking.sol:431-453`, `UnstakeRequestsManager.sol:291-293`
      if s.paused then .error .Paused
      else if ethAmount > s.unallocatedEth then .error (.Revert "NotEnoughUnallocatedETH")
      else .ok { s with unallocatedEth     := s.unallocatedEth - ethAmount,
                        allocatedForClaims := s.allocatedForClaims + ethAmount }

/-! ### Global Invariant & Wrapper-Free Composition -/

def MethGlobalInv (s : MethWorld) : Prop :=
  sumUserMeth s + s.lockedUnstakeMeth = s.totalMethSupply ∧
  s.exchangeAdjBps ≤ MAX_EXCHANGE_ADJ

def methSystem (init : MethWorld → Prop) : EvmSystem MethWorld (Action2 UserAction OracleAction) :=
  compose2 init stepUser stepOracle

private theorem sum_upd_add (f : MethAccount → Nat) (a : MethAccount) (d : Nat) :
    (updMeth f a (f a + d) .alice + updMeth f a (f a + d) .bob +
     updMeth f a (f a + d) .attacker + updMeth f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by
  cases a <;> simp [updMeth] <;> omega

private theorem sum_upd_sub (f : MethAccount → Nat) (a : MethAccount) (d : Nat) (h : d ≤ f a) :
    (updMeth f a (f a - d) .alice + updMeth f a (f a - d) .bob +
     updMeth f a (f a - d) .attacker + updMeth f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by
  cases a <;> simp [updMeth] <;> omega

theorem stepUser_preserves_inv (s : MethWorld) (act : UserAction) (s' : MethWorld)
    (hInv : MethGlobalInv s) (hStep : stepUser s act = .ok s') : MethGlobalInv s' := by
  rcases hInv with ⟨hSup, hAdj⟩
  cases act with
  | stake caller ethAmount minMethAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨?_, hAdj⟩
      simp only [sumUserMeth] at hSup ⊢
      have := sum_upd_add s.userMeth caller (ethToMETH s ethAmount); omega
  | transfer sender recipient methAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨?_, hAdj⟩
      simp only [sumUserMeth] at hSup ⊢
      have hSub := sum_upd_sub s.userMeth sender methAmount (Nat.le_of_not_lt hBal)
      have hAdd := sum_upd_add (updMeth s.userMeth sender (s.userMeth sender - methAmount)) recipient methAmount
      omega
  | unstakeRequest caller methAmount minEthAmount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨?_, hAdj⟩
      simp only [sumUserMeth] at hSup ⊢
      have := sum_upd_sub s.userMeth caller methAmount (Nat.le_of_not_lt hBal); omega
  | claimUnstake methLocked ethRequested =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLock, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨?_, hAdj⟩
      have hLe : methLocked ≤ s.lockedUnstakeMeth := Nat.le_of_not_lt hLock
      simp only [sumUserMeth] at hSup ⊢; omega

theorem stepOracle_preserves_inv (s : MethWorld) (act : OracleAction) (s' : MethWorld)
    (hInv : MethGlobalInv s) (hStep : stepOracle s act = .ok s') : MethGlobalInv s' := by
  rcases hInv with ⟨hSup, hAdj⟩
  cases act with
  | oracleReportReward _ _ => simp only [stepOracle] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hAdj⟩
  | oracleReportSlash _ _ =>
      simp only [stepOracle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, hAdj⟩
  | receiveReturnsFromLiquidityBuffer _ =>
      simp only [stepOracle] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hAdj⟩
  | allocateToUnstakeManager _ =>
      simp only [stepOracle] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSup, hAdj⟩

/-- **Theorem 1 (mETH Supply Conservation via Wrapper-Free `compose2_inductive_invariant`)**:
    Across arbitrary interleavings of `stepUser` and `stepOracle`, total mETH supply equals
    user balances plus mETH locked in `UnstakeRequestsManager` awaiting claim burn. -/
theorem meth_supply_conservation_inductive (init : MethWorld → Prop)
    (hInit : ∀ s, init s → MethGlobalInv s) :
    ∀ s, Reachable (methSystem init) s → MethGlobalInv s :=
  compose2_inductive_invariant init MethGlobalInv stepUser stepOracle
    hInit stepUser_preserves_inv stepOracle_preserves_inv

/-! ### Machine-Checked Counterexample Seam: Slashing Rate Drop + Unstake Queue Delay -/

def witnessMethState : MethWorld where
  totalControlledEth := 110 * ONE_ETH; totalMethSupply := 100 * ONE_ETH; unallocatedEth := 5 * ONE_ETH
  pendingUnstakeEth  := 0;             lockedUnstakeMeth := 0;           allocatedForClaims := 0
  oracleUpdateBlock  := 1000;          currentBlock := 1000;             blocksToFinalize := 256
  pendingReqBlock    := 0;             exchangeAdjBps := 0;              paused := false
  userMeth           := fun | .alice => 100 * ONE_ETH | _ => 0

theorem witnessMethState_valid : MethGlobalInv witnessMethState := ⟨by native_decide, by native_decide⟩

/-- **Theorem 2 (Counterexample Seam — Slashing Rate Drop + Unstake Queue Delay)**:
    (1) Negative oracle report (`oracleReportSlash`) drops `mETHToETH` (`1.1 → 1.0 ETH/mETH`)
        while leaving Alice's `userMeth` unchanged (`Staking.sol:593, 606`).
    (2) Immediate `claimUnstake` after `unstakeRequest` reverts with `"NotFinalized"` because
        `pendingReqBlock + blocksToFinalize > oracleUpdateBlock` (`UnstakeRequestsManager.sol:195-197, 384`). -/
theorem counterexample_meth_slashing_and_queue_seam :
    ∃ sSlash sReq,
      stepOracle witnessMethState (.oracleReportSlash (10 * ONE_ETH) 1001) = .ok sSlash ∧
      MethGlobalInv sSlash ∧
      sSlash.userMeth .alice = witnessMethState.userMeth .alice ∧
      mETHToETH sSlash ONE_ETH < mETHToETH witnessMethState ONE_ETH ∧
      stepUser sSlash (.unstakeRequest .alice (10 * ONE_ETH) 0) = .ok sReq ∧
      MethGlobalInv sReq ∧
      stepUser sReq (.claimUnstake (10 * ONE_ETH) (10 * ONE_ETH)) = .error (.Revert "NotFinalized") := by
  refine ⟨{ witnessMethState with totalControlledEth := 100 * ONE_ETH, oracleUpdateBlock := 1001 },
          { witnessMethState with
              totalControlledEth := 100 * ONE_ETH, oracleUpdateBlock := 1001,
              pendingUnstakeEth  := 10 * ONE_ETH,  lockedUnstakeMeth := 10 * ONE_ETH,
              pendingReqBlock    := 1000,
              userMeth           := updMeth witnessMethState.userMeth .alice (90 * ONE_ETH) },
          rfl, ⟨by native_decide, by native_decide⟩, rfl, by native_decide,
          by simp only [stepUser, witnessMethState, mETHToETH, ONE_ETH]; rfl,
          ⟨by native_decide, by native_decide⟩, rfl⟩

end Evm.Protocols.MethProtocol
