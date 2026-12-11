/-
  Evm/Protocols/EigenLayer/Global.lean — Formal Verification of EigenLayer / EigenCloud

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next20/eigenlayer/src/contracts/`):
    - `core/StrategyManager.sol`   (lines 80-86, 115-140, 270-366)
    - `core/DelegationManager.sol` (lines 124-142, 176-210, 279-319, 454-619, 940-961)
    - `core/AllocationManager.sol` (lines 61, 410-499, 652, 719)
    - `strategies/StrategyBase.sol`(lines 19-20, 38-46, 98-166)
    - `libraries/SlashingLib.sol`  (lines 12, 44-88, 154-189)

  Composes raw restaking/withdrawal actions (`stepStake`) and AVS slashing/block actions
  (`stepSlash`) via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.EigenLayer

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive EigenAccount where | alice | bob | attacker | lrtVault deriving DecidableEq, Repr, Inhabited

def EigenAccount.toAddr : EigenAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .lrtVault => addr 0x35FA

def WAD            : Nat := 10 ^ 18   -- `SlashingLib.sol:12`
def SHARES_OFFSET  : Nat := 1000      -- `StrategyBase.sol:38`
def BALANCE_OFFSET : Nat := 1000      -- `StrategyBase.sol:42`

/-- Global EigenLayer state (`StrategyManager` + `StrategyBase` + `DelegationManager` + `AllocationManager`). -/
structure EigenWorld where
  actualTokenBal        : Nat
  totalShares           : Nat
  depositShares         : EigenAccount → Nat
  queuedScaledShares    : EigenAccount → Nat
  queuedStartBlock      : EigenAccount → Nat
  hasQueuedWithdrawal   : EigenAccount → Bool
  delegated             : EigenAccount → Bool
  operatorMagnitude     : Nat   -- `AllocationManager.sol:450-454` (WAD-scaled maxMagnitude)
  slashingFactor        : Nat   -- `DelegationManager.sol:185, 556, 949` (1e18 = unslashed)
  withdrawalDelayBlocks : Nat   -- `DelegationManagerStorage.sol:51` (`MIN_WITHDRAWAL_DELAY_BLOCKS`)
  blockNumber           : Nat
  strategyToken         : TokenSpec
  paused                : Bool

def updNat (f : EigenAccount → Nat) (a : EigenAccount) (v : Nat) : EigenAccount → Nat := fun x => if x == a then v else f x
def updBool (f : EigenAccount → Bool) (a : EigenAccount) (v : Bool) : EigenAccount → Bool := fun x => if x == a then v else f x
def sumAccts (f : EigenAccount → Nat) : Nat := f .alice + f .bob + f .attacker + f .lrtVault

/-! ### Verbatim EigenLayer Math (`StrategyBase.sol:111-155`, `SlashingLib.sol:44-88, 154-163`) -/
def mulWadRoundUp (x y : Nat) : Nat := (x * y + (WAD - 1)) / WAD
def withdrawableShares (s : EigenWorld) (a : EigenAccount) : Nat := (s.depositShares a * s.slashingFactor) / WAD
def scaleForCompleteWithdrawal (scaledShares slashingFactor : Nat) : Nat := (scaledShares * slashingFactor) / WAD
def depositNewShares (s : EigenWorld) (amount : Nat) : Nat := (amount * (s.totalShares + SHARES_OFFSET)) / (s.actualTokenBal + BALANCE_OFFSET)
def withdrawAmountOut (s : EigenWorld) (sharesToWithdraw : Nat) : Nat := ((s.actualTokenBal + BALANCE_OFFSET) * sharesToWithdraw) / (s.totalShares + SHARES_OFFSET)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive StakeAction where
  | depositIntoStrategy (staker : EigenAccount) (amount : Nat)
  | delegateTo (staker : EigenAccount)
  | queueWithdrawal (staker : EigenAccount) (shares : Nat)
  | completeQueuedWithdrawal (staker : EigenAccount)
  deriving DecidableEq, Repr

inductive SlashAction where
  | slashOperator (wadToSlash : Nat) | advanceBlocks (delta : Nat)
  deriving DecidableEq, Repr

def stepStake (s : EigenWorld) (act : StakeAction) : RuntimeResult EigenWorld :=
  match act with
  | .depositIntoStrategy staker amount => -- `StrategyManager.sol:80-86, 304-328`, `StrategyBase.sol:98-128`
      if s.paused then .error .Paused else if amount == 0 then .error (.Revert "ZERO_DEPOSIT")
      else
        let newShares := depositNewShares s amount
        if newShares == 0 then .error (.Revert "NewSharesZero")
        else .ok { s with
          actualTokenBal := s.actualTokenBal + deliveredAmount s.strategyToken amount
          totalShares    := s.totalShares + newShares
          depositShares  := updNat s.depositShares staker (s.depositShares staker + newShares) }
  | .delegateTo staker => -- `DelegationManager.sol:124-142`
      if s.paused then .error .Paused else if s.delegated staker then .error (.Revert "ActivelyDelegated")
      else .ok { s with delegated := updBool s.delegated staker true }
  | .queueWithdrawal staker shares => -- `DelegationManager.sol:176-201, 454-528`, `StrategyManager.sol:337-366`
      if s.paused then .error .Paused else if shares == 0 then .error (.Revert "SharesAmountZero")
      else if shares > s.depositShares staker then .error (.Revert "SharesAmountTooHigh")
      else if s.hasQueuedWithdrawal staker then .error (.Revert "WithdrawalAlreadyQueued")
      else .ok { s with
        depositShares       := updNat s.depositShares staker (s.depositShares staker - shares)
        queuedScaledShares  := updNat s.queuedScaledShares staker shares
        queuedStartBlock    := updNat s.queuedStartBlock staker s.blockNumber
        hasQueuedWithdrawal := updBool s.hasQueuedWithdrawal staker true }
  | .completeQueuedWithdrawal staker => -- `DelegationManager.sol:204-210, 537-619`, `StrategyBase.sol:137-166`
      if s.paused then .error .Paused else if !s.hasQueuedWithdrawal staker then .error (.Revert "WithdrawalNotQueued")
      else if s.blockNumber ≤ s.queuedStartBlock staker + s.withdrawalDelayBlocks then .error (.Revert "WithdrawalDelayNotElapsed")
      else
        let sharesToWithdraw := scaleForCompleteWithdrawal (s.queuedScaledShares staker) s.slashingFactor
        if sharesToWithdraw > s.totalShares then .error (.Revert "WithdrawalAmountExceedsTotalDeposits")
        else .ok { s with
          actualTokenBal      := s.actualTokenBal - withdrawAmountOut s sharesToWithdraw
          totalShares         := s.totalShares - sharesToWithdraw
          queuedScaledShares  := updNat s.queuedScaledShares staker 0
          hasQueuedWithdrawal := updBool s.hasQueuedWithdrawal staker false }

def stepSlash (s : EigenWorld) (act : SlashAction) : RuntimeResult EigenWorld :=
  match act with
  | .slashOperator wadToSlash => -- `AllocationManager.sol:61, 410-499`, `DelegationManager.sol:279-319`
      if wadToSlash == 0 || wadToSlash > WAD then .error (.Revert "InvalidWadToSlash")
      else if s.operatorMagnitude == 0 then .error (.Revert "ZeroMagnitude")
      else
        let newMag := s.operatorMagnitude - min (mulWadRoundUp s.operatorMagnitude wadToSlash) s.operatorMagnitude
        .ok { s with operatorMagnitude := newMag, slashingFactor := newMag }
  | .advanceBlocks delta => .ok { s with blockNumber := s.blockNumber + delta }

/-! ### Global Invariant & Wrapper-Free Composition -/
def EigenGlobalInv (s : EigenWorld) : Prop :=
  isSafeErc20 s.strategyToken ∧ s.actualTokenBal ≥ s.totalShares ∧
  sumAccts s.depositShares + sumAccts s.queuedScaledShares ≤ s.totalShares ∧
  s.slashingFactor = s.operatorMagnitude ∧ s.operatorMagnitude ≤ WAD

def eigenSystem (init : EigenWorld → Prop) : EvmSystem EigenWorld (Action2 StakeAction SlashAction) :=
  compose2 init stepStake stepSlash

/-! ### Pure Lean 4 Arithmetic & Conservation Lemmas -/

private theorem sum_upd_add (f : EigenAccount → Nat) (a : EigenAccount) (d : Nat) :
    sumAccts (updNat f a (f a + d)) = sumAccts f + d := by cases a <;> simp [sumAccts, updNat] <;> omega

private theorem sum_upd_sub (f : EigenAccount → Nat) (a : EigenAccount) (d : Nat) (h : d ≤ f a) :
    sumAccts (updNat f a (f a - d)) + d = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega

private theorem sum_upd_zero (f : EigenAccount → Nat) (a : EigenAccount) :
    sumAccts (updNat f a 0) + f a = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega

private theorem depositNewShares_le (B T amt : Nat) (hBT : T ≤ B) :
    (amt * (T + SHARES_OFFSET)) / (B + BALANCE_OFFSET) ≤ amt := by
  have h1 : amt * (T + SHARES_OFFSET) ≤ amt * (B + BALANCE_OFFSET) :=
    Nat.mul_le_mul_left amt (by unfold SHARES_OFFSET BALANCE_OFFSET; omega)
  have h2 := Nat.div_le_div_right (c := B + BALANCE_OFFSET) h1
  rwa [Nat.mul_div_cancel amt (by unfold BALANCE_OFFSET; omega)] at h2

private theorem scaleForCompleteWithdrawal_le (scaled sf : Nat) (hsf : sf ≤ WAD) :
    scaleForCompleteWithdrawal scaled sf ≤ scaled := by
  unfold scaleForCompleteWithdrawal
  have h1 : scaled * sf ≤ scaled * WAD := Nat.mul_le_mul_left scaled hsf
  have h2 := Nat.div_le_div_right (c := WAD) h1
  rwa [Nat.mul_div_cancel scaled (by decide)] at h2

private theorem withdrawAmountOut_preserves_backing (B T w : Nat) (hBT : T ≤ B) (hw : w ≤ T) :
    let out := ((B + BALANCE_OFFSET) * w) / (T + SHARES_OFFSET)
    out ≤ B ∧ B - out ≥ T - w := by
  intro out
  have hOff : BALANCE_OFFSET = SHARES_OFFSET := rfl
  have hBw : (B - T) * w ≤ (B - T) * T := Nat.mul_le_mul_left (B - T) hw
  have hL : (B + BALANCE_OFFSET) * w = (B - T) * w + T * w + SHARES_OFFSET * w := by
    rw [hOff]; have hB : B + SHARES_OFFSET = (B - T) + T + SHARES_OFFSET := by omega
    rw [hB, Nat.add_mul, Nat.add_mul]
  have hR : (T + SHARES_OFFSET) * (B - (T - w)) =
      (B - T) * T + (B - T) * SHARES_OFFSET + T * w + SHARES_OFFSET * w := by
    have hK : B - (T - w) = (B - T) + w := by omega
    rw [hK, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm T (B - T), Nat.mul_comm SHARES_OFFSET (B - T)]
    omega
  have hLe : out ≤ B - (T - w) := Nat.div_le_of_le_mul (by omega)
  omega

theorem stepStake_preserves_inv (s : EigenWorld) (act : StakeAction) (s' : EigenWorld)
    (hInv : EigenGlobalInv s) (hStep : stepStake s act = .ok s') : EigenGlobalInv s' := by
  rcases hInv with ⟨hSafe, hBack, hSum, hSfEq, hMag⟩
  cases act with
  | depositIntoStrategy staker amount =>
      simp only [stepStake] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hDel := safeErc20_exact_delivery s.strategyToken amount hSafe
      have hShLe : depositNewShares s amount ≤ amount := depositNewShares_le s.actualTokenBal s.totalShares amount hBack
      have hAdd := sum_upd_add s.depositShares staker (depositNewShares s amount)
      simp only [EigenGlobalInv] at *; exact ⟨hSafe, by omega, by omega, hSfEq, hMag⟩
  | delegateTo staker =>
      simp only [stepStake] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSafe, hBack, hSum, hSfEq, hMag⟩
  | queueWithdrawal staker shares =>
      simp only [stepStake] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.depositShares staker shares (by omega)
      have hUpdQ : sumAccts (updNat s.queuedScaledShares staker shares) ≤ sumAccts s.queuedScaledShares + shares := by
        cases staker <;> simp [sumAccts, updNat] <;> omega
      simp only [EigenGlobalInv] at *; exact ⟨hSafe, hBack, by omega, hSfEq, hMag⟩
  | completeQueuedWithdrawal staker =>
      simp only [stepStake] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hWLe, hStep⟩
      injection hStep with hEq; subst hEq
      have hOut := withdrawAmountOut_preserves_backing s.actualTokenBal s.totalShares
        (scaleForCompleteWithdrawal (s.queuedScaledShares staker) s.slashingFactor) hBack (by omega)
      have hScLe := scaleForCompleteWithdrawal_le (s.queuedScaledShares staker) s.slashingFactor (by omega)
      have hZero := sum_upd_zero s.queuedScaledShares staker
      simp only [EigenGlobalInv] at *; exact ⟨hSafe, hOut.2, by omega, hSfEq, hMag⟩

theorem stepSlash_preserves_inv (s : EigenWorld) (act : SlashAction) (s' : EigenWorld)
    (hInv : EigenGlobalInv s) (hStep : stepSlash s act = .ok s') : EigenGlobalInv s' := by
  rcases hInv with ⟨hSafe, hBack, hSum, hSfEq, hMag⟩
  cases act with
  | slashOperator wadToSlash =>
      simp only [stepSlash] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [EigenGlobalInv] at *
      exact ⟨hSafe, hBack, hSum, trivial, by omega⟩
  | advanceBlocks delta =>
      simp only [stepSlash] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSafe, hBack, hSum, hSfEq, hMag⟩

/-- **Inductive Strategy Share & Backing Conservation Theorem**:
    Under `isSafeErc20 strategyToken`, `actualTokenBal ≥ totalShares` and share-sum conservation
    hold inductively across all arbitrary interleavings of `stepStake` and `stepSlash`. -/
theorem eigen_strategy_solvency_inductive (init : EigenWorld → Prop)
    (hInit : ∀ s, init s → EigenGlobalInv s) :
    ∀ s, Reachable (eigenSystem init) s → EigenGlobalInv s :=
  compose2_inductive_invariant init EigenGlobalInv stepStake stepSlash
    hInit stepStake_preserves_inv stepSlash_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real EigenLayer Seams) -/

def witnessEigenState : EigenWorld := {
  actualTokenBal        := 100 * WAD, totalShares := 100 * WAD
  depositShares         := fun a => if a == .lrtVault then 60 * WAD else if a == .alice then 40 * WAD else 0
  queuedScaledShares    := fun _ => 0, queuedStartBlock := fun _ => 0, hasQueuedWithdrawal := fun _ => false
  delegated             := fun a => a == .lrtVault || a == .alice
  operatorMagnitude     := WAD, slashingFactor := WAD
  withdrawalDelayBlocks := 50400, blockNumber := 20000000
  strategyToken         := Evm.Protocols.TokenRisk.specWstEth, paused := false }

theorem witnessEigenState_valid : EigenGlobalInv witnessEigenState :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, rfl, by decide⟩

/-- **Counterexample 1 — AVS Slashing Share-Value Reduction (Law II/III Seam)**
    (`AllocationManager.sol:449-495`, `DelegationManager.sol:580-583`, `SlashingLib.sol:83-88`):
    A 20% AVS slash (`wadToSlash = 2e17`) reduces `slashingFactor` (`1e18 → 8e17`), strictly
    reducing `lrtVault`'s `withdrawableShares` (`48e18 < 60e18`) and underlying payout on
    `completeQueuedWithdrawal` — cascading into downstream LRTs (`ether.fi`) and lending markets. -/
theorem counterexample_avs_slashing_reduces_withdrawable :
    ∃ s', stepSlash witnessEigenState (.slashOperator (2 * 10 ^ 17)) = .ok s' ∧
      EigenGlobalInv s' ∧ s'.slashingFactor = 8 * 10 ^ 17 ∧
      withdrawableShares s' .lrtVault < withdrawableShares witnessEigenState .lrtVault ∧
      withdrawAmountOut s' (scaleForCompleteWithdrawal (60 * WAD) s'.slashingFactor) <
      withdrawAmountOut witnessEigenState (scaleForCompleteWithdrawal (60 * WAD) witnessEigenState.slashingFactor) :=
  ⟨{ witnessEigenState with operatorMagnitude := 8 * 10 ^ 17, slashingFactor := 8 * 10 ^ 17 },
   rfl, ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, rfl, by decide⟩, rfl, by decide, by decide⟩

/-- **Counterexample 2 — Withdrawal Delay Liveness Seam (`DelegationManager.sol:551-552`)**:
    Queued withdrawal at `startBlock = 20000000` with `withdrawalDelayBlocks = 50400` reverts
    with `"WithdrawalDelayNotElapsed"` at `blockNumber = 20050400` (`≤ startBlock + delay`). -/
theorem counterexample_withdrawal_delay_liveness :
    ∃ s1 s2,
      stepStake witnessEigenState (.queueWithdrawal .alice (10 * WAD)) = .ok s1 ∧
      stepSlash s1 (.advanceBlocks 50400) = .ok s2 ∧
      stepStake s2 (.completeQueuedWithdrawal .alice) = .error (.Revert "WithdrawalDelayNotElapsed") := by
  let s1 : EigenWorld := { witnessEigenState with
    depositShares       := updNat witnessEigenState.depositShares .alice (witnessEigenState.depositShares .alice - 10 * WAD)
    queuedScaledShares  := updNat witnessEigenState.queuedScaledShares .alice (10 * WAD)
    queuedStartBlock    := updNat witnessEigenState.queuedStartBlock .alice witnessEigenState.blockNumber
    hasQueuedWithdrawal := updBool witnessEigenState.hasQueuedWithdrawal .alice true }
  let s2 : EigenWorld := { s1 with blockNumber := s1.blockNumber + 50400 }
  refine ⟨s1, s2, ?_, rfl, ?_⟩
  · have hNe : (10 * WAD == 0) = false := by decide
    have hAL : (EigenAccount.alice == EigenAccount.lrtVault) = false := rfl
    have hGt : ¬(10 * WAD > 40 * WAD) := by decide
    simp only [stepStake, witnessEigenState, s1, hNe, hAL, hGt, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  · simp only [stepStake, s2, s1, witnessEigenState, updBool, updNat, beq_self_eq_true, ↓reduceIte,
               Bool.false_eq_true, Bool.not_true, Nat.le_refl]

end Evm.Protocols.EigenLayer
