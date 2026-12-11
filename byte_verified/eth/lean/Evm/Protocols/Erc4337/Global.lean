/-
  Evm/Protocols/Erc4337/Global.lean — Formal Verification of ERC-4337 Account Abstraction (`EntryPoint` v0.9 + `StakeManager`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/erc4337/contracts/core/`):
    `EntryPoint.sol`: `handleOps` (78-96), `_compensate` (213-218), `_executeUserOp` (227-301), `innerHandleOp` (403-451),
      `_getRequiredPrefund` (486-498), `_validateAccountPrepayment` (566-596), `_validatePaymasterPrepayment` (651-670),
      `_validatePrepayment` (802-863), `_postExecution` (876-940), `_getUnusedGasPenalty` (1003-1012).
    `StakeManager.sol`: `depositTo` (80-83), `addStake` (86-104), `unlockStake` (107-115), `withdrawStake` (118-133), `withdrawTo` (136-147).
    `NonceManager.sol`: `_validateAndUpdateNonce` (33-38).
  Composes raw subsystems (`stepStakeDeposit` + `stepHandleOp`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Erc4337
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def UNUSED_GAS_PENALTY_PERCENT : Nat := 10            -- `EntryPoint.sol:49`
def PENALTY_GAS_THRESHOLD      : Nat := 40_000        -- `EntryPoint.sol:51`
def MAX_STAKE_U112             : Nat := (2 ^ 112) - 1 -- `StakeManager.sol:95`

/-- Global ERC-4337 EntryPoint + StakeManager + NonceManager state. -/
structure EntryPointWorld where
  entryPointEth    : Nat  -- `address(this).balance` backing all deposits and stakes
  accountDeposit   : Nat  -- `deposits[sender].deposit` (`StakeManager.sol:16`)
  paymasterDeposit : Nat  -- `deposits[paymaster].deposit` (`StakeManager.sol:16`)
  paymasterStake   : Nat  -- `deposits[paymaster].stake` (`StakeManager.sol:16, 93-99`)
  paymasterStaked  : Bool -- `deposits[paymaster].staked` (`StakeManager.sol:98, 113`)
  unstakeDelaySec  : Nat  -- `deposits[paymaster].unstakeDelaySec` (`StakeManager.sol:100, 127`)
  withdrawTime     : Nat  -- `deposits[paymaster].withdrawTime` (`StakeManager.sol:112, 128`)
  accountNonce     : Nat  -- `nonceSequenceNumber[sender][0]` (`NonceManager.sol:14, 37`)
  beneficiaryBal   : Nat  -- ETH balance accumulated by bundler `beneficiary` (`EntryPoint.sol:213-218`)
  deriving DecidableEq, Repr

/-- Verbatim `_getUnusedGasPenalty` (`EntryPoint.sol:1003-1012`) & `_getRequiredPrefund` (`EntryPoint.sol:486-498`). -/
def unusedGasPenalty (gasUsed gasLimit : Nat) : Nat :=
  if gasLimit <= gasUsed + PENALTY_GAS_THRESHOLD then 0
  else ((gasLimit - gasUsed) * UNUSED_GAS_PENALTY_PERCENT) / 100

def requiredPrefund (verifGas callGas pmVerifGas pmPostOpGas preVerifGas maxFeePerGas : Nat) : Nat :=
  (verifGas + callGas + pmVerifGas + pmPostOpGas + preVerifGas) * maxFeePerGas

inductive StakeDepositAction where
  | depositToAccount    (amount : Nat)
  | depositToPaymaster  (amount : Nat)
  | addStake            (amount unstakeDelaySec : Nat)
  | unlockStake         (blockTimestamp : Nat)
  | withdrawStake       (blockTimestamp : Nat)
  | withdrawAccountTo   (withdrawAmount : Nat)
  | withdrawPaymasterTo (withdrawAmount : Nat)
  deriving DecidableEq, Repr

inductive HandleOpAction where
  | handleSelfFundedOp (opNonce prefund actualGasCost : Nat)
  | handlePaymasterOp  (opNonce prefund baseGas execGasUsed callGasLimit
                        postOpGasUsed postOpGasLimit gasPrice : Nat) (postOpReverted : Bool)
  deriving DecidableEq, Repr

/-- Raw `StakeManager` deposit/stake subsystem (`StakeManager.sol:80-147`). -/
def stepStakeDeposit (s : EntryPointWorld) (act : StakeDepositAction) : RuntimeResult EntryPointWorld :=
  match act with
  | .depositToAccount amount => -- `StakeManager.sol:80-83`
      .ok { s with entryPointEth := s.entryPointEth + amount, accountDeposit := s.accountDeposit + amount }
  | .depositToPaymaster amount => -- `StakeManager.sol:80-83`
      .ok { s with entryPointEth := s.entryPointEth + amount, paymasterDeposit := s.paymasterDeposit + amount }
  | .addStake amount delay => -- `StakeManager.sol:86-104`
      if delay == 0 then .error (.Revert "InvalidUnstakeDelay")
      else if delay < s.unstakeDelaySec then .error (.Revert "InvalidUnstakeDelay")
      else
        let newStake := s.paymasterStake + amount
        if newStake == 0 then .error (.Revert "InvalidStake")
        else if newStake > MAX_STAKE_U112 then .error (.Revert "InvalidStake")
        else .ok { s with entryPointEth := s.entryPointEth + amount, paymasterStake := newStake
                          paymasterStaked := true, unstakeDelaySec := delay, withdrawTime := 0 }
  | .unlockStake blockTimestamp => -- `StakeManager.sol:107-115`
      if s.unstakeDelaySec == 0 then .error (.Revert "NotStaked")
      else if !s.paymasterStaked then .error (.Revert "NotStaked")
      else .ok { s with withdrawTime := blockTimestamp + s.unstakeDelaySec, paymasterStaked := false }
  | .withdrawStake blockTimestamp => -- `StakeManager.sol:118-133`
      if s.paymasterStake == 0 then .error (.Revert "NotStaked")
      else if s.withdrawTime == 0 then .error (.Revert "StakeNotUnlocked")
      else if s.withdrawTime > blockTimestamp then .error (.Revert "WithdrawalNotDue")
      else .ok { s with entryPointEth := s.entryPointEth - s.paymasterStake, paymasterStake := 0
                        unstakeDelaySec := 0, withdrawTime := 0 }
  | .withdrawAccountTo amt => -- `StakeManager.sol:136-147`
      if amt > s.accountDeposit then .error (.Revert "InsufficientDeposit")
      else .ok { s with entryPointEth := s.entryPointEth - amt, accountDeposit := s.accountDeposit - amt }
  | .withdrawPaymasterTo amt => -- `StakeManager.sol:136-147`
      if amt > s.paymasterDeposit then .error (.Revert "InsufficientDeposit")
      else .ok { s with entryPointEth := s.entryPointEth - amt, paymasterDeposit := s.paymasterDeposit - amt }

/-- Raw `EntryPoint.handleOps` single-UserOp execution & compensation subsystem
    (`EntryPoint.sol:78-96, 213-301, 403-451, 566-596, 651-670, 802-940`, `NonceManager.sol:33-38`). -/
def stepHandleOp (s : EntryPointWorld) (act : HandleOpAction) : RuntimeResult EntryPointWorld :=
  match act with
  | .handleSelfFundedOp opNonce prefund actualGasCost =>
      if s.accountDeposit < prefund then .error (.Revert "AA21 didn't pay prefund")
      else if opNonce != s.accountNonce then .error (.Revert "AA25 invalid account nonce")
      else
        let collected := min prefund actualGasCost
        let refund    := prefund - collected
        .ok { s with entryPointEth := s.entryPointEth - collected
                     accountDeposit := (s.accountDeposit - prefund) + refund
                     accountNonce := s.accountNonce + 1, beneficiaryBal := s.beneficiaryBal + collected }
  | .handlePaymasterOp opNonce prefund baseGas execGasUsed callGasLimit
                       postOpGasUsed postOpGasLimit gasPrice postOpReverted =>
      if opNonce != s.accountNonce then .error (.Revert "AA25 invalid account nonce")
      else if s.paymasterDeposit < prefund then .error (.Revert "AA31 paymaster deposit too low")
      else
        let execPenalty := unusedGasPenalty execGasUsed callGasLimit -- `EntryPoint.sol:893`
        -- `EntryPoint.sol:903-916`: on `postOpReverted`, `postOpGasUsed = 0` → max 10% penalty on `postOpGasLimit`
        let postOpPenalty :=
          if postOpReverted then unusedGasPenalty 0 postOpGasLimit
          else unusedGasPenalty postOpGasUsed postOpGasLimit
        let rawCost   := (baseGas + execPenalty + postOpPenalty) * gasPrice
        -- `EntryPoint.sol:275-281, 922-938`: if `prefund < rawCost`, entire `prefund` is confiscated (`refund = 0`)
        let collected := min prefund rawCost
        let refund    := prefund - collected
        .ok { s with entryPointEth := s.entryPointEth - collected
                     paymasterDeposit := (s.paymasterDeposit - prefund) + refund
                     accountNonce := s.accountNonce + 1, beneficiaryBal := s.beneficiaryBal + collected }

/-- **ERC-4337 Global Accounting Solvency Invariant**:
    EntryPoint's native ETH covers all account deposits, paymaster deposits, and locked stakes;
    an actively staked paymaster always has positive `unstakeDelaySec` and `withdrawTime = 0`
    (`StakeManager.sol:98-101, 111-113, 122`). -/
def Erc4337GlobalInv (s : EntryPointWorld) : Prop :=
  s.entryPointEth ≥ s.accountDeposit + s.paymasterDeposit + s.paymasterStake ∧
  (s.paymasterStaked = true → 0 < s.unstakeDelaySec ∧ s.withdrawTime = 0)

/-- Wrapper-free composed ERC-4337 EntryPoint system (`stepStakeDeposit` + `stepHandleOp`). -/
def erc4337System (init : EntryPointWorld → Prop) :
    EvmSystem EntryPointWorld (Action2 StakeDepositAction HandleOpAction) :=
  compose2 init stepStakeDeposit stepHandleOp

theorem stepStakeDeposit_preserves_inv (s : EntryPointWorld) (act : StakeDepositAction) (s' : EntryPointWorld)
    (hInv : Erc4337GlobalInv s) (hStep : stepStakeDeposit s act = .ok s') : Erc4337GlobalInv s' := by
  rcases hInv with ⟨hSolv, hStakeInv⟩
  cases act with
  | depositToAccount amt =>
      simp only [stepStakeDeposit] at hStep; injection hStep with hEq; subst hEq
      exact ⟨by dsimp; omega, hStakeInv⟩
  | depositToPaymaster amt =>
      simp only [stepStakeDeposit] at hStep; injection hStep with hEq; subst hEq
      exact ⟨by dsimp; omega, hStakeInv⟩
  | addStake amt delay =>
      simp only [stepStakeDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨hD0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨by dsimp; omega, fun _ => ⟨by dsimp; simp at hD0; omega, rfl⟩⟩
  | unlockStake ts =>
      simp only [stepStakeDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, fun h => by simp at h⟩
  | withdrawStake ts =>
      simp only [stepStakeDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hWt0, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨by dsimp; omega, fun hSt => ?_⟩
      have ⟨_, hW⟩ := hStakeInv hSt; simp [hW] at hWt0
  | withdrawAccountTo amt =>
      simp only [stepStakeDeposit] at hStep; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hStakeInv⟩
  | withdrawPaymasterTo amt =>
      simp only [stepStakeDeposit] at hStep; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hStakeInv⟩

theorem stepHandleOp_preserves_inv (s : EntryPointWorld) (act : HandleOpAction) (s' : EntryPointWorld)
    (hInv : Erc4337GlobalInv s) (hStep : stepHandleOp s act = .ok s') : Erc4337GlobalInv s' := by
  rcases hInv with ⟨hSolv, hStakeInv⟩
  cases act with
  | handleSelfFundedOp n p g =>
      simp only [stepHandleOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨hDep, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hStakeInv⟩
  | handlePaymasterOp n p b eg cg pg pl gp pr =>
      simp only [stepHandleOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDep, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨by dsimp; omega, hStakeInv⟩

/-- **Inductive Deposit/Stake Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem erc4337_solvency_inductive (init : EntryPointWorld → Prop)
    (hInit : ∀ s, init s → Erc4337GlobalInv s) :
    ∀ s, Reachable (erc4337System init) s → Erc4337GlobalInv s :=
  compose2_inductive_invariant init Erc4337GlobalInv stepStakeDeposit stepHandleOp
    hInit stepStakeDeposit_preserves_inv stepHandleOp_preserves_inv

/-- **Nonce Replay Protection Theorem** (`EntryPoint.sol:840-843`, `NonceManager.sol:33-38`):
    Every validated UserOp increments `accountNonce` by 1, and replaying the same `opNonce`
    immediately reverts with `"AA25 invalid account nonce"`. -/
theorem erc4337_handleOp_nonce_replay_protection (s s' : EntryPointWorld) (act : HandleOpAction)
    (hStep : stepHandleOp s act = .ok s') :
    s'.accountNonce = s.accountNonce + 1 ∧
    (match act with
     | .handleSelfFundedOp n p g =>
         s'.accountDeposit ≥ p → stepHandleOp s' (.handleSelfFundedOp n p g) = .error (.Revert "AA25 invalid account nonce")
     | .handlePaymasterOp n p b eg cg pg pl gp pr =>
         stepHandleOp s' (.handlePaymasterOp n p b eg cg pg pl gp pr) = .error (.Revert "AA25 invalid account nonce")) := by
  cases act with
  | handleSelfFundedOp n p g =>
      simp only [stepHandleOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hN, hStep⟩
      injection hStep with hEq; subst hEq; have hEqN : n = s.accountNonce := by simpa using hN
      refine ⟨rfl, fun hDep => ?_⟩; simp only [stepHandleOp, hEqN]
      have h1 : ¬ (s.accountDeposit - p + (p - min p g) < p) := by dsimp at hDep; omega
      have h2 : (s.accountNonce != s.accountNonce + 1) = true := by simp
      simp [h1, h2]
  | handlePaymasterOp n p b eg cg pg pl gp pr =>
      simp only [stepHandleOp] at hStep
      rcases ite_err_eq_ok hStep with ⟨hN, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hEqN : n = s.accountNonce := by simpa using hN
      refine ⟨rfl, ?_⟩; simp only [stepHandleOp, hEqN]
      have h2 : (s.accountNonce != s.accountNonce + 1) = true := by simp
      simp [h2]

def witnessEntryPointState : EntryPointWorld := {
  entryPointEth := 6_500_000, accountDeposit := 500_000, paymasterDeposit := 1_000_000,
  paymasterStake := 5_000_000, paymasterStaked := true, unstakeDelaySec := 86_400,
  withdrawTime := 0, accountNonce := 0, beneficiaryBal := 0 }

def witnessDrainedState : EntryPointWorld := {
  witnessEntryPointState with
  entryPointEth := 5_500_000, paymasterDeposit := 0, accountNonce := 1, beneficiaryBal := 1_000_000 }

theorem witnessEntryPointState_valid : Erc4337GlobalInv witnessEntryPointState :=
  ⟨by decide, fun _ => ⟨by decide, rfl⟩⟩

/-- **Real Seam / Counterexample Theorem (Paymaster `postOp` Revert / Gas-Griefing Deposit Drain)**
    (`EntryPoint.sol:275-299, 893-938, 1003-1012`):
    Malicious sender forces `paymaster.postOp` to revert (`postOpReverted = true`) with inflated unused
    `callGasLimit` / `paymasterPostOpGasLimit`. EntryPoint reverts `innerHandleOp` (preventing ERC-20
    reimbursement), charges max 10% unused-gas penalty on `postOpGasLimit` (`200_000`), confiscates full
    `prefund = 1_000_000` to `beneficiary`, draining `paymasterDeposit` to `0` while `accountDeposit`
    remains untouched (`500_000`) and `Erc4337GlobalInv` still holds! -/
theorem counterexample_erc4337_paymaster_deposit_drain_seam :
    Erc4337GlobalInv witnessEntryPointState ∧
    (∃ s1,
      stepHandleOp witnessEntryPointState
        (.handlePaymasterOp 0 1_000_000 100_000 50_000 5_000_000 0 2_000_000 2 true) = .ok s1 ∧
      Erc4337GlobalInv s1 ∧ s1.paymasterDeposit = 0 ∧
      s1.paymasterDeposit < witnessEntryPointState.paymasterDeposit ∧
      s1.accountDeposit = witnessEntryPointState.accountDeposit ∧
      s1.beneficiaryBal = 1_000_000 ∧ s1.accountNonce = 1) := by
  have h1 : stepHandleOp witnessEntryPointState
      (.handlePaymasterOp 0 1_000_000 100_000 50_000 5_000_000 0 2_000_000 2 true) = .ok witnessDrainedState := by
    simp [stepHandleOp, unusedGasPenalty, UNUSED_GAS_PENALTY_PERCENT, PENALTY_GAS_THRESHOLD,
          witnessEntryPointState, witnessDrainedState]
  have hInv1 := stepHandleOp_preserves_inv _ _ _ witnessEntryPointState_valid h1
  exact ⟨witnessEntryPointState_valid, witnessDrainedState, h1, hInv1, rfl, by decide, rfl, rfl, rfl⟩

end Evm.Protocols.Erc4337
