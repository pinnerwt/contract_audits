/-
  Evm/Protocols/Obol/Global.lean — Formal Verification of Obol Network (DVT Splits / OWR / OVM)
  Sources:
    - `src/owr/OptimisticWithdrawalRecipient.sol` (`_distributeFunds`, `withdraw`, `getTranches`)
    - `src/ovm/ObolValidatorManager.sol` (`deposit`, `_distributeFunds`, `withdrawPullBalance`, `sweep`)
    - `src/lido/ObolLidoSplit.sol` (`distribute`, `rescueFunds`)
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.Obol

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Maximum single distribution (`uint128.max`, `OWR:275`, `OVM:477`). -/
def MAX_UINT128 : Nat := 2 ^ 128 - 1

/-- Multi-account Obol DVT waterfall world state (`OWR:74-120`, `OVM:49-69`). -/
structure ObolWorld where
  principalThreshold      : Nat      -- `amountOfPrincipalStake` (`OWR:217`, `OVM:62`)
  classificationThreshold : Nat      -- `BALANCE_CLASSIFICATION_THRESHOLD = 16 ether` (`OWR:74`)
  claimedPrincipalFunds   : Nat      -- `claimedPrincipalFunds` (`OWR:117`)
  fundsPendingWithdrawal  : Nat      -- `fundsPendingWithdrawal` (`OWR:112`, `OVM:66`)
  pullPrincipalBal        : Nat      -- `pullBalances[principalRecipient]` (`OWR:120`, `OVM:69`)
  pullRewardBal           : Nat      -- `pullBalances[rewardRecipient]` (`OWR:120`, `OVM:69`)
  actualEthBal            : Nat      -- `address(this).balance` (`OWR:241`, `OVM:451`)
  distributedPrincipal    : Nat      -- cumulative ETH paid out to `principalRecipient`
  distributedReward       : Nat      -- cumulative ETH paid out to `rewardRecipient`
  totalReceived           : Nat      -- cumulative ETH received by OWR/OVM
  principalRecipient      : Address  -- `principalRecipient` (`OWR:216`, `OVM:56`)
  rewardRecipient         : Address  -- `rewardRecipient` (`OWR:219`, `OVM:59`)
  validatorCount          : Nat      -- active DVT validators backed by this waterfall
  reentrancyLocked        : Bool := false  -- `ReentrancyGuard` (`OVM:16,189,194`)
  deriving DecidableEq, Repr, Inhabited

/-- Verbatim waterfall split (`OWR:253-272`, `OVM:460-474`): `(principalPayout, rewardPayout)`. -/
def computeWaterfall (w : ObolWorld) (fundsToDist : Nat) : Nat × Nat :=
  let principalRem := w.principalThreshold - w.claimedPrincipalFunds
  if fundsToDist ≥ w.classificationThreshold && principalRem > 0 then
    if fundsToDist > principalRem then (principalRem, fundsToDist - principalRem)
    else (fundsToDist, 0)
  else (0, fundsToDist)

/-- Waterfall always conserves `fundsToDist` and never exceeds `principalRem`. -/
theorem computeWaterfall_props (w : ObolWorld) (fundsToDist : Nat) :
    let (p, r) := computeWaterfall w fundsToDist
    p + r = fundsToDist ∧ p ≤ w.principalThreshold - w.claimedPrincipalFunds := by
  unfold computeWaterfall; dsimp only
  split
  · split <;> omega
  · omega

/-- Subsystem A: ETH inflows (`receive()`, `OWR:140-142`, `OVM:111`) and validator stake
    deposits (`ObolValidatorManager.deposit`, `OVM:114-130`). -/
inductive DepositAction where
  | receiveEth        (amount : Nat)
  | registerValidator (stake  : Nat)
  deriving DecidableEq, Repr

/-- Subsystem B: Waterfall distribution (`distributeFunds` / `distributeFundsPull`, `OWR:146-155,235-302`)
    and pull withdrawals (`withdraw`, `OWR:190-200`, `OVM:279-291`). -/
inductive DistributeAction where
  | distributePush
  | distributePull
  | withdrawPrincipal
  | withdrawReward
  deriving DecidableEq, Repr

/-- Raw transition for Subsystem A (`OWR:140-142`, `OVM:111-130`). -/
def stepDeposit (w : ObolWorld) (act : DepositAction) : RuntimeResult ObolWorld :=
  match act with
  | .receiveEth amount =>
      .ok { w with
        actualEthBal  := w.actualEthBal + amount
        totalReceived := w.totalReceived + amount }
  | .registerValidator stake =>
      .ok { w with
        principalThreshold := w.principalThreshold + stake
        validatorCount     := w.validatorCount + 1 }

/-- Raw transition for Subsystem B (`OWR:146-155, 190-200, 235-313`, `OVM:189-196, 279-291, 445-520`). -/
def stepDistribute (w : ObolWorld) (act : DistributeAction) : RuntimeResult ObolWorld :=
  match act with
  | .distributePush =>
      if w.reentrancyLocked then .error .ReentrancyGuard
      else if w.actualEthBal < w.fundsPendingWithdrawal then .error .InsufficientBalance
      else
        let fundsToDist := w.actualEthBal - w.fundsPendingWithdrawal
        if fundsToDist > MAX_UINT128 then .error (.Revert "InvalidDistribution_TooLarge")
        else
          let (pPay, rPay) := computeWaterfall w fundsToDist
          .ok { w with
            actualEthBal          := w.actualEthBal - (pPay + rPay)
            claimedPrincipalFunds := w.claimedPrincipalFunds + pPay
            distributedPrincipal  := w.distributedPrincipal + pPay
            distributedReward     := w.distributedReward + rPay }
  | .distributePull =>
      if w.reentrancyLocked then .error .ReentrancyGuard
      else if w.actualEthBal < w.fundsPendingWithdrawal then .error .InsufficientBalance
      else
        let fundsToDist := w.actualEthBal - w.fundsPendingWithdrawal
        if fundsToDist > MAX_UINT128 then .error (.Revert "InvalidDistribution_TooLarge")
        else
          let (pPay, rPay) := computeWaterfall w fundsToDist
          .ok { w with
            claimedPrincipalFunds  := w.claimedPrincipalFunds + pPay
            pullPrincipalBal       := w.pullPrincipalBal + pPay
            pullRewardBal          := w.pullRewardBal + rPay
            fundsPendingWithdrawal := w.fundsPendingWithdrawal + pPay + rPay }
  | .withdrawPrincipal =>
      if w.reentrancyLocked then .error .ReentrancyGuard
      else
        let amt := w.pullPrincipalBal
        if w.fundsPendingWithdrawal < amt then .error .InsufficientBalance
        else if w.actualEthBal < amt then .error .InsufficientBalance
        else
          .ok { w with
            fundsPendingWithdrawal := w.fundsPendingWithdrawal - amt
            pullPrincipalBal       := 0
            actualEthBal           := w.actualEthBal - amt
            distributedPrincipal   := w.distributedPrincipal + amt }
  | .withdrawReward =>
      if w.reentrancyLocked then .error .ReentrancyGuard
      else
        let amt := w.pullRewardBal
        if w.fundsPendingWithdrawal < amt then .error .InsufficientBalance
        else if w.actualEthBal < amt then .error .InsufficientBalance
        else
          .ok { w with
            fundsPendingWithdrawal := w.fundsPendingWithdrawal - amt
            pullRewardBal          := 0
            actualEthBal           := w.actualEthBal - amt
            distributedReward      := w.distributedReward + amt }

/-! ### Global Conservation Invariant & Wrapper-Free Composition -/

/-- **Obol Waterfall Conservation & Accounting Invariant**:
    1. Exact ETH conservation: `actualEthBal + distributedPrincipal + distributedReward = totalReceived`.
    2. Pull-queue accounting: `fundsPendingWithdrawal = pullPrincipalBal + pullRewardBal`.
    3. Pull-queue solvency: `fundsPendingWithdrawal ≤ actualEthBal`.
    4. Principal cap: `claimedPrincipalFunds ≤ principalThreshold`. -/
def ObolInv (w : ObolWorld) : Prop :=
  w.actualEthBal + w.distributedPrincipal + w.distributedReward = w.totalReceived ∧
  w.fundsPendingWithdrawal = w.pullPrincipalBal + w.pullRewardBal ∧
  w.fundsPendingWithdrawal ≤ w.actualEthBal ∧
  w.claimedPrincipalFunds ≤ w.principalThreshold

def obolInit (w : ObolWorld) : Prop :=
  ObolInv w ∧ w.reentrancyLocked = false

/-- Composed Obol transition system (zero wrapper guards). -/
abbrev ObolAction := Action2 DepositAction DistributeAction

def obolSystem : EvmSystem ObolWorld ObolAction :=
  compose2 obolInit stepDeposit stepDistribute

theorem stepDeposit_preserves_inv (w : ObolWorld) (a : DepositAction) (w' : ObolWorld)
    (hInv : ObolInv w) (hStep : stepDeposit w a = .ok w') : ObolInv w' := by
  rcases hInv with ⟨hCons, hPullSum, hPullLe, hClaimLe⟩
  cases a with
  | receiveEth amount =>
      unfold stepDeposit at hStep
      injection hStep with hEq; subst hEq
      unfold ObolInv; dsimp only
      exact ⟨by omega, hPullSum, by omega, hClaimLe⟩
  | registerValidator stake =>
      unfold stepDeposit at hStep
      injection hStep with hEq; subst hEq
      unfold ObolInv; dsimp only
      exact ⟨hCons, hPullSum, hPullLe, by omega⟩

theorem stepDistribute_preserves_inv (w : ObolWorld) (a : DistributeAction) (w' : ObolWorld)
    (hInv : ObolInv w) (hStep : stepDistribute w a = .ok w') : ObolInv w' := by
  rcases hInv with ⟨hCons, hPullSum, hPullLe, hClaimLe⟩
  cases a with
  | distributePush =>
      unfold stepDistribute at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩
      rcases ite_err_eq_ok h1 with ⟨_, h2⟩
      dsimp only at h2
      rcases ite_err_eq_ok h2 with ⟨_, hOk⟩
      have hProps := computeWaterfall_props w (w.actualEthBal - w.fundsPendingWithdrawal)
      generalize hWf : computeWaterfall w (w.actualEthBal - w.fundsPendingWithdrawal) = pr at hOk hProps
      rcases pr with ⟨pPay, rPay⟩
      dsimp only at hOk hProps
      injection hOk with hEq; subst hEq
      unfold ObolInv; dsimp only
      exact ⟨by omega, hPullSum, by omega, by omega⟩
  | distributePull =>
      unfold stepDistribute at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩
      rcases ite_err_eq_ok h1 with ⟨_, h2⟩
      dsimp only at h2
      rcases ite_err_eq_ok h2 with ⟨_, hOk⟩
      have hProps := computeWaterfall_props w (w.actualEthBal - w.fundsPendingWithdrawal)
      generalize hWf : computeWaterfall w (w.actualEthBal - w.fundsPendingWithdrawal) = pr at hOk hProps
      rcases pr with ⟨pPay, rPay⟩
      dsimp only at hOk hProps
      injection hOk with hEq; subst hEq
      unfold ObolInv; dsimp only
      exact ⟨hCons, by omega, by omega, by omega⟩
  | withdrawPrincipal =>
      unfold stepDistribute at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩
      dsimp only at h1
      rcases ite_err_eq_ok h1 with ⟨_, h2⟩
      rcases ite_err_eq_ok h2 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq
      unfold ObolInv; dsimp only
      exact ⟨by omega, by omega, by omega, hClaimLe⟩
  | withdrawReward =>
      unfold stepDistribute at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩
      dsimp only at h1
      rcases ite_err_eq_ok h1 with ⟨_, h2⟩
      rcases ite_err_eq_ok h2 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq
      unfold ObolInv; dsimp only
      exact ⟨by omega, by omega, by omega, hClaimLe⟩

/-- **Theorem (Principal & Reward Accounting Conservation)**:
    Across any finite sequence of interleaved ETH inflows, validator deposits, push/pull
    distributions, and pull withdrawals, `ObolInv` (`actualEthBal + distributedPrincipal +
    distributedReward = totalReceived`) holds inductively. -/
theorem obol_waterfall_conservation_inductive :
    ∀ w, Reachable obolSystem w → ObolInv w :=
  compose2_inductive_invariant obolInit ObolInv stepDeposit stepDistribute
    (fun _ h => h.1) stepDeposit_preserves_inv stepDistribute_preserves_inv

/-! ### Counterexample: Principal Waterfall Under-Delivery on Beacon Slashing (Law II Seam) -/

def principalAddr : Address := addr 0x1111
def rewardAddr    : Address := addr 0x2222

def slashingWorld : ObolWorld := {
  principalThreshold := 32, classificationThreshold := 16, claimedPrincipalFunds := 0,
  fundsPendingWithdrawal := 0, pullPrincipalBal := 0, pullRewardBal := 0,
  actualEthBal := 0, distributedPrincipal := 0, distributedReward := 0, totalReceived := 0,
  principalRecipient := principalAddr, rewardRecipient := rewardAddr,
  validatorCount := 1, reentrancyLocked := false
}

/-- **Counterexample Theorem (Principal Waterfall Under-Delivery on Beacon Slashing — Law II Seam)**:
    In `OptimisticWithdrawalRecipient._distributeFunds` (`OWR:257-268`), inflows
    `≥ BALANCE_CLASSIFICATION_THRESHOLD` (`16 ETH`) pay `principalRecipient` up to
    `principalThreshold` (`32 ETH`) before ANY rewards flow to `rewardRecipient`.
    If Beacon Chain slashing reduces returned ETH to `30 ETH` (`32` stake + `2` rewards - `4` slash),
    `rewardRecipient` receives `0` AND `principalRecipient` suffers an unrecoverable `2 ETH` shortfall. -/
theorem counterexample_obol_slashing_traps_rewards_in_principal :
    obolInit slashingWorld ∧
    ∃ w1 w2,
      stepDeposit slashingWorld (.receiveEth 30) = .ok w1 ∧
      stepDistribute w1 .distributePush = .ok w2 ∧
      w2.distributedPrincipal = 30 ∧
      w2.distributedReward = 0 ∧
      w2.distributedPrincipal < w2.principalThreshold ∧
      w2.actualEthBal + w2.distributedPrincipal + w2.distributedReward = w2.totalReceived := by
  refine ⟨⟨⟨rfl, rfl, Nat.le_refl 0, Nat.zero_le 32⟩, rfl⟩, ?_⟩
  let w1 : ObolWorld := { slashingWorld with actualEthBal := 30, totalReceived := 30 }
  let w2 : ObolWorld := { w1 with
    actualEthBal := 0, claimedPrincipalFunds := 30, distributedPrincipal := 30, distributedReward := 0 }
  refine ⟨w1, w2, rfl, ?_, rfl, rfl, by decide, rfl⟩
  simp [stepDistribute, computeWaterfall, MAX_UINT128, slashingWorld, w1, w2]

end Evm.Protocols.Obol
