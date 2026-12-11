/-
  Evm/Protocols/CowProtocol/Global.lean — Formal Verification of CoW Protocol
  (`GPv2Settlement.sol` + `GPv2VaultRelayer.sol` + `GPv2AllowListAuthentication.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/cow/src/contracts/`):
    - `GPv2Settlement.sol`:
      * Storage & modifiers (`L47`: `filledAmount`, `L87-90`: `onlySolver`, `L126`: `nonReentrant`)
      * `settle` (`L121-143`, buffer-drain trust comment `L105-111`)
      * `computeTradeExecutions` / `computeTradeExecution` (`L290-442`:
        `validTo >= block.timestamp` `L349`, limit price `L368-371`, `ceilDiv` `L389-391`,
        `currentFilledAmount <= order.sellAmount` `L393-399`, `filledAmount[orderUid]` update `L421`)
      * `executeInteractions` (`L446-466`: blocks only `address(vaultRelayer)` `L454-457`)
      * `freeFilledAmountStorage` / `freeOrderStorage` (`L262-266`, `L474-487`: `validTo < block.timestamp` `L483`)
    - `GPv2VaultRelayer.sol`: `onlyCreator` (`L28-31`), `transferFromAccounts` (`L41-45`)
    - `GPv2AllowListAuthentication.sol`: `addSolver` / `removeSolver` / `isSolver` (`L86-107`)
    - `libraries/SafeMath.sol`: `ceilDiv` (`L102-105`)
  Composes raw `stepOrder` + `stepSettle` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CowProtocol
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive CowAccount where | trader | solver | outsider deriving DecidableEq, Repr, Inhabited

/-- Ceiling integer division (`libraries/SafeMath.sol:102-105`): `a / b + (a % b == 0 ? 0 : 1)`. -/
def ceilDiv (a b : Nat) : Nat :=
  a / b + if a % b == 0 then 0 else 1

/-- Global CoW Protocol settlement state (`GPv2Settlement.sol:47, 88, 105-111, 349-421`). -/
structure CowWorld where
  orderSellAmount     : Nat                -- `order.sellAmount` (`GPv2Settlement.sol:369, 397`)
  orderBuyAmount      : Nat                -- `order.buyAmount` (`GPv2Settlement.sol:369`)
  filledAmount        : Nat                -- `filledAmount[orderUid]` (`GPv2Settlement.sol:47, 393-399, 421`)
  executedSell        : Nat                -- cumulative executed sell amount (`GPv2Settlement.sol:380, 393`)
  executedBuy         : Nat                -- cumulative executed buy amount (`GPv2Settlement.sol:389-391`)
  validTo             : Nat                -- `order.validTo` (`GPv2Settlement.sol:349, 483`)
  blockTimestamp      : Nat                -- `block.timestamp` (`GPv2Settlement.sol:349, 483`)
  solverAllowed       : CowAccount → Bool  -- `authenticator.isSolver` (`GPv2Settlement.sol:88`, `GPv2AllowListAuthentication.sol:103-107`)
  settlementBufferBal : Nat                -- leftover fee/buffer balance held by `GPv2Settlement` (`L105-111`)
  token               : TokenSpec          -- ERC-20 token held/traded in settlement

def updSolver (f : CowAccount → Bool) (a : CowAccount) (v : Bool) : CowAccount → Bool :=
  fun x => if x == a then v else f x

inductive OrderAction where
  | depositBuffer (amount : Nat)
  | setSolver (acc : CowAccount) (allowed : Bool)  -- `GPv2AllowListAuthentication.sol:86-100`
  | advanceTime (dt : Nat)
  | freeExpiredStorage                             -- `freeFilledAmountStorage` (`GPv2Settlement.sol:262-266, 474-487`)
  deriving DecidableEq, Repr

inductive SettleAction where
  | settleTrade (caller : CowAccount) (sellPrice buyPrice fillAmount : Nat)
  | settleInteractionDrain (caller : CowAccount) (isVaultRelayer : Bool) (drainAmount : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: raw order/governance/time actions (`GPv2AllowListAuthentication.sol:86-100`,
    `GPv2Settlement.sol:262-266, 474-487`). -/
def stepOrder (s : CowWorld) (act : OrderAction) : RuntimeResult CowWorld :=
  match act with
  | .depositBuffer amount =>
      let received := deliveredAmount s.token amount
      .ok { s with settlementBufferBal := s.settlementBufferBal + received }
  | .setSolver acc allowed =>
      .ok { s with solverAllowed := updSolver s.solverAllowed acc allowed }
  | .advanceTime dt =>
      .ok { s with blockTimestamp := s.blockTimestamp + dt }
  | .freeExpiredStorage =>
      -- `GPv2Settlement.sol:483-485`: requires `validTo < block.timestamp`
      if s.validTo >= s.blockTimestamp then .error (.Revert "GPv2: order still valid")
      else .ok { s with filledAmount := 0, executedSell := 0, executedBuy := 0 }

/-- Subsystem B: raw `GPv2Settlement.settle` execution (`L121-143`, `computeTradeExecution` `L337-442`,
    `executeInteractions` `L446-466`). -/
def stepSettle (s : CowWorld) (act : SettleAction) : RuntimeResult CowWorld :=
  match act with
  | .settleTrade caller sellPrice buyPrice fillAmount =>
      if !s.solverAllowed caller then .error (.Revert "GPv2: not a solver")  -- `L88`
      else if s.validTo < s.blockTimestamp then .error (.Revert "GPv2: order expired")  -- `L349`
      else if buyPrice == 0 then .error (.Revert "SafeMath: ceiling division by 0")  -- `SafeMath.sol:103`
      else if s.orderSellAmount * sellPrice < s.orderBuyAmount * buyPrice then
        .error (.Revert "GPv2: limit price not respected")  -- `L368-371`
      else
        let newFilled := s.filledAmount + fillAmount  -- `L393-395`
        if newFilled > s.orderSellAmount then .error (.Revert "GPv2: order filled")  -- `L396-399`
        else
          let tradeBuy := ceilDiv (fillAmount * sellPrice) buyPrice  -- `L389-391`
          .ok { s with
            filledAmount := newFilled
            executedSell := s.executedSell + fillAmount
            executedBuy  := s.executedBuy + tradeBuy }
  | .settleInteractionDrain caller isVaultRelayer drainAmount =>
      if !s.solverAllowed caller then .error (.Revert "GPv2: not a solver")  -- `L88`
      else if isVaultRelayer then .error (.Revert "GPv2: forbidden interaction")  -- `L454-457`
      else if drainAmount > s.settlementBufferBal then .error .InsufficientBalance
      else .ok { s with settlementBufferBal := s.settlementBufferBal - drainAmount }

/-- Global CoW Protocol order non-overfill & limit-price conservation invariant (`L368-399`). -/
def CowGlobalInv (s : CowWorld) : Prop :=
  s.filledAmount ≤ s.orderSellAmount ∧
  s.executedSell = s.filledAmount ∧
  s.executedBuy * s.orderSellAmount ≥ s.executedSell * s.orderBuyAmount

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

private theorem ceilDiv_mul_ge (a b : Nat) (hb : b > 0) : ceilDiv a b * b ≥ a := by
  unfold ceilDiv
  by_cases h : a % b = 0
  · simp [h]
    have hdiv := Nat.div_add_mod a b
    have hcomm : b * (a / b) = a / b * b := Nat.mul_comm b (a / b)
    omega
  · have hne : (a % b == 0) = false := beq_false_of_ne h
    simp [hne]
    have hdiv := Nat.div_add_mod a b
    have hmod : a % b < b := Nat.mod_lt a hb
    have hmul : (a / b + 1) * b = a / b * b + b := by rw [Nat.add_mul, Nat.one_mul]
    have hcomm : b * (a / b) = a / b * b := Nat.mul_comm b (a / b)
    omega

/-- Per-trade limit-price soundness of `computeTradeExecution` (`L368-391`). -/
theorem trade_ceilDiv_respects_limit_price
    (orderSellAmount orderBuyAmount sellPrice buyPrice fillAmount : Nat)
    (hbp : buyPrice > 0)
    (hLim : orderSellAmount * sellPrice ≥ orderBuyAmount * buyPrice) :
    ceilDiv (fillAmount * sellPrice) buyPrice * orderSellAmount ≥ fillAmount * orderBuyAmount := by
  have hCeil : ceilDiv (fillAmount * sellPrice) buyPrice * buyPrice ≥ fillAmount * sellPrice :=
    ceilDiv_mul_ge (fillAmount * sellPrice) buyPrice hbp
  have h1 : (ceilDiv (fillAmount * sellPrice) buyPrice * buyPrice) * orderSellAmount ≥
            (fillAmount * sellPrice) * orderSellAmount :=
    Nat.mul_le_mul_right orderSellAmount hCeil
  have h2 : fillAmount * (orderSellAmount * sellPrice) ≥ fillAmount * (orderBuyAmount * buyPrice) :=
    Nat.mul_le_mul_left fillAmount hLim
  have eq1 : (ceilDiv (fillAmount * sellPrice) buyPrice * buyPrice) * orderSellAmount =
             (ceilDiv (fillAmount * sellPrice) buyPrice * orderSellAmount) * buyPrice := by
    rw [Nat.mul_assoc, Nat.mul_comm buyPrice orderSellAmount, ← Nat.mul_assoc]
  have eq2 : (fillAmount * sellPrice) * orderSellAmount = fillAmount * (orderSellAmount * sellPrice) := by
    rw [Nat.mul_assoc, Nat.mul_comm sellPrice orderSellAmount]
  have eq3 : fillAmount * (orderBuyAmount * buyPrice) = (fillAmount * orderBuyAmount) * buyPrice := by
    rw [← Nat.mul_assoc]
  have h3 : (ceilDiv (fillAmount * sellPrice) buyPrice * orderSellAmount) * buyPrice ≥
            (fillAmount * orderBuyAmount) * buyPrice := by omega
  exact Nat.le_of_mul_le_mul_right h3 hbp

theorem stepOrder_preserves_inv (s : CowWorld) (act : OrderAction) (s' : CowWorld)
    (hInv : CowGlobalInv s) (hStep : stepOrder s act = .ok s') : CowGlobalInv s' := by
  cases act with
  | depositBuffer amount =>
      simp only [stepOrder] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | setSolver acc allowed =>
      simp only [stepOrder] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | advanceTime dt =>
      simp only [stepOrder] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | freeExpiredStorage =>
      simp only [stepOrder] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      simp [CowGlobalInv]

theorem stepSettle_preserves_inv (s : CowWorld) (act : SettleAction) (s' : CowWorld)
    (hInv : CowGlobalInv s) (hStep : stepSettle s act = .ok s') : CowGlobalInv s' := by
  cases act with
  | settleTrade caller sellPrice buyPrice fillAmount =>
      simp only [stepSettle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBpNe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLim, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFill, hStep⟩
      injection hStep with hEq; subst hEq
      have hbp : buyPrice > 0 := by
        cases buyPrice with
        | zero => simp at hBpNe
        | succ n => exact Nat.succ_pos n
      have hTrade := trade_ceilDiv_respects_limit_price
        s.orderSellAmount s.orderBuyAmount sellPrice buyPrice fillAmount hbp (by omega)
      rcases hInv with ⟨_, hEqSell, hBuyGe⟩
      refine ⟨by simp only; omega, by simp [hEqSell], ?_⟩
      simp only
      have hSum1 : (s.executedBuy + ceilDiv (fillAmount * sellPrice) buyPrice) * s.orderSellAmount =
          s.executedBuy * s.orderSellAmount +
          ceilDiv (fillAmount * sellPrice) buyPrice * s.orderSellAmount :=
        Nat.add_mul _ _ _
      have hSum2 : (s.executedSell + fillAmount) * s.orderBuyAmount =
          s.executedSell * s.orderBuyAmount + fillAmount * s.orderBuyAmount :=
        Nat.add_mul _ _ _
      omega
  | settleInteractionDrain caller isVaultRelayer drainAmount =>
      simp only [stepSettle] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact hInv

def cowSystem (init : CowWorld → Prop) : EvmSystem CowWorld (Action2 OrderAction SettleAction) :=
  compose2 init stepOrder stepSettle

/-- **Theorem 1 (Order Limit-Price & Non-Overfill Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepOrder` and `stepSettle`, every reachable state satisfies
    `filledAmount ≤ orderSellAmount` and `executedBuy * orderSellAmount ≥ executedSell * orderBuyAmount`. -/
theorem cow_limit_price_and_no_overfill_inductive (init : CowWorld → Prop)
    (hInit : ∀ s, init s → CowGlobalInv s) :
    ∀ s, Reachable (cowSystem init) s → CowGlobalInv s :=
  compose2_inductive_invariant init CowGlobalInv stepOrder stepSettle
    hInit stepOrder_preserves_inv stepSettle_preserves_inv

/-- Concrete witness: CoW Settlement holding `1000` accumulated fee buffer tokens, with `solver` allowlisted. -/
def initCowWorld : CowWorld :=
  { orderSellAmount     := 100
    orderBuyAmount      := 200
    filledAmount        := 0
    executedSell        := 0
    executedBuy         := 0
    validTo             := 2000
    blockTimestamp      := 1000
    solverAllowed       := fun a => a == .solver
    settlementBufferBal := 1000
    token               := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Real Seam / Counterexample — Trusted Solver Buffer-Drain Interaction Seam)**:
    1. An unauthorized `outsider` cannot call `settle` (`"GPv2: not a solver"`, `L88`).
    2. An allowlisted `solver` cannot target `vaultRelayer` (`"GPv2: forbidden interaction"`, `L454-457`).
    3. However, `executeInteractions` (`L446-466`) places NO restriction on ERC-20 transfer interactions
       targeting other addresses, so a malicious or compromised allowlisted `solver` drains the entire
       `settlementBufferBal` (`1000 → 0`) in a single `settle` call while `CowGlobalInv` still holds
       — relying solely on off-chain social slashing (`GPv2Settlement.sol:105-111`). -/
theorem counterexample_cow_solver_buffer_drain_seam :
    ∃ s1,
      CowGlobalInv initCowWorld ∧
      stepSettle initCowWorld (.settleInteractionDrain .outsider false 1000) =
        .error (.Revert "GPv2: not a solver") ∧
      stepSettle initCowWorld (.settleInteractionDrain .solver true 1000) =
        .error (.Revert "GPv2: forbidden interaction") ∧
      stepSettle initCowWorld (.settleInteractionDrain .solver false 1000) = .ok s1 ∧
      CowGlobalInv s1 ∧
      initCowWorld.settlementBufferBal = 1000 ∧
      s1.settlementBufferBal = 0 := by
  let s1 : CowWorld := { initCowWorld with settlementBufferBal := 0 }
  refine ⟨s1, by simp [CowGlobalInv, initCowWorld], ?_, ?_, ?_, by simp [s1, CowGlobalInv, initCowWorld], rfl, rfl⟩
  · simp [stepSettle, initCowWorld]
  · simp [stepSettle, initCowWorld]
  · simp [s1, stepSettle, initCowWorld]

end Evm.Protocols.CowProtocol
