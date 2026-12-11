/-
  Evm/Protocols/Ankr/Global.lean — Formal Verification of Ankr (`ankrETH` / `AETH_R23`)
  Audited source (`/home/pgi/trading/audits/evm-next105/ankr/ankrETH.sol`):
    - `AETH_R23` (13-311): `ratio` (111-113), `updateRatio`/`_updateRatio`/`_checkRatioRules` (59-104),
      `repairRatio` (106-109), `burn`/`mint`/`mintApprovedTo` (121-136), `_transfer` (168-170),
      `freeze`/`unfreeze`/`transferFrozen`/`_beforeTokenTransfer` (176-207),
      `sharesToBonds`/`bondsToShares` (219-233), `pause`/`unpause` (235-266), `setRatioThreshold` (289-293).
  Composes raw subsystems (`stepUser` + `stepOperator`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Ankr
open Evm.Vm Evm.Runtime

inductive AnkrAccount where | alice | bob | operator | owner | globalPool deriving DecidableEq, Repr, Inhabited
def AnkrAccount.toAddr : AnkrAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .operator => addr 0x09E8
  | .owner => addr 0x0AA1  | .globalPool => addr 0x9001

def WAD : Nat := 10 ^ 18               -- `ankrETH.sol:38-40, 52, 224, 232` (`1 ether = 1e18`)
def MAX_THRESHOLD : Nat := 100000000   -- `ankrETH.sol:28` (`uint32(1e8)`)
def MIN_UPDATE_INTERVAL : Nat := 43200 -- `ankrETH.sol:88` (`12 hours`)

/-- Global Ankr `ankrETH` (`AETH_R23`) state (`ankrETH.sol:28-40, 297-310`). -/
structure AnkrWorld where
  totalSupply    : Nat                  -- `_totalSupply` (`ankrETH.sol:30`)
  ratio          : Nat                  -- `_ratio` (`ankrETH / ETH * 1e18`, `ankrETH.sol:40`)
  ratioThreshold : Nat                  -- `_RATIO_THRESHOLD` (`ankrETH.sol:306`)
  paused         : Bool                 -- `_paused["transfer"]` (`ankrETH.sol:168, 299`)
  userBal        : AnkrAccount → Nat    -- ERC20 `_balances` (`ankrETH.sol:13, 168`)
  operator       : AnkrAccount          -- `_operator` (`ankrETH.sol:297`)
  owner          : AnkrAccount          -- `owner()` (`ankrETH.sol:13, 43`)
  globalPool     : AnkrAccount          -- `_globalPoolContract` (`ankrETH.sol:36, 122`)
  frozen         : AnkrAccount → Bool   -- `_frozen` (`ankrETH.sol:176-207, 308`)
  ratioUpdateTs  : Nat                  -- `_ratioUpdateTs` (`ankrETH.sol:75, 88, 305`)
  currentTs      : Nat                  -- `block.timestamp`

def sumAccounts (f : AnkrAccount → Nat) : Nat := f .alice + f .bob + f .operator + f .owner + f .globalPool
def updAcc (f : AnkrAccount → Nat) (a : AnkrAccount) (v : Nat) : AnkrAccount → Nat := fun x => if x == a then v else f x
def updBool (f : AnkrAccount → Bool) (a : AnkrAccount) (v : Bool) : AnkrAccount → Bool := fun x => if x == a then v else f x

/-! ### Verbatim Ankr Ratio & Share/Bond Conversion Math (`ankrETH.sol:219-233`) -/
/-- `sharesToBonds(amount) = MathUtils.multiplyAndDivideFloor(amount, 1 ether, ratio())` (`ankrETH.sol:219-225`). -/
def sharesToBonds (s : AnkrWorld) (amount : Nat) : Nat := (amount * WAD) / s.ratio
/-- `bondsToShares(amount) = MathUtils.multiplyAndDivideCeil(amount, ratio(), 1 ether)` (`ankrETH.sol:227-233`). -/
def bondsToShares (s : AnkrWorld) (amount : Nat) : Nat :=
  if amount * s.ratio == 0 then 0 else (amount * s.ratio + WAD - 1) / WAD

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive UserAction where
  | transfer (fromAcc toAcc : AnkrAccount) (amount : Nat)
  | mintApprovedTo (caller account spender : AnkrAccount) (amount : Nat)
  | burn (caller account : AnkrAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive OperatorAction where
  | updateRatio (caller : AnkrAccount) (newRatio : Nat)
  | repairRatio (caller : AnkrAccount) (newRatio : Nat)
  | setRatioThreshold (caller : AnkrAccount) (newThreshold : Nat)
  | setPaused (caller : AnkrAccount) (p : Bool)
  | setFrozen (caller account : AnkrAccount) (f : Bool)
  | transferFrozen (caller fromAcc toAcc : AnkrAccount) (amount : Nat)
  | advanceTime (delta : Nat)
  deriving DecidableEq, Repr

def stepUser (s : AnkrWorld) (act : UserAction) : RuntimeResult AnkrWorld :=
  match act with
  | .transfer fromAcc toAcc amount => -- `_transfer` + `_beforeTokenTransfer` (`ankrETH.sol:168-170, 204-207`)
      if s.paused then .error (.Revert "This action currently paused")
      else if s.frozen fromAcc then .error (.Revert "AETH: account is frozen")
      else if amount > s.userBal fromAcc then .error .InsufficientBalance
      else if fromAcc == toAcc then .ok s
      else let u1 := updAcc s.userBal fromAcc (s.userBal fromAcc - amount)
        .ok { s with userBal := updAcc u1 toAcc (u1 toAcc + amount) }
  | .mintApprovedTo caller account _spender amount => -- `mintApprovedTo` (`ankrETH.sol:132-136`)
      if caller != s.globalPool then .error (.Revert "Not allowed")
      else .ok { s with totalSupply := s.totalSupply + amount
                        userBal := updAcc s.userBal account (s.userBal account + amount) }
  | .burn caller account amount => -- `burn` + `_beforeTokenTransfer` (`ankrETH.sol:121-124, 204-207`)
      if caller != s.globalPool then .error (.Revert "Not allowed")
      else if s.frozen account then .error (.Revert "AETH: account is frozen")
      else if amount > s.userBal account then .error .InsufficientBalance
      else .ok { s with totalSupply := s.totalSupply - amount
                        userBal := updAcc s.userBal account (s.userBal account - amount) }

def stepOperator (s : AnkrWorld) (act : OperatorAction) : RuntimeResult AnkrWorld :=
  match act with
  | .updateRatio caller newRatio => -- `updateRatio` / `_checkRatioRules` (`ankrETH.sol:59-104`)
      if caller != s.owner && caller != s.operator then .error (.Revert "Operator: not allowed")
      else if s.ratio == WAD then .ok { s with ratio := newRatio, ratioUpdateTs := s.currentTs }
      else if s.currentTs < s.ratioUpdateTs then .error (.Revert "SafeMath: subtraction overflow")
      else if s.currentTs - s.ratioUpdateTs < MIN_UPDATE_INTERVAL then
        .error (.Revert "AETH: ratio was updated less than 12 hours ago")
      else if newRatio > s.ratio then .error (.Revert "AETH: new ratio cannot be greater than old")
      else let threshold := (s.ratio * s.ratioThreshold) / MAX_THRESHOLD
        if newRatio < s.ratio - threshold then .error (.Revert "AETH: new ratio not in threshold range")
        else .ok { s with ratio := newRatio, ratioUpdateTs := s.currentTs }
  | .repairRatio caller newRatio => -- `repairRatio` (`ankrETH.sol:106-109`, bypasses `_checkRatioRules`)
      if caller != s.owner then .error (.Revert "Ownable: caller is not the owner")
      else .ok { s with ratio := newRatio }
  | .setRatioThreshold caller newThreshold => -- `setRatioThreshold` (`ankrETH.sol:289-293`)
      if caller != s.owner then .error (.Revert "Ownable: caller is not the owner")
      else if newThreshold > MAX_THRESHOLD then .error (.Revert "AETH: greater than threshold")
      else .ok { s with ratioThreshold := newThreshold }
  | .setPaused caller p => -- `pause` / `unpause` (`ankrETH.sol:240-266`)
      if caller != s.owner then .error (.Revert "AETH: not owner or pauser")
      else .ok { s with paused := p }
  | .setFrozen caller account f => -- `freeze` / `unfreeze` (`ankrETH.sol:176-186`)
      if caller != s.owner then .error (.Revert "Ownable: caller is not the owner")
      else if s.frozen account == f then .error (.Revert "AETH: freeze state unchanged")
      else .ok { s with frozen := updBool s.frozen account f }
  | .transferFrozen caller fromAcc toAcc amount => -- `transferFrozen` (`ankrETH.sol:195-202`, bypasses pause)
      if caller != s.owner then .error (.Revert "Ownable: caller is not the owner")
      else if !s.frozen fromAcc then .error (.Revert "AETH: not frozen")
      else if amount > s.userBal fromAcc then .error .InsufficientBalance
      else if fromAcc == toAcc then .ok s
      else let u1 := updAcc s.userBal fromAcc (s.userBal fromAcc - amount)
        .ok { s with userBal := updAcc u1 toAcc (u1 toAcc + amount) }
  | .advanceTime delta => .ok { s with currentTs := s.currentTs + delta }

/-! ### Global Invariant & Wrapper-Free Composition -/
def AnkrGlobalInv (s : AnkrWorld) : Prop :=
  sumAccounts s.userBal = s.totalSupply ∧ s.ratioThreshold ≤ MAX_THRESHOLD

def ankrSystem (init : AnkrWorld → Prop) :
    EvmSystem AnkrWorld (Action2 UserAction OperatorAction) := compose2 init stepUser stepOperator

private theorem sum_upd_add (f : AnkrAccount → Nat) (a : AnkrAccount) (d : Nat) :
    sumAccounts (updAcc f a (f a + d)) = sumAccounts f + d := by cases a <;> simp [sumAccounts, updAcc] <;> omega
private theorem sum_upd_sub (f : AnkrAccount → Nat) (a : AnkrAccount) (d : Nat) (h : d ≤ f a) :
    sumAccounts (updAcc f a (f a - d)) + d = sumAccounts f := by cases a <;> simp [sumAccounts, updAcc] <;> omega
private theorem sum_transfer (f : AnkrAccount → Nat) (a b : AnkrAccount) (d : Nat)
    (hNe : a ≠ b) (hLe : d ≤ f a) :
    let u1 := updAcc f a (f a - d)
    sumAccounts (updAcc u1 b (u1 b + d)) = sumAccounts f := by cases a <;> cases b <;> simp_all [sumAccounts, updAcc] <;> omega

theorem stepUser_preserves_inv (s : AnkrWorld) (act : UserAction) (s' : AnkrWorld)
    (hInv : AnkrGlobalInv s) (hStep : stepUser s act = .ok s') : AnkrGlobalInv s' := by
  rcases hInv with ⟨hSup, hThr⟩
  cases act with
  | transfer fromAcc toAcc amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : fromAcc = toAcc
      · simp [hEqAcc] at hStep; subst hStep; exact ⟨hSup, hThr⟩
      · simp only [beq_false_of_ne hEqAcc] at hStep; injection hStep with hEq; subst hEq
        have hTr := sum_transfer s.userBal fromAcc toAcc amount hEqAcc (by omega)
        exact ⟨by dsimp; omega, hThr⟩
  | mintApprovedTo caller account spender amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userBal account amount
      exact ⟨by dsimp; omega, hThr⟩
  | burn caller account amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userBal account amount (by omega)
      exact ⟨by dsimp; omega, hThr⟩

theorem stepOperator_preserves_inv (s : AnkrWorld) (act : OperatorAction) (s' : AnkrWorld)
    (hInv : AnkrGlobalInv s) (hStep : stepOperator s act = .ok s') : AnkrGlobalInv s' := by
  rcases hInv with ⟨hSup, hThr⟩
  cases act with
  | updateRatio caller newRatio =>
      simp only [stepOperator] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hWad : s.ratio = WAD
      · simp [hWad] at hStep; subst hStep; exact ⟨hSup, hThr⟩
      · simp only [beq_false_of_ne hWad] at hStep
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq; exact ⟨hSup, hThr⟩
  | repairRatio caller newRatio =>
      simp only [stepOperator] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, hThr⟩
  | setRatioThreshold caller newThreshold =>
      simp only [stepOperator] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, by dsimp; omega⟩
  | setPaused caller p =>
      simp only [stepOperator] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, hThr⟩
  | setFrozen caller account f =>
      simp only [stepOperator] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hSup, hThr⟩
  | transferFrozen caller fromAcc toAcc amount =>
      simp only [stepOperator] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : fromAcc = toAcc
      · simp [hEqAcc] at hStep; subst hStep; exact ⟨hSup, hThr⟩
      · simp only [beq_false_of_ne hEqAcc] at hStep; injection hStep with hEq; subst hEq
        have hTr := sum_transfer s.userBal fromAcc toAcc amount hEqAcc (by omega)
        exact ⟨by dsimp; omega, hThr⟩
  | advanceTime delta =>
      simp only [stepOperator] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hThr⟩

/-- **Inductive ankrETH Supply Conservation Theorem** (`compose2_inductive_invariant`, zero wrapper guards). -/
theorem ankr_supply_conservation_inductive (init : AnkrWorld → Prop) (hInit : ∀ s, init s → AnkrGlobalInv s) :
    ∀ s, Reachable (ankrSystem init) s → AnkrGlobalInv s :=
  compose2_inductive_invariant init AnkrGlobalInv stepUser stepOperator hInit
    stepUser_preserves_inv stepOperator_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Ratio-Threshold Freeze + `repairRatio` Haircut + Pause Seam) -/
def witnessAnkrState : AnkrWorld := {
  totalSupply := 200 * WAD, ratio := 9 * 10 ^ 17, ratioThreshold := 1000000, paused := false
  userBal := fun a => if a == .alice || a == .bob then 100 * WAD else 0
  operator := .operator, owner := .owner, globalPool := .globalPool
  frozen := fun _ => false, ratioUpdateTs := 100000, currentTs := 150000 }
def witnessS1 : AnkrWorld := { witnessAnkrState with ratio := WAD }
def witnessS2 : AnkrWorld := { witnessS1 with paused := true }
theorem witnessAnkrState_valid : AnkrGlobalInv witnessAnkrState := ⟨by decide, by decide⟩

/-- **Real Seam / Counterexample Theorem** (`ankrETH.sol:93-109, 168-170, 219-225, 254-260`):
    1. `updateRatio(0.85e18)` reverts (`"AETH: new ratio not in threshold range"`), freezing oracle updates.
    2. `updateRatio(1.0e18)` reverts (`"AETH: new ratio cannot be greater than old"`), YET owner's
       `repairRatio(1.0e18)` bypasses `_checkRatioRules` (`s1`) and reduces ETH per `ankrETH`:
       `sharesToBonds s1 (100 * WAD) < sharesToBonds witnessAnkrState (100 * WAD)`.
    3. Owner's `setPaused true` (`s2`) blocks Alice's `transfer` (`"This action currently paused"`). -/
theorem counterexample_ankr_ratio_and_pause_seam :
    AnkrGlobalInv witnessAnkrState ∧ ∃ s1 s2,
      stepOperator witnessAnkrState (.updateRatio .operator (85 * 10 ^ 16)) =
        .error (.Revert "AETH: new ratio not in threshold range") ∧
      stepOperator witnessAnkrState (.updateRatio .operator WAD) =
        .error (.Revert "AETH: new ratio cannot be greater than old") ∧
      stepOperator witnessAnkrState (.repairRatio .owner WAD) = .ok s1 ∧ AnkrGlobalInv s1 ∧
      sharesToBonds s1 (100 * WAD) < sharesToBonds witnessAnkrState (100 * WAD) ∧
      stepOperator s1 (.setPaused .owner true) = .ok s2 ∧ AnkrGlobalInv s2 ∧
      stepUser s2 (.transfer .alice .bob (10 * WAD)) = .error (.Revert "This action currently paused") := by
  have hThr : stepOperator witnessAnkrState (.updateRatio .operator (85 * 10 ^ 16)) =
      .error (.Revert "AETH: new ratio not in threshold range") := by
    simp [stepOperator, witnessAnkrState, WAD, MAX_THRESHOLD, MIN_UPDATE_INTERVAL]
  have hInc : stepOperator witnessAnkrState (.updateRatio .operator WAD) =
      .error (.Revert "AETH: new ratio cannot be greater than old") := by
    simp [stepOperator, witnessAnkrState, WAD, MIN_UPDATE_INTERVAL]
  have hRep : stepOperator witnessAnkrState (.repairRatio .owner WAD) = .ok witnessS1 := by
    simp [stepOperator, witnessAnkrState, witnessS1]
  have hInv1 := stepOperator_preserves_inv _ _ _ witnessAnkrState_valid hRep
  have hDrop : sharesToBonds witnessS1 (100 * WAD) < sharesToBonds witnessAnkrState (100 * WAD) := by decide
  have hPause : stepOperator witnessS1 (.setPaused .owner true) = .ok witnessS2 := by
    simp [stepOperator, witnessS1, witnessS2, witnessAnkrState]
  have hInv2 := stepOperator_preserves_inv _ _ _ hInv1 hPause
  have hBlocked : stepUser witnessS2 (.transfer .alice .bob (10 * WAD)) =
      .error (.Revert "This action currently paused") := by simp [stepUser, witnessS2]
  exact ⟨witnessAnkrState_valid, witnessS1, witnessS2, hThr, hInc, hRep, hInv1, hDrop, hPause, hInv2, hBlocked⟩
end Evm.Protocols.Ankr
