/-
  Evm/Runtime/State.lean — Adversarial Ethereum WorldState & Account Model
-/

import Evm.Hardforks
import Evm.Vm.Types
import Evm.Vm.Memory

namespace Evm.Runtime

open Evm.Vm

/-- Runtime-level error conditions for EVM transactions and external calls. -/
inductive RuntimeError where
  | Revert (msg : String)
  | OutOfGas
  | CallDepthExceeded
  | InsufficientBalance
  | InsufficientAllowance
  | Unauthorized
  | ReentrancyGuard
  | ArithmeticOverflow
  | DivisionByZero
  | Paused
  | Blacklisted
  | UnhealthyPosition
  | Custom (code : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev RuntimeResult (α : Type) := Except RuntimeError α

/-- Helper for fast Lean 4 proof reduction of `if c then .error e else k = .ok x`. -/
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {x : α}
    (h : (if c then .error e else k) = .ok x) : ¬ c ∧ k = .ok x := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

/-- On-chain Ethereum account state (EOA or smart contract, including EIP-7702 delegation). -/
structure AccountState where
  nonce         : Nat      := 0
  ethBalance    : Nat      := 0
  codeHash      : Word256  := w256 0
  storage       : WordMap  := WordMap.empty
  delegatedTo   : Option Address := none  -- EIP-7702 delegated EOA target
  deriving Inhabited

/-- Global Ethereum WorldState (`Address → AccountState` + EIP-1153 transient storage + block env). -/
structure WorldState where
  accounts       : Address → AccountState
  transient      : Address → WordMap := fun _ => WordMap.empty
  blockTimestamp : Nat := 0
  blockNumber    : Nat := 0
  deriving Inhabited

@[inline] def WorldState.getAccount (w : WorldState) (a : Address) : AccountState :=
  w.accounts a

@[inline] def WorldState.setAccount (w : WorldState) (a : Address) (acc : AccountState) : WorldState :=
  { w with accounts := fun x => if x == a then acc else w.accounts x }

theorem WorldState.get_set_eq (w : WorldState) (a : Address) (acc : AccountState) :
    (w.setAccount a acc).getAccount a = acc := by
  simp [WorldState.getAccount, WorldState.setAccount]

theorem WorldState.get_set_ne (w : WorldState) (a b : Address) (acc : AccountState) (h : b ≠ a) :
    (w.setAccount a acc).getAccount b = w.getAccount b := by
  simp [WorldState.getAccount, WorldState.setAccount, h]

end Evm.Runtime
