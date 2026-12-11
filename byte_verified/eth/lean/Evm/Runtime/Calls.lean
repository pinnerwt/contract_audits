/-
  Evm/Runtime/Calls.lean — EVM External Call Frames, Reentrancy & Read-Only Reentrancy Model
-/

import Evm.Runtime.State

namespace Evm.Runtime

open Evm.Vm

/-- EVM call opcode kinds. -/
inductive CallKind where
  | call
  | delegatecall
  | staticcall
  deriving DecidableEq, Repr, Inhabited

/-- Active call frame pushed during `enter_*` and popped on `resume_*` to model
    intra-step reentrancy, read-only reentrancy, and storage snapshot rollback. -/
structure CallFrame where
  caller       : Address
  callee       : Address
  kind         : CallKind
  value        : Nat
  locked       : Bool := false
  cachedState  : Nat  := 0  -- e.g., cached pre-call balance or exchange rate
  deriving DecidableEq, Repr, Inhabited

/-- Push a new call frame, enforcing EVM's `maxCallDepth` (1024). -/
def pushCallFrame (cfg : HardforkConfig) (stack : List CallFrame) (f : CallFrame) :
    RuntimeResult (List CallFrame) :=
  if stack.length ≥ cfg.maxCallDepth then .error .CallDepthExceeded
  else .ok (f :: stack)

/-- True iff `callee` is already active on the call stack (live reentrancy window!). -/
def isReentrant (stack : List CallFrame) (callee : Address) : Bool :=
  stack.any (fun f => f.callee == callee)

/-- True iff any active frame on the call stack has an active reentrancy lock on `callee`. -/
def isLocked (stack : List CallFrame) (callee : Address) : Bool :=
  stack.any (fun f => f.callee == callee && f.locked)

end Evm.Runtime
