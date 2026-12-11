/-
  Evm/Vm/Semantics.lean — Hardfork-Gated Operational Semantics of the EVM

  Implements:
    - `validateOpcode`: hardfork & `staticMode` legality checks
    - `step`: single-step EVM state transition with gas metering and stack bounds
    - `exec`: fuel-bounded multi-step EVM execution
-/

import Evm.Hardforks
import Evm.Vm.Types
import Evm.Vm.Opcode
import Evm.Vm.Memory

namespace Evm.Vm

/-- Execution environment of the current EVM call frame. -/
structure CallEnv where
  selfAddr   : Address := addr 0
  callerAddr : Address := addr 0
  callValue  : Word256 := w256 0
  staticMode : Bool    := false
  deriving DecidableEq, Repr, Inhabited

/-- Complete EVM virtual machine state for a single call frame. -/
structure VmState where
  pc         : Nat           := 0
  stack      : List Word256  := []
  state      : VmStorage     := {}
  env        : CallEnv       := {}
  gasLeft    : Nat           := 0
  halted     : Bool          := false
  returnWord : Word256       := w256 0
  deriving Inhabited

/-- Validate opcode legality against `HardforkConfig` and `staticMode` (EIP-214). -/
def validateOpcode (cfg : HardforkConfig) (staticMode : Bool) (op : Opcode) : EvmResult Unit :=
  match op with
  | .shl | .shr =>
      if !cfg.enableBitwiseShifts then .error (.UnsupportedOpcode "SHL/SHR requires Constantinople+")
      else .ok ()
  | .push0 =>
      if !cfg.enablePush0 then .error (.UnsupportedOpcode "PUSH0 requires Shanghai+ (EIP-3855)")
      else .ok ()
  | .tload =>
      if !cfg.enableTransientStore then .error (.UnsupportedOpcode "TLOAD requires Cancun+ (EIP-1153)")
      else .ok ()
  | .tstore =>
      if !cfg.enableTransientStore then .error (.UnsupportedOpcode "TSTORE requires Cancun+ (EIP-1153)")
      else if staticMode && cfg.enableStaticCall then .error .WriteProtection
      else .ok ()
  | .sstore =>
      if staticMode && cfg.enableStaticCall then .error .WriteProtection
      else .ok ()
  | .selfdestruct =>
      if staticMode && cfg.enableStaticCall then .error .WriteProtection
      else .ok ()
  | .invalid =>
      .error .InvalidOpcode
  | _ => .ok ()

/-- Push a word onto the EVM stack, checking the 1024-item stack limit. -/
@[inline] def pushStack (cfg : HardforkConfig) (stk : List Word256) (v : Word256) : EvmResult (List Word256) :=
  if stk.length ≥ cfg.maxStackDepth then .error .StackOverflow
  else .ok (v :: stk)

/-- `DUPn` (1-indexed): duplicate the `n`-th stack item to top. -/
def dupStack (cfg : HardforkConfig) (stk : List Word256) (n : Nat) : EvmResult (List Word256) :=
  if n == 0 || n > 16 then .error .InvalidOpcode
  else match stk[n - 1]? with
    | none   => .error .StackUnderflow
    | some v => pushStack cfg stk v

/-- `SWAPn` (1-indexed): swap top stack item with the `(n+1)`-th item. -/
def swapStack (stk : List Word256) (n : Nat) : EvmResult (List Word256) :=
  if n == 0 || n > 16 then .error .InvalidOpcode
  else match stk with
    | [] => .error .StackUnderflow
    | top :: rest =>
        match rest[n - 1]? with
        | none     => .error .StackUnderflow
        | some nth => .ok (nth :: rest.set (n - 1) top)

/-- Single-step operational semantics of the EVM. -/
def step (cfg : HardforkConfig) (prog : Program) (st : VmState) : EvmResult VmState :=
  if st.halted then
    .ok st
  else
    match prog.code[st.pc]? with
    | none =>
        -- Implicit STOP past end of code (Yellow Paper 9.4.1), consuming 1 gas if available
        if st.gasLeft < 1 then .error .OutOfGas
        else .ok { st with gasLeft := st.gasLeft - 1, halted := true }
    | some op =>
        let cost := baseGasCost op
        if st.gasLeft < cost then
          .error .OutOfGas
        else
          match validateOpcode cfg st.env.staticMode op with
          | .error e => .error e
          | .ok () =>
              let gas' := st.gasLeft - cost
              match op with
              | .stop =>
                  .ok { st with gasLeft := gas', halted := true }
              | .add =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := (a + b) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .mul =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := (a * b) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .sub =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := (a - b) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .div =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := evmDiv a b :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .mod =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := evmMod a b :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .lt =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := boolToWord (a.toNat < b.toNat) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .gt =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := boolToWord (a.toNat > b.toNat) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .eq =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := boolToWord (a == b) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .iszero =>
                  match st.stack with
                  | a :: rest => .ok { st with pc := st.pc + 1, stack := boolToWord (isZeroWord a) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .bitAnd =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := (a &&& b) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .bitOr =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := (a ||| b) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .bitXor =>
                  match st.stack with
                  | a :: b :: rest => .ok { st with pc := st.pc + 1, stack := (a ^^^ b) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .bitNot =>
                  match st.stack with
                  | a :: rest => .ok { st with pc := st.pc + 1, stack := (~~~a) :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .shl =>
                  match st.stack with
                  | shift :: val :: rest => .ok { st with pc := st.pc + 1, stack := evmShl shift val :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .shr =>
                  match st.stack with
                  | shift :: val :: rest => .ok { st with pc := st.pc + 1, stack := evmShr shift val :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .address =>
                  match pushStack cfg st.stack (w256 st.env.selfAddr.toNat) with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .caller =>
                  match pushStack cfg st.stack (w256 st.env.callerAddr.toNat) with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .callvalue =>
                  match pushStack cfg st.stack st.env.callValue with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .gas =>
                  match pushStack cfg st.stack (w256 gas') with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .pop =>
                  match st.stack with
                  | _ :: rest => .ok { st with pc := st.pc + 1, stack := rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .push0 =>
                  match pushStack cfg st.stack (w256 0) with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .push v =>
                  match pushStack cfg st.stack v with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .dup n =>
                  match dupStack cfg st.stack n with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .swap n =>
                  match swapStack st.stack n with
                  | .error e => .error e
                  | .ok stk' => .ok { st with pc := st.pc + 1, stack := stk', gasLeft := gas' }
              | .mload =>
                  match st.stack with
                  | off :: rest =>
                      .ok { st with pc := st.pc + 1, stack := st.state.memory.read off :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .mstore =>
                  match st.stack with
                  | off :: val :: rest =>
                      .ok { st with
                        pc := st.pc + 1,
                        stack := rest,
                        state := { st.state with memory := st.state.memory.write off val },
                        gasLeft := gas'
                      }
                  | _ => .error .StackUnderflow
              | .sload =>
                  match st.stack with
                  | slot :: rest =>
                      .ok { st with pc := st.pc + 1, stack := st.state.storage.read slot :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .sstore =>
                  match st.stack with
                  | slot :: val :: rest =>
                      .ok { st with
                        pc := st.pc + 1,
                        stack := rest,
                        state := { st.state with storage := st.state.storage.write slot val },
                        gasLeft := gas'
                      }
                  | _ => .error .StackUnderflow
              | .tload =>
                  match st.stack with
                  | slot :: rest =>
                      .ok { st with pc := st.pc + 1, stack := st.state.transient.read slot :: rest, gasLeft := gas' }
                  | _ => .error .StackUnderflow
              | .tstore =>
                  match st.stack with
                  | slot :: val :: rest =>
                      .ok { st with
                        pc := st.pc + 1,
                        stack := rest,
                        state := { st.state with transient := st.state.transient.write slot val },
                        gasLeft := gas'
                      }
                  | _ => .error .StackUnderflow
              | .jump =>
                  match st.stack with
                  | dest :: rest =>
                      if prog.isValidJumpDest dest.toNat then
                        .ok { st with pc := dest.toNat, stack := rest, gasLeft := gas' }
                      else
                        .error (.InvalidJumpDest dest.toNat)
                  | _ => .error .StackUnderflow
              | .jumpi =>
                  match st.stack with
                  | dest :: cond :: rest =>
                      if isZeroWord cond then
                        .ok { st with pc := st.pc + 1, stack := rest, gasLeft := gas' }
                      else if prog.isValidJumpDest dest.toNat then
                        .ok { st with pc := dest.toNat, stack := rest, gasLeft := gas' }
                      else
                        .error (.InvalidJumpDest dest.toNat)
                  | _ => .error .StackUnderflow
              | .jumpdest =>
                  .ok { st with pc := st.pc + 1, gasLeft := gas' }
              | .ret =>
                  match st.stack with
                  | off :: _ :: rest =>
                      .ok { st with
                        stack := rest,
                        gasLeft := gas',
                        halted := true,
                        returnWord := st.state.memory.read off
                      }
                  | _ => .error .StackUnderflow
              | .revert =>
                  match st.stack with
                  | _ :: _ :: _ => .error (.Reverted [])
                  | _ => .error .StackUnderflow
              | .selfdestruct =>
                  match st.stack with
                  | _ :: rest =>
                      -- EIP-6780 (Cancun+): only deletes code/storage if created in same tx
                      let doDelete := if cfg.restrictSelfDestruct then st.state.createdInTx else true
                      .ok { st with
                        stack := rest,
                        state := { st.state with markedForDeletion := doDelete },
                        gasLeft := gas',
                        halted := true
                      }
                  | _ => .error .StackUnderflow
              | .invalid => .error .InvalidOpcode

/-- Fuel-bounded multi-step EVM execution. -/
def exec (cfg : HardforkConfig) (prog : Program) : Nat → VmState → EvmResult VmState
  | 0, st =>
      if st.halted then .ok st else .error .OutOfGas
  | n + 1, st =>
      if st.halted then .ok st
      else
        match step cfg prog st with
        | .error e => .error e
        | .ok st'  => exec cfg prog n st'

end Evm.Vm
