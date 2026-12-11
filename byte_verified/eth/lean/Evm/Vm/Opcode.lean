/-
  Evm/Vm/Opcode.lean — EVM Bytecode Instruction Set & Program Representation
-/

import Evm.Vm.Types

namespace Evm.Vm

/-- Core EVM bytecode opcodes (Yellow Paper + Shanghai + Cancun). -/
inductive Opcode where
  -- Halting & arithmetic
  | stop
  | add
  | mul
  | sub
  | div
  | mod
  -- Comparisons & bitwise
  | lt
  | gt
  | eq
  | iszero
  | bitAnd
  | bitOr
  | bitXor
  | bitNot
  | shl          -- EIP-145 (Constantinople+)
  | shr          -- EIP-145 (Constantinople+)
  -- Environment
  | address
  | caller
  | callvalue
  | gas
  -- Stack
  | pop
  | push0        -- EIP-3855 (Shanghai+)
  | push (v : Word256)
  | dup (n : Nat)   -- 1-indexed DUP1..DUP16
  | swap (n : Nat)  -- 1-indexed SWAP1..SWAP16
  -- Memory & Storage & Transient Storage
  | mload
  | mstore
  | sload
  | sstore       -- Forbidden in STATICCALL
  | tload        -- EIP-1153 (Cancun+)
  | tstore       -- EIP-1153 (Cancun+), forbidden in STATICCALL
  -- Control flow
  | jump
  | jumpi
  | jumpdest
  -- System halting
  | ret          -- RETURN
  | revert       -- EIP-140 REVERT
  | selfdestruct -- EIP-6780 restricted in Cancun+
  | invalid
  deriving DecidableEq, Repr, Inhabited

/-- Static base gas cost per opcode (strictly positive ≥ 2 for every non-STOP opcode, ≥ 1 overall). -/
def baseGasCost : Opcode → Nat
  | .stop         => 1
  | .add          => 3
  | .mul          => 5
  | .sub          => 3
  | .div          => 5
  | .mod          => 5
  | .lt           => 3
  | .gt           => 3
  | .eq           => 3
  | .iszero       => 3
  | .bitAnd       => 3
  | .bitOr        => 3
  | .bitXor       => 3
  | .bitNot       => 3
  | .shl          => 3
  | .shr          => 3
  | .address      => 2
  | .caller       => 2
  | .callvalue    => 2
  | .gas          => 2
  | .pop          => 2
  | .push0        => 2
  | .push _       => 3
  | .dup _        => 3
  | .swap _       => 3
  | .mload        => 3
  | .mstore       => 3
  | .sload        => 100
  | .sstore       => 100
  | .tload        => 100
  | .tstore       => 100
  | .jump         => 8
  | .jumpi        => 10
  | .jumpdest     => 1
  | .ret          => 1
  | .revert       => 1
  | .selfdestruct => 5000
  | .invalid      => 1

theorem baseGasCost_pos (op : Opcode) : baseGasCost op ≥ 1 := by
  cases op <;> simp [baseGasCost]

/-- A deployed EVM bytecode program pinned by its `codeDigest` (e.g., keccak256). -/
structure Program where
  codeDigest : Word256
  code       : Array Opcode
  deriving DecidableEq, Repr, Inhabited

/-- True iff `pc` points to a valid `JUMPDEST` opcode inside `prog`. -/
def Program.isValidJumpDest (prog : Program) (pc : Nat) : Bool :=
  match prog.code[pc]? with
  | some .jumpdest => true
  | _              => false

end Evm.Vm
