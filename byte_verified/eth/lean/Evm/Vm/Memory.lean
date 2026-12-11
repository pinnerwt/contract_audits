/-
  Evm/Vm/Memory.lean — EVM Linear Memory, Persistent Storage & EIP-1153 Transient Storage
-/

import Evm.Vm.Types

namespace Evm.Vm

/-- Key-value map `Word256 → Word256` with default 0 (models EVM storage / transient storage / word memory). -/
abbrev WordMap := Word256 → Word256

@[inline] def WordMap.empty : WordMap := fun _ => w256 0

@[inline] def WordMap.read (m : WordMap) (k : Word256) : Word256 := m k

@[inline] def WordMap.write (m : WordMap) (k v : Word256) : WordMap :=
  fun k' => if k' == k then v else m k'

theorem WordMap.read_write_eq (m : WordMap) (k v : Word256) :
    (m.write k v).read k = v := by
  simp [WordMap.read, WordMap.write]

theorem WordMap.read_write_ne (m : WordMap) (k k' v : Word256) (h : k' ≠ k) :
    (m.write k v).read k' = m.read k' := by
  have hbeq : (k' == k) = false := beq_false_of_ne h
  simp [WordMap.read, WordMap.write, hbeq]

/-- EVM execution memory & state slice for a single contract call frame. -/
structure VmStorage where
  memory    : WordMap := WordMap.empty
  storage   : WordMap := WordMap.empty
  transient : WordMap := WordMap.empty
  /-- True iff this contract was created in the current transaction (EIP-6780). -/
  createdInTx : Bool := false
  /-- True iff `SELFDESTRUCT` scheduled account deletion (only possible if `createdInTx` in Cancun+). -/
  markedForDeletion : Bool := false
  deriving Inhabited

end Evm.Vm
