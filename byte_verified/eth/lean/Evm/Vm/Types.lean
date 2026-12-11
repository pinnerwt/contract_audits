/-
  Evm/Vm/Types.lean — Core 256-Bit EVM Word, Address & Execution Result Types
-/

namespace Evm.Vm

abbrev Word256 := BitVec 256
abbrev Address := BitVec 160

@[inline] def w256 (n : Nat) : Word256 := BitVec.ofNat 256 n
@[inline] def addr (n : Nat) : Address := BitVec.ofNat 160 n

/-- `2^256` modulus constant. -/
def TWO256 : Nat := 2 ^ 256

/-- `2^256 - 1` (`type(uint256).max`). -/
def MAX_UINT256 : Nat := 2 ^ 256 - 1

/-- EVM execution error / trap conditions. -/
inductive EvmError where
  | OutOfGas
  | StackUnderflow
  | StackOverflow
  | InvalidJumpDest (pc : Nat)
  | InvalidOpcode
  | UnsupportedOpcode (msg : String)
  | WriteProtection          -- EIP-214: state mutation in STATICCALL
  | Reverted (retData : List UInt8)
  | ProgramCounterOutOfBounds
  deriving DecidableEq, Repr, Inhabited

abbrev EvmResult (α : Type) := Except EvmError α

/-- Convert a `Bool` to EVM canonical `Word256` (`1` or `0`). -/
@[inline] def boolToWord (b : Bool) : Word256 :=
  if b then w256 1 else w256 0

/-- True iff a `Word256` is zero. -/
@[inline] def isZeroWord (x : Word256) : Bool :=
  x == w256 0

/-- EVM `DIV`: returns 0 on division by 0 (Yellow Paper H.2). -/
@[inline] def evmDiv (a b : Word256) : Word256 :=
  if b == w256 0 then w256 0 else w256 (a.toNat / b.toNat)

/-- EVM `MOD`: returns 0 on modulo by 0 (Yellow Paper H.2). -/
@[inline] def evmMod (a b : Word256) : Word256 :=
  if b == w256 0 then w256 0 else w256 (a.toNat % b.toNat)

/-- EVM `SHL`: `shift >= 256 → 0`, else `(val * 2^shift) mod 2^256` (GMP kernel-primitive). -/
@[inline] def evmShl (shift val : Word256) : Word256 :=
  if shift.toNat ≥ 256 then w256 0 else w256 (val.toNat * (2 ^ shift.toNat))

/-- EVM `SHR`: logical right shift `val / 2^shift`; `shift >= 256 → 0` (GMP kernel-primitive). -/
@[inline] def evmShr (shift val : Word256) : Word256 :=
  if shift.toNat ≥ 256 then w256 0 else w256 (val.toNat / (2 ^ shift.toNat))

end Evm.Vm
