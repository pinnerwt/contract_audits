/-
  Solana/Sbpf/Types.lean — Core sBPF Machine Types

  Pure Lean 4.36 definitions (no Mathlib):
    - 64-bit / 32-bit / 16-bit / 8-bit bitvectors (`Word64`, `Word32`, `Word16`, `Byte`)
    - 11 sBPF registers `r0..r10` (`r10` is the read-only stack frame pointer)
    - Virtual address space constants matching `solana_rbpf::ebpf`
    - Deterministic `SbpfError` failure modes
-/

namespace Solana.Sbpf

/-- 64-bit sBPF register word. -/
abbrev Word64 := BitVec 64
/-- 32-bit sBPF half-word (ALU32 / immediate). -/
abbrev Word32 := BitVec 32
/-- 16-bit sBPF signed offset. -/
abbrev Word16 := BitVec 16
/-- 8-bit byte. -/
abbrev Byte := BitVec 8
/-- 64-bit virtual address in the Solana sBPF address space. -/
abbrev VAddr := BitVec 64

/-- Construct a `Word64` from a `Nat` (modulo 2^64). -/
@[inline] def w64 (n : Nat) : Word64 := BitVec.ofNat 64 n
/-- Construct a `Word32` from a `Nat` (modulo 2^32). -/
@[inline] def w32 (n : Nat) : Word32 := BitVec.ofNat 32 n

/-- Sign-extend a 32-bit immediate to 64 bits (standard eBPF/sBPF rule). -/
@[inline] def signExtend32To64 (x : Word32) : Word64 := x.signExtend 64
/-- Zero-extend a 32-bit word to 64 bits (ALU32 result rule). -/
@[inline] def zeroExtend32To64 (x : Word32) : Word64 := x.zeroExtend 64
/-- Truncate a 64-bit word to its lower 32 bits. -/
@[inline] def trunc64To32 (x : Word64) : Word32 := x.truncate 32
/-- Sign-extend a 16-bit offset to 64 bits. -/
@[inline] def signExtend16To64 (x : Word16) : Word64 := x.signExtend 64

/-- The 11 sBPF registers (`r0..r10`). -/
inductive Reg where
  | r0  -- Return value / scratch
  | r1  -- Arg 1 (entrypoint: input buffer pointer)
  | r2  -- Arg 2
  | r3  -- Arg 3
  | r4  -- Arg 4
  | r5  -- Arg 5
  | r6  -- Callee-saved
  | r7  -- Callee-saved
  | r8  -- Callee-saved
  | r9  -- Callee-saved
  | r10 -- Read-only stack frame pointer (modifiable only via dynamic stack frame `add64 r10, imm` in V1+)
  deriving DecidableEq, Repr, Inhabited

namespace Reg

/-- Convert register to its 4-bit encoding (`0..10`). -/
@[inline] def toNat : Reg → Nat
  | .r0  => 0  | .r1  => 1  | .r2  => 2  | .r3  => 3  | .r4  => 4
  | .r5  => 5  | .r6  => 6  | .r7  => 7  | .r8  => 8  | .r9  => 9
  | .r10 => 10

/-- Decode a 4-bit register index (`0..10`); returns `none` for invalid indices `≥ 11`. -/
@[inline] def ofNat? : Nat → Option Reg
  | 0  => some .r0  | 1  => some .r1  | 2  => some .r2  | 3  => some .r3  | 4  => some .r4
  | 5  => some .r5  | 6  => some .r6  | 7  => some .r7  | 8  => some .r8  | 9  => some .r9
  | 10 => some .r10
  | _  => none

/-- `r10` is read-only for normal ALU/LDX instructions. -/
@[inline] def isFramePointer (r : Reg) : Bool := r == .r10

end Reg

/-- Total register file mapping each `Reg` to a `Word64`. -/
structure RegFile where
  r0  : Word64 := 0
  r1  : Word64 := 0
  r2  : Word64 := 0
  r3  : Word64 := 0
  r4  : Word64 := 0
  r5  : Word64 := 0
  r6  : Word64 := 0
  r7  : Word64 := 0
  r8  : Word64 := 0
  r9  : Word64 := 0
  r10 : Word64 := 0
  deriving DecidableEq, Repr, Inhabited

namespace RegFile

@[inline] def get (rf : RegFile) : Reg → Word64
  | .r0  => rf.r0  | .r1  => rf.r1  | .r2  => rf.r2  | .r3  => rf.r3  | .r4  => rf.r4
  | .r5  => rf.r5  | .r6  => rf.r6  | .r7  => rf.r7  | .r8  => rf.r8  | .r9  => rf.r9
  | .r10 => rf.r10

@[inline] def set (rf : RegFile) (r : Reg) (v : Word64) : RegFile :=
  match r with
  | .r0  => { rf with r0  := v }
  | .r1  => { rf with r1  := v }
  | .r2  => { rf with r2  := v }
  | .r3  => { rf with r3  := v }
  | .r4  => { rf with r4  := v }
  | .r5  => { rf with r5  := v }
  | .r6  => { rf with r6  := v }
  | .r7  => { rf with r7  := v }
  | .r8  => { rf with r8  := v }
  | .r9  => { rf with r9  := v }
  | .r10 => { rf with r10 := v }

@[simp] theorem get_set_same (rf : RegFile) (r : Reg) (v : Word64) :
    (rf.set r v).get r = v := by
  cases r <;> rfl

@[simp] theorem get_set_other (rf : RegFile) (reg1 reg2 : Reg) (v : Word64) (h : reg1 ≠ reg2) :
    (rf.set reg1 v).get reg2 = rf.get reg2 := by
  cases reg1 <;> cases reg2 <;> simp_all [set, get]

end RegFile

/-- The 4 isolated virtual memory regions of Solana's sBPF address space. -/
inductive RegionKind where
  | rodata  -- 0x1_0000_0000: Program bytecode & read-only data (NEVER writable)
  | stack   -- 0x2_0000_0000: Call stack (4KB frames × max 64 depth = 256KB)
  | heap    -- 0x3_0000_0000: Program heap (default 32KB)
  | input   -- 0x4_0000_0000: Serialized Solana accounts input region
  deriving DecidableEq, Repr, Inhabited

/-- Exact Solana `solana_rbpf::ebpf` virtual address base constants. -/
def MM_RODATA_START : Nat := 0x100000000
def MM_STACK_START  : Nat := 0x200000000
def MM_HEAP_START   : Nat := 0x300000000
def MM_INPUT_START  : Nat := 0x400000000
def STACK_FRAME_SIZE : Nat := 4096

/-- Deterministic sBPF VM runtime & verification errors. -/
inductive SbpfError where
  | ExceededComputeBudget
  | DivisionByZero
  | DivisionOverflow          -- `INT64_MIN / -1` or `INT32_MIN / -1` in signed PQR div
  | AccessViolation (region : Option RegionKind) (addr : VAddr)
  | WriteToReadOnly (addr : VAddr)
  | WriteToFramePointer       -- Attempted write to `r10` outside legal dynamic frame adjust
  | UnsupportedInstruction (reason : String)
  | PcOutOfBounds (pc : Nat)
  | CallDepthExceeded
  | InvalidSyscall (id : Nat)
  | InvalidRegister (idx : Nat)
  | StackFrameOverflow
  | CustomAbort (code : Word64)
  deriving DecidableEq, Repr

/-- Execution monad for sBPF steps. -/
abbrev SbpfResult (α : Type) := Except SbpfError α

end Solana.Sbpf
