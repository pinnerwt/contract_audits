/-
  Solana/Sbpf/Memory.lean — 4-Region Solana sBPF Virtual Memory Model

  Exact virtual address segmentation matching `solana_rbpf::memory_region`:
    - `rodata` (`0x1_0000_0000`): Read-only program & `.rodata` bytes (writes ALWAYS trap)
    - `stack`  (`0x2_0000_0000`): Writable call stack (4KB frames × max 64 depth)
    - `heap`   (`0x3_0000_0000`): Writable program heap (default 32KB)
    - `input`  (`0x4_0000_0000`): Writable serialized accounts buffer

  Provides:
    - Bounds-checked & permission-checked little-endian loads and stores (1/2/4/8 bytes)
    - Machine-checked Region Isolation theorems (writing to stack/heap/input NEVER mutates rodata or any other region)
-/

import Solana.Sbpf.Types
import Solana.Sbpf.Opcode

namespace Solana.Sbpf

/-- A single contiguous byte buffer backed by a total function `Nat → Byte` plus explicit length. -/
structure RegionBuf where
  len   : Nat
  bytes : Nat → Byte

namespace RegionBuf

/-- Zero-initialized region of `len` bytes. -/
def zero (len : Nat) : RegionBuf :=
  { len := len, bytes := fun _ => 0 }

/-- Read a single byte at `offset`, checking `offset < len`. -/
def readByte (buf : RegionBuf) (offset : Nat) : Option Byte :=
  if offset < buf.len then some (buf.bytes offset) else none

/-- Write a single byte at `offset`, checking `offset < len`. -/
def writeByte (buf : RegionBuf) (offset : Nat) (b : Byte) : Option RegionBuf :=
  if offset < buf.len then
    some { buf with bytes := fun i => if i = offset then b else buf.bytes i }
  else
    none

/-- Read `n` little-endian bytes starting at `offset` as a `Nat`. -/
def readLeNat (buf : RegionBuf) (offset : Nat) : Nat → Option Nat
  | 0     => some 0
  | n + 1 => do
      let b ← buf.readByte offset
      let rest ← buf.readLeNat (offset + 1) n
      return b.toNat + rest * 256

/-- Write the lower `n` bytes of `val` in little-endian order starting at `offset`. -/
def writeLeNat (buf : RegionBuf) (offset : Nat) (val : Nat) : Nat → Option RegionBuf
  | 0     => some buf
  | n + 1 => do
      let b : Byte := BitVec.ofNat 8 (val % 256)
      let buf' ← buf.writeByte offset b
      buf'.writeLeNat (offset + 1) (val / 256) n

end RegionBuf

/-- The 4-region Solana sBPF virtual memory state. -/
structure Memory where
  rodata : RegionBuf
  stack  : RegionBuf
  heap   : RegionBuf
  input  : RegionBuf

namespace Memory

/-- Default empty memory with standard Solana stack (256KB) and heap (32KB) sizes. -/
def init (rodataLen inputLen : Nat) : Memory :=
  { rodata := RegionBuf.zero rodataLen
    stack  := RegionBuf.zero (STACK_FRAME_SIZE * 64)
    heap   := RegionBuf.zero 32768
    input  := RegionBuf.zero inputLen }

/-- Translate a 64-bit virtual address to `(RegionKind, offset)` if it falls in a valid region. -/
def translate (mem : Memory) (addr : VAddr) (size : Nat) : Option (RegionKind × Nat) :=
  let a := addr.toNat
  if MM_RODATA_START ≤ a && a + size ≤ MM_RODATA_START + mem.rodata.len then
    some (.rodata, a - MM_RODATA_START)
  else if MM_STACK_START ≤ a && a + size ≤ MM_STACK_START + mem.stack.len then
    some (.stack, a - MM_STACK_START)
  else if MM_HEAP_START ≤ a && a + size ≤ MM_HEAP_START + mem.heap.len then
    some (.heap, a - MM_HEAP_START)
  else if MM_INPUT_START ≤ a && a + size ≤ MM_INPUT_START + mem.input.len then
    some (.input, a - MM_INPUT_START)
  else
    none

/-- Fetch the backing buffer for a region kind. -/
@[inline] def getRegion (mem : Memory) : RegionKind → RegionBuf
  | .rodata => mem.rodata
  | .stack  => mem.stack
  | .heap   => mem.heap
  | .input  => mem.input

/-- Load `w.byteSize` little-endian bytes from virtual address `addr`, zero-extended to `Word64`. -/
def load (mem : Memory) (addr : VAddr) (w : MemWidth) : SbpfResult Word64 :=
  match mem.translate addr w.byteSize with
  | none => .error (.AccessViolation none addr)
  | some (rk, off) =>
      match (mem.getRegion rk).readLeNat off w.byteSize with
      | some n => .ok (w64 n)
      | none   => .error (.AccessViolation (some rk) addr)

/-- Store `w.byteSize` little-endian bytes of `val` at virtual address `addr`.
    Writes to `.rodata` ALWAYS fail with `.WriteToReadOnly`. -/
def store (mem : Memory) (addr : VAddr) (w : MemWidth) (val : Word64) : SbpfResult Memory :=
  match mem.translate addr w.byteSize with
  | none => .error (.AccessViolation none addr)
  | some (.rodata, _) => .error (.WriteToReadOnly addr)
  | some (.stack, off) =>
      match mem.stack.writeLeNat off val.toNat w.byteSize with
      | some buf' => .ok { mem with stack := buf' }
      | none      => .error (.AccessViolation (some .stack) addr)
  | some (.heap, off) =>
      match mem.heap.writeLeNat off val.toNat w.byteSize with
      | some buf' => .ok { mem with heap := buf' }
      | none      => .error (.AccessViolation (some .heap) addr)
  | some (.input, off) =>
      match mem.input.writeLeNat off val.toNat w.byteSize with
      | some buf' => .ok { mem with input := buf' }
      | none      => .error (.AccessViolation (some .input) addr)

/-- **Theorem (Rodata Immutability)**: No successful `Memory.store` can ever modify `mem.rodata`. -/
theorem store_preserves_rodata {mem mem' : Memory} {addr : VAddr} {w : MemWidth} {val : Word64}
    (h : mem.store addr w val = .ok mem') :
    mem'.rodata = mem.rodata := by
  unfold store at h
  cases htr : mem.translate addr w.byteSize with
  | none => simp [htr] at h
  | some p =>
      rcases p with ⟨rk, off⟩
      cases rk <;> simp [htr] at h
      · cases hw : mem.stack.writeLeNat off val.toNat w.byteSize <;> simp [hw] at h
        subst h; rfl
      · cases hw : mem.heap.writeLeNat off val.toNat w.byteSize <;> simp [hw] at h
        subst h; rfl
      · cases hw : mem.input.writeLeNat off val.toNat w.byteSize <;> simp [hw] at h
        subst h; rfl

/-- **Theorem (Region Isolation)**: A write that translates to region `rk` never modifies any other region `rk' ≠ rk`. -/
theorem store_preserves_other_region {mem mem' : Memory} {addr : VAddr} {w : MemWidth} {val : Word64}
    {rk rk' : RegionKind} {off : Nat}
    (htr : mem.translate addr w.byteSize = some (rk, off))
    (h   : mem.store addr w val = .ok mem')
    (hne : rk' ≠ rk) :
    mem'.getRegion rk' = mem.getRegion rk' := by
  unfold store at h
  rw [htr] at h
  cases rk <;> simp at h
  · cases hw : mem.stack.writeLeNat off val.toNat w.byteSize <;> simp [hw] at h
    subst h; cases rk' <;> first | exact absurd rfl hne | rfl
  · cases hw : mem.heap.writeLeNat off val.toNat w.byteSize <;> simp [hw] at h
    subst h; cases rk' <;> first | exact absurd rfl hne | rfl
  · cases hw : mem.input.writeLeNat off val.toNat w.byteSize <;> simp [hw] at h
    subst h; cases rk' <;> first | exact absurd rfl hne | rfl

end Memory

end Solana.Sbpf
