/-
  Solana/Sbpf/Opcode.lean — sBPF Instruction Set Architecture & Feature-Gate Validation

  Models the core sBPF 64-bit RISC instruction set:
    - ALU64 / ALU32 (ADD, SUB, OR, AND, LSH, RSH, XOR, MOV, ARSH, HOR64_IMM)
    - Legacy MUL/DIV/MOD (V0/V1) & NEG (V0/V1)
    - SIMD-0174 PQR class (V2+: LMUL, UDIV, UREM, SDIV, SREM, UHMUL, SHMUL)
    - Memory loads/stores (1, 2, 4, 8 bytes)
    - Control flow (JA, JEQ, JGT, JGE, JSET, JNE, JSGT, JSGE, JLT, JLE, JSLT, JSLE)
    - Calls & Syscalls (CALL_IMM, CALLX, SYSCALL, EXIT)
    - LDDW (V0/V1 only; disabled in V2+)
    - Raw 64-bit little-endian instruction word decoder (`decodeRaw`)
    - Feature-gate legality validator (`validateInstr`)
-/

import Solana.FeatureGates
import Solana.Sbpf.Types

namespace Solana.Sbpf

/-- Source operand for ALU / JMP instructions: either an immediate `Word32` or a register. -/
inductive Src where
  | imm (v : Word32)
  | reg (r : Reg)
  deriving DecidableEq, Repr, Inhabited

/-- Memory access width in bytes. -/
inductive MemWidth where
  | b1  -- 8-bit  (B)
  | b2  -- 16-bit (H)
  | b4  -- 32-bit (W)
  | b8  -- 64-bit (DW)
  deriving DecidableEq, Repr, Inhabited

namespace MemWidth

@[inline] def byteSize : MemWidth → Nat
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

end MemWidth

/-- Core ALU operations shared across 32-bit and 64-bit modes. -/
inductive AluOp where
  | add
  | sub
  | or
  | and
  | lsh
  | rsh
  | xor
  | mov
  | arsh
  | legacyMul  -- V0/V1 only (replaced by PQR `lmul` in V2+)
  | legacyDiv  -- V0/V1 only (replaced by PQR `udiv` in V2+)
  | legacyMod  -- V0/V1 only (replaced by PQR `urem` in V2+)
  deriving DecidableEq, Repr, Inhabited

/-- SIMD-0174 PQR (Product / Quotient / Remainder) operations (V2+). -/
inductive PqrOp where
  | lmul   -- Low 64/32 bits of product
  | uhmul  -- High 64 bits of unsigned 64×64 product
  | shmul  -- High 64 bits of signed 64×64 product
  | udiv   -- Unsigned division
  | urem   -- Unsigned remainder
  | sdiv   -- Signed division (traps on `INT_MIN / -1` and `/ 0`)
  | srem   -- Signed remainder
  deriving DecidableEq, Repr, Inhabited

/-- Branch comparison predicates. -/
inductive JmpCond where
  | eq
  | gt   -- unsigned >
  | ge   -- unsigned >=
  | set  -- (dst & src) != 0
  | ne
  | sgt  -- signed >
  | sge  -- signed >=
  | lt   -- unsigned <
  | le   -- unsigned <=
  | slt  -- signed <
  | sle  -- signed <=
  deriving DecidableEq, Repr, Inhabited

/-- Structured sBPF instruction. -/
inductive Instr where
  | alu64 (op : AluOp) (dst : Reg) (src : Src)
  | alu32 (op : AluOp) (dst : Reg) (src : Src)
  | neg64 (dst : Reg)                                         -- V0/V1 only (SIMD-0174 removes)
  | neg32 (dst : Reg)                                         -- V0/V1 only (SIMD-0174 removes)
  | hor64 (dst : Reg) (imm : Word32)                          -- V2+ (SIMD-0173): `dst |= (u64)imm << 32`
  | pqr64 (op : PqrOp) (dst : Reg) (src : Src)                -- V2+ (SIMD-0174)
  | pqr32 (op : PqrOp) (dst : Reg) (src : Src)                -- V2+ (SIMD-0174)
  | lddw  (dst : Reg) (imm64 : Word64)                        -- V0/V1 only (SIMD-0173 removes)
  | load  (w : MemWidth) (dst : Reg) (base : Reg) (off : Word16)
  | storeReg (w : MemWidth) (base : Reg) (off : Word16) (src : Reg)
  | storeImm (w : MemWidth) (base : Reg) (off : Word16) (imm : Word32)
  | ja    (off : Word16)
  | jmp64 (cond : JmpCond) (dst : Reg) (src : Src) (off : Word16)
  | jmp32 (cond : JmpCond) (dst : Reg) (src : Src) (off : Word16)
  | callImm (targetPc : Nat)
  | callx (reg : Reg)                                         -- Encoding differs V0/V1 vs V2+
  | syscall (id : Nat)
  | exit
  deriving DecidableEq, Repr, Inhabited

/--
  Feature-gate legality validator for a single sBPF instruction.
  Captures the exact verifier rules that differ across `SBPFv0..v3`:
    1. `r10` is read-only EXCEPT `alu64 .add .r10 (.imm _)` when `dynamicStackFrames = true`.
    2. `lddw` is rejected when `disableLddw = true` (V2+).
    3. `hor64` is rejected when `disableLddw = false` (V0/V1).
    4. `neg64` / `neg32` are rejected when `disableNeg = true` (V2+).
    5. `pqr64` / `pqr32` require `enablePqr = true` (V2+); legacy `mul/div/mod` require `enablePqr = false` (V0/V1).
-/
def validateInstr (fs : FeatureSet) (ins : Instr) : SbpfResult Unit :=
  match ins with
  | .alu64 op dst src =>
      if (op == .legacyMul || op == .legacyDiv || op == .legacyMod) && fs.enablePqr then
        .error (.UnsupportedInstruction "legacy mul/div/mod disabled when enablePqr=true (V2+)")
      else if dst.isFramePointer then
        -- SIMD-0166: only `add64 r10, imm` is permitted when dynamicStackFrames is active
        match op, src with
        | .add, .imm _ =>
            if fs.dynamicStackFrames then .ok ()
            else .error .WriteToFramePointer
        | _, _ => .error .WriteToFramePointer
      else .ok ()
  | .alu32 op dst _ =>
      if (op == .legacyMul || op == .legacyDiv || op == .legacyMod) && fs.enablePqr then
        .error (.UnsupportedInstruction "legacy mul/div/mod32 disabled when enablePqr=true (V2+)")
      else if dst.isFramePointer then
        .error .WriteToFramePointer
      else .ok ()
  | .neg64 dst | .neg32 dst =>
      if fs.disableNeg then
        .error (.UnsupportedInstruction "NEG instruction disabled by SIMD-0174 (V2+)")
      else if dst.isFramePointer then
        .error .WriteToFramePointer
      else .ok ()
  | .hor64 dst _ =>
      if !fs.disableLddw then
        .error (.UnsupportedInstruction "HOR64_IMM requires V2+ (SIMD-0173)")
      else if dst.isFramePointer then
        .error .WriteToFramePointer
      else .ok ()
  | .pqr64 _ dst _ | .pqr32 _ dst _ =>
      if !fs.enablePqr then
        .error (.UnsupportedInstruction "PQR arithmetic requires enablePqr=true (V2+)")
      else if dst.isFramePointer then
        .error .WriteToFramePointer
      else .ok ()
  | .lddw dst _ =>
      if fs.disableLddw then
        .error (.UnsupportedInstruction "LDDW disabled by SIMD-0173 (V2+)")
      else if dst.isFramePointer then
        .error .WriteToFramePointer
      else .ok ()
  | .load _ dst _ _ =>
      if dst.isFramePointer then .error .WriteToFramePointer else .ok ()
  | .storeReg _ _ _ _ | .storeImm _ _ _ _ | .ja _ | .jmp64 _ _ _ _ | .jmp32 _ _ _ _
  | .callImm _ | .callx _ | .syscall _ | .exit =>
      .ok ()

/--
  Decode a raw 64-bit sBPF instruction word (little-endian layout:
  `bits[0..7] = opcode`, `bits[8..11] = dst`, `bits[12..15] = src`,
  `bits[16..31] = off`, `bits[32..63] = imm`) under a given `FeatureSet`.
  Captures key V0/V1 vs V2+ encoding differences (e.g. `CALLX` register field, `HOR64_IMM`).
-/
def decodeRaw (fs : FeatureSet) (raw : Word64) : SbpfResult Instr := do
  let opc    : Nat    := (raw.toNat) % 256
  let dstIdx : Nat    := (raw.toNat / 256) % 16
  let srcIdx : Nat    := (raw.toNat / 4096) % 16
  let off    : Word16 := BitVec.ofNat 16 ((raw.toNat / 65536) % 65536)
  let imm    : Word32 := BitVec.ofNat 32 (raw.toNat / 4294967296)
  let dst ← match Reg.ofNat? dstIdx with
    | some r => .ok r
    | none   => .error (.InvalidRegister dstIdx)
  let srcReg ← match Reg.ofNat? srcIdx with
    | some r => .ok r
    | none   => .error (.InvalidRegister srcIdx)
  let ins ← match opc with
    -- ALU64 immediate / register
    | 0x07 => .ok (.alu64 .add dst (.imm imm))
    | 0x0f => .ok (.alu64 .add dst (.reg srcReg))
    | 0x17 => .ok (.alu64 .sub dst (.imm imm))
    | 0x1f => .ok (.alu64 .sub dst (.reg srcReg))
    | 0x27 => .ok (.alu64 .legacyMul dst (.imm imm))
    | 0x2f => .ok (.alu64 .legacyMul dst (.reg srcReg))
    | 0x37 => .ok (.alu64 .legacyDiv dst (.imm imm))
    | 0x3f => .ok (.alu64 .legacyDiv dst (.reg srcReg))
    | 0x47 => .ok (.alu64 .or  dst (.imm imm))
    | 0x4f => .ok (.alu64 .or  dst (.reg srcReg))
    | 0x57 => .ok (.alu64 .and dst (.imm imm))
    | 0x5f => .ok (.alu64 .and dst (.reg srcReg))
    | 0x67 => .ok (.alu64 .lsh dst (.imm imm))
    | 0x6f => .ok (.alu64 .lsh dst (.reg srcReg))
    | 0x77 => .ok (.alu64 .rsh dst (.imm imm))
    | 0x7f => .ok (.alu64 .rsh dst (.reg srcReg))
    | 0x87 => .ok (.neg64 dst)
    | 0x97 => .ok (.alu64 .legacyMod dst (.imm imm))
    | 0x9f => .ok (.alu64 .legacyMod dst (.reg srcReg))
    | 0xa7 => .ok (.alu64 .xor dst (.imm imm))
    | 0xaf => .ok (.alu64 .xor dst (.reg srcReg))
    | 0xb7 => .ok (.alu64 .mov dst (.imm imm))
    | 0xbf => .ok (.alu64 .mov dst (.reg srcReg))
    | 0xc7 => .ok (.alu64 .arsh dst (.imm imm))
    | 0xcf => .ok (.alu64 .arsh dst (.reg srcReg))
    | 0xf7 => .ok (.hor64 dst imm)
    -- ALU32 subset
    | 0x04 => .ok (.alu32 .add dst (.imm imm))
    | 0x0c => .ok (.alu32 .add dst (.reg srcReg))
    | 0x14 => .ok (.alu32 .sub dst (.imm imm))
    | 0x1c => .ok (.alu32 .sub dst (.reg srcReg))
    | 0x84 => .ok (.neg32 dst)
    | 0xb4 => .ok (.alu32 .mov dst (.imm imm))
    | 0xbc => .ok (.alu32 .mov dst (.reg srcReg))
    -- Memory loads (LDX) & stores (STX / ST)
    | 0x71 => .ok (.load .b1 dst srcReg off)
    | 0x69 => .ok (.load .b2 dst srcReg off)
    | 0x61 => .ok (.load .b4 dst srcReg off)
    | 0x79 => .ok (.load .b8 dst srcReg off)
    | 0x73 => .ok (.storeReg .b1 dst off srcReg)
    | 0x6b => .ok (.storeReg .b2 dst off srcReg)
    | 0x63 => .ok (.storeReg .b4 dst off srcReg)
    | 0x7b => .ok (.storeReg .b8 dst off srcReg)
    | 0x72 => .ok (.storeImm .b1 dst off imm)
    | 0x6a => .ok (.storeImm .b2 dst off imm)
    | 0x62 => .ok (.storeImm .b4 dst off imm)
    | 0x7a => .ok (.storeImm .b8 dst off imm)
    -- Jumps (JMP64)
    | 0x05 => .ok (.ja off)
    | 0x15 => .ok (.jmp64 .eq  dst (.imm imm) off)
    | 0x1d => .ok (.jmp64 .eq  dst (.reg srcReg) off)
    | 0x25 => .ok (.jmp64 .gt  dst (.imm imm) off)
    | 0x2d => .ok (.jmp64 .gt  dst (.reg srcReg) off)
    | 0x35 => .ok (.jmp64 .ge  dst (.imm imm) off)
    | 0x3d => .ok (.jmp64 .ge  dst (.reg srcReg) off)
    | 0x55 => .ok (.jmp64 .ne  dst (.imm imm) off)
    | 0x5d => .ok (.jmp64 .ne  dst (.reg srcReg) off)
    | 0xa5 => .ok (.jmp64 .lt  dst (.imm imm) off)
    | 0xad => .ok (.jmp64 .lt  dst (.reg srcReg) off)
    | 0xb5 => .ok (.jmp64 .le  dst (.imm imm) off)
    | 0xbd => .ok (.jmp64 .le  dst (.reg srcReg) off)
    -- Calls & Exit
    | 0x85 => .ok (.syscall imm.toNat)
    | 0x8d =>
        -- SIMD-0173: V2+ encodes target register in `src`, V0/V1 encodes in `imm`
        if fs.callxUsesSrcReg then
          .ok (.callx srcReg)
        else
          match Reg.ofNat? imm.toNat with
          | some r => .ok (.callx r)
          | none   => .error (.InvalidRegister imm.toNat)
    | 0x95 => .ok .exit
    | other => .error (.UnsupportedInstruction s!"unknown opcode 0x{String.ofList (Nat.toDigits 16 other)}")
  validateInstr fs ins
  return ins

end Solana.Sbpf
