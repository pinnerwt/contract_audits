/-
  Solana/Sbpf/Semantics.lean — Deterministic sBPF VM Operational Semantics

  Parameterized by `FeatureSet` so every execution trace explicitly records which
  sBPF version and SIMD feature gates governed it.

  Features:
    - Exact 64-bit & 32-bit ALU semantics (matching `solana_rbpf` wrapping/shift-mask rules)
    - SIMD-0174 PQR signed/unsigned multiplication & division (including `INT_MIN / -1` trap)
    - Exact Compute Unit (CU) metering (strictly decreases on every step → guaranteed termination)
    - Internal call-frame stack (saving `r6..r9`, `r10`, return `pc`, bounded by `fs.maxCallDepth`)
    - Pluggable deterministic `SyscallHandler` for Solana runtime syscalls (`sol_invoke_signed`, `sol_sha256`, `sol_memcpy_`, etc.)
-/

import Solana.FeatureGates
import Solana.Sbpf.Types
import Solana.Sbpf.Opcode
import Solana.Sbpf.Memory

namespace Solana.Sbpf

/-- Saved caller frame on internal sBPF `CALL_IMM` / `CALLX`. -/
structure CallFrame where
  returnPc : Nat
  savedR6  : Word64
  savedR7  : Word64
  savedR8  : Word64
  savedR9  : Word64
  savedR10 : Word64
  deriving DecidableEq, Repr, Inhabited

/-- A deployed sBPF program image: instruction vector + content-addressed digest. -/
structure Program where
  /-- Content-addressed digest of the on-chain `.so` bytecode (e.g., SHA-256 truncated / full hash). -/
  codeDigest : Nat
  /-- Decoded sBPF instruction sequence. -/
  instrs     : Array Instr
  deriving Repr, Inhabited

/-- Complete sBPF virtual machine state. -/
structure VmState where
  pc        : Nat
  regs      : RegFile
  mem       : Memory
  cuLeft    : Nat
  callStack : List CallFrame := []
  halted    : Bool := false
  returnVal : Word64 := 0

/-- Deterministic syscall handler interface: `(syscallId, regs, mem, cuLeft) → SbpfResult (r0, mem', cuLeft')`. -/
abbrev SyscallHandler := Nat → RegFile → Memory → Nat → SbpfResult (Word64 × Memory × Nat)

/-- Default syscall handler that rejects all syscalls (for pure compute-only proofs). -/
def noSyscalls : SyscallHandler :=
  fun id _ _ _ => .error (.InvalidSyscall id)

/-- Resolve a `Src` operand to a 64-bit word (immediates are sign-extended from 32 bits). -/
@[inline] def evalSrc64 (rf : RegFile) : Src → Word64
  | .imm v => signExtend32To64 v
  | .reg r => rf.get r

/-- Resolve a `Src` operand to a 32-bit word. -/
@[inline] def evalSrc32 (rf : RegFile) : Src → Word32
  | .imm v => v
  | .reg r => trunc64To32 (rf.get r)

/-- Evaluate a 64-bit ALU operation. -/
def evalAlu64 (op : AluOp) (dst rhs : Word64) : SbpfResult Word64 :=
  match op with
  | .add       => .ok (dst + rhs)
  | .sub       => .ok (dst - rhs)
  | .or        => .ok (dst ||| rhs)
  | .and       => .ok (dst &&& rhs)
  | .lsh       => .ok (dst <<< (rhs.toNat % 64))
  | .rsh       => .ok (dst >>> (rhs.toNat % 64))
  | .xor       => .ok (dst ^^^ rhs)
  | .mov       => .ok rhs
  | .arsh      => .ok (BitVec.sshiftRight dst (rhs.toNat % 64))
  | .legacyMul => .ok (dst * rhs)
  | .legacyDiv =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (w64 (dst.toNat / rhs.toNat))
  | .legacyMod =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (w64 (dst.toNat % rhs.toNat))

/-- Evaluate a 32-bit ALU operation (result zero-extended to 64 bits per sBPF spec). -/
def evalAlu32 (op : AluOp) (dst rhs : Word32) : SbpfResult Word64 :=
  match op with
  | .add       => .ok (zeroExtend32To64 (dst + rhs))
  | .sub       => .ok (zeroExtend32To64 (dst - rhs))
  | .or        => .ok (zeroExtend32To64 (dst ||| rhs))
  | .and       => .ok (zeroExtend32To64 (dst &&& rhs))
  | .lsh       => .ok (zeroExtend32To64 (dst <<< (rhs.toNat % 32)))
  | .rsh       => .ok (zeroExtend32To64 (dst >>> (rhs.toNat % 32)))
  | .xor       => .ok (zeroExtend32To64 (dst ^^^ rhs))
  | .mov       => .ok (zeroExtend32To64 rhs)
  | .arsh      => .ok (zeroExtend32To64 (BitVec.sshiftRight dst (rhs.toNat % 32)))
  | .legacyMul => .ok (zeroExtend32To64 (dst * rhs))
  | .legacyDiv =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (zeroExtend32To64 (w32 (dst.toNat / rhs.toNat)))
  | .legacyMod =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (zeroExtend32To64 (w32 (dst.toNat % rhs.toNat)))

/-- Evaluate a 64-bit SIMD-0174 PQR operation. -/
def evalPqr64 (op : PqrOp) (dst rhs : Word64) : SbpfResult Word64 :=
  match op with
  | .lmul  => .ok (dst * rhs)
  | .uhmul => .ok (w64 ((dst.toNat * rhs.toNat) / (2 ^ 64)))
  | .shmul =>
      let prod : Int := dst.toInt * rhs.toInt
      let hi   : Int := prod / (2 ^ 64 : Int)
      .ok (BitVec.ofInt 64 hi)
  | .udiv  =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (w64 (dst.toNat / rhs.toNat))
  | .urem  =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (w64 (dst.toNat % rhs.toNat))
  | .sdiv  =>
      if rhs.toInt = 0 then .error .DivisionByZero
      else if dst.toInt = -(2 ^ 63 : Int) && rhs.toInt = -1 then .error .DivisionOverflow
      else .ok (BitVec.ofInt 64 (Int.tdiv dst.toInt rhs.toInt))
  | .srem  =>
      if rhs.toInt = 0 then .error .DivisionByZero
      else if dst.toInt = -(2 ^ 63 : Int) && rhs.toInt = -1 then .error .DivisionOverflow
      else .ok (BitVec.ofInt 64 (Int.tmod dst.toInt rhs.toInt))

/-- Evaluate a 32-bit SIMD-0174 PQR operation (zero-extended to 64 bits). -/
def evalPqr32 (op : PqrOp) (dst rhs : Word32) : SbpfResult Word64 :=
  match op with
  | .lmul  => .ok (zeroExtend32To64 (dst * rhs))
  | .uhmul => .ok (zeroExtend32To64 (w32 ((dst.toNat * rhs.toNat) / (2 ^ 32))))
  | .shmul =>
      let prod : Int := dst.toInt * rhs.toInt
      let hi   : Int := prod / (2 ^ 32 : Int)
      .ok (zeroExtend32To64 (BitVec.ofInt 32 hi))
  | .udiv  =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (zeroExtend32To64 (w32 (dst.toNat / rhs.toNat)))
  | .urem  =>
      if rhs.toNat = 0 then .error .DivisionByZero
      else .ok (zeroExtend32To64 (w32 (dst.toNat % rhs.toNat)))
  | .sdiv  =>
      if rhs.toInt = 0 then .error .DivisionByZero
      else if dst.toInt = -(2 ^ 31 : Int) && rhs.toInt = -1 then .error .DivisionOverflow
      else .ok (zeroExtend32To64 (BitVec.ofInt 32 (Int.tdiv dst.toInt rhs.toInt)))
  | .srem  =>
      if rhs.toInt = 0 then .error .DivisionByZero
      else if dst.toInt = -(2 ^ 31 : Int) && rhs.toInt = -1 then .error .DivisionOverflow
      else .ok (zeroExtend32To64 (BitVec.ofInt 32 (Int.tmod dst.toInt rhs.toInt)))

/-- Evaluate a 64-bit conditional jump predicate. -/
def evalJmpCond64 (cond : JmpCond) (a b : Word64) : Bool :=
  match cond with
  | .eq  => a == b
  | .gt  => a.toNat > b.toNat
  | .ge  => a.toNat ≥ b.toNat
  | .set => (a &&& b).toNat != 0
  | .ne  => a != b
  | .sgt => a.toInt > b.toInt
  | .sge => a.toInt ≥ b.toInt
  | .lt  => a.toNat < b.toNat
  | .le  => a.toNat ≤ b.toNat
  | .slt => a.toInt < b.toInt
  | .sle => a.toInt ≤ b.toInt

/-- Evaluate a 32-bit conditional jump predicate. -/
def evalJmpCond32 (cond : JmpCond) (a b : Word32) : Bool :=
  match cond with
  | .eq  => a == b
  | .gt  => a.toNat > b.toNat
  | .ge  => a.toNat ≥ b.toNat
  | .set => (a &&& b).toNat != 0
  | .ne  => a != b
  | .sgt => a.toInt > b.toInt
  | .sge => a.toInt ≥ b.toInt
  | .lt  => a.toNat < b.toNat
  | .le  => a.toNat ≤ b.toNat
  | .slt => a.toInt < b.toInt
  | .sle => a.toInt ≤ b.toInt

/-- Compute next PC after applying signed 16-bit relative offset `off` from `pc + 1`. -/
def jumpTarget (pc : Nat) (off : Word16) : SbpfResult Nat :=
  let next : Int := Int.ofNat (pc + 1) + off.toInt
  if next < 0 then .error (.PcOutOfBounds 0)
  else .ok next.toNat

/--
  Single deterministic small-step transition of the sBPF VM.
  Consumes at least 1 Compute Unit (`cuLeft' < cuLeft`) on every non-halted step.
-/
def step (fs : FeatureSet) (sys : SyscallHandler) (prog : Program) (st : VmState) : SbpfResult VmState :=
  if st.halted then
    .ok st
  else if st.cuLeft = 0 then
    .error .ExceededComputeBudget
  else
    let cu1 := st.cuLeft - 1
    match prog.instrs[st.pc]? with
    | none => .error (.PcOutOfBounds st.pc)
    | some ins =>
      match validateInstr fs ins with
      | .error e => .error e
      | .ok () =>
        match ins with
        | .alu64 op dst src =>
            match evalAlu64 op (st.regs.get dst) (evalSrc64 st.regs src) with
            | .error e => .error e
            | .ok res  => .ok { st with pc := st.pc + 1, regs := st.regs.set dst res, cuLeft := cu1 }
        | .alu32 op dst src =>
            match evalAlu32 op (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) with
            | .error e => .error e
            | .ok res  => .ok { st with pc := st.pc + 1, regs := st.regs.set dst res, cuLeft := cu1 }
        | .neg64 dst =>
            let res := 0 - st.regs.get dst
            .ok { st with pc := st.pc + 1, regs := st.regs.set dst res, cuLeft := cu1 }
        | .neg32 dst =>
            let res := zeroExtend32To64 (0 - trunc64To32 (st.regs.get dst))
            .ok { st with pc := st.pc + 1, regs := st.regs.set dst res, cuLeft := cu1 }
        | .hor64 dst imm =>
            let hi : Word64 := (zeroExtend32To64 imm) <<< 32
            let res := st.regs.get dst ||| hi
            .ok { st with pc := st.pc + 1, regs := st.regs.set dst res, cuLeft := cu1 }
        | .pqr64 op dst src =>
            match evalPqr64 op (st.regs.get dst) (evalSrc64 st.regs src) with
            | .error e => .error e
            | .ok res  => .ok { st with pc := st.pc + 1, regs := st.regs.set dst res, cuLeft := cu1 }
        | .pqr32 op dst src =>
            match evalPqr32 op (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) with
            | .error e => .error e
            | .ok res  => .ok { st with pc := st.pc + 1, regs := st.regs.set dst res, cuLeft := cu1 }
        | .lddw dst imm64 =>
            .ok { st with pc := st.pc + 1, regs := st.regs.set dst imm64, cuLeft := cu1 }
        | .load w dst base off =>
            let addr := st.regs.get base + signExtend16To64 off
            match st.mem.load addr w with
            | .error e  => .error e
            | .ok val   => .ok { st with pc := st.pc + 1, regs := st.regs.set dst val, cuLeft := cu1 }
        | .storeReg w base off src =>
            let addr := st.regs.get base + signExtend16To64 off
            match st.mem.store addr w (st.regs.get src) with
            | .error e  => .error e
            | .ok mem'  => .ok { st with pc := st.pc + 1, mem := mem', cuLeft := cu1 }
        | .storeImm w base off imm =>
            let addr := st.regs.get base + signExtend16To64 off
            match st.mem.store addr w (signExtend32To64 imm) with
            | .error e  => .error e
            | .ok mem'  => .ok { st with pc := st.pc + 1, mem := mem', cuLeft := cu1 }
        | .ja off =>
            match jumpTarget st.pc off with
            | .error e => .error e
            | .ok pc'  => .ok { st with pc := pc', cuLeft := cu1 }
        | .jmp64 cond dst src off =>
            let taken := evalJmpCond64 cond (st.regs.get dst) (evalSrc64 st.regs src)
            match (if taken then jumpTarget st.pc off else .ok (st.pc + 1)) with
            | .error e => .error e
            | .ok pc'  => .ok { st with pc := pc', cuLeft := cu1 }
        | .jmp32 cond dst src off =>
            let taken := evalJmpCond32 cond (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src)
            match (if taken then jumpTarget st.pc off else .ok (st.pc + 1)) with
            | .error e => .error e
            | .ok pc'  => .ok { st with pc := pc', cuLeft := cu1 }
        | .callImm targetPc =>
            if st.callStack.length ≥ fs.maxCallDepth then
              .error .CallDepthExceeded
            else
              let frame : CallFrame := {
                returnPc := st.pc + 1
                savedR6  := st.regs.r6
                savedR7  := st.regs.r7
                savedR8  := st.regs.r8
                savedR9  := st.regs.r9
                savedR10 := st.regs.r10
              }
              let newR10 :=
                if fs.dynamicStackFrames then st.regs.r10
                else st.regs.r10 + w64 STACK_FRAME_SIZE
              .ok {
                st with
                pc        := targetPc
                regs      := st.regs.set .r10 newR10
                callStack := frame :: st.callStack
                cuLeft    := cu1
              }
        | .callx r =>
            if st.callStack.length ≥ fs.maxCallDepth then
              .error .CallDepthExceeded
            else
              let targetPc := (st.regs.get r).toNat
              let frame : CallFrame := {
                returnPc := st.pc + 1
                savedR6  := st.regs.r6
                savedR7  := st.regs.r7
                savedR8  := st.regs.r8
                savedR9  := st.regs.r9
                savedR10 := st.regs.r10
              }
              let newR10 :=
                if fs.dynamicStackFrames then st.regs.r10
                else st.regs.r10 + w64 STACK_FRAME_SIZE
              .ok {
                st with
                pc        := targetPc
                regs      := st.regs.set .r10 newR10
                callStack := frame :: st.callStack
                cuLeft    := cu1
              }
        | .syscall id =>
            match sys id st.regs st.mem cu1 with
            | .error e => .error e
            | .ok (r0', mem', cu2) =>
                if cu2 > cu1 then
                  .error .ExceededComputeBudget
                else
                  .ok { st with pc := st.pc + 1, regs := st.regs.set .r0 r0', mem := mem', cuLeft := cu2 }
        | .exit =>
            match st.callStack with
            | [] =>
                .ok { st with halted := true, returnVal := st.regs.r0, cuLeft := cu1 }
            | frame :: rest =>
                let restoredRegs : RegFile := {
                  st.regs with
                  r6  := frame.savedR6
                  r7  := frame.savedR7
                  r8  := frame.savedR8
                  r9  := frame.savedR9
                  r10 := frame.savedR10
                }
                .ok { st with pc := frame.returnPc, regs := restoredRegs, callStack := rest, cuLeft := cu1 }

/-- Fuel-bounded deterministic multi-step execution of the sBPF VM. -/
def exec (fs : FeatureSet) (sys : SyscallHandler) (prog : Program) : Nat → VmState → SbpfResult VmState
  | 0, st =>
      if st.halted then .ok st else .error .ExceededComputeBudget
  | fuel + 1, st =>
      if st.halted then .ok st
      else
        match step fs sys prog st with
        | .error e => .error e
        | .ok st'  => exec fs sys prog fuel st'

end Solana.Sbpf
