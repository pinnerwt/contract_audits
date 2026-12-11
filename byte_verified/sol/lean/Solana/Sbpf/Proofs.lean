/-
  Solana/Sbpf/Proofs.lean — Machine-Checked sBPF VM, Feature-Gate & PCC Soundness Proofs

  Proves the foundational theorems of the Solana sBPF layer (0 `sorry`):
    1. VM Determinism (`step_deterministic`, `exec_deterministic`)
    2. Compute Unit Strict Monotonicity (`step_cu_decreases`)
    3. Rodata Immutability across arbitrary execution (`step_preserves_rodata`, `exec_preserves_rodata`)
    4. Feature-Gate Divergence Proofs:
       - `lddw_allowed_v0_rejected_v2` (SIMD-0173)
       - `neg64_allowed_v0_rejected_v2` (SIMD-0174)
       - `pqr_rejected_v0_allowed_v2` (SIMD-0174)
       - `dynamic_stack_r10_rejected_v0_allowed_v1` (SIMD-0166)
       - `sdiv_int_min_neg_one_traps` (SIMD-0174 signed division overflow trap)
    5. Proof-Carrying Code (PCC) Theorem Reuse:
       - `VerifiedCodeSpec`: a Hoare-style specification indexed by `(codeDigest, FeatureSet)`
       - `verified_spec_reusable`: any two programs with identical machine code & `FeatureSet`
         automatically inherit the proven specification without re-proving!
    6. Machine-Code Refinement Demo (Checked vs Wrapping `ADD64`):
       - Concrete sBPF bytecode sequence proving that `ADD64` wraps silently (Rust `release`
         without `overflow-checks = true`), whereas an explicit `ADD64` + `JLT` overflow guard
         refines exact mathematical checked addition!
-/

import Solana.FeatureGates
import Solana.Sbpf.Types
import Solana.Sbpf.Opcode
import Solana.Sbpf.Memory
import Solana.Sbpf.Semantics

namespace Solana.Sbpf.Proofs

/-! ### 1. VM Determinism -/

/-- Single-step execution is a pure mathematical function (zero nondeterminism). -/
theorem step_deterministic (fs : FeatureSet) (sys : SyscallHandler) (prog : Program) (st : VmState)
    {r1 r2 : SbpfResult VmState}
    (h1 : step fs sys prog st = r1) (h2 : step fs sys prog st = r2) :
    r1 = r2 :=
  h1.symm.trans h2

/-- Multi-step execution is deterministic across all fuel bounds. -/
theorem exec_deterministic (fs : FeatureSet) (sys : SyscallHandler) (prog : Program) (fuel : Nat) (st : VmState)
    {r1 r2 : SbpfResult VmState}
    (h1 : exec fs sys prog fuel st = r1) (h2 : exec fs sys prog fuel st = r2) :
    r1 = r2 :=
  h1.symm.trans h2

/-! ### 2. Compute Unit Monotonicity (Guaranteed Bounded Termination) -/

/-- Every non-halted successful sBPF step strictly decreases `cuLeft`. -/
theorem step_cu_decreases {fs : FeatureSet} {sys : SyscallHandler} {prog : Program}
    {st st' : VmState}
    (hnh : st.halted = false)
    (h   : step fs sys prog st = .ok st') :
    st'.cuLeft < st.cuLeft := by
  unfold step at h
  simp [hnh] at h
  split at h
  · cases h
  · rename_i hcu
    cases hpc : prog.instrs[st.pc]? with
    | none => simp [hpc] at h
    | some ins =>
        simp [hpc] at h
        cases hval : validateInstr fs ins with
        | error e => simp [hval] at h
        | ok u =>
            simp [hval] at h
            cases ins with
            | alu64 op dst src =>
                cases he : evalAlu64 op (st.regs.get dst) (evalSrc64 st.regs src) <;> simp [he] at h
                subst h; dsimp; omega
            | alu32 op dst src =>
                cases he : evalAlu32 op (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) <;> simp [he] at h
                subst h; dsimp; omega
            | neg64 dst =>
                cases h; dsimp; omega
            | neg32 dst =>
                cases h; dsimp; omega
            | hor64 dst imm =>
                cases h; dsimp; omega
            | pqr64 op dst src =>
                cases he : evalPqr64 op (st.regs.get dst) (evalSrc64 st.regs src) <;> simp [he] at h
                subst h; dsimp; omega
            | pqr32 op dst src =>
                cases he : evalPqr32 op (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) <;> simp [he] at h
                subst h; dsimp; omega
            | lddw dst imm64 =>
                cases h; dsimp; omega
            | load w dst base off =>
                cases hl : st.mem.load (st.regs.get base + signExtend16To64 off) w <;> simp [hl] at h
                subst h; dsimp; omega
            | storeReg w base off src =>
                cases hs : st.mem.store (st.regs.get base + signExtend16To64 off) w (st.regs.get src) <;> simp [hs] at h
                subst h; dsimp; omega
            | storeImm w base off imm =>
                cases hs : st.mem.store (st.regs.get base + signExtend16To64 off) w (signExtend32To64 imm) <;> simp [hs] at h
                subst h; dsimp; omega
            | ja off =>
                cases hj : jumpTarget st.pc off <;> simp [hj] at h
                subst h; dsimp; omega
            | jmp64 cond dst src off =>
                cases hj : (if evalJmpCond64 cond (st.regs.get dst) (evalSrc64 st.regs src) then jumpTarget st.pc off else .ok (st.pc + 1)) <;> simp [hj] at h
                subst h; dsimp; omega
            | jmp32 cond dst src off =>
                cases hj : (if evalJmpCond32 cond (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) then jumpTarget st.pc off else .ok (st.pc + 1)) <;> simp [hj] at h
                subst h; dsimp; omega
            | callImm targetPc =>
                by_cases hcd : st.callStack.length ≥ fs.maxCallDepth <;> simp [hcd] at h
                subst h; dsimp; omega
            | callx r =>
                by_cases hcd : st.callStack.length ≥ fs.maxCallDepth <;> simp [hcd] at h
                subst h; dsimp; omega
            | syscall id =>
                cases hsys : sys id st.regs st.mem (st.cuLeft - 1) with
                | error e => simp [hsys] at h
                | ok res =>
                    rcases res with ⟨r0', mem', cu2⟩
                    simp [hsys] at h
                    by_cases hgt : cu2 > st.cuLeft - 1 <;> simp [hgt] at h
                    subst h; dsimp; omega
            | exit =>
                cases hcs : st.callStack <;> simp [hcs] at h <;> (subst h; dsimp; omega)

/-! ### 3. Rodata Immutability Across Multi-Step Execution -/

/-- A syscall handler is rodata-safe if it never mutates `mem.rodata`. -/
def SyscallPreservesRodata (sys : SyscallHandler) : Prop :=
  ∀ id regs mem cu r0' mem' cu',
    sys id regs mem cu = .ok (r0', mem', cu') → mem'.rodata = mem.rodata

/-- `noSyscalls` trivially preserves `rodata`. -/
theorem noSyscalls_preserves_rodata : SyscallPreservesRodata noSyscalls := by
  intro id regs mem cu r0' mem' cu' h
  cases h

/-- Single-step execution preserves `mem.rodata` for any rodata-safe syscall handler. -/
theorem step_preserves_rodata {fs : FeatureSet} {sys : SyscallHandler} {prog : Program}
    {st st' : VmState}
    (hsysSafe : SyscallPreservesRodata sys)
    (h : step fs sys prog st = .ok st') :
    st'.mem.rodata = st.mem.rodata := by
  unfold step at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases hpc : prog.instrs[st.pc]? with
      | none => simp [hpc] at h
      | some ins =>
          simp [hpc] at h
          cases hval : validateInstr fs ins with
          | error e => simp [hval] at h
          | ok u =>
              simp [hval] at h
              cases ins with
              | alu64 op dst src =>
                  cases he : evalAlu64 op (st.regs.get dst) (evalSrc64 st.regs src) <;> simp [he] at h
                  subst h; rfl
              | alu32 op dst src =>
                  cases he : evalAlu32 op (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) <;> simp [he] at h
                  subst h; rfl
              | neg64 dst => cases h; rfl
              | neg32 dst => cases h; rfl
              | hor64 dst imm => cases h; rfl
              | pqr64 op dst src =>
                  cases he : evalPqr64 op (st.regs.get dst) (evalSrc64 st.regs src) <;> simp [he] at h
                  subst h; rfl
              | pqr32 op dst src =>
                  cases he : evalPqr32 op (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) <;> simp [he] at h
                  subst h; rfl
              | lddw dst imm64 => cases h; rfl
              | load w dst base off =>
                  cases hl : st.mem.load (st.regs.get base + signExtend16To64 off) w <;> simp [hl] at h
                  subst h; rfl
              | storeReg w base off src =>
                  cases hs : st.mem.store (st.regs.get base + signExtend16To64 off) w (st.regs.get src) <;> simp [hs] at h
                  subst h
                  exact Memory.store_preserves_rodata hs
              | storeImm w base off imm =>
                  cases hs : st.mem.store (st.regs.get base + signExtend16To64 off) w (signExtend32To64 imm) <;> simp [hs] at h
                  subst h
                  exact Memory.store_preserves_rodata hs
              | ja off =>
                  cases hj : jumpTarget st.pc off <;> simp [hj] at h
                  subst h; rfl
              | jmp64 cond dst src off =>
                  cases hj : (if evalJmpCond64 cond (st.regs.get dst) (evalSrc64 st.regs src) then jumpTarget st.pc off else .ok (st.pc + 1)) <;> simp [hj] at h
                  subst h; rfl
              | jmp32 cond dst src off =>
                  cases hj : (if evalJmpCond32 cond (trunc64To32 (st.regs.get dst)) (evalSrc32 st.regs src) then jumpTarget st.pc off else .ok (st.pc + 1)) <;> simp [hj] at h
                  subst h; rfl
              | callImm targetPc =>
                  by_cases hcd : st.callStack.length ≥ fs.maxCallDepth <;> simp [hcd] at h
                  subst h; rfl
              | callx r =>
                  by_cases hcd : st.callStack.length ≥ fs.maxCallDepth <;> simp [hcd] at h
                  subst h; rfl
              | syscall id =>
                  cases hsys : sys id st.regs st.mem (st.cuLeft - 1) with
                  | error e => simp [hsys] at h
                  | ok res =>
                      rcases res with ⟨r0', mem', cu2⟩
                      simp [hsys] at h
                      by_cases hgt : cu2 > st.cuLeft - 1 <;> simp [hgt] at h
                      subst h
                      exact hsysSafe id st.regs st.mem (st.cuLeft - 1) r0' mem' cu2 hsys
              | exit =>
                  cases hcs : st.callStack <;> simp [hcs] at h <;> (subst h; rfl)

/-- Multi-step execution preserves `mem.rodata` for any fuel bound. -/
theorem exec_preserves_rodata {fs : FeatureSet} {sys : SyscallHandler} {prog : Program}
    (hsysSafe : SyscallPreservesRodata sys) :
    ∀ fuel st st', exec fs sys prog fuel st = .ok st' → st'.mem.rodata = st.mem.rodata := by
  intro fuel
  induction fuel with
  | zero =>
      intro st st' h
      unfold exec at h
      split at h
      · cases h; rfl
      · cases h
  | succ n ih =>
      intro st st' h
      unfold exec at h
      split at h
      · cases h; rfl
      · cases hstep : step fs sys prog st with
        | error e => simp [hstep] at h
        | ok st1  =>
            simp [hstep] at h
            have h1 := step_preserves_rodata hsysSafe hstep
            have h2 := ih st1 st' h
            exact h2.trans h1

/-! ### 4. Feature-Gate Soundness & Consensus Divergence Theorems -/

/-- SIMD-0173: `LDDW` is legal in SBPFv0 but rejected in SBPFv2. -/
theorem lddw_allowed_v0_rejected_v2 (imm : Word64) :
    validateInstr FeatureSet.v0 (.lddw .r1 imm) = .ok () ∧
    ∃ msg, validateInstr FeatureSet.v2 (.lddw .r1 imm) = .error (.UnsupportedInstruction msg) := by
  constructor
  · rfl
  · exact ⟨_, rfl⟩

/-- SIMD-0174: `NEG64` is legal in SBPFv0 but rejected in SBPFv2. -/
theorem neg64_allowed_v0_rejected_v2 :
    validateInstr FeatureSet.v0 (.neg64 .r1) = .ok () ∧
    ∃ msg, validateInstr FeatureSet.v2 (.neg64 .r1) = .error (.UnsupportedInstruction msg) := by
  constructor
  · rfl
  · exact ⟨_, rfl⟩

/-- SIMD-0174: PQR `sdiv` is rejected in SBPFv0 but legal in SBPFv2. -/
theorem pqr_rejected_v0_allowed_v2 :
    (∃ msg, validateInstr FeatureSet.v0 (.pqr64 .sdiv .r1 (.reg .r2)) = .error (.UnsupportedInstruction msg)) ∧
    validateInstr FeatureSet.v2 (.pqr64 .sdiv .r1 (.reg .r2)) = .ok () := by
  constructor
  · exact ⟨_, rfl⟩
  · rfl

/-- SIMD-0166: Dynamic stack frame adjustment (`add64 r10, imm`) is rejected in V0 and allowed in V1+. -/
theorem dynamic_stack_r10_rejected_v0_allowed_v1 (imm : Word32) :
    validateInstr FeatureSet.v0 (.alu64 .add .r10 (.imm imm)) = .error .WriteToFramePointer ∧
    validateInstr FeatureSet.v1 (.alu64 .add .r10 (.imm imm)) = .ok () := by
  constructor <;> rfl

/-- SIMD-0174: Signed 64-bit `SDIV` traps with `.DivisionOverflow` on `INT64_MIN / -1`. -/
theorem sdiv_int_min_neg_one_traps :
    evalPqr64 .sdiv (BitVec.ofInt 64 (-(2 ^ 63 : Int))) (BitVec.ofInt 64 (-1)) = .error .DivisionOverflow := by
  rfl

/-! ### 5. Proof-Carrying Code (PCC): Content-Addressed Machine-Code Theorem Reuse -/

/--
  A machine-checked Hoare specification pinned to an exact `(instrs, codeDigest, FeatureSet)`.
  Once proven for a deployed `.so` program (e.g. SPL Token `transfer` or a shared math kernel),
  ANY protocol invoking the exact same machine code under the same `FeatureSet` can reuse
  `sound` directly — with zero dependence on Rust or LLVM compiler versions.
-/
structure VerifiedCodeSpec (fs : FeatureSet) (sys : SyscallHandler) where
  prog   : Program
  pre    : VmState → Prop
  post   : VmState → VmState → Prop
  fuel   : Nat
  sound  : ∀ st, pre st → ∃ st', exec fs sys prog fuel st = .ok st' ∧ post st st'

/--
  **Theorem (Content-Addressed Reuse)**:
  If another program `prog'` has the exact same machine instructions (`prog'.instrs = spec.prog.instrs`),
  then `spec`'s machine-checked Hoare theorem holds identically for `prog'` under the same `FeatureSet`.
-/
theorem verified_spec_reusable {fs : FeatureSet} {sys : SyscallHandler}
    (spec : VerifiedCodeSpec fs sys) (prog' : Program)
    (hSameCode : prog'.instrs = spec.prog.instrs) :
    ∀ st, spec.pre st → ∃ st', exec fs sys prog' spec.fuel st = .ok st' ∧ spec.post st st' := by
  intro st hpre
  obtain ⟨st', hexec, hpost⟩ := spec.sound st hpre
  refine ⟨st', ?_, hpost⟩
  -- `exec` depends only on `prog.instrs`, not `prog.codeDigest`
  have hEq : ∀ f s, exec fs sys prog' f s = exec fs sys spec.prog f s := by
    intro f
    induction f with
    | zero => intro s; rfl
    | succ n ih =>
        intro s
        unfold exec
        split
        · rfl
        · have hstep : step fs sys prog' s = step fs sys spec.prog s := by
            unfold step
            rw [hSameCode]
          rw [hstep]
          cases step fs sys spec.prog s with
          | error e => rfl
          | ok s1   => exact ih s1
  rw [hEq]
  exact hexec

/-! ### 6. Machine-Code Refinement Demo: Wrapping `ADD64` vs Checked `ADD64` -/

/--
  Raw sBPF program compiled WITHOUT `overflow-checks = true` (default `cargo build-sbf` release):
    0: `mov64 r0, r1`
    1: `add64 r0, r2`
    2: `exit`
-/
def progWrappingAdd : Program := {
  codeDigest := 0xA001
  instrs := #[
    .alu64 .mov .r0 (.reg .r1),
    .alu64 .add .r0 (.reg .r2),
    .exit
  ]
}

/--
  Raw sBPF program compiled WITH checked overflow guard (`u64::checked_add`):
    0: `mov64 r0, r1`
    1: `add64 r0, r2`
    2: `jlt r0, r1, +1`   -- if `r0 < r1` (unsigned wrap!), jump to error path (pc = 4)
    3: `exit`             -- success: `r0 = r1 + r2` with NO overflow
    4: `mov64 r0, 0`      -- overflow sentinel (or panic/abort in real Rust)
    5: `exit`
-/
def progCheckedAdd : Program := {
  codeDigest := 0xA002
  instrs := #[
    .alu64 .mov .r0 (.reg .r1),
    .alu64 .add .r0 (.reg .r2),
    .jmp64 .lt  .r0 (.reg .r1) (BitVec.ofNat 16 1),
    .exit,
    .alu64 .mov .r0 (.imm (w32 0)),
    .exit
  ]
}

/--
  **Counterexample Proof (Silent Overflow in Wrapping sBPF)**:
  For `r1 = 2^64 - 1`, `r2 = 1`, `progWrappingAdd` succeeds with `returnVal = 0`!
  This is the exact bug class when a Solana crate omits `overflow-checks = true` in `Cargo.toml`.
-/
theorem wrapping_add_silent_overflow_counterexample :
    let st0 : VmState := {
      pc     := 0
      regs   := { r1 := w64 (2 ^ 64 - 1), r2 := w64 1 }
      mem    := Memory.init 0 0
      cuLeft := 10
    }
    ∃ st', exec FeatureSet.v2 noSyscalls progWrappingAdd 10 st0 = .ok st' ∧
           st'.halted = true ∧ st'.returnVal = w64 0 := by
  refine ⟨_, rfl, rfl, rfl⟩

/--
  **Machine-Code Refinement Proof (Bitvector Soundness)**:
  For ANY 64-bit `a, b : Word64`, unsigned addition wraps (`(a + b).toNat < a.toNat`)
  if and only if the exact mathematical sum overflows 64 bits (`a.toNat + b.toNat ≥ 2^64`).
  Proved directly over exact 64-bit bitvectors!
-/
theorem add64_wrap_iff_overflow (a b : Word64) :
    (a + b).toNat < a.toNat ↔ a.toNat + b.toNat ≥ 2 ^ 64 := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hsum : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  rw [hsum]
  omega

/--
  **End-to-End Machine-Code Theorem**:
  For ANY non-overflowing 64-bit inputs `a, b` (`a.toNat + b.toNat < 2^64`),
  `progCheckedAdd` halts with `returnVal.toNat = a.toNat + b.toNat` (exact mathematical sum!).
-/
theorem checked_add_refines_nat_add (a b : Word64) (hNoOv : a.toNat + b.toNat < 2 ^ 64)
    (mem : Memory) (cu : Nat) (hcu : cu ≥ 5) :
    let st0 : VmState := {
      pc     := 0
      regs   := { r1 := a, r2 := b }
      mem    := mem
      cuLeft := cu
    }
    ∃ st', exec FeatureSet.v2 noSyscalls progCheckedAdd 10 st0 = .ok st' ∧
           st'.halted = true ∧ st'.returnVal.toNat = a.toNat + b.toNat := by
  have hNotWrap : ¬ ((a + b).toNat < a.toNat) := by
    intro hlt
    have := (add64_wrap_iff_overflow a b).mp hlt
    omega
  have hcu0 : cu ≠ 0 := by omega
  have hcu1 : cu - 1 ≠ 0 := by omega
  have hcu2 : cu - 1 - 1 ≠ 0 := by omega
  have hcu3 : cu - 1 - 1 - 1 ≠ 0 := by omega
  have hExact : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hNoOv
  have hi0 : progCheckedAdd.instrs[0]? = some (.alu64 .mov .r0 (.reg .r1)) := rfl
  have hi1 : progCheckedAdd.instrs[1]? = some (.alu64 .add .r0 (.reg .r2)) := rfl
  have hi2 : progCheckedAdd.instrs[2]? = some (.jmp64 .lt .r0 (.reg .r1) (BitVec.ofNat 16 1)) := rfl
  have hi3 : progCheckedAdd.instrs[3]? = some .exit := rfl
  let st0 : VmState := { pc := 0, regs := { r1 := a, r2 := b }, mem := mem, cuLeft := cu }
  let st1 : VmState := { pc := 1, regs := { r0 := a, r1 := a, r2 := b }, mem := mem, cuLeft := cu - 1 }
  let st2 : VmState := { pc := 2, regs := { r0 := a + b, r1 := a, r2 := b }, mem := mem, cuLeft := cu - 1 - 1 }
  let st3 : VmState := { pc := 3, regs := { r0 := a + b, r1 := a, r2 := b }, mem := mem, cuLeft := cu - 1 - 1 - 1 }
  let st4 : VmState := { pc := 3, regs := { r0 := a + b, r1 := a, r2 := b }, mem := mem, cuLeft := cu - 1 - 1 - 1 - 1, callStack := [], halted := true, returnVal := a + b }
  have hs0 : step FeatureSet.v2 noSyscalls progCheckedAdd st0 = .ok st1 := by
    unfold step
    dsimp only [st0, st1]
    rw [ite_eq_right (by decide), ite_eq_right hcu0, hi0]
    rfl
  have hs1 : step FeatureSet.v2 noSyscalls progCheckedAdd st1 = .ok st2 := by
    unfold step
    dsimp only [st1, st2]
    rw [ite_eq_right (by decide), ite_eq_right hcu1, hi1]
    rfl
  have hs2 : step FeatureSet.v2 noSyscalls progCheckedAdd st2 = .ok st3 := by
    unfold step
    dsimp only [st2, st3]
    rw [ite_eq_right (by decide), ite_eq_right hcu2, hi2]
    have hMod : ¬ ((a.toNat + b.toNat) % 18446744073709551616 < a.toNat) := by omega
    simp [validateInstr, evalJmpCond64, evalSrc64, RegFile.get, hMod]
  have hs3 : step FeatureSet.v2 noSyscalls progCheckedAdd st3 = .ok st4 := by
    unfold step
    dsimp only [st3, st4]
    rw [ite_eq_right (by decide), ite_eq_right hcu3, hi3]
    rfl
  refine ⟨st4, ?_, rfl, hExact⟩
  change exec FeatureSet.v2 noSyscalls progCheckedAdd 10 st0 = .ok st4
  unfold exec
  simp only [st0, hs0]
  unfold exec
  simp only [st1, hs1]
  unfold exec
  simp only [st2, hs2]
  unfold exec
  simp only [st3, hs3]
  unfold exec
  rfl

end Solana.Sbpf.Proofs
