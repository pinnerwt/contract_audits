/-
  Solana/FeatureGates.lean — sBPF Versions & Solana Mainnet Feature Gates

  Models the exact progression of Solana's sBPF virtual machine versions (V0..V3)
  and SIMD feature gates that alter instruction legality, stack frames, calling
  conventions, and arithmetic semantics.

  Every machine-code theorem in this repository is parameterized by `FeatureSet`
  so that consensus-critical differences across epochs or clients (Agave vs Firedancer)
  are made explicit and machine-checked.
-/

namespace Solana

/-- Solana sBPF ISA versions (matching Agave `solana_rbpf::program::SBPFVersion`). -/
inductive SbpfVersion where
  | v0  -- Legacy BPF / SBPFv0 (fixed 4KB frames, LDDW, NEG, legacy MUL/DIV/MOD)
  | v1  -- SIMD-0166: Dynamic stack frames (`add64 r10, imm`)
  | v2  -- SIMD-0173 & SIMD-0174: PQR arithmetic, HOR64_IMM, LDDW/NEG removed, CALLX src reg
  | v3  -- SIMD-0178 & SIMD-0179: Static syscalls, stricter ELF & bytecode separation
  deriving DecidableEq, Repr, Inhabited

namespace SbpfVersion

/-- Numeric rank of an sBPF version for monotonic feature-gate comparisons. -/
@[inline] def rank : SbpfVersion → Nat
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

instance : LE SbpfVersion where
  le a b := a.rank ≤ b.rank

instance : DecidableRel (α := SbpfVersion) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (a.rank ≤ b.rank))

end SbpfVersion

/--
  Active runtime feature gates affecting sBPF execution and Solana runtime rules.
  Decoupled from Rust/LLVM compiler versions: once an on-chain `.so` binary is fixed,
  only `FeatureSet` determines its operational semantics.
-/
structure FeatureSet where
  sbpfVersion                : SbpfVersion
  /-- SIMD-0166: Dynamic stack frames (program adjusts `r10` via `add64 r10, imm`). -/
  dynamicStackFrames         : Bool
  /-- SIMD-0174: Enable PQR class (`LMUL`, `UDIV`, `UREM`, `SDIV`, `SREM`, `UHMUL`, `SHMUL`). -/
  enablePqr                  : Bool
  /-- SIMD-0173: Remove `LDDW` (0x18); replace 64-bit immediate loading with `HOR64_IMM`. -/
  disableLddw                : Bool
  /-- SIMD-0174: Remove `NEG` (0x84 / 0x87) unary negation instructions. -/
  disableNeg                 : Bool
  /-- SIMD-0173: `CALLX` encodes target register in `src` (V2+) instead of `imm` (V0/V1). -/
  callxUsesSrcReg            : Bool
  /-- SIMD-0178: Static syscalls (separate internal calls from syscall hashes). -/
  staticSyscalls             : Bool
  /-- Strict ELF header & section bounds validation at deploy/load time. -/
  stricterElfValidation      : Bool
  /-- Maximum CPI call stack depth (Solana mainnet default = 4). -/
  maxCpiDepth                : Nat := 4
  /-- Maximum internal sBPF call-frame depth (Solana mainnet default = 64). -/
  maxCallDepth               : Nat := 64
  deriving DecidableEq, Repr, Inhabited

namespace FeatureSet

/-- Canonical `FeatureSet` derived from an `SbpfVersion` (matches `solana_rbpf`). -/
def ofVersion (v : SbpfVersion) : FeatureSet :=
  match v with
  | .v0 => {
      sbpfVersion           := .v0
      dynamicStackFrames    := false
      enablePqr             := false
      disableLddw           := false
      disableNeg            := false
      callxUsesSrcReg       := false
      staticSyscalls        := false
      stricterElfValidation := false
    }
  | .v1 => {
      sbpfVersion           := .v1
      dynamicStackFrames    := true
      enablePqr             := false
      disableLddw           := false
      disableNeg            := false
      callxUsesSrcReg       := false
      staticSyscalls        := false
      stricterElfValidation := false
    }
  | .v2 => {
      sbpfVersion           := .v2
      dynamicStackFrames    := true
      enablePqr             := true
      disableLddw           := true
      disableNeg            := true
      callxUsesSrcReg       := true
      staticSyscalls        := false
      stricterElfValidation := true
    }
  | .v3 => {
      sbpfVersion           := .v3
      dynamicStackFrames    := true
      enablePqr             := true
      disableLddw           := true
      disableNeg            := true
      callxUsesSrcReg       := true
      staticSyscalls        := true
      stricterElfValidation := true
    }

/-- Standard V0 feature set (legacy mainnet programs). -/
abbrev v0 : FeatureSet := ofVersion .v0
/-- Standard V1 feature set (dynamic stack frames). -/
abbrev v1 : FeatureSet := ofVersion .v1
/-- Standard V2 feature set (PQR + no LDDW/NEG). -/
abbrev v2 : FeatureSet := ofVersion .v2
/-- Standard V3 feature set (static syscalls). -/
abbrev v3 : FeatureSet := ofVersion .v3

/--
  Consistency predicate: a `FeatureSet` conforms to the official SIMD version ladder
  (no impossible half-upgraded combination unless explicitly testing consensus edge cases).
-/
def isCanonical (fs : FeatureSet) : Prop :=
  fs = ofVersion fs.sbpfVersion

end FeatureSet

end Solana
