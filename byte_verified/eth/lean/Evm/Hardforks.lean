/-
  Evm/Hardforks.lean — Ethereum EVM Hardforks & EIP Feature Configuration

  Models the exact progression of Ethereum EVM hardforks (Frontier..Prague/Pectra)
  and consensus-critical EIPs that alter opcode legality, storage/transient-storage
  semantics, `SELFDESTRUCT` behavior, and EOA delegation (`EIP-7702`).

  Every machine-code theorem in this repository is parameterized by `HardforkConfig`
  so that fork-dependent and L2-divergent EVM behavior is explicit and machine-checked.
-/

namespace Evm

/-- Ethereum EVM hardfork progression. -/
inductive Hardfork where
  | frontier
  | byzantium      -- EIP-214 STATICCALL, EIP-140 REVERT
  | constantinople -- EIP-145 SHL/SHR/SAR, EIP-1014 CREATE2
  | london         -- EIP-1559 BASEFEE, EIP-3529 refund cap
  | shanghai       -- EIP-3855 PUSH0
  | cancun         -- EIP-1153 TLOAD/TSTORE, EIP-6780 SELFDESTRUCT restriction, EIP-4844 BLOBBASEFEE
  | prague         -- EIP-7702 Set EOA account code (Pectra)
  deriving DecidableEq, Repr, Inhabited

namespace Hardfork

@[inline] def rank : Hardfork → Nat
  | .frontier       => 0
  | .byzantium      => 1
  | .constantinople => 2
  | .london         => 3
  | .shanghai       => 4
  | .cancun         => 5
  | .prague         => 6

instance : LE Hardfork where
  le a b := a.rank ≤ b.rank

instance : DecidableRel (α := Hardfork) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (a.rank ≤ b.rank))

end Hardfork

/--
  Active EVM hardfork feature flags affecting bytecode execution and runtime rules.
  Decoupled from Solidity/Vyper compiler versions: once deployed bytecode is fixed,
  only `HardforkConfig` determines its operational semantics.
-/
structure HardforkConfig where
  hardfork              : Hardfork
  /-- EIP-214: `STATICCALL` forbids state modifications (SSTORE, TSTORE, LOG, SELFDESTRUCT). -/
  enableStaticCall      : Bool
  /-- EIP-145: Native bitwise shift opcodes `SHL`, `SHR`, `SAR`. -/
  enableBitwiseShifts   : Bool
  /-- EIP-3855: `PUSH0` (0x5f) pushes 0 onto stack for 2 gas. -/
  enablePush0           : Bool
  /-- EIP-1153: Transient storage `TLOAD` (0x5c) and `TSTORE` (0x5d). -/
  enableTransientStore  : Bool
  /-- EIP-6780: `SELFDESTRUCT` only deletes code/storage if created in same tx. -/
  restrictSelfDestruct  : Bool
  /-- EIP-7702: EOAs may delegate execution to a contract via `0xef0100 || address`. -/
  enableEip7702         : Bool
  /-- EVM maximum stack depth (Yellow Paper = 1024). -/
  maxStackDepth         : Nat := 1024
  /-- EVM maximum call depth (Yellow Paper = 1024). -/
  maxCallDepth          : Nat := 1024
  deriving DecidableEq, Repr, Inhabited

namespace HardforkConfig

def ofHardfork (hf : Hardfork) : HardforkConfig :=
  match hf with
  | .frontier => {
      hardfork             := .frontier
      enableStaticCall     := false
      enableBitwiseShifts  := false
      enablePush0          := false
      enableTransientStore := false
      restrictSelfDestruct := false
      enableEip7702        := false
    }
  | .byzantium => {
      hardfork             := .byzantium
      enableStaticCall     := true
      enableBitwiseShifts  := false
      enablePush0          := false
      enableTransientStore := false
      restrictSelfDestruct := false
      enableEip7702        := false
    }
  | .constantinople => {
      hardfork             := .constantinople
      enableStaticCall     := true
      enableBitwiseShifts  := true
      enablePush0          := false
      enableTransientStore := false
      restrictSelfDestruct := false
      enableEip7702        := false
    }
  | .london => {
      hardfork             := .london
      enableStaticCall     := true
      enableBitwiseShifts  := true
      enablePush0          := false
      enableTransientStore := false
      restrictSelfDestruct := false
      enableEip7702        := false
    }
  | .shanghai => {
      hardfork             := .shanghai
      enableStaticCall     := true
      enableBitwiseShifts  := true
      enablePush0          := true
      enableTransientStore := false
      restrictSelfDestruct := false
      enableEip7702        := false
    }
  | .cancun => {
      hardfork             := .cancun
      enableStaticCall     := true
      enableBitwiseShifts  := true
      enablePush0          := true
      enableTransientStore := true
      restrictSelfDestruct := true
      enableEip7702        := false
    }
  | .prague => {
      hardfork             := .prague
      enableStaticCall     := true
      enableBitwiseShifts  := true
      enablePush0          := true
      enableTransientStore := true
      restrictSelfDestruct := true
      enableEip7702        := true
    }

abbrev london   : HardforkConfig := ofHardfork .london
abbrev shanghai : HardforkConfig := ofHardfork .shanghai
abbrev cancun   : HardforkConfig := ofHardfork .cancun
abbrev prague   : HardforkConfig := ofHardfork .prague

def isCanonical (cfg : HardforkConfig) : Prop :=
  cfg = ofHardfork cfg.hardfork

end HardforkConfig

end Evm
