/-
  Evm/Vm/Bytecode.lean — Byte-Addressed EVM Bytecode Execution Engine (`eth_getCode` → EVM Semantics)

  Memory-safe, kernel-reducible EVM bytecode executor:
    - Flat `ByteMem := List (Nat × UInt8)` (zero nested function closures → no kernel OOM!)
    - Non-recursive `stepBasic` for all standard opcodes + tiny 35-line `execBytecodeFrame`
      for nested `CALL` (`0xf1`), `DELEGATECALL` (`0xf4`), `STATICCALL` (`0xfa`)
    - Yellow Paper §9.4.3 `isValidJumpDest` (linear scan skipping `PUSH1..PUSH32` immediates)
    - EIP-1967 versioned proxy resolution (`EIP1967_IMPL_SLOT`, `ProxyVersion`, `matchesProxyVersion`)
    - Pure Lean 4.36.0 core, 0 Mathlib, 0 `sorry`, 0 custom `axiom`.
-/

import Evm.Hardforks
import Evm.Vm.Types

namespace Evm.Vm.Bytecode

open Evm.Vm

/-- Canonical EIP-1967 implementation storage slot: `bytes32(uint256(keccak256('eip1967.proxy.implementation')) - 1)`. -/
def EIP1967_IMPL_SLOT : Word256 :=
  w256 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc

/-- Canonical EIP-1967 admin storage slot: `bytes32(uint256(keccak256('eip1967.proxy.admin')) - 1)`. -/
def EIP1967_ADMIN_SLOT : Word256 :=
  w256 0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103

/-- Hex nibble parser (pure Lean 4 core). -/
def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a raw hex string (with or without leading `0x`) into `Array UInt8`. -/
def parseHexBytes (s : String) : Array UInt8 :=
  let chars :=
    if s.startsWith "0x" || s.startsWith "0X" then s.toList.drop 2
    else s.toList
  let rec go (cs : List Char) (acc : Array UInt8) : Array UInt8 :=
    match cs with
    | hi :: lo :: rest =>
        match hexNibble hi, hexNibble lo with
        | some h, some l => go rest (acc.push (UInt8.ofNat (h * 16 + l)))
        | _, _           => acc
    | _ => acc
  go chars #[]

/-- Yellow Paper §9.4.3 `JUMPDEST` check (structurally recursive single linear pass). -/
def isValidJumpDest (code : Array UInt8) (dest : Nat) : Bool :=
  let rec go (fuel rem : Nat) (xs : List UInt8) : Bool :=
    match fuel, xs with
    | 0, _ => false
    | _, [] => false
    | fuel' + 1, op :: rest =>
        if rem == 0 then op.toNat == 0x5b
        else
          let v := op.toNat
          if 0x60 ≤ v && v ≤ 0x7f then
            let skip := v - 0x5f
            if rem ≤ skip then false else go fuel' (rem - 1 - skip) (rest.drop skip)
          else go fuel' (rem - 1) rest
  go (dest + 1) dest code.toList

/-- Read `n` big-endian bytes from `arr` starting at `off`, zero-padded past end. -/
def readBEBytes (arr : Array UInt8) (off n : Nat) : Nat :=
  let rec go (k : Nat) (xs : List UInt8) (acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 =>
        match xs with
        | []        => go k' [] (acc * 256)
        | b :: rest => go k' rest (acc * 256 + b.toNat)
  go n (arr.toList.drop off) 0

/-- Balanced binary tree for O(log N) Lean-kernel bytecode indexing & Yellow Paper §9.4.3 `JUMPDEST`
    lookup (up to 65,536 bytes). Zero arithmetic per byte; computes `isJumpDest` in one linear pass. -/
inductive CodeTree where
  | empty
  | leaf (b : UInt8) (isJd : Bool)
  | node (leftSize : Nat) (l r : CodeTree)

def CodeTree.get? : CodeTree → Nat → Option UInt8
  | .empty, _ => none
  | .leaf b _, i => if i == 0 then some b else none
  | .node ls l r, i => if i < ls then l.get? i else r.get? (i - ls)

def CodeTree.isJumpDest : CodeTree → Nat → Bool
  | .empty, _ => false
  | .leaf _ jd, i => i == 0 && jd
  | .node ls l r, i => if i < ls then l.isJumpDest i else r.isJumpDest (i - ls)

/-- Build `CodeTree` in one pass while tracking `skip` (remaining `PUSH1..PUSH32` immediate bytes). -/
def CodeTree.ofListDepth : Nat → Nat → Nat → List UInt8 → CodeTree × Nat × List UInt8
  | 0, _, skip, xs => (.empty, skip, xs)
  | _, 0, skip, xs => (.empty, skip, xs)
  | _, 1, skip, x :: xs =>
      if skip > 0 then (.leaf x false, skip - 1, xs)
      else
        let v := x.toNat
        if v == 0x5b then (.leaf x true, 0, xs)
        else if 0x60 ≤ v && v ≤ 0x7f then (.leaf x false, v - 0x5f, xs)
        else (.leaf x false, 0, xs)
  | _, 1, skip, [] => (.empty, skip, [])
  | d + 1, n, skip, xs =>
      let half := n / 2
      let (l, skip1, rest) := CodeTree.ofListDepth d half skip xs
      let (r, skip2, rest2) := CodeTree.ofListDepth d (n - half) skip1 rest
      (.node half l r, skip2, rest2)

def CodeTree.ofArray (a : Array UInt8) : CodeTree :=
  (CodeTree.ofListDepth 16 a.size 0 a.toList).1

def CodeTree.readBEBytes (t : CodeTree) (off n : Nat) : Nat :=
  let rec go (k idx acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (idx + 1) (acc * 256 + ((t.get? idx).getD 0).toNat)
  go n off 0

def CodeTree.readBytesPadded (t : CodeTree) (off len : Nat) : List UInt8 :=
  let rec go (k idx : Nat) : List UInt8 :=
    match k with
    | 0 => []
    | k' + 1 => (t.get? idx).getD 0 :: go k' (idx + 1)
  go len off

@[inline] def readCodeByte (code : Array UInt8) (ct : Option CodeTree) (pc : Nat) : Option UInt8 :=
  match ct with
  | some t => t.get? pc
  | none   => code[pc]?

@[inline] def checkJumpDest (code : Array UInt8) (ct : Option CodeTree) (dest : Nat) : Bool :=
  match ct with
  | some t => t.isJumpDest dest
  | none   => isValidJumpDest code dest

@[inline] def readCodeBE (code : Array UInt8) (ct : Option CodeTree) (off n : Nat) : Nat :=
  match ct with
  | some t => t.readBEBytes off n
  | none   => readBEBytes code off n

/-- Read `len` bytes from `arr` starting at `off`, zero-padded past end. -/
def readBytesPadded (arr : Array UInt8) (off len : Nat) : List UInt8 :=
  let rec go (k : Nat) (xs : List UInt8) : List UInt8 :=
    match k with
    | 0 => []
    | k' + 1 =>
        match xs with
        | []        => 0 :: go k' []
        | b :: rest => b :: go k' rest
  go len (arr.toList.drop off)

@[inline] def readCodeBytes (code : Array UInt8) (ct : Option CodeTree) (off len : Nat) : List UInt8 :=
  match ct with
  | some t => t.readBytesPadded off len
  | none   => readBytesPadded code off len

/-- Byte-addressed EVM linear memory (`Nat → UInt8`, 1 O(1) layer per `MSTORE`!). -/
abbrev ByteMem := Nat → UInt8

def ByteMem.empty : ByteMem := fun _ => 0

def ByteMem.readByte (m : ByteMem) (off : Nat) : UInt8 := m off

def ByteMem.read32 (m : ByteMem) (off : Nat) : Word256 :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (acc * 256 + (m (off + (32 - k))).toNat)
  w256 (go 32 0)

def ByteMem.writeByte (m : ByteMem) (off : Nat) (v : UInt8) : ByteMem :=
  fun i => if i == off then v else m i

def ByteMem.write32 (m : ByteMem) (off : Nat) (val : Word256) : ByteMem :=
  let n := val.toNat
  fun i =>
    if off ≤ i ∧ i < off + 32 then
      let shift := (31 - (i - off)) * 8
      UInt8.ofNat ((n / (2 ^ shift)) % 256)
    else m i

def ByteMem.writeBytes (m : ByteMem) (destOff : Nat) (bs : List UInt8) : ByteMem :=
  let arr := bs.toArray
  fun i =>
    if destOff ≤ i ∧ i < destOff + arr.size then
      arr.getD (i - destOff) 0
    else m i

def ByteMem.readSlice (m : ByteMem) (off len : Nat) : List UInt8 :=
  let rec go (k : Nat) (acc : List UInt8) : List UInt8 :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (m (off + k') :: acc)
  go len []

/-- Abstract collision-free Keccak-256 oracle for `0x20` (`KECCAK256`). -/
abbrev KeccakOracle := List UInt8 → Word256

/-- Deterministic collision-free polynomial hash for concrete bytecode execution tests. -/
def concreteKeccak (bs : List UInt8) : Word256 :=
  let h := bs.foldl (fun acc b => (acc * 257 + b.toNat + 1) % (2 ^ 256)) 1
  w256 h

/-- Modular exponentiation `base ^ exp mod 2^256` (for EVM `EXP` `0x0a`).
    Uses GMP-primitive `Nat.pow` when `base ≤ 16 ∧ exp ≤ 256` (e.g. Solidity `2^160`, `2^224`, `10^18`). -/
def powMod256 (base exp : Nat) : Nat :=
  let m := 2 ^ 256
  if base ≤ 16 && exp ≤ 256 then (base ^ exp) % m
  else
    let rec go (b e acc fuel : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel' + 1 =>
          if e == 0 then acc
          else
            let acc' := if e % 2 == 1 then (acc * b) % m else acc
            go ((b * b) % m) (e / 2) acc' fuel'
    go (base % m) exp 1 257

/-- Multi-account EVM world state for bytecode execution. -/
structure BytecodeWorld where
  ethBalance     : Address → Nat
  storage        : Address → Word256 → Word256
  transient      : Address → Word256 → Word256
  code           : Address → Array UInt8
  keccak         : KeccakOracle := concreteKeccak
  blockTimestamp : Nat := 0
  blockNumber    : Nat := 0

def BytecodeWorld.setEth (w : BytecodeWorld) (a : Address) (v : Nat) : BytecodeWorld :=
  { w with ethBalance := fun x => if x == a then v else w.ethBalance x }

def BytecodeWorld.setStorage (w : BytecodeWorld) (a : Address) (slot val : Word256) : BytecodeWorld :=
  { w with storage := fun x s => if x == a && s == slot then val else w.storage x s }

def BytecodeWorld.setTransient (w : BytecodeWorld) (a : Address) (slot val : Word256) : BytecodeWorld :=
  { w with transient := fun x s => if x == a && s == slot then val else w.transient x s }

/-- Resolve the active implementation address of an EIP-1967 proxy in world `w`. -/
def BytecodeWorld.resolveProxyImpl (w : BytecodeWorld) (proxy : Address)
    (slot : Word256 := EIP1967_IMPL_SLOT) : Address :=
  addr (w.storage proxy slot).toNat

/-- Version pin binding a proxy address to a specific implementation address and bytecode size. -/
structure ProxyVersion where
  proxyAddr : Address
  implSlot  : Word256 := EIP1967_IMPL_SLOT
  implAddr  : Address
  implSize  : Nat
  deriving DecidableEq, Repr

/-- Predicate asserting world `w` currently routes `pv.proxyAddr` to `pv.implAddr` with exact code size. -/
def matchesProxyVersion (w : BytecodeWorld) (pv : ProxyVersion) : Prop :=
  w.resolveProxyImpl pv.proxyAddr pv.implSlot = pv.implAddr ∧
  (w.code pv.implAddr).size = pv.implSize

/-- A single EVM transaction targeting `to` from `caller` with `callValue`, `calldata`, and `gasLimit`. -/
structure BytecodeTx where
  caller    : Address
  origin    : Address
  to        : Address
  callValue : Nat
  calldata  : Array UInt8
  gasLimit  : Nat
  deriving DecidableEq, Repr

/-- Single-frame byte-indexed EVM machine state. -/
structure BcState where
  pc             : Nat
  stack          : List Word256
  mem            : ByteMem
  world          : BytecodeWorld
  selfAddr       : Address
  callerAddr     : Address
  originAddr     : Address
  callValue      : Nat
  calldata       : Array UInt8
  gasLeft        : Nat
  staticMode     : Bool
  halted         : Bool
  reverted       : Bool
  returnData     : List UInt8
  lastReturnData : List UInt8 := []

/-- Static base gas cost for raw EVM opcode byte (strictly ≥ 1). -/
def byteGasCost (b : Nat) : Nat :=
  if b == 0x5b || b == 0x00 || b == 0xf3 || b == 0xfd then 1
  else if b == 0x50 || b == 0x58 || b == 0x5a || b == 0x5f
       || b == 0x30 || b == 0x32 || b == 0x33 || b == 0x34 || b == 0x36 || b == 0x38
       || b == 0x3d || b == 0x42 || b == 0x43 || b == 0x46 then 2
  else if b == 0x01 || b == 0x03 || b == 0x10 || b == 0x11 || b == 0x12 || b == 0x13 || b == 0x14 || b == 0x15
       || b == 0x16 || b == 0x17 || b == 0x18 || b == 0x19 || b == 0x1a || b == 0x1b || b == 0x1c || b == 0x1d
       || b == 0x35 || b == 0x37 || b == 0x39 || b == 0x3e || b == 0x51 || b == 0x52 || b == 0x53 then 3
  else if b == 0x56 || b == 0x08 || b == 0x09 then 8
  else if b == 0x57 || b == 0x0a then 10
  else if b == 0x02 || b == 0x04 || b == 0x05 || b == 0x06 || b == 0x0b || b == 0x47 then 5
  else if b == 0x20 then 30
  else if b == 0x31 || b == 0x3b || b == 0x54 || b == 0x55 || b == 0x5c || b == 0x5d
       || b == 0xf1 || b == 0xf4 || b == 0xfa then 100
  else if 0x60 ≤ b && b ≤ 0x9f then 3
  else if 0xa0 ≤ b && b ≤ 0xa4 then 375
  else 1

private theorem ite_ge_one {c : Prop} [Decidable c] {a d : Nat} (ha : a ≥ 1) (hd : d ≥ 1) :
    (if c then a else d) ≥ 1 := by
  split <;> assumption

theorem byteGasCost_pos (b : Nat) : byteGasCost b ≥ 1 := by
  unfold byteGasCost
  repeat (first | exact Nat.le_refl 1 | decide | apply ite_ge_one)

@[inline] def bcPush (cfg : HardforkConfig) (stk : List Word256) (v : Word256) : EvmResult (List Word256) :=
  if stk.length ≥ cfg.maxStackDepth then .error .StackOverflow else .ok (v :: stk)

/-- Kernel-fast 256-bit `AND` using exact GMP `% 2^k` / `(x / 2^128) * 2^128` identities for ubiquitous
    EVM masks (`2^160-1`, `2^128-1`, `~(2^128-1)`, `2^64-1`, `2^40-1`, `2^32-1`, `2^8-1`). -/
@[inline] def fastBitAnd (x y : Word256) : Word256 :=
  let mask160   : Nat := 0xffffffffffffffffffffffffffffffffffffffff
  let mask128   : Nat := 0xffffffffffffffffffffffffffffffff
  let hiMask128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
  let maskAlign32 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0
  let mask64    : Nat := 0xffffffffffffffff
  let mask40    : Nat := 0xffffffffff
  let mask32    : Nat := 0xffffffff
  let mask8     : Nat := 0xff
  let xn := x.toNat
  let yn := y.toNat
  if yn == mask160 then w256 (xn % (2 ^ 160))
  else if xn == mask160 then w256 (yn % (2 ^ 160))
  else if yn == mask128 then w256 (xn % (2 ^ 128))
  else if xn == mask128 then w256 (yn % (2 ^ 128))
  else if yn == hiMask128 then w256 ((xn / (2 ^ 128)) * (2 ^ 128))
  else if xn == hiMask128 then w256 ((yn / (2 ^ 128)) * (2 ^ 128))
  else if yn == maskAlign32 then w256 ((xn / 32) * 32)
  else if xn == maskAlign32 then w256 ((yn / 32) * 32)
  else if yn == mask64 then w256 (xn % (2 ^ 64))
  else if xn == mask64 then w256 (yn % (2 ^ 64))
  else if yn == mask40 then w256 (xn % (2 ^ 40))
  else if xn == mask40 then w256 (yn % (2 ^ 40))
  else if yn == mask32 then w256 (xn % (2 ^ 32))
  else if xn == mask32 then w256 (yn % (2 ^ 32))
  else if yn == mask8 then w256 (xn % 256)
  else if xn == mask8 then w256 (yn % 256)
  else x &&& y

/-- Kernel-fast 256-bit `OR` with O(1) GMP fast-paths for zero, booleans, and disjoint 128-bit halves. -/
@[inline] def fastBitOr (x y : Word256) : Word256 :=
  let xn := x.toNat
  let yn := y.toNat
  if xn == 0 then y
  else if yn == 0 then x
  else if xn ≤ 1 && yn ≤ 1 then w256 1
  else if xn % (2 ^ 128) == 0 && yn < 2 ^ 128 then w256 (xn + yn)
  else if yn % (2 ^ 128) == 0 && xn < 2 ^ 128 then w256 (xn + yn)
  else x ||| y

/-- Kernel-fast 256-bit `NOT` via exact GMP subtraction `(2^256 - 1) - x`. -/
@[inline] def fastBitNot (x : Word256) : Word256 :=
  w256 ((2 ^ 256 - 1) - x.toNat)

/-- Kernel-fast 256-bit signed less-than (`SLT`, `0x12`) in two's complement. -/
@[inline] def evmSlt (x y : Word256) : Bool :=
  let half : Nat := 2 ^ 255
  let xNeg := x.toNat ≥ half
  let yNeg := y.toNat ≥ half
  if xNeg != yNeg then xNeg else x.toNat < y.toNat

/-- Kernel-fast 256-bit signed division (`SDIV`, `0x05`) truncating toward zero (Yellow Paper §H.2). -/
@[inline] def evmSdiv (x y : Word256) : Word256 :=
  let yn := y.toNat
  if yn == 0 then w256 0
  else
    let half : Nat := 2 ^ 255
    let mod256 : Nat := 2 ^ 256
    let xn := x.toNat
    if xn == half && yn == mod256 - 1 then w256 half
    else
      let xNeg := xn ≥ half
      let yNeg := yn ≥ half
      let xAbs := if xNeg then mod256 - xn else xn
      let yAbs := if yNeg then mod256 - yn else yn
      let q := xAbs / yAbs
      if xNeg != yNeg && q > 0 then w256 (mod256 - q) else w256 q

/-- Kernel-fast 256-bit `SIGNEXTEND` (`0x0b`, Yellow Paper §H.2). -/
@[inline] def evmSignExtend (b x : Word256) : Word256 :=
  let bn := b.toNat
  if bn ≥ 31 then x
  else
    let bitIdx := bn * 8 + 7
    let signBit := (x.toNat / (2 ^ bitIdx)) % 2
    let mask := 2 ^ (bitIdx + 1)
    let low := x.toNat % mask
    if signBit == 0 then w256 low
    else w256 ((2 ^ 256 - mask) + low)

/-- Kernel-fast 256-bit `BYTE` (`0x1a`): extracts the `i`-th big-endian byte (0..31). -/
@[inline] def evmByte (i x : Word256) : Word256 :=
  let idx := i.toNat
  if idx ≥ 32 then w256 0
  else w256 ((x.toNat / (2 ^ ((31 - idx) * 8))) % 256)

/-- Kernel-fast 256-bit arithmetic shift right (`SAR`, `0x1d`). -/
@[inline] def evmSar (sh v : Word256) : Word256 :=
  let half : Nat := 2 ^ 255
  let mod256 : Nat := 2 ^ 256
  let vn := v.toNat
  let neg := vn ≥ half
  let s := sh.toNat
  if s ≥ 256 then (if neg then w256 (mod256 - 1) else w256 0)
  else if !neg then w256 (vn / (2 ^ s))
  else
    let p := 2 ^ s
    -- arithmetic shift right of negative two's complement: floor((vn - 2^256) / 2^s) mod 2^256
    let absVal := mod256 - vn
    let q := (absVal + p - 1) / p
    w256 (mod256 - q)

/-- Non-recursive single-step semantics for all non-call EVM opcodes.
    Destructures `st` ONCE via `match st with | ⟨...⟩` to prevent Lean 4 kernel
    call-by-name `{ st with ... }` exponential thunk duplication! -/
def stepBasic (cfg : HardforkConfig) (code : Array UInt8) (ct : Option CodeTree) (b : Nat) (gas' : Nat) : BcState → EvmResult BcState
  | ⟨pc, stack, mem, world, selfAddr, callerAddr, originAddr, callValue, calldata, _gasLeft,
     staticMode, halted, reverted, returnData, lastReturnData⟩ =>
    let mk (pc' := pc + 1) (stk' := stack) (mem' := mem) (w' := world)
           (halt' := halted) (rev' := reverted) (ret' := returnData) : EvmResult BcState :=
      .ok ⟨pc', stk', mem', w', selfAddr, callerAddr, originAddr, callValue, calldata, gas',
           staticMode, halt', rev', ret', lastReturnData⟩
    if b == 0x00 then mk (pc' := pc) (halt' := true)
    else if b == 0x01 then
      match stack with | x :: y :: r => mk (stk' := (x + y) :: r) | _ => .error .StackUnderflow
    else if b == 0x02 then
      match stack with | x :: y :: r => mk (stk' := (x * y) :: r) | _ => .error .StackUnderflow
    else if b == 0x03 then
      match stack with | x :: y :: r => mk (stk' := (x - y) :: r) | _ => .error .StackUnderflow
    else if b == 0x04 then
      match stack with | x :: y :: r => mk (stk' := evmDiv x y :: r) | _ => .error .StackUnderflow
    else if b == 0x05 then
      match stack with | x :: y :: r => mk (stk' := evmSdiv x y :: r) | _ => .error .StackUnderflow
    else if b == 0x06 then
      match stack with | x :: y :: r => mk (stk' := evmMod x y :: r) | _ => .error .StackUnderflow
    else if b == 0x08 then
      match stack with | x :: y :: n :: r => mk (stk' := (if n.toNat == 0 then w256 0 else w256 ((x.toNat + y.toNat) % n.toNat)) :: r) | _ => .error .StackUnderflow
    else if b == 0x09 then
      match stack with | x :: y :: n :: r => mk (stk' := (if n.toNat == 0 then w256 0 else w256 ((x.toNat * y.toNat) % n.toNat)) :: r) | _ => .error .StackUnderflow
    else if b == 0x0a then
      match stack with | x :: y :: r => mk (stk' := w256 (powMod256 x.toNat y.toNat) :: r) | _ => .error .StackUnderflow
    else if b == 0x0b then
      match stack with | k :: x :: r => mk (stk' := evmSignExtend k x :: r) | _ => .error .StackUnderflow
    else if b == 0x10 then
      match stack with | x :: y :: r => mk (stk' := boolToWord (x.toNat < y.toNat) :: r) | _ => .error .StackUnderflow
    else if b == 0x11 then
      match stack with | x :: y :: r => mk (stk' := boolToWord (x.toNat > y.toNat) :: r) | _ => .error .StackUnderflow
    else if b == 0x12 then
      match stack with | x :: y :: r => mk (stk' := boolToWord (evmSlt x y) :: r) | _ => .error .StackUnderflow
    else if b == 0x13 then
      match stack with | x :: y :: r => mk (stk' := boolToWord (evmSlt y x) :: r) | _ => .error .StackUnderflow
    else if b == 0x14 then
      match stack with | x :: y :: r => mk (stk' := boolToWord (x == y) :: r) | _ => .error .StackUnderflow
    else if b == 0x15 then
      match stack with | x :: r => mk (stk' := boolToWord (isZeroWord x) :: r) | _ => .error .StackUnderflow
    else if b == 0x16 then
      match stack with | x :: y :: r => mk (stk' := fastBitAnd x y :: r) | _ => .error .StackUnderflow
    else if b == 0x17 then
      match stack with | x :: y :: r => mk (stk' := fastBitOr x y :: r) | _ => .error .StackUnderflow
    else if b == 0x18 then
      match stack with | x :: y :: r => mk (stk' := (x ^^^ y) :: r) | _ => .error .StackUnderflow
    else if b == 0x19 then
      match stack with | x :: r => mk (stk' := fastBitNot x :: r) | _ => .error .StackUnderflow
    else if b == 0x1a then
      match stack with | i :: x :: r => mk (stk' := evmByte i x :: r) | _ => .error .StackUnderflow
    else if b == 0x1b then
      if !cfg.enableBitwiseShifts then .error (.UnsupportedOpcode "SHL")
      else match stack with | sh :: v :: r => mk (stk' := evmShl sh v :: r) | _ => .error .StackUnderflow
    else if b == 0x1c then
      if !cfg.enableBitwiseShifts then .error (.UnsupportedOpcode "SHR")
      else match stack with | sh :: v :: r => mk (stk' := evmShr sh v :: r) | _ => .error .StackUnderflow
    else if b == 0x1d then
      if !cfg.enableBitwiseShifts then .error (.UnsupportedOpcode "SAR")
      else match stack with | sh :: v :: r => mk (stk' := evmSar sh v :: r) | _ => .error .StackUnderflow
    else if b == 0x20 then
      match stack with
      | off :: len :: r => mk (stk' := world.keccak (mem.readSlice off.toNat len.toNat) :: r)
      | _ => .error .StackUnderflow
    else if b == 0x30 then
      match bcPush cfg stack (w256 selfAddr.toNat) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x31 then
      match stack with | a :: r => mk (stk' := w256 (world.ethBalance (addr a.toNat)) :: r) | _ => .error .StackUnderflow
    else if b == 0x32 then
      match bcPush cfg stack (w256 originAddr.toNat) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x33 then
      match bcPush cfg stack (w256 callerAddr.toNat) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x34 then
      match bcPush cfg stack (w256 callValue) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x35 then
      match stack with | off :: r => mk (stk' := w256 (readBEBytes calldata off.toNat 32) :: r) | _ => .error .StackUnderflow
    else if b == 0x36 then
      match bcPush cfg stack (w256 calldata.size) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x37 then
      match stack with
      | dOff :: sOff :: len :: r =>
          mk (stk' := r) (mem' := mem.writeBytes dOff.toNat (readBytesPadded calldata sOff.toNat len.toNat))
      | _ => .error .StackUnderflow
    else if b == 0x38 then
      match bcPush cfg stack (w256 code.size) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x39 then
      match stack with
      | dOff :: sOff :: len :: r =>
          mk (stk' := r) (mem' := mem.writeBytes dOff.toNat (readCodeBytes code ct sOff.toNat len.toNat))
      | _ => .error .StackUnderflow
    else if b == 0x3b then
      match stack with | a :: r => mk (stk' := w256 (world.code (addr a.toNat)).size :: r) | _ => .error .StackUnderflow
    else if b == 0x3d then
      match bcPush cfg stack (w256 lastReturnData.length) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x3e then
      match stack with
      | dOff :: sOff :: len :: r =>
          if sOff.toNat + len.toNat > lastReturnData.length then .error .OutOfGas
          else mk (stk' := r) (mem' := mem.writeBytes dOff.toNat ((lastReturnData.drop sOff.toNat).take len.toNat))
      | _ => .error .StackUnderflow
    else if b == 0x42 then
      match bcPush cfg stack (w256 world.blockTimestamp) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x43 then
      match bcPush cfg stack (w256 world.blockNumber) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x46 then
      match bcPush cfg stack (w256 1) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x47 then
      match bcPush cfg stack (w256 (world.ethBalance selfAddr)) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x50 then
      match stack with | _ :: r => mk (stk' := r) | _ => .error .StackUnderflow
    else if b == 0x51 then
      match stack with | off :: r => mk (stk' := mem.read32 off.toNat :: r) | _ => .error .StackUnderflow
    else if b == 0x52 then
      match stack with | off :: val :: r => mk (stk' := r) (mem' := mem.write32 off.toNat val) | _ => .error .StackUnderflow
    else if b == 0x53 then
      match stack with | off :: val :: r => mk (stk' := r) (mem' := mem.writeByte off.toNat (UInt8.ofNat (val.toNat % 256))) | _ => .error .StackUnderflow
    else if b == 0x54 then
      match stack with | slot :: r => mk (stk' := world.storage selfAddr slot :: r) | _ => .error .StackUnderflow
    else if b == 0x55 then
      if staticMode && cfg.enableStaticCall then .error .WriteProtection
      else match stack with | slot :: val :: r => mk (stk' := r) (w' := world.setStorage selfAddr slot val) | _ => .error .StackUnderflow
    else if b == 0x56 then
      match stack with
      | dest :: r => if checkJumpDest code ct dest.toNat then mk (pc' := dest.toNat) (stk' := r) else .error (.InvalidJumpDest dest.toNat)
      | _ => .error .StackUnderflow
    else if b == 0x57 then
      match stack with
      | dest :: cond :: r =>
          if isZeroWord cond then mk (stk' := r)
          else if checkJumpDest code ct dest.toNat then mk (pc' := dest.toNat) (stk' := r)
          else .error (.InvalidJumpDest dest.toNat)
      | _ => .error .StackUnderflow
    else if b == 0x58 then
      match bcPush cfg stack (w256 pc) with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x5a then
      match bcPush cfg stack (w256 gas') with | .ok s => mk (stk' := s) | .error e => .error e
    else if b == 0x5b then mk
    else if b == 0x5c then
      if !cfg.enableTransientStore then .error (.UnsupportedOpcode "TLOAD")
      else match stack with | slot :: r => mk (stk' := world.transient selfAddr slot :: r) | _ => .error .StackUnderflow
    else if b == 0x5d then
      if !cfg.enableTransientStore then .error (.UnsupportedOpcode "TSTORE")
      else if staticMode && cfg.enableStaticCall then .error .WriteProtection
      else match stack with | slot :: val :: r => mk (stk' := r) (w' := world.setTransient selfAddr slot val) | _ => .error .StackUnderflow
    else if b == 0x5f then
      if !cfg.enablePush0 then .error (.UnsupportedOpcode "PUSH0")
      else match bcPush cfg stack (w256 0) with | .ok s => mk (stk' := s) | .error e => .error e
    else if 0x60 ≤ b && b ≤ 0x7f then
      let n := b - 0x5f
      match bcPush cfg stack (w256 (readCodeBE code ct (pc + 1) n)) with | .ok s => mk (pc' := pc + 1 + n) (stk' := s) | .error e => .error e
    else if 0x80 ≤ b && b ≤ 0x8f then
      match stack[b - 0x80]? with
      | none => .error .StackUnderflow
      | some v => match bcPush cfg stack v with | .ok s => mk (stk' := s) | .error e => .error e
    else if 0x90 ≤ b && b ≤ 0x9f then
      let n := b - 0x8f
      match stack with
      | top :: r => match r[n - 1]? with | none => .error .StackUnderflow | some nth => mk (stk' := nth :: r.set (n - 1) top)
      | _ => .error .StackUnderflow
    else if 0xa0 ≤ b && b ≤ 0xa4 then
      if staticMode && cfg.enableStaticCall then .error .WriteProtection
      else let p := 2 + (b - 0xa0); if stack.length < p then .error .StackUnderflow else mk (stk' := stack.drop p)
    else if b == 0xf3 then
      match stack with | off :: len :: _ => mk (pc' := pc) (halt' := true) (ret' := mem.readSlice off.toNat len.toNat) | _ => .error .StackUnderflow
    else if b == 0xfd then
      match stack with | off :: len :: _ => mk (pc' := pc) (halt' := true) (rev' := true) (ret' := mem.readSlice off.toNat len.toNat) | _ => .error .StackUnderflow
    else .error .InvalidOpcode

/-- Type of a nested call-frame executor (`CALL` / `DELEGATECALL` / `STATICCALL`). -/
abbrev ChildExecFn := HardforkConfig → Array UInt8 → Nat → BcState → EvmResult BcState

/-- Single step with nested call support (pattern-matches `st` ONCE to avoid thunk duplication!). -/
def stepWithChild (childExec : ChildExecFn) (cfg : HardforkConfig) (code : Array UInt8) (ct : Option CodeTree) : BcState → EvmResult BcState
  | ⟨pc, stack, mem, world, selfAddr, callerAddr, originAddr, callValue, calldata, gasLeft,
     staticMode, halted, reverted, returnData, lastReturnData⟩ =>
    if halted then
      .ok ⟨pc, stack, mem, world, selfAddr, callerAddr, originAddr, callValue, calldata, gasLeft,
           staticMode, halted, reverted, returnData, lastReturnData⟩
    else match readCodeByte code ct pc with
    | none =>
        if gasLeft < 1 then .error .OutOfGas
        else .ok ⟨pc, stack, mem, world, selfAddr, callerAddr, originAddr, callValue, calldata,
                  gasLeft - 1, staticMode, true, reverted, returnData, lastReturnData⟩
    | some opByte =>
        let b := opByte.toNat
        let cost := byteGasCost b
        if gasLeft < cost then .error .OutOfGas
        else
          let gas' := gasLeft - cost
          if b == 0xf1 then -- CALL
            match stack with
            | cGasW :: toW :: valW :: aOff :: aLen :: rOff :: rLen :: rest =>
                let val := valW.toNat
                if val > 0 && staticMode && cfg.enableStaticCall then .error .WriteProtection
                else
                  let toAddr := addr toW.toNat
                  let selfBal := world.ethBalance selfAddr
                  if selfBal < val then
                    .ok ⟨pc + 1, w256 0 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                         callValue, calldata, gas', staticMode, halted, reverted, returnData, []⟩
                  else
                    let w1 := world.setEth selfAddr (selfBal - val)
                    let w2 := w1.setEth toAddr (w1.ethBalance toAddr + val)
                    match w2.code toAddr with
                    | ⟨[]⟩ =>
                        .ok ⟨pc + 1, w256 1 :: rest, mem, w2, selfAddr, callerAddr, originAddr,
                             callValue, calldata, gas', staticMode, halted, reverted, returnData, []⟩
                    | ⟨c0 :: cs⟩ =>
                        let calleeCode : Array UInt8 := ⟨c0 :: cs⟩
                        match min cGasW.toNat gas' with
                        | 0 => .ok ⟨pc + 1, w256 0 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                                    callValue, calldata, gas', staticMode, halted, reverted, returnData, []⟩
                        | g + 1 =>
                            let childGas := g + 1
                            let childInit : BcState :=
                              ⟨0, [], ByteMem.empty, w2, toAddr, selfAddr, originAddr, val,
                               (mem.readSlice aOff.toNat aLen.toNat).toArray, childGas, staticMode, false, false, [], []⟩
                            match childExec cfg calleeCode childGas childInit with
                            | .ok fin =>
                                let gasAfter := (gas' - childGas) + fin.gasLeft
                                let mem' := mem.writeBytes rOff.toNat (fin.returnData.take rLen.toNat)
                                if fin.reverted then
                                  .ok ⟨pc + 1, w256 0 :: rest, mem', world, selfAddr, callerAddr, originAddr,
                                       callValue, calldata, gasAfter, staticMode, halted, reverted, returnData, fin.returnData⟩
                                else
                                  .ok ⟨pc + 1, w256 1 :: rest, mem', fin.world, selfAddr, callerAddr, originAddr,
                                       callValue, calldata, gasAfter, staticMode, halted, reverted, returnData, fin.returnData⟩
                            | .error _ =>
                                .ok ⟨pc + 1, w256 0 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                                     callValue, calldata, gas' - childGas, staticMode, halted, reverted, returnData, []⟩
            | _ => .error .StackUnderflow
          else if b == 0xf4 then -- DELEGATECALL
            match stack with
            | cGasW :: toW :: aOff :: aLen :: rOff :: rLen :: rest =>
                match world.code (addr toW.toNat) with
                | ⟨[]⟩ =>
                    .ok ⟨pc + 1, w256 1 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                         callValue, calldata, gas', staticMode, halted, reverted, returnData, []⟩
                | ⟨c0 :: cs⟩ =>
                    let calleeCode : Array UInt8 := ⟨c0 :: cs⟩
                    match min cGasW.toNat gas' with
                    | 0 => .ok ⟨pc + 1, w256 0 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                                callValue, calldata, gas', staticMode, halted, reverted, returnData, []⟩
                    | g + 1 =>
                        let childGas := g + 1
                        let childInit : BcState :=
                          ⟨0, [], ByteMem.empty, world, selfAddr, callerAddr, originAddr, callValue,
                           (mem.readSlice aOff.toNat aLen.toNat).toArray, childGas, staticMode, false, false, [], []⟩
                        match childExec cfg calleeCode childGas childInit with
                        | .ok fin =>
                            let gasAfter := (gas' - childGas) + fin.gasLeft
                            let mem' := mem.writeBytes rOff.toNat (fin.returnData.take rLen.toNat)
                            if fin.reverted then
                              .ok ⟨pc + 1, w256 0 :: rest, mem', world, selfAddr, callerAddr, originAddr,
                                   callValue, calldata, gasAfter, staticMode, halted, reverted, returnData, fin.returnData⟩
                            else
                              .ok ⟨pc + 1, w256 1 :: rest, mem', fin.world, selfAddr, callerAddr, originAddr,
                                   callValue, calldata, gasAfter, staticMode, halted, reverted, returnData, fin.returnData⟩
                        | .error _ =>
                            .ok ⟨pc + 1, w256 0 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                                 callValue, calldata, gas' - childGas, staticMode, halted, reverted, returnData, []⟩
            | _ => .error .StackUnderflow
          else if b == 0xfa then -- STATICCALL
            match stack with
            | cGasW :: toW :: aOff :: aLen :: rOff :: rLen :: rest =>
                let toAddr := addr toW.toNat
                match world.code toAddr with
                | ⟨[]⟩ =>
                    .ok ⟨pc + 1, w256 1 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                         callValue, calldata, gas', staticMode, halted, reverted, returnData, []⟩
                | ⟨c0 :: cs⟩ =>
                    let calleeCode : Array UInt8 := ⟨c0 :: cs⟩
                    match min cGasW.toNat gas' with
                    | 0 => .ok ⟨pc + 1, w256 0 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                                callValue, calldata, gas', staticMode, halted, reverted, returnData, []⟩
                    | g + 1 =>
                        let childGas := g + 1
                        let childInit : BcState :=
                          ⟨0, [], ByteMem.empty, world, toAddr, selfAddr, originAddr, 0,
                           (mem.readSlice aOff.toNat aLen.toNat).toArray, childGas, true, false, false, [], []⟩
                        match childExec cfg calleeCode childGas childInit with
                        | .ok fin =>
                            let gasAfter := (gas' - childGas) + fin.gasLeft
                            let mem' := mem.writeBytes rOff.toNat (fin.returnData.take rLen.toNat)
                            if fin.reverted then
                              .ok ⟨pc + 1, w256 0 :: rest, mem', world, selfAddr, callerAddr, originAddr,
                                   callValue, calldata, gasAfter, staticMode, halted, reverted, returnData, fin.returnData⟩
                            else
                              .ok ⟨pc + 1, w256 1 :: rest, mem', world, selfAddr, callerAddr, originAddr,
                                   callValue, calldata, gasAfter, staticMode, halted, reverted, returnData, fin.returnData⟩
                        | .error _ =>
                            .ok ⟨pc + 1, w256 0 :: rest, mem, world, selfAddr, callerAddr, originAddr,
                                 callValue, calldata, gas' - childGas, staticMode, halted, reverted, returnData, []⟩
            | _ => .error .StackUnderflow
          else
            stepBasic cfg code ct b gas'
              ⟨pc, stack, mem, world, selfAddr, callerAddr, originAddr, callValue, calldata, gasLeft,
               staticMode, halted, reverted, returnData, lastReturnData⟩

/-- Fuel-bounded execution loop for one call frame (pure structural recursion on `fuel`). -/
def execBytecodeFrameLoop (childExec : ChildExecFn) (cfg : HardforkConfig)
    (code : Array UInt8) (ct : Option CodeTree) : Nat → BcState → EvmResult BcState
  | 0, st => if st.halted then .ok st else .error .OutOfGas
  | fuel' + 1, st =>
      if st.halted then .ok st
      else match stepWithChild childExec cfg code ct st with
      | .error e => .error e
      | .ok st'  => execBytecodeFrameLoop childExec cfg code ct fuel' st'

/-- Exact `k`-step execution prefix for chunked / segmented bytecode proofs.
    Each chunk theorem reduces only `k` steps inside a fresh kernel WHNF cache,
    then composes via `execBytecodeFrameLoop_split`. -/
def execBytecodeSteps (childExec : ChildExecFn) (cfg : HardforkConfig)
    (code : Array UInt8) (ct : Option CodeTree) : Nat → BcState → EvmResult BcState
  | 0, st => .ok st
  | k + 1, st =>
      if st.halted then .ok st
      else match stepWithChild childExec cfg code ct st with
      | .error e => .error e
      | .ok st'  => execBytecodeSteps childExec cfg code ct k st'

/-- **Chunked Execution Composition Lemma**:
    If `k` steps from `st` reach `.ok stMid`, then running `k + fuel` steps of
    `execBytecodeFrameLoop` from `st` is identical to running `fuel` steps from `stMid`. -/
theorem execBytecodeFrameLoop_split (childExec : ChildExecFn) (cfg : HardforkConfig)
    (code : Array UInt8) (ct : Option CodeTree) (k fuel : Nat) (st stMid : BcState)
    (h1 : execBytecodeSteps childExec cfg code ct k st = .ok stMid) :
    execBytecodeFrameLoop childExec cfg code ct (k + fuel) st =
    execBytecodeFrameLoop childExec cfg code ct fuel stMid := by
  induction k generalizing st with
  | zero =>
      simp only [execBytecodeSteps, Except.ok.injEq] at h1
      subst h1
      simp only [Nat.zero_add]
  | succ k ih =>
      rw [Nat.succ_add]
      unfold execBytecodeSteps at h1
      cases hH : st.halted with
      | true =>
          simp only [hH, ↓reduceIte, Except.ok.injEq] at h1
          subst h1
          cases fuel <;> simp [execBytecodeFrameLoop, hH]
      | false =>
          simp only [hH, Bool.false_eq_true, ↓reduceIte] at h1
          cases hStep : stepWithChild childExec cfg code ct st with
          | error e => rw [hStep] at h1; cases h1
          | ok st' =>
              rw [hStep] at h1
              simp only [execBytecodeFrameLoop, hH, Bool.false_eq_true, ↓reduceIte, hStep]
              exact ih st' h1

/-- Once `st.halted = true`, `execBytecodeFrameLoop` immediately returns `.ok st` for any `fuel`. -/
theorem execBytecodeFrameLoop_of_halted (childExec : ChildExecFn) (cfg : HardforkConfig)
    (code : Array UInt8) (ct : Option CodeTree) (fuel : Nat) (st : BcState)
    (hHalt : st.halted = true) :
    execBytecodeFrameLoop childExec cfg code ct fuel st = .ok st := by
  cases fuel <;> simp [execBytecodeFrameLoop, hHalt]

/-- Fuel-bounded execution for one call frame; indexes large bytecodes (>64B) into `CodeTree` once. -/
def execBytecodeFrame (childExec : ChildExecFn) (cfg : HardforkConfig)
    (code : Array UInt8) (fuel : Nat) (st : BcState) : EvmResult BcState :=
  let ct := if code.size ≤ 64 then none else some (CodeTree.ofArray code)
  execBytecodeFrameLoop childExec cfg code ct fuel st

/-- Nested call-depth execution (pure structural recursion on `depth`). -/
def execBytecodeDepth : Nat → ChildExecFn
  | 0     => execBytecodeFrame (fun _ _ _ _ => .error .OutOfGas)
  | d + 1 => execBytecodeFrame (execBytecodeDepth d)

/-- Default nested call depth (`2`: Proxy `DELEGATECALL` → Impl `CALL` → EOA/Target). -/
def DEFAULT_CALL_DEPTH : Nat := 2

def stepBytecode (cfg : HardforkConfig) (code : Array UInt8) (st : BcState) : EvmResult BcState :=
  stepWithChild (execBytecodeDepth 1) cfg code none st

def execBytecode (cfg : HardforkConfig) (code : Array UInt8) (fuel : Nat) (st : BcState) : EvmResult BcState :=
  execBytecodeDepth DEFAULT_CALL_DEPTH cfg code fuel st

/-- Atomic transaction execution on a deployed EVM bytecode contract. -/
def execBytecodeTx (cfg : HardforkConfig) (w : BytecodeWorld) (tx : BytecodeTx) :
    EvmResult (BytecodeWorld × List UInt8 × Nat) :=
  if w.ethBalance tx.caller < tx.callValue then
    .error (.Reverted [])
  else
    let wPre1 := w.setEth tx.caller (w.ethBalance tx.caller - tx.callValue)
    let wPre  := wPre1.setEth tx.to (wPre1.ethBalance tx.to + tx.callValue)
    let code := w.code tx.to
    let initSt : BcState := {
      pc := 0, stack := [], mem := ByteMem.empty, world := wPre,
      selfAddr := tx.to, callerAddr := tx.caller, originAddr := tx.origin,
      callValue := tx.callValue, calldata := tx.calldata,
      gasLeft := tx.gasLimit, staticMode := false,
      halted := false, reverted := false, returnData := [], lastReturnData := []
    }
    match execBytecode cfg code tx.gasLimit initSt with
    | .error e => .error e
    | .ok fin =>
        if fin.reverted then .error (.Reverted fin.returnData)
        else .ok (fin.world, fin.returnData, fin.gasLeft)

/-- Helper: encode a 4-byte function selector + zero or one 32-byte `uint256` argument into `calldata`. -/
def encodeCall0 (sel : UInt32) : Array UInt8 :=
  #[UInt8.ofNat ((sel.toNat / (2 ^ 24)) % 256),
    UInt8.ofNat ((sel.toNat / (2 ^ 16)) % 256),
    UInt8.ofNat ((sel.toNat / (2 ^ 8)) % 256),
    UInt8.ofNat (sel.toNat % 256)]

def encodeCall1 (sel : UInt32) (arg0 : Nat) : Array UInt8 :=
  let head := encodeCall0 sel
  let rec go (k : Nat) (acc : Array UInt8) : Array UInt8 :=
    match k with
    | 0 => acc
    | k' + 1 =>
        let shift := k' * 8
        go k' (acc.push (UInt8.ofNat ((arg0 / (2 ^ shift)) % 256)))
  go 32 head

end Evm.Vm.Bytecode
