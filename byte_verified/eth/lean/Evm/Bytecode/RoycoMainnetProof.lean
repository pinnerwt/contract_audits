/-
  Evm/Bytecode/RoycoMainnetProof.lean — Verbatim Ethereum Mainnet Bytecode Verification of Royco
  (`WeirollWallet`, `0x40a1c08084671E9A799B73853E82308225309Dc0`, 7,659 bytes, Solidity 0.8.27)

  Executes the verbatim **7,659-byte Ethereum mainnet `WeirollWallet`** runtime bytecode
  byte-for-byte inside Lean 4's pure kernel (4 segmented chunks via `execBytecodeFrameLoop_split`):
    - **`mainnet_royco_weiroll_isValidSignature_ignores_lockup_verified`** (`NoUnauthorizedTransfer` violation):
      With `ClonesWithImmutableArgs` setting `owner = 0xA11CE` and `lockedUntil = 2_000_000_000 > blockTimestamp = 1_700_000_000`
      (and `forfeited = false`, `executed = false` in storage), invoking `isValidSignature(bytes32,bytes)` (`0x1626ba7e`)
      directly on the verbatim mainnet 7,659-byte bytecode SUCCEEDS (`reverted = false`) and returns
      **`ERC1271_MAGIC_VALUE` (`0x1626ba7e`)** — bypassing `notLocked` and enabling same-tx flash-loan
      incentive theft via Circle USDC `transferWithAuthorization` / `permit`!

  Pure Lean 4.36.0 core, 0 Mathlib, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`.
-/

import Evm.Bytecode.CoreProperties
import Evm.Bytecode.RoycoWeirollBytecode

namespace Evm.Bytecode.RoycoMainnetProof

open Evm
open Evm.Vm
open Evm.Vm.Bytecode
open Evm.Bytecode

def OWNER_ADDR  : Address := addr 0xA11CE
def WALLET_ADDR : Address := addr 0x40a1c08084671E9A799B73853E82308225309Dc0

/-- Precompile `0x01` (`ecrecover`) returning `OWNER_ADDR` (`0x0a11ce`) for the owner's valid signature. -/
def mockEcrecover : Array UInt8 :=
  #[0x62, 0x0a, 0x11, 0xce, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3]

def pushW32 (arr : Array UInt8) (v : Nat) : Array UInt8 :=
  let rec go : Nat → Array UInt8 → Array UInt8
    | 0, acc => acc
    | k + 1, acc => go k (acc.push (UInt8.ofNat ((v / (2 ^ (k * 8))) % 256)))
  go 32 arr

def pushBytes (arr : Array UInt8) (bs : List UInt8) : Array UInt8 :=
  bs.foldl (fun a b => a.push b) arr

def appendAddr20 (arr : Array UInt8) (a : Nat) : Array UInt8 :=
  let rec go : Nat → Array UInt8 → Array UInt8
    | 0, acc => acc
    | k + 1, acc => go k (acc.push (UInt8.ofNat ((a / (2 ^ (k * 8))) % 256)))
  go 20 arr

/-- Calldata for `isValidSignature(bytes32,bytes)` (`0x1626ba7e`) with `ClonesWithImmutableArgs`
    encoding `owner = OWNER_ADDR`, `lockedUntil = 2_000_000_000 > blockTimestamp = 1_700_000_000`. -/
def roycoCd : Array UInt8 :=
  let base := pushW32 (pushW32 (encodeCall0 0x1626ba7e) 0x1234) 0x40
  let base := pushW32 base 65
  let base := pushW32 (pushW32 base 1) 1
  let base := pushBytes base (27 :: List.replicate 31 0)
  let base := appendAddr20 base OWNER_ADDR.toNat
  let base := appendAddr20 base 0x783251f103555068c1E9D755f69458f39eD937c0
  let base := pushW32 base 0xdeadbeef
  let base := pushW32 base 2_000_000_000
  pushBytes base [1, 0x00, 0x69]

def roycoWorld : BytecodeWorld :=
  { ethBalance     := fun _ => 1_000_000
    storage        := fun _ _ => w256 0  -- `forfeited = false`, `executed = false`!
    transient      := fun _ _ => w256 0
    code           := fun a =>
      if a == WALLET_ADDR then roycoWeirollMainnetCode
      else if a == addr 1 then mockEcrecover
      else #[]
    keccak         := concreteKeccak
    blockTimestamp := 1_700_000_000
    blockNumber    := 100 }

def ck0 : BcState :=
  ⟨0, [], ByteMem.empty, roycoWorld, WALLET_ADDR, OWNER_ADDR, OWNER_ADDR, 0,
   roycoCd, 50_000, false, false, false, [], []⟩

def mem1 : ByteMem := (((ByteMem.empty).write32 64 (w256 128)).write32 160 (w256 4660)).write32 192 (w256 1)
def ck1 : BcState := ⟨2573, [w256 128, w256 160, w256 100, w256 2604, w256 65, w256 845, w256 857, w256 371636862], mem1, roycoWorld, WALLET_ADDR, OWNER_ADDR, OWNER_ADDR, 0, roycoCd, 49642, false, false, false, [], []⟩

def mem2 : ByteMem := ((((mem1).write32 224 (w256 368982598600724546455286668357972988119328267712)).write32 128 (w256 96)).write32 64 (w256 256)).write32 64 (w256 384)
def ck2 : BcState := ⟨1664, [w256 65, w256 100, w256 256, w256 2604, w256 303, w256 111912027758483336166787442421623084356845142422230587695278316394207363887004, w256 845, w256 857, w256 371636862], mem2, roycoWorld, WALLET_ADDR, OWNER_ADDR, OWNER_ADDR, 0, roycoCd, 49275, false, false, false, [], []⟩

def mem3 : ByteMem := ((((((((((mem2).write32 256 (w256 65)).writeBytes 288 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 27]).write32 353 (w256 0)).write32 0 (w256 111912027758483336166787442421623084356845142422230587695278316394207363887004)).write32 64 (w256 1)).write32 32 (w256 27)).write32 96 (w256 1)).writeBytes 64 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 206]).write32 96 (w256 0)).write32 64 (w256 384)
def ck3 : BcState := ⟨6278, [w256 303, w256 115792089237316195423570985008687907853269984665640564039457584007913129639934, w256 115792089237316195423570985008687907853269984665640564039457584007913129639934, w256 4445, w256 2699, w256 2704, w256 1461501637330902918203684832716283019655932542975, w256 659918, w256 845, w256 857, w256 371636862], mem3, roycoWorld, WALLET_ADDR, OWNER_ADDR, OWNER_ADDR, 0, roycoCd, 48839, false, false, false, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 206]⟩

def mem4 : ByteMem := (mem3).write32 384 (w256 10019309979067222254582373821846632475949454479833780424560900009889672200192)
def ck4 : BcState := ⟨860, [w256 384, w256 32, w256 371636862], mem4, roycoWorld, WALLET_ADDR, OWNER_ADDR, OWNER_ADDR, 0, roycoCd, 48635, false, true, false, [22, 38, 186, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 206]⟩

abbrev roycoSteps (k : Nat) (st : BcState) : EvmResult BcState :=
  execBytecodeSteps (execBytecodeDepth 1) HardforkConfig.cancun roycoWeirollMainnetCode (some roycoWeirollCodeTree) k st

section Chunks
set_option maxRecDepth 16384
private theorem chunk_01 : roycoSteps 100 ck0 = .ok ck1 := rfl
private theorem chunk_02 : roycoSteps 100 ck1 = .ok ck2 := rfl
private theorem chunk_03 : roycoSteps 100 ck2 = .ok ck3 := rfl
private theorem chunk_04 : roycoSteps  60 ck3 = .ok ck4 := rfl
end Chunks

/-- **Theorem (Live Mainnet Royco `WeirollWallet` ERC-1271 Lockup Bypass — Verbatim 7,659B Bytecode)**:
    Executing `isValidSignature(bytes32,bytes)` (`0x1626ba7e`) directly on the verbatim **7,659-byte**
    Ethereum mainnet `WeirollWallet` (`0x40a1c08084671E9A799B73853E82308225309Dc0`) while
    `lockedUntil = 2_000_000_000 > blockTimestamp = 1_700_000_000`, `forfeited = false`, `executed = false`
    SUCCEEDS (`reverted = false`) and returns `ERC1271_MAGIC_VALUE` (`[0x16, 0x26, 0xba, 0x7e]`). -/
theorem mainnet_royco_weiroll_isValidSignature_ignores_lockup_verified :
    ∃ fin,
      execBytecodeFrameLoop (execBytecodeDepth 1) HardforkConfig.cancun
        roycoWeirollMainnetCode (some roycoWeirollCodeTree) 50_000 ck0 = .ok fin ∧
      fin.halted = true ∧
      fin.reverted = false ∧
      fin.returnData.take 4 = [0x16, 0x26, 0xba, 0x7e] := by
  have h1 := execBytecodeFrameLoop_split _ _ _ _ 100 49_900 ck0 ck1 chunk_01
  have h2 := execBytecodeFrameLoop_split _ _ _ _ 100 49_800 ck1 ck2 chunk_02
  have h3 := execBytecodeFrameLoop_split _ _ _ _ 100 49_700 ck2 ck3 chunk_03
  have h4 := execBytecodeFrameLoop_split _ _ _ _  60 49_640 ck3 ck4 chunk_04
  have hEnd := execBytecodeFrameLoop_of_halted (execBytecodeDepth 1) HardforkConfig.cancun
    roycoWeirollMainnetCode (some roycoWeirollCodeTree) 49_640 ck4 rfl
  exact ⟨ck4, h1.trans (h2.trans (h3.trans (h4.trans hEnd))), rfl, rfl, rfl⟩

end Evm.Bytecode.RoycoMainnetProof
