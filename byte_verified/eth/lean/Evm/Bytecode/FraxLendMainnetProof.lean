/-
  Evm/Bytecode/FraxLendMainnetProof.lean — Live Ethereum Mainnet Bytecode Verification of FraxLend
  (`FraxlendPair` `sfrxETH/FRAX`, `0x78bB3aEC3d855431bd9289fD98dA13F9ebB7ef15`, 24,475 bytes)

  **Segmented / Chunked Pure-Kernel Bytecode Proof** (zero OOM, `< 1.5 GB` RAM):
    - Uses the 24 verified 1KB `CodeTree` chunks (`fraxLendCodeTree`, Yellow Paper §9.4.3
      `PUSH`-skip carries machine-checked in `Evm/Bytecode/FraxLendBytecode.lean`).
    - Splits the full 1,434-step execution of `mint(1, BOB)` (`0x94bf804d`) into 15 independent
      100-step chunk theorems (`chunk_01` .. `chunk_15`), each verified in a fresh Lean 4 kernel
      WHNF cache, and composes them via `execBytecodeFrameLoop_split` + `execBytecodeFrameLoop_of_halted`.

  Proves **`mainnet_fraxlend_mint_zero_asset_free_shares_verified`** (Property 2 / `NoUnauthorizedTransfer`
  value-dilution violation):
    In a reachable post-bad-debt pool state where `totalAsset.amount = 1_000 < totalAsset.shares = 2_000`,
    unauthenticated caller `BOB` invokes `mint(1, BOB)` (`0x94bf804d`).
    Because live mainnet `FraxlendPairCore.sol:603` computes `_amount = _totalAsset.toAmount(_shares, false)`
    (round-DOWN instead of round-UP) and `_deposit()` has no `_amount == 0` guard:
      1. `mint(1, BOB)` SUCCEEDS (`reverted = false`) and returns `_amount = 0` (`32` zero bytes);
      2. `totalAsset.amount` remains `1_000` (zero FRAX pulled from `BOB`);
      3. `totalAsset.shares` increases `2_000 → 2_001` (`+1` unbacked share minted to `BOB`),
         strictly diluting existing lenders' pro-rata claim (`1_000 / 2_000 > 1_000 / 2_001`).
-/

import Evm.Bytecode.CoreProperties
import Evm.Bytecode.FraxLendBytecode

namespace Evm.Bytecode.FraxLendMainnetProof

open Evm
open Evm.Vm
open Evm.Vm.Bytecode
open Evm.Bytecode

def FRAXLEND_PAIR : Address := addr 0x78bB3aEC3d855431bd9289fD98dA13F9ebB7ef15
def FRAX_TOKEN    : Address := addr 0x853d955aCEf822Db058eb8505911ED77F175b99e
def BOB           : Address := addr 0xB0B

def SEL_MINT : UInt32 := 0x94bf804d

/-- Minimal ERC-20 `transferFrom` mock returning `true` (`1`). -/
def mockErc20Ok : Array UInt8 :=
  #[0x60, 0x01, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3]

def pushW32 (arr : Array UInt8) (v : Nat) : Array UInt8 :=
  let rec go : Nat → Array UInt8 → Array UInt8
    | 0, acc => acc
    | k + 1, acc => go k (acc.push (UInt8.ofNat ((v / (2 ^ (k * 8))) % 256)))
  go 32 arr

def decodeRetWord (bs : List UInt8) : Nat :=
  bs.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0

/-- Initial world state with verbatim 24,475-byte mainnet `FraxlendPair` deployed at `FRAXLEND_PAIR`:
    - `depositLimit` (slot `0x07`) = `1_000_000_000`
    - `currentRateInfo` (slot `0x17`): `lastBlock = 100`, `lastTimestamp = 1_000`
    - `totalAsset` (slot `0x1c`): `amount = 1_000` (low 128 bits), `shares = 2_000` (high 128 bits) -/
def fraxLendInitWorld : BytecodeWorld :=
  let totalAssetSlot : Nat := 1_000 + 2_000 * (2 ^ 128)
  let rateInfoSlot   : Nat := 100 + 1_000 * (2 ^ 64)
  { ethBalance     := fun _ => 1_000_000
    storage        := fun a s =>
      if a == FRAXLEND_PAIR then
        if s == w256 0x07 then w256 1_000_000_000
        else if s == w256 0x17 then w256 rateInfoSlot
        else if s == w256 0x1c then w256 totalAssetSlot
        else w256 0
      else w256 0
    transient      := fun _ _ => w256 0
    code           := fun a =>
      if a == FRAXLEND_PAIR then fraxLendMainnetCode
      else if a == FRAX_TOKEN then mockErc20Ok
      else #[]
    keccak         := concreteKeccak
    blockTimestamp := 1_000
    blockNumber    := 100 }

def txMintCalldata : Array UInt8 :=
  pushW32 (pushW32 (encodeCall0 SEL_MINT) 1) BOB.toNat

def ck0 : BcState :=
  ⟨0, [], ByteMem.empty, fraxLendInitWorld, FRAXLEND_PAIR, BOB, BOB, 0,
   txMintCalldata, 8_000, false, false, false, [], []⟩

/-! ### 15 Segmented Checkpoints (`100` steps each, final chunk `34` steps = `1,434` total) -/

def mem1 : ByteMem := (ByteMem.empty).write32 64 (w256 128)
def world1 : BytecodeWorld := fraxLendInitWorld
def ck1 : BcState := ⟨212, [w256 2495578189, w256 2495578189], mem1, world1, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 7577, false, false, false, [], []⟩

def mem2 : ByteMem := mem1
def world2 : BytecodeWorld := world1
def ck2 : BcState := ⟨432, [w256 2495578189, w256 2495578189], mem2, world2, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 7137, false, false, false, [], []⟩

def mem3 : ByteMem := mem2
def world3 : BytecodeWorld := world2
def ck3 : BcState := ⟨652, [w256 2495578189, w256 2495578189], mem3, world3, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 6697, false, false, false, [], []⟩

def mem4 : ByteMem := mem3
def world4 : BytecodeWorld := world3
def ck4 : BcState := ⟨8280, [w256 18210, w256 8281, w256 2827, w256 1, w256 2495578189], mem4, world4, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 6283, false, false, false, [], []⟩

def mem5 : ByteMem := ((((((mem4).write32 64 (w256 288)).write32 128 (w256 0)).write32 160 (w256 0)).write32 192 (w256 0)).write32 224 (w256 0)).write32 256 (w256 0)
def world5 : BytecodeWorld := (world4).setStorage FRAXLEND_PAIR (w256 14) (w256 2)
def ck5 : BcState := ⟨16318, [w256 288, w256 18308, w256 19507, w256 288, w256 8304, w256 0, w256 0, w256 0, w256 0, w256 2827, w256 1, w256 2495578189], mem5, world5, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 5740, false, false, false, [], []⟩

def mem6 : ByteMem := ((((((((mem5).write32 64 (w256 448)).write32 288 (w256 100)).write32 320 (w256 0)).write32 352 (w256 1000)).write32 384 (w256 0)).write32 416 (w256 0)).write32 64 (w256 704)).write32 448 (w256 0)
def world6 : BytecodeWorld := world5
def ck6 : BcState := ⟨18696, [w256 480, w256 0, w256 288, w256 32, w256 64, w256 480, w256 0, w256 18446744073709551615, w256 19517, w256 448, w256 8304, w256 288, w256 0, w256 0, w256 0, w256 0, w256 2827, w256 1, w256 2495578189], mem6, world6, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 5322, false, false, false, [], []⟩

def mem7 : ByteMem := (((((((((((mem6).write32 480 (w256 0)).write32 512 (w256 0)).write32 544 (w256 0)).write32 576 (w256 0)).write32 608 (w256 0)).write32 64 (w256 768)).write32 704 (w256 0)).write32 736 (w256 0)).write32 640 (w256 704)).write32 64 (w256 832)).write32 768 (w256 0)
def world7 : BytecodeWorld := world6
def ck7 : BcState := ⟨18777, [w256 800, w256 0, w256 768, w256 64, w256 512, w256 18446744073709551615, w256 480, w256 672, w256 288, w256 640, w256 32, w256 544, w256 576, w256 0, w256 608, w256 19517, w256 448, w256 8304, w256 288, w256 0, w256 0, w256 0, w256 0, w256 2827, w256 1, w256 2495578189], mem7, world7, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 4996, false, false, false, [], []⟩

def mem8 : ByteMem := (((((mem7).write32 800 (w256 0)).write32 672 (w256 768)).write32 64 (w256 896)).write32 832 (w256 1000)).write32 864 (w256 2000)
def world8 : BytecodeWorld := world7
def ck8 : BcState := ⟨8317, [w256 832, w256 2827, w256 1, w256 2495578189], mem8, world8, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 4577, false, false, false, [], []⟩

def mem9 : ByteMem := mem8
def world9 : BytecodeWorld := world8
def ck9 : BcState := ⟨8352, [w256 1000, w256 1000000000, w256 2827, w256 1, w256 0, w256 832, w256 2495578189], mem9, world9, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 4124, false, false, false, [], []⟩

def mem10 : ByteMem := mem9
def world10 : BytecodeWorld := world9
def ck10 : BcState := ⟨20934, [w256 1000, w256 340282366920938463463374607431768211455, w256 832, w256 340282366920938463463374607431768211455, w256 21117, w256 2827, w256 1461501637330902918203684832716283019655932542975, w256 99841187323991878651857463966695491112958443285409756881630392772141504727511, w256 0, w256 1, w256 5700, w256 0, w256 32, w256 2495578189], mem10, world10, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 3775, false, false, false, [], []⟩

def mem11 : ByteMem := ((((mem10).write32 832 (w256 1000)).write32 864 (w256 2001)).write32 0 (w256 2827)).write32 32 (w256 9)
def world11 : BytecodeWorld := (world10).setStorage FRAXLEND_PAIR (w256 11) (w256 1)
def ck11 : BcState := ⟨20097, [w256 0, w256 1, w256 8280073712559250404106347289418485135337819959821239528146830032199958063968, w256 1, w256 32, w256 100389287136786176327247604509743168900146139575972864366142685224231313322991, w256 0, w256 2827, w256 20975, w256 832, w256 340282366920938463463374607431768211455, w256 21005, w256 864, w256 340282366920938463463374607431768211455, w256 21117, w256 2827, w256 1461501637330902918203684832716283019655932542975, w256 99841187323991878651857463966695491112958443285409756881630392772141504727511, w256 0, w256 1, w256 5700, w256 0, w256 32, w256 2495578189], mem11, world11, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 3123, false, false, false, [], []⟩

def mem12 : ByteMem := (((((((mem11).write32 896 (w256 1)).write32 928 (w256 16156842317565293874272834530371880720966471053262404558597773956279093428224)).write32 932 (w256 2827)).write32 964 (w256 689254264751983795759548818124462845639899213589)).write32 996 (w256 0)).write32 896 (w256 100)).write32 64 (w256 1056)
def world12 : BytecodeWorld := (((world11).setStorage FRAXLEND_PAIR (w256 8280073712559250404106347289418485135337819959821239528146830032199958063968) (w256 1)).setStorage FRAXLEND_PAIR (w256 28) (w256 680564733841876926926749214863536422913000)).setStorage FRAXLEND_PAIR (w256 28) (w256 680905016208797865390212589470968191124456)
def ck12 : BcState := ⟨16345, [w256 21079, w256 896, w256 21117, w256 2827, w256 1461501637330902918203684832716283019655932542975, w256 99841187323991878651857463966695491112958443285409756881630392772141504727511, w256 0, w256 1, w256 5700, w256 0, w256 32, w256 2495578189], mem12, world12, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 1952, false, false, false, [], []⟩

def mem13 : ByteMem := ((((mem12).write32 64 (w256 1120)).write32 1056 (w256 32)).write32 1088 (w256 37714057306076988483118529490347679105585116642029194716945419020321082336612)).writeBytes 0 []
def world13 : BytecodeWorld := ((world12).setEth FRAXLEND_PAIR 1000000).setEth (addr 760669128607807243603077257990330222174652447134) 1000000
def ck13 : BcState := ⟨16357, [w256 1184, w256 1120, w256 23695, w256 32, w256 760669128607807243603077257990330222174652447134, w256 1, w256 1120, w256 1056, w256 23708, w256 0, w256 32, w256 21117, w256 2827, w256 1461501637330902918203684832716283019655932542975, w256 99841187323991878651857463966695491112958443285409756881630392772141504727511, w256 0, w256 1, w256 5700, w256 0, w256 32, w256 2495578189], mem13, world13, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 1506, false, false, false, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩

def mem14 : ByteMem := (((mem13).write32 64 (w256 1184)).write32 1120 (w256 32)).writeBytes 1152 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def world14 : BytecodeWorld := world13
def ck14 : BcState := ⟨21132, [w256 340282366920938463463374607431768211455, w256 0, w256 1184, w256 64, w256 2827, w256 1461501637330902918203684832716283019655932542975, w256 99841187323991878651857463966695491112958443285409756881630392772141504727511, w256 340282366920938463463374607431768211455, w256 1, w256 5700, w256 0, w256 32, w256 2495578189], mem14, world14, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 1146, false, false, false, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩

def mem15 : ByteMem := (((mem14).write32 1184 (w256 0)).write32 1216 (w256 1)).write32 1184 (w256 0)
def world15 : BytecodeWorld := (world14).setStorage FRAXLEND_PAIR (w256 14) (w256 1)
def ck15 : BcState := ⟨5712, [w256 1184, w256 32, w256 2495578189], mem15, world15, FRAXLEND_PAIR, BOB, BOB, 0, txMintCalldata, 577, false, true, false, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩

abbrev fraxSteps (k : Nat) (st : BcState) : EvmResult BcState :=
  execBytecodeSteps (execBytecodeDepth 1) HardforkConfig.cancun fraxLendMainnetCode (some fraxLendCodeTree) k st

section Chunks
set_option maxRecDepth 16384
private theorem chunk_01 : fraxSteps 100 ck0  = .ok ck1  := rfl
private theorem chunk_02 : fraxSteps 100 ck1  = .ok ck2  := rfl
private theorem chunk_03 : fraxSteps 100 ck2  = .ok ck3  := rfl
private theorem chunk_04 : fraxSteps 100 ck3  = .ok ck4  := rfl
private theorem chunk_05 : fraxSteps 100 ck4  = .ok ck5  := rfl
private theorem chunk_06 : fraxSteps 100 ck5  = .ok ck6  := rfl
private theorem chunk_07 : fraxSteps 100 ck6  = .ok ck7  := rfl
private theorem chunk_08 : fraxSteps 100 ck7  = .ok ck8  := rfl
private theorem chunk_09 : fraxSteps 100 ck8  = .ok ck9  := rfl
private theorem chunk_10 : fraxSteps 100 ck9  = .ok ck10 := rfl
private theorem chunk_11 : fraxSteps 100 ck10 = .ok ck11 := rfl
private theorem chunk_12 : fraxSteps 100 ck11 = .ok ck12 := rfl
private theorem chunk_13 : fraxSteps 100 ck12 = .ok ck13 := rfl
private theorem chunk_14 : fraxSteps 100 ck13 = .ok ck14 := rfl
private theorem chunk_15 : fraxSteps  34 ck14 = .ok ck15 := rfl
end Chunks

/-- Composed 1,434-step execution of `mint(1, BOB)` on the 24,475-byte mainnet `FraxlendPair`. -/
theorem fraxLend_mint_exec_eq_ck15 :
    execBytecodeFrameLoop (execBytecodeDepth 1) HardforkConfig.cancun
      fraxLendMainnetCode (some fraxLendCodeTree) 8_000 ck0 = .ok ck15 := by
  have h1 := execBytecodeFrameLoop_split _ _ _ _ 100 7900 ck0 ck1 chunk_01
  have h2 := execBytecodeFrameLoop_split _ _ _ _ 100 7800 ck1 ck2 chunk_02
  have h3 := execBytecodeFrameLoop_split _ _ _ _ 100 7700 ck2 ck3 chunk_03
  have h4 := execBytecodeFrameLoop_split _ _ _ _ 100 7600 ck3 ck4 chunk_04
  have h5 := execBytecodeFrameLoop_split _ _ _ _ 100 7500 ck4 ck5 chunk_05
  have h6 := execBytecodeFrameLoop_split _ _ _ _ 100 7400 ck5 ck6 chunk_06
  have h7 := execBytecodeFrameLoop_split _ _ _ _ 100 7300 ck6 ck7 chunk_07
  have h8 := execBytecodeFrameLoop_split _ _ _ _ 100 7200 ck7 ck8 chunk_08
  have h9 := execBytecodeFrameLoop_split _ _ _ _ 100 7100 ck8 ck9 chunk_09
  have h10 := execBytecodeFrameLoop_split _ _ _ _ 100 7000 ck9 ck10 chunk_10
  have h11 := execBytecodeFrameLoop_split _ _ _ _ 100 6900 ck10 ck11 chunk_11
  have h12 := execBytecodeFrameLoop_split _ _ _ _ 100 6800 ck11 ck12 chunk_12
  have h13 := execBytecodeFrameLoop_split _ _ _ _ 100 6700 ck12 ck13 chunk_13
  have h14 := execBytecodeFrameLoop_split _ _ _ _ 100 6600 ck13 ck14 chunk_14
  have h15 := execBytecodeFrameLoop_split _ _ _ _ 34  6566 ck14 ck15 chunk_15
  have hEnd := execBytecodeFrameLoop_of_halted (execBytecodeDepth 1) HardforkConfig.cancun
    fraxLendMainnetCode (some fraxLendCodeTree) 6566 ck15 rfl
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans
    (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans
      (h14.trans (h15.trans hEnd))))))))))))))

/-- **Theorem (Live Mainnet FraxLend `mint()` Zero-Asset Free Share Dilution)**:
    Executing `mint(1, BOB)` (`0x94bf804d`) directly on the verbatim **24,475-byte** Ethereum
    mainnet `FraxlendPair` (`0x78bB3aEC3d855431bd9289fD98dA13F9ebB7ef15`) succeeds (`reverted = false`)
    with `0` underlying FRAX deposited (`returnData = 32 zero bytes`, `totalAsset.amount = 1_000`
    unchanged) while minting `+1` unbacked share to `BOB` (`totalAsset.shares: 2_000 → 2_001`). -/
theorem mainnet_fraxlend_mint_zero_asset_free_shares_verified :
    ∃ fin,
      execBytecodeFrameLoop (execBytecodeDepth 1) HardforkConfig.cancun
        fraxLendMainnetCode (some fraxLendCodeTree) 8_000 ck0 = .ok fin ∧
      fin.halted = true ∧
      fin.reverted = false ∧
      fin.returnData.length = 32 ∧
      decodeRetWord fin.returnData = 0 ∧
      (fin.world.storage FRAXLEND_PAIR (w256 0x1c)).toNat % (2 ^ 128) = 1_000 ∧
      (fin.world.storage FRAXLEND_PAIR (w256 0x1c)).toNat / (2 ^ 128) = 2_001 := by
  refine ⟨ck15, fraxLend_mint_exec_eq_ck15, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · decide
  · decide

end Evm.Bytecode.FraxLendMainnetProof
