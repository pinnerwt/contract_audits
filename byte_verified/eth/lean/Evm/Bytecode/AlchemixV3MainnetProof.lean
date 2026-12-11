/-
  Evm/Bytecode/AlchemixV3MainnetProof.lean — Verbatim Ethereum Mainnet Bytecode Verification of Alchemix V3
  (`AlchemistV3`, `0xd5F26C90EAD033554BF36227d0bbe993F6f76570`, 24,509 bytes, Solidity 0.8.28)

  Proves `NoFrozenFunds` violation directly on the verbatim 24,509-byte mainnet bytecode:
  With `cumulativeEarmarked = 1000e18` and decayed `_redemptionWeight = 9_400_489_932` (reachable in 2 steps
  because `mulQ128` rounds UP and never hits 0), calling `redeem(100e18)` (`0xdb006a75`) REVERTS with
  `IllegalState()` (`0x4a613c41` = `[74, 97, 60, 65]`), permanently deadlocking `Transmuter.claimRedemption()`.
-/

import Evm.Bytecode.CoreProperties
import Evm.Bytecode.AlchemixV3Bytecode

namespace Evm.Bytecode.AlchemixV3MainnetProof

open Evm Evm.Vm Evm.Vm.Bytecode Evm.Bytecode

def ALCH_ADDR : Address := addr 0xd5F26C90EAD033554BF36227d0bbe993F6f76570
def XMUT_ADDR : Address := addr 0x073598132f37756a7E665FB52f1757463120bd3C

def w32List (v : Nat) : List UInt8 :=
  let rec go : Nat → List UInt8 → List UInt8
    | 0, acc => acc
    | k + 1, acc => go k (acc ++ [UInt8.ofNat ((v / (2 ^ (k * 8))) % 256)])
  go 32 []
def pushW32 (arr : Array UInt8) (v : Nat) : Array UInt8 := (w32List v).foldl (fun a b => a.push b) arr

def alchWorld0 : BytecodeWorld :=
  { ethBalance := fun _ => 1_000_000
    storage := fun a s =>
      if a == ALCH_ADDR then
        if s == w256 5 then w256 (1000 * 10^18)
        else if s == w256 7 then w256 20_000_000
        else if s == w256 14 then w256 (1000 * 10^18)
        else if s == w256 23 then w256 XMUT_ADDR.toNat
        else if s == w256 29 then w256 9_400_489_932
        else if s == w256 30 then w256 (2^128)
        else w256 0
      else w256 0
    transient := fun _ _ => w256 0
    code := fun a => if a == ALCH_ADDR then alchemixV3MainnetCode else #[]
    keccak := concreteKeccak
    blockTimestamp := 1_750_000_000
    blockNumber := 20_000_000 }

def cdRedeem : Array UInt8 := pushW32 (encodeCall0 0xdb006a75) (100 * 10^18)

def ck0 : BcState := ⟨0, [], ByteMem.empty, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 200_000, false, false, false, [], []⟩
def mem1 : ByteMem := (ByteMem.empty).write32 64 (w256 128)
def ck1 : BcState := ⟨320, [w256 3674237557, w256 3674237557], mem1, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 199358, false, false, false, [], []⟩
def mem2 : ByteMem := mem1
def ck2 : BcState := ⟨650, [w256 3674237557, w256 3674237557], mem2, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 198698, false, false, false, [], []⟩
def mem3 : ByteMem := mem2
def ck3 : BcState := ⟨14649, [w256 5600, w256 0, w256 12222, w256 0, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem3, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 198025, false, false, false, [], []⟩
def mem4 : ByteMem := mem3
def ck4 : BcState := ⟨1341, [w256 0, w256 1341, w256 12259, w256 100000000000000000000, w256 1000000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem4, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 197166, false, false, false, [], []⟩
def mem5 : ByteMem := mem4
def ck5 : BcState := ⟨1872, [w256 0, w256 1341, w256 1341, w256 1341, w256 3943, w256 19426, w256 900000000000000000000, w256 1000000000000000000000, w256 900000000000000000000, w256 13008, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem5, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 196623, false, false, false, [], []⟩
def mem6 : ByteMem := mem5
def ck6 : BcState := ⟨5241, [w256 1000000000000000000000, w256 306254130228844617117037146688591390310400000000000000000000, w256 1000000000000000000000, w256 1341, w256 13008, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem6, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 196072, false, false, false, [], []⟩
def mem7 : ByteMem := mem6
def ck7 : BcState := ⟨1872, [w256 129, w256 1341, w256 1341, w256 1341, w256 1341, w256 19635, w256 1, w256 19641, w256 1341, w256 19659, w256 9400489932, w256 12641, w256 306254130228844617117037146688591390310, w256 9400489932, w256 0, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem7, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 195417, false, false, false, [], []⟩
def mem8 : ByteMem := mem7
def ck8 : BcState := ⟨12679, [w256 306254130228844617117037146688591390310, w256 9400489932, w256 0, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem8, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 194851, false, false, false, [], []⟩
def mem9 : ByteMem := mem8
def ck9 : BcState := ⟨1341, [w256 128, w256 3975, w256 0, w256 19719, w256 12944, w256 2878938867849670679201102563116110503871037358920, w256 3943, w256 12750, w256 0, w256 9400489932, w256 0, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem9, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 194310, false, false, false, [], []⟩
def mem10 : ByteMem := mem9
def ck10 : BcState := ⟨3942, [w256 3943, w256 128, w256 3947, w256 1, w256 1341, w256 1341, w256 19641, w256 19751, w256 2878938867849670679201102563116110503871037358920, w256 12944, w256 8460440938, w256 3943, w256 12750, w256 0, w256 9400489932, w256 0, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem10, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 193775, false, false, false, [], []⟩
def mem11 : ByteMem := mem10
def ck11 : BcState := ⟨1342, [w256 129, w256 1341, w256 1341, w256 19635, w256 0, w256 19830, w256 8460440939, w256 7536, w256 6074, w256 0, w256 3943, w256 12750, w256 0, w256 9400489932, w256 8460440939, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem11, alchWorld0, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 193218, false, false, false, [], []⟩
def alchWorld1 : BytecodeWorld := alchWorld0.setStorage ALCH_ADDR (w256 29) (w256 8460440939)
def mem12 : ByteMem := mem11
def ck12 : BcState := ⟨19432, [w256 9400489932, w256 8460440939, w256 12920, w256 12809, w256 12817, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem12, alchWorld1, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 192474, false, false, false, [], []⟩
def mem13 : ByteMem := mem12
def ck13 : BcState := ⟨5189, [w256 30, w256 12789, w256 12796, w256 12803, w256 306254130236084290142218329627458977141, w256 12809, w256 12817, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem13, alchWorld1, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 191922, false, false, false, [], []⟩
def mem14 : ByteMem := mem13
def ck14 : BcState := ⟨3944, [w256 128, w256 3947, w256 0, w256 1341, w256 1341, w256 19719, w256 12796, w256 104212880316048108953956210368723412433590226196669914283840675933180758327296, w256 12803, w256 306254130236084290142218329627458977141, w256 12809, w256 12817, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem14, alchWorld1, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 191284, false, false, false, [], []⟩
def mem15 : ByteMem := mem14
def ck15 : BcState := ⟨19647, [w256 1, w256 8443, w256 340282366920938463463374607431768211456, w256 19751, w256 104212880316048108953956210368723412433590226196669914283840675933180758327296, w256 12796, w256 306254130236084290142218329627458977141, w256 12803, w256 306254130236084290142218329627458977141, w256 12809, w256 12817, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem15, alchWorld1, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 190741, false, false, false, [], []⟩
def alchWorld2 : BytecodeWorld := alchWorld1.setStorage ALCH_ADDR (w256 30) (w256 306254130236084290142218329627458977141)
def mem16 : ByteMem := mem15
def ck16 : BcState := ⟨1343, [w256 1341, w256 0, w256 3943, w256 19678, w256 1000000000000000000000, w256 306254130236084290142218329627458977141, w256 12809, w256 1000000000000000000000, w256 12817, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem16, alchWorld2, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 189996, false, false, false, [], []⟩
def mem17 : ByteMem := mem16
def ck17 : BcState := ⟨19384, [w256 306254130236084290142218329627458977141000000000000000000000, w256 1341, w256 128, w256 19733, w256 0, w256 12809, w256 306254130236084290142218329627458977141000000000000000000000, w256 12817, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem17, alchWorld2, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 189449, false, false, false, [], []⟩
def mem18 : ByteMem := mem17
def ck18 : BcState := ⟨1868, [w256 1341, w256 1341, w256 0, w256 3943, w256 19764, w256 85905101346785669317880892897475166208, w256 12809, w256 900000000021275486857, w256 12817, w256 1000000000000000000000, w256 100000000000000000000, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem18, alchWorld2, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 188903, false, false, false, [], []⟩
def mem19 : ByteMem := (mem18).write32 0 (w256 33642950817622556818214400450353628737674261733361378269924024702000867311616)
def ck19 : BcState := ⟨12903, [w256 0, w256 4, w256 900000000021275486858, w256 99999999978724513142, w256 1341, w256 1341, w256 1399, w256 1416, w256 3674237557], mem19, alchWorld2, ALCH_ADDR, XMUT_ADDR, XMUT_ADDR, 0, cdRedeem, 188405, false, true, true, [74, 97, 60, 65], []⟩

abbrev alchSteps (k : Nat) (st : BcState) : EvmResult BcState :=
  execBytecodeSteps (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) k st

section Chunks
set_option maxRecDepth 16384
private theorem chunk_1 : alchSteps 150 ck0 = .ok ck1 := rfl
private theorem chunk_2 : alchSteps 150 ck1 = .ok ck2 := rfl
private theorem chunk_3 : alchSteps 150 ck2 = .ok ck3 := rfl
private theorem chunk_4 : alchSteps 150 ck3 = .ok ck4 := rfl
private theorem chunk_5 : alchSteps 150 ck4 = .ok ck5 := rfl
private theorem chunk_6 : alchSteps 150 ck5 = .ok ck6 := rfl
private theorem chunk_7 : alchSteps 150 ck6 = .ok ck7 := rfl
private theorem chunk_8 : alchSteps 150 ck7 = .ok ck8 := rfl
private theorem chunk_9 : alchSteps 150 ck8 = .ok ck9 := rfl
private theorem chunk_10 : alchSteps 150 ck9 = .ok ck10 := rfl
private theorem chunk_11 : alchSteps 150 ck10 = .ok ck11 := rfl
private theorem chunk_12 : alchSteps 150 ck11 = .ok ck12 := rfl
private theorem chunk_13 : alchSteps 150 ck12 = .ok ck13 := rfl
private theorem chunk_14 : alchSteps 150 ck13 = .ok ck14 := rfl
private theorem chunk_15 : alchSteps 150 ck14 = .ok ck15 := rfl
private theorem chunk_16 : alchSteps 150 ck15 = .ok ck16 := rfl
private theorem chunk_17 : alchSteps 150 ck16 = .ok ck17 := rfl
private theorem chunk_18 : alchSteps 150 ck17 = .ok ck18 := rfl
private theorem chunk_19 : alchSteps 135 ck18 = .ok ck19 := rfl
end Chunks

theorem mainnet_alchemix_v3_redeem_deadlock_illegal_state_verified :
    ∃ st,
      execBytecodeFrameLoop (execBytecodeDepth 1) HardforkConfig.cancun
        alchemixV3MainnetCode (some alchemixV3CodeTree) 2835 ck0 = .ok st ∧
      st.halted = true ∧
      st.reverted = true ∧
      st.returnData = [0x4a, 0x61, 0x3c, 0x41] := by
  refine ⟨ck19, ?_, rfl, rfl, rfl⟩
  have h1 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 2685 ck0 ck1 chunk_1
  have h2 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 2535 ck1 ck2 chunk_2
  have h3 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 2385 ck2 ck3 chunk_3
  have h4 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 2235 ck3 ck4 chunk_4
  have h5 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 2085 ck4 ck5 chunk_5
  have h6 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 1935 ck5 ck6 chunk_6
  have h7 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 1785 ck6 ck7 chunk_7
  have h8 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 1635 ck7 ck8 chunk_8
  have h9 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 1485 ck8 ck9 chunk_9
  have h10 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 1335 ck9 ck10 chunk_10
  have h11 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 1185 ck10 ck11 chunk_11
  have h12 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 1035 ck11 ck12 chunk_12
  have h13 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 885 ck12 ck13 chunk_13
  have h14 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 735 ck13 ck14 chunk_14
  have h15 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 585 ck14 ck15 chunk_15
  have h16 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 435 ck15 ck16 chunk_16
  have h17 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 285 ck16 ck17 chunk_17
  have h18 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 150 135 ck17 ck18 chunk_18
  have h19 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun alchemixV3MainnetCode (some alchemixV3CodeTree) 135 0 ck18 ck19 chunk_19
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]; rfl

end Evm.Bytecode.AlchemixV3MainnetProof
