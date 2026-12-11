/-
  Evm/Bytecode/InverseDbrMainnetProof.lean — Verbatim Ethereum Mainnet Bytecode Verification of Inverse Finance FiRM
  (`DolaBorrowingRights`, `0xAD038Eb671c44b853887A7E32528FaB35dC5D710`, 6,937 bytes, Solidity 0.8.13, immutable)

  Executes the verbatim **6,937-byte Ethereum mainnet `DolaBorrowingRights`** runtime bytecode
  byte-for-byte inside Lean 4's pure kernel (segmented via `execBytecodeFrameLoop_split`):
    - **`mainnet_inverse_firm_dbr_retroactive_accrual_verified`** (`NoUnauthorizedTransfer` violation):
      Starting with `markets[MKT] = true`, `balances[VICTIM] = 10_000e18` DBR, `debts[VICTIM] = 0`,
      `dueTokensAccrued[VICTIM] = 0`, and stale `lastUpdated[VICTIM] = T0 = 1_700_000_000` (from either
      a prior full repayment or a permissionless `accrueDueTokens(VICTIM)` call at `T0`), at block
      timestamp `T1 = T0 + 182.5 days = 1_715_768_000`:
        1. `MKT` calls `onBorrow(VICTIM, 100_000e18)` (`0xf7f11fb7`) -> **SUCCEEDS (`reverted = false`)**,
           sets `debts[VICTIM] = 100_000e18`, and **leaves `lastUpdated[VICTIM] = T0` UNCHANGED** because
           `accrueDueTokens` skips updating `lastUpdated[user]` whenever `accrued == 0 && lastUpdated[user] != 0`.
        2. Immediately in the **SAME BLOCK `T1`**, `deficitOf(VICTIM)` (`0x36459f04`) returns
           **`40_000e18`** (50,000 DBR phantom retroactive accrual minus victim's 10,000 DBR balance),
           enabling immediate permissionless `Market.forceReplenish` + `Market.liquidate` backrun!

  Pure Lean 4.36.0 core, 0 Mathlib, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`.
-/

import Evm.Bytecode.CoreProperties
import Evm.Bytecode.InverseDbrBytecode

namespace Evm.Bytecode.InverseDbrMainnetProof

open Evm
open Evm.Vm
open Evm.Vm.Bytecode
open Evm.Bytecode

def DBR_ADDR    : Address := addr 0xAD038Eb671c44b853887A7E32528FaB35dC5D710
def MKT_ADDR    : Address := addr 0x48BA574Edf0bc4E2E40B529863aaA6a67c264E7C
def VICTIM_ADDR : Address := addr 0xA11CE

def T0 : Nat := 1_700_000_000
def T1 : Nat := 1_715_768_000 -- T0 + 182.5 days (365 days / 2)
def BAL_INIT   : Nat := 10_000 * 10^18
def BORROW_AMT : Nat := 100_000 * 10^18

def w32List (v : Nat) : List UInt8 :=
  let rec go : Nat → List UInt8 → List UInt8
    | 0, acc => acc
    | k + 1, acc => go k (acc ++ [UInt8.ofNat ((v / (2 ^ (k * 8))) % 256)])
  go 32 []

def pushW32 (arr : Array UInt8) (v : Nat) : Array UInt8 :=
  (w32List v).foldl (fun a b => a.push b) arr

def mapSlot (key : Nat) (slot : Nat) : Word256 :=
  concreteKeccak (w32List key ++ w32List slot)

def SLOT_MKT    : Word256 := mapSlot MKT_ADDR.toNat 11
def SLOT_BAL    : Word256 := mapSlot VICTIM_ADDR.toNat 7
def SLOT_DEBT   : Word256 := mapSlot VICTIM_ADDR.toNat 12
def SLOT_DUE    : Word256 := mapSlot VICTIM_ADDR.toNat 13
def SLOT_LASTUP : Word256 := mapSlot VICTIM_ADDR.toNat 14

def dbrWorld0 : BytecodeWorld :=
  { ethBalance     := fun _ => 1_000_000
    storage        := fun a s =>
      if a == DBR_ADDR then
        if s == SLOT_MKT then w256 1
        else if s == SLOT_BAL then w256 BAL_INIT
        else if s == SLOT_LASTUP then w256 T0
        else w256 0
      else w256 0
    transient      := fun _ _ => w256 0
    code           := fun a => if a == DBR_ADDR then inverseDbrMainnetCode else #[]
    keccak         := concreteKeccak
    blockTimestamp := T1
    blockNumber    := 20_000_000 }

def dbrWorld0Post : BytecodeWorld :=
  { dbrWorld0 with
    storage := fun a s =>
      if a == DBR_ADDR && s == SLOT_DEBT then w256 BORROW_AMT
      else dbrWorld0.storage a s }

def cdOnBorrow : Array UInt8 := pushW32 (pushW32 (encodeCall0 0xf7f11fb7) VICTIM_ADDR.toNat) BORROW_AMT
def cdDeficit  : Array UInt8 := pushW32 (encodeCall0 0x36459f04) VICTIM_ADDR.toNat

def obCk0 : BcState :=
  ⟨0, [], ByteMem.empty, dbrWorld0, DBR_ADDR, MKT_ADDR, MKT_ADDR, 0,
   cdOnBorrow, 200_000, false, false, false, [], []⟩

def obMem1 : ByteMem := (ByteMem.empty).write32 64 (w256 128)
def obCk1 : BcState := ⟨5971, [w256 4, w256 1362, w256 0, w256 0, w256 32, w256 68, w256 659918, w256 697, w256 4159774647], obMem1, dbrWorld0, DBR_ADDR, MKT_ADDR, MKT_ADDR, 0, cdOnBorrow, 199627, false, false, false, [], []⟩

def obMem2 : ByteMem := (((((((obMem1).write32 0 (w256 415202879713622776277673846403670361136897085052)).write32 32 (w256 11)).write32 0 (w256 659918)).write32 32 (w256 12)).write32 32 (w256 14)).write32 0 (w256 659918)).write32 32 (w256 14)
def obCk2 : BcState := ⟨6454, [w256 1700000000, w256 0, w256 1715768000, w256 1700000000, w256 2971, w256 0, w256 31536000, w256 0, w256 0, w256 659918, w256 5335, w256 100000000000000000000000, w256 659918, w256 697, w256 4159774647], obMem2, dbrWorld0, DBR_ADDR, MKT_ADDR, MKT_ADDR, 0, cdOnBorrow, 198815, false, false, false, [], []⟩

def obMem3 : ByteMem := ((obMem2).write32 0 (w256 659918)).write32 32 (w256 14)
def obCk3 : BcState := ⟨2496, [w256 1461501637330902918203684832716283019655932542976, w256 1, w256 659918, w256 5344, w256 100000000000000000000000, w256 659918, w256 697, w256 4159774647], obMem3, dbrWorld0, DBR_ADDR, MKT_ADDR, MKT_ADDR, 0, cdOnBorrow, 198347, false, false, false, [], []⟩

def obMem4 : ByteMem := (((obMem3).write32 0 (w256 659918)).write32 32 (w256 12)).write32 32 (w256 14)
def obCk4 : BcState := ⟨2578, [w256 659918, w256 0, w256 0, w256 0, w256 0, w256 0, w256 659918, w256 5344, w256 100000000000000000000000, w256 659918, w256 697, w256 4159774647], obMem4, dbrWorld0, DBR_ADDR, MKT_ADDR, MKT_ADDR, 0, cdOnBorrow, 197764, false, false, false, [], []⟩

def obMem5 : ByteMem := (((((obMem4).write32 0 (w256 659918)).write32 32 (w256 7)).write32 32 (w256 13)).write32 0 (w256 659918)).write32 32 (w256 12)
def obCk5 : BcState := ⟨6604, [w256 0, w256 0, w256 100000000000000000000000, w256 5222, w256 0, w256 100344358712946412490057267972637785340456537265262213612641027610976630826550, w256 100000000000000000000000, w256 100000000000000000000000, w256 659918, w256 697, w256 4159774647], obMem5, dbrWorld0, DBR_ADDR, MKT_ADDR, MKT_ADDR, 0, cdOnBorrow, 197064, false, false, false, [], []⟩

def obMem6 : ByteMem := obMem5
def obCk6 : BcState := ⟨698, [w256 4159774647], obMem6, dbrWorld0Post, DBR_ADDR, MKT_ADDR, MKT_ADDR, 0, cdOnBorrow, 196923, false, true, false, [], []⟩

def dfCk0 : BcState :=
  ⟨0, [], ByteMem.empty, dbrWorld0Post, DBR_ADDR, VICTIM_ADDR, VICTIM_ADDR, 0,
   cdDeficit, 200_000, false, false, false, [], []⟩

def dfMem1 : ByteMem := (ByteMem.empty).write32 64 (w256 128)
def dfCk1 : BcState := ⟨6010, [w256 36, w256 0, w256 4, w256 876, w256 659918, w256 664, w256 910532356], dfMem1, dbrWorld0Post, DBR_ADDR, VICTIM_ADDR, VICTIM_ADDR, 0, cdDeficit, 199631, false, false, false, [], []⟩

def dfMem2 : ByteMem := (((dfMem1).write32 0 (w256 659918)).write32 32 (w256 12)).write32 32 (w256 14)
def dfCk2 : BcState := ⟨6582, [w256 50000000000000000000000, w256 2564, w256 0, w256 100000000000000000000000, w256 0, w256 659918, w256 664, w256 910532356], dfMem2, dbrWorld0Post, DBR_ADDR, VICTIM_ADDR, VICTIM_ADDR, 0, cdDeficit, 199048, false, false, false, [], []⟩

def dfMem3 : ByteMem := ((((((dfMem2).write32 0 (w256 659918)).write32 32 (w256 7)).write32 32 (w256 13)).write32 0 (w256 659918)).write32 32 (w256 7)).write32 32 (w256 13)
def dfCk3 : BcState := ⟨6588, [w256 50000000000000000000000, w256 0, w256 0, w256 50000000000000000000000, w256 2680, w256 10000000000000000000000, w256 50000000000000000000000, w256 100000000000000000000000, w256 0, w256 659918, w256 664, w256 910532356], dfMem3, dbrWorld0Post, DBR_ADDR, VICTIM_ADDR, VICTIM_ADDR, 0, cdDeficit, 198232, false, false, false, [], []⟩

def dfMem4 : ByteMem := (dfMem3).write32 128 (w256 40000000000000000000000)
def dfCk4 : BcState := ⟨596, [w256 128, w256 32, w256 910532356], dfMem4, dbrWorld0Post, DBR_ADDR, VICTIM_ADDR, VICTIM_ADDR, 0, cdDeficit, 198047, false, true, false, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 120, 103, 131, 38, 234, 201, 0, 0, 0], []⟩

abbrev dbrSteps (k : Nat) (st : BcState) : EvmResult BcState :=
  execBytecodeSteps (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) k st

section Chunks
set_option maxRecDepth 16384
private theorem ob_chunk_01 : dbrSteps 100 obCk0 = .ok obCk1 := rfl
private theorem ob_chunk_02 : dbrSteps 100 obCk1 = .ok obCk2 := rfl
private theorem ob_chunk_03 : dbrSteps 100 obCk2 = .ok obCk3 := rfl
private theorem ob_chunk_04 : dbrSteps 100 obCk3 = .ok obCk4 := rfl
private theorem ob_chunk_05 : dbrSteps 100 obCk4 = .ok obCk5 := rfl
private theorem ob_chunk_06 : dbrSteps  15 obCk5 = .ok obCk6 := rfl

private theorem df_chunk_01 : dbrSteps 100 dfCk0 = .ok dfCk1 := rfl
private theorem df_chunk_02 : dbrSteps 100 dfCk1 = .ok dfCk2 := rfl
private theorem df_chunk_03 : dbrSteps 100 dfCk2 = .ok dfCk3 := rfl
private theorem df_chunk_04 : dbrSteps  56 dfCk3 = .ok dfCk4 := rfl
end Chunks

set_option maxRecDepth 16384 in
/-- **VERBATIM MAINNET BYTECODE PROOF (`Inverse Finance FiRM DolaBorrowingRights`, 6,937B)**:
    1. Executing `onBorrow(VICTIM, 100_000e18)` at `T1 = T0 + 182.5 days` with `debts[VICTIM] = 0`
       and stale `lastUpdated[VICTIM] = T0` succeeds (`reverted = false`), sets `debts[VICTIM] = 100_000e18`,
       and **leaves `lastUpdated[VICTIM] = T0` UNCHANGED**.
    2. Immediately in the **SAME BLOCK `T1`**, `deficitOf(VICTIM)` returns **`40_000e18`** DBR
       (50,000 DBR phantom retroactive accrual minus victim's 10,000 DBR balance), enabling instant
       permissionless `Market.forceReplenish` + `Market.liquidate` backrun! -/
theorem mainnet_inverse_firm_dbr_retroactive_accrual_verified :
    ∃ st1 st2,
      execBytecodeFrameLoop (execBytecodeDepth 1) HardforkConfig.cancun
        inverseDbrMainnetCode (some inverseDbrCodeTree) 515 obCk0 = .ok st1 ∧
      st1.reverted = false ∧
      st1.world.storage DBR_ADDR SLOT_DEBT = w256 BORROW_AMT ∧
      st1.world.storage DBR_ADDR SLOT_LASTUP = w256 T0 ∧
      execBytecodeFrameLoop (execBytecodeDepth 1) HardforkConfig.cancun
        inverseDbrMainnetCode (some inverseDbrCodeTree) 356
        ⟨0, [], ByteMem.empty, st1.world, DBR_ADDR, VICTIM_ADDR, VICTIM_ADDR, 0,
         cdDeficit, 200_000, false, false, false, [], []⟩ = .ok st2 ∧
      st2.reverted = false ∧
      st2.returnData = w32List (40_000 * 10^18) := by
  refine ⟨obCk6, dfCk4, ?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · have h1 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100 415 obCk0 obCk1 ob_chunk_01
    have h2 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100 315 obCk1 obCk2 ob_chunk_02
    have h3 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100 215 obCk2 obCk3 ob_chunk_03
    have h4 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100 115 obCk3 obCk4 ob_chunk_04
    have h5 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100  15 obCk4 obCk5 ob_chunk_05
    have h6 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree)  15   0 obCk5 obCk6 ob_chunk_06
    rw [h1, h2, h3, h4, h5, h6]; rfl
  · rfl
  · rfl
  · have h1 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100 256 dfCk0 dfCk1 df_chunk_01
    have h2 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100 156 dfCk1 dfCk2 df_chunk_02
    have h3 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 100  56 dfCk2 dfCk3 df_chunk_03
    have h4 := execBytecodeFrameLoop_split (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree)  56   0 dfCk3 dfCk4 df_chunk_04
    change execBytecodeFrameLoop (execBytecodeDepth 1) HardforkConfig.cancun inverseDbrMainnetCode (some inverseDbrCodeTree) 356 dfCk0 = .ok dfCk4
    rw [h1, h2, h3, h4]; rfl
  · rfl

end Evm.Bytecode.InverseDbrMainnetProof
