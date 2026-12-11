/-
  Evm/Bytecode/FalconMainnetProof.lean — Live Ethereum Mainnet Bytecode Verification of Falcon `sUSDf`
  (793-byte `TransparentUpgradeableProxy` `0xc8CF6D79...` → `DELEGATECALL` → 13,041-byte `StakedUSDf` `0x0D132bEE...`)

  Executes BOTH verbatim live Ethereum mainnet contracts byte-for-byte inside Lean 4's pure kernel:
    1. **`mainnet_falcon_totalAssets_underflow_dos_verified`** (Property 1 / `NoFrozenFunds` violation):
       - With `vestingPeriod = 100` (`elapsed = 100 ≥ 100`), calling `totalAssets()` (`0x01e1d114`)
         through the real 793-byte proxy → `DELEGATECALL` → real 13,041-byte `StakedUSDf` impl →
         `STATICCALL` to `USDf.balanceOf(proxy)` SUCCEEDS and returns `500`.
       - After retroactive `vestingPeriod = 1000` (`elapsed = 100 < 1000`, `unvested = 900 > 500`),
         calling `totalAssets()` on the exact same live mainnet bytecode REVERTS with Solidity
         `Panic(0x11)` Arithmetic Underflow (`0x4e487b71...0011`), freezing all ERC-4626 exits!
    2. **`mainnet_falcon_restricted_transfer_bypass_verified`** (Property 2 / `NoUnauthorizedTransfer` violation):
       - With `isRestricted[ALICE] = true` (slot 3 mapping) and `balanceOf[ALICE] = 1_000` (ERC-7201
         `ERC20Storage` mapping), `ALICE` calls `transfer(BOB, 1_000)` (`0xa9059cbb`) through the
         verbatim 793-byte proxy → 13,041-byte `StakedUSDf` impl.
       - Because `StakedUSDf` omits `_update` override, the transfer SUCCEEDS (`ret = 1`),
         moving all `1_000` `sUSDf` shares from restricted `ALICE` (`1_000 → 0`) to `BOB` (`0 → 1_000`).
-/

import Evm.Bytecode.CoreProperties
import Evm.Bytecode.FalconProxyBytecode
import Evm.Bytecode.FalconImplBytecode

namespace Evm.Bytecode.FalconMainnetProof

open Evm
open Evm.Vm
open Evm.Vm.Bytecode
open Evm.Bytecode

def FALCON_PROXY : Address := addr 0xc8CF6D7991f15525488b2A83Df53468D682Ba4B0
def FALCON_IMPL  : Address := addr 0x0D132bEE412E6619a4863AEEdad97541BfDa3F34
def USDF_TOKEN   : Address := addr 0xFa2B947eEc368f42195f24F36d2aF29f7c24CeC2
def ALICE        : Address := addr 0xA11CE
def BOB          : Address := addr 0xB0B

/-- ERC-7201 `ERC4626Storage` slot (`asset` address), verified at offset `0x327c` of live 13KB bytecode. -/
def ERC4626_ASSET_SLOT : Word256 :=
  w256 0x0773e532dfede91f04b12a73d3d2acd361424f41f76b4fb79f090161e36b4e00

/-- ERC-7201 `ERC20Storage` slot (`_balances` mapping), verified at offset `0x31bc` of live 13KB bytecode. -/
def ERC20_BAL_SLOT : Word256 :=
  w256 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00

def SEL_TOTAL_ASSETS : UInt32 := 0x01e1d114
def SEL_TRANSFER     : UInt32 := 0xa9059cbb

/-- Minimal mock `USDf` ERC-20 contract whose `balanceOf(proxy)` returns `500` (`0x01f4`). -/
def mockUsdfBal500 : Array UInt8 :=
  #[0x61, 0x01, 0xf4, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3]

def mkWord32BE (n : Nat) : List UInt8 :=
  let rec go : Nat → List UInt8 → List UInt8
    | 0, acc => acc
    | k + 1, acc => go k (UInt8.ofNat ((n / (2 ^ ((31 - k) * 8))) % 256) :: acc)
  go 32 []

def mappingSlot (key : Nat) (slot : Word256) : Word256 :=
  concreteKeccak (mkWord32BE key ++ mkWord32BE slot.toNat)

def pushW32 (arr : Array UInt8) (v : Nat) : Array UInt8 :=
  let rec go : Nat → Array UInt8 → Array UInt8
    | 0, acc => acc
    | k + 1, acc => go k (acc.push (UInt8.ofNat ((v / (2 ^ (k * 8))) % 256)))
  go 32 arr

def decodeRetWord (bs : List UInt8) : Nat :=
  bs.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0

/-- Check whether `ret` is the exact Solidity `Panic(0x11)` arithmetic underflow revert payload:
    selector `0x4e487b71` (4 bytes) + `0x11` (32-byte uint256). -/
def isSolidityUnderflowPanic (ret : List UInt8) : Bool :=
  ret.length == 36 &&
  ret.take 4 == [0x4e, 0x48, 0x7b, 0x71] &&
  decodeRetWord (ret.drop 4) == 0x11

/-- World state with BOTH verbatim live mainnet Falcon contracts (`793B` proxy + `13,041B` impl). -/
def mkFalconMainnetWorld (vestingPeriod : Nat) : BytecodeWorld :=
  let slot1 : Nat := 1_000 + vestingPeriod * (2 ^ 40)
  let aliceBalSlot := mappingSlot ALICE.toNat ERC20_BAL_SLOT
  let aliceRestrSlot := mappingSlot ALICE.toNat (w256 3)
  { ethBalance     := fun _ => 1_000_000
    storage        := fun a s =>
      if a == FALCON_PROXY then
        if s == EIP1967_IMPL_SLOT then w256 FALCON_IMPL.toNat
        else if s == ERC4626_ASSET_SLOT then w256 USDF_TOKEN.toNat
        else if s == w256 0 then w256 1_000
        else if s == w256 1 then w256 slot1
        else if s == aliceBalSlot then w256 1_000
        else if s == aliceRestrSlot then w256 1
        else w256 0
      else w256 0
    transient      := fun _ _ => w256 0
    code           := fun a =>
      if a == FALCON_PROXY then falconSusdfProxyCode
      else if a == FALCON_IMPL then falconSusdfImplCode
      else if a == USDF_TOKEN then mockUsdfBal500
      else #[]
    keccak         := concreteKeccak
    blockTimestamp := 1_100 }

def txTotalAssets : BytecodeTx :=
  { caller := ALICE, origin := ALICE, to := FALCON_PROXY,
    callValue := 0, calldata := encodeCall0 SEL_TOTAL_ASSETS, gasLimit := 2_000 }

def txRestrictedTransfer : BytecodeTx :=
  { caller := ALICE, origin := ALICE, to := FALCON_PROXY,
    callValue := 0,
    calldata := pushW32 (pushW32 (encodeCall0 SEL_TRANSFER) BOB.toNat) 1_000,
    gasLimit := 3_000 }

def checkFalconUnderflowDoS : Bool :=
  let normalOk :=
    match execBytecodeTx HardforkConfig.cancun (mkFalconMainnetWorld 100) txTotalAssets with
    | .ok (_, ret, _) => ret.length == 32 && decodeRetWord ret == 500
    | .error _        => false
  let dosPanic :=
    match execBytecodeTx HardforkConfig.cancun (mkFalconMainnetWorld 1_000) txTotalAssets with
    | .error (.Reverted ret) => isSolidityUnderflowPanic ret
    | _                      => false
  normalOk && dosPanic

def checkFalconRestrictedTransferBypass : Bool :=
  let aliceBalSlot := mappingSlot ALICE.toNat ERC20_BAL_SLOT
  let bobBalSlot   := mappingSlot BOB.toNat ERC20_BAL_SLOT
  let aliceRestrSlot := mappingSlot ALICE.toNat (w256 3)
  let w0 := mkFalconMainnetWorld 100
  match execBytecodeTx HardforkConfig.cancun w0 txRestrictedTransfer with
  | .ok (w1, ret, _) =>
      (w0.storage FALCON_PROXY aliceRestrSlot == w256 1) &&
      (decodeRetWord ret == 1) &&
      (w1.storage FALCON_PROXY aliceBalSlot == w256 0) &&
      (w1.storage FALCON_PROXY bobBalSlot == w256 1_000)
  | .error _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- **Theorem 1 (Live Mainnet Falcon `sUSDf` `totalAssets()` Underflow DoS — Property 1 Violation)**:
    On the verbatim 793-byte mainnet proxy (`0xc8CF6D79...`) + verbatim 13,041-byte mainnet
    `StakedUSDf` implementation (`0x0D132bEE...`):
    - With `vestingPeriod = 100`, `totalAssets()` succeeds and returns `500`.
    - With retroactive `vestingPeriod = 1_000`, `totalAssets()` REVERTS with Solidity
      `Panic(0x11)` arithmetic underflow (`0x4e487b71...0011`), freezing ERC-4626 exits! -/
theorem mainnet_falcon_totalAssets_underflow_dos_verified :
    falconSusdfProxyCode.size = 793 ∧
    falconSusdfImplCode.size = 13041 ∧
    checkFalconUnderflowDoS = true := by
  refine ⟨by decide, by decide, by decide⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- **Theorem 2 (Live Mainnet Falcon `sUSDf` Restricted Account Transfer Bypass — Property 2 Violation)**:
    On the verbatim 793-byte mainnet proxy + verbatim 13,041-byte mainnet `StakedUSDf` impl,
    an account with `isRestricted[ALICE] = true` calls `transfer(BOB, 1_000)` and SUCCEEDS
    (`ret = 1`), evacuating all `1_000` `sUSDf` shares to `BOB` because `_update` is not overridden! -/
theorem mainnet_falcon_restricted_transfer_bypass_verified :
    checkFalconRestrictedTransferBypass = true := by
  decide

end Evm.Bytecode.FalconMainnetProof
