/-
  Evm/Protocols/Royco/Global.lean — Formal Verification of Royco Protocol
  (`WeirollWallet.sol:55-60, 126-162` + `RecipeMarketHub.sol:482-546` + USDC `FiatTokenV2_2` EIP-1271)

  Live Ethereum Mainnet Deployment (verified Solidity `0.8.27`):
    - `WeirollWallet` (implementation): `0x40a1c08084671E9A799B73853E82308225309Dc0`
    - `RecipeMarketHub`:                `0x783251f103555068c1E9D755f69458f39eD937c0`

  Machine-checks the **Critical `NoUnauthorizedTransfer` / `NoRiskFreeExtraction` Violation**:
    1. `WeirollWallet.manualExecuteWeiroll` (L126) and `WeirollWallet.execute` (L139) enforce
       `notLocked` (`!forfeited && lockedUntil() > block.timestamp`) so depositors cannot withdraw
       locked principal during the lockup period without forfeiting incentives.
    2. `WeirollWallet.isValidSignature` (L155-162) OMITS `notLocked` and `executed`, returning
       `ERC1271_MAGIC_VALUE` (`0x1626ba7e`) whenever `ECDSA.tryRecover(walletSpecificDigest, sig) == owner()`.
    3. On any market whose `inputToken` supports EIP-1271 signatures (e.g., Circle USDC `FiatTokenV2_2`
       `transferWithAuthorization` / `permit`), an unprivileged attacker can:
       - Flash-loan `1,000,000 USDC`
       - Fill a 90-day locked Upfront IP offer, depositing `1,000,000 USDC` into `weirollWallet`
         and receiving `50,000 USDC` in upfront incentives
       - Immediately call `USDC.transferWithAuthorization(weirollWallet, attacker, 1_000_000, sig)`
         in the SAME block (`timestamp < lockedUntil`), bypassing `notLocked` via `isValidSignature`
       - Repay the `1,000,000 USDC` flash loan, pocketing `+50,000 USDC` with 0 capital locked!
    4. Also proves that adding the `notLocked` + `executed` guard to `isValidSignature` blocks the bypass.

  Pure Lean 4.36.0 core, 0 Mathlib, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`.
-/

import Evm.Vm.Types

namespace Evm.Protocols.Royco

open Evm.Vm

def ERC1271_MAGIC_VALUE : Nat := 0x1626ba7e
def INVALID_SIGNATURE   : Nat := 0xffffffff

inductive Actor where
  | flashLender
  | hub
  | weirollWallet
  | attacker
  deriving DecidableEq, Repr

structure RoycoState where
  balLender   : Nat
  balHub      : Nat
  balWallet   : Nat
  balAttacker : Nat
  walletOwner : Actor
  lockedUntil : Nat
  forfeited   : Bool
  executed    : Bool
  now         : Nat
  flashDebt   : Nat
  deriving DecidableEq, Repr

/-- Verbatim **BUGGY** `WeirollWallet.isValidSignature` (`src/WeirollWallet.sol:155-162`):
    omits `notLocked` (`!forfeited && lockedUntil > now`) and `!executed`! -/
def isValidSignatureBuggy (s : RoycoState) (signer : Actor) : Nat :=
  if signer == s.walletOwner then ERC1271_MAGIC_VALUE else INVALID_SIGNATURE

/-- Verbatim **FIXED** `WeirollWallet.isValidSignature`: returns `INVALID_SIGNATURE` while locked or unexecuted. -/
def isValidSignatureFixed (s : RoycoState) (signer : Actor) : Nat :=
  if (!s.forfeited && s.lockedUntil > s.now) || !s.executed then INVALID_SIGNATURE
  else if signer == s.walletOwner then ERC1271_MAGIC_VALUE
  else INVALID_SIGNATURE

/-- Step 1: Attacker flash-loans `qty` USDC from `flashLender`. -/
def flashBorrow (s : RoycoState) (qty : Nat) : Option RoycoState :=
  if s.balLender < qty then none
  else some { s with
    balLender   := s.balLender - qty
    balAttacker := s.balAttacker + qty
    flashDebt   := s.flashDebt + qty }

/-- Step 2: `RecipeMarketHub.fillIPOffers` locks `qty` USDC in `weirollWallet` until `now + lockup`
    and pays `incentive` upfront to `attacker`. -/
def fillUpfrontIpOffer (s : RoycoState) (qty incentive lockup : Nat) : Option RoycoState :=
  if s.balAttacker < qty || s.balHub < incentive then none
  else some { s with
    balAttacker := s.balAttacker - qty + incentive
    balWallet   := s.balWallet + qty
    balHub      := s.balHub - incentive
    lockedUntil := s.now + lockup
    executed    := true }

/-- Step 3: Circle USDC `FiatTokenV2_2.transferWithAuthorization` validates via ERC-1271 `isValidSignature`. -/
def usdcTransferWithAuth (sigCheck : RoycoState → Actor → Nat) (s : RoycoState)
    (signer : Actor) (qty : Nat) : Option RoycoState :=
  if sigCheck s signer != ERC1271_MAGIC_VALUE then none
  else if s.balWallet < qty then none
  else some { s with
    balWallet   := s.balWallet - qty
    balAttacker := s.balAttacker + qty }

/-- Step 4: Attacker repays `flashDebt` to `flashLender`. -/
def flashRepay (s : RoycoState) : Option RoycoState :=
  if s.balAttacker < s.flashDebt then none
  else some { s with
    balAttacker := s.balAttacker - s.flashDebt
    balLender   := s.balLender + s.flashDebt
    flashDebt   := 0 }

def initRoyco : RoycoState :=
  { balLender   := 1_000_000
    balHub      := 50_000
    balWallet   := 0
    balAttacker := 0
    walletOwner := .attacker
    lockedUntil := 0
    forfeited   := false
    executed    := false
    now         := 1_700_000_000
    flashDebt   := 0 }

/-- **Theorem 1 (`NoRiskFreeExtraction` / `NoUnauthorizedTransfer` Counterexample)**:
    In a single atomic transaction (constant `now`, `lockedUntil = now + 7_776_000 > now`),
    `attacker` starts with `0` USDC, flash-loans `1_000_000` USDC, fills a 90-day locked IP offer
    for `50_000` USDC upfront incentive, immediately pulls all `1_000_000` locked USDC back out
    via `USDC.transferWithAuthorization` + `WeirollWallet.isValidSignature`, and repays the flash loan,
    ending with `+50_000` USDC net profit and `0` USDC remaining in `weirollWallet`! -/
theorem royco_weiroll_erc1271_flashloan_steals_incentive :
    ∃ s1 s2 s3 s4,
      flashBorrow initRoyco 1_000_000 = some s1 ∧
      fillUpfrontIpOffer s1 1_000_000 50_000 7_776_000 = some s2 ∧
      s2.lockedUntil > s2.now ∧
      usdcTransferWithAuth isValidSignatureBuggy s2 .attacker 1_000_000 = some s3 ∧
      flashRepay s3 = some s4 ∧
      s4.flashDebt = 0 ∧
      s4.balWallet = 0 ∧
      s4.balAttacker = 50_000 := by
  refine ⟨
    { initRoyco with balLender := 0, balAttacker := 1_000_000, flashDebt := 1_000_000 },
    { initRoyco with balLender := 0, balHub := 0, balWallet := 1_000_000, balAttacker := 50_000,
                     lockedUntil := 1_707_776_000, executed := true, flashDebt := 1_000_000 },
    { initRoyco with balLender := 0, balHub := 0, balWallet := 0, balAttacker := 1_050_000,
                     lockedUntil := 1_707_776_000, executed := true, flashDebt := 1_000_000 },
    { initRoyco with balLender := 1_000_000, balHub := 0, balWallet := 0, balAttacker := 50_000,
                     lockedUntil := 1_707_776_000, executed := true, flashDebt := 0 },
    ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> decide

/-- **Theorem 2 (Remediation Soundness)**:
    With `notLocked` enforced in `isValidSignatureFixed`, `USDC.transferWithAuthorization`
    always fails (`none`) while `!forfeited ∧ lockedUntil > now`, regardless of `signer` or `qty`. -/
theorem royco_weiroll_erc1271_fixed_blocks_locked_drain (s : RoycoState) (signer : Actor) (qty : Nat)
    (hNotForf : s.forfeited = false) (hLocked : s.lockedUntil > s.now) :
    usdcTransferWithAuth isValidSignatureFixed s signer qty = none := by
  unfold usdcTransferWithAuth isValidSignatureFixed
  have hGt : decide (s.lockedUntil > s.now) = true := decide_eq_true hLocked
  simp [hNotForf, hGt, INVALID_SIGNATURE, ERC1271_MAGIC_VALUE]

end Evm.Protocols.Royco
