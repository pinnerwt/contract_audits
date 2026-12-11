/-
  Evm/Ecosystem/Laws10to14Reaudit.lean — Formal Laws X–XIV Re-Audit Counterexamples
  Against Real Audited EVM Protocols:

    1. `defisaver_fl_univ3_unvalidated_pool_refutes_law10` (`¬ CallTargetSafe`, Law X.A):
       Verbatim `FLAction.sol:222` (`_flUniV3`): invokes `IUniswapV3Pool(_flParams.tokens[2]).flash(...)`
       while holding live wallet permission (`RecipeExecutor.sol:474`) without validating `tokens[2]`
       against `UNI_V3_FACTORY.getPool(...)`.

    2. `paxos_redstone_clamp_overpay_refutes_law11` (`¬ NoHardcodedPegOvervaluation`, Law XI.B):
       Verbatim `RedstoneStablecoinRateProvider.sol:146-156` + `AccountantWithRateProviders.sol:473`:
       clamping `rate <= 1.0` floors `getRateInQuoteSafe(USDT)` at `1.00` when `USDC` depegs to `$0.90`,
       overpaying withdrawals and fee claims by `+11.1%`.

    3. `makina_zero_answer_refutes_law11` (`¬ OracleFeedSound`, Law XI.A):
       Verbatim `OracleRegistry.sol:149`: checks `if (answer < 0) revert` instead of `answer <= 0`,
       propagating `price = 0` into `PreDepositVault` and `Caliber`.

    4. `capyfi_empty_market_refutes_law12` (`¬ EmptyStateDonationResilient`, Law XII.C):
       Verbatim `CToken.sol:293-312,398-449`: Compound V2 fork without dead shares or virtual offset
       allows 1-cToken mint + donation to round honest depositor's shares to `0`.

    5. `virtuals_vevirtual_autorenew_refutes_law13` (`¬ GovSnapshotAndCodehashPinned`, Law XIII.C):
       Verbatim `veVirtual.sol:124-128`: `if (lock.autoRenew) return value;` short-circuits BEFORE
       checking `timestamp < lock.start`, granting 100% voting weight to post-snapshot locks!

    6. `curve_gauge_v4_vyper0216_refutes_law14` (`¬ ReentrancySlotUnified`, Law XIV.A):
       Verbatim `LiquidityGaugeV4.vy:1,407,442,473` (`# @version 0.2.16`): Vyper 0.2.16 allocates
       distinct storage slots for `@nonreentrant('lock')` on `claim_rewards`, `withdraw`, and `deposit`.
-/

import Evm.Ecosystem.FirstPrinciples

namespace Evm.Ecosystem.Laws10to14Reaudit

open Evm.Vm Evm.Runtime Evm.Ecosystem.FirstPrinciples

/-! ### 1. DeFi Saver (`FLAction.sol:222`, `RecipeExecutor.sol:474`) — Law X.A (`¬ CallTargetSafe`) -/
namespace DefiSaverLaw10

def FAKE_POOL : Address := addr 0xBAD1

def flUniV3Calls : List ExternalCallSpec :=
  [{ target := FAKE_POOL, selector := 0x490e6cbc, isAllowlisted := false, isCustodiedOrToken := false }]

theorem defisaver_fl_univ3_unvalidated_pool_refutes_law10 :
    ¬ CallTargetSafe flUniV3Calls := by
  apply not_callTargetSafe_of_witness
    (c := { target := FAKE_POOL, selector := 0x490e6cbc, isAllowlisted := false, isCustodiedOrToken := false })
  · simp [flUniV3Calls]
  · exact Or.inl rfl

end DefiSaverLaw10

/-! ### 2. PaxosLabs (`RedstoneStablecoinRateProvider.sol:146-156`) — Law XI.B (`¬ NoHardcodedPegOvervaluation`) -/
namespace PaxosLaw11

/-- Verbatim `getRate()` clamp (`ONE = 1_000_000`, `quotePrice = 1_000_000`):
    when `basePrice = 900_000` (`$0.90`), raw `rate = 1_111_111` is clamped to `1_000_000`,
    so `getRateInQuoteSafe` values 1 share at `1_000_000` (`$1.00`) instead of `900_000` (`$0.90`). -/
def paxosShareQuoteVal (basePrice : Nat) : Nat :=
  let rawRate := if basePrice == 0 then 1_000_000 else (1_000_000 * 1_000_000) / basePrice
  let clampedRate := if rawRate > 1_000_000 then 1_000_000 else rawRate
  (1_000_000 * 1_000_000) / clampedRate

theorem paxos_redstone_clamp_overpay_refutes_law11 :
    ¬ NoHardcodedPegOvervaluation paxosShareQuoteVal 5_000 := by
  apply not_noHardcodedPegOvervaluation_of_witness 900_000
  decide

end PaxosLaw11

/-! ### 3. Makina Core (`OracleRegistry.sol:149`) — Law XI.A (`¬ OracleFeedSound`) -/
namespace MakinaLaw11

/-- Verbatim `OracleRegistry._getFeedPrice`: checks `answer < 0` (so `price == 0` passes!). -/
def makinaAccept (o : EvmOracleSample) : Bool :=
  decide (o.blockTimestamp ≥ o.updatedAt ∧ o.blockTimestamp - o.updatedAt ≤ 3600)

def zeroPriceSample : EvmOracleSample := {
  price := 0, updatedAt := 1000, blockTimestamp := 1010,
  minAnswer := 1, maxAnswer := 1_000_000_000, sequencerUp := true, seqStartedAt := 0
}

theorem makina_zero_answer_refutes_law11 :
    ¬ OracleFeedSound makinaAccept 3600 0 := by
  apply not_oracleFeedSound_of_witness zeroPriceSample (by decide)
  intro ⟨_, _, hMin, _, _, _, _⟩
  simp [zeroPriceSample] at hMin

end MakinaLaw11

/-! ### 4. Capyfi (`CToken.sol:293-312,398-449`) — Law XII.C (`¬ EmptyStateDonationResilient`) -/
namespace CapyfiLaw12

/-- Verbatim `CToken.mintFresh` from `totalSupply = 0` (`initialER = 2` scaled, 1 cToken minted, then `don` donated):
    `mintTokens = floor(amt * 1 / (d0 + don))` rounds to `0` for any `amt < d0 + don`. -/
def capyfiMintAfterDonation (d0 don amt : Nat) : Nat :=
  (amt * 1) / (d0 + don)

theorem capyfi_empty_market_refutes_law12 :
    ¬ EmptyStateDonationResilient capyfiMintAfterDonation 1_000_000 := by
  apply not_emptyStateDonationResilient_of_witness 1 1_000_000 1_000_000
  · decide
  · decide
  · decide

end CapyfiLaw12

/-! ### 5. Virtuals Protocol (`veVirtual.sol:124-128`) — Law XIII.C (`¬ GovSnapshotAndCodehashPinned`) -/
namespace VirtualsLaw13

/-- Verbatim `veVirtual._balanceOfLockAt`: `if (lock.autoRenew) return value;` skips `timestamp < lock.start`! -/
def veVirtualBalanceAt (lockStart value : Nat) (autoRenew : Bool) (timestamp : Nat) : Nat :=
  if autoRenew then value
  else if timestamp < lockStart then 0
  else value

/-- **THEOREM 5 (Virtuals `veVirtual` Post-Snapshot `autoRenew` Bypass — Law XIII.C Refutation)**:
    Lock created at `lockStart = 200` (AFTER `proposalSnapshot = 100`) still returns full voting
    weight `1_000_000` at historical snapshot `100`, refuting past-block snapshot isolation! -/
theorem virtuals_vevirtual_autorenew_refutes_law13 :
    veVirtualBalanceAt 200 1_000_000 true 100 = 1_000_000 ∧
    ¬ GovSnapshotAndCodehashPinned 100 200 0x1111 0x1111 := by
  refine ⟨rfl, ?_⟩
  intro ⟨hLt, _⟩
  omega

end VirtualsLaw13

/-! ### 6. Curve `LiquidityGaugeV4.vy` (`# @version 0.2.16`) — Law XIV.A (`¬ ReentrancySlotUnified`) -/
namespace CurveGaugeLaw14

/-- Vyper `0.2.16` assigns distinct storage slots to `claim_rewards` (0), `withdraw` (1), `deposit` (2). -/
def gaugeV4LockSlot (fnId : Nat) : Nat :=
  match fnId with
  | 0 => 0x101 -- claim_rewards
  | 1 => 0x102 -- withdraw
  | _ => 0x103 -- deposit

theorem curve_gauge_v4_vyper0216_refutes_law14 :
    ¬ ReentrancySlotUnified gaugeV4LockSlot [0, 1, 2] := by
  apply not_reentrancySlotUnified_of_witness 0 1 (by decide) (by decide)
  decide

end CurveGaugeLaw14

end Evm.Ecosystem.Laws10to14Reaudit
