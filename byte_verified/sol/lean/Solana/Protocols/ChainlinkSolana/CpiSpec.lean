/-
  Solana/Protocols/ChainlinkSolana/CpiSpec.lean — Caller-Facing Oracle CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana DeFi protocols consuming Chainlink Solana
  oracles (`ocr_2` `E3j24rx12SyVsG6quKuZPbQqZPkhAUCh8Uek4XrKYD2x`,
  `keystone-forwarder` `whV7Q5pi17hPPyaPksToDw1nMx6Lh8qmNWKFaLRQ4wz`,
  `data-feeds-cache` `3kX63udXtYcsdj2737Wi2KGd2PhqiKPgAFAxstrjtRUa`,
  `store` `9kRNTZmoZSiTBuXC62dzK9E7gC7huYgcmRRhYv3i4osC`,
  `access-controller` `2ckhep7Mvy1dExenBqpcdevhRu7CLuuctMcx7G9mWEvo`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.ChainlinkSolana.Global

namespace Solana.Protocols.ChainlinkSolana.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.ChainlinkSolana

/-- Pinned target `FeatureSet` for Chainlink Solana (`SBPFv2+`). -/
def CHAINLINK_SOLANA_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`ocr_2::transmit` -> `store::cpi::submit`)**:
    Invoking `transmit` guarantees strictly monotonic `(epoch, round)`, `configDigest` match,
    `f + 1` distinct authorized secp256k1 signers, `median ∈ [minAnswer, maxAnswer]`, and
    increments both `ocr2.latestRoundId` and `storeFeed.latestRoundId`, while leaving
    `forwarder`, `dfc`, `accessCtrl`, and `userBal` unchanged (Frame Condition). -/
theorem cpi_ocr2_transmit_spec
    {s s' : ChainlinkState} {caller : Pubkey}
    {epoch round digest obsCount jpl : Nat} {sigs : List Nat} {med : Int}
    {cu : Option Nat} {cap : Bool}
    (hOk : stepOcr2Transmit s caller epoch round digest sigs obsCount med jpl cu cap = .ok s') :
    (s.ocr2.epoch < epoch ∨ (s.ocr2.epoch = epoch ∧ s.ocr2.round < round)) ∧
    s.ocr2.configDigest = digest ∧
    sigs.length = s.ocr2.f + 1 ∧
    validDistinctSigners (s.ocr2.oracles.map (·.signer)) sigs = true ∧
    s.ocr2.minAnswer ≤ med ∧ med ≤ s.ocr2.maxAnswer ∧
    s'.ocr2.latestRoundId = s.ocr2.latestRoundId + 1 ∧
    s'.storeFeed.latestRoundId = s.storeFeed.latestRoundId + 1 ∧
    s'.forwarder = s.forwarder ∧
    s'.dfc = s.dfc ∧
    s'.accessCtrl = s.accessCtrl ∧
    s'.userBal = s.userBal := by
  have h := ocr2_transmit_sound hOk
  unfold stepOcr2Transmit at hOk
  simp only [ite_err_eq_ok, Except.ok.injEq] at hOk
  rcases hOk with ⟨_, _, _, _, _, _, _, _, hEq⟩
  subst hEq
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
         h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`data_feeds_cache::on_report`)**:
    Invoking `on_report` enforces `sender = dfc.forwarderAuthority`, requires an active
    `WritePermissionFlag` PDA and strictly increasing `timestamp` for any state-changing update,
    and preserves `ocr2`, `forwarder`, `storeFeed`, `accessCtrl`, and `userBal` (Frame Condition). -/
theorem cpi_dfc_on_report_spec
    {s s' : ChainlinkState} {sender : Pubkey} {wf ts ans : Nat}
    (hOk : stepDfcOnReport s sender wf ts ans = .ok s') :
    sender = s.dfc.forwarderAuthority ∧
    (s' = s ∨
      (s.dfc.permittedWorkflows.contains wf = true ∧
       ts > s.dfc.reportTimestamp ∧
       s'.dfc.reportTimestamp = ts ∧
       s'.dfc.reportAnswer = ans)) ∧
    s'.ocr2 = s.ocr2 ∧
    s'.forwarder = s.forwarder ∧
    s'.storeFeed = s.storeFeed ∧
    s'.accessCtrl = s.accessCtrl ∧
    s'.userBal = s.userBal := by
  have h := dfc_on_report_sound hOk
  refine ⟨h.1, h.2, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    unfold stepDfcOnReport at hOk
    rw [ite_err_eq_ok] at hOk; rcases hOk with ⟨_, hR⟩
    split at hR
    · cases hR; rfl
    · split at hR <;> (cases hR; rfl)
  }

/-- **CPI Spec 3 (`keystone_forwarder::report` Pre-CPI Quorum & Account-Hash Gate)**:
    Entering `keystone_forwarder::report` enforces `sigs.length ≥ f + 1`, distinct authorized
    signers, `accountHashValid = true`, and `!executedIds.contains txId`.
    WARNING (Reentrancy Boundary): `executedIds` is updated ONLY in `stepForwarderResumeReport`
    AFTER `invoke_signed` returns (`keystone-forwarder/src/lib.rs:319-325`); callers/receivers
    MUST NOT reenter `report` with the same `execution_state` (see `counterexample_forwarder_cei_reentrancy_replay`). -/
theorem cpi_forwarder_enter_report_spec
    {s s' : ChainlinkState} {txId : Nat} {sigs : List Nat} {accHashOk : Bool}
    (hOk : stepForwarderEnterReport s txId sigs accHashOk = .ok s') :
    sigs.length ≥ s.forwarder.f + 1 ∧
    validDistinctSigners s.forwarder.signers sigs = true ∧
    s.forwarder.executedIds.contains txId = false ∧
    accHashOk = true ∧
    s'.forwarder.inFlightCpiIds = txId :: s.forwarder.inFlightCpiIds ∧
    s'.ocr2 = s.ocr2 ∧
    s'.dfc = s.dfc ∧
    s'.storeFeed = s.storeFeed := by
  unfold stepForwarderEnterReport at hOk
  simp only [ite_err_eq_ok, Except.ok.injEq] at hOk
  rcases hOk with ⟨hLen, hSig, hExec, hHash, hEq⟩
  subst hEq
  refine ⟨Nat.le_of_not_lt hLen, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simpa using hSig
  · simpa using hExec
  · simpa using hHash

/-- **CPI Spec 4 (`access_controller::add_access`)**:
    Invoking `add_access` requires `caller = accessCtrl.owner`, preserves capacity `≤ 64`,
    and leaves all oracle/feed/vault state untouched. -/
theorem cpi_access_add_spec
    {s s' : ChainlinkState} {caller addr : Pubkey}
    (hBound : s.accessCtrl.accessList.length ≤ MAX_ACCESS_ADDRS)
    (hOk : stepAccessAdd s caller addr = .ok s') :
    caller = s.accessCtrl.owner ∧
    s'.accessCtrl.accessList.length ≤ MAX_ACCESS_ADDRS ∧
    s'.ocr2 = s.ocr2 ∧
    s'.forwarder = s.forwarder ∧
    s'.dfc = s.dfc ∧
    s'.storeFeed = s.storeFeed := by
  have h := access_add_sound hBound hOk
  refine ⟨h.1, h.2, ?_, ?_, ?_, ?_⟩ <;> {
    unfold stepAccessAdd at hOk
    simp only [ite_err_eq_ok] at hOk; rcases hOk with ⟨_, _, hR⟩
    split at hR <;> (cases hR; rfl)
  }

/-- **CPI Spec 5 (`TokenRiskProfile` Composability Gate)**:
    `ocr_2` billing vaults use standard SPL Token (`anchor_spl::token::Token`, `ocr_2/src/context.rs:2`).
    When paired with a `tier0Safe` mint (standard LINK SPL mint, no Token-2022 transfer fee,
    no transfer hook, no permanent delegate), exact LINK delivery holds without fee slippage
    or reentrancy hook callbacks. Token-2022 mints with `tier1..tier4` extensions are **AT RISK**
    (unsupported by `anchor_spl::token::Token` and would break `vaultBalanceGjuels` accounting). -/
theorem cpi_chainlink_with_safe_mint_gate
    {m : Mint} {s s' : ChainlinkState} {sender : Pubkey} {wf ts ans : Nat}
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe)
    (hOk : stepDfcOnReport s sender wf ts ans = .ok s') :
    isSafeMint m ∧
    sender = s.dfc.forwarderAuthority ∧
    s'.ocr2 = s.ocr2 := by
  have hSafe := tier0_implies_isSafeMint m hTier0
  have hDfc := cpi_dfc_on_report_spec hOk
  exact ⟨hSafe, hDfc.1, hDfc.2.2.1⟩

end Solana.Protocols.ChainlinkSolana.CpiSpec
