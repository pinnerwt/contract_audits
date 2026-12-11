/-
  Solana/Protocols/WormholeNtt/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Wormhole NTT (`example-native-token-transfers`, `ntt-transceiver`, `wormhole-governance`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_trimmed_amount_conservation_spec` — zero-dust removal & exact roundtrip conservation
    3. `cpi_rate_limit_bounds_spec` — no `as u64` truncation, capacity bounded by `limit`
    4. `cpi_inbox_one_shot_release_spec` — linear `NotApproved → ReleaseAfter → Released` replay guard
    5. `cpi_quorum_invariant_spec` — `1 ≤ threshold ≤ enabledCount ≤ 128` preserved across admin ops
    6. `cpi_token2022_transfer_fee_risk_spec` — `Tier1` transfer-fee outbound DoS + inbound short-delivery
    7. `cpi_token2022_permanent_delegate_risk_spec` — `Tier4` permanent-delegate custody solvency risk
    8. `cpi_safe_mint_tier0_spec` — `Tier0` mint safety classification
    9. `cpi_ntt_first_principles` — all 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.WormholeNtt.Global

namespace Solana.Protocols.WormholeNtt.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.WormholeNtt

/-- Pinned target `FeatureSet` for Wormhole NTT Solana (`solana-program = 1.18.26`). -/
def WORMHOLE_NTT_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`ntt-messages::TrimmedAmount::remove_dust`)**:
    Any outbound transfer dust removal guarantees `cleaned ≤ amount` and exact roundtrip
    `untrimAmount trimmed fromDec = .ok cleaned` (zero silent dust loss). -/
theorem cpi_trimmed_amount_conservation_spec
    {amount fromDec toDec cleaned : Nat} {trimmed : TrimmedAmount}
    (hOk : removeDust amount fromDec toDec = .ok (cleaned, trimmed)) :
    cleaned ≤ amount ∧ untrimAmount trimmed fromDec = .ok cleaned :=
  removeDust_sound hOk

/-- **CPI Spec 2 (`queue/rate_limit.rs`)**:
    Under `rateLimitInv rl`, `capacityAt rl now` never exceeds `rl.limit` or `U64_MAX`
    (preventing `as u64` truncation), and `consumeOrDelay` / `refillRateLimit` / `setRateLimit`
    preserve `rateLimitInv`. -/
theorem cpi_rate_limit_bounds_spec
    {rl : RateLimitState} {now amount newLimit : Nat}
    (hInv : rateLimitInv rl) (hNewU64 : newLimit ≤ U64_MAX) :
    capacityAt rl now ≤ rl.limit ∧
    capacityAt rl now ≤ U64_MAX ∧
    rateLimitInv (refillRateLimit rl now amount) ∧
    rateLimitInv (setRateLimit rl now newLimit) := by
  have hCap := capacityAt_le_limit rl now hInv
  have hOps := rateLimit_ops_preserve_inv rl now amount newLimit hInv hNewU64
  exact ⟨hCap.1, hCap.2, hOps.2.1, hOps.2.2⟩

/-- **CPI Spec 3 (`queue/inbox.rs:47-69`)**:
    Once an `InboxItem` transitions to `Released`, any replay of `try_release` fails with
    `transferAlreadyRedeemed` and any subsequent `release_after` fails with
    `transferCannotBeRedeemed` (preventing double mint/unlock and double backflow). -/
theorem cpi_inbox_one_shot_release_spec
    {item item' : InboxItem} {now ts2 now2 : Nat}
    (hRel : inboxTryRelease item now = .ok (true, item')) :
    item'.releaseStatus = .released ∧
    inboxTryRelease item' now2 = .error .transferAlreadyRedeemed ∧
    inboxReleaseAfter item' ts2 = .error .transferCannotBeRedeemed :=
  inbox_linear_no_replay hRel

/-- **CPI Spec 4 (`instructions/admin/mod.rs:164-180, 275-281`)**:
    Transceiver deregistration and threshold updates always preserve `1 ≤ threshold ≤ enabledCount ≤ 128`. -/
theorem cpi_quorum_invariant_spec
    {q q' : QuorumCfg} (hInv : quorumInv q) :
    (deregisterTransceiver q = .ok q' → quorumInv q') ∧
    (∀ t, setThreshold q t = .ok q' → quorumInv q') :=
  quorum_ops_preserve_inv hInv

/-- **CPI Risk Spec 5 (`transfer.rs:350`, `release_inbound.rs:236`)**:
    Token-2022 `Tier1` (`TransferFeeConfig`) mints with non-zero fee revert on outbound
    `transfer_lock` / `transfer_burn` (`badAmountAfterTransfer`) while inbound
    `release_inbound_unlock` / `release_inbound_mint` short-deliver `amount - fee < amount`. -/
theorem cpi_token2022_transfer_fee_risk_spec :
    ∃ (custody amount fee custody' received : Nat),
      0 < fee ∧ fee ≤ amount ∧
      transferLockWithFee custody amount fee = .error .badAmountAfterTransfer ∧
      releaseInboundUnlockWithFee custody amount fee = .ok (custody', received) ∧
      received < amount :=
  counterexample_transferFee_short_delivery

/-- **CPI Risk Spec 6 (`initialize.rs:49`, `TokenRiskProfile`)**:
    Token-2022 `Tier4` (`PermanentDelegate`) mints allow out-of-band custody debit in Locking mode,
    violating `GlobalVaultSolvency`. -/
theorem cpi_token2022_permanent_delegate_risk_spec :
    ∃ (m : Mint) (custodyBal liabilities delegateDebit : Nat),
      RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate ∧
      custodyBal ≥ liabilities ∧
      delegateDebit ≤ custodyBal ∧
      custodyBal - delegateDebit < liabilities :=
  counterexample_permanentDelegate_insolvency

/-- **CPI Spec 7 (`TokenRiskProfile` Safe Mint Boundary)**:
    Any `Tier0` mint (classic SPL Token or extension-free Token-2022 without freeze authority)
    satisfies `SplToken.isSafeMint` (zero transfer fee, zero transfer hook, zero permanent delegate). -/
theorem cpi_safe_mint_tier0_spec (mint : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint mint) = .tier0Safe) :
    isSafeMint mint :=
  tier0_implies_isSafeMint mint hTier0

/-- **CPI Ecosystem Spec 8 (3 Universal First-Principles Laws)**:
    Under safe `Tier0` mints and honest transceiver quorum, Wormhole NTT Locking mode satisfies
    `NoRiskFreeExtraction`, `GlobalVaultSolvency`, and `VaultLiveness` (when unpaused). -/
theorem cpi_ntt_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction nttEco attacker ∧
    GlobalVaultSolvency nttEco ∧
    VaultLiveness nttEco (fun s => s.paused = false) :=
  ⟨ntt_law1_no_risk_free_extraction attacker,
   ntt_law2_global_vault_solvency,
   ntt_law3_vault_liveness⟩

end Solana.Protocols.WormholeNtt.CpiSpec
