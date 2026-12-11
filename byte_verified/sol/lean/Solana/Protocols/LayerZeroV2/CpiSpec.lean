/-
  Solana/Protocols/LayerZeroV2/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana OApp / DeFi protocol integrating
  with LayerZero v2 Solana (`endpoint` + `uln` + `oft`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_endpoint_clear_spec` — one-shot replay protection & closed-PDA frame condition
    3. `cpi_uln_commit_verification_spec` — strict DVN quorum + confirmations + ≥ 1 DVN guarantee
    4. `cpi_oft_adapter_fee_solvency_spec` — dust-free decimal conservation + Token-2022 `TransferFee` escrow solvency
    5. `cpi_oft_rate_limiter_overflow_risk` — `RateLimiter::refill` unchecked `u64` overflow DoS (`peer.rs:38`)
    6. `cpi_oft_adapter_permanent_delegate_exposure` — Token-2022 `Tier4_PermanentDelegate` escrow exposure
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.LayerZeroV2.Global

namespace Solana.Protocols.LayerZeroV2.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.LayerZeroV2

/-- Pinned target `FeatureSet` for LayerZero v2 Solana (`endpoint`, `uln`, `oft`). -/
def LAYERZERO_V2_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`endpoint::cpi::clear`)**:
    Any OApp calling `endpoint::clear` in its `lz_receive` handler is guaranteed:
      1. `nonce ≤ inbound_nonce` and `payloadHashes nonce` is permanently closed (`none`).
      2. Neither `init_verify` nor `clear` can ever succeed again for `nonce` (one-shot replay protection).
      3. **Frame Condition**: Every unrelated nonce `n ≠ nonce` is untouched. -/
theorem cpi_endpoint_clear_spec
    {ch ch' : ChannelState} {signer receiver delegate : Pubkey} {nonce h : Nat}
    (hOk : endpointClear ch signer receiver delegate nonce h = .ok ch') :
    nonce ≤ ch'.inboundNonce ∧
    ch'.payloadHashes nonce = none ∧
    endpointInitVerify ch' nonce = .error .invalidNonce ∧
    endpointClear ch' signer receiver delegate nonce h = .error .payloadHashNotFound ∧
    (∀ n, n ≠ nonce → ch'.payloadHashes n = ch.payloadHashes n) := by
  have hMain := endpoint_clear_prevents_replay hOk
  refine ⟨hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2, ?_⟩
  unfold endpointClear at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hp : ch.payloadHashes nonce with
  | none => rw [hp] at hOk; cases hOk
  | some stored =>
      rw [hp] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      injection hOk with hEq; subst hEq
      intro n hNe; simp [hNe]

/-- **CPI Spec 2 (`uln::commit_verification`)**:
    Any packet committed by ULN302 to `endpoint::verify` is guaranteed:
      1. Non-empty DVN configuration (`requiredDvns.length > 0 ∨ optionalDvnThreshold > 0`).
      2. Every required DVN verified `(headerHash, payloadHash)` with `confirmations ≥ cfg.confirmations`.
      3. At least `cfg.optionalDvnThreshold` optional DVNs verified with `confirmations ≥ cfg.confirmations`. -/
theorem cpi_uln_commit_verification_spec
    {cfg : UlnConfig} {cm : ConfirmationsMap} {headerHash payloadHash : Nat}
    (hOk : checkVerifiable cfg cm headerHash payloadHash = true) :
    hasAtLeastOneDvn cfg = true ∧
    (∀ d ∈ cfg.requiredDvns, ∃ c, cm headerHash payloadHash d = some c ∧ c ≥ cfg.confirmations) ∧
    (cfg.optionalDvns.filter (dvnVerified cm headerHash payloadHash cfg.confirmations)).length
      ≥ cfg.optionalDvnThreshold :=
  uln_check_verifiable_sound hOk

/-- **CPI Spec 3 (`oft::send` Dust & Token-2022 `TransferFee` Escrow Solvency)**:
    For any OFT Adapter with `rate > 0` and Token-2022 `TransferFeeConfig` (`feeBps < 10000`):
      1. `removeDust rate amt = sd2ld rate (ld2sd rate amt) ≤ amt` (zero dust minted on destination).
      2. Sending `pre = calculatePreFeeAmount fee (removeDust rate amt)` delivers at least
         `removeDust rate amt` into `token_escrow` (preserving `GlobalVaultSolvency`). -/
theorem cpi_oft_adapter_fee_solvency_spec
    (rate amt : Nat) (fee : TransferFeeConfig) (hBps : fee.feeBps < ONE_IN_BPS) :
    let post := removeDust rate amt
    let pre := calculatePreFeeAmount fee post
    post = sd2ld rate (ld2sd rate amt) ∧
    post ≤ amt ∧
    pre - calculateTransferFee fee pre ≥ post := by
  have hDust := removeDust_eq_sd2ld_ld2sd rate amt
  have hFee := oft_adapter_prefee_covers_postfee fee (removeDust rate amt) hBps
  exact ⟨hDust.1, hDust.2, hFee⟩

/-- **CPI Risk Spec 4 (`oft::state::peer::RateLimiter::refill` Unchecked `u64` Overflow)**:
    Under `Cargo.toml:9` (`overflow-checks = true`), `peer.rs:38` panics whenever
    `extraTokens + elapsed * refillPerSecond > u64::MAX`, blocking `lz_receive` and `send`. -/
theorem cpi_oft_rate_limiter_overflow_risk :
    ∃ rl extra now, rateLimiterRefill rl extra now = .error .arithmeticOverflow :=
  ⟨{ capacity := 10 ^ 15, tokens := 0, refillPerSecond := 10 ^ 12, lastRefillTime := 1700000000 },
   1000, 1720000000, counterexample_rate_limiter_refill_overflow_liveness⟩

/-- **CPI Risk Spec 5 (`TokenRiskProfile` `Tier4_PermanentDelegate` OFT Adapter Exposure)**:
    `init_adapter_oft.rs:25-36` accepts `TokenInterface` without rejecting `PermanentDelegate`,
    allowing any `Tier4_PermanentDelegate` mint's permanent delegate to debit `token_escrow` directly. -/
theorem cpi_oft_adapter_permanent_delegate_exposure
    {mint : Mint} {escrowAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → escrowAcc.owner ≠ d) :
    ∃ d, mint.extensions.permanentDelegate = some d ∧
         authorizeDebit mint escrowAcc d true amount = .ok none :=
  counterexample_oft_adapter_permanent_delegate_drain hTier4 hNeOwner

/-- **CPI Ecosystem Spec 6 (3 Universal First-Principles Laws)**:
    LayerZero v2 Solana satisfies `NoRiskFreeExtraction`, `GlobalVaultSolvency` (for `Tier0`–`Tier2`
    mints), and `VaultLiveness` (for unpaused, non-overflowing channels). -/
theorem cpi_layerzero_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction layerZeroEco attacker ∧
    GlobalVaultSolvency layerZeroEco ∧
    VaultLiveness layerZeroEco (fun s => s.paused = false) :=
  ⟨layerzero_law1_no_risk_free_extraction attacker,
   layerzero_law2_global_vault_solvency,
   layerzero_law3_vault_liveness⟩

end Solana.Protocols.LayerZeroV2.CpiSpec
