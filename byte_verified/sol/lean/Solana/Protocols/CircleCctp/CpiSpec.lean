/-
  Solana/Protocols/CircleCctp/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Circle CCTP Solana (`message-transmitter`, `token-messenger-minter`, v1 & v2):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_attestation_quorum_spec` — m-of-n secp256k1 low-s, strictly sorted enabled attesters
    3. `cpi_v2_one_shot_nonce_spec` — atomic `init` PDA replay & reentrancy protection + frame condition
    4. `cpi_v1_reentrant_replay_risk` — counterexample warning for custom CCTP v1 receivers making external CPIs
    5. `cpi_v2_fee_conservation_spec` — exact `feeExecuted + recipientOut = amount`, zero `u64` truncation
    6. `cpi_spl_token_tier0_only_spec` — classic SPL Token (`Program<'info, Token>`) pinning (`Tier0` safe)
    7. `cpi_cctp_first_principles` — all 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.CircleCctp.Global

namespace Solana.Protocols.CircleCctp.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.CircleCctp

/-- Pinned target `FeatureSet` for Circle CCTP Solana (v1 & v2). -/
def CIRCLE_CCTP_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`message_transmitter::verify_attestation_signatures`)**:
    Any message accepted by CCTP `receive_message` (v1 or v2) is guaranteed:
      1. Exact threshold signature count (`sigs.length = cfg.signatureThreshold`).
      2. Every signature has valid `recovery_id ∈ 27..=30`, low-`s` (non-malleable), non-zero enabled attester.
      3. Recovered attesters are strictly increasing (pairwise distinct, zero duplicate signers). -/
theorem cpi_attestation_quorum_spec
    {cfg : MessageTransmitterCfg} {sigs : List AttestationSig}
    (hOk : verifyAttestationSignatures cfg sigs = .ok ()) :
    sigs.length = cfg.signatureThreshold ∧
    (∀ s ∈ sigs, 27 ≤ s.recoveryId ∧ s.recoveryId ≤ 30 ∧ s.isHighS = false ∧
      0 < s.recoveredAttester ∧ cfg.enabledAttesters.contains s.recoveredAttester = true) ∧
    (sigs.map (·.recoveredAttester)).Pairwise (· < ·) :=
  verify_attestation_sound hOk

/-- **CPI Spec 2 (`message_transmitter_v2::receive_message`)**:
    Any receiver invoked by CCTP v2 `receive_message` is guaranteed:
      1. The per-nonce PDA `used_nonce` is atomically initialized BEFORE `invoke_signed`.
      2. Both reentrant and subsequent replay attempts for `nonce` fail with `accountAlreadyInUse`.
      3. **Frame Condition**: Every unrelated nonce `n ≠ nonce` is untouched. -/
theorem cpi_v2_one_shot_nonce_spec
    {st st' : NonceV2State} {nonce : Nat}
    (hOk : v2ReceiveInit st nonce = .ok st') :
    st'.pdaExists nonce = true ∧
    v2ReceiveInit st' nonce = .error .accountAlreadyInUse ∧
    (∀ n, n ≠ nonce → st'.pdaExists n = st.pdaExists n) :=
  v2_receive_message_prevents_replay hOk

/-- **CPI Risk Spec 3 (`message_transmitter` v1 `receive_message.rs:153, 207-215`)**:
    In CCTP v1, `used_nonces.use_nonce(nonce)?` mutates only the in-memory `Box<Account<UsedNonces>>`
    and does NOT call `used_nonces.exit()` before `program::invoke_signed`. Custom CCTP v1 receivers
    making external CPIs without their own replay guard are vulnerable to intra-transaction reentrant
    double-execution (`execCount = 2` for one attested nonce). Circle's own `TokenMessenger` v1 is
    unaffected because it only CPIs into classic SPL Token `transfer`. -/
theorem cpi_v1_reentrant_replay_risk :
    ∃ (s0 sFinal : NonceV1State) (nonce : Nat),
      s0.onChainUsed nonce = false ∧ s0.execCount nonce = 0 ∧
      (∃ s1 inMem1 s2 inMem2,
        v1ReceiveEnter s0 nonce = .ok (s1, inMem1) ∧
        v1ReceiveEnter s1 nonce = .ok (s2, inMem2) ∧
        sFinal = v1ReceiveExit (v1ReceiveExit s2 inMem2) inMem1) ∧
      sFinal.execCount nonce = 2 :=
  counterexample_v1_receive_message_reentrant_replay

/-- **CPI Spec 4 (`token_messenger_minter_v2` Fee Math & Exact Conservation)**:
    For any `minFee < MIN_FEE_MULTIPLIER` and `amount ≤ U64_MAX`, `getMinFeeAmount` never truncates
    on `as u64`, and `handleReceiveV2` conserves `feeOut + recOut = amount` with `recOut ≥ 1`. -/
theorem cpi_v2_fee_conservation_spec
    {minFee amount fee : Nat}
    (hBound : minFee < MIN_FEE_MULTIPLIER)
    (hAmtU64 : amount ≤ U64_MAX)
    (hFeeOk : getMinFeeAmount minFee amount = .ok fee)
    {paused : Bool} {custodyBal feeExec maxFee expBlock slot finExec : Nat}
    {isUnfin : Bool} {custody' feeOut recOut : Nat}
    (hRecOk : handleReceiveV2 paused custodyBal amount feeExec maxFee expBlock slot finExec isUnfin
      = .ok (custody', feeOut, recOut)) :
    (minFee > 0 → fee < amount ∧ fee ≤ U64_MAX) ∧
    feeOut + recOut = amount ∧
    1 ≤ recOut ∧
    custody' + amount = custodyBal := by
  have hF := getMinFeeAmount_no_u64_truncation hBound hAmtU64 hFeeOk
  have hC := handleReceiveV2_conservation hRecOk
  exact ⟨fun hPos => ⟨(hF.2 hPos).2.1, (hF.2 hPos).2.2⟩, hC.1, hC.2.1, hC.2.2.2⟩

/-- **CPI Spec 5 (`TokenRiskProfile` Classic SPL Token Pinning)**:
    Both `token-messenger-minter` v1 and v2 pin `Program<'info, anchor_spl::token::Token>`
    (classic SPL Token only). Any classic SPL Token mint (`programKind = .splToken`, including USDC)
    has zero Token-2022 `TransferFee`, `TransferHook`, or `PermanentDelegate` exposure (at most
    `tier2FreezeOrNonTransferable` if `freezeAuthority` is set, and `tier0Safe` if `freezeAuthority = none`). -/
theorem cpi_spl_token_only_spec (mint : Mint)
    (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 6 (3 Universal First-Principles Laws)**:
    Circle CCTP Solana v2 satisfies `NoRiskFreeExtraction` (for any non-fee-recipient attacker),
    `GlobalVaultSolvency` (under custody backing invariant), and `VaultLiveness` (when unpaused). -/
theorem cpi_cctp_first_principles (attacker : Pubkey) (hNeFee : attacker ≠ FEE_RECIPIENT) :
    NoRiskFreeExtraction cctpEco attacker ∧
    GlobalVaultSolvency cctpEco ∧
    VaultLiveness cctpEco (fun s => s.paused = false) :=
  ⟨cctp_law1_no_risk_free_extraction attacker hNeFee,
   cctp_law2_global_vault_solvency,
   cctp_law3_vault_liveness⟩

end Solana.Protocols.CircleCctp.CpiSpec
