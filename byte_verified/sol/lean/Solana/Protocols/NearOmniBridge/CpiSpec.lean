/-
  Solana/Protocols/NearOmniBridge/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  NEAR Omni Bridge (`bridge_token_factory` v0.2.9):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_use_nonce_replay_spec` — one-shot bitmap replay protection & frame condition
    3. `cpi_signature_and_decimals_spec` — secp256k1 low-S verification & 9-decimal cap
    4. `cpi_admin_authority_spec` — strict `admin` / `pausable_admin` access control
    5. `cpi_token2022_transfer_fee_insolvency_risk` — **HIGH** vault insolvency & freeze on `Tier1` mints
    6. `cpi_token2022_permanent_delegate_risk` — **MEDIUM/HIGH** vault drain on `Tier4` mints
    7. `cpi_tier0_first_principles_spec` — Law I (`NoRiskFreeExtraction`), Law II (`GlobalVaultSolvency`),
       and Law III (`VaultLiveness`) for `Tier0` (extension-free) mints & native SOL
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.NearOmniBridge.Global

namespace Solana.Protocols.NearOmniBridge.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.NearOmniBridge

/-- Pinned target `FeatureSet` for NEAR Omni Bridge Solana (`bridge_token_factory` v0.2.9). -/
def NEAR_OMNI_BRIDGE_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`UsedNonces::use_nonce`)**:
    One-shot bitmap replay protection + frame condition on all unrelated nonces. -/
theorem cpi_use_nonce_replay_spec {ns ns' : NonceState} {nonce : Nat}
    (hOk : useNonce ns nonce = .ok ns') :
    ns.used nonce = false ∧
    ns'.used nonce = true ∧
    ns'.maxUsedNonce ≥ nonce ∧
    useNonce ns' nonce = .error .nonceAlreadyUsed ∧
    (∀ n, n ≠ nonce → ns'.used n = ns.used n) :=
  useNonce_prevents_replay hOk

/-- **CPI Spec 2 (`SignedPayload::verify_signature` & `DeployToken` decimals cap)**:
    Valid signatures enforce low-S and exact `derived_near_bridge_address` recovery;
    wrapped Solana mints never exceed `MAX_ALLOWED_DECIMALS = 9`. -/
theorem cpi_signature_and_decimals_spec (sig : Secp256k1Sig) (expected d : Nat)
    (hOk : verifySignature sig expected = .ok ()) :
    sig.isHighS = false ∧
    sig.recoveredPubkey = some expected ∧
    wrappedMintDecimals d ≤ MAX_ALLOWED_DECIMALS :=
  let h := (signature_checks_sound sig expected).2 hOk
  ⟨h.1, h.2, deploy_token_decimals_capped d⟩

/-- **CPI Spec 3 (`Pause` & `ChangeConfig` Authority)**:
    No unauthorized signer can pause, unpause, or transfer `admin`. -/
theorem cpi_admin_authority_spec (cfg : BridgeConfig) (signer newAdmin : Pubkey) (newPaused : Nat)
    (hNeAdmin : signer ≠ cfg.admin) (hNePause : signer ≠ cfg.pausableAdmin) :
    execPause cfg signer = .error .unauthorized ∧
    execUnpause cfg signer newPaused = .error .unauthorized ∧
    execSetAdmin cfg signer newAdmin = .error .unauthorized :=
  admin_authority_sound cfg signer newAdmin newPaused hNeAdmin hNePause

/-- **CPI Risk Spec 4 (`Tier1_FeeOnTransfer` — Vault Insolvency & Permanent Freeze)**:
    `log_metadata.rs:41-62` does not reject Token-2022 `TransferFeeConfig` and `init_transfer.rs:90-127`
    emits gross `payload.amount` without `vault.reload()`, violating both `GlobalVaultSolvency`
    and `VaultLiveness` on the very first transfer! -/
theorem cpi_token2022_transfer_fee_insolvency_risk :
    ¬ GlobalVaultSolvency (nearOmniBridgeEco (fun s => s = token2022FeeInitState) 2022) :=
  nearOmniBridge_token2022_violates_solvency

/-- **CPI Risk Spec 5 (`Tier4_PermanentDelegate` — Vault PDA Ownership Bypass)**:
    `log_metadata.rs:41-62` accepts `TokenInterface` without rejecting `PermanentDelegate`,
    allowing any `Tier4` mint's permanent delegate to debit the bridge `vault` PDA directly. -/
theorem cpi_token2022_permanent_delegate_risk
    {mint : Mint} {vaultAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → vaultAcc.owner ≠ d) :
    ∃ d, mint.extensions.permanentDelegate = some d ∧
         authorizeDebit mint vaultAcc d true amount = .ok none :=
  counterexample_permanent_delegate_vault_drain hTier4 hNeOwner

/-- **CPI Ecosystem Spec 6 (3 Universal First-Principles Laws on `Tier0` Safe Mints & SOL)**:
    Given any `initS` whose reachable states preserve `BridgeInvFull` (i.e., `Tier0` fee-free mints
    and standard bounded claims), NEAR Omni Bridge satisfies:
      - Law I (`NoRiskFreeExtraction`) for any unprivileged `attacker`
      - Law II (`GlobalVaultSolvency`) for all vaults (`sol_vault` and every native token `vault`)
      - Law III (`VaultLiveness`) for every unpaused state with positive `userClaim` on `SOL` or `focusMint`. -/
theorem cpi_tier0_first_principles_spec (initS : BridgeState → Prop) (focusMint attacker : Pubkey)
    (hReachInv : ∀ s, Reachable (nearOmniBridgeEco initS focusMint).sys s → BridgeInvFull s)
    (hStepInv : ∀ s a s', BridgeInvFull s → stepBridge s a = .ok s' → BridgeInvFull s') :
    NoRiskFreeExtraction (nearOmniBridgeEco initS focusMint) attacker ∧
    GlobalVaultSolvency (nearOmniBridgeEco initS focusMint) ∧
    (∀ s u v, Reachable (nearOmniBridgeEco initS focusMint).sys s →
      (s.config.paused &&& FINALIZE_TRANSFER_PAUSED) = 0 →
      (v = SOL_MINT_SENTINEL ∨ v = focusMint) →
      (nearOmniBridgeEco initS focusMint).maturedClaim u v s > 0 →
      ∃ a s', (nearOmniBridgeEco initS focusMint).isPermissionless a ∧
              stepBridge s a = .ok s' ∧
              (nearOmniBridgeEco initS focusMint).receivedValue u s s' ≥
              (nearOmniBridgeEco initS focusMint).maturedClaim u v s) := by
  refine ⟨?_, ?_, ?_⟩
  · apply noRiskFreeExtraction_of_step (nearOmniBridgeEco initS focusMint) BridgeInvFull attacker
      hReachInv hStepInv
    intro s a s' hInv hPerm hStep
    exact stepBridge_no_risk_free_gain focusMint attacker hInv hPerm hStep
  · intro s v hReach
    rcases hReachInv s hReach with ⟨_, hSol, _, hVBal, _, _, _⟩
    dsimp [nearOmniBridgeEco]
    by_cases hv : v = SOL_MINT_SENTINEL
    · simp [hv]; omega
    · simp [hv]; exact hVBal v
  · intro s u v hReach hUnp hV hPos
    exact nearOmniBridge_liveness_witness focusMint (hReachInv s hReach) hUnp hV hPos

/-- Token Risk Tier Classification Summary for NEAR Omni Bridge (`bridge_token_factory` v0.2.9):
    - `Tier0_Safe` (Legacy SPL Token or extension-free Token-2022): **SAFE** (all 3 Laws hold)
    - `Tier1_FeeOnTransfer` (Token-2022 `TransferFeeConfig`): **AT RISK — HIGH** (breaks Law II & Law III)
    - `Tier2_FreezeOrNonTransferable`: **AT RISK — MEDIUM** (`log_metadata` does not reject; freeze/non-transferable DoS)
    - `Tier3_TransferHook`: **AT RISK — MEDIUM** (`transfer_checked` omits extra accounts; hook DoS / freeze)
    - `Tier4_PermanentDelegate`: **AT RISK — MEDIUM/HIGH** (permanent delegate can drain `vault` PDA directly) -/
def isMintSafeForNearOmniBridge (m : Mint) : Bool :=
  match RiskTier.ofProfile (classifyMint m) with
  | .tier0Safe => true
  | _          => false

end Solana.Protocols.NearOmniBridge.CpiSpec
