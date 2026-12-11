/-
  Solana/Protocols/HyperlaneSolana/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Hyperlane Solana (`mailbox`, `multisig-ism-message-id`, `hyperlane-sealevel-token*`, `igp`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_mailbox_process_spec` — one-shot replay protection, `RefMut` reentrancy guard & frame
    3. `cpi_multisig_ism_verify_spec` — low-S ECDSA canonicality & strict monotonic quorum bound
    4. `cpi_collateral_transfer_fee_insolvency_risk` — Token-2022 `Tier1_FeeOnTransfer` insolvency/freeze
    5. `cpi_collateral_transfer_hook_freeze_risk` — Token-2022 `Tier3_TransferHook` permanent freeze
    6. `cpi_collateral_permanent_delegate_exposure` — Token-2022 `Tier4_PermanentDelegate` escrow drain
    7. `cpi_hyperlane_first_principles` — all 3 Universal First-Principles Laws for `Tier0` mints
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.HyperlaneSolana.Global

namespace Solana.Protocols.HyperlaneSolana.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.HyperlaneSolana

/-- Pinned target `FeatureSet` for Hyperlane Solana (`mailbox`, `ism`, `token*`, `igp`). -/
def HYPERLANE_SOLANA_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`mailbox::inbox_process`)**:
    Any recipient program invoked via `mailbox::inbox_process` is guaranteed:
      1. `processedMessages msgId = true` and `processedCount` incremented by 1.
      2. Any replay of `msgId` fails with `.messageAlreadyProcessed`.
      3. **Frame Condition**: Every unrelated `id ≠ msgId` is untouched.
      4. **Reentrancy Guard**: While `inboxLocked = true` (active `RefMut`), reentering fails. -/
theorem cpi_mailbox_process_spec
    {m m' : MailboxState} {version destDomain msgId : Nat} {ismVerified : Bool}
    (hOk : mailboxProcess m version destDomain msgId ismVerified = .ok m') :
    m'.processedMessages msgId = true ∧
    m'.processedCount = m.processedCount + 1 ∧
    mailboxProcess m' version destDomain msgId ismVerified = .error .messageAlreadyProcessed ∧
    (∀ id, id ≠ msgId → m'.processedMessages id = m.processedMessages id) ∧
    (∀ mLock, mLock.inboxLocked = true →
      mailboxProcess mLock MAILBOX_VERSION destDomain msgId ismVerified = .error .reentrancyBlocked) := by
  have hMain := mailbox_process_prevents_replay hOk
  exact ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2,
         fun _ hL => mailbox_reentrancy_blocked hL⟩

/-- **CPI Spec 2 (`multisig-ism-message-id::verify` & `ecdsa-signature`)**:
    1. Any high-S ECDSA signature (`s > SECP256K1_HALF_ORDER`) is rejected.
    2. Whenever `multisigVerify` succeeds, at least `threshold` signatures matched strictly
       increasing indices in `validators` (`threshold ≤ rec.length ∧ threshold ≤ vs.length`). -/
theorem cpi_multisig_ism_verify_spec
    {vs rec : List Nat} {threshold : Nat}
    (hOk : multisigVerify vs rec threshold = .ok ()) :
    threshold ≤ rec.length ∧
    threshold ≤ vs.length ∧
    (∀ r s rawV, (rawV = 0 ∨ rawV = 1 ∨ rawV = 27 ∨ rawV = 28) →
      s > SECP256K1_HALF_ORDER → ecdsaFromBytes r s rawV = .error .highS) := by
  have hS := multisig_verify_sound hOk
  exact ⟨hS.1, hS.2, fun r s rawV hV hH => ecdsa_high_s_rejected r s rawV hV hH⟩

/-- **CPI Risk Spec 3 (`CollateralPlugin` Token-2022 `Tier1_FeeOnTransfer` Insolvency & Freeze)**:
    `hyperlane-sealevel-token-collateral/src/plugin.rs:284-305` calls `transfer_checked(amount)`
    without accounting for Token-2022 `TransferFee`, causing immediate escrow insolvency
    (`escrowBal < remoteLiability`) and `transfer_out` failure (`.insufficientFunds`). -/
theorem cpi_collateral_transfer_fee_insolvency_risk :
    let feeMint : Mint := {
      programKind := .token2022, mintAuthority := none, freezeAuthority := none,
      supply := 10 ^ 9, decimals := 6, isInitialized := true,
      extensions := { transferFee := some { feeBps := 100, maxFee := 10 ^ 9 } }
    }
    let st0 : CollateralEscrowState := {
      mint := feeMint, escrowBal := 0, remoteLiability := 0,
      ataPayerBal := 10 ^ 7, ataPayerRentMin := 10 ^ 6, ataCreationRent := 2 * 10 ^ 6
    }
    ∃ st1, collateralTransferIn st0 10000 = .ok st1 ∧
           st1.escrowBal < st1.remoteLiability ∧
           collateralTransferOut st1 10000 true = .error .insufficientFunds := by
  rcases counterexample_collateral_transfer_fee_insolvency with ⟨st1, hIn, _, _, hLt, hOut⟩
  exact ⟨st1, hIn, hLt, hOut⟩

/-- **CPI Risk Spec 4 (`CollateralPlugin` Token-2022 `Tier3_TransferHook` Permanent Freeze)**:
    `hyperlane-sealevel-token-collateral/src/plugin.rs:447-458` invokes `transfer_checked` with
    4 hardcoded accounts and `transfer_from_remote` rejects extraneous accounts, permanently
    freezing escrowed tokens of any `Tier3_TransferHook` mint. -/
theorem cpi_collateral_transfer_hook_freeze_risk (hookProg : Pubkey) (bal : Nat) :
    let hookMint : Mint := {
      programKind := .token2022, mintAuthority := none, freezeAuthority := none,
      supply := bal, decimals := 6, isInitialized := true,
      extensions := { transferHook := some hookProg }
    }
    let st : CollateralEscrowState := {
      mint := hookMint, escrowBal := bal, remoteLiability := bal,
      ataPayerBal := 10 ^ 7, ataPayerRentMin := 10 ^ 6, ataCreationRent := 2 * 10 ^ 6
    }
    collateralTransferOut st bal true = .error .missingTransferHookAccounts :=
  counterexample_collateral_transfer_hook_freeze hookProg bal

/-- **CPI Risk Spec 5 (`CollateralPlugin` Token-2022 `Tier4_PermanentDelegate` Escrow Drain)**:
    `hyperlane-sealevel-token-collateral/src/plugin.rs:121-198` accepts Token-2022 mints without
    rejecting `PermanentDelegate`, allowing the mint's delegate to debit `escrow` directly. -/
theorem cpi_collateral_permanent_delegate_exposure
    {mint : Mint} {escrowAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → escrowAcc.owner ≠ d) :
    ∃ d, mint.extensions.permanentDelegate = some d ∧
         authorizeDebit mint escrowAcc d true amount = .ok none :=
  counterexample_collateral_permanent_delegate_drain hTier4 hNeOwner

/-- **CPI Risk Spec 6 (`hyperlane-sealevel-token` Decimal Downscaling Dust Loss)**:
    `libraries/hyperlane-sealevel-token/src/processor.rs:888-914` debits full `local_amount`
    without stripping downscaling dust, trapping/burning tokens for 0 remote credit. -/
theorem cpi_decimal_downscale_dust_loss_risk :
    let localAmount := 999
    let remoteAmount := convertDecimals localAmount 9 6
    localAmount > 0 ∧ remoteAmount = 0 :=
  counterexample_decimal_downscale_dust_loss

/-- **CPI Ecosystem Spec 7 (3 Universal First-Principles Laws — Safe `Tier0` Configuration)**:
    For `Tier0` (extension-free) mints and equal decimals, Hyperlane Solana satisfies
    `NoRiskFreeExtraction`, `GlobalVaultSolvency`, and `VaultLiveness`. -/
theorem cpi_hyperlane_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction hlEco attacker ∧
    GlobalVaultSolvency hlEco ∧
    VaultLiveness hlEco (fun s => s.paused = false) :=
  ⟨hyperlane_law1_no_risk_free_extraction attacker,
   hyperlane_law2_global_vault_solvency,
   hyperlane_law3_vault_liveness⟩

end Solana.Protocols.HyperlaneSolana.CpiSpec
