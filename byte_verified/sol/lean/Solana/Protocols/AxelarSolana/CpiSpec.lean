/-
  Solana/Protocols/AxelarSolana/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Axelar Amplifier Solana (`solana-axelar-gateway`, `solana-axelar-its`,
  `solana-axelar-gas-service`, `solana-axelar-governance` v1.1.2):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_gateway_slot_replay_spec` — 256-slot bitmap prevents double-counting & malleability
    3. `cpi_gateway_message_one_shot_spec` — one-shot `validate_message` replay protection + frame
    4. `cpi_its_flow_limit_spec` — 6-hour epoch net-flow conservation `|flow_in - flow_out| ≤ limit`
    5. `cpi_its_permanent_delegate_risk` — **MEDIUM/HIGH** `Tier4` vault drain on `LockUnlock`
    6. `cpi_its_lock_unlock_fee_zero_net_risk` — **LOW/MEDIUM** 0-amount GMP revert on dust `LockUnlockFee`
    7. `cpi_governance_operator_takeover_risk` — **MEDIUM/HIGH** `update_config` privilege escalation
    8. `cpi_first_principles_spec` — Laws I, II, III (`NoRiskFreeExtraction`, `GlobalVaultSolvency`,
       `VaultLiveness`) for `Tier0` (`LockUnlock`) & `Tier1` (`LockUnlockFee`) mints + Gas Service
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.AxelarSolana.Global

namespace Solana.Protocols.AxelarSolana.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.AxelarSolana

/-- Pinned target `FeatureSet` for Axelar Amplifier Solana (`v1.1.2`, Anchor `1.2.0`). -/
def AXELAR_SOLANA_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`solana-axelar-gateway::verify_signature`)**:
    Each verifier leaf slot (`< 256`) can be counted at most once, preventing ECDSA malleability
    double-counting, with a strict frame condition on all unrelated slots. -/
theorem cpi_gateway_slot_replay_spec {cfg : GatewayConfig} {sess sess' : SigVerificationSession}
    {tHash tEpoch dSep pos wt q : Nat} {mOk sOk : Bool}
    (hOk : processSignature cfg sess tHash tEpoch dSep pos wt q mOk sOk = .ok sess') :
    pos < MAX_SIGNER_SLOTS ∧
    sess.slotVerified pos = false ∧
    sess'.slotVerified pos = true ∧
    processSignature cfg sess' tHash tEpoch dSep pos wt q mOk sOk = .error .slotAlreadyVerified ∧
    (∀ i, i ≠ pos → sess'.slotVerified i = sess.slotVerified i) :=
  gateway_slot_no_double_count hOk

/-- **CPI Spec 2 (`solana-axelar-gateway::validate_message`)**:
    One-shot GMP execution: a validated `command_id` transitions `approved → executed`,
    cannot be replayed, and leaves all unrelated `command_id`s unchanged. -/
theorem cpi_gateway_message_one_shot_spec {gm gm' : GatewayMessages}
    {cmdId mHash : Nat} {pdaOk : Bool}
    (hOk : validateMessage gm cmdId mHash pdaOk = .ok gm') :
    gm.status cmdId = .approved ∧
    gm'.status cmdId = .executed ∧
    validateMessage gm' cmdId mHash pdaOk = .error .messageNotApproved ∧
    (∀ id, id ≠ cmdId → gm'.status id = gm.status id) :=
  gateway_message_one_shot hOk

/-- **CPI Spec 3 (`solana-axelar-its::FlowState::update_flow`)**:
    When `flow_limit = some lim`, every succeeding inbound/outbound transfer bounds both
    individual transfer size and net 6-hour epoch flow by `lim`. -/
theorem cpi_its_flow_limit_spec {fs fs' : FlowState} {curEpoch amount lim : Nat} {isIn : Bool}
    (hLim : fs.flowLimit = some lim)
    (hOk : updateFlow fs curEpoch amount isIn = .ok fs') :
    amount ≤ lim ∧ absDiff fs'.flowIn fs'.flowOut ≤ lim :=
  its_flow_limit_sound hLim hOk

/-- **CPI Risk Spec 4 (`Tier4_PermanentDelegate` — ITS Vault PDA Ownership Bypass)**:
    `its/src/state/token_manager.rs:147-159` checks only `TransferFeeConfig` and accepts
    `Tier4` (`PermanentDelegate`) mints under `LockUnlock`/`LockUnlockFee`, allowing the
    permanent delegate to debit `token_manager_ata` without `token_manager_pda` signing. -/
theorem cpi_its_permanent_delegate_risk
    {mint : Mint} {vaultAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNoFee : mint.extensions.transferFee = none)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → vaultAcc.owner ≠ d) :
    supportsMintExtensions .lockUnlock mint = true ∧
    ∃ d, mint.extensions.permanentDelegate = some d ∧
         authorizeDebit mint vaultAcc d true amount = .ok none :=
  counterexample_its_permanent_delegate_vault_drain hTier4 hNoFee hNeOwner

/-- **CPI Risk Spec 5 (`LockUnlockFee` Dust Zero-Net GMP Revert)**:
    `interchain_transfer.rs:162,291-300` checks `amount == 0` before subtracting the Token-2022
    transfer fee, emitting `amount = 0` GMP messages that revert on `gmp/interchain_transfer.rs:123`. -/
theorem cpi_its_lock_unlock_fee_zero_net_risk :
    outboundLockUnlockFee 1 1 = .ok 0 ∧
    inboundAmountCheck 0 = .error .invalidAmount :=
  counterexample_its_lock_unlock_fee_zero_net_gmp

/-- **CPI Risk Spec 6 (`solana-axelar-governance::update_config` Operator Takeover)**:
    `governance/src/instructions/update_config.rs:4-27` authorizes `operator` alone to overwrite
    `chain_hash` and `address_hash`, enabling full governance takeover without a GMP proposal. -/
theorem cpi_governance_operator_takeover_risk
    (origChain origAddr evilChain evilAddr : Nat) (op : Pubkey)
    (hNe : evilChain ≠ origChain) :
    let cfg0 : GovConfig := { chainHash := origChain, addressHash := origAddr, minEtaDelay := 3600, operator := op }
    govCheckGmpOrigin cfg0 evilChain evilAddr = false ∧
    ∃ cfg1, govUpdateConfig cfg0 op (some evilChain) (some evilAddr) none = .ok cfg1 ∧
            govCheckGmpOrigin cfg1 evilChain evilAddr = true :=
  counterexample_governance_operator_takeover origChain origAddr evilChain evilAddr op hNe

/-- **CPI Ecosystem Spec 7 (3 Universal First-Principles Laws on `Tier0` & `Tier1` Mints + Gas Service)**:
    For any initial state satisfying `AxelarInv` (rent-exempt gas treasury, fee bps ≤ 10000,
    and `Tier0`/`Tier1` mints without `PermanentDelegate`), Axelar Amplifier Solana satisfies:
      - Law I (`NoRiskFreeExtraction`) for any unprivileged `attacker`
      - Law II (`GlobalVaultSolvency`) for every ITS vault
      - Law III (`VaultLiveness`) for every unpaused state with positive matured net claim. -/
theorem cpi_first_principles_spec (initS : AxelarState → Prop) (focusMint attacker : Pubkey)
    (hInit : ∀ s, initS s → AxelarInv s) :
    NoRiskFreeExtraction (axelarEco initS focusMint) attacker ∧
    GlobalVaultSolvency (axelarEco initS focusMint) ∧
    (∀ s u, Reachable (axelarEco initS focusMint).sys s → s.paused = false →
      (axelarEco initS focusMint).maturedClaim u focusMint s > 0 →
      ∃ a s', (axelarEco initS focusMint).isPermissionless a ∧
        (axelarEco initS focusMint).sys.step s a = .ok s' ∧
        (axelarEco initS focusMint).receivedValue u s s' ≥
          (axelarEco initS focusMint).maturedClaim u focusMint s) :=
  ⟨axelar_no_risk_free_extraction initS focusMint attacker hInit,
   axelar_global_vault_solvency initS focusMint hInit,
   axelar_vault_liveness initS focusMint hInit⟩

/-- **Token Risk Tier Classification for Axelar Amplifier Solana ITS (`LockUnlock`/`LockUnlockFee`)**:
    - `tier0Safe`: SAFE (verified by `cpi_first_principles_spec`)
    - `tier1FeeOnTransfer`: SAFE on solvency (`LockUnlockFee` uses `transfer_checked_with_fee` + `amount - fee`),
      minor dust edge case (`cpi_its_lock_unlock_fee_zero_net_risk`)
    - `tier2FreezeAuthority`: AT RISK of issuer freeze on `token_manager_ata`
    - `tier3TransferHook`: AT RISK of DoS/freeze (hooks not rejected, no extra hook accounts passed)
    - `tier4PermanentDelegate`: AT RISK of direct vault drain (`cpi_its_permanent_delegate_risk`) -/
def axelarItsSafeRiskTier : RiskTier → Bool
  | .tier0Safe => true
  | .tier1FeeOnTransfer => true
  | _ => false

end Solana.Protocols.AxelarSolana.CpiSpec
