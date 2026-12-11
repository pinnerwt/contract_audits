/-
  Solana/Protocols/SquadsV3/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol interacting with
  Squads v3 (`SMPLecH534NA9acpos4G6x7uf3LWbCAwZQE9e8ZekMu`, v1.3.1 / Anchor 0.26.0).

  Provides:
    1. Feature-gate pinning (`FeatureSet.v1`)
    2. `cpi_config_ops_spec` — `add_member` / `remove_member` / `change_threshold`
       preserve `MsInv` and advance `ms_change_index = transaction_index`
    3. `cpi_execute_tx_safe_spec` — CEI-hardened execution contract: member check,
       replay protection, protected-account reentrancy guard, and PDA signer isolation
    4. `cpi_vault_token_transfer_frame` — SPL / Token-2022 transfer frame condition
       on unrelated token accounts
    5. `cpi_safe_vault_mint_tier0` & `cpi_tier4_vault_permanent_delegate_risk` —
       Token-2022 `TokenRiskProfile` classification for Squads v3 vaults
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.SquadsV3.Global

namespace Solana.Protocols.SquadsV3.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.SquadsV3

/-- Pinned target `FeatureSet` for Squads v3 (`SMPLecH534NA9acpos4G6x7uf3LWbCAwZQE9e8ZekMu`). -/
def SQUADS_V3_FEATURES : FeatureSet := FeatureSet.v1

/--
  **CPI Spec 1 (`cpi::add_member` / `remove_member` / `change_threshold`)**:
  Every internal multisig configuration mutation preserves `MsInv` (`1 ≤ threshold ≤ keys.len ≤ 65535`,
  `Nodup`, `msChangeIndex ≤ transactionIndex`) and advances `msChangeIndex := transactionIndex`
  to deprecate all pending `Draft` / `Active` transactions.
-/
theorem cpi_add_member_spec {ms ms' : Ms} {pk : Pubkey}
    (hInv : MsInv ms) (hOk : addMember ms pk = .ok ms') :
    MsInv ms' ∧ ms'.msChangeIndex = ms.transactionIndex :=
  addMember_preserves_inv hInv hOk

theorem cpi_remove_member_spec {ms ms' : Ms} {pk : Pubkey}
    (hInv : MsInv ms) (hOk : removeMember ms pk = .ok ms') :
    MsInv ms' ∧ ms'.msChangeIndex = ms.transactionIndex :=
  removeMember_preserves_inv hInv hOk

theorem cpi_change_threshold_spec {ms ms' : Ms} {thr : Nat}
    (hInv : MsInv ms) (hOk : changeThreshold ms thr = .ok ms') :
    MsInv ms' ∧ ms'.msChangeIndex = ms.transactionIndex :=
  changeThreshold_preserves_inv hInv hOk

/--
  **CPI Spec 2 (`cpi::execute_transaction` — CEI-Hardened Contract)**:
  Caller-facing safety contract for CEI-hardened `executeTxSafe`:
    1. Caller is a current multisig member.
    2. Transaction transitions to `.executed` (blocks replay).
    3. `txPk` cannot be passed writable into inner CPI (blocks reentrancy).
    4. `authority_index ≥ 1` NEVER signs as `.multisigPda` (prevents config escalation).
    5. `authority_index = 0` only targets `SQUADS_V3_PROGRAM_ID` and blocks recursive
       `execute_transaction` / `execute_instruction` discriminators.
-/
theorem cpi_execute_tx_safe_spec
    {ms : Ms} {tx tx' : MsTransaction} {member msPk txPk targetProgram : Pubkey}
    {ixDisc : Nat} {cpiAccounts : List AccountMeta} {dom : SquadsV3PdaDomain}
    (hOk : executeTxSafe ms tx member msPk txPk targetProgram ixDisc cpiAccounts = .ok (tx', dom)) :
    ms.isMember member = true ∧
    tx'.status = .executed ∧
    (∀ m ∈ cpiAccounts, m.pubkey = txPk → m.isWritable = false) ∧
    (tx.authorityIndex ≥ 1 → ∀ ck, dom ≠ .multisigPda ck) ∧
    (tx.authorityIndex = 0 → targetProgram = SQUADS_V3_PROGRAM_ID ∧
       ixDisc ≠ DISC_EXECUTE_TX ∧ ixDisc ≠ DISC_EXECUTE_IX) :=
  execute_tx_safe_pda_isolation hOk

/--
  **CPI Spec 3 (`SplToken.transferChecked` Frame Condition)**:
  When a Squads v3 vault authority PDA (`authority_index ≥ 1`) executes an SPL / Token-2022
  `transferChecked` CPI from `vaultAta` to `dstAta`, every unrelated token account
  `pk ∉ {vaultAta, dstAta}` is bit-for-bit unchanged.
-/
theorem cpi_vault_token_transfer_frame
    {st : TokenState} {kind : TokenProgramKind}
    {vaultAta mintPk dstAta authPda pk : Pubkey}
    {amount dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ vaultAta) (hNeDst : pk ≠ dstAta)
    (h : transferChecked st kind vaultAta mintPk dstAta authPda true amount dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts vaultAta with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstAta with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

/--
  **CPI Spec 4 (`TokenRiskProfile` Link — Permanent Delegate Advisory)**:
  Safe Squads v3 vault mints satisfy `RiskTier.tier0Safe` (`SplToken.isSafeMint`).
  Any Token-2022 mint classified as `RiskTier.tier4PermanentDelegate` holds an active
  `permanentDelegate = some d`, allowing `d` to debit a Squads v3 vault token account
  directly via Token-2022 without Squads multisig consensus.
-/
theorem cpi_safe_vault_mint_tier0 (m : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier0

theorem cpi_tier4_vault_permanent_delegate_risk (m : Mint)
    (hTier4 : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    m.programKind = .token2022 ∧ ∃ d, m.extensions.permanentDelegate = some d :=
  tier4_has_permanentDelegate m hTier4

end Solana.Protocols.SquadsV3.CpiSpec
