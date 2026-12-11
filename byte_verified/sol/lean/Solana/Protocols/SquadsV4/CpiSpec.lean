/-
  Solana/Protocols/SquadsV4/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol or governance
  integration interacting with Squads v4 (`SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`).

  Provides:
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_spending_limit_use_spec` — invariant preservation, vault outflow bound,
       token-account frame condition (non-interference), and `TokenRiskProfile` link
    3. `cpi_vault_transaction_execute_spec` — timelock, replay protection,
       protected-account reentrancy guard, and PDA signer domain isolation
    4. `cpi_permanent_delegate_vault_exposure` — Token-2022 `Tier4_PermanentDelegate`
       mints allow the mint's permanent delegate to debit a Squads vault ATA directly
       via Token-2022 without Squads multisig consensus!
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.SquadsV4.Global

namespace Solana.Protocols.SquadsV4.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.SquadsV4

/-- Pinned target `FeatureSet` for Squads v4 (`SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`). -/
def SQUADS_V4_FEATURES : FeatureSet := FeatureSet.v2

/--
  **Frame Helper**: `SplToken.transferChecked` never modifies any token account `pk`
  distinct from `srcPk` and `dstPk`.
-/
theorem transferChecked_frame
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ srcPk) (hNeDst : pk ≠ dstPk)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

/--
  **CPI Spec 1 (`cpi::spending_limit_use`)**:
  For any caller invoking `spending_limit_use` on an SPL / Token-2022 spending limit:
    1. Preserves `SpendingLimitInv sl'`.
    2. Bounds vault outflow: `out.amountDebited ≤ (spendingLimitReset sl now).remainingAmount`.
    3. Enforces destination whitelist whenever `sl.destinations ≠ []`.
    4. **Frame Condition**: Every token account `pk ∉ {vaultAta, dstAta}` is bit-for-bit unchanged.
-/
theorem cpi_spending_limit_use_spec
    {sl sl' : SpendingLimit} {st : TokenState} {kind : TokenProgramKind}
    {member destination vaultPk vaultAta dstAta : Pubkey}
    {now amount decimals : Nat} {out : TransferOutcome}
    (hInv : SpendingLimitInv sl) (hNow : now ≥ sl.lastReset)
    (hOk : spendingLimitUseToken sl st kind member destination vaultPk vaultAta dstAta
             now amount decimals = .ok (sl', out)) :
    SpendingLimitInv sl' ∧
    out.amountDebited ≤ (spendingLimitReset sl now).remainingAmount ∧
    (sl.destinations ≠ [] → destination ∈ sl.destinations) ∧
    (∀ pk, pk ≠ vaultAta → pk ≠ dstAta → out.newState.accounts pk = st.accounts pk) := by
  have hMain := spending_limit_use_preserves_inv hInv hNow hOk
  refine ⟨hMain.1, hMain.2.1, hMain.2.2, ?_⟩
  unfold spendingLimitUseToken at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  dsimp only at hOk
  split at hOk; · cases hOk
  cases ht : transferChecked st kind vaultAta sl.mint dstAta vaultPk true amount decimals with
  | error e => rw [ht] at hOk; cases hOk
  | ok o =>
    rw [ht] at hOk
    injection hOk with hEq
    injection hEq with _ hOutEq
    subst hOutEq
    intro pk hNeV hNeD
    exact transferChecked_frame hNeV hNeD ht

/--
  **CPI Spec 2 (`cpi::vault_transaction_execute`)**:
  Caller-facing safety contract for `vault_transaction_execute`:
    1. Caller holds `Permission.execute`.
    2. Proposal was `Approved` at `ts` with `now - ts ≥ ms.timeLock`.
    3. `proposalPk` cannot be passed writable to any inner CPI (blocks reentrancy).
    4. Proposal transitions to `.executed now` (blocks replay).
    5. Inner CPI signer PDAs NEVER include any `multisigPda` (prevents config escalation).
-/
theorem cpi_vault_transaction_execute_spec
    {ms : Multisig} {prop prop' : Proposal} {member : Pubkey} {now : Int}
    {proposalPk multisigPk txPk : Pubkey} {cpiAccounts : List AccountMeta}
    {vaultIdx ephemeralCount : Nat} {signerDomains : List SquadsPdaDomain}
    (hOk : vaultTransactionExecute ms prop member now proposalPk cpiAccounts
             multisigPk txPk vaultIdx ephemeralCount = .ok (prop', signerDomains)) :
    ms.memberHasPermission member .execute = true ∧
    (∃ ts, prop.status = .approved ts ∧ now - ts ≥ (ms.timeLock : Int)) ∧
    (∀ m ∈ cpiAccounts, m.pubkey = proposalPk → m.isWritable = false) ∧
    prop'.status = .executed now ∧
    (∀ d ∈ signerDomains, ∀ ck, d ≠ .multisigPda ck) :=
  vault_execute_timelock_reentrancy_and_pda_isolation hOk

/--
  **CPI Spec 3 (`TokenRiskProfile` Link — Permanent Delegate Advisory)**:
  Any Token-2022 mint classified as `RiskTier.tier4PermanentDelegate` holds an active
  `permanentDelegate = some d`, allowing `d` to debit a Squads vault token account
  directly via Token-2022 without Squads multisig consensus. Safe vaults holding
  treasury assets should verify `RiskTier.ofProfile (classifyMint m) = .tier0Safe`
  (which implies `SplToken.isSafeMint m`).
-/
theorem cpi_safe_vault_mint_tier0 (m : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier0

theorem cpi_tier4_vault_permanent_delegate_risk (m : Mint)
    (hTier4 : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    m.programKind = .token2022 ∧ ∃ d, m.extensions.permanentDelegate = some d :=
  tier4_has_permanentDelegate m hTier4

end Solana.Protocols.SquadsV4.CpiSpec
