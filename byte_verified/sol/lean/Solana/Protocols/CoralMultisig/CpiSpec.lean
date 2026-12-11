/-
  Solana/Protocols/CoralMultisig/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol or governance
  integration interacting with Coral / Serum Multisig (`msigUdDBsR4zSUYqYEDrc1LcgtmuSDDM7KxpRUXNC6U`).

  Provides:
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_execute_transaction_safe_spec` — Hoare triple for non-reentrant token transfer
       execution (consensus threshold, `owner_set_seqno` match, `did_execute` replay burn,
       and token-account frame condition on unrelated accounts)
    3. `cpi_execute_transaction_raw_cei_gap` — formal witness that raw `execute_transaction`
       (`lib.rs:153-189`) leaves `onChainDidExecute = false` during the inner `invoke_signed` window
    4. `cpi_signer_injection_isolation_spec` — `execute_transaction` ONLY elevates `is_signer`
       for `multisig_signer`, never for any other account
    5. `cpi_permanent_delegate_vault_exposure` & `TokenRisk.RiskTier` vault classification
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.CoralMultisig.Global

namespace Solana.Protocols.CoralMultisig.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.CoralMultisig

/-- Pinned target `FeatureSet` for Coral Multisig (`msigUdDBsR4zSUYqYEDrc1LcgtmuSDDM7KxpRUXNC6U`). -/
def CORAL_MULTISIG_FEATURES : FeatureSet := FeatureSet.v2

/-- **Frame Helper**: `SplToken.transferChecked` never modifies any token account `pk`
    distinct from `srcPk` and `dstPk`. -/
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

/-- Composed non-reentrant `execute_transaction` + SPL / Token-2022 `transferChecked` CPI. -/
def executeTransactionTransfer
    (m : Multisig) (multisigPk signerPda : Pubkey) (tx : Transaction)
    (st : TokenState) (kind : TokenProgramKind)
    (vaultAta mintPk dstAta : Pubkey) (decimals : Nat) :
    Except (Sum CoralError TokenError) (Transaction × TransferOutcome) :=
  match validateExecute m multisigPk tx with
  | .error e => .error (.inl e)
  | .ok () =>
    match transferChecked st kind vaultAta mintPk dstAta signerPda true tx.outflow decimals with
    | .error e => .error (.inr e)
    | .ok out =>
      .ok ({ tx with didExecute := true }, out)

/-- **CPI Spec 1 (`cpi::execute_transaction` — Non-Reentrant Token Transfer)**:
    For any non-reentrant SPL / Token-2022 transfer executed by Coral Multisig:
      1. `tx.multisig = multisigPk` and `tx.ownerSetSeqno = m.ownerSetSeqno`.
      2. `tx.didExecute = false` pre-call and `tx.numSigners ≥ m.threshold`.
      3. Post-state burns replay: `tx'.didExecute = true`.
      4. **Frame Condition**: Every token account `pk ∉ {vaultAta, dstAta}` is bit-for-bit unchanged. -/
theorem cpi_execute_transaction_safe_spec
    {m : Multisig} {multisigPk signerPda : Pubkey} {tx tx' : Transaction}
    {st : TokenState} {kind : TokenProgramKind}
    {vaultAta mintPk dstAta : Pubkey} {decimals : Nat} {out : TransferOutcome}
    (hOk : executeTransactionTransfer m multisigPk signerPda tx st kind vaultAta mintPk dstAta decimals
             = .ok (tx', out)) :
    tx.multisig = multisigPk ∧
    tx.ownerSetSeqno = m.ownerSetSeqno ∧
    tx.didExecute = false ∧
    tx.numSigners ≥ m.threshold ∧
    tx'.didExecute = true ∧
    (∀ pk, pk ≠ vaultAta → pk ≠ dstAta → out.newState.accounts pk = st.accounts pk) := by
  unfold executeTransactionTransfer at hOk
  cases hVal : validateExecute m multisigPk tx with
  | error e => rw [hVal] at hOk; cases hOk
  | ok _ =>
    rw [hVal] at hOk
    cases hTr : transferChecked st kind vaultAta mintPk dstAta signerPda true tx.outflow decimals with
    | error e => rw [hTr] at hOk; cases hOk
    | ok o =>
      rw [hTr] at hOk
      injection hOk with hEq
      injection hEq with hTxEq hOutEq
      subst hTxEq; subst hOutEq
      unfold validateExecute at hVal
      split at hVal; · cases hVal
      split at hVal; · cases hVal
      split at hVal; · cases hVal
      split at hVal; · cases hVal
      rename_i hPk hSeq hDid hSigs
      have hPkEq : tx.multisig = multisigPk := by simp at hPk; exact hPk
      have hSeqEq : tx.ownerSetSeqno = m.ownerSetSeqno := by simp at hSeq; exact hSeq.symm
      have hDidF : tx.didExecute = false := by
        cases hd : tx.didExecute <;> simp [hd] at hDid ⊢
      have hSigsGe : tx.numSigners ≥ m.threshold := by omega
      exact ⟨hPkEq, hSeqEq, hDidF, hSigsGe, rfl,
        fun pk hNeV hNeD => transferChecked_frame hNeV hNeD hTr⟩

/-- **CPI Spec 2 (Raw CEI + Missing Flush Gap — `lib.rs:153-189`)**:
    In unpatched `execute_transaction`, `enterExecute` invokes the inner CPI while
    `s'.onChainDidExecute` is STILL `false`, exposing any callback-capable callee or
    Token-2022 `TransferHook` to permissionless reentrant replay! -/
theorem cpi_execute_transaction_raw_cei_gap
    {s s' : CoralEcoState}
    (hEx : s.onChainDidExecute = false)
    (hStep : coralRawStep s .enterExecute = .ok s') :
    s'.onChainDidExecute = false ∧ s'.cpiDepth = s.cpiDepth + 1 := by
  simp only [coralRawStep] at hStep
  split at hStep; · cases hStep
  cases hVal : validateExecute s.multisig s.multisigPk { s.tx with didExecute := s.onChainDidExecute } with
  | error _ => rw [hVal] at hStep; cases hStep
  | ok _ =>
    rw [hVal] at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    injection hStep with hEq; subst hEq
    exact ⟨hEx, rfl⟩

/-- **CPI Spec 3 (`lib.rs:171-181` Signer Injection Isolation)**:
    `execute_transaction` ONLY elevates `isSigner` for `multisigSigner`, never for any other key. -/
theorem cpi_signer_injection_isolation_spec
    {multisigSigner : Pubkey} {accs : List TransactionAccount} {acc : TransactionAccount}
    (hMem : acc ∈ injectMultisigSigner multisigSigner accs)
    (hNe : acc.pubkey ≠ multisigSigner) :
    acc ∈ accs :=
  pda_signer_escalation_impossible multisigSigner accs acc hMem hNe

/-- **CPI Spec 4 (Token-2022 `Tier4_PermanentDelegate` Vault Exposure)**:
    If a Coral Multisig `multisig_signer` PDA holds a Token-2022 mint with an active
    `PermanentDelegate`, the delegate can debit the vault ATA directly via Token-2022
    without Coral Multisig consensus (`authority = delegate ≠ signerPda`). -/
theorem cpi_permanent_delegate_vault_exposure
    (mint : Mint) (hKind : mint.programKind = .token2022)
    (del : Pubkey) (hDel : mint.extensions.permanentDelegate = some del) :
    RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate ∧
    (classifyMint mint).hasPermanentDelegate = true := by
  simp [classifyMint, RiskTier.ofProfile, hKind, hDel]

/-- Risk classification for mints held in Coral Multisig `multisig_signer` PDA vaults:
    - `tier0Safe`: SAFE (exact delivery, no hook reentrancy, no delegate bypass)
    - `tier1FeeOnTransfer`: CAUTION (recipient receives `< outflow` by transfer fee)
    - `tier2FreezeOrNonTransferable`: AT RISK for `VaultLiveness` (freeze / soulbound DoS)
    - `tier3TransferHook`: **HIGH RISK** (triggers raw `execute_transaction` CEI replay!)
    - `tier4PermanentDelegate`: **AT RISK** (bypasses multisig via delegate debit) -/
def coralVaultRiskSafe : RiskTier → Bool
  | .tier0Safe => true
  | _          => false

end Solana.Protocols.CoralMultisig.CpiSpec
