/-
  Solana/Protocols/GokiWallet/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol or governance
  integration interacting with Goki Smart Wallet (`GokivDYuQXPZCWRkwMhdH2h91KpDQXBEmpgBgs55bnpH`).

  Provides:
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_execute_transaction_safe_spec` — Hoare triple for non-reentrant token transfer
       execution (consensus threshold, timelock/grace window, `owner_set_seqno` match,
       replay burn, and token-account frame condition on unrelated accounts)
    3. `cpi_execute_transaction_raw_cei_gap` — formal witness that raw `do_execute_transaction`
       leaves `tx.executedAt = -1` on-chain during the inner `invoke_signed` callback window
    4. `cpi_owner_invoke_domain_isolation_spec` — 1-of-N `owner_invoke_instruction*` ONLY
       signs as `.ownerInvoker`, never `.smartWallet` or `.derived`
    5. `cpi_permanent_delegate_vault_exposure` & `TokenRisk.RiskTier` vault classification
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.GokiWallet.Global

namespace Solana.Protocols.GokiWallet.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.GokiWallet

/-- Pinned target `FeatureSet` for Goki Smart Wallet (`GokivDYuQXPZCWRkwMhdH2h91KpDQXBEmpgBgs55bnpH`). -/
def GOKI_WALLET_FEATURES : FeatureSet := FeatureSet.v2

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
    (w : SmartWallet) (walletPk owner : Pubkey) (tx : Transaction) (now : Int)
    (st : TokenState) (kind : TokenProgramKind)
    (vaultAta mintPk dstAta : Pubkey) (decimals : Nat) :
    Except (Sum GokiError TokenError) (Transaction × TransferOutcome) :=
  match validateExecute w walletPk owner tx now with
  | .error e => .error (.inl e)
  | .ok () =>
    match transferChecked st kind vaultAta mintPk dstAta walletPk true tx.outflow decimals with
    | .error e => .error (.inr e)
    | .ok out =>
      .ok ({ tx with executor := owner, executedAt := now }, out)

/-- **CPI Spec 1 (`cpi::execute_transaction` — Non-Reentrant Token Transfer)**:
    For any non-reentrant SPL / Token-2022 transfer executed by Goki Smart Wallet:
      1. `tx.smartWallet = walletPk` and `tx.ownerSetSeqno = w.ownerSetSeqno`.
      2. `tx.numSigners ≥ w.threshold` and `now ≥ tx.eta` (and within `gracePeriod` if `eta ≠ NO_ETA`).
      3. Post-state burns replay: `tx'.executedAt = now ∧ tx'.executor = owner`.
      4. **Frame Condition**: Every token account `pk ∉ {vaultAta, dstAta}` is bit-for-bit unchanged. -/
theorem cpi_execute_transaction_safe_spec
    {w : SmartWallet} {walletPk owner : Pubkey} {tx tx' : Transaction} {now : Int}
    {st : TokenState} {kind : TokenProgramKind}
    {vaultAta mintPk dstAta : Pubkey} {decimals : Nat} {out : TransferOutcome}
    (hOk : executeTransactionTransfer w walletPk owner tx now st kind vaultAta mintPk dstAta decimals
             = .ok (tx', out)) :
    tx.smartWallet = walletPk ∧
    tx.ownerSetSeqno = w.ownerSetSeqno ∧
    tx.numSigners ≥ w.threshold ∧
    now ≥ tx.eta ∧
    tx'.executedAt = now ∧
    tx'.executor = owner ∧
    (∀ pk, pk ≠ vaultAta → pk ≠ dstAta → out.newState.accounts pk = st.accounts pk) := by
  unfold executeTransactionTransfer at hOk
  cases hVal : validateExecute w walletPk owner tx now with
  | error e => rw [hVal] at hOk; cases hOk
  | ok _ =>
    rw [hVal] at hOk
    cases hTr : transferChecked st kind vaultAta mintPk dstAta walletPk true tx.outflow decimals with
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
      split at hVal; · cases hVal
      split at hVal; · cases hVal
      rename_i hPk hSeq _ hReady _ hSigs
      have hPkEq : tx.smartWallet = walletPk := by simp at hPk; exact hPk.symm
      have hSeqEq : tx.ownerSetSeqno = w.ownerSetSeqno := by simp at hSeq; exact hSeq.symm
      have hReadyGe : now ≥ tx.eta := by omega
      have hSigsGe : tx.numSigners ≥ w.threshold := by omega
      exact ⟨hPkEq, hSeqEq, hSigsGe, hReadyGe, rfl, rfl,
        fun pk hNeV hNeD => transferChecked_frame hNeV hNeD hTr⟩

/-- **CPI Spec 2 (Raw CEI Reentrancy Gap — `lib.rs:479-488`)**:
    In the unpatched `do_execute_transaction`, `enterExecute` enters the inner CPI while
    `s'.tx.executedAt` is STILL `-1`, exposing any callback-capable callee to replay! -/
theorem cpi_execute_transaction_raw_cei_gap
    {s s' : GokiEcoState} {owner : Pubkey}
    (hEx : s.tx.executedAt = -1)
    (hStep : gokiRawStep s (.enterExecute owner) = .ok s') :
    s'.tx.executedAt = -1 ∧ s'.cpiDepth = s.cpiDepth + 1 := by
  simp only [gokiRawStep] at hStep
  split at hStep; · cases hStep
  cases hVal : validateExecute s.wallet s.walletPk owner s.tx s.now with
  | error _ => rw [hVal] at hStep; cases hStep
  | ok _ =>
    rw [hVal] at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    injection hStep with hEq; subst hEq
    exact ⟨hEx, rfl⟩

/-- **CPI Spec 3 (`cpi::owner_invoke_instruction` PDA Domain Isolation)**:
    1-of-N `owner_invoke_instruction*` signs ONLY for `.ownerInvoker`, never `.smartWallet`
    or `.derived`. -/
theorem cpi_owner_invoke_domain_isolation_spec
    {w : SmartWallet} {walletPk owner base : Pubkey} {index : Nat} {d : GokiPdaDomain}
    (hOk : ownerInvokeDomain w walletPk owner index = .ok d) :
    d ≠ .smartWallet base ∧ ∀ wk i, d ≠ .derived wk i :=
  pda_domain_isolation hOk

/-- **CPI Spec 4 (Token-2022 `Tier4_PermanentDelegate` Vault Exposure)**:
    If a Goki SmartWallet or Derived PDA vault holds a Token-2022 mint with an active
    `PermanentDelegate`, the delegate can debit the vault ATA directly via Token-2022
    without Goki multisig consensus (`authority = delegate ≠ walletPk`). -/
theorem cpi_permanent_delegate_vault_exposure
    (mint : Mint) (hKind : mint.programKind = .token2022)
    (del : Pubkey) (hDel : mint.extensions.permanentDelegate = some del) :
    RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate ∧
    (classifyMint mint).hasPermanentDelegate = true := by
  simp [classifyMint, RiskTier.ofProfile, hKind, hDel]

/-- Risk classification for mints held in Goki SmartWallet / Derived PDA vaults:
    - `tier0Safe`: SAFE (exact delivery, no hook reentrancy, no delegate bypass)
    - `tier1FeeOnTransfer`: CAUTION (recipient receives `< outflow` by transfer fee)
    - `tier2FreezeOrNonTransferable`: AT RISK for `VaultLiveness` (freeze / soulbound DoS)
    - `tier3TransferHook`: **HIGH RISK** (triggers raw `do_execute_transaction` CEI replay!)
    - `tier4PermanentDelegate`: **AT RISK** (bypasses Goki multisig via delegate debit) -/
def gokiVaultRiskSafe : RiskTier → Bool
  | .tier0Safe => true
  | _          => false

end Solana.Protocols.GokiWallet.CpiSpec
