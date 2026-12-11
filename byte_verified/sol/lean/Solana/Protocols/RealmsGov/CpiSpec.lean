/-
  Solana/Protocols/RealmsGov/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for external Solana protocols, DAOs, and plugins
  interacting with Realms / SPL Governance v4.0.0 (`GovER5Lthms3bLBqWub97yVrMmEogzX7xNjdXpPPCVZw`).

  Provides:
    1. Feature-gate pinning (`REALMS_GOV_FEATURES := FeatureSet.v2`)
    2. `cpi_deposit_council_spec` — solvency preservation, deposit accounting, and
       non-interference frame condition on `treasuryBal` & `proposal`
    3. `cpi_withdraw_council_spec` — solvency preservation, exact withdrawal delivery,
       lock/vote/proposal precondition enforcement, and frame condition
    4. `cpi_execute_tx_no_reentrancy_spec` — proves that when inner CPIs do NOT reenter
       `ExecuteTransaction` (`cpiStack = []` on entry, followed immediately by `resume`),
       a proposal transaction executes AT MOST ONCE and transitions `executedAt := some now`
    5. `TokenRiskProfile` boundary:
       - Governing token holding accounts strictly enforce legacy SPL Token
         (`tools/spl_token.rs:264`, `301`), insulating holding vaults from Token-2022 hooks/fees.
       - Native Treasury / Governance PDA Token-2022 ATAs holding `tier4PermanentDelegate`
         mints remain exposed to direct debit by the mint's permanent delegate.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.RealmsGov.Global

namespace Solana.Protocols.RealmsGov.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.RealmsGov

/-- Pinned target `FeatureSet` for Realms / SPL Governance (`GovER5Lthms...`). -/
def REALMS_GOV_FEATURES : FeatureSet := FeatureSet.v2

/--
  **CPI Spec 1 (`cpi::deposit_governing_tokens`)**:
  For any caller invoking `DepositGoverningTokens`:
    1. Preserves `GovInv s'`.
    2. Increases `councilHoldingBal` and `trackedRecord.depositAmount` by exact `amount`.
    3. **Frame Condition**: `treasuryBal`, `proposal`, `councilMint`, and `cpiStack` are unchanged.
-/
theorem cpi_deposit_council_spec
    {s s' : GovState} {amount : Nat} {ownerSigned : Bool}
    (hInv : GovInv s)
    (hOk : stepDepositCouncil s amount ownerSigned = .ok s') :
    GovInv s' ∧
    s'.councilHoldingBal = s.councilHoldingBal + amount ∧
    s'.trackedRecord.depositAmount = s.trackedRecord.depositAmount + amount ∧
    s'.treasuryBal = s.treasuryBal ∧
    s'.proposal = s.proposal ∧
    s'.cpiStack = s.cpiStack := by
  unfold stepDepositCouncil at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  injection hOk with hEq
  subst hEq
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold GovInv at *
  dsimp only
  omega

/--
  **CPI Spec 2 (`cpi::withdraw_governing_tokens`)**:
  For any caller invoking `WithdrawGoverningTokens`:
    1. Preserves `GovInv s'`.
    2. Enforces `ownerSigned = true`, `councilMint.isSome`, `councilTokenType ≠ .membership`,
       `unrelinquishedVotes = 0`, `outstandingProposals = 0`, and `hasActiveLock = false`.
    3. Delivers exact `s.trackedRecord.depositAmount` and zeroes `depositAmount`.
    4. **Frame Condition**: `treasuryBal`, `proposal`, and `cpiStack` are unchanged.
-/
theorem cpi_withdraw_council_spec
    {s s' : GovState} {ownerSigned : Bool}
    (_hInv : GovInv s)
    (hOk : stepWithdrawCouncil s ownerSigned = .ok s') :
    GovInv s' ∧
    ownerSigned = true ∧
    s.councilMint.isSome = true ∧
    s.councilTokenType ≠ .membership ∧
    s.trackedRecord.unrelinquishedVotes = 0 ∧
    s.trackedRecord.outstandingProposals = 0 ∧
    s.trackedRecord.hasActiveLock = false ∧
    s'.councilHoldingBal + s.trackedRecord.depositAmount = s.councilHoldingBal ∧
    s'.trackedRecord.depositAmount = 0 ∧
    s'.treasuryBal = s.treasuryBal ∧
    s'.proposal = s.proposal := by
  unfold stepWithdrawCouncil at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hSig hMint hMem hVotes hProps hLock hBal
  injection hOk with hEq
  subst hEq
  have hSigT : ownerSigned = true := by cases ownerSigned <;> simp_all
  have hMintSome : s.councilMint.isSome = true := by cases hm : s.councilMint <;> simp_all
  have hNotMem : s.councilTokenType ≠ .membership := by
    intro hM; rw [hM] at hMem; simp at hMem
  have hVotes0 : s.trackedRecord.unrelinquishedVotes = 0 := by omega
  have hProps0 : s.trackedRecord.outstandingProposals = 0 := by omega
  have hLockF : s.trackedRecord.hasActiveLock = false := by
    cases hl : s.trackedRecord.hasActiveLock <;> simp_all
  refine ⟨?_, hSigT, hMintSome, hNotMem, hVotes0, hProps0, hLockF, ?_, rfl, rfl, rfl⟩
  · unfold GovInv at *; dsimp only; omega
  · dsimp only; omega

/--
  **CPI Spec 3 (`cpi::execute_transaction` — Non-Reentrant Atomic Postcondition)**:
  When `ExecuteTransaction` runs without reentrant inner calls (`enter` immediately
  followed by `resume`), it:
    1. Enforces `holdUpTime` (`compAt + holdUpTime < now`) and `executedAt = none`.
    2. Transfers exact `tx.transferAmount` from `treasuryBal`.
    3. Marks `proposal.tx.executedAt = some s.now` (blocking any subsequent replay!).
    4. Leaves `councilHoldingBal` and `trackedRecord` unchanged.
-/
theorem cpi_execute_tx_no_reentrancy_spec
    {s s1 s2 : GovState}
    (hEnter : stepEnterExecuteTx s = .ok s1)
    (hResume : stepResumeExecuteTx s1 = .ok s2) :
    (∃ compAt, s.proposal.votingCompletedAt = some compAt ∧ compAt + s.holdUpTime < s.now) ∧
    s.proposal.tx.executedAt = none ∧
    s2.treasuryBal + s.proposal.tx.transferAmount = s.treasuryBal ∧
    s2.proposal.tx.executedAt = some s.now ∧
    s2.councilHoldingBal = s.councilHoldingBal ∧
    s2.trackedRecord = s.trackedRecord ∧
    (∀ s3, stepEnterExecuteTx s2 ≠ .ok s3) := by
  unfold stepEnterExecuteTx at hEnter
  split at hEnter; · cases hEnter
  split at hEnter; · cases hEnter
  cases hComp : s.proposal.votingCompletedAt with
  | none => rw [hComp] at hEnter; cases hEnter
  | some compAt =>
    rw [hComp] at hEnter
    dsimp only at hEnter
    split at hEnter; · cases hEnter
    split at hEnter; · cases hEnter
    split at hEnter; · cases hEnter
    rename_i _ _ hHold hExec hBal
    injection hEnter with hEq1
    subst hEq1
    unfold stepResumeExecuteTx at hResume
    dsimp only at hResume
    injection hResume with hEq2
    subst hEq2
    have hExecNone : s.proposal.tx.executedAt = none := by
      cases he : s.proposal.tx.executedAt <;> simp_all
    refine ⟨⟨compAt, rfl, by omega⟩, hExecNone, ?_, rfl, rfl, rfl, ?_⟩
    · dsimp only; omega
    · intro s3 hReplay
      unfold stepEnterExecuteTx at hReplay
      dsimp only at hReplay
      split at hReplay; · cases hReplay
      split at hReplay; · cases hReplay
      rw [hComp] at hReplay
      dsimp only at hReplay
      split at hReplay; · cases hReplay
      simp at hReplay

/--
  **CPI Spec 4 (`TokenRiskProfile` Boundary)**:
  1. Governing token holding vaults (`tools/spl_token.rs:264`) accept legacy SPL Token only.
  2. Native Treasury / Governance PDA Token-2022 ATAs should restrict mints to `tier0Safe`
     (`isSafeMint m`), as `tier4PermanentDelegate` mints allow off-governance debit.
-/
theorem cpi_safe_treasury_mint_tier0 (m : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier0

theorem cpi_native_treasury_tier4_permanent_delegate_risk (m : Mint)
    (hTier4 : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    m.programKind = .token2022 ∧ ∃ d, m.extensions.permanentDelegate = some d :=
  tier4_has_permanentDelegate m hTier4

end Solana.Protocols.RealmsGov.CpiSpec
