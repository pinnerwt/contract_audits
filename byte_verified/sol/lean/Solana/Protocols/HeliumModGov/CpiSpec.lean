/-
  Solana/Protocols/HeliumModGov/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for external Solana protocols and DAOs interacting
  with Helium Modular Governance (`proposal`, `state_controller`, `organization`,
  `organization_wallet`, `token_voter`, `nft_voter`).

  Provides:
    1. Feature-gate pinning (`HELIUM_MOD_GOV_FEATURES := FeatureSet.v2`)
    2. `cpi_deposit_spec` — solvency, receipt/vault postcondition, and frame condition
    3. `cpi_withdraw_spec` — solvency, exact zero-dust `vaultBal = amount` precondition,
       and frame condition
    4. `cpi_resolve_spec` — threshold enforcement and frame condition
    5. `cpi_execute_tx_atomic_spec` — non-reentrant atomic execution postcondition
       (`closed = true`, exact `transferAmount`, frame condition)
    6. `TokenRiskProfile` classification for `token_voter` and `organization_wallet`
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.HeliumModGov.Global

namespace Solana.Protocols.HeliumModGov.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.HeliumModGov

/-- Pinned target `FeatureSet` for Helium Modular Governance. -/
def HELIUM_MOD_GOV_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`token_voter::cpi::deposit_v0`)**:
    Preserves `ModGovInv`, initializes receipt (`amount`, `vaultBal`), and leaves
    `treasuryBal`, `proposal`, `choiceTx`, and `cpiStack` unchanged. -/
theorem cpi_deposit_spec
    {s s' : ModGovState} {caller : Pubkey} {amount : Nat}
    (hInv : ModGovInv s)
    (hOk : stepDeposit s caller amount = .ok s') :
    ModGovInv s' ∧ s'.receipt.active = true ∧ s'.receipt.holder = caller ∧
    s'.receipt.amount = amount ∧ s'.receipt.vaultBal = amount ∧
    s'.treasuryBal = s.treasuryBal ∧ s'.proposal = s.proposal ∧
    s'.choiceTx = s.choiceTx ∧ s'.cpiStack = s.cpiStack := by
  have hInv' := modGovStep_preserves_inv s (.deposit caller amount) s' hInv hOk
  unfold stepDeposit at hOk
  split at hOk; · cases hOk
  split at hOk
  · split at hOk; · cases hOk
    injection hOk with hEq; subst hEq
    exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at hOk
    · split at hOk; · cases hOk
      injection hOk with hEq; subst hEq
      exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hOk

/-- **CPI Spec 2 (`token_voter::cpi::withdraw_v0`)**:
    Preserves `ModGovInv`, enforces `vaultBal = receipt.amount` (zero-dust requirement
    of `close_account`), deactivates receipt, and leaves `treasuryBal`, `proposal`,
    and `choiceTx` unchanged. -/
theorem cpi_withdraw_spec
    {s s' : ModGovState} {caller : Pubkey}
    (hInv : ModGovInv s)
    (hOk : stepWithdraw s caller = .ok s') :
    ModGovInv s' ∧ s.receipt.active = true ∧ s.receipt.holder = caller ∧
    s.receipt.vaultBal = s.receipt.amount ∧ s'.receipt.active = false ∧
    s'.receipt.amount = 0 ∧ s'.receipt.vaultBal = 0 ∧
    s'.treasuryBal = s.treasuryBal ∧ s'.proposal = s.proposal ∧ s'.choiceTx = s.choiceTx := by
  have hInv' := modGovStep_preserves_inv s (.withdraw caller) s' hInv hOk
  unfold stepWithdraw at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hAct hHold hLt hDiff
  have hActT : s.receipt.active = true := by cases ha : s.receipt.active <;> simp_all
  have hHoldEq : s.receipt.holder = caller := Decidable.byContradiction hHold
  have hExact : s.receipt.vaultBal = s.receipt.amount := by omega
  split at hOk
  · injection hOk with hEq; subst hEq
    exact ⟨hInv', hActT, hHoldEq, hExact, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at hOk
    · injection hOk with hEq; subst hEq
      exact ⟨hInv', hActT, hHoldEq, hExact, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hOk

/-- **CPI Spec 3 (`state_controller::cpi::resolve_v0`)**:
    Preserves `ModGovInv`, enforces `choice0Weight ≥ threshold`, resolves proposal to
    choice `0`, and leaves `receipt`, `treasuryBal`, `choiceTx`, and `cpiStack` unchanged. -/
theorem cpi_resolve_spec
    {s s' : ModGovState}
    (hInv : ModGovInv s)
    (hOk : stepResolve s = .ok s') :
    ModGovInv s' ∧ s.proposal.choice0Weight ≥ s.proposal.threshold ∧
    s'.proposal.state = .resolved 0 s.now ∧ s'.receipt = s.receipt ∧
    s'.treasuryBal = s.treasuryBal ∧ s'.choiceTx = s.choiceTx ∧ s'.cpiStack = s.cpiStack := by
  have hInv' := modGovStep_preserves_inv s .resolve s' hInv hOk
  unfold stepResolve at hOk
  cases hst : s.proposal.state <;> simp [hst] at hOk
  split at hOk; · cases hOk
  injection hOk with hEq; subst hEq
  exact ⟨hInv', by omega, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`organization_wallet::cpi::execute_transaction_v0` — Non-Reentrant Atomic)**:
    When `execute_transaction_v0` executes atomically (`cpiStack = []`, `enter` followed
    directly by `resume`), `choiceTx` closes (`closed = true`), exact `transferAmount`
    moves from `treasuryBal` to `attackerBal`, and `receipt`/`proposal` are unchanged. -/
theorem cpi_execute_tx_atomic_spec
    {s s1 s2 : ModGovState}
    (hInv : ModGovInv s) (hEmpty : s.cpiStack = [])
    (hEnter : stepEnterExecTx s = .ok s1)
    (hResume : stepResumeExecTx s1 = .ok s2) :
    ModGovInv s2 ∧ s.choiceTx.closed = false ∧ s2.choiceTx.closed = true ∧
    s2.treasuryBal + s.choiceTx.transferAmount = s.treasuryBal ∧
    s2.attackerBal = s.attackerBal + s.choiceTx.transferAmount ∧
    s2.receipt = s.receipt ∧ s2.proposal = s.proposal ∧ s2.cpiStack = [] := by
  have hInv1 := modGovStep_preserves_inv s .enterExecTx s1 hInv hEnter
  have hInv2 := modGovStep_preserves_inv s1 .resumeExecTx s2 hInv1 hResume
  unfold stepEnterExecTx at hEnter
  split at hEnter; · cases hEnter
  rename_i hNotClosed
  have hClosedF : s.choiceTx.closed = false := by cases hc : s.choiceTx.closed <;> simp_all
  cases hst : s.proposal.state <;> simp [hst] at hEnter
  split at hEnter
  · split at hEnter; · cases hEnter
    split at hEnter; · cases hEnter
    split at hEnter; · cases hEnter
    injection hEnter with hEq1; subst hEq1
    unfold stepResumeExecTx at hResume
    simp [hEmpty] at hResume
    subst hResume
    refine ⟨hInv2, hClosedF, rfl, ?_, rfl, rfl, rfl, rfl⟩
    dsimp only; omega
  · cases hEnter

/-- **Token Risk Classification (`Solana.Protocols.TokenRisk`)**:
    `organization_wallet` treasury PDAs executing Token-2022 CPIs are AT RISK under
    `tier3TransferHook` (reentrancy into `execute_transaction_v0`) and
    `tier4PermanentDelegate` (external delegate debit). `token_voter` uses legacy SPL
    Token (`deposit_v0.rs:114`, `withdraw_v0.rs:88`), yet ALL mints remain vulnerable
    to the 1-atom unsolicited dust freeze in `withdraw_v0.rs:140-142`. -/
def isTreasurySafeTokenTier (tier : RiskTier) : Bool :=
  match tier with
  | .tier0Safe                    => true
  | .tier1FeeOnTransfer           => true
  | .tier2FreezeOrNonTransferable => true
  | .tier3TransferHook            => false
  | .tier4PermanentDelegate       => false

theorem treasury_rejects_hook_and_permanent_delegate :
    isTreasurySafeTokenTier .tier3TransferHook = false ∧
    isTreasurySafeTokenTier .tier4PermanentDelegate = false :=
  ⟨rfl, rfl⟩

end Solana.Protocols.HeliumModGov.CpiSpec
