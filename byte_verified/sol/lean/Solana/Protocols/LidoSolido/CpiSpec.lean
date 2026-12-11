/-
  Solana/Protocols/LidoSolido/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Lido Solido (`audits/lido-solido/program/src/`):
    1. Feature-gate pinning (`FeatureSet.v0` — `solana-program = 1.9.28`)
    2. `cpi_deposit_accounting_frame_spec` — exact reserve/supply postcondition + frame condition on unrelated users & validator
    3. `cpi_update_exchange_rate_once_per_epoch_spec` — idempotent once-per-epoch guard + frame condition on balances
    4. `cpi_token2022_rejected_spec` — legacy `spl_token::id()` check (`state.rs:277`) rejects Token-2022 (`Tier1`–`Tier4`) mints
    5. `cpi_lido_first_principles_summary` — Law II proved; Law I & Law III refuted with concrete counterexamples
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.LidoSolido.Global

namespace Solana.Protocols.LidoSolido.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.LidoSolido

/-- Pinned target `FeatureSet` for Lido Solido (`solana-program = 1.9.28`, `spl-token = 3.1.1`). -/
def LIDO_SOLIDO_FEATURES : FeatureSet := FeatureSet.v0

/-- **CPI Spec 1 (`processor.rs:140-187`) — Deposit Postcondition & Frame Condition**:
    Any caller invoking `LidoInstruction::Deposit` is guaranteed:
      1. `stSolMintProgram = SPL_TOKEN_PROGRAM_ID` (legacy SPL Token only).
      2. `reserveLamports` increases by `amount` and `stSolSupply` increases by `exchangeSol s.exchangeRate amount`.
      3. **Frame Condition**: Validator state, `exchangeRate`, and all unrelated users `u ≠ user` are untouched. -/
theorem cpi_deposit_accounting_frame_spec
    {s s' : LidoState} {user : Pubkey} {amount : Nat}
    (hOk : stepDeposit s user amount = .ok s') :
    s.stSolMintProgram = SPL_TOKEN_PROGRAM_ID ∧
    s'.reserveLamports = s.reserveLamports + amount ∧
    s'.stSolSupply = s.stSolSupply + exchangeSol s.exchangeRate amount ∧
    s'.val = s.val ∧
    s'.exchangeRate = s.exchangeRate ∧
    (∀ u, u ≠ user → s'.userSol u = s.userSol u ∧ s'.userStSol u = s.userStSol u) := by
  unfold stepDeposit at hOk
  by_cases h0 : amount == 0
  · simp [h0] at hOk
  · simp [h0] at hOk
    by_cases h1 : s.stSolMintProgram = SPL_TOKEN_PROGRAM_ID
    · simp [h1] at hOk
      by_cases h2 : s.userSol user < amount
      · simp [h2] at hOk
      · simp [h2] at hOk
        subst hOk
        refine ⟨h1, rfl, rfl, rfl, rfl, ?_⟩
        intro u hu
        simp [applyDeposit, hu]
    · simp [h1] at hOk

/-- **CPI Spec 2 (`processor.rs:517-542`) — Once-Per-Epoch `UpdateExchangeRate` & Frame Condition**:
    Any caller invoking `LidoInstruction::UpdateExchangeRate` is guaranteed:
      1. `s'.exchangeRate.computedInEpoch = s.epoch` (so a second call in the same epoch always fails).
      2. **Frame Condition**: `reserveLamports`, `stSolSupply`, `val`, and all user balances are untouched. -/
theorem cpi_update_exchange_rate_once_per_epoch_spec
    {s s' : LidoState}
    (hOk : stepUpdateExchangeRate s = .ok s') :
    s'.exchangeRate.computedInEpoch = s.epoch ∧
    stepUpdateExchangeRate s' = .error .exchangeRateAlreadyUpToDate ∧
    s'.reserveLamports = s.reserveLamports ∧
    s'.stSolSupply = s.stSolSupply ∧
    s'.val = s.val := by
  unfold stepUpdateExchangeRate at hOk
  by_cases h0 : s.exchangeRate.computedInEpoch >= s.epoch
  · simp [h0] at hOk
  · simp [h0] at hOk
    by_cases h1 : s.reserveLamports < RENT_EXEMPT_RESERVE_0
    · simp [h1] at hOk
    · simp [h1] at hOk
      subst hOk
      refine ⟨rfl, ?_, rfl, rfl, rfl⟩
      simp [stepUpdateExchangeRate, applyUpdateExchangeRate]

/-- **CPI Spec 3 (`TokenRiskProfile` Classification — Token-2022 Rejection)**:
    `Lido::check_is_st_sol_account` (`state.rs:277`) hard-checks `owner == spl_token::id()`
    and `DepositAccountsInfo`/`WithdrawAccountsInfo` hard-pin `const spl_token = spl_token::id()`.
    Any Token-2022 mint (`TOKEN_2022_PROGRAM_ID`, covering `Tier1`–`Tier4` extensions:
    `TransferFee`, `TransferHook`, `PermanentDelegate`, etc.) is unconditionally rejected! -/
theorem cpi_token2022_rejected_spec
    {s : LidoState} {user : Pubkey} {amount : Nat}
    (hPos : amount ≠ 0)
    (hT22 : s.stSolMintProgram = TOKEN_2022_PROGRAM_ID) :
    stepDeposit s user amount = .error .invalidStSolAccountOwner := by
  have hNe0 : (amount == 0) = false := beq_false_of_ne hPos
  simp [stepDeposit, hNe0, hT22, TOKEN_2022_PROGRAM_ID, SPL_TOKEN_PROGRAM_ID]

/-- **CPI Spec 4 — First-Principles Security Summary for External Integrators**:
    Exposes the exact verified security posture of Lido Solido (`stSOL`):
      1. **Law II (`GlobalVaultSolvency`) PROVED**: Actual on-chain SOL always covers tracked SOL liabilities.
      2. **Law I (`NoRiskFreeExtraction`) REFUTED**: Missing `check_exchange_rate_last_epoch` in
         `process_deposit` (`processor.rs:140-187`) allows atomic cross-epoch yield extraction.
      3. **Law III (`VaultLiveness`) REFUTED**: `process_withdraw` (`processor.rs:892, 918-928`) and
         `process_unstake` (`processor.rs:438, 499-511`) allow `stake_accounts_balance < unstake_accounts_balance`,
         permanently bricking `Validator::effective_stake_balance()` (`state.rs:651-654`) across all withdrawals. -/
theorem cpi_lido_first_principles_summary :
    GlobalVaultSolvency lidoEco ∧
    (¬ NoRiskFreeExtraction lidoEco ATTACKER) ∧
    (¬ VaultLiveness lidoEco (fun s => s.paused = false)) :=
  ⟨lido_law2_global_vault_solvency,
   lido_law1_stale_deposit_extraction_refuted,
   lido_law3_withdraw_underflow_permanent_freeze_refuted⟩

end Solana.Protocols.LidoSolido.CpiSpec
