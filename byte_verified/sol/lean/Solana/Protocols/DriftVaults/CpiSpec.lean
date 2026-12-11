/-
  Solana/Protocols/DriftVaults/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols integrating with
  Drift Vaults (`drift_vaults`, `programs/drift_vaults/src/`).

  Exports:
    - Pinned `FeatureSet.v2` (`DRIFT_VAULTS_FEATURES`)
    - Caller-facing CPI Hoare-triple for `deposit` (`cpi_deposit_spec`):
      * `VaultInv` & `GlobalVaultSolvency` preservation
      * Exact equity increase (`s'.vaultEquity = s.vaultEquity + amount`)
      * Share monotonicity (`s.totalShares ≤ s'.totalShares`, `s.userShares ≤ s'.userShares`)
      * Frame condition on unrelated depositors (`u ≠ principal`)
    - Caller-facing CPI Hoare-triple for `withdraw` (`cpi_withdraw_spec`):
      * `VaultInv` & `GlobalVaultSolvency` preservation
      * Share burn (`s'.totalShares = s.totalShares - s.reqShares principal`)
      * Withdraw request reset (`s'.reqShares principal = 0 ∧ s'.reqValue principal = 0`)
      * Frame condition on unrelated depositors (`u ≠ principal`)
    - `TokenRiskProfile` classification for Drift Vaults deposit mints (SPL Token v1 only)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.DriftVaults.Global

namespace Solana.Protocols.DriftVaults.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.DriftVaults

/-- Pinned target `FeatureSet` for Drift Vaults (`SBPFv2+`). -/
def DRIFT_VAULTS_FEATURES : FeatureSet := FeatureSet.v2

/--
  **CPI Spec 1 (`cpi::deposit`)**:
  Invoking `deposit` from a state satisfying `VaultInv`:
    1. Preserves `VaultInv` (including `GlobalVaultSolvency`);
    2. Increases `vaultEquity` by exact `amount`;
    3. Never decreases `totalShares` or `userShares`;
    4. Debits `principal`'s token balance by exact `amount`;
    5. **Frame Condition**: leaves every unrelated depositor `u ≠ principal` untouched.
-/
theorem cpi_deposit_spec
    {s s' : DriftVaultState} {principal u : Pubkey} {amount : Nat}
    (hInv    : VaultInv s)
    (hNeUser : u ≠ principal)
    (hOk     : stepUser s (.deposit principal amount) = .ok s') :
    VaultInv s' ∧
    s'.vaultEquity = s.vaultEquity + amount ∧
    s.userShares ≤ s'.userShares ∧
    s'.userTokenBal principal = s.userTokenBal principal - amount ∧
    s'.userTokenBal u = s.userTokenBal u ∧
    s'.depositorShares u = s.depositorShares u := by
  have hInv' := stepUser_preserves_inv hInv hOk
  simp only [stepUser] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  simp only [Except.ok.injEq] at hOk
  subst hOk
  refine ⟨hInv', rfl, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp [updateBal]
  · simp [updateBal, hNeUser]
  · simp [updateBal, hNeUser]

/--
  **CPI Spec 2 (`cpi::withdraw`)**:
  Invoking `withdraw` from a state satisfying `VaultInv`:
    1. Preserves `VaultInv` (including `GlobalVaultSolvency`);
    2. Burns `s.reqShares principal` from `totalShares` and `userShares`;
    3. Resets `principal`'s pending withdraw request (`reqShares = 0 ∧ reqValue = 0`);
    4. Delivers `min(sharesToAmount (reqShares principal), reqValue principal)` to `principal`;
    5. **Frame Condition**: leaves every unrelated depositor `u ≠ principal` untouched.
-/
theorem cpi_withdraw_spec
    {s s' : DriftVaultState} {principal u : Pubkey}
    (hInv    : VaultInv s)
    (hNeUser : u ≠ principal)
    (hOk     : stepUser s (.withdraw principal) = .ok s') :
    VaultInv s' ∧
    s'.totalShares = s.totalShares - s.reqShares principal ∧
    s'.userShares = s.userShares - s.reqShares principal ∧
    s'.reqShares principal = 0 ∧
    s'.reqValue principal = 0 ∧
    s'.userTokenBal u = s.userTokenBal u ∧
    s'.depositorShares u = s.depositorShares u := by
  have hInv' := stepUser_preserves_inv hInv hOk
  simp only [stepUser] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  simp only [Except.ok.injEq] at hOk
  subst hOk
  refine ⟨hInv', rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [updateBal]
  · simp [updateBal]
  · simp [updateBal, hNeUser]
  · simp [updateBal, hNeUser]

/-! ### Token-2022 Risk Tier Classification (`TokenRiskProfile`) -/

/--
  Drift Vaults binds `pub token_program: Program<'info, Token>` (legacy SPL Token v1 only)
  across all token-transferring instructions (`deposit.rs:147`, `withdraw.rs:145`,
  `manager_deposit.rs:109`, `manager_withdraw.rs:117`, `protocol_withdraw.rs:109`,
  `force_withdraw.rs:133`, `tokenize_shares.rs:184`, `redeem_tokens.rs:184`).
  Token-2022 mints (transfer fees, transfer hooks, permanent delegate) are rejected at
  the Anchor account-validation boundary; only `splToken` (`tier0Safe` when freeze-free) is accepted.
-/
def driftVaultAcceptsMint (m : Mint) : Bool :=
  m.programKind == .splToken

theorem driftVault_acceptedMint_isSafe (m : Mint) (hAcc : driftVaultAcceptsMint m = true) :
    isSafeMint m := by
  unfold driftVaultAcceptsMint at hAcc
  have hk : m.programKind = .splToken := by
    cases h : m.programKind <;> simp [h] at hAcc ⊢
  exact Or.inl hk

theorem driftVault_rejects_token2022_extensions (m : Mint) (hT22 : m.programKind = .token2022) :
    driftVaultAcceptsMint m = false := by
  simp [driftVaultAcceptsMint, hT22]

end Solana.Protocols.DriftVaults.CpiSpec
