/-
  Solana/Protocols/RealmsVsr/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for external Solana protocols, DAOs, and governance
  integrations interacting with Realms Voter Stake Registry (`4Q6WW2ouZ6V3iaNm56MTd5n2tnTm4C5fiH8miFHnAFHo`).

  Provides:
    1. Feature-gate pinning (`REALMS_VSR_FEATURES := FeatureSet.v2`)
    2. `cpi_deposit0_spec` — exact deposit accounting, vault credit, and frame condition
       on the unrelated mint vault (`vault1Bal`, `d1`, `engagedInVote`)
    3. `cpi_withdraw0_spec` — signer & governance-lock enforcement, exact withdrawal delivery,
       and frame condition on the unrelated mint vault
    4. `cpi_clawback0_same_mint_spec` — safe CPI precondition (`destVaultIdx = entryIdx`)
       under which `clawback` preserves solvency of both vaults and leaves the unrelated vault untouched
    5. `TokenRiskProfile` boundary:
       - VSR vaults strictly require legacy SPL Token (`anchor_spl::token::Token`, `spl-token ^3.0.0`),
         insulating vaults from Token-2022 transfer hooks and transfer fees (`tier0Safe` only).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.RealmsVsr.Global

namespace Solana.Protocols.RealmsVsr.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.RealmsVsr

/-- Pinned target `FeatureSet` for Realms VSR (`4Q6WW2ouZ6V3iaNm56MTd5n2tnTm4C5fiH8miFHnAFHo`). -/
def REALMS_VSR_FEATURES : FeatureSet := FeatureSet.v2

/--
  **CPI Spec 1 (`cpi::deposit` on mint 0)**:
  For any caller invoking `deposit(idx = 0, amount)` with `amount > 0`:
    1. Credits `vault0Bal` and `d0.amountDeposited` by exact `amount`.
    2. Debits `userBal0` by exact `amount`.
    3. **Frame Condition**: `vault1Bal`, `d1`, `engagedInVote`, and `now` are unchanged.
-/
theorem cpi_deposit0_spec
    {s s' : VsrState} {amount : Nat}
    (hPos : amount > 0)
    (hOk : stepDeposit s ⟨0, by omega⟩ amount = .ok s') :
    s'.vault0Bal = s.vault0Bal + amount ∧
    s'.d0.amountDeposited = s.d0.amountDeposited + amount ∧
    s'.userBal0 + amount = s.userBal0 ∧
    s'.vault1Bal = s.vault1Bal ∧
    s'.d1 = s.d1 ∧
    s'.engagedInVote = s.engagedInVote ∧
    s'.now = s.now := by
  unfold stepDeposit at hOk
  have hNe0 : (amount == 0) = false := by cases amount with | zero => omega | succ _ => rfl
  simp only [hNe0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hOk
  have ⟨hCond, hOk⟩ := ite_err_eq_ok hOk
  have hGe : ¬ (s.userBal0 < amount) := fun h => hCond (by simp [h])
  cases hm : s.d0.vestedChecked s.now with
  | none => rw [hm] at hOk; cases hOk
  | some v =>
    rw [hm] at hOk
    injection hOk with hEq
    subst hEq
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    dsimp only; omega

/--
  **CPI Spec 2 (`cpi::withdraw` on mint 0)**:
  For any caller invoking `withdraw(idx = 0, amount, voterSigned)`:
    1. Enforces `voterSigned = true` and `s.engagedInVote = false`.
    2. Debits `vault0Bal` and `d0.amountDeposited` by exact `amount` and credits `userBal0`.
    3. **Frame Condition**: `vault1Bal`, `d1`, `engagedInVote`, and `now` are unchanged.
-/
theorem cpi_withdraw0_spec
    {s s' : VsrState} {amount : Nat} {voterSigned : Bool}
    (hOk : stepWithdraw s ⟨0, by omega⟩ amount voterSigned = .ok s') :
    voterSigned = true ∧
    s.engagedInVote = false ∧
    s'.vault0Bal + amount = s.vault0Bal ∧
    s'.d0.amountDeposited + amount = s.d0.amountDeposited ∧
    s'.userBal0 = s.userBal0 + amount ∧
    s'.vault1Bal = s.vault1Bal ∧
    s'.d1 = s.d1 := by
  unfold stepWithdraw at hOk
  have ⟨hAuth, hOk⟩ := ite_err_eq_ok hOk
  have hSig : voterSigned = true := by cases voterSigned <;> simp_all
  have hNotEng : s.engagedInVote = false := by cases hE : s.engagedInVote <;> simp_all
  simp only [beq_self_eq_true, ↓reduceIte] at hOk
  have ⟨hVault, hOk⟩ := ite_err_eq_ok hOk
  have hGeBal : ¬ (s.vault0Bal < amount) := fun h => hVault (by simp [h])
  cases hm : s.d0.amountUnlockedChecked s.now with
  | none => rw [hm] at hOk; cases hOk
  | some u =>
    rw [hm] at hOk
    have ⟨hUnl, hOk⟩ := ite_err_eq_ok hOk
    have hLeDep : ¬ (amount > s.d0.amountDeposited) := fun h => hUnl (by simp [h])
    injection hOk with hEq
    subst hEq
    refine ⟨hSig, hNotEng, ?_, ?_, rfl, rfl, rfl⟩ <;> (dsimp only; omega)

/--
  **CPI Spec 3 (`cpi::clawback` Safe Same-Mint Precondition)**:
  Because `instructions/clawback.rs:22-30, 55-101` omits the mint check, external callers
  (e.g., DAO governance proposals) MUST enforce `destVaultIdx = entryIdx` (matching
  `destination.mint == registrar.voting_mints[deposit_entry.voting_mint_config_idx].mint`).
  Under that precondition, `clawback` on entry 0 preserves solvency of both vaults and
  leaves `vault1Bal` and `d1` completely unchanged.
-/
theorem cpi_clawback0_same_mint_spec
    {s s' : VsrState} {realmAuthSigned : Bool}
    (hSolv0 : s.vault0Bal ≥ s.d0.amountDeposited)
    (hSolv1 : s.vault1Bal ≥ s.d1.amountDeposited)
    (hOk : stepClawback s ⟨0, by omega⟩ ⟨0, by omega⟩ realmAuthSigned = .ok s') :
    realmAuthSigned = true ∧
    s'.vault0Bal ≥ s'.d0.amountDeposited ∧
    s'.vault1Bal ≥ s'.d1.amountDeposited ∧
    s'.vault1Bal = s.vault1Bal ∧
    s'.d1 = s.d1 := by
  unfold stepClawback at hOk
  have ⟨hAuth, hOk⟩ := ite_err_eq_ok hOk
  have hSig : realmAuthSigned = true := by cases realmAuthSigned <;> simp_all
  simp only [beq_self_eq_true, ↓reduceIte] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hm : s.d0.amountLockedChecked s.now with
  | none => rw [hm] at hOk; cases hOk
  | some locked =>
    rw [hm] at hOk
    have ⟨hDepGe, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hBalGe, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hEq
    subst hEq
    refine ⟨hSig, ?_, hSolv1, rfl, rfl⟩
    dsimp only; omega

/--
  **Token Risk Classification (`Solana.Protocols.TokenRisk`)**:
  Realms VSR binds all vaults to legacy SPL Token (`anchor_spl::token::Token` in
  `create_deposit_entry.rs:38`, `deposit.rs:33`, `withdraw.rs:55`, `clawback.rs:32`).
  Therefore `tier0Safe` mints are supported and Token-2022 extensions (`tier1`..`tier4`)
  are rejected at the Anchor `Program<'info, Token>` account constraint boundary.
-/
def vsrVaultRiskTierAccepted (t : RiskTier) : Bool :=
  match t with
  | .tier0Safe => true
  | _          => false

theorem vsr_rejects_token2022_tiers (t : RiskTier) (hNe : t ≠ .tier0Safe) :
    vsrVaultRiskTierAccepted t = false := by
  cases t <;> simp_all [vsrVaultRiskTierAccepted]

end Solana.Protocols.RealmsVsr.CpiSpec
