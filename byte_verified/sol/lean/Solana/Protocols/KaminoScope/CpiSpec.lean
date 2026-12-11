/-
  Solana/Protocols/KaminoScope/CpiSpec.lean — Caller-Facing Oracle CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana DeFi protocols (e.g., Kamino Lend,
  Kamino Vaults) consuming Kamino Scope Oracle (`HFn8GnPADiny6XqUoWE8uRPPxb29ikn4yTuPa9MF2fWJ`):
    - Postconditions (`ScopeInv`, execution-context anti-CPI & ComputeBudget-only prefix,
      Chainlink verifier & Pyth Lazer program binding, freeze authority separation)
    - Frame Conditions (unrelated entries, vault balances, and configuration untouched)
    - `TokenRiskProfile` composability gate (Tier-0 safe mints vs. Token-2022 ScaledUiAmount risk)
    - Pinned `FeatureSet.v2`
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.KaminoScope.Global

namespace Solana.Protocols.KaminoScope.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.KaminoScope

/-- Pinned target `FeatureSet` for Kamino Scope (`SBPFv2+`). -/
def KAMINO_SCOPE_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`scope::refresh_price_list`)**:
    Invoking `refresh_price_list` preserves `ScopeInv`, guarantees top-level execution
    (`currentProgramId = SCOPE_PROGRAM_ID`, `stackHeight ≤ 1`, all preceding instructions
    are `ComputeBudget`), and leaves `config`, `entries`, and all downstream vault balances
    and liabilities unchanged. -/
theorem cpi_refresh_price_list_spec
    {s s' : ScopeState} {ec : ExecCtx} {idx : Nat} {acc : Pubkey} {p : Price} {ts : Nat}
    (hInv : ScopeInv s)
    (hOk : stepRefreshPriceList s ec idx acc p ts = .ok s') :
    ScopeInv s' ∧
    checkExecutionCtx ec = true ∧
    s'.config = s.config ∧
    s'.entries = s.entries ∧
    s'.vaultBal = s.vaultBal ∧
    s'.totalLiabilities = s.totalLiabilities := by
  have ⟨hInv', hEc, _, _⟩ := stepRefreshPriceList_preserves_inv hInv hOk
  refine ⟨hInv', hEc, ?_⟩
  unfold stepRefreshPriceList at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
  split at hOk
  · cases hOk; exact ⟨rfl, rfl, rfl, rfl⟩
  · have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    split at hOk
    · cases hOk; exact ⟨rfl, rfl, rfl, rfl⟩
    · split at hOk
      · split at hOk
        · cases hOk; exact ⟨rfl, rfl, rfl, rfl⟩
        · cases hOk
      · cases hOk; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`scope::refresh_chainlink_price`)**:
    Invoking `refresh_chainlink_price` preserves `ScopeInv`, enforces the hardcoded
    `CHAINLINK_VERIFIER_ID` CPI target, and leaves `config`, `entries`, and vault balances
    unchanged. (Caveat: if `twapEnabled = true` and `refPriceIdx` check fails, this instruction
    reverts and rolls back the TWAP sample; see `counterexample_chainlink_twap_ref_price_deadlock`.) -/
theorem cpi_refresh_chainlink_spec
    {s s' : ScopeState} {vp : Pubkey} {idx : Nat} {fid : Pubkey} {p : Price} {ts : Nat}
    (hInv : ScopeInv s)
    (hOk : stepRefreshChainlinkPrice s vp idx fid p ts = .ok s') :
    ScopeInv s' ∧
    vp = CHAINLINK_VERIFIER_ID ∧
    s'.config = s.config ∧
    s'.entries = s.entries ∧
    s'.vaultBal = s.vaultBal := by
  have ⟨hInv', hVp, _, _⟩ := stepRefreshChainlinkPrice_preserves_inv hInv hOk
  refine ⟨hInv', hVp, ?_⟩
  unfold stepRefreshChainlinkPrice at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := dite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  split at hOk
  · cases hOk; exact ⟨rfl, rfl, rfl⟩
  · have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk; exact ⟨rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`scope::refresh_pyth_lazer_price`)**:
    Invoking `refresh_pyth_lazer_price` preserves `ScopeInv`, enforces the hardcoded
    `PYTH_LAZER_PROGRAM_ID` CPI target and `checkConfidenceInterval` (implicitly rejecting
    zero prices whenever `confFactor ≥ 1`), and leaves `config`, `entries`, and vault balances
    unchanged. -/
theorem cpi_refresh_pyth_lazer_spec
    {s s' : ScopeState} {pp : Pubkey} {idx : Nat} {p : Price} {conf cf ts : Nat}
    (hInv : ScopeInv s)
    (hOk : stepRefreshPythLazerPrice s pp idx p conf cf ts = .ok s') :
    ScopeInv s' ∧
    pp = PYTH_LAZER_PROGRAM_ID ∧
    s'.config = s.config ∧
    s'.entries = s.entries ∧
    s'.vaultBal = s.vaultBal := by
  have ⟨hInv', hPp, _, _⟩ := stepRefreshPythLazerPrice_preserves_inv hInv hOk
  refine ⟨hInv', hPp, ?_⟩
  unfold stepRefreshPythLazerPrice at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk
  split at hOk
  · cases hOk; exact ⟨rfl, rfl, rfl⟩
  · split at hOk
    · split at hOk
      · cases hOk; exact ⟨rfl, rfl, rfl⟩
      · cases hOk
    · cases hOk; exact ⟨rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`scope::freeze_price` Authority Separation)**:
    Only `admin` can unfreeze (`freeze = false`); an active `emergencyCouncil` can only freeze
    (`freeze = true`), and an unset delegate (`DEFAULT_PUBKEY = 0`) has zero freeze rights.
    All prices, TWAPs, and vault balances remain untouched. -/
theorem cpi_freeze_authority_spec
    {s s' : ScopeState} {signer : Pubkey} {idx : Nat} {freeze : Bool}
    (hInv : ScopeInv s)
    (hOk : stepFreezePrice s signer idx freeze = .ok s') :
    ScopeInv s' ∧
    (freeze = false → signer = s.config.admin) ∧
    s'.prices = s.prices ∧
    s'.twaps = s.twaps ∧
    s'.vaultBal = s.vaultBal := by
  have ⟨hInv', hAuth, _, _⟩ := stepFreezePrice_preserves_inv hInv hOk
  refine ⟨hInv', ?_, ?_⟩
  · intro hUnf
    subst hUnf
    unfold ScopeConfig.canFreeze at hAuth
    simp at hAuth
    exact hAuth
  · unfold stepFreezePrice at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := dite_err_eq_ok hOk; dsimp only at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hOk; exact ⟨rfl, rfl, rfl⟩

/-- **CPI Spec 5 (`TokenRiskProfile` Composability Gate)**:
    Kamino Scope itself does not custody SPL/Token-2022 tokens (it reads mint/vault accounts
    and writes `OraclePrices`/`OracleTwaps`). When a downstream lending/vault protocol combines
    a verified Scope oracle state (`ScopeInv s`) with any `Tier0` safe mint, both exact token
    delivery (`isSafeMint m`) and non-zero, clock-clamped oracle pricing hold simultaneously.
    (Note: `Token2022Multiplier` entries reading `ScaledUiAmount` extensions depend directly on
    the mint's extension authority and require suspension/resume governance.) -/
theorem cpi_scope_with_safe_mint_gate
    {m : Mint} {s : ScopeState} {i : Nat}
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe)
    (hInv : ScopeInv s)
    (hi : i < MAX_ENTRIES)
    (hNoZero : (s.entries i).oracleType.allowsZeroPrice = false)
    (hUpdated : (s.prices i).lastUpdatedSlot > 0) :
    isSafeMint m ∧
    (s.prices i).price.value > 0 ∧
    (s.prices i).unixTimestamp ≤ s.clockTs :=
  ⟨tier0_implies_isSafeMint m hTier0,
   hInv.nonZeroPrices i hi hNoZero hUpdated,
   hInv.tsClamped i hi⟩

end Solana.Protocols.KaminoScope.CpiSpec
