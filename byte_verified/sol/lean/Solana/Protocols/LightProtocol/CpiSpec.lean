/-
  Solana/Protocols/LightProtocol/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Light Protocol ZK Compression:
    - `system` (`SySTEM1eSU2p4BGQfQpimFEWWSC1XDFeun3Nqzz3rT7`)
    - `account-compression` (`compr6CUsB5m2jS4Y3831ztGSTnDpnKJTKS95d64XVq`)
    - `compressed-token` (`cTokenmWW8bLPjZEBAUgYy3zKxQZW6VKi7bqNFEVv3m`)

  Exports:
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_light_nullifier_no_double_spend_spec` — Nullifier uniqueness & replay prevention
    3. `cpi_light_sol_and_token_pool_solvency_spec` — SOL & SPL pool backing conservation
    4. `cpi_light_delegate_freeze_contamination_risk` — LOW counterexample
       (`token_input.rs:89-94` + `decompress.rs:59-61, 79-85`)
    5. `cpi_light_token_risk_tier_spec` — Token-2022 extension enforcement (`check_mint_extensions.rs`)
    6. `cpi_light_protocol_first_principles` — All 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.LightProtocol.Global

namespace Solana.Protocols.LightProtocol.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.LightProtocol

/-- Pinned target `FeatureSet` for Light Protocol ZK Compression (Solana 2.3 / Pinocchio 0.9). -/
def LIGHT_PROTOCOL_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Nullifier Exclusivity & No Double-Spend)**:
    Across every reachable state of Light Protocol, any tracked compressed leaf can be nullified
    at most once (`trackedLeafSpentCount ≤ 1`), and any replay fails with `ERR_ALREADY_NULLIFIED`. -/
theorem cpi_light_nullifier_no_double_spend_spec (attacker : Pubkey) :
    ∀ s, Reachable (lightEco attacker).sys s →
      s.trackedLeafSpentCount ≤ 1 ∧
      (s.trackedLeafNullified = true →
        ∀ c, stepLight attacker s (.spendTrackedLeaf c true true) =
          .error (.ProgramError ERR_ALREADY_NULLIFIED)) :=
  light_no_double_spend attacker

/-- **CPI Spec 2 (SOL Pool & Token Pool Solvency)**:
    In every reachable state, `SOL_POOL_PDA` covers all compressed SOL lamports and
    `TOKEN_POOL_PDA` covers all compressed token liabilities. -/
theorem cpi_light_sol_and_token_pool_solvency_spec (attacker : Pubkey) :
    ∀ s, Reachable (lightEco attacker).sys s →
      s.solPoolBal ≥ s.totalCompressedSol ∧ s.tokenPoolBal ≥ s.totalCompressedTokens := by
  intro s hReach
  have hSolv := light_law2_global_vault_solvency attacker
  have h1 := hSolv s SOL_POOL_PDA hReach
  have h2 := hSolv s TOKEN_POOL_PDA hReach
  dsimp [lightEco] at h1 h2
  simp at h1
  have hNe : TOKEN_POOL_PDA ≠ SOL_POOL_PDA := by decide
  simp [hNe] at h2
  exact ⟨h1, h2⟩

/-- **CPI Risk Spec 3 (LOW — Delegated `CompressedOnly` Freeze Contamination)**:
    An approved delegate on a frozen non-ATA `CompressedOnly` compressed account can decompress it
    into any OTHER unfrozen non-ATA CToken account of the same owner & mint, freezing the
    destination account (`token_input.rs:89-94` + `decompress.rs:59-61, 79-85`). -/
theorem cpi_light_delegate_freeze_contamination_risk :
    ∃ (s0 s1 : FreezeContaminationState) (victim attacker : Pubkey),
      attacker ≠ victim ∧
      s0.targetCToken.isFrozen = false ∧
      stepDecompressCompressedOnly s0 attacker 10 = .ok s1 ∧
      s1.targetCToken.isFrozen = true ∧
      stepCTokenTransferOut s1.targetCToken victim 1000000 = .error .accountFrozen := by
  rcases counterexample_delegate_freezes_unrelated_ctoken with ⟨s1, hNe, hUnf, hDec, hFrz, hBlk⟩
  exact ⟨_, s1, 100, 200, hNe, hUnf, hDec, hFrz, hBlk⟩

/-- **CPI Spec 4 (`TokenRiskProfile` Extension Enforcement)**:
    Classic SPL Token mints (without freeze authority) are `tier0Safe`. For Token-2022 mints,
    `enforce_extension_state` (`check_mint_extensions.rs:43-54`) blocks compression whenever
    `isPaused = true`, `hasNonZeroFee = true`, or `hasNonNilHook = true`, while decompression
    intentionally bypasses these checks so existing users can always recover their tokens. -/
theorem cpi_light_token_risk_tier_spec (mint : Mint) (ext : MintExtState)
    (hClassic : mint.programKind = .splToken) :
    ((mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) ∧
     (ext.isPaused = true ∨ ext.hasNonZeroFee = true ∨ ext.hasNonNilHook = true →
       ext.canCompress = false)) := by
  refine ⟨?_, ?_⟩
  · intro hNoFrz
    simp [classifyMint, hClassic, hNoFrz, RiskTier.ofProfile]
  · intro hBad
    rcases hBad with h | h | h <;> simp [MintExtState.canCompress, h]

/-- **CPI Ecosystem Spec 5 (All 3 Universal First-Principles Laws)**:
    Light Protocol satisfies:
      1. `NoRiskFreeExtraction` (for any unprivileged attacker acting alone),
      2. `GlobalVaultSolvency` (`SOL_POOL_PDA` & `TOKEN_POOL_PDA`), and
      3. `VaultLiveness` (for `USER_KEY ≠ attacker`, even under Token-2022 pause/fee/hook activation). -/
theorem cpi_light_protocol_first_principles (attacker : Pubkey)
    (hNe : attacker ≠ USER_KEY) :
    NoRiskFreeExtraction (lightEcoAttackerOnly attacker) attacker ∧
    GlobalVaultSolvency (lightEco attacker) ∧
    VaultLiveness (lightEco attacker) (fun _ => True) :=
  ⟨light_law1_no_risk_free_extraction attacker,
   light_law2_global_vault_solvency attacker,
   light_law3_vault_liveness attacker hNe⟩

end Solana.Protocols.LightProtocol.CpiSpec
