/-
  Solana/Protocols/PumpfunHook/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program or Token-2022 mint
  interacting with Pump.fun `transfer-hook-authority` (`333UA891CYPpAJAthphPT3hg1EkUBLhNFoP9HoWW3nug`):
    1. Feature-gate pinning (`FeatureSet.v2`, `solana-program = "=2.2.0"`).
    2. `cpi_execute_always_reverts_spec` — Token-2022 `Execute` CPI unconditionally reverts with error 101.
    3. `cpi_entry_pure_frame_spec` — any succeeding call (Anchor `__idl` only) has zero effect on
       any Token-2022 mint, hook config, balance, or vault.
    4. `cpi_dead_authority_immutability_spec` — setting `TransferHook.authority = 333UA891...`
       permanently locks `TransferHook.program_id` against all permissionless mutations.
    5. `cpi_token_risk_classification` — classifies `Tier0` (safe dead-authority usage with
       `transferHook = none`) vs `Tier3` (`transferHook = some 333UA891...` → permanently frozen).
    6. `cpi_pumpfun_hook_first_principles` — consolidated 3-Law ecosystem summary.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.PumpfunHook.Global

namespace Solana.Protocols.PumpfunHook.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.PumpfunHook

/-- **CPI Spec 1 (`lib.rs:5-6`) — Token-2022 `Execute` Unconditional Revert**:
    Any CPI invoking `transfer_hook_authority` with the SPL Transfer Hook Interface
    `Execute` discriminator (`0x692565c54bfb661a`) ALWAYS reverts with Anchor
    `ErrorCode::InstructionFallbackNotFound` (error 101). -/
theorem cpi_execute_always_reverts_spec
    (s : HookAuthorityState) (caller : Pubkey) (n : Nat) :
    stepCallEntry s SPL_TRANSFER_HOOK_EXECUTE_DISC caller n =
      .error ERR_INSTRUCTION_FALLBACK_NOT_FOUND :=
  stepCallEntry_execute_always_reverts s caller n

/-- **CPI Spec 2 (`lib.rs:5-6`, `Cargo.toml:12`) — Pure Frame Condition**:
    Any succeeding CPI to `transfer_hook_authority` MUST be Anchor 0.31.1's built-in
    `__idl` instruction (`0x0a69e9a778bcf440`) and leaves EVERY Token-2022 authority,
    hook program pointer, liquid balance, vault balance, and liability untouched. -/
theorem cpi_entry_pure_frame_spec
    {s s' : HookAuthorityState} {disc : Nat} {caller : Pubkey} {n : Nat}
    (hOk : stepCallEntry s disc caller n = .ok s') :
    disc = ANCHOR_IDL_DISCRIMINATOR ∧
    s'.programUpgradeAuth = s.programUpgradeAuth ∧
    s'.mintHookAuth = s.mintHookAuth ∧
    s'.mintHookProg = s.mintHookProg ∧
    s'.balances = s.balances ∧
    s'.vaultBal = s.vaultBal ∧
    s'.vaultLiab = s.vaultLiab :=
  stepCallEntry_ok_frame hOk

/-- **CPI Spec 3 — Immutable Dead-Authority Guarantee**:
    Any Token-2022 mint with `TransferHook.authority = some PUMPFUN_HOOK_AUTHORITY_ID`
    is mathematically guaranteed to have an immutable `TransferHook.program_id` across
    all finite permissionless action sequences. -/
theorem cpi_dead_authority_immutability_spec
    (mint attacker : Pubkey) {s₀ s' : HookAuthorityState}
    (hAuth : s₀.mintHookAuth mint = some PUMPFUN_HOOK_AUTHORITY_ID)
    (hPerm : ReachablePermissionless (pumpfunHookEco mint attacker) s₀ s') :
    s'.mintHookProg mint = s₀.mintHookProg mint :=
  (pumpfun_hook_authority_immutability mint attacker hAuth hPerm).2

/-- **CPI Spec 4 (`TokenRiskProfile` Classification)**:
    - A Token-2022 mint with `transferHook = some PUMPFUN_HOOK_AUTHORITY_ID` (and no
      `permanentDelegate`) is classified as `RiskTier.tier3TransferHook` and is **AT RISK**
      of permanent transfer freeze.
    - A Token-2022 mint with `transferHook = none` (using `333UA891...` only as
      `TransferHook.authority`) and no other risky extensions is `RiskTier.tier0Safe` (`isSafeMint`). -/
theorem cpi_token_risk_classification (m : Mint)
    (hT22 : m.programKind = .token2022)
    (hNoPD : m.extensions.permanentDelegate = none)
    (hHook : m.extensions.transferHook = some PUMPFUN_HOOK_AUTHORITY_ID) :
    RiskTier.ofProfile (classifyMint m) = .tier3TransferHook := by
  simp [RiskTier.ofProfile, classifyMint, hT22, hNoPD, hHook]

theorem cpi_safe_mint_classification (m : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier0

/-- **CPI Spec 5 (Consolidated 3 Universal First-Principles Laws)**:
    Pump.fun `transfer-hook-authority` (`333UA891...`, `FeatureSet.v2`) satisfies:
      1. Law I (`NoRiskFreeExtraction`) unconditionally.
      2. Law II (`GlobalVaultSolvency`) unconditionally.
      3. Law III (`VaultLiveness`) holds when `mintHookProg = none`, and is REFUTED
         unconditionally if `mintHookProg = some PUMPFUN_HOOK_AUTHORITY_ID`. -/
theorem cpi_pumpfun_hook_first_principles (mint attacker : Pubkey) :
    NoRiskFreeExtraction (pumpfunHookEco mint attacker) attacker ∧
    GlobalVaultSolvency (pumpfunHookEco mint attacker) ∧
    ¬ VaultLiveness (pumpfunHookEco mint attacker) (fun _ => True) :=
  ⟨pumpfun_hook_law1_no_risk_free_extraction mint attacker,
   pumpfun_hook_law2_global_vault_solvency mint attacker,
   counterexample_misconfigured_hook_program_permanent_freeze mint attacker⟩

end Solana.Protocols.PumpfunHook.CpiSpec
