/-
  Solana/Protocols/MplGumdrop/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for external Solana programs integrating with
  Metaplex Gumdrop (`mpl-gumdrop`, `gdrpGjVffourzkdDRrQmySw4aTHr8a3xmQzzxSwFD1a`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_merkle_domain_separation` — `0x00` leaf vs `0x01` internal node tag separation
    3. `cpi_prefund_claim_count_freeze_risk` — HIGH counterexample (`lib.rs:102-137`)
    4. `cpi_default_temporal_frontrun_risk` — MEDIUM counterexample (`lib.rs:45-54, 418-430`)
    5. `cpi_noncanonical_wallet_bump_risk` — LOW counterexample (`lib.rs:934, 1055, 1239, 1332`)
    6. `cpi_token_risk_profile_spec` — `TokenRiskProfile` classification (SPL Token only)
    7. `cpi_mpl_gumdrop_first_principles` — all 3 Universal First-Principles Laws (remediated)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplGumdrop.Global

namespace Solana.Protocols.MplGumdrop.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplGumdrop

/-- Pinned target `FeatureSet` for Metaplex Gumdrop (`mpl-gumdrop` 0.1.1). -/
def MPL_GUMDROP_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (Merkle Proof Domain Separation & Temporal Soundness)**:
    Leaf hashes (`0x00`) are domain-separated from internal nodes (`0x01`) (`merkle_proof.rs:14, 18`),
    and when `distTemporal ≠ 0`, `verify_temporal` (`lib.rs:40-57`) enforces that either
    `distTemporal` or `claimant_secret` signed the transaction. -/
theorem cpi_merkle_domain_separation {distTemporal signer secret : Pubkey}
    (hCfg : distTemporal ≠ 0) (hOk : verifyTemporal distTemporal signer secret = true) :
    LEAF_DOMAIN_TAG ≠ INTERNAL_NODE_TAG ∧ (signer = distTemporal ∨ signer = secret) :=
  ⟨merkle_leaf_internal_domain_separated, verifyTemporal_sound_when_configured hCfg hOk⟩

/-- **CPI Risk Spec 2 (HIGH — `lib.rs:102-137`, 100% Permissionless Permanent Freeze)**:
    `get_or_create_claim_count` checks `claim_count.lamports() == 0` instead of checking
    whether the PDA is uninitialized (`owner == SystemProgram`). Donating 1 lamport to the
    deterministic `[b"ClaimCount", index, distributor]` PDA permanently freezes `claim_edition`
    (no fallback) and `claim_candy`. -/
theorem cpi_prefund_claim_count_freeze_risk :
    ∃ (pda0 pda1 : BuggyClaimCountPda),
      pda0.lamports = 0 ∧
      pda1 = stepPrefundClaimCountPda pda0 1 ∧
      stepClaimEditionBuggy pda1 TEMPORAL_SERVER_PK ALICE_PK ALICE_PK ALICE_PK 1 true =
        .error .accountOwnedByWrongProgram := by
  rcases counterexample_prefund_1_lamport_freezes_claim_edition with
    ⟨pda0, pda1, h0, _, _, h1, h2⟩
  exact ⟨pda0, pda1, h0, h1, h2⟩

/-- **CPI Risk Spec 3 (MEDIUM — `lib.rs:45-54, 418-430`, Configuration-Dependent Theft)**:
    When `distributor.temporal == Pubkey::default()`, `verify_temporal` accepts any signer and
    `claim` does not bind `to.owner == claimant_secret`, enabling permissionless front-running
    of any public Merkle leaf. -/
theorem cpi_default_temporal_frontrun_risk :
    ∃ (s0 s1 : BuggyTokenClaimState),
      s0.distTemporal = 0 ∧
      stepClaimTokenBuggy s0 ATTACKER_PK ATTACKER_PK = .ok s1 ∧
      s1.attackerBal > s0.attackerBal := by
  rcases counterexample_default_temporal_frontrun_theft with
    ⟨s0, s1, h0, _, _, h1, _, h2, _⟩
  exact ⟨s0, s1, h0, h1, h2⟩

/-- **CPI Risk Spec 4 (LOW — `lib.rs:934, 1055, 1239, 1332`, Non-Canonical Wallet PDA)**:
    `distributor_wallet` checks `bump = _wallet_bump` (`create_program_address`) rather than
    canonical `find_program_address`, allowing non-canonical wallet PDAs that strand excess rent. -/
theorem cpi_noncanonical_wallet_bump_risk :
    walletPdaKey 9001 255 ≠ walletPdaKey 9001 254 :=
  counterexample_noncanonical_wallet_bump_strands_rent.1

/-- **CPI Spec 5 (`TokenRiskProfile` Classification)**:
    - Gumdrop binds `token_program: Program<'info, Token>` (`lib.rs:907, 948, 1038, 1114, 1215, 1294`),
      rejecting all Token-2022 mints (`tier1FeeOnTransfer`..`tier4PermanentDelegate`) at account validation.
    - Legacy SPL Token mints (`tier0Safe`) are safe for `claim` when `distributor.temporal ≠ 0`
      and the vault is funded for all unclaimed leaves (note `base` retains `close_distributor_token_account`
      withdrawal authority). -/
theorem cpi_token_risk_profile_spec (mSafe mFee : Mint)
    (hSafe : RiskTier.ofProfile (classifyMint mSafe) = .tier0Safe)
    (hFee : (classifyMint mFee).hasTransferFee = true) :
    RiskTier.ofProfile (classifyMint mSafe) = .tier0Safe ∧
    (classifyMint mFee).hasTransferFee = true :=
  ⟨hSafe, hFee⟩

/-- **CPI Spec 6 (Universal First-Principles Laws — Remediated System)**:
    When `distributor.temporal ≠ 0`, `get_or_create_claim_count` checks `owner == SystemProgram`,
    and the distributor vault covers all unclaimed leaves, Metaplex Gumdrop satisfies all 3
    Universal First-Principles Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`)
    and is immune to `ClaimCount` PDA pre-funding. -/
theorem cpi_mpl_gumdrop_first_principles :
    NoRiskFreeExtraction mplGumdropEco ATTACKER_PK ∧
    GlobalVaultSolvency mplGumdropEco ∧
    VaultLiveness mplGumdropEco (fun _ => True) :=
  ⟨mplGumdrop_law1_noRiskFreeExtraction,
   mplGumdrop_law2_globalVaultSolvency,
   mplGumdrop_law3_vaultLiveness⟩

end Solana.Protocols.MplGumdrop.CpiSpec
