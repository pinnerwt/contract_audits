/-
  Solana/Protocols/MplInscription/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Metaplex Inscription v0.1.0 (`1NSCRfGeyo7wPUazGbaPBUsTM49e1k2aXewHGARfzSo`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_set_mint_excess_lamport_sweep_risk` — LOW counterexample (`processor/set_mint.rs:79-88`)
    3. `cpi_add_authority_missing_discriminator_risk` — INFO counterexample
       (`processor/add_authority.rs:21-28`, `processor/remove_authority.rs:17-24`)
    4. `cpi_shard_rank_uniqueness` — global rank injectivity across all 32 shards
    5. `cpi_immutability_permanence` — empty `update_authorities` permanently freezes inscription
    6. `cpi_token_risk_spec` — Token-2022 risk classification (`initialize_from_mint` & `set_mint`
       accept both SPL Token and Token-2022 mints via `SPL_TOKEN_PROGRAM_IDS` without custodying tokens)
    7. `cpi_inscription_first_principles` — all 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplInscription.Global

namespace Solana.Protocols.MplInscription.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplInscription

/-- Pinned target `FeatureSet` for Metaplex Inscription v0.1.0. -/
def INSCRIPTION_CPI_FEATURES : FeatureSet := INSCRIPTION_FEATURES

/-- **CPI Risk Spec 1 (LOW — `processor/set_mint.rs:79-88`)**:
    `set_mint` is permissionless and unconditionally calls `resize_or_reallocate_account_raw`.
    CPI callers MUST NOT store excess SOL above rent-exempt minimum on any
    `MintInscriptionMetadataAccount` PDA, as any unprivileged `payer` can sweep the excess. -/
theorem cpi_set_mint_excess_lamport_sweep_risk :
    let attacker : Pubkey := 999
    let victimAuth : Pubkey := 100
    let mintKey : Pubkey := 555
    let serializedLen : Nat := 120
    let excessLamports : Nat := 1000000000
    let md : InscriptionMeta := {
      key := .mintInscriptionMetadata, inscriptionAccount := mintInscPda mintKey,
      rank := 0, updateAuthorities := [victimAuth], associatedTags := [],
      mint := some mintKey, dataLen := serializedLen,
      lamports := rentMin serializedLen + excessLamports
    }
    attacker ∉ md.updateAuthorities ∧
    ∃ md', stepSetMintRaw true 0 mintKey md serializedLen = .ok (excessLamports, md') ∧
      excessLamports > 0 :=
  counterexample_set_mint_excess_lamport_sweep

/-- **CPI Risk Spec 2 (INFO — `processor/add_authority.rs:21-28`, `remove_authority.rs:17-24`)**:
    `add_authority` and `remove_authority` omit both `Key` discriminator and PDA derivation
    checks on `inscription_metadata_account`, accepting a raw `inscription_account` containing
    matching Borsh bytes (self-contained; cannot affect other accounts). -/
theorem cpi_add_authority_missing_discriminator_risk :
    let attacker : Pubkey := 999; let extra : Pubkey := 1000
    AcctKey.rawInscriptionData ≠ AcctKey.inscriptionMetadata ∧
    AcctKey.rawInscriptionData ≠ AcctKey.mintInscriptionMetadata ∧
    stepAddAuthorityRaw INSCRIPTION_ID .rawInscriptionData [attacker] attacker extra true
      = .ok [attacker, extra] :=
  counterexample_add_authority_accepts_raw_inscription_account

/-- **CPI Guarantee 3 (`initialize.rs:105-115`, `create_shard.rs:27`)**:
    Global rank injectivity across all 32 shards (`count * 32 + shard_number`). -/
theorem cpi_shard_rank_uniqueness (s1 s2 c1 c2 : Nat)
    (hs1 : s1 < SHARD_COUNT) (hs2 : s2 < SHARD_COUNT)
    (hEq : c1 * SHARD_COUNT + s1 = c2 * SHARD_COUNT + s2) :
    c1 = c2 ∧ s1 = s2 :=
  shard_rank_injective s1 s2 c1 c2 hs1 hs2 hEq

/-- **CPI Guarantee 4 (Immutability Permanence)**:
    Once all `update_authorities` are removed (`updateAuths = []`), no instruction in
    `mpl-inscription` can mutate data, alter authorities, alter associated tags, or close
    the inscription. -/
theorem cpi_immutability_permanence (s s' : InscriptionState) (a : InscriptionAction)
    (hOpen : s.inscOpen = true) (hImm : s.updateAuths = [])
    (hStep : stepInscription s a = .ok s') :
    s'.inscOpen = true ∧ s'.updateAuths = [] ∧ s'.inscDataLen = s.inscDataLen ∧
    s'.associatedTags = s.associatedTags :=
  immutability_is_permanent s s' a hOpen hImm hStep

/-- **CPI Spec 5 (`TokenRiskProfile`)**:
    `mpl-inscription` never custodies or transfers SPL tokens (it only reads `mint_account`
    owner membership in `SPL_TOKEN_PROGRAM_IDS` during `initialize_from_mint` and `set_mint`).
    Classic SPL Token mints without a freeze authority are classified `tier0Safe`. -/
theorem cpi_token_risk_spec (mint : Mint) (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 6 (All 3 Universal First-Principles Laws)**:
    `mpl-inscription` satisfies `NoRiskFreeExtraction`, `GlobalVaultSolvency`, and
    `VaultLiveness` across all reachable states. -/
theorem cpi_inscription_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction (inscEco attacker) attacker ∧
    GlobalVaultSolvency (inscEco attacker) ∧
    VaultLiveness (inscEco attacker) (fun _ => True) :=
  ⟨inscription_law1_no_risk_free_extraction attacker,
   inscription_law2_global_vault_solvency attacker,
   inscription_law3_vault_liveness attacker⟩

end Solana.Protocols.MplInscription.CpiSpec
