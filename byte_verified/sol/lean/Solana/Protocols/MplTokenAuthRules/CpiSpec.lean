/-
  Solana/Protocols/MplTokenAuthRules/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program (e.g., Metaplex Token
  Metadata pNFTs) integrating with Metaplex Token Auth Rules v1.5.1
  (`auth9SigNpDKz4sJJ1DfCTuZrZNSAgh9sFD3rboVmgg`):
    1. Feature-gate pinning (`FeatureSet.v2`, `overflow-checks = true`)
    2. `cpi_v1_pubkey_list_match_multifield_risk` — HIGH counterexample
       (`state/rules.rs:346-369`)
    3. `cpi_merkle_leaf_domain_separation_risk` — HIGH counterexample
       (`utils.rs:129-144`, `state/rules.rs:402, 589`, `pubkey_tree_match.rs:105`)
    4. `cpi_not_program_owned_wallet_freeze_risk` — MEDIUM counterexample
       (`state/rules.rs:468-478`, `program_owned.rs:90-100`, `not.rs:64-68`)
    5. `cpi_validate_missing_pda_derivation_risk` — MEDIUM caller CPI precondition
       (`processor/validate.rs:53-65`, `processor/write_to_buffer.rs:42-101`)
    6. `cpi_token_risk_spec` — Token-2022 risk classification
    7. `cpi_auth_rules_first_principles` — all 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MplTokenAuthRules.Global

namespace Solana.Protocols.MplTokenAuthRules.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.MplTokenAuthRules

/-- Pinned target `FeatureSet` for Metaplex Token Auth Rules v1.5.1. -/
def AUTH_RULES_CPI_FEATURES : FeatureSet := AUTH_RULES_FEATURES

/-- **CPI Risk Spec 1 (HIGH — `state/rules.rs:346-369`)**:
    In `RuleSetV1`, `Rule::PubkeyListMatch` with `|`-delimited multi-field syntax
    erroneously dispatches to `Rule::ProgramOwnedList`, simultaneously:
      (A) freezing allowlisted normal wallets (`DataIsEmpty`),
      (B) allowing blocked non-zero accounts to bypass `Not(PubkeyListMatch)`, and
      (C) allowing arbitrary accounts owned by a listed pubkey to spoof `PubkeyListMatch`. -/
theorem cpi_v1_pubkey_list_match_multifield_risk :
    let walletA : Pubkey := 10
    let badAcct : Pubkey := 20
    let spoofAcct : Pubkey := 30
    let progA : Pubkey := 77
    let otherProg : Pubkey := 99
    let accts : AcctMap := fun k =>
      if k = walletA then some ⟨SYSTEM_PROGRAM_ID, true, false⟩
      else if k = badAcct then some ⟨otherProg, false, true⟩
      else if k = spoofAcct then some ⟨progA, false, true⟩
      else none
    let pFreeze : Payload := fun f =>
      if f = "Source" || f = "Destination" then some (.pubkey walletA) else none
    let pBypass : Payload := fun f =>
      if f = "Source" || f = "Destination" then some (.pubkey badAcct) else none
    let pSpoof : Payload := fun f =>
      if f = "Source" || f = "Destination" then some (.pubkey spoofAcct) else none
    evalRuleV1 accts pFreeze (.pubkeyListMatch [walletA] ["Source", "Destination"])
      = .error ERR_DATA_IS_EMPTY ∧
    evalRuleV1 accts pBypass (.not (.pubkeyListMatch [badAcct] ["Source", "Destination"]))
      = .success ERR_RULE_FAILED ∧
    evalRuleV1 accts pSpoof (.pubkeyListMatch [progA] ["Source", "Destination"])
      = .success ERR_RULE_FAILED :=
  counterexample_pubkey_list_match_multifield_bypass_and_freeze

/-- **CPI Risk Spec 2 (HIGH — `utils.rs:129-144`, `state/rules.rs:402`,
    `state/v2/constraint/pubkey_tree_match.rs:105`)**:
    `compute_merkle_root` omits leaf domain separation (`computed_hash = leaf.to_bytes()`).
    Both `RuleSetV1` and `RuleSetV2` `PubkeyTreeMatch` accept `leaf = root` with an empty
    proof `[]` and any internal node `H` with the upper proof suffix. -/
theorem cpi_merkle_leaf_domain_separation_risk :
    let h12 : Nat := hashNode 10 20
    let root : Nat := hashNode h12 30
    let accts : AcctMap := fun _ => none
    let pEmpty : Payload := fun f =>
      if f = "Dest" then some (.pubkey root) else if f = "Proof" then some (.proof []) else none
    let pInternal : Payload := fun f =>
      if f = "Dest" then some (.pubkey h12) else if f = "Proof" then some (.proof [30]) else none
    root ≠ 10 ∧ root ≠ 20 ∧ root ≠ 30 ∧ h12 ≠ 10 ∧ h12 ≠ 20 ∧ h12 ≠ 30 ∧
    evalRuleV1 accts pEmpty (.pubkeyTreeMatch root "Dest" "Proof") = .success ERR_RULE_FAILED ∧
    evalRuleV1 accts pInternal (.pubkeyTreeMatch root "Dest" "Proof") = .success ERR_RULE_FAILED :=
  counterexample_merkle_root_empty_proof_and_internal_node_forgery

/-- **CPI Risk Spec 3 (MEDIUM — `state/rules.rs:468-478`,
    `state/v2/constraint/program_owned.rs:90-100`, `not.rs:64-68`)**:
    `ProgramOwned*` returns `RuleResult::Error` on empty/zeroed accounts, which `Not`
    propagates unchanged—freezing normal user wallets under `Not(ProgramOwned*)` blocklists. -/
theorem cpi_not_program_owned_wallet_freeze_risk :
    let normalWallet : Pubkey := 42
    let blockedProg : Pubkey := 666
    let accts : AcctMap := fun k =>
      if k = normalWallet then some ⟨SYSTEM_PROGRAM_ID, true, false⟩ else none
    let payload : Payload := fun f =>
      if f = "Dest" then some (.pubkey normalWallet) else none
    evalRuleV1 accts payload (.not (.programOwned blockedProg "Dest"))
      = .error ERR_RULE_FAILED :=
  counterexample_not_program_owned_freezes_wallets

/-- **CPI Risk Spec 4 (MEDIUM Caller Precondition — `processor/validate.rs:53-65`,
    `processor/write_to_buffer.rs:42-101`)**:
    `validate_v1` checks only `rule_set_pda.owner == crate::ID` without PDA derivation or
    `Key::RuleSet` verification. Any CPI caller MUST pin `rule_set_pda.key` (e.g., from
    on-chain metadata `programmable_config`) and pin `rule_set_revision` rather than accepting
    attacker-supplied accounts or historical revisions. -/
theorem cpi_validate_missing_pda_derivation_risk :
    let attackerBuffer : AuthAcct := ⟨AUTH_RULES_ID, true, .pass⟩
    attackerBuffer.isBuffer = true ∧
    validateUnpinnedBuggy attackerBuffer (fun _ => none) (fun _ => none) = .ok () :=
  counterexample_buffer_pda_spoofs_rule_set_without_pda_check

/-- **CPI Spec 5 (`TokenRiskProfile`)**:
    `mpl-token-auth-rules` is a pure authorization oracle and holds no SPL token vaults
    directly; token-extension safety is enforced by the CPI caller (e.g. `mpl-token-metadata`).
    Classic SPL Token mints without a freeze authority are classified `tier0Safe`. -/
theorem cpi_token_risk_spec (mint : Mint) (hClassic : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (mint.freezeAuthority = none → RiskTier.ofProfile (classifyMint mint) = .tier0Safe) := by
  simp [classifyMint, hClassic, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 6 (All 3 Universal First-Principles Laws)**:
    The remediated `mpl-token-auth-rules` core satisfies `NoRiskFreeExtraction`,
    `GlobalVaultSolvency`, and `VaultLiveness` (whenever `policyAllowsExit = true`). -/
theorem cpi_auth_rules_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction authRulesEco attacker ∧
    GlobalVaultSolvency authRulesEco ∧
    VaultLiveness authRulesEco (fun s => s.policyAllowsExit = true) :=
  ⟨auth_rules_law1_no_risk_free_extraction attacker,
   auth_rules_law2_global_vault_solvency,
   auth_rules_law3_vault_liveness⟩

end Solana.Protocols.MplTokenAuthRules.CpiSpec
