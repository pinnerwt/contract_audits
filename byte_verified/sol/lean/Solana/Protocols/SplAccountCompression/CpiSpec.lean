/-
  Solana/Protocols/SplAccountCompression/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for SPL Account Compression (`spl-account-compression` v0.3.3,
  `cmtDvXumGCrqC1Age74AVPhSRVXJMd8PJS91L8KbNCK`, Anchor 0.29.0).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplAccountCompression.Global

namespace Solana.Protocols.SplAccountCompression.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples Solana.Protocols.SplAccountCompression

/-- Pinned target `FeatureSet` for `spl-account-compression` v0.3.3 (SBPFv2). -/
def SPL_AC_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`Solana.Protocols.TokenRisk`) -/

/-- `spl-account-compression` is a pure Merkle-tree state program: it holds no SPL Token /
    Token-2022 accounts and only performs a read-only CPI to `spl-noop`. All `RiskTier`
    mints are unaffected by SPL Account Compression directly; callers (e.g., Bubblegum)
    are responsible for any token-layer risk. -/
theorem splAc_tier0_safe (m : Mint) (hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-- **CPI Spec 1 (`append`)**:
    Requires `owner = SPL_AC_PROGRAM_ID`, `authority` signer match, `noop = SPL_NOOP_PROGRAM_ID`,
    non-empty `leaf`, and non-full tree. Increments `sequenceNumber` & `rightmostIndex` by 1,
    sets `currentRoot = newRoot`, and frames all unrelated trees `k ≠ treePk` and all wallets. -/
theorem cpi_append_spec {s s' : AcWorld} {treePk authority noopProg : Pubkey}
    {authSigned : Bool} {leaf newRoot : Node}
    (hOk : stepAppend s treePk authority noopProg authSigned leaf newRoot = .ok s') :
    authSigned = true ∧
    (s.trees treePk).authority = authority ∧
    noopProg = SPL_NOOP_PROGRAM_ID ∧
    leaf ≠ EMPTY_NODE ∧
    (s'.trees treePk).sequenceNumber = (s.trees treePk).sequenceNumber + 1 ∧
    (s'.trees treePk).rightmostIndex = (s.trees treePk).rightmostIndex + 1 ∧
    (s'.trees treePk).currentRoot = newRoot ∧
    (∀ k, k ≠ treePk → s'.trees k = s.trees k) ∧
    (∀ w, s'.wallets w = s.wallets w) := by
  unfold stepAppend at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨by simp_all, by simp_all, by simp_all, by assumption,
          by simp [AcWorld.setTree, bumpCounters],
          by simp [AcWorld.setTree, bumpCounters],
          by simp [AcWorld.setTree, bumpCounters],
          fun k hne => by simp [AcWorld.setTree, hne],
          fun _ => rfl⟩

/-- **CPI Spec 2 (`replace_leaf`)**:
    Requires `authority` signer match, `index < 2^maxDepth`, `index ≤ rightmostIndex`, and valid
    proof. Updates `currentRoot = newRoot`, increments `sequenceNumber`, preserves `authority`,
    and frames all unrelated trees & all wallets. -/
theorem cpi_replaceLeaf_spec {s s' : AcWorld} {treePk authority noopProg : Pubkey}
    {authSigned : Bool} {index : Nat} {newRoot : Node} {proofValid : Bool}
    (hOk : stepReplaceLeaf s treePk authority noopProg authSigned index newRoot proofValid = .ok s') :
    authSigned = true ∧
    (s.trees treePk).authority = authority ∧
    index ≤ (s.trees treePk).rightmostIndex ∧
    proofValid = true ∧
    (s'.trees treePk).currentRoot = newRoot ∧
    (s'.trees treePk).authority = authority ∧
    (s'.trees treePk).sequenceNumber = (s.trees treePk).sequenceNumber + 1 ∧
    (∀ k, k ≠ treePk → s'.trees k = s.trees k) ∧
    (∀ w, s'.wallets w = s.wallets w) := by
  unfold stepReplaceLeaf at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨by simp_all, by simp_all, by omega, by simp_all,
          by simp [AcWorld.setTree, bumpCounters],
          by simp_all [AcWorld.setTree, bumpCounters],
          by simp [AcWorld.setTree, bumpCounters],
          fun k hne => by simp [AcWorld.setTree, hne],
          fun _ => rfl⟩

/-- **CPI Spec 3 (`verify_leaf`)**:
    Permissionless & strictly read-only (`s' = s`), proving `index ≤ rightmostIndex` and `proofValid`. -/
theorem cpi_verifyLeaf_readonly_spec {s s' : AcWorld} {treePk : Pubkey}
    {index : Nat} {proofValid : Bool}
    (hOk : stepVerifyLeaf s treePk index proofValid = .ok s') :
    s' = s ∧
    (s.trees treePk).accountType = .concurrentMerkleTree ∧
    index ≤ (s.trees treePk).rightmostIndex ∧
    proofValid = true := by
  unfold stepVerifyLeaf at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  exact ⟨rfl, by simp_all, by omega, by simp_all⟩

/-- **CPI Spec 4 (`transfer_authority`)**:
    Updates only `authority` on `treePk`, framing all other fields of unrelated trees and all wallets. -/
theorem cpi_transferAuthority_spec {s s' : AcWorld} {treePk authority newAuthority : Pubkey}
    {authSigned : Bool}
    (hOk : stepTransferAuthority s treePk authority newAuthority authSigned = .ok s') :
    authSigned = true ∧
    (s.trees treePk).authority = authority ∧
    (s'.trees treePk).authority = newAuthority ∧
    (s'.trees treePk).currentRoot = (s.trees treePk).currentRoot ∧
    (∀ k, k ≠ treePk → s'.trees k = s.trees k) ∧
    (∀ w, s'.wallets w = s.wallets w) := by
  unfold stepTransferAuthority at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨by simp_all, by simp_all,
          by simp [AcWorld.setTree],
          by simp [AcWorld.setTree],
          fun k hne => by simp [AcWorld.setTree, hne],
          fun _ => rfl⟩

/-- **CPI Spec 5 (`close_empty_tree`)**:
    Requires `authority` signer match and `currentRoot = emptyNode maxDepth`. Zeroes `treePk`,
    transfers 100% of `treePk.lamports` to `recipient`, and frames all unrelated trees & wallets. -/
theorem cpi_closeEmptyTree_spec {s s' : AcWorld} {treePk authority recipient : Pubkey}
    {authSigned : Bool}
    (hOk : stepCloseEmptyTree s treePk authority recipient authSigned = .ok s') :
    authSigned = true ∧
    (s.trees treePk).authority = authority ∧
    (s.trees treePk).currentRoot = emptyNode (s.trees treePk).maxDepth ∧
    (s'.trees treePk).accountType = .uninitialized ∧
    (s'.trees treePk).lamports = 0 ∧
    s'.wallets recipient = s.wallets recipient + (s.trees treePk).lamports ∧
    (∀ k, k ≠ treePk → s'.trees k = s.trees k) ∧
    (∀ w, w ≠ recipient → s'.wallets w = s.wallets w) := by
  unfold stepCloseEmptyTree at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨by simp_all, by simp_all, by simp_all,
          by simp [AcWorld.setWallet, AcWorld.setTree],
          by simp [AcWorld.setWallet, AcWorld.setTree],
          by simp [AcWorld.setWallet, AcWorld.setTree],
          fun k hne => by simp [AcWorld.setWallet, AcWorld.setTree, hne],
          fun w hne => by simp [AcWorld.setWallet, AcWorld.setTree, hne]⟩

/-- **CPI Spec 6 (All 3 Universal First-Principles Laws)**:
    Bundles `NoRiskFreeExtraction`, `GlobalVaultSolvency`, and `VaultLiveness` for callers. -/
theorem cpi_splAc_first_principles (attacker : Pubkey) (initPred : AcWorld → Prop)
    (hInit : ∀ s, initPred s → AcInv s) :
    NoRiskFreeExtraction (acEcosystem attacker initPred) attacker ∧
    GlobalVaultSolvency (acEcosystem attacker initPred) ∧
    VaultLiveness (acEcosystem attacker initPred)
      (fun s => ∀ pk, (s.trees pk).accountType = .concurrentMerkleTree →
        (s.trees pk).authority ≠ attacker) :=
  ⟨splAc_noRiskFreeExtraction attacker initPred hInit,
   splAc_globalVaultSolvency attacker initPred hInit,
   splAc_vaultLiveness attacker initPred hInit⟩

end Solana.Protocols.SplAccountCompression.CpiSpec
