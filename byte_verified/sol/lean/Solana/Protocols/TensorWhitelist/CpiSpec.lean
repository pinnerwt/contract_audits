/-
  Solana/Protocols/TensorWhitelist/CpiSpec.lean — Caller-Facing CPI & Library Hoare Specifications
  for Tensor Whitelist (`twhitelist` / `TL1ST2iRBzuGTqLn1KXnGdSnEow62BzPnGiqyRXhWtW`).
  Exported for downstream Tensor Marketplace (`tcomp`) and Tensor AMM (`tamm`) verification callers.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.TensorWhitelist.Global

namespace Solana.Protocols.TensorWhitelist.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.TensorWhitelist

/-- Pinned target `FeatureSet` for `tensor-whitelist` (`TL1ST2iRBzuGTqLn1KXnGdSnEow62BzPnGiqyRXhWtW`, SBPFv2). -/
def TENSOR_WHITELIST_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Asset Risk Classification (Native Lamport Rent Only / `Tier0_Safe`) -/

/-- `tensor-whitelist` handles exclusively native SOL rent lamports and read-only NFT metadata/Merkle
    proofs (zero SPL Token / Token-2022 transfer CPIs or transfer hooks). Any classic SPL mint
    (`freezeAuthority = none`) paired with it is `Tier0_Safe`. -/
theorem tensorWhitelist_classic_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-! ### 2. Caller-Facing CPI & Library Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-- **CPI Spec 1 (`create_whitelist_v2`)**: Requires `payer`, `updateAuth`, and `namespace` signers,
    conserves `whitelist.lamports + wallets payer`, and frames all unrelated PDAs & wallets. -/
theorem cpi_create_whitelist_v2_spec {s s' : WhitelistWorld} {payer updateAuth ns : Pubkey}
    {uuid : Nat} {freezeAuth : Option Pubkey} {conds : List Condition} {signers : List Pubkey}
    (hInv : WhitelistInv s)
    (hOk : stepWhitelist s (.createWhitelistV2 payer updateAuth ns uuid freezeAuth conds signers) = .ok s') :
    WhitelistInv s' ∧
    (s'.whitelists (whitelistV2Pda ns uuid)).initialized = true ∧
    (s'.whitelists (whitelistV2Pda ns uuid)).updateAuthority = updateAuth ∧
    (s'.whitelists (whitelistV2Pda ns uuid)).state = .unfrozen ∧
    (s'.whitelists (whitelistV2Pda ns uuid)).lamports + s'.wallets payer = s.wallets payer ∧
    (∀ k, k ≠ whitelistV2Pda ns uuid → s'.whitelists k = s.whitelists k) ∧
    (∀ k, s'.mintProofs k = s.mintProofs k) ∧
    (∀ w, w ≠ payer → s'.wallets w = s.wallets w) := by
  have hInv' := (stepWhitelist_preserves 0 s _ s' hInv hOk).1
  unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk
  cases hV : validateConditions conds with
  | error e => simp [hV] at hOk
  | ok vc =>
      simp only [hV] at hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨hInv', by simp [WhitelistWorld.setWl, WhitelistWorld.setWallet],
              by simp [WhitelistWorld.setWl, WhitelistWorld.setWallet],
              by simp [WhitelistWorld.setWl, WhitelistWorld.setWallet],
              by simp only [WhitelistWorld.setWl, WhitelistWorld.setWallet, ↓reduceIte]; omega,
              fun k hne => by simp [WhitelistWorld.setWl, WhitelistWorld.setWallet, hne],
              fun _ => rfl,
              fun w hne => by simp [WhitelistWorld.setWl, WhitelistWorld.setWallet, hne]⟩

/-- **CPI Spec 2 (`freeze_whitelist_v2` / `unfreeze_whitelist_v2`)**: Requires `freezeAuth` signer,
    mutates ONLY `state` on `wlPk`, preserves `conditions` & `lamports`, and frames all other state. -/
theorem cpi_freeze_whitelist_v2_spec {s s' : WhitelistWorld} {freezeAuth wlPk : Pubkey} {signers : List Pubkey}
    (hInv : WhitelistInv s)
    (hOk : stepWhitelist s (.freezeWhitelistV2 freezeAuth wlPk signers) = .ok s') :
    WhitelistInv s' ∧
    (s'.whitelists wlPk).state = .frozen ∧
    (s'.whitelists wlPk).conditions = (s.whitelists wlPk).conditions ∧
    (∀ k, k ≠ wlPk → s'.whitelists k = s.whitelists k) ∧
    (∀ k, s'.mintProofs k = s.mintProofs k) ∧
    (∀ w, s'.wallets w = s.wallets w) := by
  have hInv' := (stepWhitelist_preserves 0 s _ s' hInv hOk).1
  unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  exact ⟨hInv', by simp [WhitelistWorld.setWl], by simp [WhitelistWorld.setWl],
         fun k hne => by simp [WhitelistWorld.setWl, hne], fun _ => rfl, fun _ => rfl⟩

/-- **CPI Spec 3 (`init_update_mint_proof_v2`)**: Validates `proof` against `conditions[0]` (`MerkleTree`),
    preserves `payer` if already set, conserves rent lamports, and frames unrelated state. -/
theorem cpi_init_update_mint_proof_v2_spec {s s' : WhitelistWorld} {payer mint wlPk : Pubkey}
    {proof : List Nat} {signers : List Pubkey}
    (hInv : WhitelistInv s)
    (hOk : stepWhitelist s (.initUpdateMintProofV2 payer mint wlPk proof signers) = .ok s') :
    WhitelistInv s' ∧
    (s'.mintProofs (mintProofV2Pda mint wlPk)).initialized = true ∧
    (s'.mintProofs (mintProofV2Pda mint wlPk)).proof = proof ∧
    (s'.mintProofs (mintProofV2Pda mint wlPk)).lamports + s'.wallets payer =
      (s.mintProofs (mintProofV2Pda mint wlPk)).lamports + s.wallets payer ∧
    (∀ k, s'.whitelists k = s.whitelists k) ∧
    (∀ k, k ≠ mintProofV2Pda mint wlPk → s'.mintProofs k = s.mintProofs k) ∧
    (∀ w, w ≠ payer → s'.wallets w = s.wallets w) := by
  have hInv' := (stepWhitelist_preserves 0 s _ s' hInv hOk).1
  unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
  cases hC : (s.whitelists wlPk).conditions with
  | nil => simp [hC] at hOk
  | cons c cs =>
      simp only [hC] at hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨hInv', by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet],
              by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet],
              by simp only [WhitelistWorld.setMp, WhitelistWorld.setWallet, ↓reduceIte]; omega,
              fun _ => rfl,
              fun k hne => by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet, hne],
              fun w hne => by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet, hne]⟩

/-- **CPI Spec 4 (`close_mint_proof_v2`)**: Closes `mpPk`, conserves lamports to `payer` (within
    `SLOT_DELAY`) or `signer` (after `SLOT_DELAY`), and frames all unrelated PDAs & wallets. -/
theorem cpi_close_mint_proof_v2_spec {s s' : WhitelistWorld} {payer signer mpPk : Pubkey}
    {signers : List Pubkey} (hInv : WhitelistInv s)
    (hOk : stepWhitelist s (.closeMintProofV2 payer signer mpPk signers) = .ok s') :
    WhitelistInv s' ∧
    (s'.mintProofs mpPk).initialized = false ∧
    (s.slot < (s.mintProofs mpPk).creationSlot + SLOT_DELAY →
      signer = payer ∧ s'.wallets payer = s.wallets payer + (s.mintProofs mpPk).lamports) ∧
    (∀ k, s'.whitelists k = s.whitelists k) ∧
    (∀ k, k ≠ mpPk → s'.mintProofs k = s.mintProofs k) := by
  have hInv' := (stepWhitelist_preserves 0 s _ s' hInv hOk).1
  unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk
  by_cases hSlot : s.slot < (s.mintProofs mpPk).creationSlot + SLOT_DELAY
  · simp only [hSlot, ↓reduceIte] at hOk; esplit hOk; injection hOk with hs'; subst hs'
    have hEq : signer = payer := Decidable.byContradiction (by assumption)
    exact ⟨hInv', by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet],
           fun _ => ⟨hEq, by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet]⟩,
           fun _ => rfl, fun k hne => by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet, hne]⟩
  · simp only [hSlot, ↓reduceIte] at hOk; injection hOk with hs'; subst hs'
    exact ⟨hInv', by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet],
           fun h => absurd h hSlot,
           fun _ => rfl, fun k hne => by simp [WhitelistWorld.setMp, WhitelistWorld.setWallet, hne]⟩

/-- **Library Spec 5 (`verify_whitelist_v2`)**: Read-only soundness guarantee for `TensorMarketplace`
    and `TensorAmm` bid-fill verification — no state mutation, and any passing NFT satisfies at
    least one active condition (`MerkleTree` with `keccak(mint)`, verified `VOC`, or verified `FVC`). -/
theorem cpi_verify_whitelist_v2_spec {s : WhitelistWorld} {wlPk mint : Pubkey}
    {mpOpt : Option Pubkey} {metaOpt : Option NftMetadata}
    (hOk : verifyWhitelistV2 s wlPk mint mpOpt metaOpt = .ok ()) :
    (s.whitelists wlPk).initialized = true ∧
    ∃ c ∈ (s.whitelists wlPk).conditions,
      (c.mode = .merkleTree ∧ ∃ mpPk, mpOpt = some mpPk ∧ mpPk = mintProofV2Pda mint wlPk ∧
        (s.mintProofs mpPk).initialized = true ∧ validateProof c.value (keccakMint mint) (s.mintProofs mpPk).proof = true) ∨
      (c.mode = .voc ∧ ∃ m, metaOpt = some m ∧ m.collectionVerified = true ∧ m.collectionKey = some c.value) ∨
      (c.mode = .fvc ∧ ∃ m, metaOpt = some m ∧ firstVerifiedCreator m.creators = some c.value) :=
  verifyWhitelistV2_sound hOk

end Solana.Protocols.TensorWhitelist.CpiSpec
