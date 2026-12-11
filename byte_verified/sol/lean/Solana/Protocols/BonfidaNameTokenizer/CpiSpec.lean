/-
  Solana/Protocols/BonfidaNameTokenizer/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Bonfida SNS Name Tokenizer v3.0.1 (`nftD3vbNkNqfj2Sd3HZwbpw4BxxKWr4AjGb9X38JeZk`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_token2022_escrow_freeze_risk` — MEDIUM counterexample
       (`src/processor/withdraw_tokens.rs:76, 82-83, 119-145`)
    3. `cpi_unverify_retokenization_dos_risk` — LOW counterexample
       (`src/processor/create_nft.rs:310-324` + `src/processor/unverify_nft.rs:122-133`)
    4. `cpi_redeem_nft_postcondition_and_frame` — Hoare postcondition + frame on unrelated balances
    5. `cpi_token_risk_classification` — Classic SPL Token vs Token-2022 risk tier classification
    6. `cpi_tokenizer_first_principles` — All 3 Universal First-Principles Laws for core custody
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.BonfidaNameTokenizer.Global

namespace Solana.Protocols.BonfidaNameTokenizer.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.BonfidaNameTokenizer

/-- Pinned target `FeatureSet` for Bonfida SNS Name Tokenizer v3.0.1. -/
def TOKENIZER_CPI_FEATURES : FeatureSet := TOKENIZER_FEATURES

/-- **CPI Risk Spec 1 (MEDIUM — `withdraw_tokens.rs:76, 82-83, 119-145`)**:
    `withdraw_tokens` hardcodes `spl_token::ID` for `spl_token_program`, `token_source`,
    and `token_destination`. Any Token-2022 tokens sent to a tokenized `.sol` domain
    (resolved to `NFT_RECORD_PDA`) are permanently frozen (Law III violation). -/
theorem cpi_token2022_escrow_freeze_risk :
    aliceTokenizedWithT22.escrowT22Bal = 500 ∧
    stepWithdrawTokens aliceTokenizedWithT22 1 TOKEN_2022_ID = .error ERR_WRONG_PROGRAM ∧
    (∀ s', stepWithdrawTokens aliceTokenizedWithT22 1 SPL_TOKEN_ID = .ok s' →
      s'.escrowT22Bal = 500 ∧ s'.userT22Bal 1 = 0) :=
  counterexample_token2022_escrow_permanently_frozen

/-- **CPI Risk Spec 2 (LOW — `create_nft.rs:310-324` + `unverify_nft.rs:122-133`)**:
    If `METADATA_SIGNER` unverifies a domain NFT via `unverify_nft` and the owner redeems it,
    subsequent `create_nft` unconditionally invokes `UnverifyCollectionCpi` on the already-
    unverified metadata and reverts with `ERR_COLLECTION_UNVERIF`. -/
theorem cpi_unverify_retokenization_dos_risk :
    ∃ s1 s2,
      stepUnverifyNft aliceTokenizedWithT22 METADATA_SIGNER = .ok s1 ∧
      stepRedeemNft s1 1 = .ok s2 ∧
      stepCreateNft s2 1 1 METADATA_SIGNER = .error ERR_COLLECTION_UNVERIF :=
  counterexample_unverify_blocks_retokenization

/-- **CPI Hoare Spec 3 (`redeem_nft` Postcondition & Frame Condition)**:
    A succeeding `redeem_nft` CPI burns the 1 NFT (`mintSupply = 0`), transfers `.sol`
    domain custody from `NFT_RECORD_PDA` to `nftOwner`, marks `NftRecord` as `inactive`,
    and leaves all escrowed and user token/SOL balances completely untouched. -/
theorem cpi_redeem_nft_postcondition_and_frame (s s' : TokenizerState) (nftOwner : Pubkey)
    (hOk : stepRedeemNft s nftOwner = .ok s') :
    s'.domainOwner = nftOwner ∧
    s'.mintSupply = 0 ∧
    s'.recordTag = .inactive ∧
    s'.nftHolder = none ∧
    s'.escrowSplBal = s.escrowSplBal ∧
    s'.recordLamports = s.recordLamports ∧
    s'.userSplBal = s.userSplBal ∧
    s'.userSolBal = s.userSolBal := by
  simp only [stepRedeemNft] at hOk
  have ⟨_, h1⟩ := ite_err_eq_ok hOk
  have ⟨_, h2⟩ := ite_err_eq_ok h1
  have ⟨_, h3⟩ := ite_err_eq_ok h2
  have ⟨_, h4⟩ := ite_err_eq_ok h3
  have ⟨_, h5⟩ := ite_err_eq_ok h4
  cases h5
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`TokenRiskProfile` Classification)**:
    Bonfida Name Tokenizer mints are classic SPL Token (`spl_token::ID`) with
    `freezeAuthority = Some(CENTRAL_STATE_PDA)` (`create_mint.rs:114-120`), placing them
    in `tier2FreezeOrNonTransferable` (zero transfer fee / hook / permanent delegate).
    Meanwhile, `withdraw_tokens` strictly rejects all Token-2022 mints (any Token-2022
    risk tier sent to `NFT_RECORD_PDA` is AT RISK of permanent freeze). -/
theorem cpi_token_risk_classification (mint : Mint)
    (hClassic : mint.programKind = .splToken)
    (hFreeze : mint.freezeAuthority = some CENTRAL_STATE_PDA) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    RiskTier.ofProfile (classifyMint mint) = .tier2FreezeOrNonTransferable := by
  simp [classifyMint, hClassic, hFreeze, RiskTier.ofProfile]

/-- **CPI Ecosystem Spec 5 (All 3 Universal First-Principles Laws)**:
    The core `.sol` domain custody + classic SPL Token / SOL escrow satisfies
    `NoRiskFreeExtraction`, `GlobalVaultSolvency`, and `VaultLiveness`. -/
theorem cpi_tokenizer_first_principles (attacker : Pubkey)
    (hAttNe : attacker ≠ NFT_RECORD_PDA) :
    NoRiskFreeExtraction tokenizerEco attacker ∧
    GlobalVaultSolvency tokenizerEco ∧
    VaultLiveness tokenizerEco (fun _ => True) :=
  ⟨tokenizer_law1_no_risk_free_extraction attacker hAttNe,
   tokenizer_law2_global_vault_solvency,
   tokenizer_law3_vault_liveness⟩

end Solana.Protocols.BonfidaNameTokenizer.CpiSpec
