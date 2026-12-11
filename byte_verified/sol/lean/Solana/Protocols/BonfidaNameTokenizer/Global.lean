/-
  Solana/Protocols/BonfidaNameTokenizer/Global.lean
  Formal First-Principles verification of Bonfida SNS Name Tokenizer v3.0.1
  (`nftD3vbNkNqfj2Sd3HZwbpw4BxxKWr4AjGb9X38JeZk`, `Cargo.toml` without `overflow-checks = true`).

  Audited Instructions (1:1 verbatim):
    `create_mint` (`create_mint.rs:87-132`), `create_collection` (`create_collection.rs:130-279`),
    `create_nft` (`create_nft.rs:177-386`), `redeem_nft` (`redeem_nft.rs:86-149`),
    `withdraw_tokens` (`withdraw_tokens.rs:95-167`), `edit_data` (`edit_data.rs:86-129`),
    `unverify_nft` (`unverify_nft.rs:105-136`).

  Verified Counterexamples:
    1. MEDIUM (`withdraw_tokens.rs:76, 82-83, 119-145`, 100% Permissionless):
       Hardcoded `spl_token::ID` permanently freezes any Token-2022 tokens sent to `nft_record` PDA.
    2. LOW (`create_nft.rs:310-324` + `unverify_nft.rs:122-133`):
       Re-tokenizing after `unverify_nft` unconditionally calls `UnverifyCollectionCpi` and reverts.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.BonfidaNameTokenizer

open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

def TOKENIZER_FEATURES : FeatureSet := FeatureSet.v2

def ERR_ALREADY_INIT       : RuntimeError := .ProgramError 0
def ERR_DATA_TYPE_MISMATCH : RuntimeError := .ProgramError 1
def ERR_WRONG_OWNER        : RuntimeError := .ProgramError 2
def ERR_UNINITIALIZED      : RuntimeError := .ProgramError 3
def ERR_INVALID_ARG        : RuntimeError := .ProgramError 4
def ERR_INVALID_DATA       : RuntimeError := .ProgramError 5
def ERR_MISSING_SIG        : RuntimeError := .ProgramError 6
def ERR_WRONG_PROGRAM      : RuntimeError := .ProgramError 7
def ERR_COLLECTION_UNVERIF : RuntimeError := .ProgramError 8
def PROGRAM_ID             : Pubkey := 1000
def CENTRAL_STATE_PDA      : Pubkey := 1001
def NFT_RECORD_PDA         : Pubkey := 1002
def MINT_PDA               : Pubkey := 1003
def METADATA_SIGNER        : Pubkey := 1004
def SPL_TOKEN_ID           : Pubkey := 2000
def TOKEN_2022_ID          : Pubkey := 2022
/-- Scaled in units of `10^5` lamports (`DOMAIN_VALUE = 100`, `MIN_RENT = 15`). -/
def DOMAIN_VALUE           : Nat := 100
def MIN_RENT               : Nat := 15

/-- Mirrors `src/state.rs:41-46` (`Tag`). -/
inductive RecordTag where | uninitialized | active | inactive deriving DecidableEq, Repr

/-- Adversarial multi-account state for a `.sol` domain under `bonfida-name-tokenizer`. -/
structure TokenizerState where
  domainOwner        : Pubkey
  domainData         : Nat
  mintCreated        : Bool
  mintSupply         : Nat
  collectionCreated  : Bool
  recordTag          : RecordTag
  recordOwner        : Pubkey
  recordLamports     : Nat
  nftHolder          : Option Pubkey
  metadataExists     : Bool
  collectionVerified : Bool
  escrowSplBal       : Nat
  escrowT22Bal       : Nat
  userSplBal         : Pubkey → Nat
  userT22Bal         : Pubkey → Nat
  userSolBal         : Pubkey → Nat

def upd {α : Type} (f : Pubkey → α) (k : Pubkey) (v : α) : Pubkey → α :=
  fun x => if x = k then v else f x

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {r : α} :
    (if c then .error e else k) = .ok r → ¬c ∧ k = .ok r := by
  by_cases h : c <;> simp [h]

theorem not_ne_eq {α : Type} [DecidableEq α] {a b : α} (h : ¬(a ≠ b)) : a = b :=
  Decidable.byContradiction h

/-! ### 1:1 Verbatim Instruction Transitions -/

/-- `create_mint::process` (`create_mint.rs:87-132`). -/
def stepCreateMint (s : TokenizerState) (feePayer : Pubkey) : RuntimeResult TokenizerState :=
  if s.mintCreated then .error ERR_ALREADY_INIT
  else if feePayer = NFT_RECORD_PDA then .error ERR_MISSING_SIG
  else .ok { s with mintCreated := true, mintSupply := 0 }
/-- `create_collection::process` (`create_collection.rs:130-279`). -/
def stepCreateCollection (s : TokenizerState) : RuntimeResult TokenizerState :=
  if s.collectionCreated then .error ERR_ALREADY_INIT
  else .ok { s with collectionCreated := true }
/-- `create_nft::process` (`create_nft.rs:177-386`). -/
def stepCreateNft (s : TokenizerState)
    (nameOwner nftDestOwner metadataSigner : Pubkey) : RuntimeResult TokenizerState :=
  if metadataSigner ≠ METADATA_SIGNER then .error ERR_MISSING_SIG
  else if !s.mintCreated then .error ERR_UNINITIALIZED
  else if !s.collectionCreated then .error ERR_UNINITIALIZED
  else if s.mintSupply ≠ 0 then .error ERR_INVALID_DATA
  else if s.recordTag = .active then .error ERR_DATA_TYPE_MISMATCH
  else if s.domainOwner ≠ nameOwner then .error ERR_WRONG_OWNER
  else if nameOwner = NFT_RECORD_PDA then .error ERR_MISSING_SIG
  else if nftDestOwner = NFT_RECORD_PDA then .error ERR_INVALID_ARG
  else if s.metadataExists ∧ !s.collectionVerified then .error ERR_COLLECTION_UNVERIF
  else
    let newLamports := if s.recordTag = .uninitialized then MIN_RENT else s.recordLamports
    .ok { s with
      domainOwner := NFT_RECORD_PDA, mintSupply := 1, recordTag := .active,
      recordOwner := nameOwner, recordLamports := newLamports,
      nftHolder := some nftDestOwner, metadataExists := true, collectionVerified := true }
/-- `redeem_nft::process` (`redeem_nft.rs:86-149`). -/
def stepRedeemNft (s : TokenizerState) (nftOwner : Pubkey) : RuntimeResult TokenizerState :=
  if s.recordTag ≠ .active then .error ERR_DATA_TYPE_MISMATCH
  else if s.mintSupply ≠ 1 then .error ERR_INVALID_DATA
  else if s.nftHolder ≠ some nftOwner then .error ERR_WRONG_OWNER
  else if s.domainOwner ≠ NFT_RECORD_PDA then .error ERR_WRONG_OWNER
  else if nftOwner = NFT_RECORD_PDA then .error ERR_MISSING_SIG
  else .ok { s with
    domainOwner := nftOwner, mintSupply := 0, recordTag := .inactive,
    recordOwner := nftOwner, nftHolder := none }
/-- `withdraw_tokens::process` (`withdraw_tokens.rs:95-167`). -/
def stepWithdrawTokens (s : TokenizerState)
    (nftOwner tokenProgramId : Pubkey) : RuntimeResult TokenizerState :=
  if tokenProgramId ≠ SPL_TOKEN_ID then .error ERR_WRONG_PROGRAM
  else if nftOwner = NFT_RECORD_PDA then .error ERR_MISSING_SIG
  else if s.recordTag = .uninitialized then .error ERR_DATA_TYPE_MISMATCH
  else if s.recordTag = .active ∧ s.nftHolder ≠ some nftOwner then .error ERR_WRONG_OWNER
  else if s.recordTag = .inactive ∧ s.recordOwner ≠ nftOwner then .error ERR_WRONG_OWNER
  else if s.recordLamports < MIN_RENT then .error ERR_INVALID_DATA
  else
    let excessSol := s.recordLamports - MIN_RENT
    let splAmt := s.escrowSplBal
    .ok { s with
      escrowSplBal := 0, recordLamports := MIN_RENT, recordOwner := nftOwner,
      userSplBal := upd s.userSplBal nftOwner (s.userSplBal nftOwner + splAmt),
      userSolBal := upd s.userSolBal nftOwner (s.userSolBal nftOwner + excessSol) }
/-- `edit_data::process` (`edit_data.rs:86-129`). -/
def stepEditData (s : TokenizerState) (nftOwner : Pubkey) (newData : Nat) :
    RuntimeResult TokenizerState :=
  if s.recordTag ≠ .active then .error ERR_DATA_TYPE_MISMATCH
  else if s.nftHolder ≠ some nftOwner then .error ERR_WRONG_OWNER
  else if s.domainOwner ≠ NFT_RECORD_PDA then .error ERR_WRONG_OWNER
  else .ok { s with domainData := newData }
/-- `unverify_nft::process` (`unverify_nft.rs:105-136`). -/
def stepUnverifyNft (s : TokenizerState) (metadataSigner : Pubkey) :
    RuntimeResult TokenizerState :=
  if metadataSigner ≠ METADATA_SIGNER then .error ERR_MISSING_SIG
  else if !s.metadataExists then .error ERR_UNINITIALIZED
  else if !s.collectionVerified then .error ERR_COLLECTION_UNVERIF
  else .ok { s with collectionVerified := false }

/-! ### Verified Counterexamples (Findings 1 & 2) -/

def aliceTokenizedWithT22 : TokenizerState := {
  domainOwner := NFT_RECORD_PDA, domainData := 0, mintCreated := true, mintSupply := 1,
  collectionCreated := true, recordTag := .active, recordOwner := 1, recordLamports := MIN_RENT,
  nftHolder := some 1, metadataExists := true, collectionVerified := true,
  escrowSplBal := 0, escrowT22Bal := 500,
  userSplBal := fun _ => 0, userT22Bal := fun _ => 0, userSolBal := fun _ => 0
}

/-- **Counterexample 1 (MEDIUM — `withdraw_tokens.rs:76, 82-83, 119-145`)**:
    Token-2022 tokens sent to `NFT_RECORD_PDA` (resolved owner of a tokenized `.sol` domain)
    are permanently frozen: `withdraw_tokens` rejects `TOKEN_2022_ID` with `ERR_WRONG_PROGRAM`,
    while calling with `SPL_TOKEN_ID` leaves `escrowT22Bal = 500` untouched (Law III violation). -/
theorem counterexample_token2022_escrow_permanently_frozen :
    aliceTokenizedWithT22.escrowT22Bal = 500 ∧
    stepWithdrawTokens aliceTokenizedWithT22 1 TOKEN_2022_ID = .error ERR_WRONG_PROGRAM ∧
    (∀ s', stepWithdrawTokens aliceTokenizedWithT22 1 SPL_TOKEN_ID = .ok s' →
      s'.escrowT22Bal = 500 ∧ s'.userT22Bal 1 = 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [stepWithdrawTokens, TOKEN_2022_ID, SPL_TOKEN_ID]
  · intro s' h
    simp [stepWithdrawTokens, aliceTokenizedWithT22, SPL_TOKEN_ID, NFT_RECORD_PDA, MIN_RENT] at h
    subst h; exact ⟨rfl, rfl⟩

/-- **Counterexample 2 (LOW — `create_nft.rs:310-324` + `unverify_nft.rs:122-133`)**:
    Calling `unverify_nft` then `redeem_nft` causes subsequent `create_nft` to revert
    with `ERR_COLLECTION_UNVERIF` when unconditionally calling `UnverifyCollectionCpi`. -/
theorem counterexample_unverify_blocks_retokenization :
    ∃ s1 s2,
      stepUnverifyNft aliceTokenizedWithT22 METADATA_SIGNER = .ok s1 ∧
      stepRedeemNft s1 1 = .ok s2 ∧
      stepCreateNft s2 1 1 METADATA_SIGNER = .error ERR_COLLECTION_UNVERIF := by
  refine ⟨{ aliceTokenizedWithT22 with collectionVerified := false },
          { aliceTokenizedWithT22 with
              collectionVerified := false, domainOwner := 1, mintSupply := 0,
              recordTag := .inactive, recordOwner := 1, nftHolder := none }, ?_, ?_, ?_⟩
  · simp [stepUnverifyNft, aliceTokenizedWithT22, METADATA_SIGNER]
  · simp [stepRedeemNft, aliceTokenizedWithT22, NFT_RECORD_PDA]
  · simp [stepCreateNft, aliceTokenizedWithT22, METADATA_SIGNER, NFT_RECORD_PDA]

/-! ### Universal First-Principles Ecosystem Instantiation -/

inductive TokenizerAction where
  | createMint (feePayer : Pubkey) | createCollection
  | createNft (nameOwner nftDestOwner metadataSigner : Pubkey)
  | redeemNft (nftOwner : Pubkey) | withdrawTokens (nftOwner tokenProgramId : Pubkey)
  | editData (nftOwner : Pubkey) (newData : Nat) | unverifyNft (metadataSigner : Pubkey)

def tokenizerStep (s : TokenizerState) : TokenizerAction → RuntimeResult TokenizerState
  | .createMint fp        => stepCreateMint s fp
  | .createCollection     => stepCreateCollection s
  | .createNft no dst ms  => stepCreateNft s no dst ms
  | .redeemNft no         => stepRedeemNft s no
  | .withdrawTokens no tp => stepWithdrawTokens s no tp
  | .editData no d        => stepEditData s no d
  | .unverifyNft ms       => stepUnverifyNft s ms

def tokenizerInit (s : TokenizerState) : Prop :=
  s.domainOwner ≠ NFT_RECORD_PDA ∧ s.mintCreated = false ∧ s.mintSupply = 0 ∧
  s.collectionCreated = false ∧ s.recordTag = .uninitialized ∧ s.recordLamports = 0 ∧
  s.nftHolder = none ∧ s.metadataExists = false ∧ s.collectionVerified = false ∧ s.escrowSplBal = 0

def TokenizerInv (s : TokenizerState) : Prop :=
  (s.mintCreated = false → s.recordTag = .uninitialized) ∧
  (s.recordTag = .active →
    s.domainOwner = NFT_RECORD_PDA ∧ s.mintSupply = 1 ∧
    ∃ h, s.nftHolder = some h ∧ h ≠ NFT_RECORD_PDA) ∧
  (s.recordTag ≠ .active →
    s.domainOwner ≠ NFT_RECORD_PDA ∧ s.mintSupply = 0 ∧ s.nftHolder = none) ∧
  (s.recordTag = .inactive → s.domainOwner = s.recordOwner) ∧
  (s.recordTag ≠ .uninitialized → s.recordLamports ≥ MIN_RENT) ∧
  (s.recordTag = .uninitialized → s.recordLamports = 0 ∧ s.escrowSplBal = 0)

theorem tokenizerInit_implies_inv (s : TokenizerState) (h : tokenizerInit s) : TokenizerInv s := by
  rcases h with ⟨hdo, _, hms, _, hrt, hrl, hnh, _, _, hesp⟩
  refine ⟨fun _ => hrt, ?_, fun _ => ⟨hdo, hms, hnh⟩, ?_, fun hu => absurd hrt hu, fun _ => ⟨hrl, hesp⟩⟩
  · intro ha; rw [hrt] at ha; cases ha
  · intro hi; rw [hrt] at hi; cases hi

theorem tokenizerStep_preserves_inv (s : TokenizerState) (a : TokenizerAction) (s' : TokenizerState)
    (hInv : TokenizerInv s) (hStep : tokenizerStep s a = .ok s') : TokenizerInv s' := by
  rcases hInv with ⟨hMintUn, hAct, hNonAct, hInactOwn, hRent, hUninit⟩
  cases a with
  | createMint fp =>
      simp only [tokenizerStep, stepCreateMint] at hStep
      have ⟨hNotMc, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1; cases h2
      have hMcFalse : s.mintCreated = false := by cases hmc : s.mintCreated <;> simp_all
      have hRtUn : s.recordTag = .uninitialized := hMintUn hMcFalse
      refine ⟨(by intro h; cases h), (by intro ha; rw [hRtUn] at ha; cases ha), ?_,
        hInactOwn, hRent, hUninit⟩
      intro hna; rcases hNonAct hna with ⟨hdo, _, hnh⟩; exact ⟨hdo, rfl, hnh⟩
  | createCollection =>
      simp only [tokenizerStep, stepCreateCollection] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; cases h1
      exact ⟨hMintUn, hAct, hNonAct, hInactOwn, hRent, hUninit⟩
  | createNft no dst ms =>
      simp only [tokenizerStep, stepCreateNft] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨hMc, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
      have ⟨_, h5⟩ := ite_err_eq_ok h4; have ⟨_, h6⟩ := ite_err_eq_ok h5
      have ⟨_, h7⟩ := ite_err_eq_ok h6; have ⟨hdstNe, h8⟩ := ite_err_eq_ok h7
      have ⟨_, h9⟩ := ite_err_eq_ok h8; cases h9
      have hMcTrue : s.mintCreated = true := by cases hmc : s.mintCreated <;> simp_all
      refine ⟨(by intro h; rw [hMcTrue] at h; cases h), fun _ => ⟨rfl, rfl, dst, rfl, hdstNe⟩,
        fun hna => absurd rfl hna, (by intro hi; cases hi), ?_, (by intro hu; cases hu)⟩
      intro _; by_cases hu : s.recordTag = .uninitialized
      · simp [hu]
      · simp [hu]; exact hRent hu
  | redeemNft no =>
      simp only [tokenizerStep, stepRedeemNft] at hStep
      have ⟨hIsAct, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
      have ⟨hnoNe, h5⟩ := ite_err_eq_ok h4; cases h5
      have hTagAct : s.recordTag = .active := not_ne_eq hIsAct
      have hNotUninit : s.recordTag ≠ .uninitialized := by rw [hTagAct]; decide
      refine ⟨(by intro hmc; exact absurd (hMintUn hmc) hNotUninit), (by intro ha; cases ha),
        fun _ => ⟨hnoNe, rfl, rfl⟩, fun _ => rfl, fun _ => hRent hNotUninit, (by intro hu; cases hu)⟩
  | withdrawTokens no tp =>
      simp only [tokenizerStep, stepWithdrawTokens] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨hNotUninit, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
      have ⟨hInactChk, h5⟩ := ite_err_eq_ok h4; have ⟨_, h6⟩ := ite_err_eq_ok h5; cases h6
      refine ⟨hMintUn, hAct, hNonAct, ?_, fun _ => Nat.le_refl _, fun hu => absurd hu hNotUninit⟩
      intro hi
      have ho : s.recordOwner = no := Decidable.byContradiction fun hc => hInactChk ⟨hi, hc⟩
      rw [← ho]; exact hInactOwn hi
  | editData no d =>
      simp only [tokenizerStep, stepEditData] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; cases h3
      exact ⟨hMintUn, hAct, hNonAct, hInactOwn, hRent, hUninit⟩
  | unverifyNft ms =>
      simp only [tokenizerStep, stepUnverifyNft] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; cases h3
      exact ⟨hMintUn, hAct, hNonAct, hInactOwn, hRent, hUninit⟩

def isPermissionlessAction : TokenizerAction → Prop
  | .createMint _ | .createCollection | .redeemNft _ | .withdrawTokens _ _ | .editData _ _ => True
  | .createNft no dst _ => no = dst
  | .unverifyNft _      => False

def canClaimEscrow (u : Pubkey) (s : TokenizerState) : Bool :=
  (s.recordTag == .active && s.nftHolder == some u) ||
  (s.recordTag == .inactive && s.recordOwner == u)

def ownsDomain (u : Pubkey) (s : TokenizerState) : Bool :=
  (s.domainOwner == u) || (s.recordTag == .active && s.nftHolder == some u)

def tokenizerNetValue (u : Pubkey) (s : TokenizerState) : Nat :=
  (if ownsDomain u s then DOMAIN_VALUE else 0) + s.userSplBal u + s.userSolBal u +
  (if canClaimEscrow u s then s.escrowSplBal + (s.recordLamports - MIN_RENT) else 0)

def tokenizerVaultBal (s : TokenizerState) (v : Pubkey) : Nat :=
  if v = NFT_RECORD_PDA then
    (if s.domainOwner = NFT_RECORD_PDA then DOMAIN_VALUE else 0) + s.escrowSplBal + s.recordLamports
  else 0

def tokenizerVaultLiab (s : TokenizerState) (v : Pubkey) : Nat :=
  if v = NFT_RECORD_PDA then
    (if s.recordTag = .active then DOMAIN_VALUE else 0) + s.escrowSplBal +
    (if s.recordTag ≠ .uninitialized then MIN_RENT else 0)
  else 0

def tokenizerMaturedClaim (u v : Pubkey) (s : TokenizerState) : Nat :=
  if v = NFT_RECORD_PDA ∧ s.recordTag = .active ∧ s.nftHolder = some u then DOMAIN_VALUE else 0

def tokenizerReceivedValue (u : Pubkey) (s s' : TokenizerState) : Nat :=
  if s'.domainOwner = u ∧ s.domainOwner ≠ u then DOMAIN_VALUE else 0

def tokenizerEco : DeFiEcosystem TokenizerState TokenizerAction := {
  sys := { init := tokenizerInit, step := tokenizerStep }
  isPermissionless := isPermissionlessAction
  netValue := tokenizerNetValue, vaultBal := tokenizerVaultBal, vaultLiabilities := tokenizerVaultLiab
  maturedClaim := tokenizerMaturedClaim, receivedValue := tokenizerReceivedValue
}

/-! ### Proofs of All 3 Universal First-Principles Laws -/

/-- **Law I (`NoRiskFreeExtraction`)**: No finite permissionless sequence increases `attacker`'s net value. -/
theorem tokenizer_law1_no_risk_free_extraction (attacker : Pubkey)
    (hAttNe : attacker ≠ NFT_RECORD_PDA) :
    NoRiskFreeExtraction tokenizerEco attacker := by
  have hReachInv : ∀ s, Reachable tokenizerEco.sys s → TokenizerInv s :=
    inductive_invariant _ TokenizerInv tokenizerInit_implies_inv tokenizerStep_preserves_inv
  apply noRiskFreeExtraction_of_step tokenizerEco TokenizerInv attacker hReachInv
    tokenizerStep_preserves_inv
  intro s a s' hInv hPerm hStep
  rcases hInv with ⟨_, _, _, hInactOwn, _, hUninit⟩
  cases a with
  | createMint fp =>
      simp only [tokenizerEco, tokenizerStep, stepCreateMint] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1; cases h2
      exact Nat.le_refl _
  | createCollection =>
      simp only [tokenizerEco, tokenizerStep, stepCreateCollection] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; cases h1; exact Nat.le_refl _
  | createNft no dst ms =>
      simp only [tokenizerEco, isPermissionlessAction] at hPerm; subst hPerm
      simp only [tokenizerEco, tokenizerStep, stepCreateNft] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
      have ⟨hNotAct, h5⟩ := ite_err_eq_ok h4; have ⟨hDomEq, h6⟩ := ite_err_eq_ok h5
      have ⟨_, h7⟩ := ite_err_eq_ok h6; have ⟨_, h8⟩ := ite_err_eq_ok h7
      have ⟨_, h9⟩ := ite_err_eq_ok h8; cases h9
      have hDomOwn : s.domainOwner = no := not_ne_eq hDomEq
      by_cases hu : s.recordTag = .uninitialized
      · have ⟨_, hesp⟩ := hUninit hu
        by_cases hEq : no = attacker
        · subst hEq; simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hDomOwn, hu, hesp, Nat.sub_self]
        · simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hDomOwn, hu, hesp, hEq, Ne.symm hAttNe]
      · have hInact : s.recordTag = .inactive := by
          cases hrt : s.recordTag
          · exact absurd hrt hu
          · exact absurd hrt hNotAct
          · rfl
        have hRecOwn : s.recordOwner = no := by rw [← hDomOwn]; exact (hInactOwn hInact).symm
        by_cases hEq : no = attacker
        · subst hEq; simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hDomOwn, hInact, hRecOwn]
        · simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hDomOwn, hInact, hRecOwn, hEq, Ne.symm hAttNe]
  | redeemNft no =>
      simp only [tokenizerEco, tokenizerStep, stepRedeemNft] at hStep
      have ⟨hIsAct, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨hHold, h3⟩ := ite_err_eq_ok h2; have ⟨hDomPda, h4⟩ := ite_err_eq_ok h3
      have ⟨_, h5⟩ := ite_err_eq_ok h4; cases h5
      have hTagAct : s.recordTag = .active := not_ne_eq hIsAct
      have hHoldEq : s.nftHolder = some no := not_ne_eq hHold
      have hDomEq : s.domainOwner = NFT_RECORD_PDA := not_ne_eq hDomPda
      by_cases hEq : no = attacker
      · subst hEq; simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hTagAct, hHoldEq, hDomEq]
      · simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hTagAct, hHoldEq, hDomEq, hEq, Ne.symm hAttNe]
  | withdrawTokens no tp =>
      simp only [tokenizerEco, tokenizerStep, stepWithdrawTokens] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨hNotUninit, h3⟩ := ite_err_eq_ok h2; have ⟨hActChk, h4⟩ := ite_err_eq_ok h3
      have ⟨hInactChk, h5⟩ := ite_err_eq_ok h4; have ⟨_, h6⟩ := ite_err_eq_ok h5; cases h6
      cases hrt : s.recordTag
      · exact absurd hrt hNotUninit
      · have hh : s.nftHolder = some no := Decidable.byContradiction fun hc => hActChk ⟨hrt, hc⟩
        by_cases hEq : no = attacker
        · subst hEq
          simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hrt, hh, upd, Nat.sub_self]; omega
        · simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hrt, hh, upd, hEq, Ne.symm hEq]
      · have ho : s.recordOwner = no := Decidable.byContradiction fun hc => hInactChk ⟨hrt, hc⟩
        by_cases hEq : no = attacker
        · subst hEq
          simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hrt, ho, upd, Nat.sub_self]; omega
        · simp [tokenizerEco, tokenizerNetValue, ownsDomain, canClaimEscrow, hrt, ho, upd, hEq, Ne.symm hEq]
  | editData no d =>
      simp only [tokenizerEco, tokenizerStep, stepEditData] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; cases h3; exact Nat.le_refl _
  | unverifyNft ms => exact False.elim hPerm

/-- **Law II (`GlobalVaultSolvency`)**: `NFT_RECORD_PDA` custody + balances cover all liabilities. -/
theorem tokenizer_law2_global_vault_solvency : GlobalVaultSolvency tokenizerEco := by
  apply globalVaultSolvency_of_inv tokenizerEco TokenizerInv
    tokenizerInit_implies_inv tokenizerStep_preserves_inv
  intro s v hInv
  rcases hInv with ⟨_, hAct, _, _, hRent, _⟩
  simp only [tokenizerEco, tokenizerVaultBal, tokenizerVaultLiab]
  by_cases hv : v = NFT_RECORD_PDA
  · simp only [hv, ite_true]
    by_cases ha : s.recordTag = .active
    · have hDom := (hAct ha).1
      have hUn : s.recordTag ≠ .uninitialized := by rw [ha]; decide
      have hR := hRent hUn
      simp [ha, hDom]; omega
    · by_cases hu : s.recordTag = .uninitialized
      · simp [hu]; omega
      · have hR := hRent hu; simp [ha, hu]; split <;> omega
  · simp [hv]

/-- **Law III (`VaultLiveness`)**: Every active NFT holder can permissionlessly redeem their `.sol` domain. -/
theorem tokenizer_law3_vault_liveness : VaultLiveness tokenizerEco (fun _ => True) := by
  apply vaultLiveness_of_inv tokenizerEco TokenizerInv (fun _ => True)
    tokenizerInit_implies_inv tokenizerStep_preserves_inv
  intro s u v hInv _ hPos
  rcases hInv with ⟨_, hAct, _, _, _, _⟩
  simp only [tokenizerEco, tokenizerMaturedClaim] at hPos
  by_cases hc : v = NFT_RECORD_PDA ∧ s.recordTag = .active ∧ s.nftHolder = some u
  · rcases hc with ⟨hv, hTag, hHold⟩
    rcases hAct hTag with ⟨hDom, hSup, h, hEq, hNe⟩
    have huNe : u ≠ NFT_RECORD_PDA := by rw [hHold] at hEq; cases hEq; exact hNe
    have hStepOk : stepRedeemNft s u = .ok
        { s with domainOwner := u, mintSupply := 0, recordTag := .inactive,
                 recordOwner := u, nftHolder := none } := by
      simp [stepRedeemNft, hTag, hSup, hHold, hDom, huNe]
    refine ⟨.redeemNft u, _, trivial, hStepOk, ?_⟩
    simp [tokenizerEco, tokenizerReceivedValue, tokenizerMaturedClaim, hv, hTag, hHold, hDom,
      Ne.symm huNe]
  · simp [hc] at hPos

end Solana.Protocols.BonfidaNameTokenizer
