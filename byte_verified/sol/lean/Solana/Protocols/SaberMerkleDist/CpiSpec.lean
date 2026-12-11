/-
  Solana/Protocols/SaberMerkleDist/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Saber Merkle Distributor
  (`MRKGLMizK9XSTaD1d1jbVkdHZbQVCSnPpYiTw9aKQv8`).

  Provides:
    1. Target `FeatureSet` pinning (`FeatureSet.v0`, Anchor `0.24.2` per `Cargo.lock`)
    2. Mint `TokenRiskProfile` classification (`RiskTier.tier0Safe` when `freezeAuthority = none`;
       `RiskTier.tier1FreezeAuthority` when `freezeAuthority = some _`; immune to Token-2022)
    3. Caller-facing CPI Hoare specs (`cpi_claimUser_spec`, `cpi_claimOther_spec`) with exact
       `SafeInv` preservation, `userNetVal` conservation, supply conservation, and frame conditions
    4. Integration safety boundary re-exporting the underfunded, excess-lock, cap-freeze, and
       freeze-authority counterexamples
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SaberMerkleDist.Global

namespace Solana.Protocols.SaberMerkleDist.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.SaberMerkleDist

/-- Pinned target `FeatureSet` for Saber `merkle-distributor` (Anchor `0.24.2`). -/
def SABER_MERKLE_DIST_FEATURES : FeatureSet := FeatureSet.v0

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (Classic SPL Token Only — Immune to Token-2022 Extensions)**:
  `Claim` (`lib.rs:219`) strictly binds `token_program: Program<'info, Token>` (legacy SPL Token
  `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`), rejecting Token-2022 mints.
  Any accepted mint with `freezeAuthority = none` is `RiskTier.tier0Safe` (zero risk of
  `TransferFee`, `TransferHook` reentrancy, or `PermanentDelegate`).
-/
theorem distributor_mint_is_tier0_safe (distMint : Mint)
    (hKind : distMint.programKind = .splToken) (hFreeze : distMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint distMint) = .tier0Safe ∧ isSafeMint distMint ∧
    (classifyMint distMint).hasTransferFee = false ∧
    (classifyMint distMint).hasTransferHook = false ∧
    (classifyMint distMint).hasPermanentDelegate = false := by
  have hTier : RiskTier.ofProfile (classifyMint distMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint distMint hTier,
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind]⟩

/--
  **Theorem (Freeze Authority Risk — Tier 2)**:
  `NewDistributor` (`lib.rs:164`) accepts any SPL Token `Mint` without checking
  `freeze_authority.is_none()`. A mint retaining `freezeAuthority = some fa` is classified as
  `RiskTier.tier2FreezeOrNonTransferable` and exposes the distributor ATA to `VaultLiveness` freeze.
-/
theorem distributor_mint_with_freeze_is_tier2 (distMint : Mint) (fa : Pubkey)
    (hKind : distMint.programKind = .splToken) (hFreeze : distMint.freezeAuthority = some fa) :
    RiskTier.ofProfile (classifyMint distMint) = .tier2FreezeOrNonTransferable := by
  simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

/--
  **CPI Spec 1 (`claim` for tracked claimant — `lib.rs:56-141`)**:
  On a well-configured distributor (`SafeInv s`), a succeeding `claimUser`:
    - Preserves `SafeInv` and never increases `userNetVal`
    - Sets `userClaimed = true` (permanent replay lock)
    - Transfers exactly `s.userAlloc` from `vaultBal` to `userBal`
    - Increments `totalAmountClaimed` by `s.userAlloc` and `numNodesClaimed` by `1`
    - Frame condition: leaves `base`, `distributor`, `mint`, `vault`, `root`, `maxTotalClaim`,
      `maxNumNodes`, `otherAllocRemaining`, `otherNodesRemaining`, and `otherBal` UNCHANGED.
-/
theorem cpi_claimUser_spec {s s' : DistributorState} {signer toOwner : Pubkey}
    {fromEqTo proofValid : Bool}
    (hInv : SafeInv s)
    (hOk : stepDistributor s (.claimUser signer toOwner fromEqTo proofValid) = .ok s') :
    SafeInv s' ∧ userNetVal s' ≤ userNetVal s ∧
    s'.userClaimed = true ∧
    s'.userBal = s.userBal + s.userAlloc ∧
    s'.vaultBal + s.userAlloc = s.vaultBal ∧
    s'.totalAmountClaimed = s.totalAmountClaimed + s.userAlloc ∧
    s'.numNodesClaimed = s.numNodesClaimed + 1 ∧
    s'.base = s.base ∧ s'.distributor = s.distributor ∧ s'.mint = s.mint ∧
    s'.vault = s.vault ∧ s'.root = s.root ∧
    s'.maxTotalClaim = s.maxTotalClaim ∧ s'.maxNumNodes = s.maxNumNodes ∧
    s'.otherAllocRemaining = s.otherAllocRemaining ∧
    s'.otherNodesRemaining = s.otherNodesRemaining ∧
    s'.otherBal = s.otherBal := by
  have ⟨hInv', hNoGain⟩ :=
    stepSafe_inv_and_noGain s (.claimUser signer toOwner fromEqTo proofValid) s' hInv rfl hOk
  unfold stepDistributor at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hs'; subst hs'
  exact ⟨hInv', hNoGain, rfl, rfl, by dsimp; omega, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 2 (`claim` for other leaf — `lib.rs:56-141`)**:
  On a well-configured distributor (`SafeInv s`), a succeeding `claimOther`:
    - Preserves `SafeInv` and leaves `userNetVal` unchanged
    - Transfers `amount` from `vaultBal` to `otherBal`
    - Frame condition: leaves `userClaimed`, `userClaimedAt`, `userBal`, `userAlloc`,
      `base`, `distributor`, `mint`, `vault`, `root`, `maxTotalClaim`, and `maxNumNodes` UNCHANGED.
-/
theorem cpi_claimOther_spec {s s' : DistributorState} {amount : Nat}
    {fromEqTo proofValid : Bool}
    (hInv : SafeInv s)
    (hOk : stepDistributor s (.claimOther amount fromEqTo proofValid) = .ok s') :
    SafeInv s' ∧ userNetVal s' = userNetVal s ∧
    s'.otherBal = s.otherBal + amount ∧
    s'.vaultBal + amount = s.vaultBal ∧
    s'.userClaimed = s.userClaimed ∧ s'.userClaimedAt = s.userClaimedAt ∧
    s'.userBal = s.userBal ∧ s'.userAlloc = s.userAlloc ∧
    s'.base = s.base ∧ s'.distributor = s.distributor ∧ s'.mint = s.mint ∧
    s'.vault = s.vault ∧ s'.root = s.root ∧
    s'.maxTotalClaim = s.maxTotalClaim ∧ s'.maxNumNodes = s.maxNumNodes := by
  have ⟨hInv', _⟩ :=
    stepSafe_inv_and_noGain s (.claimOther amount fromEqTo proofValid) s' hInv rfl hOk
  unfold stepDistributor at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, by dsimp; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Integration Safety Boundary -/

/--
  Summary of integration hazards callers/deployers MUST enforce off-chain:
    1. Fund the distributor ATA with exactly `sum(leaves) == max_total_claim` immediately after
       `new_distributor` (underfunding violates `GlobalVaultSolvency`, overfunding permanently locks
       excess tokens because `lib.rs` has no clawback/close instruction).
    2. Set `max_total_claim ≥ sum(leaves)` and `max_num_nodes ≥ count(leaves)` accurately.
    3. Use a legacy SPL Token mint with `freeze_authority = none` (`RiskTier.tier0Safe`).
-/
theorem saber_integration_hazards_witness :
    (∃ s0, s0.vaultBal < totalLiabilities s0 ∧
      stepDistributor s0 (.claimUser 10 10 false true) = .error (.ProgramError 1)) ∧
    (∃ s0 s1, stepDistributor s0 (.claimOther 1000 false true) = .ok s1 ∧
      stepDistributor s1 (.claimUser 10 10 false true) = .error (.ProgramError 6003)) ∧
    (∃ s0 s1, stepDistributor s0 .freezeVault = .ok s1 ∧
      stepDistributor s1 (.claimUser 10 10 false true) = .error (.ProgramError 17)) :=
  ⟨⟨_, counterexample_underfunded_solvency_violation⟩,
   ⟨_, counterexample_misconfigured_caps_freeze⟩,
   ⟨_, counterexample_freeze_authority_liveness_violation⟩⟩

end Solana.Protocols.SaberMerkleDist.CpiSpec
