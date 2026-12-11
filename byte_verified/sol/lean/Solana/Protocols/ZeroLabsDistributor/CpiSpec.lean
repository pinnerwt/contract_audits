/-
  Solana/Protocols/ZeroLabsDistributor/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for 00labs Merkle Distributor
  (`DiS3nNjFVMieMgmiQFm6wgJL7nevk4NrhXKLbtEH1Z2R`).

  Provides:
    1. Target `FeatureSet` pinning (`FeatureSet.v1`, `solana-program 1.18.16` / Anchor `0.30.1`)
    2. Mint `TokenRiskProfile` classification (`RiskTier.tier0Safe` — all instructions strictly
       require legacy SPL Token `Program<'info, Token>`, rejecting Token-2022 mints)
    3. Caller-facing CPI Hoare specs (`new_claim`, `claim_locked`, `clawback`) with exact
       `ProdInv` preservation, `userNetVal` conservation, and frame conditions
    4. Integration safety boundary re-exporting the `closable = true` re-claim & stale-admin
       counterexamples
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.ZeroLabsDistributor.Global

namespace Solana.Protocols.ZeroLabsDistributor.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.ZeroLabsDistributor

/-- Pinned target `FeatureSet` for 00labs `merkle-distributor` (`solana-program 1.18.16`). -/
def ZEROLABS_DISTRIBUTOR_FEATURES : FeatureSet := FeatureSet.v1

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (Classic SPL Token Only — Immune to Token-2022 Extensions)**:
  Every token-handling instruction (`new_distributor.rs:153`, `new_claim.rs:66`,
  `claim_locked.rs:53`, `clawback.rs:32`, `close_distributor.rs:33`) strictly binds
  `Program<'info, Token>` (legacy SPL Token `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`).
  Therefore any accepted mint without a freeze authority is `RiskTier.tier0Safe`
  (zero risk of Token-2022 `TransferFee`, `TransferHook` reentrancy, or `PermanentDelegate`).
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

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

/--
  **CPI Spec 1 (`new_claim` — `new_claim.rs:83-188`)**:
  On a production (`closable = false`, `claimType = 0`) distributor, a succeeding `new_claim`
  preserves `ProdInv`, never increases `userNetVal`, initializes `claimExists = true` with
  `claimLocked = userAllocLocked`, transfers `userAllocUnlocked + claimBonus` from `vaultBal`
  to `userBal` (when `toVaultSelf = false`), and leaves `admin`, `operator`, `clawbackReceiver`,
  `clawbackBal`, `otherAllocTotal`, and `otherBal` UNCHANGED.
-/
theorem cpi_newClaim_spec {s s' : DistributorState}
    (hInv : ProdInv s) (hOk : stepDistributor s (.newClaim none false) = .ok s') :
    ProdInv s' ∧ userNetVal s' ≤ userNetVal s ∧
    s'.claimExists = true ∧ s'.claimLocked = s.userAllocLocked ∧
    s'.userBal = s.userBal + s'.claimUnlocked + s'.claimBonus ∧
    s'.vaultBal + s'.claimUnlocked + s'.claimBonus = s.vaultBal ∧
    s'.admin = s.admin ∧ s'.operator = s.operator ∧
    s'.clawbackReceiver = s.clawbackReceiver ∧ s'.clawbackBal = s.clawbackBal ∧
    s'.otherAllocTotal = s.otherAllocTotal ∧ s'.otherBal = s.otherBal := by
  have hStep : prodEco.sys.step s (.newClaim none false) = .ok s' := by
    dsimp only [prodEco]; simp only [isPermAction, ↓reduceIte]; exact hOk
  have ⟨hInv', hNoGain⟩ := stepProd_inv_and_noGain s (.newClaim none false) s' hInv hStep
  unfold stepDistributor at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have hAuth : authorizeClaim s none = .ok () := by unfold authorizeClaim; rw [hInv.2.2.2.1]; rfl
  rw [hAuth] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hBon : bonusForClaimant s.maxTotalClaim s.totalBonus s.bonusVestingDuration
                 s.activationPoint s.currTs s.userAllocUnlocked with
  | error e => rw [hBon] at hOk; cases hOk
  | ok bonus =>
    rw [hBon] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hs'; subst hs'
    refine ⟨hInv', hNoGain, rfl, rfl, by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
            by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
            rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 2 (`claim_locked` — `claim_locked.rs:63-140`)**:
  On a production distributor, a succeeding `claim_locked` preserves `ProdInv`, never increases
  `userNetVal`, conserves `vaultBal + userBal`, monotonically advances `claimLockedWithdrawn`,
  and leaves `admin`, `clawbackReceiver`, `clawbackBal`, `otherAllocTotal`, and `otherBal` UNCHANGED.
-/
theorem cpi_claimLocked_spec {s s' : DistributorState}
    (hInv : ProdInv s) (hOk : stepDistributor s (.claimLocked none false) = .ok s') :
    ProdInv s' ∧ userNetVal s' ≤ userNetVal s ∧
    s'.vaultBal + s'.userBal = s.vaultBal + s.userBal ∧
    s.claimLockedWithdrawn < s'.claimLockedWithdrawn ∧
    s'.admin = s.admin ∧ s'.clawbackReceiver = s.clawbackReceiver ∧
    s'.clawbackBal = s.clawbackBal ∧ s'.otherAllocTotal = s.otherAllocTotal ∧
    s'.otherBal = s.otherBal := by
  have hStep : prodEco.sys.step s (.claimLocked none false) = .ok s' := by
    dsimp only [prodEco]; simp only [isPermAction, ↓reduceIte]; exact hOk
  have ⟨hInv', hNoGain⟩ := stepProd_inv_and_noGain s (.claimLocked none false) s' hInv hStep
  unfold stepDistributor at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have hAuth : authorizeClaim s none = .ok () := by unfold authorizeClaim; rw [hInv.2.2.2.1]; rfl
  rw [hAuth] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hW : amountWithdrawable s.claimLocked s.claimLockedWithdrawn s.currTs s.startTs s.endTs with
  | error e => rw [hW] at hOk; cases hOk
  | ok amt =>
    rw [hW] at hOk; dsimp only at hOk
    obtain ⟨hNz, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hBal, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hs'; subst hs'
    have hAmtPos : amt > 0 := by simp at hNz; omega
    refine ⟨hInv', hNoGain, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, by dsimp only; omega,
            rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 3 (`clawback` — `clawback.rs:42-76`)**:
  Once `currTs ≥ clawbackStartTs` and `clawbackReceiver ≠ tokenVault`, permissionless `clawback`
  sets `clawedBack = true`, transfers the entire remaining `vaultBal` to `clawbackBal`,
  preserves `ProdInv`, and leaves `userBal`, `otherBal`, and `admin` UNCHANGED.
-/
theorem cpi_clawback_spec {s s' : DistributorState}
    (hInv : ProdInv s) (hNeq : s.clawbackReceiver ≠ s.tokenVault)
    (hOk : stepDistributor s .clawback = .ok s') :
    ProdInv s' ∧ s'.clawedBack = true ∧ s'.vaultBal = 0 ∧
    s'.clawbackBal = s.clawbackBal + s.vaultBal ∧
    s'.userBal = s.userBal ∧ s'.otherBal = s.otherBal ∧ s'.admin = s.admin := by
  have hStep : prodEco.sys.step s .clawback = .ok s' := by
    dsimp only [prodEco]; simp only [isPermAction, ↓reduceIte]; exact hOk
  have ⟨hInv', _⟩ := stepProd_inv_and_noGain s .clawback s' hInv hStep
  unfold stepDistributor at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hs'; subst hs'
  have hSelfF : (s.clawbackReceiver == s.tokenVault) = false := by simp [hNeq]
  exact ⟨hInv', rfl, by simp [hSelfF], by simp [hSelfF], rfl, rfl, rfl⟩

/-! ### 3. Integrator Warning Re-Exports -/

/-- Integrators MUST verify `distributor.closable == 0`, `clawback_receiver != token_vault`,
    and `claim_type ∈ {0, 1}` on-chain before relying on `ProdInv`. -/
theorem integrator_closable_warning :
    ∃ s1 s2 s3 s4,
      stepDistributor closableState0 (.newClaim none false) = .ok s1 ∧
      stepDistributor s1 (.setAdmin pkAdminOld pkAdminNew) = .ok s2 ∧
      stepDistributor s2 (.closeClaimStatus pkAdminNew) = .error (.ProgramError 6005) ∧
      stepDistributor s2 (.closeClaimStatus pkAdminOld) = .ok s3 ∧
      stepDistributor s3 (.newClaim none false) = .ok s4 ∧
      s4.userBal = 1000 ∧ s4.vaultBal = 0 ∧ s4.vaultBal < s4.otherAllocTotal :=
  counterexample_stale_admin_reclaim_drain

end Solana.Protocols.ZeroLabsDistributor.CpiSpec
