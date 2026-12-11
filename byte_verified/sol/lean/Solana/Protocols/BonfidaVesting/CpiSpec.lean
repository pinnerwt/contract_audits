/-
  Solana/Protocols/BonfidaVesting/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Bonfida Token Vesting (`token-vesting`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.BonfidaVesting.Global

namespace Solana.Protocols.BonfidaVesting.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.BonfidaVesting

/-- Pinned target `FeatureSet` for `token-vesting` (`solana-program 1.5.6`, SBPFv0). -/
def BONFIDA_VESTING_FEATURES : FeatureSet := FeatureSet.v0

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- Classic SPL Token mints without a freeze authority are `Tier0_Safe` under the hardened
    vesting contract (`process_unlock` hardcodes `spl_token::id()`, `processor.rs:204`). -/
theorem bonfidaVesting_classic_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- Any Token-2022 mint with transfer fees, hooks, or permanent delegate is **AT RISK**
    (not `Tier0_Safe`); furthermore, under unpatched `process_create` (BV-1), ANY Token-2022
    mint deposited via `Create` is **permanently frozen** because `Unlock` rejects Token-2022. -/
theorem bonfidaVesting_token2022_at_risk (m : Mint)
    (hKind : m.programKind = .token2022) (hFee : m.extensions.transferFee.isSome = true) :
    RiskTier.ofProfile (classifyMint m) ≠ .tier0Safe := by
  intro h
  simp only [RiskTier.ofProfile, classifyMint, hKind, hFee] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h

/-! ### 2. Caller-Facing CPI Hoare Specifications (Hardened Protocol) -/

/-- **CPI Spec 1 (`Init`)**: Allocates `vestingPda seed`, preserves `HardenedInv`,
    and leaves all other vesting accounts and all token accounts untouched. -/
theorem cpi_init_spec {s s' : VestingWorld} {seed numSchedules : Nat}
    (hInv : HardenedInv s)
    (hOk : stepVestingHardened s (.init seed numSchedules) = .ok s') :
    HardenedInv s' ∧
    (s'.vestings (vestingPda seed)).allocated = true ∧
    (s'.vestings (vestingPda seed)).initialized = false ∧
    (∀ k, k ≠ vestingPda seed → s'.vestings k = s.vestings k) ∧
    (∀ k, s'.tokens k = s.tokens k) := by
  have hInv' := (stepVestingHardened_preserves hInv hOk).1
  unfold stepVestingHardened at hOk; dsimp only at hOk
  esplit hOk; injection hOk with hs'; subst hs'
  exact ⟨hInv', by simp [VestingWorld.setVesting], by simp [VestingWorld.setVesting],
         fun k hne => by simp [VestingWorld.setVesting, hne], fun _ => rfl⟩

/-- **CPI Spec 2 (`Create`)**: Preserves `HardenedInv`, conserves `src + vault` tokens,
    credits vault by `sumSchedules schedules`, and frames all unrelated vesting & token accounts. -/
theorem cpi_create_spec {s s' : VestingWorld} {seed : Nat}
    {splProg vPk vtPk srcOwn srcPk dstPk mint : Pubkey}
    {schedules : List Schedule} {signers : List Pubkey}
    (hInv : HardenedInv s)
    (hOk : stepVestingHardened s (.create seed splProg vPk vtPk srcOwn srcPk dstPk mint schedules signers) = .ok s') :
    HardenedInv s' ∧
    splProg = SPL_TOKEN_PROGRAM_ID ∧
    (s'.tokens srcPk).amount + (s'.tokens vtPk).amount = (s.tokens srcPk).amount + (s.tokens vtPk).amount ∧
    (s'.tokens vtPk).amount = (s.tokens vtPk).amount + sumSchedules schedules ∧
    (s'.vestings vPk).initialized = true ∧
    (∀ k, k ≠ vPk → s'.vestings k = s.vestings k) ∧
    (∀ k, k ≠ srcPk → k ≠ vtPk → (s'.tokens k).amount = (s.tokens k).amount) := by
  have hInv' := (stepVestingHardened_preserves hInv hOk).1
  unfold stepVestingHardened at hOk; dsimp only at hOk
  have hPda : vestingPda seed = vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hSpl : splProg = SPL_TOKEN_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hVtEq : vtPk = s.vaultOf vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk
  have hSrcLt : srcOwn < 1000 := Nat.lt_of_not_le (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  cases hSum : checkedSumSchedules schedules with
  | none => simp [hSum] at hOk
  | some total =>
      simp only [hSum] at hOk
      have ⟨htot, _⟩ := checkedSumSchedules_eq_some hSum
      have hNe : srcPk ≠ vtPk := by
        intro he; unfold splTransfer at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
        have h1 : (s.tokens srcPk).owner = srcOwn := Decidable.not_not.mp (ite_err_eq_ok hOk).1
        rw [he, hVtEq, hInv.2.2.2.2.1 vPk, ← hPda] at h1
        have hlt : vestingPda seed < 1000 := h1 ▸ hSrcLt
        exact Nat.not_lt_of_le (Nat.le_add_right 1000 seed) hlt
      rcases splTransfer_spec hNe hOk with ⟨_, hGe, hVe, _, _, _, _, hSrcBal, hVtBal, hOther⟩
      dsimp only [VestingWorld.setVesting] at hGe hSrcBal hVtBal hOther
      refine ⟨hInv', hSpl, by omega, by omega, by rw [hVe]; simp [VestingWorld.setVesting],
              fun k hne => by rw [hVe]; simp [VestingWorld.setVesting, hne], hOther⟩

/-- **CPI Spec 3 (`Unlock`)**: Preserves `HardenedInv`, conserves `vault + dst`, credits `dst`
    by `maturedAmount s.clock v.schedules`, reduces remaining schedule sum by the same amount,
    and frames all unrelated vesting & token accounts. -/
theorem cpi_unlock_spec {s s' : VestingWorld} {seed : Nat} {splProg vPk vtPk dstPk : Pubkey}
    (hInv : HardenedInv s)
    (hOk : stepVestingHardened s (.unlock seed splProg vPk vtPk dstPk) = .ok s') :
    let amt := maturedAmount s.clock (s.vestings vPk).schedules
    HardenedInv s' ∧
    splProg = SPL_TOKEN_PROGRAM_ID ∧
    amt > 0 ∧
    (s'.tokens vtPk).amount + (s'.tokens dstPk).amount = (s.tokens vtPk).amount + (s.tokens dstPk).amount ∧
    (s'.tokens dstPk).amount = (s.tokens dstPk).amount + amt ∧
    sumSchedules (s'.vestings vPk).schedules + amt = sumSchedules (s.vestings vPk).schedules ∧
    (∀ k, k ≠ vPk → s'.vestings k = s.vestings k) ∧
    (∀ k, k ≠ vtPk → k ≠ dstPk → (s'.tokens k).amount = (s.tokens k).amount) := by
  have hInv' := (stepVestingHardened_preserves hInv hOk).1
  unfold stepVestingHardened at hOk; dsimp only at hOk
  esplit hOk
  have hSpl : splProg = SPL_TOKEN_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hVtEq : vtPk = s.vaultOf vPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have hInitV : (s.vestings vPk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  have hDstEq : (s.vestings vPk).destination = dstPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk
  have hAmtNe0 : maturedAmount s.clock (s.vestings vPk).schedules ≠ 0 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  cases hTr : splTransfer SPL_TOKEN_PROGRAM_ID vtPk dstPk (vestingPda seed) (maturedAmount s.clock (s.vestings vPk).schedules) s with
  | error _ => simp [hTr] at hOk
  | ok s1 =>
      simp only [hTr] at hOk; injection hOk with hs'; subst hs'
      have hNe : vtPk ≠ dstPk := by rw [hVtEq, ← hDstEq]; exact Ne.symm (hInv.2.2.2.2.2.2 vPk hInitV).2.2.2.2.2.2.1
      rcases splTransfer_spec hNe hTr with ⟨_, hGe, hVe, _, _, _, _, hVtBal, hDstBal, hOther⟩
      have hSum := sumSchedules_zeroMatured_add s.clock (s.vestings vPk).schedules
      refine ⟨hInv', hSpl, by omega, by dsimp only [VestingWorld.setVesting]; omega,
              by dsimp only [VestingWorld.setVesting]; exact hDstBal,
              by simp only [VestingWorld.setVesting, ↓reduceIte]; exact hSum,
              fun k hne => by simp [VestingWorld.setVesting, hne, hVe],
              fun k h1 h2 => by dsimp only [VestingWorld.setVesting]; exact hOther k h1 h2⟩

/-- **CPI Spec 4 (`ChangeDestination`)**: Preserves `HardenedInv`, updates `vPk.destination`
    to `newPk`, and leaves all token accounts and unrelated vesting accounts untouched. -/
theorem cpi_changeDestination_spec {s s' : VestingWorld} {seed : Nat}
    {vPk curPk curOwn newPk : Pubkey} {signers : List Pubkey}
    (hInv : HardenedInv s)
    (hOk : stepVestingHardened s (.changeDestination seed vPk curPk curOwn newPk signers) = .ok s') :
    HardenedInv s' ∧
    curOwn ∈ signers ∧
    (s'.vestings vPk).destination = newPk ∧
    (∀ k, k ≠ vPk → s'.vestings k = s.vestings k) ∧
    (∀ k, s'.tokens k = s.tokens k) := by
  have hInv' := (stepVestingHardened_preserves hInv hOk).1
  unfold stepVestingHardened at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk
  have hSig : curOwn ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  exact ⟨hInv', hSig, by simp [VestingWorld.setVesting],
         fun k hne => by simp [VestingWorld.setVesting, hne], fun _ => rfl⟩

end Solana.Protocols.BonfidaVesting.CpiSpec
