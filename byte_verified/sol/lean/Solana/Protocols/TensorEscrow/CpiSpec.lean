/-
  Solana/Protocols/TensorEscrow/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for Tensor Shared Escrow (`tensor-escrow` / `TSWAPaqyCSx2KABk68Shruf4rp7CxcNi8hAsbdwmHbN`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.TensorEscrow.Global

namespace Solana.Protocols.TensorEscrow.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.TensorEscrow

/-- Pinned target `FeatureSet` for `tensor-escrow` (`TSWAPaqyCSx2KABk68Shruf4rp7CxcNi8hAsbdwmHbN`, SBPFv2). -/
def TENSOR_ESCROW_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Asset Risk Classification (Native Lamports Only / `Tier0_Safe`) -/

/-- `tensor-escrow` holds exclusively native SOL lamports (zero SPL Token / Token-2022 CPIs or
    transfer hooks). Any classic SPL mint (`freezeAuthority = none`) paired with it is `Tier0_Safe`. -/
theorem tensorEscrow_classic_mint_tier0 (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

private theorem transferFromMarginPda_spec {s s' : EscrowWorld} {marginPk dst : Pubkey} {lamports : Nat}
    (hOk : transferFromMarginPda s marginPk dst lamports = .ok s') :
    (s'.margins marginPk).lamports + s'.wallets dst = (s.margins marginPk).lamports + s.wallets dst ∧
    s'.wallets dst = s.wallets dst + lamports ∧
    (∀ k, k ≠ marginPk → s'.margins k = s.margins k) ∧
    (∀ w, w ≠ dst → s'.wallets w = s.wallets w) := by
  unfold transferFromMarginPda at hOk
  esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  refine ⟨?_, by simp [EscrowWorld.setWallet, EscrowWorld.setMargin],
          fun k hne => by simp [EscrowWorld.setWallet, EscrowWorld.setMargin, hne],
          fun w hne => by simp [EscrowWorld.setWallet, EscrowWorld.setMargin, hne]⟩
  simp only [EscrowWorld.setWallet, EscrowWorld.setMargin, ↓reduceIte]
  split <;> dsimp only <;> omega

/-- **CPI Spec 1 (`deposit_margin_account`)**: Preserves well-formedness, conserves
    `margin.lamports + wallets owner`, and leaves unrelated margin accounts & wallets unchanged. -/
theorem cpi_deposit_spec {s s' : EscrowWorld} {marginPk owner : Pubkey} {lamports : Nat}
    {signers : List Pubkey}
    (hWf : ∀ k, MarginWellFormed k (s.margins k) s.rentExemptMin)
    (hOk : stepEscrow s (.depositMarginAccount marginPk owner lamports signers) = .ok s') :
    (∀ k, MarginWellFormed k (s'.margins k) s'.rentExemptMin) ∧
    (s'.margins marginPk).lamports + s'.wallets owner = (s.margins marginPk).lamports + s.wallets owner ∧
    (s'.margins marginPk).lamports = (s.margins marginPk).lamports + lamports ∧
    (∀ k, k ≠ marginPk → s'.margins k = s.margins k) ∧
    (∀ w, w ≠ owner → s'.wallets w = s.wallets w) := by
  have hWf' := (stepEscrow_preserves 0 s _ s' hWf hOk).1
  unfold stepEscrow at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  refine ⟨hWf', ?_, by simp [EscrowWorld.setWallet, EscrowWorld.setMargin],
          fun k hne => by simp [EscrowWorld.setWallet, EscrowWorld.setMargin, hne],
          fun w hne => by simp [EscrowWorld.setWallet, EscrowWorld.setMargin, hne]⟩
  simp only [EscrowWorld.setWallet, EscrowWorld.setMargin, ↓reduceIte]; omega

/-- **CPI Spec 2 (`withdraw_margin_account`)**: Preserves well-formedness, conserves
    `margin.lamports + wallets owner`, credits `owner` by `lamports`, and frames unrelated state. -/
theorem cpi_withdraw_spec {s s' : EscrowWorld} {marginPk owner : Pubkey} {lamports : Nat}
    {signers : List Pubkey}
    (hWf : ∀ k, MarginWellFormed k (s.margins k) s.rentExemptMin)
    (hOk : stepEscrow s (.withdrawMarginAccount marginPk owner lamports signers) = .ok s') :
    (∀ k, MarginWellFormed k (s'.margins k) s'.rentExemptMin) ∧
    (s'.margins marginPk).lamports + s'.wallets owner = (s.margins marginPk).lamports + s.wallets owner ∧
    s'.wallets owner = s.wallets owner + lamports ∧
    (∀ k, k ≠ marginPk → s'.margins k = s.margins k) ∧
    (∀ w, w ≠ owner → s'.wallets w = s.wallets w) := by
  have hWf' := (stepEscrow_preserves 0 s _ s' hWf hOk).1
  unfold stepEscrow at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have ⟨hCons, hCred, hFm, hFw⟩ := transferFromMarginPda_spec hOk
  exact ⟨hWf', hCons, hCred, hFm, hFw⟩

/-- **CPI Spec 3 (`withdraw_margin_account_cpi_tamm`)**: Requires `caller = .cpiFrom TAMM_PROGRAM_ID`,
    preserves well-formedness, conserves `margin.lamports + wallets destination`, credits `destination`,
    and leaves all unrelated margin accounts & wallets unchanged. -/
theorem cpi_withdraw_tamm_spec {s s' : EscrowWorld} {caller : CpiCaller}
    {marginPk poolPk owner destination : Pubkey} {bump poolId lamports : Nat}
    (hWf : ∀ k, MarginWellFormed k (s.margins k) s.rentExemptMin)
    (hOk : stepEscrow s (.withdrawMarginAccountCpiTamm caller marginPk poolPk owner destination bump poolId lamports) = .ok s') :
    caller = .cpiFrom TAMM_PROGRAM_ID ∧
    (∀ k, MarginWellFormed k (s'.margins k) s'.rentExemptMin) ∧
    (s'.margins marginPk).lamports + s'.wallets destination = (s.margins marginPk).lamports + s.wallets destination ∧
    s'.wallets destination = s.wallets destination + lamports ∧
    (∀ k, k ≠ marginPk → s'.margins k = s.margins k) ∧
    (∀ w, w ≠ destination → s'.wallets w = s.wallets w) := by
  have hWf' := (stepEscrow_preserves 0 s _ s' hWf hOk).1
  unfold stepEscrow at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have ⟨hCons, hCred, hFm, hFw⟩ := transferFromMarginPda_spec hOk
  exact ⟨Decidable.byContradiction (by assumption), hWf', hCons, hCred, hFm, hFw⟩

/-- **CPI Spec 4 (`withdraw_margin_account_cpi_tcomp`)**: Requires `caller = .cpiFrom TCOMP_PROGRAM_ID`,
    preserves well-formedness, conserves `margin.lamports + wallets destination`, credits `destination`,
    and leaves all unrelated margin accounts & wallets unchanged. -/
theorem cpi_withdraw_tcomp_spec {s s' : EscrowWorld} {caller : CpiCaller}
    {marginPk bidStatePk owner destination : Pubkey} {bump bidId lamports : Nat}
    (hWf : ∀ k, MarginWellFormed k (s.margins k) s.rentExemptMin)
    (hOk : stepEscrow s (.withdrawMarginAccountCpiTcomp caller marginPk bidStatePk owner destination bump bidId lamports) = .ok s') :
    caller = .cpiFrom TCOMP_PROGRAM_ID ∧
    (∀ k, MarginWellFormed k (s'.margins k) s'.rentExemptMin) ∧
    (s'.margins marginPk).lamports + s'.wallets destination = (s.margins marginPk).lamports + s.wallets destination ∧
    s'.wallets destination = s.wallets destination + lamports ∧
    (∀ k, k ≠ marginPk → s'.margins k = s.margins k) ∧
    (∀ w, w ≠ destination → s'.wallets w = s.wallets w) := by
  have hWf' := (stepEscrow_preserves 0 s _ s' hWf hOk).1
  unfold stepEscrow at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have ⟨hCons, hCred, hFm, hFw⟩ := transferFromMarginPda_spec hOk
  exact ⟨Decidable.byContradiction (by assumption), hWf', hCons, hCred, hFm, hFw⟩

/-- **CPI Spec 5 (`close_margin_account`)**: Drains 100% of `margin.lamports` to `owner`,
    sets `initialized = false`, preserves well-formedness, and frames unrelated state. -/
theorem cpi_close_spec {s s' : EscrowWorld} {marginPk owner : Pubkey} {signers : List Pubkey}
    (hWf : ∀ k, MarginWellFormed k (s.margins k) s.rentExemptMin)
    (hOk : stepEscrow s (.closeMarginAccount marginPk owner signers) = .ok s') :
    (∀ k, MarginWellFormed k (s'.margins k) s'.rentExemptMin) ∧
    (s'.margins marginPk).initialized = false ∧ (s'.margins marginPk).lamports = 0 ∧
    s'.wallets owner = s.wallets owner + (s.margins marginPk).lamports ∧
    (∀ k, k ≠ marginPk → s'.margins k = s.margins k) ∧
    (∀ w, w ≠ owner → s'.wallets w = s.wallets w) := by
  have hWf' := (stepEscrow_preserves 0 s _ s' hWf hOk).1
  unfold stepEscrow at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  exact ⟨hWf', by simp [EscrowWorld.setWallet, EscrowWorld.setMargin],
         by simp [EscrowWorld.setWallet, EscrowWorld.setMargin],
         by simp [EscrowWorld.setWallet, EscrowWorld.setMargin],
         fun k hne => by simp [EscrowWorld.setWallet, EscrowWorld.setMargin, hne],
         fun w hne => by simp [EscrowWorld.setWallet, EscrowWorld.setMargin, hne]⟩

/-! ### 3. Re-Exported Integrator Caveats -/

/-- Integrator caveat 1: Exact-balance CPI withdraw (`lamports = margin.lamports`) spends maker
    rent and triggers runtime GC of the `MarginAccount` (`withdraw_margin_account_from_tamm.rs:57-61`). -/
abbrev integrator_caveat_rent_drain_gc := @counterexample_cpi_withdraw_drains_rent_and_purges_margin

/-- Integrator caveat 2: `tensor-escrow` relies on `TAMM`/`TCOMP` to enforce `destination = pool`
    and `pool.shared_escrow = margin_account` (`withdraw_margin_account_from_tamm.rs:38-50`). -/
abbrev integrator_caveat_tamm_trust_boundary := @counterexample_tamm_cpi_arbitrary_destination_and_pool_owner

end Solana.Protocols.TensorEscrow.CpiSpec
