/-
  Solana/Protocols/SplAta/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for SPL Associated Token Account (`spl-ata`: Classic + Pinocchio,
  `ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplAta.Global

namespace Solana.Protocols.SplAta.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.SplAta

/-- Pinned target `FeatureSet` for `spl-ata` (Classic v8.0.0 & Pinocchio v0.1.0, SBPFv2). -/
def SPL_ATA_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`Solana.Protocols.TokenRisk`) -/

/-- **Risk Tier 0 (`Tier0_Safe`)**: Classic SPL Token and extension-free Token-2022 mints
    (with `freezeAuthority = none`) are safe for `Create`, `CreateIdempotent`, and `RecoverNested`. -/
theorem splAta_tier0_safe (m : Mint) (hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier

/-- **Risk Tier 3 (`Tier3_TransferHook`)**: Token-2022 mints with an active `TransferHook` are
    **AT RISK** of permanent freeze in nested ATAs under `RecoverNested` (both Classic & Pinocchio). -/
theorem splAta_tier3_transferHook_at_risk (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier3TransferHook) :
    (classifyMint m).hasTransferHook = true := by
  unfold RiskTier.ofProfile at hTier
  cases hpd : (classifyMint m).hasPermanentDelegate
  · cases hth : (classifyMint m).hasTransferHook
    · simp only [hpd, hth, Bool.false_eq_true, ↓reduceIte] at hTier
      split at hTier; · cases hTier
      split at hTier <;> cases hTier
    · rfl
  · simp [hpd] at hTier

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-- **CPI Spec 1 (`Create` / `CreateIdempotent`, Classic)**:
    On success, `ata` is initialized, owned by `tokenProg`, `tokenOwner = wallet`, `mint = mint`,
    rent-exempt (`lamports ≥ rentMin space`), and all unrelated accounts `k ≠ ata` & wallets `w ≠ payer`
    are untouched. -/
theorem cpi_createClassic_spec {s s' : AtaWorld} {payer ata wallet mint tokenProg : Pubkey}
    {mode : CreateMode} {payerSigned : Bool}
    (hSolv : ∀ k, AccountSolvent s k)
    (hOk : stepCreateClassic s payer ata wallet mint tokenProg mode payerSigned = .ok s') :
    (s'.accounts ata).initialized = true ∧
    (s'.accounts ata).ownerProg = tokenProg ∧
    (s'.accounts ata).tokenOwner = wallet ∧
    (s'.accounts ata).mint = mint ∧
    (s'.accounts ata).lamports ≥ s'.rentMin (s'.accounts ata).space ∧
    (∀ k, k ≠ ata → s'.accounts k = s.accounts k) ∧
    (∀ w, w ≠ payer → s'.wallets w = s.wallets w) := by
  unfold stepCreateClassic at hOk
  esplit hOk; dsimp only at hOk
  by_cases hIdem : (mode = .idempotent && (s.accounts ata).ownerProg = tokenProg && (s.accounts ata).initialized) = true
  · simp only [hIdem, ↓reduceIte] at hOk
    esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIdem
    rcases hIdem with ⟨⟨_, hOwn⟩, hInit⟩
    refine ⟨hInit, hOwn, by simp_all, by simp_all, hSolv ata hInit, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [hIdem, Bool.false_eq_true, ↓reduceIte] at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    have hRent : (s.accounts ata).lamports + prefundRequired (s.rentMin (s.mints mint).requiredSpace) (s.accounts ata).lamports ≥
                 s.rentMin (s.mints mint).requiredSpace := by unfold prefundRequired; omega
    refine ⟨by simp [AtaWorld.setAcc], by simp [AtaWorld.setAcc], by simp [AtaWorld.setAcc],
            by simp [AtaWorld.setAcc], by simp [AtaWorld.setAcc, AtaWorld.setWallet]; exact hRent,
            fun k hne => by simp [AtaWorld.setAcc, AtaWorld.setWallet, hne],
            fun w hne => by simp [AtaWorld.setAcc, AtaWorld.setWallet, hne]⟩

/-- **CPI Spec 2 (`Create` non-idempotent, Pinocchio)**:
    Additionally enforces `tokenProg ∈ {SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_2022_PROGRAM_ID}` and
    `immutableOwner` for Token-2022 accounts, framing all unrelated accounts & wallets. -/
theorem cpi_createPinocchio_always_spec {s s' : AtaWorld} {payer ata wallet mint tokenProg : Pubkey}
    {payerSigned : Bool} {lenHint : Option Nat}
    (hOk : stepCreatePinocchio s payer ata wallet mint tokenProg .always payerSigned lenHint = .ok s') :
    (tokenProg = SPL_TOKEN_PROGRAM_ID ∨ tokenProg = SPL_TOKEN_2022_PROGRAM_ID) ∧
    (s'.accounts ata).initialized = true ∧
    (s'.accounts ata).ownerProg = tokenProg ∧
    (s'.accounts ata).tokenOwner = wallet ∧
    (s'.accounts ata).mint = mint ∧
    (tokenProg = SPL_TOKEN_2022_PROGRAM_ID → (s'.accounts ata).immutableOwner = true) ∧
    (∀ k, k ≠ ata → s'.accounts k = s.accounts k) ∧
    (∀ w, w ≠ payer → s'.wallets w = s.wallets w) := by
  unfold stepCreatePinocchio at hOk; dsimp only at hOk
  simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  have hTp : tokenProg = SPL_TOKEN_PROGRAM_ID ∨ tokenProg = SPL_TOKEN_2022_PROGRAM_ID := by
    by_cases h1 : tokenProg = SPL_TOKEN_PROGRAM_ID
    · exact Or.inl h1
    · by_cases h2 : tokenProg = SPL_TOKEN_2022_PROGRAM_ID
      · exact Or.inr h2
      · simp_all
  refine ⟨hTp, by simp [AtaWorld.setAcc], by simp [AtaWorld.setAcc], by simp [AtaWorld.setAcc],
          by simp [AtaWorld.setAcc], fun h22 => by simp [AtaWorld.setAcc, h22],
          fun k hne => by simp [AtaWorld.setAcc, AtaWorld.setWallet, hne],
          fun w hne => by simp [AtaWorld.setAcc, AtaWorld.setWallet, hne]⟩

/-- **CPI Spec 3 (`RecoverNested`, Classic)**:
    On success, `nestedAta` is closed (`lamports = 0`, `amount = 0`, `initialized = false`),
    100% of `nestedAta.amount` is credited to `destAta`, 100% of `nestedAta.lamports` is credited
    to `wallet`, and all unrelated accounts & wallets are untouched. -/
theorem cpi_recoverNestedClassic_spec {s s' : AtaWorld}
    {nestedAta nestedMint destAta ownerAta ownerMint wallet tokenProg : Pubkey}
    {walletSigned : Bool}
    (hOk : stepRecoverNestedClassic s nestedAta nestedMint destAta ownerAta ownerMint wallet tokenProg walletSigned = .ok s') :
    (s'.accounts nestedAta).initialized = false ∧
    (s'.accounts nestedAta).lamports = 0 ∧
    (s'.accounts nestedAta).amount = 0 ∧
    (s'.accounts destAta).amount = (s.accounts destAta).amount + (s.accounts nestedAta).amount ∧
    s'.wallets wallet = s.wallets wallet + (s.accounts nestedAta).lamports ∧
    (∀ k, k ≠ nestedAta → k ≠ destAta → s'.accounts k = s.accounts k) ∧
    (∀ w, w ≠ wallet → s'.wallets w = s.wallets w) := by
  unfold stepRecoverNestedClassic at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  unfold validateAndRecoverNested at hOk
  esplit hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  have hNe : nestedAta ≠ destAta := by assumption
  refine ⟨by simp [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, hNe],
          by simp [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, hNe],
          by simp [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, hNe],
          by simp [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc],
          by simp [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc],
          fun k h1 h2 => by simp [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, h1, h2],
          fun w h1 => by simp [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, h1]⟩

/-- **CPI Spec 4 (Classic vs Pinocchio `Create` Equivalence for Token-2022)**:
    For any Token-2022 mint with `lenHint = none`, Classic `Create` and Pinocchio `Create`
    produce bit-for-bit identical world states. -/
theorem cpi_classic_pinocchio_create_equiv_t22 {s : AtaWorld} {payer ata wallet mint : Pubkey}
    {mode : CreateMode} {payerSigned : Bool} :
    stepCreateClassic s payer ata wallet mint SPL_TOKEN_2022_PROGRAM_ID mode payerSigned =
    stepCreatePinocchio s payer ata wallet mint SPL_TOKEN_2022_PROGRAM_ID mode payerSigned none := by
  unfold stepCreateClassic stepCreatePinocchio
  by_cases hPda : s.ataPda wallet SPL_TOKEN_2022_PROGRAM_ID mint ≠ ata
  · by_cases hIdem : (mode = .idempotent && (s.accounts ata).ownerProg = SPL_TOKEN_2022_PROGRAM_ID && (s.accounts ata).initialized) = true
    · simp [hPda, hIdem]
    · simp [hPda, hIdem]
  · have hEq : s.ataPda wallet SPL_TOKEN_2022_PROGRAM_ID mint = ata := Classical.not_not.mp hPda
    simp only [hEq, ne_eq, not_true_eq_false, ↓reduceIte, pinocchioReqSpace]
    simp [SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_2022_PROGRAM_ID]

end Solana.Protocols.SplAta.CpiSpec
