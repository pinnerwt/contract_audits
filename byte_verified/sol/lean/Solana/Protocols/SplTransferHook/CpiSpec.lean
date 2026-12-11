/-
  Solana/Protocols/SplTransferHook/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for SPL Transfer Hook (`solana-program/transfer-hook`: `program/src/` + `interface/src/`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplTransferHook.Global

namespace Solana.Protocols.SplTransferHook.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples Solana.Protocols.SplTransferHook

/-- Pinned target `FeatureSet` for `spl-transfer-hook` (`program` v0.6.0 & `interface` v2.1.0, SBPFv2). -/
def SPL_TRANSFER_HOOK_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`Solana.Protocols.TokenRisk`) -/

/-- **Risk Tier 0 (`Tier0_Safe`)**: Classic SPL Token and extension-free Token-2022 mints
    (no transfer hook, no permanent delegate, no freeze authority) are safe. -/
theorem splTransferHook_tier0_safe (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m :=
  tier0_implies_isSafeMint m hTier

/-- **Risk Tier 3 (`Tier3_TransferHook`)**: Any Token-2022 mint with an active `TransferHook`
    (and no `permanentDelegate`) is classified as `tier3TransferHook` and is **AT RISK** of:
    (a) permanent transfer freeze if `validationPda` becomes unsatisfiable after `mintAuthority`
        is revoked, and
    (b) permissionless spoofed `Execute` invocation if the hook follows `spl-transfer-hook-example`
        without checking `source`/`destination` `owner == Token-2022` and `mint == mint_info`. -/
theorem splTransferHook_tier3_at_risk (m : Mint)
    (hT22 : m.programKind = .token2022)
    (hNoPD : m.extensions.permanentDelegate = none)
    (hHook : m.extensions.transferHook.isSome = true) :
    RiskTier.ofProfile (classifyMint m) = .tier3TransferHook := by
  cases hH : m.extensions.transferHook with
  | none => simp [hH] at hHook
  | some hp => simp [RiskTier.ofProfile, classifyMint, hT22, hNoPD, hH]

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-- **CPI Spec 1 (`Execute`, `program/src/processor.rs:37-71`)**:
    On success, `validationAcc = s.validationPda mint`, `providedExtras` matches the stored
    `ExtraAccountMetaList`, and ALL token accounts, mints, validation PDAs, and liabilities are
    untouched. (Note: does NOT guarantee `src`/`dst` are Token-2022-owned or bound to `mint`.) -/
theorem cpi_execute_spec {s s' : HookWorld} {src mint dst auth val : Pubkey}
    {ex : List Pubkey} {amt : Nat}
    (hOk : stepExecute s src mint dst auth val ex amt = .ok s') :
    s.validationPda mint = val ∧
    (s.validationAccounts val).initialized = true ∧
    ex = (s.validationAccounts val).extraMetas ∧
    s'.tokenAccounts = s.tokenAccounts ∧
    s'.mints = s.mints ∧
    s'.validationAccounts = s.validationAccounts ∧
    s'.liabilities = s.liabilities := by
  unfold stepExecute at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  rename_i _ _ _ _ hPda
  esplit hOk; rename_i hVal
  injection hOk with hs'; subst hs'
  have hPdaEq : s.validationPda mint = val := Classical.not_not.mp hPda
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hVal
  refine ⟨hPdaEq, by cases h : (s.validationAccounts val).initialized <;> simp_all,
          Classical.not_not.mp hVal.2, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`InitializeExtraAccountMetaList`, `program/src/processor.rs:76-139`)**:
    On success, `val = s.validationPda mint` is initialized and owned by `s.programId` with
    `extraMetas = ms`, while all unrelated validation PDAs `k ≠ val` and all token accounts/mints
    are untouched. -/
theorem cpi_initExtraMetas_spec {s s' : HookWorld} {val mint auth : Pubkey} {sig : Bool}
    {ms : List Pubkey} {sat : Bool}
    (hOk : stepInitializeExtraAccountMetaList s val mint auth sig ms sat = .ok s') :
    s.validationPda mint = val ∧
    (s'.validationAccounts val).ownerProg = s.programId ∧
    (s'.validationAccounts val).initialized = true ∧
    (s'.validationAccounts val).extraMetas = ms ∧
    (∀ k, k ≠ val → s'.validationAccounts k = s.validationAccounts k) ∧
    s'.tokenAccounts = s.tokenAccounts ∧
    s'.mints = s.mints := by
  unfold stepInitializeExtraAccountMetaList at hOk; esplit hOk
  cases hAuth : (s.mints mint).mintAuthority with
  | none => simp [hAuth] at hOk
  | some ma =>
    simp only [hAuth] at hOk; esplit hOk; esplit hOk; esplit hOk
    rename_i _ _ hPda
    esplit hOk; injection hOk with hs'; subst hs'
    refine ⟨Classical.not_not.mp hPda, by simp [HookWorld.setVal], by simp [HookWorld.setVal],
            by simp [HookWorld.setVal], fun k hne => by simp [HookWorld.setVal, hne], rfl, rfl⟩

/-- **CPI Spec 3 (`UpdateExtraAccountMetaList`, `program/src/processor.rs:144-201`)**:
    On success, `val = s.validationPda mint` remains owned by `s.programId` with updated
    `extraMetas = ms`, framing all unrelated validation PDAs `k ≠ val` and all token accounts/mints. -/
theorem cpi_updateExtraMetas_spec {s s' : HookWorld} {val mint auth : Pubkey} {sig : Bool}
    {ms : List Pubkey} {sat : Bool}
    (hOk : stepUpdateExtraAccountMetaList s val mint auth sig ms sat = .ok s') :
    s.validationPda mint = val ∧
    (s'.validationAccounts val).ownerProg = s.programId ∧
    (s'.validationAccounts val).initialized = true ∧
    (s'.validationAccounts val).extraMetas = ms ∧
    (∀ k, k ≠ val → s'.validationAccounts k = s.validationAccounts k) ∧
    s'.tokenAccounts = s.tokenAccounts ∧
    s'.mints = s.mints := by
  unfold stepUpdateExtraAccountMetaList at hOk
  cases hAuth : (s.mints mint).mintAuthority with
  | none => simp [hAuth] at hOk
  | some ma =>
    simp only [hAuth] at hOk; esplit hOk; esplit hOk; esplit hOk
    rename_i _ _ hPda
    esplit hOk; rename_i hInit
    injection hOk with hs'; subst hs'
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hInit
    refine ⟨Classical.not_not.mp hPda,
            by simp [HookWorld.setVal, Classical.not_not.mp hInit.1],
            by simp [HookWorld.setVal]; cases h : (s.validationAccounts val).initialized <;> simp_all,
            by simp [HookWorld.setVal], fun k hne => by simp [HookWorld.setVal, hne], rfl, rfl⟩

/-- **CPI Spec 4 (`Token-2022 Transfer + invoke_execute`, `interface/src/onchain.rs:15-55`)**:
    On success, `amount` is conserved (`src' + dst' = src + dst`), both `transferring` flags are
    reset to `false`, and all unrelated token accounts `k ∉ {src, dst}` are untouched. -/
theorem cpi_transferWithHook_spec {s s' : HookWorld} {src mint dst auth val : Pubkey}
    {sig : Bool} {ex : List Pubkey} {amt : Nat}
    (hOk : stepToken2022TransferWithHook s src mint dst auth val sig ex amt = .ok s') :
    (s'.tokenAccounts src).amount = (s.tokenAccounts src).amount - amt ∧
    (s'.tokenAccounts dst).amount = (s.tokenAccounts dst).amount + amt ∧
    (s'.tokenAccounts src).transferring = false ∧
    (s'.tokenAccounts dst).transferring = false ∧
    (∀ k, k ≠ src → k ≠ dst → s'.tokenAccounts k = s.tokenAccounts k) := by
  unfold stepToken2022TransferWithHook at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  rename_i _ hMintOk _ _
  have hNe : src ≠ dst := by intro hEq; simp [hEq] at hMintOk
  have hFinish : ∀ sFinal : HookWorld,
      sFinal.tokenAccounts = (applyTransfer s src dst auth amt false).tokenAccounts →
      (sFinal.tokenAccounts src).amount = (s.tokenAccounts src).amount - amt ∧
      (sFinal.tokenAccounts dst).amount = (s.tokenAccounts dst).amount + amt ∧
      (sFinal.tokenAccounts src).transferring = false ∧
      (sFinal.tokenAccounts dst).transferring = false ∧
      (∀ k, k ≠ src → k ≠ dst → sFinal.tokenAccounts k = s.tokenAccounts k) := by
    intro sFinal hTok
    refine ⟨by rw [hTok]; simp [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok, hNe],
            by rw [hTok]; simp [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok],
            by rw [hTok]; simp [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok, hNe],
            by rw [hTok]; simp [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok],
            fun k h1 h2 => by rw [hTok]; simp [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok, h1, h2]⟩
  cases hHp : (s.mints mint).hookProgram with
  | none =>
    simp only [hHp] at hOk; injection hOk with hs'; subst hs'
    exact hFinish _ (clearTransferring_tok rfl)
  | some hp =>
    simp only [hHp] at hOk; esplit hOk
    cases hEx : stepExecute (applyTransfer s src dst auth amt true) src mint dst auth val ex amt with
    | error e => simp [hEx] at hOk
    | ok sAfter =>
      simp only [hEx] at hOk; injection hOk with hs'; subst hs'
      obtain ⟨hTokA, _, _, _, _⟩ := stepExecute_preserves_balances hEx
      exact hFinish _ (clearTransferring_tok hTokA)

/-- **CPI Spec 5 (Consolidated 3 Universal First-Principles Laws)**. -/
theorem cpi_splTransferHook_first_principles (attacker attackerAcc : Pubkey)
    (initPred : HookWorld → Prop) (hInit : ∀ s, initPred s → HookInv attacker attackerAcc s) :
    NoRiskFreeExtraction (hookEcosystem attacker attackerAcc initPred) attacker ∧
    GlobalVaultSolvency (hookEcosystem attacker attackerAcc initPred) ∧
    VaultLiveness (hookEcosystem attacker attackerAcc initPred) (fun _ => True) :=
  ⟨splTransferHook_noRiskFreeExtraction attacker attackerAcc initPred hInit,
   splTransferHook_globalVaultSolvency attacker attackerAcc initPred hInit,
   splTransferHook_vaultLiveness attacker attackerAcc initPred hInit⟩

end Solana.Protocols.SplTransferHook.CpiSpec
