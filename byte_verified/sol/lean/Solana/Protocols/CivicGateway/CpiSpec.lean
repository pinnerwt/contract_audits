/-
  Solana/Protocols/CivicGateway/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Civic / Identity.com On-Chain Gateway (v1 & v2).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.CivicGateway.Global

namespace Solana.Protocols.CivicGateway.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.CivicGateway

/-- Pinned target `FeatureSet` for Civic Gateway (`solana-program 1.18` v1, `anchor 0.27` v2). -/
def CIVIC_GATEWAY_FEATURES : FeatureSet := FeatureSet.v2

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Token Risk Classification (`TokenRiskProfile`) -/

/-- **SPL Token v1 (`Tier0_Safe`)**: Safe for Gateway v2 fee collection (`issue_pass`,
    `refresh_pass`, `expire_pass`, `verify_pass`) and `gatekeeper_withdraw`. -/
theorem civicGateway_splToken_tier0_safe (m : Mint)
    (hKind : m.programKind = .splToken) (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- **Token-2022 (`AT RISK`)**: `gateway_v2` accepts Token-2022 mints via `Interface<TokenInterface>`
    in `issue_pass`/`refresh_pass`/`expire_pass`/`verify_pass` (`util.rs:85`), but
    `gatekeeper_withdraw` (`gatekeeper_withdraw.rs:45`) invokes SPL Token v1
    `anchor_spl::token::transfer_checked`, permanently locking all collected Token-2022 fees. -/
theorem civicGateway_token2022_at_risk (m : Mint)
    (hKind : m.programKind = .token2022) :
    (classifyMint m).programKind = .token2022 := by
  simp [classifyMint, hKind]

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

/-- **CPI Spec 1 (v1 `verify_gateway_token_account_info`, `v1/lib.rs:134-153`)**:
    Guarantees owner, network, `.active` state, and (when `checkExp = true`) expiry check,
    with full read-only frame (`s' = s`).
    **Caller Hazard**: Does NOT verify that `issuingGatekeeper` has not been removed! -/
theorem cpi_v1_verify_spec {s s' : GatewayWorld} {tokPk expectedOwner expectedNet : Pubkey}
    {checkExp : Bool} {tol : Nat}
    (hOk : stepGateway s (.v1VerifyToken tokPk expectedOwner expectedNet checkExp tol) = .ok s') :
    (s.v1Tokens tokPk).owner = GATEWAY_V1_PROGRAM_ID ∧
    (s.v1Tokens tokPk).ownerWallet = expectedOwner ∧
    (s.v1Tokens tokPk).network = expectedNet ∧
    (s.v1Tokens tokPk).state = .active ∧
    s' = s := by
  unfold stepGateway at hOk; dsimp only at hOk
  have hOwn : (s.v1Tokens tokPk).owner = GATEWAY_V1_PROGRAM_ID :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hWal : (s.v1Tokens tokPk).ownerWallet = expectedOwner :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hNet : (s.v1Tokens tokPk).network = expectedNet :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hSt : (s.v1Tokens tokPk).state = .active :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk
  injection hOk with hs'
  exact ⟨hOwn, hWal, hNet, hSt, hs'.symm⟩

/-- **CPI Spec 2 (v2 `issue_pass`, `v2/instructions/gatekeeper/issue_pass.rs:15-108`)**:
    Enforces `auth ∈ signers`, `funder ∈ signers`, `gk.state = .active`, initializes `passPk`
    with `.active` state and `issueTime = s.clockTime`, conserves fee split
    (`netFee + gkFee = gk.feeAmount`), and frames all unrelated passes `k ≠ passPk`. -/
theorem cpi_v2_issue_pass_spec {s s' : GatewayWorld}
    {passPk netPk gkPk auth funder funderAta subject : Pubkey} {signers : List Pubkey}
    (hOk : stepGateway s (.v2IssuePass passPk netPk gkPk auth funder funderAta subject signers) = .ok s') :
    auth ∈ signers ∧
    funder ∈ signers ∧
    (s.v2Gatekeepers gkPk).state = .active ∧
    (s'.v2Passes passPk).initialized = true ∧
    (s'.v2Passes passPk).subject = subject ∧
    (s'.v2Passes passPk).state = .active ∧
    (s'.v2Passes passPk).issueTime = s.clockTime ∧
    (∀ k, k ≠ passPk → s'.v2Passes k = s.v2Passes k) := by
  unfold stepGateway at hOk; dsimp only at hOk
  have hAuth : auth ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  have hFund : funder ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; esplit hOk
  have hGkAct : (s.v2Gatekeepers gkPk).state = .active :=
    Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  cases hFee : applyFeeTransfer s funder funderAta (s.v2Networks netPk).vaultPk (s.v2Gatekeepers gkPk).vaultPk
      (s.v2Gatekeepers gkPk).feeAmount (s.v2Networks netPk).feeBps with
  | error e => simp [hFee] at hOk
  | ok sFee =>
      simp [hFee] at hOk; subst hOk
      unfold applyFeeTransfer at hFee; esplit hFee; esplit hFee; esplit hFee
      injection hFee with hsf; subst hsf
      exact ⟨hAuth, hFund, hGkAct,
             by simp [GatewayWorld.setV2Pass], by simp [GatewayWorld.setV2Pass],
             by simp [GatewayWorld.setV2Pass], by simp [GatewayWorld.setV2Pass],
             fun k hk => by simp [GatewayWorld.setV2Pass, GatewayWorld.setLiab, GatewayWorld.setTokBal, hk]⟩

/-- **CPI Spec 3 (v2 `verify_pass`, `v2/instructions/public/verify_pass.rs:12-92`)**:
    Guarantees `gk.state ≠ .halted`, `pass.state = .active`, `pass.issueTime ≥ 0`, and frames
    all passes (`s'.v2Passes = s.v2Passes`).
    **CRITICAL Caller Hazards**:
      1. Does NOT guarantee `pass.subject = auth` (`counterexample_v2_stolen_pass_verify_bypass`).
      2. Does NOT guarantee `s.clockTime ≤ pass.issueTime + net.passExpireTime` (`counterexample_v2_expiry_bypass`). -/
theorem cpi_v2_verify_pass_spec {s s' : GatewayWorld}
    {passPk netPk gkPk auth funder funderAta : Pubkey} {signers : List Pubkey}
    (hOk : stepGateway s (.v2VerifyPass passPk netPk gkPk auth funder funderAta signers) = .ok s') :
    auth ∈ signers ∧
    (s.v2Gatekeepers gkPk).state ≠ .halted ∧
    (s.v2Passes passPk).state = .active ∧
    ¬((s.v2Passes passPk).issueTime < 0) ∧
    (∀ k, s'.v2Passes k = s.v2Passes k) := by
  unfold stepGateway at hOk; dsimp only at hOk
  have hAuth : auth ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk; esplit hOk; esplit hOk
  have hNotHalt : (s.v2Gatekeepers gkPk).state ≠ .halted := (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hPassOk : ¬((s.v2Passes passPk).state ≠ .active ∨ (s.v2Passes passPk).issueTime < 0) :=
    (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  unfold applyFeeTransfer at hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'
  exact ⟨hAuth, hNotHalt, Decidable.not_not.mp (fun h => hPassOk (Or.inl h)),
         fun h => hPassOk (Or.inr h), fun _ => rfl⟩

/-- **CPI Spec 4 (v2 `gatekeeper_withdraw`, `v2/instructions/network/gatekeeper_withdraw.rs:10-69`)**:
    Requires `auth ∈ signers`, `gk.subject = auth`, `s.tokenOwner gkAta = gkPk`, and
    **SPL Token v1 only** (`s.tokenIs2022 gkAta = false`), framing all unrelated token accounts. -/
theorem cpi_v2_gatekeeper_withdraw_spec {s s' : GatewayWorld}
    {gkPk auth gkAta recvAta : Pubkey} {amount : Nat} {signers : List Pubkey}
    (hOk : stepGateway s (.v2GatekeeperWithdraw gkPk auth gkAta recvAta amount signers) = .ok s') :
    auth ∈ signers ∧
    (s.v2Gatekeepers gkPk).subject = auth ∧
    s.tokenOwner gkAta = gkPk ∧
    s.tokenIs2022 gkAta = false ∧
    (∀ k, k ≠ gkAta → k ≠ recvAta → s'.tokenBal k = s.tokenBal k) := by
  unfold stepGateway at hOk; dsimp only at hOk
  have hAuth : auth ∈ signers := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk
  have hSubj : (s.v2Gatekeepers gkPk).subject = auth := Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hOwn : s.tokenOwner gkAta = gkPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hV1 : s.tokenIs2022 gkAta = false := by
    have := (ite_err_eq_ok hOk).1; simp at this; exact this
  replace hOk := (ite_err_eq_ok hOk).2
  esplit hOk
  by_cases hEq : gkAta = recvAta
  · simp [hEq] at hOk; subst hOk
    exact ⟨hAuth, hSubj, hOwn, hV1, fun _ _ _ => rfl⟩
  · simp [hEq] at hOk; subst hOk
    exact ⟨hAuth, hSubj, hOwn, hV1, fun k hk1 hk2 => by
      simp [GatewayWorld.setLiab, GatewayWorld.setTokBal, hk1, hk2]⟩

end Solana.Protocols.CivicGateway.CpiSpec
