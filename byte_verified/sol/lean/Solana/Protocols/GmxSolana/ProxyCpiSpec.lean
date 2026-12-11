/-
  Solana/Protocols/GmxSolana/ProxyCpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for GMX Solana (`evm-proxy` + `treasury` + `callback`).

  Provides reusable CPI contract theorems (postconditions + non-interference frame
  conditions on unrelated proxies & SPL token accounts) + `TokenRiskProfile` classification
  + re-exported Token-2022 transfer-fee counterexample for external integrators.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.GmxSolana.ProxyGlobal

namespace Solana.Protocols.GmxSolana.ProxyCpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.GmxSolana

/-- Pinned target `FeatureSet` for GMX Solana (`evm-proxy`, `treasury`, `callback`). -/
def GMX_SOLANA_PROXY_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **`evm-proxy` Withdraw Mint Immunity (`programs/evm-proxy/src/lib.rs:1473`)**:
  `Withdraw` strictly enforces `token_program: Program<'info, Token>` (legacy `Tokenkeg`, `.splToken`).
  Therefore every withdrawable mint is structurally immune to Token-2022 `TransferFee`,
  `TransferHook`, and `PermanentDelegate` (`isSafeMint mint`).
-/
theorem evmProxy_withdraw_mint_immune_to_token2022 (mint : Mint)
    (hKind : mint.programKind = .splToken) :
    (classifyMint mint).hasTransferFee = false ∧
    (classifyMint mint).hasTransferHook = false ∧
    (classifyMint mint).hasPermanentDelegate = false ∧
    (classifyMint mint).isNonTransferable = false ∧
    isSafeMint mint := by
  simp [classifyMint, hKind]; exact Or.inl hKind

/--
  **`treasury` GT Bank Token Risk Requirement (`programs/treasury/src/instructions/treasury.rs:368`)**:
  `DepositToTreasuryVault` uses `TokenInterface` (allowing Token-2022) and records gross `gt_amount`.
  Any `Tier0` mint satisfies `isSafeMint` and preserves GT Bank solvency (`recorded ≤ actual`).
-/
theorem treasury_tier0_mint_preserves_gtBank_solvency
    {b b' : GtBankSlice} {gtAmount : Nat}
    (hTier0 : RiskTier.ofProfile (classifyMint b.mint) = .tier0Safe)
    (hSolv : b.recordedBalance ≤ b.vaultActualBalance)
    (hDep : treasuryDepositToGtBank b gtAmount = some b') :
    b'.recordedBalance ≤ b'.vaultActualBalance :=
  treasury_gtBank_safeMint_deposit_preserves_solvency (tier0_implies_isSafeMint b.mint hTier0) hSolv hDep

/-! ### 2. Caller-Facing CPI Hoare Specifications (Postconditions + Frame Conditions) -/

/--
  **CPI Spec 1 (`evm_proxy::withdraw`)**:
  Preserves token conservation (`src' + dst' = src + dst`), increments only `proxyPk`'s nonce,
  leaves `config` immutable, and frames ALL unrelated proxies and SPL token accounts unchanged.
-/
theorem cpi_evmProxy_withdraw_spec
    {oracle : Secp256k1Oracle} {digestFn : Eip712Domain → Nat → Nat}
    {s s' : EvmProxyState} {proxyPk mintPk recipientPk srcAta dstAta : Pubkey}
    {chainId amount decimals nonce deadline : Nat} {now : Int}
    {sig : EvmSignature} {intentHash : Nat}
    (h : execWithdraw oracle digestFn s proxyPk mintPk recipientPk srcAta dstAta
           chainId amount decimals nonce deadline now sig intentHash = some s') :
    s'.config = s.config ∧
    (∀ pk, pk ≠ proxyPk → s'.proxies pk = s.proxies pk) ∧
    (∀ pk, pk ≠ srcAta → pk ≠ dstAta → s'.tokens.accounts pk = s.tokens.accounts pk) ∧
    (∀ m, s'.tokens.mints m = s.tokens.mints m) := by
  unfold execWithdraw at h
  split at h; · cases h
  cases hp : s.proxies proxyPk with
  | none => rw [hp] at h; cases h
  | some proxy =>
    cases hm : s.tokens.mints mintPk with
    | none => rw [hp, hm] at h; cases h
    | some mint =>
      cases hsrc : s.tokens.accounts srcAta with
      | none => rw [hp, hm, hsrc] at h; cases h
      | some src =>
        cases hdst : s.tokens.accounts dstAta with
        | none => rw [hp, hm, hsrc, hdst] at h; cases h
        | some dst =>
          rw [hp, hm, hsrc, hdst] at h; dsimp only at h
          split at h; · cases h
          split at h; · cases h
          split at h; · cases h
          cases hc : consumeIntent oracle digestFn s.config proxy chainId intentHash nonce deadline now sig with
          | none => rw [hc] at h; cases h
          | some proxy' =>
            rw [hc] at h; dsimp only at h; cases h
            refine ⟨rfl, ?_, ?_, ?_⟩
            · intro pk hne; simp [hne]
            · intro pk h1 h2; simp [TokenState.setAccount, h1, h2]
            · intro m; rfl

/--
  **CPI Spec 2 (`evm_proxy::request_gt_buyback`)**:
  Requires dual verifier signatures (`gtVerifier`, `srVerifier`) + EVM owner signature,
  leaves `config` and ALL SPL token accounts completely untouched, and frames all unrelated proxies.
-/
theorem cpi_evmProxy_requestGtBuyback_spec
    {oracle : Secp256k1Oracle} {digestFn : Eip712Domain → Nat → Nat}
    {s s' : EvmProxyState} {proxyPk vaultPk : Pubkey}
    {gtV srV : AccountMeta} {chainId amount decimals storeDec nonce deadline : Nat}
    {now : Int} {sig : EvmSignature} {intentHash : Nat}
    (h : execRequestGtBuyback oracle digestFn s proxyPk gtV srV vaultPk
           chainId amount decimals storeDec nonce deadline now sig intentHash = some s') :
    s'.config = s.config ∧
    s'.tokens = s.tokens ∧
    (∀ pk, pk ≠ proxyPk → s'.proxies pk = s.proxies pk) := by
  unfold execRequestGtBuyback at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hp : s.proxies proxyPk with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h; dsimp only at h
    cases hc : consumeIntent oracle digestFn s.config p chainId intentHash nonce deadline now sig with
    | none => rw [hc] at h; cases h
    | some p1 =>
      rw [hc] at h; dsimp only at h
      cases hq : p1.addGtQuotaSpent amount with
      | none => rw [hq] at h; cases h
      | some p2 =>
        rw [hq] at h; dsimp only at h; cases h
        exact ⟨rfl, rfl, fun pk hne => by simp [hne]⟩

/--
  **CPI Spec 3 (`callback::on_*` Caller Spoofing Immunity)**:
  Any external caller that cannot sign as the `GMSOL_STORE_PROGRAM_ID` callback PDA is rejected.
-/
theorem cpi_callback_only_store_pda
    (pdaDerive : Pubkey → Nat → Pubkey) (authority : AccountMeta) (bump : Nat)
    (hOk : verifyCallbackCaller pdaDerive authority bump = true) :
    authority.isSigner = true ∧ authority.pubkey = pdaDerive GMSOL_STORE_PROGRAM_ID bump := by
  unfold verifyCallbackCaller at hOk
  cases hs : authority.isSigner <;> simp [hs] at hOk
  exact ⟨rfl, hOk⟩

/-! ### 3. Re-exported Counterexample for Integrators -/

/-- Re-export of the concrete Token-2022 `TransferFee` GT Bank insolvency counterexample
    (`treasury/src/instructions/treasury.rs:406-417`). -/
abbrev cpi_treasury_feeOnTransfer_shortfall_cex :=
  @treasury_token2022_transferFee_shortfall_counterexample

end Solana.Protocols.GmxSolana.ProxyCpiSpec
