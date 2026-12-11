/-
  Solana/Protocols/GmxSolana/ProxyGlobal.lean — Formal Verification of GMX Solana
  (`evm-proxy` PR #542 + `treasury` + `callback` + `gt-incentive`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.GmxSolana

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk

def EVM_PROXY_PROGRAM_ID : Pubkey := 4774
def GMSOL_STORE_PROGRAM_ID : Pubkey := 1001
def EXECUTION_WINDOW_SECONDS : Nat := 3600
def PROXY_VERSION : Nat := 1
def CONFIG_VERSION : Nat := 1
/-- EIP-2 secp256k1 half group order `(n - 1) / 2` (`crates/evm-proxy-intent/src/signature.rs:8-11`). -/
def SECP256K1_HALF_ORDER : Nat :=
  0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0

abbrev EvmAddress := Nat
abbrev ChainId := Nat
abbrev GenesisHash := Nat
abbrev Secp256k1Oracle := Nat → Nat → Nat → Nat → Option EvmAddress

/-- `crates/evm-proxy-intent/src/lib.rs:39-48` -/
structure Eip712Domain where
  program     : Pubkey
  store       : Pubkey
  genesisHash : GenesisHash
  chainId     : ChainId
  deriving DecidableEq, Repr, Inhabited

structure EvmSignature where
  r          : Nat
  s          : Nat
  recoveryId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `crates/evm-proxy-intent/src/signature.rs:22-36`: rejects `recoveryId > 1`, `s = 0`, high-`s`. -/
def recoverSigner (oracle : Secp256k1Oracle) (digest : Nat) (sig : EvmSignature) : Option EvmAddress :=
  if sig.recoveryId > 1 then none
  else if sig.s == 0 || sig.s > SECP256K1_HALF_ORDER then none
  else oracle digest sig.recoveryId sig.r sig.s

/-- `crates/evm-proxy-intent/src/lib.rs:121-127` -/
def isWithinExecutionWindow (now : Int) (deadline : Nat) : Bool :=
  if now < 0 then false
  else decide (now.toNat ≤ deadline ∧ deadline - now.toNat ≤ EXECUTION_WINDOW_SECONDS)

/-- `programs/evm-proxy/src/lib.rs:129-146` -/
structure ProxyAccount where
  version      : Nat
  bump         : Nat
  evmAddress   : EvmAddress
  nextNonce    : Nat
  gtQuotaSpent : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `programs/evm-proxy/src/lib.rs:249-282` -/
structure ProxyConfig where
  version       : Nat
  bump          : Nat
  paused        : Bool
  store         : Pubkey
  genesisHash   : GenesisHash
  admin         : Pubkey
  nextAdmin     : Option Pubkey
  allowedChains : List ChainId
  gtVerifier    : Option Pubkey
  srVerifier    : Option Pubkey
  vault         : Option Pubkey
  deriving DecidableEq, Repr, Inhabited

def ProxyConfig.isGtBuybackConfigured (c : ProxyConfig) : Bool :=
  c.gtVerifier.isSome && c.srVerifier.isSome && c.vault.isSome

/-- `programs/evm-proxy/src/lib.rs:177-184`: `Proxy::consume_next_nonce`. -/
def ProxyAccount.consumeNextNonce (p : ProxyAccount) (nonce : Nat) : Option ProxyAccount :=
  if nonce != p.nextNonce then none
  else if nonce ≥ MAX_U64 then none
  else some { p with nextNonce := nonce + 1 }

/-- `programs/evm-proxy/src/lib.rs:191-197`: `Proxy::add_gt_quota_spent`. -/
def ProxyAccount.addGtQuotaSpent (p : ProxyAccount) (amount : Nat) : Option ProxyAccount :=
  if p.gtQuotaSpent + amount > MAX_U64 then none
  else some { p with gtQuotaSpent := p.gtQuotaSpent + amount }

/-- `programs/evm-proxy/src/intent_verifier.rs:10-39` -/
def consumeIntent
    (oracle : Secp256k1Oracle) (digestFn : Eip712Domain → Nat → Nat)
    (cfg : ProxyConfig) (proxy : ProxyAccount)
    (chainId : ChainId) (intentHash : Nat) (nonce : Nat) (deadline : Nat) (now : Int)
    (sig : EvmSignature) : Option ProxyAccount :=
  if cfg.version != CONFIG_VERSION || proxy.version != PROXY_VERSION then none
  else if cfg.paused then none
  else if !(cfg.allowedChains.contains chainId) then none
  else if !(isWithinExecutionWindow now deadline) then none
  else if recoverSigner oracle
      (digestFn ⟨EVM_PROXY_PROGRAM_ID, cfg.store, cfg.genesisHash, chainId⟩ intentHash) sig
      != some proxy.evmAddress then none
  else proxy.consumeNextNonce nonce

structure EvmProxyState where
  config  : ProxyConfig
  proxies : Pubkey → Option ProxyAccount
  tokens  : TokenState

/-- `programs/evm-proxy/src/lib.rs:918-983`: `withdraw` (legacy SPL Token `Program<'info, Token>`). -/
def execWithdraw
    (oracle : Secp256k1Oracle) (digestFn : Eip712Domain → Nat → Nat)
    (s : EvmProxyState) (proxyPk mintPk recipientPk srcAta dstAta : Pubkey)
    (chainId : ChainId) (amount decimals nonce deadline : Nat) (now : Int)
    (sig : EvmSignature) (intentHash : Nat) : Option EvmProxyState :=
  if amount == 0 || recipientPk == proxyPk then none
  else
    match s.proxies proxyPk, s.tokens.mints mintPk, s.tokens.accounts srcAta, s.tokens.accounts dstAta with
    | some proxy, some mint, some src, some dst =>
      if mint.programKind != .splToken || mint.decimals != decimals then none
      else if src.mint != mintPk || src.owner != proxyPk || src.amount < amount then none
      else if dst.mint != mintPk || dst.owner != recipientPk || srcAta == dstAta then none
      else
        match consumeIntent oracle digestFn s.config proxy chainId intentHash nonce deadline now sig with
        | none => none
        | some proxy' =>
          let src' := { src with amount := src.amount - amount }
          let dst' := { dst with amount := dst.amount + amount }
          some { s with
            proxies := fun k => if k = proxyPk then some proxy' else s.proxies k
            tokens := (s.tokens.setAccount srcAta src').setAccount dstAta dst' }
    | _, _, _, _ => none

/-- `programs/evm-proxy/src/lib.rs:1200-1278`: `request_gt_buyback` state transition. -/
def execRequestGtBuyback
    (oracle : Secp256k1Oracle) (digestFn : Eip712Domain → Nat → Nat)
    (s : EvmProxyState) (proxyPk : Pubkey)
    (gtVerifierMeta srVerifierMeta : AccountMeta) (vaultPk : Pubkey)
    (chainId : ChainId) (amount decimals storeGtDecimals nonce deadline : Nat) (now : Int)
    (sig : EvmSignature) (intentHash : Nat) : Option EvmProxyState :=
  if amount == 0 || decimals != storeGtDecimals then none
  else if !s.config.isGtBuybackConfigured then none
  else if !gtVerifierMeta.isSigner || !srVerifierMeta.isSigner then none
  else if s.config.gtVerifier != some gtVerifierMeta.pubkey then none
  else if s.config.srVerifier != some srVerifierMeta.pubkey then none
  else if s.config.vault != some vaultPk then none
  else
    match s.proxies proxyPk with
    | none => none
    | some proxy =>
      match consumeIntent oracle digestFn s.config proxy chainId intentHash nonce deadline now sig with
      | none => none
      | some proxy1 =>
        match proxy1.addGtQuotaSpent amount with
        | none => none
        | some proxy2 =>
          some { s with proxies := fun k => if k = proxyPk then some proxy2 else s.proxies k }

/-- `programs/treasury/src/states/gt_bank.rs:15-27` (single-token slice for solvency analysis). -/
structure GtBankSlice where
  recordedBalance      : Nat
  vaultActualBalance   : Nat
  remainingConfirmedGt : Nat
  isConfirmed          : Bool
  mint                 : Mint
  deriving DecidableEq, Repr, Inhabited

/-- `programs/treasury/src/instructions/treasury.rs:376-431`: `unchecked_deposit_to_treasury_vault`.
    Records gross `gtAmount` without measuring post-transfer balance delta (`post - pre`). -/
def treasuryDepositToGtBank (b : GtBankSlice) (gtAmount : Nat) : Option GtBankSlice :=
  if b.recordedBalance + gtAmount > MAX_U64 then none
  else
    let fee :=
      match b.mint.programKind, b.mint.extensions.transferFee with
      | .token2022, some cfg => calculateTransferFee cfg gtAmount
      | _, _ => 0
    some { b with
      recordedBalance := b.recordedBalance + gtAmount
      vaultActualBalance := b.vaultActualBalance + (gtAmount - fee) }

/-- `programs/treasury/src/instructions/gt_bank.rs:196-227`: `SyncGtBank::invoke_unchecked`. -/
def treasurySyncGtBankV2 (b : GtBankSlice) : Option (GtBankSlice × Nat) :=
  if b.vaultActualBalance < b.recordedBalance then none
  else if b.vaultActualBalance - b.recordedBalance == 0 then none
  else
    let delta := b.vaultActualBalance - b.recordedBalance
    some ({ b with vaultActualBalance := b.vaultActualBalance - delta }, delta)

/-- `programs/treasury/src/instructions/gt_bank.rs:496-596`: `CompleteGtExchangeV2::execute`. -/
def treasuryCompleteGtExchangeV2 (b : GtBankSlice) (gtAmount : Nat) : Option (GtBankSlice × Nat) :=
  if !b.isConfirmed || gtAmount == 0 || b.remainingConfirmedGt < gtAmount then none
  else if (b.recordedBalance * gtAmount) / b.remainingConfirmedGt > b.vaultActualBalance then none
  else
    let payout := (b.recordedBalance * gtAmount) / b.remainingConfirmedGt
    some ({ b with
      recordedBalance := b.recordedBalance - payout
      vaultActualBalance := b.vaultActualBalance - payout
      remainingConfirmedGt := b.remainingConfirmedGt - gtAmount }, payout)

/-- `programs/callback/src/instructions/action_callback.rs:13-18` -/
def verifyCallbackCaller (pdaDerive : Pubkey → Nat → Pubkey) (authority : AccountMeta)
    (bump : Nat) : Bool :=
  authority.isSigner && (authority.pubkey == pdaDerive GMSOL_STORE_PROGRAM_ID bump)

/-! ### Security Invariants & Concrete Counterexamples -/

/-- **SPO-2 (EIP-2 Signature Malleability Immunity)** -/
theorem evmProxy_recoverSigner_rejects_high_s
    (oracle : Secp256k1Oracle) (digest : Nat) (sig : EvmSignature)
    (hHigh : sig.s = 0 ∨ sig.s > SECP256K1_HALF_ORDER) :
    recoverSigner oracle digest sig = none := by
  unfold recoverSigner
  split
  · rfl
  · rcases hHigh with h0 | hgt
    · simp [h0]
    · simp [hgt]

/-- **SPO-2 (Recovery ID Canonicalization)** -/
theorem evmProxy_recoverSigner_rejects_bad_recovery_id
    (oracle : Secp256k1Oracle) (digest : Nat) (sig : EvmSignature)
    (hBad : sig.recoveryId > 1) :
    recoverSigner oracle digest sig = none := by
  unfold recoverSigner; simp [hBad]

theorem consumeIntent_post
    {oracle : Secp256k1Oracle} {digestFn : Eip712Domain → Nat → Nat}
    {cfg : ProxyConfig} {proxy proxy' : ProxyAccount}
    {chainId intentHash nonce deadline : Nat} {now : Int} {sig : EvmSignature}
    (h : consumeIntent oracle digestFn cfg proxy chainId intentHash nonce deadline now sig = some proxy') :
    nonce = proxy.nextNonce ∧ proxy' = { proxy with nextNonce := nonce + 1 } := by
  unfold consumeIntent at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  unfold ProxyAccount.consumeNextNonce at h
  split at h; · cases h
  split at h; · cases h
  rename_i _ _ _ _ _ hEq _
  have hN : nonce = proxy.nextNonce := by simpa using hEq
  cases h; exact ⟨hN, rfl⟩

/-- **SPO-3 (Strict Replay Immunity)** -/
theorem evmProxy_replay_impossible
    {oracle : Secp256k1Oracle} {digestFn : Eip712Domain → Nat → Nat}
    {cfg : ProxyConfig} {proxy proxy' : ProxyAccount}
    {chainId intentHash nonce deadline : Nat} {now now2 : Int} {sig : EvmSignature}
    (h1 : consumeIntent oracle digestFn cfg proxy chainId intentHash nonce deadline now sig = some proxy') :
    proxy'.nextNonce = nonce + 1 ∧
    consumeIntent oracle digestFn cfg proxy' chainId intentHash nonce deadline now2 sig = none := by
  obtain ⟨_, rfl⟩ := consumeIntent_post h1
  refine ⟨rfl, ?_⟩
  unfold consumeIntent
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  unfold ProxyAccount.consumeNextNonce
  have hNe : (nonce != nonce + 1) = true := by simp
  simp [hNe]

/-- **SPO-3 (EIP-712 Domain Separation)** -/
theorem evmProxy_domain_separation (d1 d2 : Eip712Domain)
    (hDiff : d1.program ≠ d2.program ∨ d1.store ≠ d2.store ∨
             d1.genesisHash ≠ d2.genesisHash ∨ d1.chainId ≠ d2.chainId) :
    d1 ≠ d2 := by
  intro hEq; subst hEq; simp at hDiff

/-- **SPO-4 & SPO-7 (`withdraw` Conservation & Self-Transfer Rejection)** -/
theorem evmProxy_withdraw_conserves_tokens
    {oracle : Secp256k1Oracle} {digestFn : Eip712Domain → Nat → Nat}
    {s s' : EvmProxyState} {proxyPk mintPk recipientPk srcAta dstAta : Pubkey}
    {chainId amount decimals nonce deadline : Nat} {now : Int}
    {sig : EvmSignature} {intentHash : Nat}
    (h : execWithdraw oracle digestFn s proxyPk mintPk recipientPk srcAta dstAta
           chainId amount decimals nonce deadline now sig intentHash = some s') :
    amount > 0 ∧ recipientPk ≠ proxyPk ∧
    (∃ mint, s.tokens.mints mintPk = some mint ∧ isSafeMint mint) ∧
    (∃ src dst src' dst',
      s.tokens.accounts srcAta = some src ∧ s.tokens.accounts dstAta = some dst ∧
      s'.tokens.accounts srcAta = some src' ∧ s'.tokens.accounts dstAta = some dst' ∧
      src'.amount + dst'.amount = src.amount + dst.amount) := by
  unfold execWithdraw at h
  split at h; · cases h
  rename_i hNonEmpty
  have hAmtPos : amount > 0 := by
    have : amount ≠ 0 := by intro h0; apply hNonEmpty; simp [h0]
    omega
  have hRecNe : recipientPk ≠ proxyPk := by
    intro heq; apply hNonEmpty; simp [heq]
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
          rename_i hMintOk hSrcOk hDstOk
          cases hc : consumeIntent oracle digestFn s.config proxy chainId intentHash nonce deadline now sig with
          | none => rw [hc] at h; cases h
          | some proxy' =>
            rw [hc] at h; dsimp only at h; cases h
            have hKind : mint.programKind = .splToken := by
              cases hk : mint.programKind <;> simp [hk] at hMintOk ⊢
            have hGe : src.amount ≥ amount := by
              cases hlt : decide (src.amount < amount)
              · exact Nat.le_of_not_lt (of_decide_eq_false hlt)
              · simp [hlt] at hSrcOk
            have hNePub : srcAta ≠ dstAta := by
              intro heq; apply hDstOk; simp [heq]
            refine ⟨hAmtPos, hRecNe, ⟨mint, rfl, Or.inl hKind⟩,
              ⟨src, dst, { src with amount := src.amount - amount },
               { dst with amount := dst.amount + amount },
               rfl, rfl, by simp [TokenState.setAccount, hNePub],
               by simp [TokenState.setAccount], by dsimp only; omega⟩⟩

/-- **SPO-1 & SPO-5 (`request_gt_buyback` Dual-Verifier Authorization & Quota Monotonicity)** -/
theorem evmProxy_requestGtBuyback_authorized
    {oracle : Secp256k1Oracle} {digestFn : Eip712Domain → Nat → Nat}
    {s s' : EvmProxyState} {proxyPk vaultPk : Pubkey}
    {gtV srV : AccountMeta} {chainId amount decimals storeDec nonce deadline : Nat}
    {now : Int} {sig : EvmSignature} {intentHash : Nat}
    (h : execRequestGtBuyback oracle digestFn s proxyPk gtV srV vaultPk
           chainId amount decimals storeDec nonce deadline now sig intentHash = some s') :
    amount > 0 ∧ gtV.isSigner = true ∧ srV.isSigner = true ∧
    s.config.gtVerifier = some gtV.pubkey ∧ s.config.srVerifier = some srV.pubkey ∧
    s.config.vault = some vaultPk ∧
    (∃ p p', s.proxies proxyPk = some p ∧ s'.proxies proxyPk = some p' ∧
      p'.gtQuotaSpent = p.gtQuotaSpent + amount) := by
  unfold execRequestGtBuyback at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hAmt _ hSig hGt hSr hV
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
        have hAmtPos : amount > 0 := by
          have : amount ≠ 0 := by intro h0; apply hAmt; simp [h0]
          omega
        have hSigners : gtV.isSigner = true ∧ srV.isSigner = true := by
          cases h1 : gtV.isSigner <;> cases h2 : srV.isSigner <;> simp_all
        obtain ⟨_, hp1⟩ := consumeIntent_post hc
        have hP2 : p2.gtQuotaSpent = p1.gtQuotaSpent + amount := by
          unfold ProxyAccount.addGtQuotaSpent at hq
          split at hq; · cases hq
          cases hq; rfl
        refine ⟨hAmtPos, hSigners.1, hSigners.2, by simpa using hGt, by simpa using hSr,
          by simpa using hV, p, p2, rfl, by simp, ?_⟩
        rw [hP2, hp1]

/-- **SPO-1 (`callback` Caller Authorization)** -/
theorem callback_rejects_untrusted_caller
    (pdaDerive : Pubkey → Nat → Pubkey) (authority : AccountMeta) (bump : Nat)
    (hUntrusted : authority.isSigner = false ∨ authority.pubkey ≠ pdaDerive GMSOL_STORE_PROGRAM_ID bump) :
    verifyCallbackCaller pdaDerive authority bump = false := by
  unfold verifyCallbackCaller
  rcases hUntrusted with hns | hne
  · simp [hns]
  · simp [hne]

/-- **SPO-7 (`treasury` Safe-Mint Solvency Preservation)** -/
theorem treasury_gtBank_safeMint_deposit_preserves_solvency
    {b b' : GtBankSlice} {gtAmount : Nat}
    (hSafe : isSafeMint b.mint) (hSolv : b.recordedBalance ≤ b.vaultActualBalance)
    (hDep : treasuryDepositToGtBank b gtAmount = some b') :
    b'.recordedBalance ≤ b'.vaultActualBalance := by
  unfold treasuryDepositToGtBank at hDep
  split at hDep; · cases hDep
  cases hDep
  rcases hSafe with hSpl | hT22
  · simp [hSpl]; omega
  · rcases hT22 with ⟨hNoFee, _, _, _⟩
    simp [hNoFee]; omega

/-- **SPO-7 (`treasury` Claim Solvency Preservation)** -/
theorem treasury_gtBank_claim_preserves_solvency
    {b b' : GtBankSlice} {gtAmount payout : Nat}
    (hSolv : b.recordedBalance ≤ b.vaultActualBalance)
    (hClaim : treasuryCompleteGtExchangeV2 b gtAmount = some (b', payout)) :
    b'.recordedBalance ≤ b'.vaultActualBalance := by
  unfold treasuryCompleteGtExchangeV2 at hClaim
  split at hClaim; · cases hClaim
  split at hClaim; · cases hClaim
  cases hClaim; simp only; omega

/--
  **CONCRETE COUNTEREXAMPLE (Finding 1 — `treasury/src/instructions/treasury.rs:406-417`)**:
  `DepositToTreasuryVault` accepts Token-2022 (`TokenInterface`) and records gross `gt_amount`
  without measuring post-transfer balance delta (`post - pre`).
  With a 1% Token-2022 `TransferFeeConfig` (`feeBps = 100, maxFee = 1000`), depositing `1000`:
    1. `gt_bank.recordedBalance = 1000 > 990 = gt_bank_vault.amount` (insolvent!)
    2. `sync_gt_bank_v2` (`gt_bank.rs:204-206`) permanently fails (`NotEnoughTokenAmount`)
    3. Final `complete_gt_exchange_v2` (`gt_bank.rs:535-590`) reverts (`InsufficientFunds`).
-/
theorem treasury_token2022_transferFee_shortfall_counterexample :
    let feeMint : Mint := {
      programKind := .token2022, mintAuthority := none, freezeAuthority := none,
      supply := 1000000, decimals := 6, isInitialized := true,
      extensions := { transferFee := some { feeBps := 100, maxFee := 1000 } }
    }
    let b0 : GtBankSlice := {
      recordedBalance := 0, vaultActualBalance := 0,
      remainingConfirmedGt := 100, isConfirmed := true, mint := feeMint
    }
    ∃ b1,
      treasuryDepositToGtBank b0 1000 = some b1 ∧
      b1.vaultActualBalance < b1.recordedBalance ∧
      treasurySyncGtBankV2 b1 = none ∧
      treasuryCompleteGtExchangeV2 b1 100 = none := by
  refine ⟨{
    recordedBalance := 1000, vaultActualBalance := 990,
    remainingConfirmedGt := 100, isConfirmed := true,
    mint := {
      programKind := .token2022, mintAuthority := none, freezeAuthority := none,
      supply := 1000000, decimals := 6, isInitialized := true,
      extensions := { transferFee := some { feeBps := 100, maxFee := 1000 } }
    }
  }, by decide, by decide, by decide, by decide⟩

end Solana.Protocols.GmxSolana
