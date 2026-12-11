/-
  Solana/Protocols/NearOmniBridge/Global.lean — Formal Security Verification of NEAR Omni Bridge
  Program: `bridge_token_factory/src/` (v0.2.9, Anchor 0.32.1)
  NOTE: Workspace `solana/Cargo.toml:6` sets `[profile.release] overflow-checks = true`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.NearOmniBridge
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
/-! ### Part 1: Constants, Errors, Config & Admin Authority (`constants.rs`, `error.rs`, `config.rs`) -/
def USED_NONCES_PER_ACCOUNT : Nat := 1024
def MAX_ALLOWED_DECIMALS : Nat := 9
def SOLANA_OMNI_BRIDGE_CHAIN_ID : Nat := 2
def INIT_TRANSFER_PAUSED : Nat := 1
def FINALIZE_TRANSFER_PAUSED : Nat := 2
def ALL_PAUSED : Nat := 3
def SOL_MINT_SENTINEL : Pubkey := 0
inductive BridgeError where
  | invalidArgs | signatureVerificationFailed | malleableSignature | nonceAlreadyUsed
  | invalidBridgedToken | invalidFee | paused | unauthorized | amountOverflow
  | insufficientFunds | tokenError (e : TokenError)
  deriving DecidableEq, Repr
abbrev BridgeResult (α : Type) := Except BridgeError α
private theorem ite_err_eq_ok {α ε : Type} {P : Prop} [Decidable P] {e : ε} {r : Except ε α} {x : α}
    (h : (if P then Except.error e else r) = Except.ok x) : ¬ P ∧ r = Except.ok x := by
  by_cases hp : P
  · simp [hp] at h
  · simp [hp] at h; exact ⟨hp, h⟩
/-- `state/config.rs:20-29` — On-chain `Config` PDA (`seeds = [b"config"]`). -/
structure BridgeConfig where
  admin : Pubkey
  pausableAdmin : Pubkey
  metadataAdmin : Pubkey
  derivedNearBridgeAddress : Nat
  maxUsedNonce : Nat
  paused : Nat
  deriving DecidableEq, Repr, Inhabited
/-- `instructions/admin/pause.rs:19-28` & `change_config.rs:16-38` -/
def execPause (cfg : BridgeConfig) (signer : Pubkey) : BridgeResult BridgeConfig :=
  if signer ≠ cfg.pausableAdmin ∧ signer ≠ cfg.admin then .error .unauthorized else .ok { cfg with paused := ALL_PAUSED }
def execUnpause (cfg : BridgeConfig) (signer : Pubkey) (newPaused : Nat) : BridgeResult BridgeConfig :=
  if signer ≠ cfg.admin then .error .unauthorized else .ok { cfg with paused := newPaused }
def execSetAdmin (cfg : BridgeConfig) (signer newAdmin : Pubkey) : BridgeResult BridgeConfig :=
  if signer ≠ cfg.admin then .error .unauthorized else .ok { cfg with admin := newAdmin }
/-- **Theorem 1 (`pause.rs:19`, `change_config.rs:16`)**: Unauthorized signers cannot mutate `Config`. -/
theorem admin_authority_sound (cfg : BridgeConfig) (signer newAdmin : Pubkey) (newPaused : Nat)
    (hNeAdmin : signer ≠ cfg.admin) (hNePause : signer ≠ cfg.pausableAdmin) :
    execPause cfg signer = .error .unauthorized ∧
    execUnpause cfg signer newPaused = .error .unauthorized ∧
    execSetAdmin cfg signer newAdmin = .error .unauthorized := by
  simp [execPause, execUnpause, execSetAdmin, hNeAdmin, hNePause]
/-! ### Part 2: Signature Verification, Decimals Cap & Nonce Bitmap (`state/message/`, `used_nonces.rs`) -/
structure Secp256k1Sig where
  isHighS : Bool
  recoveredPubkey : Option Nat
  deriving DecidableEq, Repr, Inhabited
/-- `state/message/mod.rs:24-47` — Exact 1:1 `SignedPayload::verify_signature`. -/
def verifySignature (sig : Secp256k1Sig) (expectedPubkey : Nat) : BridgeResult Unit :=
  if sig.isHighS then .error .malleableSignature
  else match sig.recoveredPubkey with
  | none => .error .signatureVerificationFailed
  | some pk => if pk ≠ expectedPubkey then .error .signatureVerificationFailed else .ok ()
/-- **Theorem 2 (`state/message/mod.rs:36-44`)**: High-S malleable signatures and wrong signers are rejected. -/
theorem signature_checks_sound (sig : Secp256k1Sig) (expected : Nat) :
    (sig.isHighS = true → verifySignature sig expected = .error .malleableSignature) ∧
    (verifySignature sig expected = .ok () → sig.isHighS = false ∧ sig.recoveredPubkey = some expected) := by
  constructor
  · intro h; simp [verifySignature, h]
  · intro hOk; unfold verifySignature at hOk
    cases hS : sig.isHighS <;> simp [hS] at hOk
    cases hR : sig.recoveredPubkey with
    | none => simp [hR] at hOk
    | some pk => simp [hR] at hOk; exact ⟨rfl, congrArg some hOk⟩
/-- `instructions/user/deploy_token.rs:50,78` — Wrapped mint decimals capped at `MAX_ALLOWED_DECIMALS = 9`. -/
def wrappedMintDecimals (originDecimals : Nat) : Nat := Nat.min MAX_ALLOWED_DECIMALS originDecimals
theorem deploy_token_decimals_capped (d : Nat) : wrappedMintDecimals d ≤ MAX_ALLOWED_DECIMALS := Nat.min_le_left _ _
/-- `state/used_nonces.rs:33-112` — 1024-bit paged nonce bitmap + rent reserve progression. -/
def nonceRentLevel (nonce fullRent : Nat) : Nat := ((nonce % USED_NONCES_PER_ACCOUNT) + 1) * fullRent / USED_NONCES_PER_ACCOUNT
structure NonceState where
  maxUsedNonce : Nat
  used : Nat → Bool
  deriving Inhabited
def useNonce (ns : NonceState) (nonce : Nat) : BridgeResult NonceState :=
  if ns.used nonce then .error .nonceAlreadyUsed
  else .ok { maxUsedNonce := if ns.maxUsedNonce < nonce then nonce else ns.maxUsedNonce
             used := fun n => if n = nonce then true else ns.used n }
/-- **Theorem 3 (`used_nonces.rs:99-104`)**: One-shot replay protection + frame condition on unrelated nonces. -/
theorem useNonce_prevents_replay {ns ns' : NonceState} {nonce : Nat} (hOk : useNonce ns nonce = .ok ns') :
    ns.used nonce = false ∧ ns'.used nonce = true ∧ ns'.maxUsedNonce ≥ nonce ∧
    useNonce ns' nonce = .error .nonceAlreadyUsed ∧ (∀ n, n ≠ nonce → ns'.used n = ns.used n) := by
  unfold useNonce at hOk
  cases hu : ns.used nonce with
  | true => simp [hu] at hOk
  | false =>
      simp [hu] at hOk; cases hOk
      refine ⟨rfl, by simp, ?_, by simp [useNonce], fun n hNe => by simp [hNe]⟩
      dsimp only; split <;> omega
/-! ### Part 3: Full Bridge State & 1:1 Instruction Transitions (`init_transfer*`, `finalize_transfer*`) -/
structure BridgeState where
  config : BridgeConfig
  nonces : NonceState
  solRentMin : Nat
  solVaultBal : Nat
  solVaultLiab : Nat
  isNativeMint : Pubkey → Bool
  mintFee : Pubkey → TransferFeeConfig
  vaultBal : Pubkey → Nat
  vaultLiab : Pubkey → Nat
  bridgedSupply : Pubkey → Nat
  userBal : Pubkey → Pubkey → Nat
  userClaim : Pubkey → Pubkey → Nat
  deriving Inhabited
/-- `instructions/user/init_transfer.rs:72-130` — Exact 1:1 translation.
    BUG: Lines 90-102 call `transfer_checked(..., payload.amount)` WITHOUT `vault.reload()`,
    then line 123 posts GROSS `payload.amount` to NEAR via Wormhole! -/
def stepInitTransfer (s : BridgeState) (user mint : Pubkey) (amount fee nativeFee : Nat) : BridgeResult BridgeState :=
  if (s.config.paused &&& INIT_TRANSFER_PAUSED) ≠ 0 then .error .paused
  else if mint = SOL_MINT_SENTINEL then .error .invalidArgs
  else if amount ≤ fee then .error .invalidFee
  else if amount > MAX_U64 then .error .invalidArgs
  else if s.userBal user SOL_MINT_SENTINEL < nativeFee then .error .insufficientFunds
  else if s.userBal user mint < amount then .error .insufficientFunds
  else if s.isNativeMint mint then
    let netToVault := amount - calculateTransferFee (s.mintFee mint) amount
    .ok { s with
      solVaultBal := s.solVaultBal + nativeFee, solVaultLiab := s.solVaultLiab + nativeFee
      vaultBal := fun m => if m = mint then s.vaultBal m + netToVault else s.vaultBal m
      vaultLiab := fun m => if m = mint then s.vaultLiab m + amount else s.vaultLiab m
      userBal := fun u m => if u = user ∧ m = SOL_MINT_SENTINEL then s.userBal u m - nativeFee
                            else if u = user ∧ m = mint then s.userBal u m - amount else s.userBal u m
      userClaim := fun u m => if u = user ∧ m = mint then s.userClaim u m + amount else s.userClaim u m }
  else if s.bridgedSupply mint < amount then .error .insufficientFunds
  else .ok { s with
    solVaultBal := s.solVaultBal + nativeFee, solVaultLiab := s.solVaultLiab + nativeFee
    bridgedSupply := fun m => if m = mint then s.bridgedSupply m - amount else s.bridgedSupply m
    userBal := fun u m => if u = user ∧ m = SOL_MINT_SENTINEL then s.userBal u m - nativeFee
                          else if u = user ∧ m = mint then s.userBal u m - amount else s.userBal u m
    userClaim := fun u m => if u = user ∧ m = mint then s.userClaim u m + amount else s.userClaim u m }
/-- `instructions/user/finalize_transfer.rs:90-149` — Exact 1:1 translation. -/
def stepFinalizeTransfer (s : BridgeState) (recipient mint : Pubkey)
    (nonce amount : Nat) (sig : Secp256k1Sig) : BridgeResult BridgeState :=
  if (s.config.paused &&& FINALIZE_TRANSFER_PAUSED) ≠ 0 then .error .paused
  else if mint = SOL_MINT_SENTINEL then .error .invalidArgs
  else if amount > MAX_U64 then .error .amountOverflow
  else match verifySignature sig s.config.derivedNearBridgeAddress with
  | .error e => .error e
  | .ok () =>
      if s.userClaim recipient mint < amount then .error .signatureVerificationFailed
      else match useNonce s.nonces nonce with
      | .error e => .error e
      | .ok ns' =>
          if s.isNativeMint mint then
            if s.vaultBal mint < amount then .error .insufficientFunds
            else
              let netReceived := amount - calculateTransferFee (s.mintFee mint) amount
              .ok { s with
                nonces := ns'
                vaultBal := fun m => if m = mint then s.vaultBal m - amount else s.vaultBal m
                vaultLiab := fun m => if m = mint then s.vaultLiab m - amount else s.vaultLiab m
                userBal := fun u m => if u = recipient ∧ m = mint then s.userBal u m + netReceived else s.userBal u m
                userClaim := fun u m => if u = recipient ∧ m = mint then s.userClaim u m - amount else s.userClaim u m }
          else .ok { s with
            nonces := ns'
            bridgedSupply := fun m => if m = mint then s.bridgedSupply m + amount else s.bridgedSupply m
            userBal := fun u m => if u = recipient ∧ m = mint then s.userBal u m + amount else s.userBal u m
            userClaim := fun u m => if u = recipient ∧ m = mint then s.userClaim u m - amount else s.userClaim u m }
/-- `instructions/user/init_transfer_sol.rs:35-62` & `finalize_transfer_sol.rs:68-102` -/
def stepInitTransferSol (s : BridgeState) (user : Pubkey) (amount fee nativeFee : Nat) : BridgeResult BridgeState :=
  if (s.config.paused &&& INIT_TRANSFER_PAUSED) ≠ 0 then .error .paused
  else if fee ≠ 0 then .error .invalidFee
  else if amount = 0 ∨ amount > MAX_U64 ∨ nativeFee + amount > MAX_U64 then .error .invalidArgs
  else if s.userBal user SOL_MINT_SENTINEL < nativeFee + amount then .error .insufficientFunds
  else .ok { s with
    solVaultBal := s.solVaultBal + nativeFee + amount, solVaultLiab := s.solVaultLiab + nativeFee + amount
    userBal := fun u m => if u = user ∧ m = SOL_MINT_SENTINEL then s.userBal u m - (nativeFee + amount) else s.userBal u m
    userClaim := fun u m => if u = user ∧ m = SOL_MINT_SENTINEL then s.userClaim u m + amount else s.userClaim u m }
def stepFinalizeTransferSol (s : BridgeState) (recipient : Pubkey)
    (nonce amount : Nat) (sig : Secp256k1Sig) : BridgeResult BridgeState :=
  if (s.config.paused &&& FINALIZE_TRANSFER_PAUSED) ≠ 0 then .error .paused
  else if amount > MAX_U64 then .error .amountOverflow
  else match verifySignature sig s.config.derivedNearBridgeAddress with
  | .error e => .error e
  | .ok () =>
      if s.userClaim recipient SOL_MINT_SENTINEL < amount then .error .signatureVerificationFailed
      else match useNonce s.nonces nonce with
      | .error e => .error e
      | .ok ns' =>
          if s.solVaultBal < s.solRentMin + amount then .error .insufficientFunds
          else .ok { s with
            nonces := ns', solVaultBal := s.solVaultBal - amount, solVaultLiab := s.solVaultLiab - amount
            userBal := fun u m => if u = recipient ∧ m = SOL_MINT_SENTINEL then s.userBal u m + amount else s.userBal u m
            userClaim := fun u m => if u = recipient ∧ m = SOL_MINT_SENTINEL then s.userClaim u m - amount else s.userClaim u m }
/-! ### Part 4: Machine-Checked Counterexamples (Real Vulnerabilities in `bridge_token_factory`) -/
def token2022FeeInitState : BridgeState := {
  config := { admin := 1, pausableAdmin := 2, metadataAdmin := 3, derivedNearBridgeAddress := 777, maxUsedNonce := 0, paused := 0 }
  nonces := { maxUsedNonce := 0, used := fun _ => false }
  solRentMin := 890880, solVaultBal := 890880, solVaultLiab := 0
  isNativeMint := fun m => m = 2022
  mintFee := fun m => if m = 2022 then { feeBps := 100, maxFee := 10 ^ 9 } else { feeBps := 0, maxFee := 0 }
  vaultBal := fun _ => 0, vaultLiab := fun _ => 0, bridgedSupply := fun _ => 0
  userBal := fun u m => if u = 101 ∧ m = 2022 then 1000 else 0, userClaim := fun _ _ => 0 }
/-- **FINDING 1 (HIGH — Direct Insolvency & Permanent Freeze of Token-2022 Transfer-Fee Mints)**:
    `log_metadata.rs:41-62,92-115` accepts Token-2022 `TransferFeeConfig` mints without rejection,
    and `init_transfer.rs:90-127` emits gross `payload.amount` without `vault.reload()`.
    On a 1% fee mint (`feeBps = 100`), a single 1000-unit transfer produces `vaultBal = 990 < 1000 = vaultLiab`
    (**Law II violated**) and `finalizeTransfer(1000)` immediately fails with `.insufficientFunds` (**Law III violated**). -/
theorem counterexample_token2022_transfer_fee_breaks_solvency_and_liveness :
    ∃ s1, stepInitTransfer token2022FeeInitState 101 2022 1000 0 0 = .ok s1 ∧
          s1.vaultBal 2022 = 990 ∧ s1.vaultLiab 2022 = 1000 ∧ s1.vaultBal 2022 < s1.vaultLiab 2022 ∧
          stepFinalizeTransfer s1 101 2022 1 1000 { isHighS := false, recoveredPubkey := some 777 }
            = .error .insufficientFunds := by
  have hFee : calculateTransferFee { feeBps := 100, maxFee := 10 ^ 9 } 1000 = 10 := by decide
  have hU64 : ¬ (1000 > MAX_U64) := by unfold MAX_U64; omega
  let s1 : BridgeState := { token2022FeeInitState with
    vaultBal := fun m => if m = 2022 then 990 else 0, vaultLiab := fun m => if m = 2022 then 1000 else 0
    userBal := fun u m => if u = 101 ∧ m = SOL_MINT_SENTINEL then token2022FeeInitState.userBal u m - 0
                          else if u = 101 ∧ m = 2022 then token2022FeeInitState.userBal u m - 1000
                          else token2022FeeInitState.userBal u m
    userClaim := fun u m => if u = 101 ∧ m = 2022 then 1000 else 0 }
  refine ⟨s1, ?_, by simp [s1], by simp [s1], by simp [s1], ?_⟩
  · simp [stepInitTransfer, token2022FeeInitState, s1, INIT_TRANSFER_PAUSED, SOL_MINT_SENTINEL, hU64, hFee]
  · simp [stepFinalizeTransfer, verifySignature, useNonce, s1, token2022FeeInitState, FINALIZE_TRANSFER_PAUSED, SOL_MINT_SENTINEL, hU64]
/-- **FINDING 2 (MEDIUM/HIGH — Token-2022 `PermanentDelegate` Vault Drain Exposure)**:
    `log_metadata.rs:41-62` accepts `TokenInterface` without rejecting `PermanentDelegate`.
    Any `Tier4_PermanentDelegate` mint's delegate can debit the bridge's `vault` PDA directly. -/
theorem counterexample_permanent_delegate_vault_drain
    {mint : Mint} {vaultAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → vaultAcc.owner ≠ d) :
    ∃ d, mint.extensions.permanentDelegate = some d ∧ authorizeDebit mint vaultAcc d true amount = .ok none := by
  rcases tier4_has_permanentDelegate mint hTier4 with ⟨hKind, d, hPD⟩
  exact ⟨d, hPD, token2022_permanent_delegate_bypasses_owner mint vaultAcc d amount hKind hPD (hNeOwner d hPD)⟩
/-! ### Part 5: 3 Universal First-Principles Laws on `Tier0` (Fee-Free) Mints & Native SOL -/
inductive BridgeAction where
  | initTransfer (user mint : Pubkey) (amount fee nativeFee : Nat)
  | finalizeTransfer (recipient mint : Pubkey) (nonce amount : Nat) (sig : Secp256k1Sig)
  | initTransferSol (user : Pubkey) (amount fee nativeFee : Nat)
  | finalizeTransferSol (recipient : Pubkey) (nonce amount : Nat) (sig : Secp256k1Sig)
  | pause (signer : Pubkey) | unpause (signer : Pubkey) (newPaused : Nat)
def liftBridge : BridgeResult BridgeState → RuntimeResult BridgeState
  | .ok s' => .ok s' | .error _ => .error (.ProgramError 6000)
private theorem liftBridge_ok {s' : BridgeState} {r : BridgeResult BridgeState}
    (h : liftBridge r = .ok s') : r = .ok s' := by
  cases r with | ok x => simp [liftBridge] at h; subst h; rfl | error _ => simp [liftBridge] at h
def stepBridge (s : BridgeState) (a : BridgeAction) : RuntimeResult BridgeState :=
  match a with
  | .initTransfer u m amt f nf => liftBridge (stepInitTransfer s u m amt f nf)
  | .finalizeTransfer r m n amt sig => liftBridge (stepFinalizeTransfer s r m n amt sig)
  | .initTransferSol u amt f nf => liftBridge (stepInitTransferSol s u amt f nf)
  | .finalizeTransferSol r n amt sig => liftBridge (stepFinalizeTransferSol s r n amt sig)
  | .pause signer => liftBridge (match execPause s.config signer with | .ok c => .ok { s with config := c } | .error e => .error e)
  | .unpause signer p => liftBridge (match execUnpause s.config signer p with | .ok c => .ok { s with config := c } | .error e => .error e)
/-- Core inductive invariant for `Tier0` (zero transfer-fee) mints and native SOL. -/
def BridgeInvFull (s : BridgeState) : Prop :=
  (∀ m, (s.mintFee m).feeBps = 0) ∧ s.solVaultBal ≥ s.solRentMin + s.solVaultLiab ∧
  (∀ u, s.userClaim u SOL_MINT_SENTINEL ≤ s.solVaultLiab) ∧ (∀ m, s.vaultBal m ≥ s.vaultLiab m) ∧
  (∀ u m, m ≠ SOL_MINT_SENTINEL → s.isNativeMint m = true → s.userClaim u m ≤ s.vaultLiab m) ∧
  (∀ u m, s.userClaim u m ≤ MAX_U64) ∧ (∀ k, k > s.nonces.maxUsedNonce → s.nonces.used k = false)
def nearOmniBridgeEco (initS : BridgeState → Prop) (focusMint : Pubkey) : DeFiEcosystem BridgeState BridgeAction where
  sys := { init := initS, step := stepBridge }
  isPermissionless := fun a => match a with | .pause _ | .unpause _ _ => False | _ => True
  netValue := fun u s =>
    s.userBal u SOL_MINT_SENTINEL + s.userClaim u SOL_MINT_SENTINEL +
    (if focusMint = SOL_MINT_SENTINEL then 0 else s.userBal u focusMint + s.userClaim u focusMint)
  vaultBal := fun s v => if v = SOL_MINT_SENTINEL then s.solVaultBal else s.vaultBal v
  vaultLiabilities := fun s v => if v = SOL_MINT_SENTINEL then s.solVaultLiab else s.vaultLiab v
  maturedClaim := fun u v s => s.userClaim u v
  receivedValue := fun u s s' =>
    (s'.userBal u SOL_MINT_SENTINEL - s.userBal u SOL_MINT_SENTINEL) +
    (if focusMint = SOL_MINT_SENTINEL then 0 else s'.userBal u focusMint - s.userBal u focusMint)
private theorem calcFee_zero_bps (cfg : TransferFeeConfig) (amt : Nat) (h : cfg.feeBps = 0) :
    calculateTransferFee cfg amt = 0 := by simp [calculateTransferFee, h]
private theorem netVal_init_le (s : BridgeState) (focusMint attacker u m : Pubkey) (amt nf : Nat)
    (hm0 : m ≠ SOL_MINT_SENTINEL) (hamt : ¬ s.userBal u m < amt) :
    let ub := fun u' m' => if u' = u ∧ m' = SOL_MINT_SENTINEL then s.userBal u' m' - nf
                           else if u' = u ∧ m' = m then s.userBal u' m' - amt else s.userBal u' m'
    let uc := fun u' m' => if u' = u ∧ m' = m then s.userClaim u' m' + amt else s.userClaim u' m'
    ub attacker SOL_MINT_SENTINEL + uc attacker SOL_MINT_SENTINEL +
      (if focusMint = SOL_MINT_SENTINEL then 0 else ub attacker focusMint + uc attacker focusMint) ≤
    s.userBal attacker SOL_MINT_SENTINEL + s.userClaim attacker SOL_MINT_SENTINEL +
      (if focusMint = SOL_MINT_SENTINEL then 0 else s.userBal attacker focusMint + s.userClaim attacker focusMint) := by
  have h0m : SOL_MINT_SENTINEL ≠ m := Ne.symm hm0
  by_cases hu : attacker = u
  · subst hu; by_cases hfm : focusMint = SOL_MINT_SENTINEL
    · simp [hfm, h0m]
    · by_cases hfm2 : focusMint = m
      · subst hfm2; simp [hfm, h0m]; omega
      · simp [hfm, hfm2, h0m]
  · by_cases hfm : focusMint = SOL_MINT_SENTINEL <;> simp [hu, hfm]
private theorem netVal_fin_le (s : BridgeState) (focusMint attacker r m : Pubkey) (amt : Nat)
    (hm0 : m ≠ SOL_MINT_SENTINEL) (hcl : ¬ s.userClaim r m < amt) :
    let ub := fun u' m' => if u' = r ∧ m' = m then s.userBal u' m' + amt else s.userBal u' m'
    let uc := fun u' m' => if u' = r ∧ m' = m then s.userClaim u' m' - amt else s.userClaim u' m'
    ub attacker SOL_MINT_SENTINEL + uc attacker SOL_MINT_SENTINEL +
      (if focusMint = SOL_MINT_SENTINEL then 0 else ub attacker focusMint + uc attacker focusMint) ≤
    s.userBal attacker SOL_MINT_SENTINEL + s.userClaim attacker SOL_MINT_SENTINEL +
      (if focusMint = SOL_MINT_SENTINEL then 0 else s.userBal attacker focusMint + s.userClaim attacker focusMint) := by
  have h0m : SOL_MINT_SENTINEL ≠ m := Ne.symm hm0
  by_cases hr : attacker = r
  · subst hr; by_cases hfm : focusMint = SOL_MINT_SENTINEL
    · simp [hfm, h0m]
    · by_cases hfm2 : focusMint = m
      · subst hfm2; simp [hfm, h0m]; omega
      · simp [hfm, hfm2, h0m]
  · by_cases hfm : focusMint = SOL_MINT_SENTINEL <;> simp [hr, hfm]
/-- **Theorem 4 (Law I — `NoRiskFreeExtraction` for `Tier0` Mints & SOL)**:
    Under `BridgeInvFull`, NO permissionless bridge action can strictly increase `netValue attacker`. -/
theorem stepBridge_no_risk_free_gain {s s' : BridgeState} {a : BridgeAction}
    (focusMint attacker : Pubkey) (hInv : BridgeInvFull s)
    (hPerm : (nearOmniBridgeEco (fun _ => True) focusMint).isPermissionless a)
    (hStep : stepBridge s a = .ok s') :
    (nearOmniBridgeEco (fun _ => True) focusMint).netValue attacker s' ≤
    (nearOmniBridgeEco (fun _ => True) focusMint).netValue attacker s := by
  rcases hInv with ⟨hFee0, _, _, _, _, _, _⟩
  cases a with
  | pause _ => cases hPerm
  | unpause _ _ => cases hPerm
  | initTransfer u m amt f nf =>
      have hOk := liftBridge_ok hStep; unfold stepInitTransfer at hOk
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hm0, hOk⟩
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hamt, hOk⟩
      by_cases hNat : s.isNativeMint m = true
      · simp [hNat] at hOk; subst hOk; exact netVal_init_le s focusMint attacker u m amt nf hm0 hamt
      · simp [hNat] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
        injection hOk with hEq; subst hEq; exact netVal_init_le s focusMint attacker u m amt nf hm0 hamt
  | finalizeTransfer r m n amt sig =>
      have hOk := liftBridge_ok hStep; unfold stepFinalizeTransfer at hOk
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hm0, hOk⟩
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
      cases hv : verifySignature sig s.config.derivedNearBridgeAddress <;> simp [hv] at hOk
      rcases ite_err_eq_ok hOk with ⟨hcl, hOk⟩
      cases hu : useNonce s.nonces n <;> simp [hu] at hOk
      by_cases hNat : s.isNativeMint m = true
      · simp [hNat] at hOk; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
        injection hOk with hEq; subst hEq
        have hZ : calculateTransferFee (s.mintFee m) amt = 0 := calcFee_zero_bps _ _ (hFee0 m)
        dsimp [nearOmniBridgeEco]; rw [hZ, Nat.sub_zero]
        exact netVal_fin_le s focusMint attacker r m amt hm0 hcl
      · simp [hNat] at hOk; subst hOk; exact netVal_fin_le s focusMint attacker r m amt hm0 hcl
  | initTransferSol u amt f nf =>
      have hOk := liftBridge_ok hStep; unfold stepInitTransferSol at hOk
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hbal, hOk⟩
      injection hOk with hEq; subst hEq; dsimp [nearOmniBridgeEco]
      by_cases hu : attacker = u
      · subst hu; by_cases hfm : focusMint = SOL_MINT_SENTINEL <;> simp [hfm] <;> omega
      · by_cases hfm : focusMint = SOL_MINT_SENTINEL <;> simp [hu, hfm]
  | finalizeTransferSol r n amt sig =>
      have hOk := liftBridge_ok hStep; unfold stepFinalizeTransferSol at hOk
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
      cases hv : verifySignature sig s.config.derivedNearBridgeAddress <;> simp [hv] at hOk
      rcases ite_err_eq_ok hOk with ⟨hcl, hOk⟩
      cases hu : useNonce s.nonces n <;> simp [hu] at hOk
      rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; dsimp [nearOmniBridgeEco]
      by_cases hr : attacker = r
      · subst hr; by_cases hfm : focusMint = SOL_MINT_SENTINEL <;> simp [hfm] <;> omega
      · by_cases hfm : focusMint = SOL_MINT_SENTINEL <;> simp [hr, hfm]
/-- **Theorem 5 (Law III — `VaultLiveness` Exit Witness for `Tier0` Mints & SOL)**:
    In any unpaused `BridgeInvFull` state, any user `u` with `userClaim u v > 0` can exit
    via `finalizeTransferSol` / `finalizeTransfer` using fresh nonce `maxUsedNonce + 1`. -/
theorem nearOmniBridge_liveness_witness (focusMint : Pubkey) {s : BridgeState} {u v : Pubkey}
    (hInv : BridgeInvFull s) (hUnp : (s.config.paused &&& FINALIZE_TRANSFER_PAUSED) = 0)
    (hV : v = SOL_MINT_SENTINEL ∨ v = focusMint) (_hPos : s.userClaim u v > 0) :
    ∃ a s', (nearOmniBridgeEco (fun _ => True) focusMint).isPermissionless a ∧
            stepBridge s a = .ok s' ∧
            (nearOmniBridgeEco (fun _ => True) focusMint).receivedValue u s s' ≥ s.userClaim u v := by
  rcases hInv with ⟨hFee0, hSol, hSolCl, hVBal, hVCl, hU64, hNonces⟩
  let n := s.nonces.maxUsedNonce + 1
  let ns' : NonceState := { maxUsedNonce := if s.nonces.maxUsedNonce < n then n else s.nonces.maxUsedNonce
                            used := fun k => if k = n then true else s.nonces.used k }
  let sig : Secp256k1Sig := { isHighS := false, recoveredPubkey := some s.config.derivedNearBridgeAddress }
  have hFresh : s.nonces.used n = false := hNonces n (Nat.lt_succ_self _)
  have hLeU64 : s.userClaim u v ≤ MAX_U64 := hU64 u v
  by_cases hv0 : v = SOL_MINT_SENTINEL
  · subst hv0
    have hSolOk : s.solVaultBal ≥ s.solRentMin + s.userClaim u SOL_MINT_SENTINEL := by have := hSolCl u; omega
    let s' : BridgeState := { s with
      nonces := ns', solVaultBal := s.solVaultBal - s.userClaim u SOL_MINT_SENTINEL, solVaultLiab := s.solVaultLiab - s.userClaim u SOL_MINT_SENTINEL,
      userBal := fun u' m => if u' = u ∧ m = SOL_MINT_SENTINEL then s.userBal u' m + s.userClaim u SOL_MINT_SENTINEL else s.userBal u' m,
      userClaim := fun u' m => if u' = u ∧ m = SOL_MINT_SENTINEL then s.userClaim u' m - s.userClaim u SOL_MINT_SENTINEL else s.userClaim u' m }
    refine ⟨.finalizeTransferSol u n (s.userClaim u SOL_MINT_SENTINEL) sig, s', trivial,
      by simp [stepBridge, liftBridge, stepFinalizeTransferSol, hUnp, Nat.not_lt.mpr hLeU64, verifySignature, sig, useNonce, hFresh, Nat.not_lt.mpr hSolOk, s', ns'],
      by dsimp [nearOmniBridgeEco, s']; by_cases hfm : focusMint = SOL_MINT_SENTINEL <;> simp [hfm]⟩
  · have hEq : v = focusMint := hV.resolve_left hv0; subst hEq
    have hZ : calculateTransferFee (s.mintFee v) (s.userClaim u v) = 0 := calcFee_zero_bps _ _ (hFee0 v)
    by_cases hNat : s.isNativeMint v = true
    · have hBalOk : s.vaultBal v ≥ s.userClaim u v := Nat.le_trans (hVCl u v hv0 hNat) (hVBal v)
      let s' : BridgeState := { s with
        nonces := ns', vaultBal := fun m => if m = v then s.vaultBal m - s.userClaim u v else s.vaultBal m,
        vaultLiab := fun m => if m = v then s.vaultLiab m - s.userClaim u v else s.vaultLiab m,
        userBal := fun u' m => if u' = u ∧ m = v then s.userBal u' m + s.userClaim u v else s.userBal u' m,
        userClaim := fun u' m => if u' = u ∧ m = v then s.userClaim u' m - s.userClaim u v else s.userClaim u' m }
      refine ⟨.finalizeTransfer u v n (s.userClaim u v) sig, s', trivial,
        by simp [stepBridge, liftBridge, stepFinalizeTransfer, hUnp, hv0, Nat.not_lt.mpr hLeU64, verifySignature, sig, useNonce, hFresh, hNat, Nat.not_lt.mpr hBalOk, hZ, s', ns'],
        by dsimp [nearOmniBridgeEco, s']; simp [hv0]⟩
    · let s' : BridgeState := { s with
        nonces := ns', bridgedSupply := fun m => if m = v then s.bridgedSupply m + s.userClaim u v else s.bridgedSupply m,
        userBal := fun u' m => if u' = u ∧ m = v then s.userBal u' m + s.userClaim u v else s.userBal u' m,
        userClaim := fun u' m => if u' = u ∧ m = v then s.userClaim u' m - s.userClaim u v else s.userClaim u' m }
      refine ⟨.finalizeTransfer u v n (s.userClaim u v) sig, s', trivial,
        by simp [stepBridge, liftBridge, stepFinalizeTransfer, hUnp, hv0, Nat.not_lt.mpr hLeU64, verifySignature, sig, useNonce, hFresh, hNat, s', ns'],
        by dsimp [nearOmniBridgeEco, s']; simp [hv0]⟩
/-- **Theorem 6 (Direct Negation of Law II `GlobalVaultSolvency` on Unconstrained Token-2022)**:
    The real `bridge_token_factory` transition system allowing Token-2022 transfer-fee mints
    violates `GlobalVaultSolvency` in a single permissionless step! -/
theorem nearOmniBridge_token2022_violates_solvency :
    ¬ GlobalVaultSolvency (nearOmniBridgeEco (fun s => s = token2022FeeInitState) 2022) := by
  intro hSolv
  rcases counterexample_token2022_transfer_fee_breaks_solvency_and_liveness with ⟨s1, hStep, _, _, hLt, _⟩
  have hReach0 : Reachable (nearOmniBridgeEco (fun s => s = token2022FeeInitState) 2022).sys token2022FeeInitState :=
    Reachable.init rfl
  have hReach1 : Reachable (nearOmniBridgeEco (fun s => s = token2022FeeInitState) 2022).sys s1 :=
    Reachable.step hReach0 (a := .initTransfer 101 2022 1000 0 0) (by simp [nearOmniBridgeEco, stepBridge, liftBridge, hStep])
  have hGe := hSolv s1 2022 hReach1
  simp [nearOmniBridgeEco, SOL_MINT_SENTINEL] at hGe
  omega
end Solana.Protocols.NearOmniBridge
