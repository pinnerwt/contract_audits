/-
  Solana/Protocols/HyperlaneSolana/Global.lean — Formal Security Verification of Hyperlane Solana
  Programs: `mailbox`, `multisig-ism-message-id`, `libraries/{multisig-ism,ecdsa-signature,hyperlane-sealevel-token}`,
            `hyperlane-sealevel-token{,-collateral,-native}`, `hyperlane-sealevel-igp`
  NOTE: Workspace `Cargo.toml:167-246` sets `overflow-checks = true` on all packages!
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.HyperlaneSolana
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples

def MAILBOX_VERSION : Nat := 3
def SECP256K1_HALF_ORDER : Nat := 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0
def TOKEN_EXCHANGE_RATE_SCALE : Nat := 10 ^ 19
def SOL_DECIMALS : Nat := 9

inductive HlError where
  | unsupportedVersion | wrongDestination | messageAlreadyProcessed | reentrancyBlocked
  | invalidSignature | highS | invalidRecoveryId | thresholdNotMet | invalidValidators
  | unauthorized | insufficientFunds | notRentExempt | arithmeticOverflow
  | missingTransferHookAccounts | invalidFeeConfig | invalidArgument
  | tokenError (e : TokenError)
  deriving DecidableEq, Repr

abbrev HlResult (α : Type) := Except HlError α

/-! ### Part 1: Mailbox (`mailbox/src/processor.rs:195-453, 599-758, 905-928`) -/
structure MailboxState where
  localDomain       : Nat
  defaultIsm        : Pubkey
  processedCount    : Nat
  processedMessages : Nat → Bool
  inboxLocked       : Bool        -- `RefMut` borrow guard (`mailbox/src/processor.rs:230-231`)
  outboxCount       : Nat
  outboxLamports    : Nat
  outboxRentExempt  : Nat
  protocolFee       : Nat
  maxProtocolFee    : Nat
  beneficiary       : Pubkey
  deriving Inhabited

/-- `mailbox/src/processor.rs:195-453` — Exact 1:1 `inbox_process`. -/
def mailboxProcess (m : MailboxState) (version destDomain msgId : Nat) (ismVerified : Bool) :
    HlResult MailboxState :=
  if version ≠ MAILBOX_VERSION then .error .unsupportedVersion
  else if m.inboxLocked then .error .reentrancyBlocked
  else if destDomain ≠ m.localDomain then .error .wrongDestination
  else if m.processedMessages msgId then .error .messageAlreadyProcessed
  else if !ismVerified then .error .thresholdNotMet
  else .ok { m with
    processedCount    := m.processedCount + 1
    processedMessages := fun id => if id = msgId then true else m.processedMessages id }

/-- `mailbox/src/processor.rs:599-758` — `outbox_dispatch`. -/
def mailboxDispatch (m : MailboxState) (payerLamports : Nat) : HlResult (MailboxState × Nat) :=
  if payerLamports < m.protocolFee then .error .insufficientFunds
  else .ok ({ m with outboxCount := m.outboxCount + 1, outboxLamports := m.outboxLamports + m.protocolFee },
            payerLamports - m.protocolFee)

/-- `mailbox/src/processor.rs:905-928` — `claim_protocol_fees`. -/
def mailboxClaimProtocolFees (m : MailboxState) (beneficiaryArg : Pubkey) : HlResult (MailboxState × Nat) :=
  if beneficiaryArg ≠ m.beneficiary then .error .invalidArgument
  else
    let claimable := m.outboxLamports - m.outboxRentExempt
    let remaining := m.outboxLamports - claimable
    if remaining < m.outboxRentExempt then .error .notRentExempt
    else .ok ({ m with outboxLamports := remaining }, claimable)

/-- **Theorem 1 (`mailbox/src/processor.rs:253-263, 396-418`) — One-Shot Replay Protection & Frame**. -/
theorem mailbox_process_prevents_replay
    {m m' : MailboxState} {version destDomain msgId : Nat} {ismVerified : Bool}
    (hOk : mailboxProcess m version destDomain msgId ismVerified = .ok m') :
    m'.processedMessages msgId = true ∧ m'.processedCount = m.processedCount + 1 ∧
    mailboxProcess m' version destDomain msgId ismVerified = .error .messageAlreadyProcessed ∧
    (∀ id, id ≠ msgId → m'.processedMessages id = m.processedMessages id) := by
  unfold mailboxProcess at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  injection hOk with hEq; subst hEq
  refine ⟨by simp, rfl, ?_, fun id hNe => by simp [hNe]⟩
  unfold mailboxProcess
  simp [‹¬version ≠ MAILBOX_VERSION›, ‹¬m.inboxLocked = true›, ‹¬destDomain ≠ m.localDomain›]

/-- **Theorem 2 (`mailbox/src/processor.rs:230-231`) — `RefMut` Reentrancy Guard**. -/
theorem mailbox_reentrancy_blocked
    {m : MailboxState} {destDomain msgId : Nat} {ismVerified : Bool} (hLocked : m.inboxLocked = true) :
    mailboxProcess m MAILBOX_VERSION destDomain msgId ismVerified = .error .reentrancyBlocked := by
  unfold mailboxProcess; simp [hLocked]

/-- **Theorem 3 (`mailbox/src/processor.rs:918-926`) — Protocol Fee Claim Preserves Rent Exemption**. -/
theorem mailbox_claim_preserves_rent {m m' : MailboxState} {ben : Pubkey} {paid : Nat}
    (hOk : mailboxClaimProtocolFees m ben = .ok (m', paid)) :
    m'.outboxLamports ≥ m'.outboxRentExempt ∧ m'.outboxLamports + paid = m.outboxLamports := by
  unfold mailboxClaimProtocolFees at hOk
  split at hOk; · cases hOk
  dsimp only at hOk; split at hOk; · cases hOk
  injection hOk with hEq; rcases hEq with ⟨rfl, rfl⟩; dsimp only; omega

/-! ### Part 2: Multisig ISM (`libraries/multisig-ism/src/multisig.rs`, `ecdsa-signature/src/lib.rs`) -/
structure EcdsaSig where
  r : Nat
  s : Nat
  v : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `libraries/ecdsa-signature/src/lib.rs:43-71` — Normalizes `v ∈ {0,1,27,28}` and enforces low-S. -/
def ecdsaFromBytes (r s rawV : Nat) : HlResult EcdsaSig :=
  let v := if rawV = 27 ∨ rawV = 28 then rawV - 27 else rawV
  if v > 1 then .error .invalidRecoveryId
  else if s > SECP256K1_HALF_ORDER then .error .highS
  else .ok { r, s, v }

/-- **Theorem 4 (`libraries/ecdsa-signature/src/lib.rs:63-65`) — High-S Malleability Rejected**. -/
theorem ecdsa_high_s_rejected (r s rawV : Nat) (hV : rawV = 0 ∨ rawV = 1 ∨ rawV = 27 ∨ rawV = 28)
    (hHigh : s > SECP256K1_HALF_ORDER) : ecdsaFromBytes r s rawV = .error .highS := by
  unfold ecdsaFromBytes; rcases hV with rfl | rfl | rfl | rfl <;> simp [hHigh]

/-- `multisig-ism-message-id/src/instruction.rs:75-92` — `ValidatorsAndThreshold::validate`. -/
def validValidatorsConfig (validators : List Nat) (threshold : Nat) : Prop :=
  threshold > 0 ∧ threshold ≤ validators.length ∧ validators.Nodup

/-- `libraries/multisig-ism/src/multisig.rs:51-59` — Advance `idx` until `validators[idx] = signer`. -/
def findNextValidator (validators : List Nat) (signer idx : Nat) : Option Nat :=
  if h : idx < validators.length then
    if validators[idx] = signer then some idx
    else findNextValidator validators signer (idx + 1)
  else none
termination_by validators.length - idx

theorem findNextValidator_spec {vs : List Nat} {signer idx res : Nat}
    (h : findNextValidator vs signer idx = some res) :
    idx ≤ res ∧ ∃ hLt : res < vs.length, vs[res] = signer := by
  unfold findNextValidator at h
  split at h
  · rename_i hLt
    split at h
    · injection h with hEq; subst hEq; exact ⟨Nat.le_refl _, hLt, ‹_›⟩
    · have ih := findNextValidator_spec h; exact ⟨by omega, ih.2⟩
  · cases h
termination_by vs.length - idx

/-- `libraries/multisig-ism/src/multisig.rs:46-60` — Strictly monotonic validator scan over `threshold` signers. -/
def multisigVerifyLoop (validators recovered : List Nat) (rem idx : Nat) : HlResult Nat :=
  match rem, recovered with
  | 0, _ => .ok idx
  | _ + 1, [] => .error .thresholdNotMet
  | k + 1, signer :: rest =>
      match findNextValidator validators signer idx with
      | none => .error .thresholdNotMet
      | some matchedIdx => multisigVerifyLoop validators rest k (matchedIdx + 1)

def multisigVerify (validators recovered : List Nat) (threshold : Nat) : HlResult Unit :=
  if recovered.length < threshold then .error .thresholdNotMet
  else match multisigVerifyLoop validators recovered threshold 0 with
    | .ok _ => .ok () | .error e => .error e

/-- **Theorem 5 (`libraries/multisig-ism/src/multisig.rs:34-63`) — Strict Monotonic Quorum Soundness**. -/
theorem multisigVerifyLoop_strict_bound {vs rec : List Nat} {rem idx endIdx : Nat}
    (hIdx : idx ≤ vs.length) (hOk : multisigVerifyLoop vs rec rem idx = .ok endIdx) :
    idx + rem ≤ endIdx ∧ endIdx ≤ vs.length := by
  induction rem generalizing rec idx with
  | zero => unfold multisigVerifyLoop at hOk; injection hOk with hEq; subst hEq; exact ⟨by omega, hIdx⟩
  | succ k ih =>
      cases rec with
      | nil => unfold multisigVerifyLoop at hOk; cases hOk
      | cons signer rest =>
          unfold multisigVerifyLoop at hOk
          cases hf : findNextValidator vs signer idx with
          | none => rw [hf] at hOk; cases hOk
          | some matchedIdx =>
              rw [hf] at hOk; dsimp only at hOk
              rcases findNextValidator_spec hf with ⟨hGe, hLt, _⟩
              have hRec := ih (by omega) hOk; exact ⟨by omega, hRec.2⟩

theorem multisig_verify_sound {vs rec : List Nat} {threshold : Nat}
    (hOk : multisigVerify vs rec threshold = .ok ()) :
    threshold ≤ rec.length ∧ threshold ≤ vs.length := by
  unfold multisigVerify at hOk; split at hOk; · cases hOk
  cases hl : multisigVerifyLoop vs rec threshold 0 with
  | error _ => rw [hl] at hOk; cases hOk
  | ok endIdx => have hB := multisigVerifyLoop_strict_bound (Nat.zero_le _) hl; omega

/-! ### Part 3: Warp Route Token Plugins — Decimal Scaling & Token-2022 Counterexamples -/

/-- `libraries/hyperlane-sealevel-token/src/accounts.rs:226-238` — Exact 1:1 `convert_decimals`. -/
def convertDecimals (amount fromDec toDec : Nat) : Nat :=
  if fromDec > toDec then amount / (10 ^ (fromDec - toDec))
  else if fromDec < toDec then amount * (10 ^ (toDec - fromDec))
  else amount

/-- **Counterexample 1 (`libraries/hyperlane-sealevel-token/src/processor.rs:888-914`) —
    Decimal Downscaling Dust Loss**: `convert_and_transfer_in` debits full `local_amount = 999`
    (9 dec) while dispatching `remote_amount = 0` (6 dec), permanently trapping/burning user tokens. -/
theorem counterexample_decimal_downscale_dust_loss :
    let localAmount := 999; let remoteAmount := convertDecimals localAmount 9 6
    localAmount > 0 ∧ remoteAmount = 0 := by simp [convertDecimals]

/-- `programs/hyperlane-sealevel-token-collateral/src/plugin.rs:284-305, 412-458` — `CollateralPlugin`. -/
structure CollateralEscrowState where
  mint : Mint
  escrowBal : Nat
  remoteLiability : Nat
  ataPayerBal : Nat
  ataPayerRentMin : Nat
  ataCreationRent : Nat
  deriving DecidableEq, Repr, Inhabited

def collateralTransferIn (st : CollateralEscrowState) (amount : Nat) : HlResult CollateralEscrowState :=
  if st.mint.programKind = .token2022 ∧ st.mint.extensions.transferHook.isSome then
    .error .missingTransferHookAccounts
  else
    let fee := match st.mint.programKind, st.mint.extensions.transferFee with
      | .token2022, some cfg => calculateTransferFee cfg amount | _, _ => 0
    .ok { st with escrowBal := st.escrowBal + (amount - fee), remoteLiability := st.remoteLiability + amount }

def collateralTransferOut (st : CollateralEscrowState) (amount : Nat) (recipientHasAta : Bool) :
    HlResult CollateralEscrowState :=
  if st.mint.programKind = .token2022 ∧ st.mint.extensions.transferHook.isSome then
    .error .missingTransferHookAccounts
  else
    let newAtaPayer := if recipientHasAta then st.ataPayerBal else st.ataPayerBal - st.ataCreationRent
    if !recipientHasAta ∧ (st.ataPayerBal < st.ataCreationRent ∨ newAtaPayer < st.ataPayerRentMin) then
      .error .notRentExempt
    else if st.escrowBal < amount then .error .insufficientFunds
    else .ok { st with escrowBal := st.escrowBal - amount, remoteLiability := st.remoteLiability - amount,
                       ataPayerBal := newAtaPayer }

/-- **Counterexample 2 (`hyperlane-sealevel-token-collateral/src/plugin.rs:284-305, 436-458`) —
    HIGH: Token-2022 `TransferFee` Breaks `GlobalVaultSolvency` & `VaultLiveness`**. -/
theorem counterexample_collateral_transfer_fee_insolvency :
    let feeMint : Mint := ⟨.token2022, none, none, 10 ^ 9, 6, true,
      { transferFee := some { feeBps := 100, maxFee := 10 ^ 9 } }⟩
    let st0 : CollateralEscrowState := ⟨feeMint, 0, 0, 10 ^ 7, 10 ^ 6, 2 * 10 ^ 6⟩
    ∃ st1, collateralTransferIn st0 10000 = .ok st1 ∧
           st1.escrowBal = 9900 ∧ st1.remoteLiability = 10000 ∧
           st1.escrowBal < st1.remoteLiability ∧
           collateralTransferOut st1 10000 true = .error .insufficientFunds := by
  dsimp only; refine ⟨_, rfl, rfl, rfl, by decide, rfl⟩

/-- **Counterexample 3 (`hyperlane-sealevel-token-collateral/src/plugin.rs:447-458`) —
    HIGH: Token-2022 `TransferHook` Permanently Freezes Escrowed Collateral (`VaultLiveness`)**. -/
theorem counterexample_collateral_transfer_hook_freeze (hookProg : Pubkey) (bal : Nat) :
    let hookMint : Mint := ⟨.token2022, none, none, bal, 6, true, { transferHook := some hookProg }⟩
    let st : CollateralEscrowState := ⟨hookMint, bal, bal, 10 ^ 7, 10 ^ 6, 2 * 10 ^ 6⟩
    collateralTransferOut st bal true = .error .missingTransferHookAccounts := by simp [collateralTransferOut]

/-- **Counterexample 4 (`hyperlane-sealevel-token-collateral/src/plugin.rs:121-198`) —
    HIGH: Token-2022 `PermanentDelegate` Bypasses Escrow PDA Ownership (`GlobalVaultSolvency`)**. -/
theorem counterexample_collateral_permanent_delegate_drain
    {mint : Mint} {escrowAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → escrowAcc.owner ≠ d) :
    ∃ d, mint.extensions.permanentDelegate = some d ∧
         authorizeDebit mint escrowAcc d true amount = .ok none := by
  rcases tier4_has_permanentDelegate mint hTier4 with ⟨hKind, d, hDel⟩
  exact ⟨d, hDel, by unfold authorizeDebit; have hNe := hNeOwner d hDel; simp [hNe, hKind, hDel]⟩

/-- **Counterexample 5 (`hyperlane-sealevel-token-collateral/src/plugin.rs:412-434` &
    `hyperlane-sealevel-token/src/plugin.rs:332-354`) — LOW: `ata_payer` Rent Drain DoS**. -/
theorem counterexample_ata_payer_rent_drain_dos :
    let safeMint : Mint := ⟨.splToken, none, none, 10 ^ 9, 6, true, {}⟩
    let st : CollateralEscrowState := ⟨safeMint, 1000, 1000, 1_500_000, 890_880, 2_039_280⟩
    collateralTransferOut st 1000 false = .error .notRentExempt := rfl

/-! ### Part 4: IGP Fee Accounting (`hyperlane-sealevel-igp/src/processor.rs:325-588, 817-856`) -/
structure IgpState where
  igpLamports : Nat
  igpRentExempt : Nat
  paymentCount : Nat
  beneficiary : Pubkey
  deriving DecidableEq, Repr, Inhabited

def igpComputeGasFee (exchangeRate gasPrice gasAmount tokenDecimals : Nat) : Nat :=
  convertDecimals ((gasAmount * gasPrice * exchangeRate) / TOKEN_EXCHANGE_RATE_SCALE) tokenDecimals SOL_DECIMALS

def igpClaim (st : IgpState) (beneficiaryArg : Pubkey) : HlResult (IgpState × Nat) :=
  if beneficiaryArg ≠ st.beneficiary then .error .invalidArgument
  else
    let amount := st.igpLamports - st.igpRentExempt
    let remaining := st.igpLamports - amount
    if remaining < st.igpRentExempt then .error .notRentExempt
    else .ok ({ st with igpLamports := remaining }, amount)

/-- **Theorem 6 (`hyperlane-sealevel-igp/src/processor.rs:846-854`) — IGP Claim Preserves Rent**. -/
theorem igp_claim_preserves_rent {st st' : IgpState} {ben : Pubkey} {paid : Nat}
    (hOk : igpClaim st ben = .ok (st', paid)) :
    st'.igpLamports ≥ st'.igpRentExempt ∧ st'.igpLamports + paid = st.igpLamports := by
  unfold igpClaim at hOk; split at hOk; · cases hOk
  dsimp only at hOk; split at hOk; · cases hOk
  injection hOk with hEq; rcases hEq with ⟨rfl, rfl⟩; dsimp only; omega

/-! ### Part 5: 3 Universal First-Principles Laws (Safe `Tier0` + Equal Decimals Configuration) -/
structure HyperlaneEcoState where
  mailbox : MailboxState
  escrowBal : Nat
  remoteLiab : Nat
  attackerBal : Nat
  attackerClaim : Nat
  paused : Bool
  deriving Inhabited

inductive HyperlaneAction where
  | transferRemote (amount : Nat)
  | transferFromRemote (msgId : Nat) (amount : Nat) (ismOk : Bool)
  | claimMailboxFees (beneficiary : Pubkey)
  deriving DecidableEq, Repr

def hlStep (s : HyperlaneEcoState) (a : HyperlaneAction) : RuntimeResult HyperlaneEcoState :=
  match a with
  | .transferRemote amount =>
      if s.paused then .error (.ProgramError 1)
      else if s.attackerBal < amount then .error (.ProgramError 2)
      else .ok { s with
        escrowBal := s.escrowBal + amount, remoteLiab := s.remoteLiab + amount
        attackerBal := s.attackerBal - amount, attackerClaim := s.attackerClaim + amount }
  | .transferFromRemote msgId amount ismOk =>
      if s.paused then .error (.ProgramError 1)
      else match mailboxProcess s.mailbox MAILBOX_VERSION s.mailbox.localDomain msgId ismOk with
      | .error _ => .error (.ProgramError 3)
      | .ok mb' =>
          if s.attackerClaim < amount ∨ s.escrowBal < amount ∨ s.remoteLiab < amount then
            .error (.ProgramError 4)
          else .ok { s with
            mailbox := mb', escrowBal := s.escrowBal - amount, remoteLiab := s.remoteLiab - amount
            attackerBal := s.attackerBal + amount, attackerClaim := s.attackerClaim - amount }
  | .claimMailboxFees ben =>
      match mailboxClaimProtocolFees s.mailbox ben with
      | .error _ => .error (.ProgramError 5)
      | .ok (mb', _) => .ok { s with mailbox := mb' }

def hlStrongInv (s : HyperlaneEcoState) : Prop :=
  s.escrowBal ≥ s.remoteLiab ∧ s.remoteLiab ≥ s.attackerClaim ∧
  s.mailbox.inboxLocked = false ∧ s.mailbox.outboxLamports ≥ s.mailbox.outboxRentExempt ∧
  (∃ bound, ∀ id, id ≥ bound → s.mailbox.processedMessages id = false)

def hlEco : DeFiEcosystem HyperlaneEcoState HyperlaneAction := {
  sys := { init := hlStrongInv, step := hlStep }
  isPermissionless := fun _ => True
  netValue := fun _ s => s.attackerBal + s.attackerClaim
  vaultBal := fun s _ => s.escrowBal
  vaultLiabilities := fun s _ => s.remoteLiab
  maturedClaim := fun _ _ s => s.attackerClaim
  receivedValue := fun _ s s' => s'.attackerBal - s.attackerBal
}

theorem hlStrongInv_step {s s' : HyperlaneEcoState} {a : HyperlaneAction}
    (hInv : hlStrongInv s) (hStep : hlStep s a = .ok s') : hlStrongInv s' := by
  rcases hInv with ⟨hSolv, hRem, hLock, hRent, ⟨bound, hFresh⟩⟩
  cases a with
  | transferRemote amount =>
      unfold hlStep at hStep; dsimp only at hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      injection hStep with hEq; subst hEq
      dsimp only [hlStrongInv]; exact ⟨by omega, by omega, hLock, hRent, ⟨bound, hFresh⟩⟩
  | transferFromRemote msgId amount ismOk =>
      unfold hlStep at hStep; dsimp only at hStep; split at hStep; · cases hStep
      cases hm : mailboxProcess s.mailbox MAILBOX_VERSION s.mailbox.localDomain msgId ismOk with
      | error _ => rw [hm] at hStep; cases hStep
      | ok mb' =>
          rw [hm] at hStep; dsimp only at hStep; split at hStep; · cases hStep
          injection hStep with hEq; subst hEq
          have hMb := mailbox_process_prevents_replay hm
          have hLR : mb'.inboxLocked = false ∧ mb'.outboxLamports ≥ mb'.outboxRentExempt := by
            unfold mailboxProcess at hm
            split at hm; · cases hm
            split at hm; · cases hm
            split at hm; · cases hm
            split at hm; · cases hm
            split at hm; · cases hm
            injection hm with hmEq; subst hmEq; exact ⟨hLock, hRent⟩
          dsimp only [hlStrongInv]
          refine ⟨by omega, by omega, hLR.1, hLR.2, ⟨max bound (msgId + 1), ?_⟩⟩
          intro id hGe; rw [hMb.2.2.2 id (by omega)]; exact hFresh id (by omega)
  | claimMailboxFees ben =>
      unfold hlStep at hStep; dsimp only at hStep
      cases hc : mailboxClaimProtocolFees s.mailbox ben with
      | error _ => rw [hc] at hStep; cases hStep
      | ok p =>
          rw [hc] at hStep; dsimp only at hStep; injection hStep with hEq; subst hEq
          have hClaim := mailbox_claim_preserves_rent hc
          unfold mailboxClaimProtocolFees at hc; split at hc; · cases hc
          dsimp only at hc; split at hc; · cases hc
          injection hc with hcEq; rcases hcEq with ⟨rfl, _⟩
          exact ⟨hSolv, hRem, hLock, hClaim.1, ⟨bound, hFresh⟩⟩

/-- **Law I (`NoRiskFreeExtraction`) PROVED** for `Tier0` mints & equal decimals. -/
theorem hyperlane_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction hlEco attacker := by
  apply noRiskFreeExtraction_of_step hlEco hlStrongInv attacker
  · exact inductive_invariant hlEco.sys hlStrongInv (fun _ h => h) (fun _ _ _ hi hs => hlStrongInv_step hi hs)
  · exact fun _ _ _ hi hs => hlStrongInv_step hi hs
  · intro s a s' _ _ hStep; dsimp only [hlEco] at hStep ⊢
    cases a with
    | transferRemote amount =>
        unfold hlStep at hStep; dsimp only at hStep
        split at hStep; · cases hStep
        split at hStep; · cases hStep
        injection hStep with hEq; subst hEq; dsimp only; omega
    | transferFromRemote msgId amount ismOk =>
        unfold hlStep at hStep; dsimp only at hStep; split at hStep; · cases hStep
        cases hm : mailboxProcess s.mailbox MAILBOX_VERSION s.mailbox.localDomain msgId ismOk with
        | error _ => rw [hm] at hStep; cases hStep
        | ok mb' =>
            rw [hm] at hStep; dsimp only at hStep; split at hStep; · cases hStep
            injection hStep with hEq; subst hEq; dsimp only; omega
    | claimMailboxFees ben =>
        unfold hlStep at hStep; dsimp only at hStep
        cases hc : mailboxClaimProtocolFees s.mailbox ben with
        | error _ => rw [hc] at hStep; cases hStep
        | ok p => rw [hc] at hStep; dsimp only at hStep; injection hStep with hEq; subst hEq; exact Nat.le_refl _

/-- **Law II (`GlobalVaultSolvency`) PROVED** for `Tier0` mints. -/
theorem hyperlane_law2_global_vault_solvency : GlobalVaultSolvency hlEco :=
  globalVaultSolvency_of_inv hlEco hlStrongInv (fun _ h => h)
    (fun _ _ _ hi hs => hlStrongInv_step hi hs) (fun _ _ hi => hi.1)

/-- **Law III (`VaultLiveness`) PROVED** for `Tier0` mints & unpaused state. -/
theorem hyperlane_law3_vault_liveness : VaultLiveness hlEco (fun s => s.paused = false) := by
  apply vaultLiveness_of_inv hlEco hlStrongInv (fun s => s.paused = false)
    (fun _ h => h) (fun _ _ _ hi hs => hlStrongInv_step hi hs)
  intro s _ _ hInv hUnp _
  rcases hInv with ⟨hSolv, hRem, hLock, _, ⟨bound, hFresh⟩⟩
  have hNotProc : s.mailbox.processedMessages bound = false := hFresh bound (Nat.le_refl _)
  let mb' : MailboxState := { s.mailbox with
    processedCount := s.mailbox.processedCount + 1
    processedMessages := fun id => if id = bound then true else s.mailbox.processedMessages id }
  let s' : HyperlaneEcoState := { s with
    mailbox := mb', escrowBal := s.escrowBal - s.attackerClaim
    remoteLiab := s.remoteLiab - s.attackerClaim
    attackerBal := s.attackerBal + s.attackerClaim, attackerClaim := 0 }
  refine ⟨.transferFromRemote bound s.attackerClaim true, s', trivial, ?_, ?_⟩
  · dsimp only [hlEco, hlStep]
    have hMb : mailboxProcess s.mailbox MAILBOX_VERSION s.mailbox.localDomain bound true = .ok mb' := by
      unfold mailboxProcess; simp [hLock, hNotProc, mb']
    simp [hUnp, hMb, s']; omega
  · dsimp only [hlEco, s']; omega

end Solana.Protocols.HyperlaneSolana
