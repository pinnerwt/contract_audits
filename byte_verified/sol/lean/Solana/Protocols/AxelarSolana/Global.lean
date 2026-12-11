/-
  Solana/Protocols/AxelarSolana/Global.lean — Formal Security Verification of Axelar Amplifier Solana
  Programs: `solana-axelar-gateway`, `solana-axelar-its`, `solana-axelar-gas-service`,
            `solana-axelar-governance` (v1.1.2, Anchor 1.2.0)
  NOTE: Workspace `Cargo.toml:217-218` sets `[profile.release] overflow-checks = true`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.AxelarSolana
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
/-! ### Part 1: Constants, Errors & Helper Lemmas -/
def MAX_SIGNER_SLOTS : Nat := 256
def U64_MAX : Nat := 18446744073709551615
def U128_MAX : Nat := 340282366920938463463374607431768211455
def FLOW_EPOCH_SECS : Nat := 21600 -- 6 hours (`flow_state.rs:5`)
def TREASURY_MIN_RENT : Nat := 890880
inductive AxelarError where
  | slotOutOfBounds | slotAlreadyVerified | invalidMerkleProof | sigFailed
  | verifierSetTooOld | invalidDomainSeparator | signingSessionNotValid
  | messageAlreadyApproved | messageNotApproved | invalidMessageHash | invalidCallerPda
  | duplicateVerifierSet | notLatestVerifierSet | rotationCooldownNotDone
  | paused | untrustedChain | invalidAmount | flowLimitExceeded | arithmeticOverflow
  | mintExtensionMismatch | insufficientVaultBalance | unauthorized | rentNotExempt
  | tokenError (e : TokenError)
  deriving DecidableEq, Repr
abbrev AxelarResult (α : Type) := Except AxelarError α
private theorem ite_err_eq_ok {α ε : Type} {P : Prop} [Decidable P] {e : ε} {r : Except ε α} {x : α}
    (h : (if P then Except.error e else r) = Except.ok x) : ¬ P ∧ r = Except.ok x := by
  by_cases hp : P
  · simp [hp] at h
  · simp [hp] at h; exact ⟨hp, h⟩
def liftAxelar {α : Type} : AxelarResult α → RuntimeResult α
  | .ok a => .ok a
  | .error _ => .error (.ProgramError 1)
private theorem liftAxelar_ok {α : Type} {r : AxelarResult α} {a : α}
    (h : liftAxelar r = .ok a) : r = .ok a := by
  cases r with
  | ok v => simp [liftAxelar] at h; subst h; rfl
  | error e => simp [liftAxelar] at h
/-! ### Part 2: `solana-axelar-gateway` — Verifier Set, Quorum & Replay Protection -/
/-- `gateway/src/state/config.rs:8-25` -/
structure GatewayConfig where
  currentEpoch : Nat
  prevVerifierSetRetention : Nat
  minRotationDelay : Nat
  lastRotationTimestamp : Nat
  operator : Pubkey
  domainSeparator : Nat
  deriving DecidableEq, Repr, Inhabited
/-- `gateway/src/state/verification_session.rs:228-260` -/
structure SigVerificationSession where
  accumulatedThreshold : Nat
  slotVerified : Nat → Bool
  signingVerifierSetHash : Nat
  deriving Inhabited
def SigVerificationSession.isValid (s : SigVerificationSession) : Bool :=
  s.accumulatedThreshold == U128_MAX
/-- `gateway/src/state/verification_session.rs:86-223` — `process_signature` -/
def processSignature (cfg : GatewayConfig) (sess : SigVerificationSession)
    (trackerHash trackerEpoch leafDomainSep leafPos leafWeight leafQuorum : Nat)
    (merkleOk sigOk : Bool) : AxelarResult SigVerificationSession :=
  if cfg.domainSeparator ≠ leafDomainSep then .error .invalidDomainSeparator
  else if cfg.currentEpoch < trackerEpoch ∨ cfg.currentEpoch - trackerEpoch ≥ cfg.prevVerifierSetRetention then
    .error .verifierSetTooOld
  else if leafPos ≥ MAX_SIGNER_SLOTS then .error .slotOutOfBounds
  else if sess.slotVerified leafPos then .error .slotAlreadyVerified
  else if !merkleOk then .error .invalidMerkleProof
  else if !sigOk then .error .sigFailed
  else if sess.signingVerifierSetHash ≠ trackerHash then .error .sigFailed
  else
    let acc1 := Nat.min U128_MAX (sess.accumulatedThreshold + leafWeight)
    let acc2 := if acc1 ≥ leafQuorum then U128_MAX else acc1
    .ok { accumulatedThreshold := acc2
          slotVerified := fun i => if i = leafPos then true else sess.slotVerified i
          signingVerifierSetHash := sess.signingVerifierSetHash }
/-- **Theorem 1 (`verification_session.rs:165-199`)**:
    Double-counting any verifier slot (including under ECDSA malleability) is impossible,
    and unrelated slots are preserved (frame condition). -/
theorem gateway_slot_no_double_count {cfg : GatewayConfig} {sess sess' : SigVerificationSession}
    {tHash tEpoch dSep pos wt q : Nat} {mOk sOk : Bool}
    (hOk : processSignature cfg sess tHash tEpoch dSep pos wt q mOk sOk = .ok sess') :
    pos < MAX_SIGNER_SLOTS ∧ sess.slotVerified pos = false ∧ sess'.slotVerified pos = true ∧
    processSignature cfg sess' tHash tEpoch dSep pos wt q mOk sOk = .error .slotAlreadyVerified ∧
    (∀ i, i ≠ pos → sess'.slotVerified i = sess.slotVerified i) := by
  unfold processSignature at hOk
  have ⟨h1, hOk⟩ := ite_err_eq_ok hOk; have ⟨h2, hOk⟩ := ite_err_eq_ok hOk
  have ⟨h3, hOk⟩ := ite_err_eq_ok hOk; have ⟨h4, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
  have hFalse : sess.slotVerified pos = false := by cases h : sess.slotVerified pos <;> simp_all
  refine ⟨Nat.lt_of_not_le h3, hFalse, by simp, ?_, fun i hi => by simp [hi]⟩
  unfold processSignature; simp [h1, h2, h3]
/-- `gateway/src/state/incoming_message.rs:34-57` — One-shot message lifecycle -/
inductive MsgStatus where | none | approved | executed deriving DecidableEq, Repr, Inhabited
structure GatewayMessages where
  status : Nat → MsgStatus
  msgHash : Nat → Nat
  deriving Inhabited
/-- `gateway/src/instructions/validate_message.rs:13-64` -/
def validateMessage (gm : GatewayMessages) (cmdId mHash : Nat) (callerPdaOk : Bool) :
    AxelarResult GatewayMessages :=
  if gm.status cmdId ≠ .approved then .error .messageNotApproved
  else if gm.msgHash cmdId ≠ mHash then .error .invalidMessageHash
  else if !callerPdaOk then .error .invalidCallerPda
  else .ok { status := fun id => if id = cmdId then .executed else gm.status id, msgHash := gm.msgHash }
/-- **Theorem 2 (`approve_message.rs:37-98`, `validate_message.rs:19-44`)**:
    One-shot GMP replay protection: once validated, `cmdId` cannot be re-validated,
    and all unrelated `command_id`s are untouched. -/
theorem gateway_message_one_shot {gm gm' : GatewayMessages} {cmdId mHash : Nat} {pdaOk : Bool}
    (hOk : validateMessage gm cmdId mHash pdaOk = .ok gm') :
    gm.status cmdId = .approved ∧ gm'.status cmdId = .executed ∧
    validateMessage gm' cmdId mHash pdaOk = .error .messageNotApproved ∧
    (∀ id, id ≠ cmdId → gm'.status id = gm.status id) := by
  unfold validateMessage at hOk
  have ⟨h1, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
  refine ⟨Classical.byContradiction h1, by simp, ?_, fun id hid => by simp [hid]⟩
  unfold validateMessage; simp
/-! ### Part 3: `solana-axelar-its` — Flow Limits, Token-2022 Extensions & Counterexamples -/
/-- `its/src/state/flow_state.rs:15-20` -/
structure FlowState where
  flowLimit : Option Nat
  flowIn : Nat
  flowOut : Nat
  epoch : Nat
  deriving DecidableEq, Repr, Inhabited
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff; split <;> split <;> omega
/-- `its/src/state/flow_state.rs:45-79` — `FlowState::update_flow` -/
def updateFlow (fs : FlowState) (curEpoch amount : Nat) (isIn : Bool) : AxelarResult FlowState :=
  match fs.flowLimit with
  | none => .ok fs
  | some lim =>
    let fi := if fs.epoch ≠ curEpoch then 0 else fs.flowIn
    let fo := if fs.epoch ≠ curEpoch then 0 else fs.flowOut
    if amount > lim then .error .flowLimitExceeded
    else
      let toAdd := if isIn then fi else fo
      let toCmp := if isIn then fo else fi
      if toAdd + amount > U64_MAX then .error .arithmeticOverflow
      else if absDiff (toAdd + amount) toCmp > lim then .error .flowLimitExceeded
      else .ok (if isIn then { flowLimit := some lim, flowIn := toAdd + amount, flowOut := fo, epoch := curEpoch }
                else { flowLimit := some lim, flowIn := fi, flowOut := toAdd + amount, epoch := curEpoch })
/-- **Theorem 3 (`flow_state.rs:45-79`)**:
    Every succeeding flow update bounds both transfer size and net epoch flow `|flowIn - flowOut| ≤ flowLimit`. -/
theorem its_flow_limit_sound {fs fs' : FlowState} {curEpoch amount lim : Nat} {isIn : Bool}
    (hLim : fs.flowLimit = some lim)
    (hOk : updateFlow fs curEpoch amount isIn = .ok fs') :
    amount ≤ lim ∧ absDiff fs'.flowIn fs'.flowOut ≤ lim := by
  unfold updateFlow at hOk; rw [hLim] at hOk; simp only at hOk
  have ⟨h1, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨h3, hOk⟩ := ite_err_eq_ok hOk
  cases isIn <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3 hOk <;> cases hOk
  · exact ⟨Nat.le_of_not_lt h1, by dsimp; rw [absDiff_comm]; exact Nat.le_of_not_lt h3⟩
  · exact ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h3⟩
/-- `its/src/state/token_manager.rs:94-159` — `TokenManager::Type::supports_mint_extensions` -/
inductive TmType where | native | mintBurnFrom | lockUnlock | lockUnlockFee | mintBurn
  deriving DecidableEq, Repr
def supportsMintExtensions (ty : TmType) (mint : Mint) : Bool :=
  let hasFee := mint.extensions.transferFee.isSome
  match ty, hasFee with
  | .lockUnlock, true => false
  | .lockUnlockFee, false => false
  | _, _ => true
/-- **Counterexample 1 (`its/src/state/token_manager.rs:147-159`) — `Tier4` `PermanentDelegate` Vault Drain**:
    `supports_mint_extensions` checks ONLY `TransferFeeConfig` and accepts any `Tier4` mint with
    `PermanentDelegate`. The permanent delegate can debit `token_manager_ata` directly without
    `token_manager_pda` signing, breaking `GlobalVaultSolvency`. -/
theorem counterexample_its_permanent_delegate_vault_drain
    {mint : Mint} {vaultAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNoFee : mint.extensions.transferFee = none)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → vaultAcc.owner ≠ d) :
    supportsMintExtensions .lockUnlock mint = true ∧
    ∃ d, mint.extensions.permanentDelegate = some d ∧
         authorizeDebit mint vaultAcc d true amount = .ok none := by
  constructor
  · simp [supportsMintExtensions, hNoFee]
  · cases hPk : mint.programKind with
    | splToken =>
      exfalso; simp [classifyMint, RiskTier.ofProfile, hPk] at hTier4
      split at hTier4 <;> simp_all
    | token2022 =>
      cases hPd : mint.extensions.permanentDelegate with
      | none =>
        exfalso; simp [classifyMint, RiskTier.ofProfile, hPk, hPd] at hTier4
        split at hTier4 <;> try contradiction
        split at hTier4 <;> try contradiction
        split at hTier4 <;> contradiction
      | some d =>
        exact ⟨d, rfl, by simp [authorizeDebit, hPk, hNeOwner d hPd, hPd]⟩
/-- `its/src/instructions/interchain_token/interchain_transfer.rs:162,291-300` — Outbound `LockUnlockFee` -/
def outboundLockUnlockFee (amount fee : Nat) : AxelarResult Nat :=
  if amount == 0 then .error .invalidAmount
  else if fee > amount then .error .arithmeticOverflow
  else .ok (amount - fee)
/-- `its/src/instructions/gmp/interchain_transfer.rs:123` — Inbound `ExecuteInterchainTransfer` guard -/
def inboundAmountCheck (amount : Nat) : AxelarResult Unit :=
  if amount == 0 then .error .invalidAmount else .ok ()
/-- **Counterexample 2 (`interchain_transfer.rs:162,291-300` vs `gmp/interchain_transfer.rs:123`)**:
    Outbound `LockUnlockFee` checks `amount == 0` BEFORE subtracting `fee`. When `amount = 1` and
    `fee = 1`, outbound succeeds with net `transferred = 0`, emitting a 0-amount GMP message that
    reverts on inbound execution, burning user gas and tokens. -/
theorem counterexample_its_lock_unlock_fee_zero_net_gmp :
    outboundLockUnlockFee 1 1 = .ok 0 ∧ inboundAmountCheck 0 = .error .invalidAmount := by
  simp [outboundLockUnlockFee, inboundAmountCheck]
/-! ### Part 4: `solana-axelar-governance` — Operator Privilege Escalation Counterexample -/
/-- `governance/src/state/governance_config.rs:15-33` -/
structure GovConfig where
  chainHash : Nat
  addressHash : Nat
  minEtaDelay : Nat
  operator : Pubkey
  deriving DecidableEq, Repr, Inhabited
/-- `governance/src/instructions/update_config.rs:4-27` — `operator` alone can overwrite GMP origin! -/
def govUpdateConfig (cfg : GovConfig) (signer : Pubkey)
    (newChain newAddr newDelay : Option Nat) : AxelarResult GovConfig :=
  if signer ≠ cfg.operator then .error .unauthorized
  else
    let d := newDelay.getD cfg.minEtaDelay
    if d < 3600 ∨ d > 86400 then .error .invalidAmount
    else .ok { chainHash := newChain.getD cfg.chainHash
               addressHash := newAddr.getD cfg.addressHash
               minEtaDelay := d, operator := cfg.operator }
/-- `governance/src/instructions/process_gmp.rs:59-81` — `ensure_authorized_gmp_command` -/
def govCheckGmpOrigin (cfg : GovConfig) (srcChainHash srcAddrHash : Nat) : Bool :=
  srcChainHash == cfg.chainHash && srcAddrHash == cfg.addressHash
/-- **Counterexample 3 (`governance/src/instructions/update_config.rs:4-27`) — Operator Governance Takeover**:
    `update_config` lets `operator` unilaterally overwrite `(chain_hash, address_hash)` to an
    attacker-controlled `(evilChain, evilAddr)` WITHOUT `governance_config` PDA signing. -/
theorem counterexample_governance_operator_takeover
    (origChain origAddr evilChain evilAddr : Nat) (op : Pubkey) (hNe : evilChain ≠ origChain) :
    let cfg0 : GovConfig := { chainHash := origChain, addressHash := origAddr, minEtaDelay := 3600, operator := op }
    govCheckGmpOrigin cfg0 evilChain evilAddr = false ∧
    ∃ cfg1, govUpdateConfig cfg0 op (some evilChain) (some evilAddr) none = .ok cfg1 ∧
            govCheckGmpOrigin cfg1 evilChain evilAddr = true := by
  intro cfg0
  refine ⟨by simp [cfg0, govCheckGmpOrigin, hNe],
          { cfg0 with chainHash := evilChain, addressHash := evilAddr },
          by simp [cfg0, govUpdateConfig], by simp [govCheckGmpOrigin]⟩
/-! ### Part 5: `solana-axelar-gas-service` + Full Composed ITS Ecosystem & 3 First-Principles Laws -/
structure AxelarState where
  paused : Bool
  gasTreasuryLamports : Nat
  gasOperator : Pubkey
  vaultBal : Pubkey → Nat
  vaultLiab : Pubkey → Nat
  userBal : Pubkey → Pubkey → Nat
  userClaim : Pubkey → Pubkey → Nat
  mintFeeBps : Pubkey → Nat -- 0 for `LockUnlock` (`Tier0`), ≤ 10000 for `LockUnlockFee` (`Tier1`)
  deriving Inhabited
/-- Exact SPL Token-2022 ceiling transfer fee: `ceil(amount * bps / 10000)`. -/
def calcFee (amount bps : Nat) : Nat :=
  if bps == 0 ∨ amount == 0 then 0 else (amount * bps + 9999) / 10000
theorem calcFee_le (amount bps : Nat) (hBps : bps ≤ 10000) : calcFee amount bps ≤ amount := by
  unfold calcFee; split
  · exact Nat.zero_le _
  · have hMul : amount * bps ≤ amount * 10000 := Nat.mul_le_mul_left amount hBps
    omega
inductive AxelarAction where
  | outboundLock (user mint : Pubkey) (amount : Nat)
  | inboundUnlock (user mint : Pubkey) (amount : Nat)
  | payGas (sender : Pubkey) (amount : Nat)
  | collectGas (signer receiver : Pubkey) (amount : Nat)
  | setPause (isUpgradeAuth : Bool) (p : Bool)
  deriving DecidableEq, Repr
def stepAxelarRaw (s : AxelarState) (a : AxelarAction) : AxelarResult AxelarState :=
  match a with
  | .outboundLock user mint amount =>
    if s.paused then .error .paused
    else if amount == 0 then .error .invalidAmount
    else if s.userBal user mint < amount then .error .insufficientVaultBalance
    else
      let fee := calcFee amount (s.mintFeeBps mint)
      if fee > amount then .error .arithmeticOverflow
      else
        let net := amount - fee
        .ok { s with
          userBal := fun u m => if u = user ∧ m = mint then s.userBal u m - amount else s.userBal u m
          vaultBal := fun m => if m = mint then s.vaultBal m + net else s.vaultBal m
          vaultLiab := fun m => if m = mint then s.vaultLiab m + net else s.vaultLiab m
          userClaim := fun u m => if u = user ∧ m = mint then s.userClaim u m + net else s.userClaim u m }
  | .inboundUnlock user mint amount =>
    if s.paused then .error .paused
    else if amount == 0 then .error .invalidAmount
    else if s.userClaim user mint < amount then .error .invalidAmount
    else if s.vaultBal mint < amount then .error .insufficientVaultBalance
    else if s.vaultLiab mint < amount then .error .insufficientVaultBalance
    else
      let fee := calcFee amount (s.mintFeeBps mint)
      if fee > amount then .error .arithmeticOverflow
      else
        let net := amount - fee
        .ok { s with
          vaultBal := fun m => if m = mint then s.vaultBal m - amount else s.vaultBal m
          vaultLiab := fun m => if m = mint then s.vaultLiab m - amount else s.vaultLiab m
          userClaim := fun u m => if u = user ∧ m = mint then s.userClaim u m - amount else s.userClaim u m
          userBal := fun u m => if u = user ∧ m = mint then s.userBal u m + net else s.userBal u m }
  | .payGas _ amount =>
    if amount == 0 then .error .invalidAmount
    else .ok { s with gasTreasuryLamports := s.gasTreasuryLamports + amount }
  | .collectGas signer _ amount =>
    if signer ≠ s.gasOperator then .error .unauthorized
    else if amount == 0 then .error .invalidAmount
    else if s.gasTreasuryLamports < amount + TREASURY_MIN_RENT then .error .rentNotExempt
    else .ok { s with gasTreasuryLamports := s.gasTreasuryLamports - amount }
  | .setPause isAuth p =>
    if !isAuth then .error .unauthorized else .ok { s with paused := p }
def stepAxelar (s : AxelarState) (a : AxelarAction) : RuntimeResult AxelarState :=
  liftAxelar (stepAxelarRaw s a)
def axelarEco (initS : AxelarState → Prop) (focusMint : Pubkey) :
    DeFiEcosystem AxelarState AxelarAction := {
  sys := { init := initS, step := stepAxelar }
  isPermissionless := fun a => match a with
    | .outboundLock _ _ _ | .inboundUnlock _ _ _ | .payGas _ _ => True
    | .collectGas _ _ _ | .setPause _ _ => False
  netValue := fun u s => s.userBal u focusMint + s.userClaim u focusMint
  vaultBal := fun s v => s.vaultBal v
  vaultLiabilities := fun s v => s.vaultLiab v
  maturedClaim := fun u v s =>
    let amt := Nat.min (s.userClaim u v) (s.vaultLiab v)
    amt - calcFee amt (s.mintFeeBps v)
  receivedValue := fun u s s' => s'.userBal u focusMint - s.userBal u focusMint
}
/-- Global inductive invariant for `Tier0` (`LockUnlock`) & `Tier1` (`LockUnlockFee`) ITS + Gas Service. -/
def AxelarInv (s : AxelarState) : Prop :=
  s.gasTreasuryLamports ≥ TREASURY_MIN_RENT ∧
  (∀ m, s.mintFeeBps m ≤ 10000) ∧
  (∀ m, s.vaultBal m ≥ s.vaultLiab m)
theorem stepAxelar_preserves_inv {s s' : AxelarState} {a : AxelarAction}
    (hInv : AxelarInv s) (hStep : stepAxelar s a = .ok s') : AxelarInv s' := by
  have hOk := liftAxelar_ok hStep; rcases hInv with ⟨hRent, hBps, hSolv⟩
  cases a with
  | outboundLock user mint amount =>
    unfold stepAxelarRaw at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hOk; refine ⟨hRent, hBps, fun m => ?_⟩
    by_cases hm : m = mint
    · subst hm; simp; have := hSolv m; omega
    · simp [hm]; exact hSolv m
  | inboundUnlock user mint amount =>
    unfold stepAxelarRaw at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hOk; refine ⟨hRent, hBps, fun m => ?_⟩
    by_cases hm : m = mint
    · subst hm; simp; have := hSolv m; omega
    · simp [hm]; exact hSolv m
  | payGas _ amount =>
    unfold stepAxelarRaw at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    exact ⟨by dsimp; omega, hBps, hSolv⟩
  | collectGas _ _ amount =>
    unfold stepAxelarRaw at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hR, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    exact ⟨by dsimp; omega, hBps, hSolv⟩
  | setPause _ _ =>
    unfold stepAxelarRaw at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    exact ⟨hRent, hBps, hSolv⟩
/-- **Theorem 4 (Law I — `NoRiskFreeExtraction`)**:
    No finite sequence of permissionless ITS/Gas actions can strictly increase `netValue attacker`. -/
theorem axelar_no_risk_free_extraction (initS : AxelarState → Prop) (focusMint attacker : Pubkey)
    (hInit : ∀ s, initS s → AxelarInv s) :
    NoRiskFreeExtraction (axelarEco initS focusMint) attacker := by
  have hReachInv : ∀ s, Reachable (axelarEco initS focusMint).sys s → AxelarInv s :=
    inductive_invariant _ AxelarInv hInit (fun _ _ _ hi hs => stepAxelar_preserves_inv hi hs)
  apply noRiskFreeExtraction_of_step _ AxelarInv attacker hReachInv
    (fun _ _ _ hi hs => stepAxelar_preserves_inv hi hs)
  intro s a s' _ hPerm hStep
  have hOk := liftAxelar_ok hStep
  cases a with
  | collectGas _ _ _ => cases hPerm
  | setPause _ _ => cases hPerm
  | payGas _ _ =>
    unfold stepAxelarRaw at hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk; exact Nat.le_refl _
  | outboundLock user mint amount =>
    unfold stepAxelarRaw at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hBal, hOk⟩ := ite_err_eq_ok hOk; have ⟨hFee, hOk⟩ := ite_err_eq_ok hOk
    cases hOk; dsimp [axelarEco]
    by_cases h : attacker = user ∧ focusMint = mint
    · rcases h with ⟨rfl, rfl⟩; simp; omega
    · simp [h]
  | inboundUnlock user mint amount =>
    unfold stepAxelarRaw at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨hCl, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨hFee, hOk⟩ := ite_err_eq_ok hOk
    cases hOk; dsimp [axelarEco]
    by_cases h : attacker = user ∧ focusMint = mint
    · rcases h with ⟨rfl, rfl⟩; simp; omega
    · simp [h]
/-- **Theorem 5 (Law II — `GlobalVaultSolvency`)**:
    In every reachable state (`Tier0` & `Tier1` mints), every ITS vault covers all liabilities. -/
theorem axelar_global_vault_solvency (initS : AxelarState → Prop) (focusMint : Pubkey)
    (hInit : ∀ s, initS s → AxelarInv s) :
    GlobalVaultSolvency (axelarEco initS focusMint) :=
  globalVaultSolvency_of_inv (axelarEco initS focusMint) AxelarInv hInit
    (fun _ _ _ hi hs => stepAxelar_preserves_inv hi hs) (fun _ v hi => hi.2.2 v)
/-- **Theorem 6 (Law III — `VaultLiveness`)**:
    In every unpaused reachable state, every user with positive matured net claim on `focusMint`
    can permissionlessly unlock and receive at least their matured net claim. -/
theorem axelar_vault_liveness (initS : AxelarState → Prop) (focusMint : Pubkey)
    (hInit : ∀ s, initS s → AxelarInv s) :
    ∀ s u, Reachable (axelarEco initS focusMint).sys s → s.paused = false →
      (axelarEco initS focusMint).maturedClaim u focusMint s > 0 →
      ∃ a s', (axelarEco initS focusMint).isPermissionless a ∧
        (axelarEco initS focusMint).sys.step s a = .ok s' ∧
        (axelarEco initS focusMint).receivedValue u s s' ≥
          (axelarEco initS focusMint).maturedClaim u focusMint s := by
  intro s u hReach hUnp hPos
  have hInv : AxelarInv s :=
    inductive_invariant _ AxelarInv hInit (fun _ _ _ hi hs => stepAxelar_preserves_inv hi hs) s hReach
  rcases hInv with ⟨_, hBps, hSolv⟩
  let amt := Nat.min (s.userClaim u focusMint) (s.vaultLiab focusMint)
  have hAmtPos : amt > 0 := by
    dsimp [axelarEco] at hPos; omega
  have hAmtNe0 : (amt == 0) = false := by
    cases h : (amt == 0)
    · rfl
    · simp at h; omega
  have hFeeLe : calcFee amt (s.mintFeeBps focusMint) ≤ amt := calcFee_le amt _ (hBps focusMint)
  have hClaimLe : amt ≤ s.userClaim u focusMint := Nat.min_le_left _ _
  have hLiabLe : amt ≤ s.vaultLiab focusMint := Nat.min_le_right _ _
  have hBalLe : amt ≤ s.vaultBal focusMint := Nat.le_trans hLiabLe (hSolv focusMint)
  let net := amt - calcFee amt (s.mintFeeBps focusMint)
  let s' : AxelarState := { s with
    vaultBal := fun m => if m = focusMint then s.vaultBal m - amt else s.vaultBal m
    vaultLiab := fun m => if m = focusMint then s.vaultLiab m - amt else s.vaultLiab m
    userClaim := fun u' m => if u' = u ∧ m = focusMint then s.userClaim u' m - amt else s.userClaim u' m
    userBal := fun u' m => if u' = u ∧ m = focusMint then s.userBal u' m + net else s.userBal u' m }
  refine ⟨.inboundUnlock u focusMint amt, s', trivial, ?_, ?_⟩
  · simp [axelarEco, stepAxelar, liftAxelar, stepAxelarRaw, hUnp, hAmtNe0,
      Nat.not_lt.mpr hClaimLe, Nat.not_lt.mpr hBalLe, Nat.not_lt.mpr hLiabLe,
      Nat.not_lt.mpr hFeeLe, s', net]
  · dsimp [axelarEco, s', net]; simp [amt]
end Solana.Protocols.AxelarSolana
