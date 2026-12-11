/-
  Solana/Protocols/OrderlyVault/Global.lean — Formal Security Verification of Orderly Network Solana Vault
  Source: `audits/orderly-solana/packages/solana/contracts/programs/solana-vault/src/`
  NOTE: Workspace `Cargo.toml:7` sets `[profile.release] overflow-checks = true`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.OrderlyVault
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def TOKEN_INDEX_USDC : Nat := 1
def TOKEN_INDEX_SOL  : Nat := 255
def SOL_TOKEN_HASH   : Nat := 1062196 -- symbolic keccak256("SOL")
def RENT_EXEMPT_MIN_0 : Nat := 890880 -- 0-byte account rent-exempt minimum (lamports)
def U64_MAX : Nat := 2 ^ 64 - 1
def SPL_TOKEN_PROGRAM_ID : Pubkey := 1001
def TOKEN_2022_PROGRAM_ID : Pubkey := 1002
def VAULT_SOL_KEY : Pubkey := 9001
inductive VaultErr where
  | insufficientFunds | brokerNotAllowed | tokenNotAllowed | invalidAccountId
  | zeroDepositAmount | insufficientWithdrawAmount | unauthorized | invalidSender
  | invalidInboundNonce | invalidMessageType | payloadNotFound | arithmeticOverflow
  | rentExemptError | invalidTokenProgram
  deriving DecidableEq, Repr
abbrev VaultResult (α : Type) := Except VaultErr α
private theorem ite_err_eq_ok {c : Prop} [Decidable c] {e : VaultErr} {x : VaultResult α} {y : α}
    (h : (if c then .error e else x) = .ok y) : ¬ c ∧ x = .ok y := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩
/-! ### On-Chain State (`state/oapp_state/`, `state/vault_state/`) -/
structure RateLimiter where
  capacity : Nat
  tokens : Nat
  refillPerSecond : Nat
  lastRefillTime : Nat
  deriving DecidableEq, Repr, Inhabited
/-- `state/oapp_state/peer.rs:33-44` — Exact 1:1 `RateLimiter::refill` under `overflow-checks = true`. -/
def rateLimiterRefill (rl : RateLimiter) (extraTokens currentTime : Nat) : VaultResult RateLimiter :=
  if currentTime > rl.lastRefillTime then
    let prod := (currentTime - rl.lastRefillTime) * rl.refillPerSecond
    if prod > U64_MAX then .error .arithmeticOverflow
    else if extraTokens + prod > U64_MAX then .error .arithmeticOverflow
    else .ok { rl with tokens := min rl.capacity (min U64_MAX (rl.tokens + extraTokens + prod)), lastRefillTime := currentTime }
  else .ok { rl with tokens := min rl.capacity (min U64_MAX (rl.tokens + extraTokens)), lastRefillTime := currentTime }
structure PeerState where
  address : Nat
  rateLimiter : Option RateLimiter
  deriving DecidableEq, Repr, Inhabited
structure VaultAuthorityState where
  owner : Pubkey
  depositNonce : Nat
  orderDelivery : Bool
  inboundNonce : Nat
  dstEid : Nat
  solChainId : Nat
  deriving DecidableEq, Repr, Inhabited
/-- `state/vault_state/vault_authority.rs:17-22` — Exact 1:1 `VaultAuthority::check_nonce`. -/
def checkNonce (va : VaultAuthorityState) (nonce : Nat) : Bool :=
  if va.orderDelivery && nonce != va.inboundNonce + 1 then false else true
structure WithdrawMsg where
  msgType : Nat
  receiver : Pubkey
  brokerIndex : Nat
  tokenIndex : Nat
  tokenAmount : Nat
  fee : Nat
  withdrawNonce : Nat
  deriving DecidableEq, Repr, Inhabited
structure ReceiverInfo where
  lamports : Nat
  dataLen : Nat
  executable : Bool
  ataFrozen : Pubkey → Bool
  tokenBal : Pubkey → Nat
  deriving Inhabited
structure VaultState where
  admin : Pubkey
  endpointDelegate : Pubkey
  vaultAuth : VaultAuthorityState
  peer : PeerState
  allowedBroker : Nat → Bool
  allowedToken : Nat → Bool
  withdrawBroker : Nat → Bool
  withdrawToken : Nat → Bool
  withdrawTokenMint : Nat → Pubkey
  tokenProgramId : Pubkey → Pubkey
  vaultTokenBal : Pubkey → Nat
  vaultTokenLiab : Pubkey → Nat
  solVaultBal : Nat
  solVaultLiab : Nat
  userCredit : Pubkey → Pubkey → Nat
  receivers : Pubkey → ReceiverInfo
  pendingPackets : Nat → Option (Nat × WithdrawMsg)
  paused : Bool
def rentExemptMin (dataLen : Nat) : Nat := RENT_EXEMPT_MIN_0 + dataLen * 6960
/-! ### Instructions (`instructions/vault_instr/`, `instructions/oapp_instr/`) -/
structure DepositArgs where
  user : Pubkey
  brokerHash : Nat
  tokenHash : Nat
  mint : Pubkey
  tokenAmount : Nat
  accountValid : Bool
  deriving DecidableEq, Repr
def applyDeposit (s : VaultState) (a : DepositArgs) : VaultState :=
  let r := s.receivers a.user
  { s with
    vaultAuth := { s.vaultAuth with depositNonce := s.vaultAuth.depositNonce + 1 },
    vaultTokenBal := fun m => if m = a.mint then s.vaultTokenBal m + a.tokenAmount else s.vaultTokenBal m,
    vaultTokenLiab := fun m => if m = a.mint then s.vaultTokenLiab m + a.tokenAmount else s.vaultTokenLiab m,
    receivers := fun u => if u = a.user then { r with tokenBal := fun m => if m = a.mint then r.tokenBal m - a.tokenAmount else r.tokenBal m } else s.receivers u }
/-- `instructions/vault_instr/deposit.rs:24-181` — Exact 1:1 SPL token deposit (`Program<'info, Token>`). -/
def stepDeposit (s : VaultState) (a : DepositArgs) : VaultResult VaultState :=
  if !a.accountValid then .error .invalidAccountId
  else if a.tokenAmount = 0 then .error .zeroDepositAmount
  else if !s.allowedBroker a.brokerHash then .error .brokerNotAllowed
  else if !s.allowedToken a.tokenHash || a.tokenHash = SOL_TOKEN_HASH then .error .tokenNotAllowed
  else if s.tokenProgramId a.mint ≠ SPL_TOKEN_PROGRAM_ID then .error .invalidTokenProgram
  else if (s.receivers a.user).tokenBal a.mint < a.tokenAmount then .error .insufficientFunds
  else if s.vaultAuth.depositNonce + 1 > U64_MAX then .error .arithmeticOverflow
  else .ok (applyDeposit s a)
def applyDepositSol (s : VaultState) (user : Pubkey) (amount : Nat) : VaultState :=
  let r := s.receivers user
  { s with
    vaultAuth := { s.vaultAuth with depositNonce := s.vaultAuth.depositNonce + 1 },
    solVaultBal := s.solVaultBal + amount, solVaultLiab := s.solVaultLiab + amount,
    receivers := fun u => if u = user then { r with lamports := r.lamports - amount } else s.receivers u }
/-- `instructions/vault_instr/deposit_sol.rs:21-163` — Exact 1:1 native SOL deposit. -/
def stepDepositSol (s : VaultState) (user : Pubkey) (brokerHash amount : Nat) (accountValid : Bool) : VaultResult VaultState :=
  if !accountValid then .error .invalidAccountId
  else if amount = 0 then .error .zeroDepositAmount
  else if !s.allowedBroker brokerHash then .error .brokerNotAllowed
  else if !s.allowedToken SOL_TOKEN_HASH then .error .tokenNotAllowed
  else if (s.receivers user).lamports < amount then .error .insufficientFunds
  else if s.vaultAuth.depositNonce + 1 > U64_MAX then .error .arithmeticOverflow
  else .ok (applyDepositSol s user amount)
structure LzReceiveArgs where
  sender : Nat
  nonce : Nat
  msg : WithdrawMsg
  tokenMint : Pubkey
  deriving DecidableEq, Repr
def clearPacket (s : VaultState) (nonce : Nat) : VaultState :=
  { s with
    vaultAuth := { s.vaultAuth with inboundNonce := nonce },
    pendingPackets := fun n => if n = nonce then none else s.pendingPackets n }
def debitCredit (s : VaultState) (rcvr key amt : Nat) : VaultState :=
  { s with userCredit := fun u k => if u = rcvr ∧ k = key then s.userCredit u k - amt else s.userCredit u k }
def settleSol (s : VaultState) (rcvr amt : Nat) : VaultState :=
  let r := s.receivers rcvr
  { debitCredit s rcvr VAULT_SOL_KEY amt with
    solVaultBal := s.solVaultBal - amt,
    solVaultLiab := s.solVaultLiab - amt,
    receivers := fun u => if u = rcvr then { r with lamports := r.lamports + amt } else s.receivers u }
def settleSpl (s : VaultState) (rcvr mint amt : Nat) : VaultState :=
  let r := s.receivers rcvr
  { debitCredit s rcvr mint amt with
    vaultTokenBal := fun m => if m = mint then s.vaultTokenBal m - amt else s.vaultTokenBal m,
    vaultTokenLiab := fun m => if m = mint then s.vaultTokenLiab m - amt else s.vaultTokenLiab m,
    receivers := fun u => if u = rcvr then { r with tokenBal := fun m => if m = mint then r.tokenBal m + amt else r.tokenBal m } else s.receivers u }
/-- `instructions/oapp_instr/oapp_lz_receive.rs:18-254` — Exact 1:1 `OAppLzReceive::apply`. -/
def stepLzReceive (s : VaultState) (a : LzReceiveArgs) : VaultResult VaultState :=
  if s.peer.address ≠ a.sender then .error .invalidSender
  else if !s.withdrawBroker a.msg.brokerIndex then .error .brokerNotAllowed
  else if !s.withdrawToken a.msg.tokenIndex then .error .tokenNotAllowed
  else if a.tokenMint ≠ s.withdrawTokenMint a.msg.tokenIndex then .error .tokenNotAllowed
  else if s.tokenProgramId a.tokenMint ≠ SPL_TOKEN_PROGRAM_ID then .error .invalidTokenProgram
  else if !checkNonce s.vaultAuth a.nonce then .error .invalidInboundNonce
  else if a.msg.msgType ≠ 0 && a.msg.msgType ≠ 1 then .error .invalidMessageType
  else match s.pendingPackets a.nonce with
  | none => .error .payloadNotFound
  | some (pktSender, pktMsg) =>
      if pktSender ≠ a.sender || pktMsg ≠ a.msg then .error .payloadNotFound
      else if a.msg.tokenAmount < a.msg.fee then .error .insufficientWithdrawAmount
      else
        let amt := a.msg.tokenAmount - a.msg.fee; let sClr := clearPacket s a.nonce; let r := sClr.receivers a.msg.receiver
        if a.msg.tokenIndex = TOKEN_INDEX_SOL then
          if r.lamports + amt < rentExemptMin r.dataLen || r.executable then .ok (debitCredit sClr a.msg.receiver VAULT_SOL_KEY amt)
          else if sClr.solVaultBal < amt then .error .insufficientFunds
          else if sClr.solVaultBal - amt > 0 && sClr.solVaultBal - amt < RENT_EXEMPT_MIN_0 then .error .rentExemptError
          else .ok (settleSol sClr a.msg.receiver amt)
        else
          if r.ataFrozen a.tokenMint then .ok (debitCredit sClr a.msg.receiver a.tokenMint amt)
          else if sClr.vaultTokenBal a.tokenMint < amt then .error .insufficientFunds
          else .ok (settleSpl sClr a.msg.receiver a.tokenMint amt)
/-- `instructions/oapp_instr/transfer_admin.rs:19-23` — Updates `admin` WITHOUT updating `endpointDelegate`. -/
def stepTransferAdmin (s : VaultState) (signer newAdmin : Pubkey) : VaultResult VaultState :=
  if signer ≠ s.admin then .error .unauthorized else .ok { s with admin := newAdmin }
/-! ### Transition System & 3 Universal First-Principles Laws -/
inductive VaultAction where
  | deposit (a : DepositArgs)
  | depositSol (user : Pubkey) (brokerHash amount : Nat) (accountValid : Bool)
  | lzReceive (a : LzReceiveArgs)
  | transferAdmin (signer newAdmin : Pubkey)
  deriving DecidableEq, Repr
def toRuntimeResult {α : Type} : VaultResult α → RuntimeResult α
  | .ok x => .ok x | .error _ => .error (.ProgramError 1)
def vaultStep (s : VaultState) (act : VaultAction) : RuntimeResult VaultState :=
  toRuntimeResult <| match act with
  | .deposit a => stepDeposit s a | .depositSol u b am v => stepDepositSol s u b am v
  | .lzReceive a => stepLzReceive s a | .transferAdmin sg na => stepTransferAdmin s sg na
def VaultInv (s : VaultState) : Prop :=
  (∀ m, s.vaultTokenBal m ≥ s.vaultTokenLiab m) ∧ (s.solVaultBal ≥ s.solVaultLiab) ∧
  (∀ n sender msg, s.pendingPackets n = some (sender, msg) → msg.tokenAmount ≥ msg.fee →
    let key := if msg.tokenIndex = TOKEN_INDEX_SOL then VAULT_SOL_KEY else s.withdrawTokenMint msg.tokenIndex
    s.userCredit msg.receiver key ≥ msg.tokenAmount - msg.fee) ∧
  (∀ n₁ n₂ s₁ s₂ m₁ m₂, s.pendingPackets n₁ = some (s₁, m₁) → s.pendingPackets n₂ = some (s₂, m₂) → m₁.receiver = m₂.receiver → n₁ = n₂)
def vaultInit (s : VaultState) : Prop := VaultInv s ∧ s.paused = false
def userNetValue (m u : Pubkey) (s : VaultState) : Nat :=
  (s.receivers u).lamports + (s.receivers u).tokenBal m + s.userCredit u VAULT_SOL_KEY + s.userCredit u m
def orderlyEco (trackedMint : Pubkey) : DeFiEcosystem VaultState VaultAction := {
  sys := { init := vaultInit, step := vaultStep },
  isPermissionless := fun act => match act with | .transferAdmin _ _ => False | _ => True,
  netValue := userNetValue trackedMint,
  vaultBal := fun s k => if k = VAULT_SOL_KEY then s.solVaultBal else s.vaultTokenBal k,
  vaultLiabilities := fun s k => if k = VAULT_SOL_KEY then s.solVaultLiab else s.vaultTokenLiab k,
  maturedClaim := fun u k s => s.userCredit u k,
  receivedValue := fun u s s' => ((s'.receivers u).lamports - (s.receivers u).lamports) + ((s'.receivers u).tokenBal trackedMint - (s.receivers u).tokenBal trackedMint) }
private theorem toRuntimeResult_ok {α : Type} {r : VaultResult α} {x : α} (h : toRuntimeResult r = .ok x) : r = .ok x := by
  cases r with | ok v => simp [toRuntimeResult] at h; rw [h] | error _ => simp [toRuntimeResult] at h
theorem stepDeposit_ok {s s' : VaultState} {a : DepositArgs} (h : stepDeposit s a = .ok s') :
    s.tokenProgramId a.mint = SPL_TOKEN_PROGRAM_ID ∧ (s.receivers a.user).tokenBal a.mint ≥ a.tokenAmount ∧ s' = applyDeposit s a := by
  unfold stepDeposit at h
  have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
  have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨hTp, h⟩ := ite_err_eq_ok h; have ⟨hBal, h⟩ := ite_err_eq_ok h
  have ⟨_, h⟩ := ite_err_eq_ok h; injection h with hEq; exact ⟨Decidable.of_not_not hTp, by omega, hEq.symm⟩
theorem stepDepositSol_ok {s s' : VaultState} {u : Pubkey} {b amt : Nat} {v : Bool} (h : stepDepositSol s u b amt v = .ok s') :
    (s.receivers u).lamports ≥ amt ∧ s' = applyDepositSol s u amt := by
  unfold stepDepositSol at h
  have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
  have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨hBal, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
  injection h with hEq; exact ⟨by omega, hEq.symm⟩
theorem stepLzReceive_ok {s s' : VaultState} {a : LzReceiveArgs} (h : stepLzReceive s a = .ok s') :
    a.tokenMint = s.withdrawTokenMint a.msg.tokenIndex ∧ s.tokenProgramId a.tokenMint = SPL_TOKEN_PROGRAM_ID ∧
    s.pendingPackets a.nonce = some (a.sender, a.msg) ∧ a.msg.tokenAmount ≥ a.msg.fee ∧
    (let amt := a.msg.tokenAmount - a.msg.fee; let sClr := clearPacket s a.nonce
     (a.msg.tokenIndex = TOKEN_INDEX_SOL ∧ (s' = debitCredit sClr a.msg.receiver VAULT_SOL_KEY amt ∨
       (sClr.solVaultBal ≥ amt ∧ s' = settleSol sClr a.msg.receiver amt))) ∨
     (a.msg.tokenIndex ≠ TOKEN_INDEX_SOL ∧ (s' = debitCredit sClr a.msg.receiver a.tokenMint amt ∨
       (sClr.vaultTokenBal a.tokenMint ≥ amt ∧ s' = settleSpl sClr a.msg.receiver a.tokenMint amt)))) := by
  unfold stepLzReceive at h
  have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
  have ⟨hMint, h⟩ := ite_err_eq_ok h; have ⟨hTp, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
  cases hp : s.pendingPackets a.nonce with
  | none => rw [hp] at h; cases h
  | some p =>
      rcases p with ⟨ps, pm⟩; rw [hp] at h; dsimp only at h
      have ⟨hMatch, h⟩ := ite_err_eq_ok h; have ⟨hFee, h⟩ := ite_err_eq_ok h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hMatch
      have hPs : ps = a.sender := Decidable.of_not_not hMatch.1; have hPm : pm = a.msg := Decidable.of_not_not hMatch.2
      refine ⟨Decidable.of_not_not hMint, Decidable.of_not_not hTp, by simp [hPs, hPm], by omega, ?_⟩
      by_cases hSol : a.msg.tokenIndex = TOKEN_INDEX_SOL
      · simp only [hSol, ite_true] at h; left; refine ⟨hSol, ?_⟩
        by_cases hF : (((clearPacket s a.nonce).receivers a.msg.receiver).lamports + (a.msg.tokenAmount - a.msg.fee) <
            rentExemptMin ((clearPacket s a.nonce).receivers a.msg.receiver).dataLen || ((clearPacket s a.nonce).receivers a.msg.receiver).executable) = true
        · simp only [hF, ite_true] at h; left; injection h with hEq; exact hEq.symm
        · simp only [hF] at h; right; have ⟨hB, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; injection h with hEq; exact ⟨by omega, hEq.symm⟩
      · simp only [hSol, ite_false] at h; right; refine ⟨hSol, ?_⟩
        by_cases hF : ((clearPacket s a.nonce).receivers a.msg.receiver).ataFrozen a.tokenMint = true
        · simp only [hF, ite_true] at h; left; injection h with hEq; exact hEq.symm
        · simp only [hF] at h; right; have ⟨hB, h⟩ := ite_err_eq_ok h; injection h with hEq; exact ⟨by omega, hEq.symm⟩
/-! ### Theorems 1–3: Inductive Invariant, Law I (`NoRiskFreeExtraction`), Law II (`GlobalVaultSolvency`) -/
theorem vaultStep_preserves_inv {s s' : VaultState} {act : VaultAction} (hInv : VaultInv s) (hStep : vaultStep s act = .ok s') : VaultInv s' := by
  rcases hInv with ⟨hTok, hSol, hPkt, hUniq⟩
  cases act with
  | deposit a =>
      have ⟨_, _, hEq⟩ := stepDeposit_ok (toRuntimeResult_ok hStep); subst hEq; refine ⟨fun m => ?_, hSol, hPkt, hUniq⟩
      simp only [applyDeposit]; by_cases hm : m = a.mint
      · subst hm; simp only [ite_true]; have := hTok a.mint; omega
      · simp only [hm, ite_false]; exact hTok m
  | depositSol u b amt v =>
      have ⟨_, hEq⟩ := stepDepositSol_ok (toRuntimeResult_ok hStep); subst hEq; exact ⟨hTok, by simp only [applyDepositSol]; omega, hPkt, hUniq⟩
  | lzReceive a =>
      have ⟨_, _, hp, _, hBr⟩ := stepLzReceive_ok (toRuntimeResult_ok hStep)
      have hUniqClr : ∀ n₁ n₂ s₁ s₂ m₁ m₂, (clearPacket s a.nonce).pendingPackets n₁ = some (s₁, m₁) →
          (clearPacket s a.nonce).pendingPackets n₂ = some (s₂, m₂) → m₁.receiver = m₂.receiver → n₁ = n₂ := by
        intro n₁ n₂ s₁ s₂ m₁ m₂ h₁ h₂ hR; simp only [clearPacket] at h₁ h₂
        by_cases hn1 : n₁ = a.nonce; · simp [hn1] at h₁
        by_cases hn2 : n₂ = a.nonce; · simp [hn2] at h₂
        simp [hn1] at h₁; simp [hn2] at h₂; exact hUniq n₁ n₂ s₁ s₂ m₁ m₂ h₁ h₂ hR
      have hPktClr : ∀ k n snd m, (clearPacket s a.nonce).pendingPackets n = some (snd, m) → m.tokenAmount ≥ m.fee →
          let key := if m.tokenIndex = TOKEN_INDEX_SOL then VAULT_SOL_KEY else s.withdrawTokenMint m.tokenIndex
          (debitCredit (clearPacket s a.nonce) a.msg.receiver k (a.msg.tokenAmount - a.msg.fee)).userCredit m.receiver key ≥ m.tokenAmount - m.fee := by
        intro k n snd m hpn hge; simp only [clearPacket, debitCredit] at hpn ⊢
        by_cases hn : n = a.nonce; · simp [hn] at hpn
        simp [hn] at hpn
        have hNe : m.receiver ≠ a.msg.receiver := fun hR => hn (hUniq n a.nonce snd a.sender m a.msg hpn hp hR)
        have hc := hPkt n snd m hpn hge; simp only [hNe, false_and, ite_false]; exact hc
      rcases hBr with ⟨_, hEq | ⟨hBal, hEq⟩⟩ | ⟨_, hEq | ⟨hBal, hEq⟩⟩
      · subst hEq; exact ⟨hTok, hSol, hPktClr VAULT_SOL_KEY, hUniqClr⟩
      · subst hEq; exact ⟨hTok, by simp only [settleSol, clearPacket]; omega, hPktClr VAULT_SOL_KEY, hUniqClr⟩
      · subst hEq; exact ⟨hTok, hSol, hPktClr a.tokenMint, hUniqClr⟩
      · subst hEq; refine ⟨fun m => ?_, hSol, hPktClr a.tokenMint, hUniqClr⟩
        simp only [settleSpl, clearPacket]; by_cases hm : m = a.tokenMint
        · subst hm; simp only [ite_true]; have := hTok a.tokenMint; omega
        · simp only [hm, ite_false]; exact hTok m
  | transferAdmin sg na =>
      have h := toRuntimeResult_ok hStep; dsimp only at h; unfold stepTransferAdmin at h
      have ⟨_, h⟩ := ite_err_eq_ok h; injection h with hEq; subst hEq; exact ⟨hTok, hSol, hPkt, hUniq⟩
theorem orderly_law1_no_risk_free_extraction (trackedMint attacker : Pubkey) :
    NoRiskFreeExtraction (orderlyEco trackedMint) attacker := by
  have hReachInv : ∀ s, Reachable (orderlyEco trackedMint).sys s → VaultInv s :=
    inductive_invariant (orderlyEco trackedMint).sys VaultInv (fun _ hi => hi.1) (fun _ _ _ hi hs => vaultStep_preserves_inv hi hs)
  apply noRiskFreeExtraction_of_step (orderlyEco trackedMint) VaultInv attacker hReachInv (fun _ _ _ hi hs => vaultStep_preserves_inv hi hs)
  intro s act s' hInv hPerm hStep; rcases hInv with ⟨_, _, hPkt, _⟩
  cases act with
  | deposit a =>
      have ⟨_, _, hEq⟩ := stepDeposit_ok (toRuntimeResult_ok hStep); subst hEq; simp only [orderlyEco, userNetValue, applyDeposit]
      by_cases hu : attacker = a.user
      · subst hu; by_cases hm : trackedMint = a.mint <;> simp [hm] <;> omega
      · simp [hu]
  | depositSol u b amt v =>
      have ⟨_, hEq⟩ := stepDepositSol_ok (toRuntimeResult_ok hStep); subst hEq; simp only [orderlyEco, userNetValue, applyDepositSol]
      by_cases hu : attacker = u <;> simp [hu] <;> omega
  | lzReceive a =>
      have ⟨hMint, _, hp, hFee, hBr⟩ := stepLzReceive_ok (toRuntimeResult_ok hStep)
      have hCred := hPkt a.nonce a.sender a.msg hp hFee; dsimp only at hCred
      rcases hBr with ⟨hIsSol, hEq | ⟨_, hEq⟩⟩ | ⟨hNotSol, hEq | ⟨_, hEq⟩⟩
      · subst hEq; simp only [hIsSol, ite_true] at hCred; simp only [orderlyEco, userNetValue, debitCredit, clearPacket]
        by_cases hu : attacker = a.msg.receiver
        · subst hu; by_cases hm : trackedMint = VAULT_SOL_KEY <;> simp [hm] <;> omega
        · simp [hu]
      · subst hEq; simp only [hIsSol, ite_true] at hCred; simp only [orderlyEco, userNetValue, settleSol, debitCredit, clearPacket]
        by_cases hu : attacker = a.msg.receiver
        · subst hu; by_cases hm : trackedMint = VAULT_SOL_KEY <;> simp [hm] <;> omega
        · simp [hu]
      · subst hEq; simp only [hNotSol, ite_false] at hCred; rw [← hMint] at hCred; simp only [orderlyEco, userNetValue, debitCredit, clearPacket]
        by_cases hu : attacker = a.msg.receiver
        · subst hu; by_cases hs : VAULT_SOL_KEY = a.tokenMint <;> by_cases hm : trackedMint = a.tokenMint <;> simp [hs, hm] <;> omega
        · simp [hu]
      · subst hEq; simp only [hNotSol, ite_false] at hCred; rw [← hMint] at hCred; simp only [orderlyEco, userNetValue, settleSpl, debitCredit, clearPacket]
        by_cases hu : attacker = a.msg.receiver
        · subst hu; by_cases hs : VAULT_SOL_KEY = a.tokenMint <;> by_cases hm : trackedMint = a.tokenMint <;> simp [hs, hm] <;> omega
        · simp [hu]
  | transferAdmin _ _ => exact False.elim hPerm
theorem orderly_law2_global_vault_solvency (trackedMint : Pubkey) :
    GlobalVaultSolvency (orderlyEco trackedMint) := by
  apply globalVaultSolvency_of_inv (orderlyEco trackedMint) VaultInv
    (fun _ hi => hi.1) (fun _ _ _ hi hs => vaultStep_preserves_inv hi hs)
  intro s v hInv; rcases hInv with ⟨hTok, hSol, _, _⟩; simp only [orderlyEco]
  by_cases hv : v = VAULT_SOL_KEY
  · subst hv; simp [hSol]
  · simp [hv, hTok v]
/-! ### Concrete Counterexamples (Findings 1–6) & Law III Refutation -/
private def mkBaseState (rl : Option RateLimiter) (rcvr : ReceiverInfo)
    (solBal : Nat) (msg : WithdrawMsg) (mint : Pubkey) : VaultState :=
  let amt := msg.tokenAmount - msg.fee; let isSol := msg.tokenIndex = TOKEN_INDEX_SOL
  let key := if isSol then VAULT_SOL_KEY else mint
  { admin := 1, endpointDelegate := 1, vaultAuth := ⟨1, 0, true, 0, 30100, 900900900⟩, peer := ⟨777, rl⟩,
    allowedBroker := fun _ => true, allowedToken := fun _ => true,
    withdrawBroker := fun _ => true, withdrawToken := fun _ => true,
    withdrawTokenMint := fun _ => mint, tokenProgramId := fun _ => SPL_TOKEN_PROGRAM_ID,
    vaultTokenBal := fun _ => 2000000, vaultTokenLiab := fun m => if !isSol ∧ m = mint then amt else 0,
    solVaultBal := solBal, solVaultLiab := if isSol then amt else 0,
    userCredit := fun u k => if u = msg.receiver ∧ k = key then amt else 0,
    receivers := fun u => if u = msg.receiver then rcvr else default,
    pendingPackets := fun n => if n = 1 then some (777, msg) else none, paused := false }
/-- **Finding 1 (`oapp_lz_receive.rs:109-124, 148-192`)**: Silent SOL withdrawal clear (permanent freeze). -/
theorem counterexample_sol_withdraw_silent_freeze :
    let msg : WithdrawMsg := ⟨0, 42, 1, TOKEN_INDEX_SOL, 500000, 0, 1⟩
    let s := mkBaseState none ⟨0, 0, false, fun _ => false, fun _ => 0⟩ 2000000 msg 2001
    ∃ s', stepLzReceive s ⟨777, 1, msg, 2001⟩ = .ok s' ∧ s'.pendingPackets 1 = none ∧
      (s'.receivers 42).lamports = 0 ∧ s'.solVaultBal = 2000000 ∧ s'.userCredit 42 VAULT_SOL_KEY = 0 := by
  intro msg s
  exact ⟨debitCredit (clearPacket s 1) 42 VAULT_SOL_KEY 500000,
    by simp [stepLzReceive, s, mkBaseState, msg, checkNonce, clearPacket, debitCredit, TOKEN_INDEX_SOL, rentExemptMin, RENT_EXEMPT_MIN_0, SPL_TOKEN_PROGRAM_ID],
    rfl, rfl, rfl, by simp [debitCredit, clearPacket, s, mkBaseState, msg, TOKEN_INDEX_SOL]⟩
/-- **Finding 2 (`oapp_lz_receive.rs:109-124, 235-237`)**: Frozen ATA silent withdrawal clear. -/
theorem counterexample_frozen_ata_silent_freeze :
    let msg : WithdrawMsg := ⟨0, 42, 1, TOKEN_INDEX_USDC, 1000000, 0, 1⟩
    let s := mkBaseState none ⟨2000000, 0, false, fun _ => true, fun _ => 0⟩ 2000000 msg 2001
    ∃ s', stepLzReceive s ⟨777, 1, msg, 2001⟩ = .ok s' ∧ s'.pendingPackets 1 = none ∧
      (s'.receivers 42).tokenBal 2001 = 0 ∧ s'.vaultTokenBal 2001 = 2000000 ∧ s'.userCredit 42 2001 = 0 := by
  intro msg s
  exact ⟨debitCredit (clearPacket s 1) 42 2001 1000000,
    by simp [stepLzReceive, s, mkBaseState, msg, checkNonce, clearPacket, debitCredit, TOKEN_INDEX_USDC, TOKEN_INDEX_SOL, SPL_TOKEN_PROGRAM_ID],
    rfl, rfl, rfl, by simp [debitCredit, clearPacket, s, mkBaseState, msg, TOKEN_INDEX_USDC, TOKEN_INDEX_SOL]⟩
/-- **Finding 3 (`oapp_lz_receive.rs:30, 105-254`, `peer.rs:11-56`)**: `RateLimiter` completely bypassed. -/
theorem counterexample_rate_limiter_bypassed :
    let rl : RateLimiter := ⟨100, 0, 0, 1700000000⟩
    let msg : WithdrawMsg := ⟨0, 42, 1, TOKEN_INDEX_USDC, 1000000, 0, 1⟩
    let s := mkBaseState (some rl) ⟨2000000, 0, false, fun _ => false, fun _ => 0⟩ 2000000 msg 2001
    ∃ s', stepLzReceive s ⟨777, 1, msg, 2001⟩ = .ok s' ∧ (s'.receivers 42).tokenBal 2001 = 1000000 ∧ s'.peer.rateLimiter = some rl := by
  intro rl msg s
  exact ⟨settleSpl (clearPacket s 1) 42 2001 1000000,
    by simp [stepLzReceive, s, mkBaseState, msg, checkNonce, clearPacket, settleSpl, debitCredit, TOKEN_INDEX_USDC, TOKEN_INDEX_SOL, SPL_TOKEN_PROGRAM_ID],
    by simp [settleSpl, clearPacket, s, mkBaseState, msg], rfl⟩
/-- **Finding 4 (`state/oapp_state/peer.rs:38`, `Cargo.toml:7`)**: `RateLimiter::refill` unchecked `u64` overflow. -/
theorem counterexample_rate_limiter_refill_overflow :
    rateLimiterRefill ⟨10 ^ 15, 0, 10 ^ 12, 1700000000⟩ 0 1720000000 = .error .arithmeticOverflow := by
  simp [rateLimiterRefill, U64_MAX]
/-- **Finding 5 (`instructions/oapp_instr/transfer_admin.rs:19-23`)**: Stale LayerZero Endpoint delegate. -/
theorem counterexample_transfer_admin_retains_delegate :
    let s := mkBaseState none default 2000000 ⟨0, 42, 1, TOKEN_INDEX_USDC, 1000, 0, 1⟩ 2001
    ∃ s', stepTransferAdmin s 1 99 = .ok s' ∧ s'.admin = 99 ∧ s'.endpointDelegate = 1 := ⟨_, rfl, rfl, rfl⟩
/-- **Finding 6 (`oapp_lz_receive.rs:161-175`)**: `sol_vault` rent-exempt boundary DoS. -/
theorem counterexample_sol_vault_rent_boundary_dos :
    let msg : WithdrawMsg := ⟨0, 42, 1, TOKEN_INDEX_SOL, 1000000, 0, 1⟩
    let s := mkBaseState none ⟨0, 0, false, fun _ => false, fun _ => 0⟩ 1500000 msg 2001
    stepLzReceive s ⟨777, 1, msg, 2001⟩ = .error .rentExemptError := by
  intro msg s
  simp [stepLzReceive, s, mkBaseState, msg, checkNonce, clearPacket, TOKEN_INDEX_SOL, rentExemptMin, RENT_EXEMPT_MIN_0, SPL_TOKEN_PROGRAM_ID]
/-- **Refutation of Unconditional Law III (`VaultLiveness`)**. -/
theorem orderly_law3_unconditional_liveness_refuted :
    ¬ VaultLiveness (orderlyEco 2001) (fun s => s.paused = false) := by
  intro hLive
  let msg : WithdrawMsg := ⟨0, 42, 1, TOKEN_INDEX_SOL, 500000, 0, 1⟩
  let s := mkBaseState none ⟨0, 0, false, fun _ => false, fun _ => 0⟩ 2000000 msg 2001
  have hInit : vaultInit s := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro m; simp [s, mkBaseState, msg, TOKEN_INDEX_SOL]
    · simp [s, mkBaseState, msg, TOKEN_INDEX_SOL]
    · intro n snd m hp _; simp [s, mkBaseState] at hp; rcases hp with ⟨rfl, rfl, rfl⟩; simp [s, mkBaseState, msg, TOKEN_INDEX_SOL]
    · intro n₁ n₂ s₁ s₂ m₁ m₂ h₁ h₂ _; simp [s, mkBaseState] at h₁ h₂; omega
  have hPos : (orderlyEco 2001).maturedClaim 42 VAULT_SOL_KEY s > 0 := by simp [orderlyEco, s, mkBaseState, msg, TOKEN_INDEX_SOL]
  rcases hLive s 42 VAULT_SOL_KEY (.init hInit) rfl hPos with ⟨act, s', hPerm, hStep, hRec⟩
  cases act with
  | deposit a =>
      have ⟨_, _, hEq⟩ := stepDeposit_ok (toRuntimeResult_ok hStep); subst hEq; simp only [orderlyEco, applyDeposit] at hRec
      by_cases hu : (42 : Pubkey) = a.user
      · rw [← hu] at hRec; by_cases hm : (2001 : Pubkey) = a.mint <;> simp [s, mkBaseState, msg, TOKEN_INDEX_SOL, hm] at hRec
      · simp [hu, s, mkBaseState, msg, TOKEN_INDEX_SOL] at hRec
  | depositSol u b amt v =>
      have ⟨_, hEq⟩ := stepDepositSol_ok (toRuntimeResult_ok hStep); subst hEq; simp only [orderlyEco, applyDepositSol] at hRec
      by_cases hu : (42 : Pubkey) = u
      · rw [← hu] at hRec; simp [s, mkBaseState, msg, TOKEN_INDEX_SOL] at hRec
      · simp [hu, s, mkBaseState, msg, TOKEN_INDEX_SOL] at hRec
  | lzReceive a =>
      have h := toRuntimeResult_ok hStep; dsimp only at h
      have ⟨hMint, _, hp, _, _⟩ := stepLzReceive_ok h
      simp [s, mkBaseState] at hp hMint; rcases hp with ⟨hN, hS, hM⟩
      cases a; simp only at hN hS hM hMint; subst hN; subst hS; subst hM; subst hMint
      simp [stepLzReceive, s, mkBaseState, msg, checkNonce, clearPacket, debitCredit, TOKEN_INDEX_SOL, rentExemptMin, RENT_EXEMPT_MIN_0, SPL_TOKEN_PROGRAM_ID] at h
      subst h; simp [orderlyEco, s, mkBaseState, msg, TOKEN_INDEX_SOL] at hRec
  | transferAdmin _ _ => exact False.elim hPerm
end Solana.Protocols.OrderlyVault
