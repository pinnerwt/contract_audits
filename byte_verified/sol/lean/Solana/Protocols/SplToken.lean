/-
  Solana/Protocols/SplToken.lean — Shared On-Chain Foundation for SPL Token & Token-2022

  Models BOTH Solana token standards and their exact semantic differences:
    1. Legacy SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, immutable, no extensions)
    2. SPL Token-2022 (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`, upgradeable, extensions:
       TransferFee, TransferHook, PermanentDelegate, MintCloseAuthority)

  Every DeFi protocol built in `Solana/Protocols/<Proto>/` should import this module
  for CPI token transfers, mints, burns, and extension-safety preconditions.
-/

import Solana.FeatureGates
import Solana.Sbpf.Types
import Solana.Sbpf.Proofs
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi

namespace Solana.Protocols.SplToken

open Solana.Runtime
open Solana.Sbpf

/-- Maximum value of a Solana SPL Token `u64` amount (`2^64 - 1`). -/
def MAX_U64 : Nat := 2 ^ 64 - 1

/-- Basis points denominator for Token-2022 `TransferFee` (`10_000 = 100%`). -/
def MAX_FEE_BPS : Nat := 10000

/-- Distinguishes Legacy SPL Token (`Tokenkeg`) from Token-2022 (`TokenzQd`). -/
inductive TokenProgramKind where
  | splToken    -- Legacy `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` (no extensions)
  | token2022   -- `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb` (extensions enabled)
  deriving DecidableEq, Repr, Inhabited

namespace TokenProgramKind

@[inline] def programId : TokenProgramKind → Pubkey
  | .splToken  => SPL_TOKEN_PROGRAM_ID
  | .token2022 => SPL_TOKEN_2022_PROGRAM_ID

end TokenProgramKind

/-- Token-2022 `TransferFee` configuration on a Mint. -/
structure TransferFeeConfig where
  feeBps : Nat      -- 0..10000
  maxFee : Nat      -- Maximum fee withheld per transfer
  deriving DecidableEq, Repr, Inhabited

/--
  Exact Token-2022 transfer fee calculation (`spl_token_2022::extension::transfer_fee::TransferFee::calculate_fee`):
    - If `feeBps = 0` or `amount = 0`, fee is `0`.
    - If `feeBps ≥ 10000`, fee is `min amount maxFee`.
    - Otherwise, ceiling division `ceil(amount * feeBps / 10000)` capped at `maxFee` (and `≤ amount`).
-/
def calculateTransferFee (cfg : TransferFeeConfig) (amount : Nat) : Nat :=
  if cfg.feeBps = 0 || amount = 0 then
    0
  else if cfg.feeBps ≥ MAX_FEE_BPS then
    Nat.min amount cfg.maxFee
  else
    let num := amount * cfg.feeBps
    let rawFee := (num + MAX_FEE_BPS - 1) / MAX_FEE_BPS
    Nat.min amount (Nat.min rawFee cfg.maxFee)

/-- Token-2022 Mint Extensions relevant to DeFi security & conservation. -/
structure MintExtensions where
  transferFee       : Option TransferFeeConfig := none
  transferHook      : Option Pubkey := none          -- External CPI callback during transfer!
  permanentDelegate : Option Pubkey := none          -- Can debit/burn ANY token account of this mint!
  nonTransferable   : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- SPL Token / Token-2022 Mint state. -/
structure Mint where
  programKind     : TokenProgramKind
  mintAuthority   : Option Pubkey
  freezeAuthority : Option Pubkey
  supply          : Nat
  decimals        : Nat
  isInitialized   : Bool
  extensions      : MintExtensions := {}
  deriving DecidableEq, Repr, Inhabited

/-- Account lifecycle state (`AccountState` in `spl-token`). -/
inductive TokenAccountState where
  | uninitialized
  | initialized
  | frozen
  deriving DecidableEq, Repr, Inhabited

/-- SPL Token / Token-2022 Token Account state. -/
structure TokenAccount where
  programKind     : TokenProgramKind
  mint            : Pubkey
  owner           : Pubkey
  amount          : Nat
  delegate        : Option Pubkey := none
  delegatedAmount : Nat := 0
  state           : TokenAccountState := .initialized
  closeAuthority  : Option Pubkey := none
  /-- Token-2022 withheld transfer fees accumulated in this account (separate from spendable `amount`). -/
  withheldFees    : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- SPL Token / Token-2022 ledger state indexed by account `Pubkey`. -/
structure TokenState where
  /-- Pinned on-chain bytecode digest & active `FeatureSet` for this token program deployment. -/
  codeDigest : Nat
  features   : FeatureSet
  mints      : Pubkey → Option Mint
  accounts   : Pubkey → Option TokenAccount

namespace TokenState

@[inline] def setMint (s : TokenState) (pk : Pubkey) (m : Mint) : TokenState :=
  { s with mints := fun k => if k = pk then some m else s.mints k }

@[inline] def setAccount (s : TokenState) (pk : Pubkey) (a : TokenAccount) : TokenState :=
  { s with accounts := fun k => if k = pk then some a else s.accounts k }

@[inline] def deleteAccount (s : TokenState) (pk : Pubkey) : TokenState :=
  { s with accounts := fun k => if k = pk then none else s.accounts k }

end TokenState

/-- SPL Token instruction error codes (mapped into `RuntimeError.ProgramError` or dedicated `TokenError`). -/
inductive TokenError where
  | AccountNotInitialized
  | AccountFrozen
  | MintMismatch
  | ProgramKindMismatch
  | DecimalsMismatch
  | OwnerOrDelegateMismatch
  | InsufficientFunds
  | InsufficientDelegatedAmount
  | Overflow
  | NonTransferable
  | NonZeroBalanceOnClose
  | MissingAuthority
  | MissingSignature
  deriving DecidableEq, Repr

abbrev TokenResult (α : Type) := Except TokenError α

/-- Outcome of a `transferChecked` instruction, exposing exact fee & CPI transfer-hook metadata
    so DeFi protocols MUST account for both fee shortfall and reentrancy! -/
structure TransferOutcome where
  newState          : TokenState
  amountDebited     : Nat
  feeWithheld       : Nat
  amountDelivered   : Nat
  triggeredHookProg : Option Pubkey   -- `some hookProg` iff Token-2022 TransferHook CPI fires!

/--
  Check whether `signer` is authorized to debit `amount` from `src` (owner, delegate, or
  Token-2022 `permanentDelegate`), returning the updated `delegatedAmount` if delegate was used.
-/
def authorizeDebit (mint : Mint) (src : TokenAccount) (signer : Pubkey)
    (isSigner : Bool) (amount : Nat) : TokenResult (Option Nat) :=
  if !isSigner then
    .error .MissingSignature
  else if src.owner = signer then
    .ok none
  else if mint.programKind = .token2022 && mint.extensions.permanentDelegate = some signer then
    -- Token-2022 Permanent Delegate bypasses owner & delegate checks!
    .ok none
  else if src.delegate = some signer then
    if src.delegatedAmount < amount then
      .error .InsufficientDelegatedAmount
    else
      .ok (some (src.delegatedAmount - amount))
  else
    .error .OwnerOrDelegateMismatch

/--
  Exact `transfer_checked` semantics for BOTH Legacy SPL Token and Token-2022:
    - Validates program kind consistency (`src`, `dst`, `mint` all owned by `kind`)
    - Rejects uninitialized / frozen accounts, mint mismatch, decimals mismatch
    - Enforces Token-2022 `nonTransferable`, `transferFee`, `permanentDelegate`, and reports `transferHook`
    - Handles self-transfer (`srcPk == dstPk`) faithfully
-/
def transferChecked (st : TokenState) (kind : TokenProgramKind)
    (srcPk mintPk dstPk authorityPk : Pubkey) (authorityIsSigner : Bool)
    (amount expectedDecimals : Nat) : TokenResult TransferOutcome :=
  match st.mints mintPk, st.accounts srcPk, st.accounts dstPk with
  | some mint, some src, some dst =>
      if !mint.isInitialized || src.state = .uninitialized || dst.state = .uninitialized then
        .error .AccountNotInitialized
      else if mint.programKind ≠ kind || src.programKind ≠ kind || dst.programKind ≠ kind then
        .error .ProgramKindMismatch
      else if src.mint ≠ mintPk || dst.mint ≠ mintPk then
        .error .MintMismatch
      else if mint.decimals ≠ expectedDecimals then
        .error .DecimalsMismatch
      else if src.state = .frozen || dst.state = .frozen then
        .error .AccountFrozen
      else if kind = .token2022 && mint.extensions.nonTransferable then
        .error .NonTransferable
      else if src.amount < amount then
        .error .InsufficientFunds
      else
        match authorizeDebit mint src authorityPk authorityIsSigner amount with
        | .error e => .error e
        | .ok newDelegatedOpt =>
            let fee :=
              match kind, mint.extensions.transferFee with
              | .token2022, some cfg => calculateTransferFee cfg amount
              | _, _                 => 0
            let delivered := amount - fee
            let hookProg :=
              match kind with
              | .token2022 => mint.extensions.transferHook
              | .splToken  => none
            if srcPk = dstPk then
              -- Self-transfer: spendable amount decreases by `fee`, `withheldFees` increases by `fee`
              let src' : TokenAccount := {
                src with
                amount          := src.amount - fee
                withheldFees    := src.withheldFees + fee
                delegatedAmount := match newDelegatedOpt with | some d => d | none => src.delegatedAmount
              }
              .ok {
                newState          := st.setAccount srcPk src'
                amountDebited     := amount
                feeWithheld       := fee
                amountDelivered   := delivered
                triggeredHookProg := hookProg
              }
            else if dst.amount + delivered > MAX_U64 then
              .error .Overflow
            else
              let src' : TokenAccount := {
                src with
                amount          := src.amount - amount
                delegatedAmount := match newDelegatedOpt with | some d => d | none => src.delegatedAmount
              }
              let dst' : TokenAccount := {
                dst with
                amount       := dst.amount + delivered
                withheldFees := dst.withheldFees + fee
              }
              let st1 := st.setAccount srcPk src'
              let st2 := st1.setAccount dstPk dst'
              .ok {
                newState          := st2
                amountDebited     := amount
                feeWithheld       := fee
                amountDelivered   := delivered
                triggeredHookProg := hookProg
              }
  | _, _, _ => .error .AccountNotInitialized

/-- Exact `mint_to` semantics (checked `u64` supply & account balance overflow). -/
def mintTo (st : TokenState) (kind : TokenProgramKind)
    (mintPk dstPk authorityPk : Pubkey) (authorityIsSigner : Bool)
    (amount : Nat) : TokenResult TokenState :=
  match st.mints mintPk, st.accounts dstPk with
  | some mint, some dst =>
      if !mint.isInitialized || dst.state = .uninitialized then
        .error .AccountNotInitialized
      else if mint.programKind ≠ kind || dst.programKind ≠ kind then
        .error .ProgramKindMismatch
      else if dst.mint ≠ mintPk then
        .error .MintMismatch
      else if dst.state = .frozen then
        .error .AccountFrozen
      else if !authorityIsSigner then
        .error .MissingSignature
      else if mint.mintAuthority ≠ some authorityPk then
        .error .MissingAuthority
      else if mint.supply + amount > MAX_U64 || dst.amount + amount > MAX_U64 then
        .error .Overflow
      else
        let mint' := { mint with supply := mint.supply + amount }
        let dst'  := { dst  with amount := dst.amount  + amount }
        .ok ((st.setMint mintPk mint').setAccount dstPk dst')
  | _, _ => .error .AccountNotInitialized

/-- Exact `burn` semantics (supports owner, delegate, and Token-2022 `permanentDelegate`). -/
def burn (st : TokenState) (kind : TokenProgramKind)
    (srcPk mintPk authorityPk : Pubkey) (authorityIsSigner : Bool)
    (amount : Nat) : TokenResult TokenState :=
  match st.mints mintPk, st.accounts srcPk with
  | some mint, some src =>
      if !mint.isInitialized || src.state = .uninitialized then
        .error .AccountNotInitialized
      else if mint.programKind ≠ kind || src.programKind ≠ kind then
        .error .ProgramKindMismatch
      else if src.mint ≠ mintPk then
        .error .MintMismatch
      else if src.state = .frozen then
        .error .AccountFrozen
      else if src.amount < amount || mint.supply < amount then
        .error .InsufficientFunds
      else
        match authorizeDebit mint src authorityPk authorityIsSigner amount with
        | .error e => .error e
        | .ok newDelegatedOpt =>
            let mint' := { mint with supply := mint.supply - amount }
            let src'  := {
              src with
              amount          := src.amount - amount
              delegatedAmount := match newDelegatedOpt with | some d => d | none => src.delegatedAmount
            }
            .ok ((st.setMint mintPk mint').setAccount srcPk src')
  | _, _ => .error .AccountNotInitialized

/-! ### Machine-Checked Theorems for DeFi Protocol Consumers -/

/-- `calculateTransferFee` NEVER exceeds the transferred `amount`. -/
theorem calculateTransferFee_le_amount (cfg : TransferFeeConfig) (amount : Nat) :
    calculateTransferFee cfg amount ≤ amount := by
  unfold calculateTransferFee
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_left _ _

/-- **Theorem 1 (Universal Token Conservation Including Withheld Fees)**:
    For BOTH Legacy SPL Token and Token-2022 (`srcPk ≠ dstPk`), `transferChecked` strictly
    conserves `src.amount + dst.amount + dst.withheldFees`! -/
theorem transferChecked_conserves_total
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    {src dst : TokenAccount}
    (hsrc : st.accounts srcPk = some src)
    (hdst : st.accounts dstPk = some dst)
    (hne  : srcPk ≠ dstPk)
    (h    : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    ∃ src' dst',
      out.newState.accounts srcPk = some src' ∧
      out.newState.accounts dstPk = some dst' ∧
      src'.amount + dst'.amount + dst'.withheldFees = src.amount + dst.amount + dst.withheldFees := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    simp [hm, hsrc, hdst, hne] at h
    repeat (any_goals (first | cases h | split at h))
    all_goals
      simp [TokenState.setAccount, hne]
      try (have := calculateTransferFee_le_amount ‹_› amount)
      omega

/-- **Theorem 2 (Token-2022 Transfer Fee Shortfall Warning)**:
    When a Token-2022 mint has a positive transfer fee (`feeBps > 0`, `maxFee > 0`, `amount > 0`),
    the delivered amount is STRICTLY LESS than `amount` (`out.amountDelivered < amount`).
    Any DeFi vault crediting `amount` instead of `postBalance - preBalance` is provably insolvent! -/
theorem token2022_transfer_fee_causes_shortfall
    (cfg : TransferFeeConfig) (amount : Nat)
    (hBps : cfg.feeBps > 0) (hMax : cfg.maxFee > 0) (hAmt : amount > 0) :
    calculateTransferFee cfg amount > 0 ∧ amount - calculateTransferFee cfg amount < amount := by
  have hPos : calculateTransferFee cfg amount > 0 := by
    unfold calculateTransferFee
    have h1 : (cfg.feeBps = 0 || amount = 0) = false := by
      simp [Nat.ne_of_gt hBps, Nat.ne_of_gt hAmt]
    rw [ite_eq_right (by simp [h1])]
    split
    · simp only [Nat.min_def]; split <;> omega
    · have hnum : amount * cfg.feeBps ≥ 1 := Nat.mul_pos hAmt hBps
      have hraw : (amount * cfg.feeBps + MAX_FEE_BPS - 1) / MAX_FEE_BPS ≥ 1 := by
        unfold MAX_FEE_BPS
        omega
      simp only [Nat.min_def]
      repeat (any_goals split)
      all_goals omega
  have hLe := calculateTransferFee_le_amount cfg amount
  exact ⟨hPos, by omega⟩

/-- **Theorem 3 (Token-2022 Permanent Delegate Vault-Drain Footgun)**:
    If a Token-2022 mint has `permanentDelegate = some d`, then `d` passes `authorizeDebit`
    for ANY token account of that mint — EVEN when `d ≠ src.owner` and `src.delegate = none`!
    Therefore, DeFi vaults MUST reject Token-2022 mints with `permanentDelegate ≠ none`. -/
theorem token2022_permanent_delegate_bypasses_owner
    (mint : Mint) (src : TokenAccount) (d : Pubkey) (amount : Nat)
    (hk   : mint.programKind = .token2022)
    (hpd  : mint.extensions.permanentDelegate = some d)
    (hne  : src.owner ≠ d) :
    authorizeDebit mint src d true amount = .ok none := by
  unfold authorizeDebit
  simp [hk, hpd, hne]

/-- **Theorem 4 (Mint / Burn Supply-Balance Conservation)**:
    `mintTo` increases `mint.supply` and `dst.amount` by the exact same `amount`. -/
theorem mintTo_preserves_supply_delta
    {st st' : TokenState} {kind : TokenProgramKind}
    {mintPk dstPk authPk : Pubkey} {isSig : Bool} {amount : Nat}
    {mint : Mint} {dst : TokenAccount}
    (hm : st.mints mintPk = some mint)
    (hd : st.accounts dstPk = some dst)
    (h  : mintTo st kind mintPk dstPk authPk isSig amount = .ok st') :
    ∃ mint' dst',
      st'.mints mintPk = some mint' ∧
      st'.accounts dstPk = some dst' ∧
      mint'.supply = mint.supply + amount ∧
      dst'.amount  = dst.amount  + amount := by
  unfold mintTo at h
  simp [hm, hd] at h
  repeat (any_goals (first | cases h | split at h))
  simp [TokenState.setMint, TokenState.setAccount]

/-- **Theorem 5 (Legacy SPL Token Exact Delivery & Zero Hook)**:
    Legacy `Tokenkeg` (`kind = .splToken`) ALWAYS has `feeWithheld = 0`,
    `amountDelivered = amount`, and `triggeredHookProg = none` (zero CPI reentrancy!). -/
theorem splToken_transfer_exact_delivery
    {st : TokenState} {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (h : transferChecked st .splToken srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.feeWithheld = 0 ∧ out.amountDelivered = amount ∧ out.triggeredHookProg = none := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals simp

/-- **Theorem 6 (Safe Mint Precondition for Exact Delivery & Zero Reentrancy)**:
    A DeFi protocol that accepts ONLY Legacy `Tokenkeg` OR safe Token-2022 mints
    (`transferFee = none`, `transferHook = none`, `permanentDelegate = none`, `nonTransferable = false`)
    gets exact delivery (`amountDelivered = amount`) and zero reentrancy (`triggeredHookProg = none`). -/
def isSafeMint (mint : Mint) : Prop :=
  mint.programKind = .splToken ∨
  (mint.extensions.transferFee = none ∧
   mint.extensions.transferHook = none ∧
   mint.extensions.permanentDelegate = none ∧
   mint.extensions.nonTransferable = false)

theorem safeMint_transfer_exact_and_no_hook
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    {mint : Mint}
    (hm    : st.mints mintPk = some mint)
    (hsafe : isSafeMint mint)
    (h     : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.feeWithheld = 0 ∧ out.amountDelivered = amount ∧ out.triggeredHookProg = none := by
  cases kind
  · exact splToken_transfer_exact_delivery h
  · unfold transferChecked at h
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals
          rcases hsafe with hlegacy | ⟨htf, hth, _, _⟩
          · simp_all
          · simp_all

end Solana.Protocols.SplToken
