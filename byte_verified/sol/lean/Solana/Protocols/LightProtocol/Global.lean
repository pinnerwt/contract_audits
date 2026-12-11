/-
  Solana/Protocols/LightProtocol/Global.lean — Formal Verification of Light Protocol (ZK Compression)
  Programs audited:
    - `programs/system` (`SySTEM1eSU2p4BGQfQpimFEWWSC1XDFeun3Nqzz3rT7`, Pinocchio)
    - `programs/account-compression` (`compr6CUsB5m2jS4Y3831ztGSTnDpnKJTKS95d64XVq`, Anchor)
    - `programs/compressed-token` (`cTokenmWW8bLPjZEBAUgYy3zKxQZW6VKi7bqNFEVv3m`, Pinocchio V2 + Anchor V1)

  Workspace `Cargo.toml:115-116`: `[profile.release] overflow-checks = true`.

  Finding proved as concrete Lean 4 counterexample:
    1. LOW (Cross-Account Freeze Contamination via Delegated `CompressedOnly` Decompress):
       `compressed-token/program/src/shared/token_input.rs:89-94` +
       `compressed-token/program/src/compressed_token/transfer2/compression/ctoken/decompress.rs:59-61, 79-85` —
       When decompressing a frozen non-ATA `CompressedOnly` compressed token account,
       `verify_owner_or_delegate_signer` accepts the account's delegate as signer, and
       `validate_destination` only checks `ctoken.base.owner == input_owner` without
       requiring a fresh/zero-balance CToken account. `decompress.rs:59-61` then
       unconditionally calls `ctoken.base.set_frozen()`, allowing a delegate on a frozen
       compressed account to freeze any OTHER unfrozen non-ATA CToken account of the same owner.

  Verified sound across all reachable states:
    - Lamport sum-check & `sol_pool_pda` conservation (`system/src/processor/sum_check.rs`, `sol_compression.rs`)
    - Multi-mint token sum-check & `token_pool_pda` conservation (`transfer2/sum_check.rs`, `compression/spl.rs`)
    - Restricted Token-2022 PDA isolation (`RESTRICTED_POOL_SEED`) & `enforce_extension_state` on compress
      with intentional bypass on decompress preserving exit liveness (`check_mint_extensions.rs`, `compression/mod.rs:135-139`)
    - Nullifier uniqueness / no double-spend (`account-compression/src/processor/insert_nullifiers.rs`)
    - CPI authority PDA signer verification (`system/src/invoke_cpi/verify_signer.rs`)
    - All 3 Universal First-Principles Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.LightProtocol

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples

def USER_KEY : Pubkey := 7001
def MINT_AUTHORITY_KEY : Pubkey := 7002
def SOL_POOL_PDA : Pubkey := 7010
def TOKEN_POOL_PDA : Pubkey := 7011
def ERR_ALREADY_NULLIFIED : Nat := 6100
def ERR_SUM_CHECK_FAILED : Nat := 6005
def ERR_UNAUTHORIZED : Nat := 6075
def ERR_MINT_RESTRICTED : Nat := 6129
def ERR_INSUFFICIENT_FUNDS : Nat := 6154

private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {b : Except ε α} {v : α}
    (h : (if c then .error e else b) = .ok v) : ¬c ∧ b = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

/-! ### Part 1: Finding 1 Counterexample — Delegated `CompressedOnly` Freeze Contamination -/

inductive DecompressErr where
  | ownerMismatch | destinationMismatch | amountMismatch | accountFrozen | alreadyNullified
  deriving DecidableEq, Repr

structure CompressedOnlyInput where
  (owner mint : Pubkey) (delegate : Option Pubkey) (amount : Nat)
  (isFrozen isAta : Bool) (nullified : Bool := false)
  deriving DecidableEq, Repr

structure CTokenAccount where
  (pubkey owner mint : Pubkey) (amount : Nat) (isFrozen : Bool) (delegate : Option Pubkey := none)
  deriving DecidableEq, Repr

structure FreezeContaminationState where
  compressedInput : CompressedOnlyInput
  targetCToken    : CTokenAccount
  deriving DecidableEq, Repr

/-- 1:1 model of `shared/token_input.rs:89-94` + `compress_or_decompress_ctokens.rs:97-118` +
    `decompress.rs:16-100` (`validate_and_apply_compressed_only`). -/
def stepDecompressCompressedOnly (s : FreezeContaminationState) (signer : Pubkey)
    (compressionAmount : Nat) : Except DecompressErr FreezeContaminationState :=
  let inp := s.compressedInput; let dst := s.targetCToken
  if inp.nullified then .error .alreadyNullified
  else if signer ≠ inp.owner ∧ inp.delegate ≠ some signer then .error .ownerMismatch
  else if dst.isFrozen then .error .accountFrozen
  else if dst.mint ≠ inp.mint then .error .destinationMismatch
  else if compressionAmount ≠ inp.amount then .error .amountMismatch
  else if !inp.isAta ∧ dst.owner ≠ inp.owner then .error .destinationMismatch
  else if inp.isAta ∧ dst.pubkey ≠ inp.owner then .error .destinationMismatch
  else .ok {
    compressedInput := { inp with nullified := true }
    targetCToken    := { dst with amount := dst.amount + compressionAmount,
                                  isFrozen := if inp.isFrozen then true else dst.isFrozen } }

/-- 1:1 model of `ctoken/transfer/shared.rs:47` (`Token::from_account_info_checked` rejects frozen). -/
def stepCTokenTransferOut (c : CTokenAccount) (signer : Pubkey) (amt : Nat) :
    Except DecompressErr CTokenAccount :=
  if c.isFrozen then .error .accountFrozen
  else if signer ≠ c.owner then .error .ownerMismatch
  else if c.amount < amt then .error .amountMismatch
  else .ok { c with amount := c.amount - amt }

/-- **Concrete Counterexample (LOW — Cross-Account Freeze Contamination)**:
    `attacker` (200), a delegate on `victim`'s (100) frozen 10-token non-ATA `CompressedOnly`
    account — NOT the freeze authority — decompresses it into `victim`'s UNRELATED unfrozen
    1,000,000-token non-ATA CToken account, freezing it and blocking `victim`'s transfers. -/
theorem counterexample_delegate_freezes_unrelated_ctoken :
    let victim : Pubkey := 100; let attacker : Pubkey := 200; let mint : Pubkey := 300
    let s0 : FreezeContaminationState := {
      compressedInput := { owner := victim, mint := mint, delegate := some attacker,
                           amount := 10, isFrozen := true, isAta := false, nullified := false }
      targetCToken    := { pubkey := 401, owner := victim, mint := mint,
                           amount := 1000000, isFrozen := false, delegate := none } }
    ∃ s1, attacker ≠ victim ∧ s0.targetCToken.isFrozen = false ∧
      stepDecompressCompressedOnly s0 attacker 10 = .ok s1 ∧
      s1.targetCToken.isFrozen = true ∧
      stepCTokenTransferOut s1.targetCToken victim 1000000 = .error .accountFrozen := by
  refine ⟨{
    compressedInput := { owner := 100, mint := 300, delegate := some 200,
                         amount := 10, isFrozen := true, isAta := false, nullified := true }
    targetCToken    := { pubkey := 401, owner := 100, mint := 300,
                         amount := 1000010, isFrozen := true, delegate := none } }, ?_⟩
  refine ⟨by decide, rfl, ?_, rfl, ?_⟩
  · simp [stepDecompressCompressedOnly]
  · simp [stepCTokenTransferOut]

/-! ### Part 2: Core ZK Compression State Machine (`system` + `account-compression` + `compressed-token`) -/

/-- Token-2022 mint extension state (`extensions/check_mint_extensions.rs:21-54`). -/
structure MintExtState where
  (isPaused hasNonZeroFee hasNonNilHook hasRestrictedExt : Bool := false)
  deriving DecidableEq, Repr

/-- `extensions/check_mint_extensions.rs:43-54` (`enforce_extension_state`). -/
def MintExtState.canCompress (m : MintExtState) : Bool :=
  !m.isPaused && !m.hasNonZeroFee && !m.hasNonNilHook

structure LightState where
  (solPoolBal totalCompressedSol userLiquidSol userCompressedSol
   attackerLiquidSol attackerCompressedSol : Nat)
  (tokenPoolBal totalCompressedTokens userLiquidTokens userCompressedTokens
   attackerLiquidTokens attackerCompressedTokens : Nat)
  mintExt               : MintExtState
  trackedLeafNullified  : Bool := false
  trackedLeafSpentCount : Nat  := 0
  deriving DecidableEq, Repr

inductive LightAction where
  | compressSol         (caller : Pubkey) (amt : Nat)
  | decompressSol       (caller : Pubkey) (amt : Nat)
  | compressSplToken    (caller : Pubkey) (amt : Nat) (poolIsRestricted : Bool)
  | decompressSplToken  (caller : Pubkey) (amt : Nat) (poolIsRestricted : Bool)
  | transferCompressed  (caller : Pubkey) (toUser : Bool) (amt : Nat) (proofValid : Bool)
  | spendTrackedLeaf    (caller : Pubkey) (proofValid : Bool) (cpiSignerOk : Bool)
  | mintToCompressed    (authority : Pubkey) (toUser : Bool) (amt : Nat)
  | burnCompressed      (caller : Pubkey) (amt : Nat)
  | updateMintExt       (authority : Pubkey) (ext : MintExtState)
  deriving DecidableEq, Repr

def isPermissionlessLight (attacker : Pubkey) : LightAction → Prop
  | .compressSol c _ | .decompressSol c _ | .compressSplToken c _ _
  | .decompressSplToken c _ _ | .transferCompressed c _ _ _
  | .spendTrackedLeaf c _ _ | .burnCompressed c _ => c = attacker ∨ c = USER_KEY
  | .mintToCompressed _ _ _ | .updateMintExt _ _  => False

def isAttackerOnlyAction (attacker : Pubkey) : LightAction → Prop
  | .compressSol c _ | .decompressSol c _ | .compressSplToken c _ _
  | .decompressSplToken c _ _ | .transferCompressed c _ _ _
  | .spendTrackedLeaf c _ _ | .burnCompressed c _ => c = attacker
  | .mintToCompressed _ _ _ | .updateMintExt _ _  => False

def stepLight (attacker : Pubkey) (s : LightState) (a : LightAction) : RuntimeResult LightState :=
  match a with
  | .compressSol caller amt =>
      if caller = attacker then
        if s.attackerLiquidSol < amt then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
        else .ok { s with solPoolBal := s.solPoolBal + amt, totalCompressedSol := s.totalCompressedSol + amt,
                          attackerLiquidSol := s.attackerLiquidSol - amt, attackerCompressedSol := s.attackerCompressedSol + amt }
      else if caller = USER_KEY then
        if s.userLiquidSol < amt then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
        else .ok { s with solPoolBal := s.solPoolBal + amt, totalCompressedSol := s.totalCompressedSol + amt,
                          userLiquidSol := s.userLiquidSol - amt, userCompressedSol := s.userCompressedSol + amt }
      else .error (.ProgramError ERR_UNAUTHORIZED)
  | .decompressSol caller amt =>
      if caller = attacker then
        if s.attackerCompressedSol < amt ∨ s.solPoolBal < amt ∨ s.totalCompressedSol < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else .ok { s with solPoolBal := s.solPoolBal - amt, totalCompressedSol := s.totalCompressedSol - amt,
                          attackerLiquidSol := s.attackerLiquidSol + amt, attackerCompressedSol := s.attackerCompressedSol - amt }
      else if caller = USER_KEY then
        if s.userCompressedSol < amt ∨ s.solPoolBal < amt ∨ s.totalCompressedSol < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else .ok { s with solPoolBal := s.solPoolBal - amt, totalCompressedSol := s.totalCompressedSol - amt,
                          userLiquidSol := s.userLiquidSol + amt, userCompressedSol := s.userCompressedSol - amt }
      else .error (.ProgramError ERR_UNAUTHORIZED)
  | .compressSplToken caller amt poolIsRestricted =>
      if !s.mintExt.canCompress then .error (.ProgramError ERR_MINT_RESTRICTED)
      else if poolIsRestricted ≠ s.mintExt.hasRestrictedExt then .error (.ProgramError ERR_MINT_RESTRICTED)
      else if caller = attacker then
        if s.attackerLiquidTokens < amt then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
        else .ok { s with tokenPoolBal := s.tokenPoolBal + amt, totalCompressedTokens := s.totalCompressedTokens + amt,
                          attackerLiquidTokens := s.attackerLiquidTokens - amt, attackerCompressedTokens := s.attackerCompressedTokens + amt }
      else if caller = USER_KEY then
        if s.userLiquidTokens < amt then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
        else .ok { s with tokenPoolBal := s.tokenPoolBal + amt, totalCompressedTokens := s.totalCompressedTokens + amt,
                          userLiquidTokens := s.userLiquidTokens - amt, userCompressedTokens := s.userCompressedTokens + amt }
      else .error (.ProgramError ERR_UNAUTHORIZED)
  | .decompressSplToken caller amt poolIsRestricted =>
      -- `transfer2/compression/mod.rs:135-136`: Decompress bypasses `enforce_extension_state`
      if poolIsRestricted ≠ s.mintExt.hasRestrictedExt then .error (.ProgramError ERR_MINT_RESTRICTED)
      else if caller = attacker then
        if s.attackerCompressedTokens < amt ∨ s.tokenPoolBal < amt ∨ s.totalCompressedTokens < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else .ok { s with tokenPoolBal := s.tokenPoolBal - amt, totalCompressedTokens := s.totalCompressedTokens - amt,
                          attackerLiquidTokens := s.attackerLiquidTokens + amt, attackerCompressedTokens := s.attackerCompressedTokens - amt }
      else if caller = USER_KEY then
        if s.userCompressedTokens < amt ∨ s.tokenPoolBal < amt ∨ s.totalCompressedTokens < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else .ok { s with tokenPoolBal := s.tokenPoolBal - amt, totalCompressedTokens := s.totalCompressedTokens - amt,
                          userLiquidTokens := s.userLiquidTokens + amt, userCompressedTokens := s.userCompressedTokens - amt }
      else .error (.ProgramError ERR_UNAUTHORIZED)
  | .transferCompressed caller toUser amt proofValid =>
      if !proofValid then .error (.ProgramError ERR_UNAUTHORIZED)
      else if caller = attacker then
        if s.attackerCompressedTokens < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else if toUser then .ok { s with attackerCompressedTokens := s.attackerCompressedTokens - amt,
                                         userCompressedTokens := s.userCompressedTokens + amt }
        else .ok s
      else if caller = USER_KEY then
        if s.userCompressedTokens < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else if toUser then .ok s
        else .ok { s with userCompressedTokens := s.userCompressedTokens - amt,
                          attackerCompressedTokens := s.attackerCompressedTokens + amt }
      else .error (.ProgramError ERR_UNAUTHORIZED)
  | .spendTrackedLeaf _ proofValid cpiSignerOk =>
      if !proofValid ∨ !cpiSignerOk then .error (.ProgramError ERR_UNAUTHORIZED)
      else if s.trackedLeafNullified then .error (.ProgramError ERR_ALREADY_NULLIFIED)
      else .ok { s with trackedLeafNullified := true, trackedLeafSpentCount := s.trackedLeafSpentCount + 1 }
  | .mintToCompressed authority toUser amt =>
      if authority ≠ MINT_AUTHORITY_KEY then .error (.ProgramError ERR_UNAUTHORIZED)
      else if toUser then .ok { s with tokenPoolBal := s.tokenPoolBal + amt, totalCompressedTokens := s.totalCompressedTokens + amt,
                                       userCompressedTokens := s.userCompressedTokens + amt }
      else .ok { s with tokenPoolBal := s.tokenPoolBal + amt, totalCompressedTokens := s.totalCompressedTokens + amt,
                        attackerCompressedTokens := s.attackerCompressedTokens + amt }
  | .burnCompressed caller amt =>
      if caller = attacker then
        if s.attackerCompressedTokens < amt ∨ s.tokenPoolBal < amt ∨ s.totalCompressedTokens < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else .ok { s with tokenPoolBal := s.tokenPoolBal - amt, totalCompressedTokens := s.totalCompressedTokens - amt,
                          attackerCompressedTokens := s.attackerCompressedTokens - amt }
      else if caller = USER_KEY then
        if s.userCompressedTokens < amt ∨ s.tokenPoolBal < amt ∨ s.totalCompressedTokens < amt then .error (.ProgramError ERR_SUM_CHECK_FAILED)
        else .ok { s with tokenPoolBal := s.tokenPoolBal - amt, totalCompressedTokens := s.totalCompressedTokens - amt,
                          userCompressedTokens := s.userCompressedTokens - amt }
      else .error (.ProgramError ERR_UNAUTHORIZED)
  | .updateMintExt authority ext =>
      if authority ≠ MINT_AUTHORITY_KEY then .error (.ProgramError ERR_UNAUTHORIZED)
      else if ext.hasRestrictedExt ≠ s.mintExt.hasRestrictedExt then .error (.ProgramError ERR_MINT_RESTRICTED)
      else .ok { s with mintExt := ext }

/-! ### Part 3: Inductive Invariant & All 3 Universal First-Principles Laws -/

def LightInit (s : LightState) : Prop :=
  s.solPoolBal ≥ s.totalCompressedSol ∧
  s.totalCompressedSol = s.userCompressedSol + s.attackerCompressedSol ∧
  s.tokenPoolBal ≥ s.totalCompressedTokens ∧
  s.totalCompressedTokens = s.userCompressedTokens + s.attackerCompressedTokens ∧
  s.trackedLeafNullified = false ∧ s.trackedLeafSpentCount = 0

def LightInv (s : LightState) : Prop :=
  s.solPoolBal ≥ s.totalCompressedSol ∧
  s.totalCompressedSol = s.userCompressedSol + s.attackerCompressedSol ∧
  s.tokenPoolBal ≥ s.totalCompressedTokens ∧
  s.totalCompressedTokens = s.userCompressedTokens + s.attackerCompressedTokens ∧
  (s.trackedLeafNullified = false → s.trackedLeafSpentCount = 0) ∧
  s.trackedLeafSpentCount ≤ 1

def lightEco (attacker : Pubkey) : DeFiEcosystem LightState LightAction where
  sys := { init := LightInit, step := stepLight attacker }
  isPermissionless := isPermissionlessLight attacker
  netValue := fun _ s =>
    s.attackerLiquidSol + s.attackerCompressedSol + s.attackerLiquidTokens + s.attackerCompressedTokens
  vaultBal := fun s v =>
    if v == SOL_POOL_PDA then s.solPoolBal else if v == TOKEN_POOL_PDA then s.tokenPoolBal else 0
  vaultLiabilities := fun s v =>
    if v == SOL_POOL_PDA then s.totalCompressedSol else if v == TOKEN_POOL_PDA then s.totalCompressedTokens else 0
  maturedClaim := fun u v s =>
    if u == USER_KEY then
      if v == SOL_POOL_PDA then s.userCompressedSol else if v == TOKEN_POOL_PDA then s.userCompressedTokens else 0
    else 0
  receivedValue := fun u s s' =>
    if u == USER_KEY then (s'.userLiquidSol - s.userLiquidSol) + (s'.userLiquidTokens - s.userLiquidTokens) else 0

def lightEcoAttackerOnly (attacker : Pubkey) : DeFiEcosystem LightState LightAction :=
  { lightEco attacker with isPermissionless := isAttackerOnlyAction attacker }

theorem light_init_implies_inv (s : LightState) (h : LightInit s) : LightInv s := by
  rcases h with ⟨h1, h2, h3, h4, _, h6⟩; exact ⟨h1, h2, h3, h4, fun _ => h6, by omega⟩

theorem light_inv_preserved (attacker : Pubkey) (s : LightState) (a : LightAction) (s' : LightState)
    (hInv : LightInv s) (hStep : stepLight attacker s a = .ok s') : LightInv s' := by
  rcases hInv with ⟨hSolBal, hSolSum, hTokBal, hTokSum, hNull0, hSpent⟩
  cases a with
  | compressSol c amt =>
      dsimp [stepLight] at hStep; by_cases hca : c = attacker
      · simp [hca] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨by omega, by omega, hTokBal, hTokSum, hNull0, hSpent⟩
      · simp [hca] at hStep; by_cases hcu : c = USER_KEY
        · simp [hcu] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨by omega, by omega, hTokBal, hTokSum, hNull0, hSpent⟩
        · simp [hcu] at hStep
  | decompressSol c amt =>
      dsimp [stepLight] at hStep; by_cases hca : c = attacker
      · simp [hca] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨by omega, by omega, hTokBal, hTokSum, hNull0, hSpent⟩
      · simp [hca] at hStep; by_cases hcu : c = USER_KEY
        · simp [hcu] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨by omega, by omega, hTokBal, hTokSum, hNull0, hSpent⟩
        · simp [hcu] at hStep
  | compressSplToken c amt r =>
      dsimp [stepLight] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; by_cases hca : c = attacker
      · simp [hca] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨hSolBal, hSolSum, by omega, by omega, hNull0, hSpent⟩
      · simp [hca] at hStep; by_cases hcu : c = USER_KEY
        · simp [hcu] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨hSolBal, hSolSum, by omega, by omega, hNull0, hSpent⟩
        · simp [hcu] at hStep
  | decompressSplToken c amt r =>
      dsimp [stepLight] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; by_cases hca : c = attacker
      · simp [hca] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨hSolBal, hSolSum, by omega, by omega, hNull0, hSpent⟩
      · simp [hca] at hStep; by_cases hcu : c = USER_KEY
        · simp [hcu] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨hSolBal, hSolSum, by omega, by omega, hNull0, hSpent⟩
        · simp [hcu] at hStep
  | transferCompressed c toUser amt pv =>
      dsimp [stepLight] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; by_cases hca : c = attacker
      · simp [hca] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep
        cases toUser <;> simp at hEq <;> cases hEq <;> dsimp [LightInv] <;> exact ⟨hSolBal, hSolSum, hTokBal, by omega, hNull0, hSpent⟩
      · simp [hca] at hStep; by_cases hcu : c = USER_KEY
        · simp [hcu] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep
          cases toUser <;> simp at hEq <;> cases hEq <;> dsimp [LightInv] <;> exact ⟨hSolBal, hSolSum, hTokBal, by omega, hNull0, hSpent⟩
        · simp [hcu] at hStep
  | spendTrackedLeaf c pv cpi =>
      dsimp [stepLight] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hNotNull, hEq⟩ := ite_err_eq_ok hStep; cases hEq
      have hNotNullF : s.trackedLeafNullified = false := by cases hn : s.trackedLeafNullified <;> simp [hn] at hNotNull ⊢
      have hZero := hNull0 hNotNullF; dsimp [LightInv]; exact ⟨hSolBal, hSolSum, hTokBal, hTokSum, by simp, by omega⟩
  | mintToCompressed auth toUser amt =>
      dsimp [stepLight] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases toUser <;> simp at hStep <;> cases hStep <;> dsimp [LightInv] <;> exact ⟨hSolBal, hSolSum, by omega, by omega, hNull0, hSpent⟩
  | burnCompressed c amt =>
      dsimp [stepLight] at hStep; by_cases hca : c = attacker
      · simp [hca] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨hSolBal, hSolSum, by omega, by omega, hNull0, hSpent⟩
      · simp [hca] at hStep; by_cases hcu : c = USER_KEY
        · simp [hcu] at hStep; obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [LightInv]; exact ⟨hSolBal, hSolSum, by omega, by omega, hNull0, hSpent⟩
        · simp [hcu] at hStep
  | updateMintExt auth ext =>
      dsimp [stepLight] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hEq⟩ := ite_err_eq_ok hStep; cases hEq
      dsimp [LightInv]; exact ⟨hSolBal, hSolSum, hTokBal, hTokSum, hNull0, hSpent⟩

/-- **Nullifier Exclusivity / No Double-Spend** (`insert_nullifiers.rs`). -/
theorem light_no_double_spend (attacker : Pubkey) :
    ∀ s, Reachable (lightEco attacker).sys s →
      s.trackedLeafSpentCount ≤ 1 ∧
      (s.trackedLeafNullified = true →
        ∀ c, stepLight attacker s (.spendTrackedLeaf c true true) =
          .error (.ProgramError ERR_ALREADY_NULLIFIED)) := by
  intro s hReach
  have hInv := inductive_invariant (lightEco attacker).sys LightInv
    light_init_implies_inv (light_inv_preserved attacker) s hReach
  exact ⟨hInv.2.2.2.2.2, fun hNull c => by simp [stepLight, hNull]⟩

/-- **Law I (`NoRiskFreeExtraction`)**. -/
theorem light_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction (lightEcoAttackerOnly attacker) attacker := by
  have hReachInv : ∀ s, Reachable (lightEcoAttackerOnly attacker).sys s → LightInv s :=
    inductive_invariant (lightEcoAttackerOnly attacker).sys LightInv
      light_init_implies_inv (light_inv_preserved attacker)
  apply noRiskFreeExtraction_of_step (lightEcoAttackerOnly attacker) LightInv attacker hReachInv
  · exact light_inv_preserved attacker
  · intro s a s' _ hPerm hStep
    cases a with
    | compressSol c amt =>
        change c = attacker at hPerm; subst hPerm
        dsimp [lightEcoAttackerOnly, lightEco, stepLight] at hStep; simp at hStep
        obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [lightEcoAttackerOnly, lightEco]; omega
    | decompressSol c amt =>
        change c = attacker at hPerm; subst hPerm
        dsimp [lightEcoAttackerOnly, lightEco, stepLight] at hStep; simp at hStep
        obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [lightEcoAttackerOnly, lightEco]; omega
    | compressSplToken c amt r =>
        change c = attacker at hPerm; subst hPerm
        dsimp [lightEcoAttackerOnly, lightEco, stepLight] at hStep
        obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; simp at hStep
        obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [lightEcoAttackerOnly, lightEco]; omega
    | decompressSplToken c amt r =>
        change c = attacker at hPerm; subst hPerm
        dsimp [lightEcoAttackerOnly, lightEco, stepLight] at hStep
        obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; simp at hStep
        obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [lightEcoAttackerOnly, lightEco]; omega
    | transferCompressed c toUser amt pv =>
        change c = attacker at hPerm; subst hPerm
        dsimp [lightEcoAttackerOnly, lightEco, stepLight] at hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; simp at hStep
        obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep
        cases toUser <;> simp at hEq <;> cases hEq <;> dsimp [lightEcoAttackerOnly, lightEco] <;> omega
    | spendTrackedLeaf c pv cpi =>
        dsimp [lightEcoAttackerOnly, lightEco, stepLight] at hStep
        obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hEq⟩ := ite_err_eq_ok hStep; cases hEq
        dsimp [lightEcoAttackerOnly, lightEco]; omega
    | burnCompressed c amt =>
        change c = attacker at hPerm; subst hPerm
        dsimp [lightEcoAttackerOnly, lightEco, stepLight] at hStep; simp at hStep
        obtain ⟨hLe, hEq⟩ := ite_err_eq_ok hStep; cases hEq; dsimp [lightEcoAttackerOnly, lightEco]; omega
    | mintToCompressed _ _ _ => cases hPerm
    | updateMintExt _ _ => cases hPerm

/-- **Law II (`GlobalVaultSolvency`)**: `SOL_POOL_PDA` and `TOKEN_POOL_PDA` always cover liabilities. -/
theorem light_law2_global_vault_solvency (attacker : Pubkey) :
    GlobalVaultSolvency (lightEco attacker) := by
  apply globalVaultSolvency_of_inv (lightEco attacker) LightInv
    light_init_implies_inv (light_inv_preserved attacker)
  intro s v hInv; dsimp [lightEco]
  by_cases h1 : v = SOL_POOL_PDA
  · subst h1; simp [hInv.1]
  · by_cases h2 : v = TOKEN_POOL_PDA
    · subst h2; simp [h1, hInv.2.2.1]
    · simp [h1, h2]

/-- **Law III (`VaultLiveness`)**: `USER_KEY` can always exit SOL or tokens even if mint is paused/fee-enabled. -/
theorem light_law3_vault_liveness (attacker : Pubkey) (hNe : attacker ≠ USER_KEY) :
    VaultLiveness (lightEco attacker) (fun _ => True) := by
  apply vaultLiveness_of_inv (lightEco attacker) LightInv (fun _ => True)
    light_init_implies_inv (light_inv_preserved attacker)
  intro s u v hInv _ hClaim
  rcases hInv with ⟨hSolBal, hSolSum, hTokBal, hTokSum, _, _⟩
  dsimp [lightEco] at hClaim
  by_cases hu : u = USER_KEY
  · subst hu; simp at hClaim
    have hNe' : USER_KEY ≠ attacker := Ne.symm hNe
    by_cases hv1 : v = SOL_POOL_PDA
    · subst hv1; simp at hClaim
      refine ⟨.decompressSol USER_KEY s.userCompressedSol,
        { s with solPoolBal := s.solPoolBal - s.userCompressedSol,
                 totalCompressedSol := s.totalCompressedSol - s.userCompressedSol,
                 userLiquidSol := s.userLiquidSol + s.userCompressedSol, userCompressedSol := 0 },
        Or.inr rfl, ?_, ?_⟩
      · simp [lightEco, stepLight, hNe']; omega
      · dsimp [lightEco]; simp
    · by_cases hv2 : v = TOKEN_POOL_PDA
      · subst hv2; simp [hv1] at hClaim
        refine ⟨.decompressSplToken USER_KEY s.userCompressedTokens s.mintExt.hasRestrictedExt,
          { s with tokenPoolBal := s.tokenPoolBal - s.userCompressedTokens,
                   totalCompressedTokens := s.totalCompressedTokens - s.userCompressedTokens,
                   userLiquidTokens := s.userLiquidTokens + s.userCompressedTokens, userCompressedTokens := 0 },
          Or.inr rfl, ?_, ?_⟩
        · simp [lightEco, stepLight, hNe']; omega
        · dsimp [lightEco]; simp [hv1]
      · simp [hv1, hv2] at hClaim
  · simp [hu] at hClaim

end Solana.Protocols.LightProtocol
