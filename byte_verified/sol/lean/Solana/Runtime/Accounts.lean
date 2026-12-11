/-
  Solana/Runtime/Accounts.lean — Solana AccountsDB & Runtime Conservation Laws

  Models the Solana state machine at the Runtime / AccountsDB layer:
    - Stateless Programs (`executable = true`) vs Data Accounts (`executable = false`)
    - Owner-only mutation rule: only `acc.owner` can modify `acc.data` or debit `acc.lamports`
    - Strict lamport conservation across all account transfers
    - Executable account immutability during normal instruction execution
-/

namespace Solana.Runtime

/-- 32-byte Solana account address (modeled canonically as `Nat` for fast kernel decidability). -/
abbrev Pubkey := Nat

/-- Well-known native program IDs (canonical identifiers). -/
def SYSTEM_PROGRAM_ID : Pubkey := 0
def BPF_UPGRADEABLE_LOADER_ID : Pubkey := 1
def SPL_TOKEN_PROGRAM_ID : Pubkey := 2
def SPL_TOKEN_2022_PROGRAM_ID : Pubkey := 3

/-- A single Solana account stored in `AccountsDB`. -/
structure Account where
  lamports   : Nat
  data       : List UInt8
  owner      : Pubkey
  executable : Bool
  rentEpoch  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Transaction-level access metadata for an account passed into an instruction. -/
structure AccountMeta where
  pubkey     : Pubkey
  isSigner   : Bool
  isWritable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Solana Runtime errors. -/
inductive RuntimeError where
  | AccountNotFound (pk : Pubkey)
  | ReadonlyAccountModified (pk : Pubkey)
  | ExecutableAccountModified (pk : Pubkey)
  | UnauthorizedOwner (expected actual : Pubkey)
  | InsufficientLamports (avail need : Nat)
  | MissingRequiredSignature (pk : Pubkey)
  | PrivilegeEscalation (pk : Pubkey)
  | CpiDepthExceeded
  | ProgramError (code : Nat)
  deriving DecidableEq, Repr

abbrev RuntimeResult (α : Type) := Except RuntimeError α

/-- Total Solana `AccountsDB` mapping `Pubkey → Account`. -/
abbrev AccountsDB := Pubkey → Account

/-- Update a single account in `AccountsDB`. -/
@[inline] def AccountsDB.set (db : AccountsDB) (pk : Pubkey) (acc : Account) : AccountsDB :=
  fun k => if k = pk then acc else db k

/-- Sum of lamports across a finite list of distinct tracked accounts. -/
def totalLamports (db : AccountsDB) : List Pubkey → Nat
  | []      => 0
  | k :: ks => (db k).lamports + totalLamports db ks

/--
  Runtime-checked data write by `callerProgram` to account `pk`.
  Enforces Solana's 3 ironclad runtime rules:
    1. `meta.isWritable = true`
    2. `acc.executable = false`
    3. `acc.owner = callerProgram`
-/
def writeAccountData (db : AccountsDB) (callerProgram : Pubkey)
    (accMeta : AccountMeta) (newData : List UInt8) : RuntimeResult AccountsDB :=
  let acc := db accMeta.pubkey
  if !accMeta.isWritable then
    .error (.ReadonlyAccountModified accMeta.pubkey)
  else if acc.executable then
    .error (.ExecutableAccountModified accMeta.pubkey)
  else if acc.owner ≠ callerProgram then
    .error (.UnauthorizedOwner callerProgram acc.owner)
  else
    .ok (db.set accMeta.pubkey { acc with data := newData })

/--
  Runtime-checked lamport transfer from `fromMeta` to `toMeta` initiated by `callerProgram`.
  Enforces:
    1. Both accounts are writable and non-executable
    2. `fromAcc.owner = callerProgram` (only owner can debit lamports; anyone can credit)
    3. `fromAcc.lamports ≥ amount`
    4. Exact lamport conservation!
-/
def transferLamports (db : AccountsDB) (callerProgram : Pubkey)
    (fromMeta toMeta : AccountMeta) (amount : Nat) : RuntimeResult AccountsDB :=
  let fromAcc := db fromMeta.pubkey
  let toAcc   := db toMeta.pubkey
  if !fromMeta.isWritable then
    .error (.ReadonlyAccountModified fromMeta.pubkey)
  else if !toMeta.isWritable then
    .error (.ReadonlyAccountModified toMeta.pubkey)
  else if fromAcc.executable then
    .error (.ExecutableAccountModified fromMeta.pubkey)
  else if toAcc.executable then
    .error (.ExecutableAccountModified toMeta.pubkey)
  else if fromAcc.owner ≠ callerProgram then
    .error (.UnauthorizedOwner callerProgram fromAcc.owner)
  else if fromAcc.lamports < amount then
    .error (.InsufficientLamports fromAcc.lamports amount)
  else if fromMeta.pubkey = toMeta.pubkey then
    -- Self-transfer is a no-op
    .ok db
  else
    let db1 := db.set fromMeta.pubkey { fromAcc with lamports := fromAcc.lamports - amount }
    let db2 := db1.set toMeta.pubkey { toAcc with lamports := toAcc.lamports + amount }
    .ok db2

/-- **Theorem (Owner-Only Data Write)**: `writeAccountData` can only succeed when `acc.owner = callerProgram`. -/
theorem writeAccountData_requires_owner {db db' : AccountsDB} {prog : Pubkey}
    {accMeta : AccountMeta} {newData : List UInt8}
    (h : writeAccountData db prog accMeta newData = .ok db') :
    (db accMeta.pubkey).owner = prog ∧ accMeta.isWritable = true ∧ (db accMeta.pubkey).executable = false := by
  unfold writeAccountData at h
  dsimp only at h
  by_cases hw : accMeta.isWritable = true
  · by_cases he : (db accMeta.pubkey).executable = true
    · simp [hw, he] at h
    · by_cases ho : (db accMeta.pubkey).owner = prog
      · exact ⟨ho, hw, by cases hx : (db accMeta.pubkey).executable <;> simp_all⟩
      · simp [hw, he, ho] at h
  · simp [hw] at h

/-- **Theorem (Data Write Preserves Lamports)**: Writing account data never changes any account's lamports. -/
theorem writeAccountData_preserves_lamports {db db' : AccountsDB} {prog : Pubkey}
    {accMeta : AccountMeta} {newData : List UInt8}
    (h : writeAccountData db prog accMeta newData = .ok db') :
    ∀ k, (db' k).lamports = (db k).lamports := by
  have ⟨ho, hw, he⟩ := writeAccountData_requires_owner h
  unfold writeAccountData at h
  simp [ho, hw, he] at h
  subst h
  intro k
  unfold AccountsDB.set
  split <;> simp_all

/-- **Theorem (Pairwise Lamport Conservation)**: `transferLamports` conserves the sum of lamports of `from` and `to`. -/
theorem transferLamports_conserves_pair {db db' : AccountsDB} {prog : Pubkey}
    {fromMeta toMeta : AccountMeta} {amount : Nat}
    (h : transferLamports db prog fromMeta toMeta amount = .ok db') :
    (db' fromMeta.pubkey).lamports + (db' toMeta.pubkey).lamports =
    (db fromMeta.pubkey).lamports + (db toMeta.pubkey).lamports := by
  unfold transferLamports at h
  dsimp only at h
  by_cases hfw : fromMeta.isWritable = true
  · by_cases htw : toMeta.isWritable = true
    · by_cases hfe : (db fromMeta.pubkey).executable = true
      · simp [hfw, htw, hfe] at h
      · by_cases hte : (db toMeta.pubkey).executable = true
        · simp [hfw, htw, hfe, hte] at h
        · by_cases ho : (db fromMeta.pubkey).owner = prog
          · by_cases hlt : (db fromMeta.pubkey).lamports < amount
            · simp [hfw, htw, hfe, hte, ho, hlt] at h
            · by_cases heq : fromMeta.pubkey = toMeta.pubkey
              · simp [hfw, htw, hfe, hte, ho, hlt] at h
                simp [heq] at h
                subst h; rfl
              · simp [hfw, htw, hfe, hte, ho, hlt, heq] at h
                subst h
                simp [AccountsDB.set, heq]
                omega
          · simp [hfw, htw, hfe, hte, ho] at h
    · simp [hfw, htw] at h
  · simp [hfw] at h

end Solana.Runtime
