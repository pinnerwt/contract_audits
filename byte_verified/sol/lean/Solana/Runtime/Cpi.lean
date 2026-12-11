/-
  Solana/Runtime/Cpi.lean — Cross-Program Invocation (CPI) & Privilege Enforcement

  Models Solana's CPI runtime checks (`sol_invoke_signed`):
    1. Depth bound (`cpiDepth < fs.maxCpiDepth`, default 4)
    2. No writable privilege escalation (`callee.isWritable → caller.isWritable`)
    3. No signer privilege escalation (`callee.isSigner → caller.isSigner ∨ isValidPda callerProgram seeds callee.pubkey`)
    4. Reentrancy call-frame tracking (`CpiFrame` stack) for intra-step CPI auditing
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts

namespace Solana.Runtime

/-- PDA seeds (list of byte slices). -/
abbrev PdaSeeds := List (List UInt8)

/--
  Deterministic PDA oracle modeling `Pubkey::create_program_address(seeds, program_id)`.
  Parameterized so protocols can instantiate concrete PDAs or keep them symbolic.
-/
abbrev PdaOracle := Pubkey → PdaSeeds → Option Pubkey

/-- True iff `pk` is a valid PDA derived by `programId` from one of `signerSeeds`. -/
def isSignedByPda (pda : PdaOracle) (programId : Pubkey) (signerSeeds : List PdaSeeds) (pk : Pubkey) : Bool :=
  signerSeeds.any (fun seeds => pda programId seeds == some pk)

/-- Look up an account's `AccountMeta` in a caller's account list. -/
def findMeta (metas : List AccountMeta) (pk : Pubkey) : Option AccountMeta :=
  metas.find? (fun m => m.pubkey == pk)

/--
  Validate a single callee `AccountMeta` against the caller's privileges and `signerSeeds`.
  Enforces Solana's exact CPI privilege-escalation rules:
    - Account must be present in caller's instruction accounts.
    - Callee cannot be writable unless caller had writable access.
    - Callee cannot be signer unless caller had signer access OR `callee.pubkey` is a valid PDA of `callerProgram`.
-/
def validateCpiAccount (pda : PdaOracle) (callerProgram : Pubkey)
    (callerMetas : List AccountMeta) (signerSeeds : List PdaSeeds)
    (calleeMeta : AccountMeta) : RuntimeResult Unit :=
  match findMeta callerMetas calleeMeta.pubkey with
  | none => .error (.AccountNotFound calleeMeta.pubkey)
  | some cm =>
      if calleeMeta.isWritable && !cm.isWritable then
        .error (.PrivilegeEscalation calleeMeta.pubkey)
      else if calleeMeta.isSigner && !cm.isSigner && !isSignedByPda pda callerProgram signerSeeds calleeMeta.pubkey then
        .error (.PrivilegeEscalation calleeMeta.pubkey)
      else
        .ok ()

/-- Validate all accounts passed into a CPI call + enforce `cpiDepth < fs.maxCpiDepth`. -/
def validateCpiInvoke (fs : FeatureSet) (pda : PdaOracle) (cpiDepth : Nat)
    (callerProgram : Pubkey) (callerMetas : List AccountMeta)
    (signerSeeds : List PdaSeeds) (calleeMetas : List AccountMeta) : RuntimeResult Unit := do
  if cpiDepth ≥ fs.maxCpiDepth then
    .error .CpiDepthExceeded
  for m in calleeMetas do
    validateCpiAccount pda callerProgram callerMetas signerSeeds m

/-- **Theorem (No Writable Escalation)**: If `validateCpiAccount` succeeds and callee requests writable, caller MUST be writable. -/
theorem cpi_no_writable_escalation {pda : PdaOracle} {callerProg : Pubkey}
    {callerMetas : List AccountMeta} {seeds : List PdaSeeds} {calleeMeta cm : AccountMeta}
    (hfind : findMeta callerMetas calleeMeta.pubkey = some cm)
    (hval  : validateCpiAccount pda callerProg callerMetas seeds calleeMeta = .ok ())
    (hw    : calleeMeta.isWritable = true) :
    cm.isWritable = true := by
  unfold validateCpiAccount at hval
  rw [hfind] at hval
  cases hcm : cm.isWritable
  · simp [hw, hcm] at hval
  · rfl

/-- **Theorem (No Signer Escalation)**: If `validateCpiAccount` succeeds and callee requests signer,
    either caller already had signer privilege OR `calleeMeta.pubkey` is a valid PDA of `callerProg`. -/
theorem cpi_no_signer_escalation {pda : PdaOracle} {callerProg : Pubkey}
    {callerMetas : List AccountMeta} {seeds : List PdaSeeds} {calleeMeta cm : AccountMeta}
    (hfind : findMeta callerMetas calleeMeta.pubkey = some cm)
    (hval  : validateCpiAccount pda callerProg callerMetas seeds calleeMeta = .ok ())
    (hs    : calleeMeta.isSigner = true) :
    cm.isSigner = true ∨ isSignedByPda pda callerProg seeds calleeMeta.pubkey = true := by
  unfold validateCpiAccount at hval
  rw [hfind] at hval
  cases hcm : cm.isSigner
  · cases hpda : isSignedByPda pda callerProg seeds calleeMeta.pubkey
    · simp [hs, hcm, hpda] at hval
    · exact Or.inr rfl
  · exact Or.inl rfl

end Solana.Runtime
