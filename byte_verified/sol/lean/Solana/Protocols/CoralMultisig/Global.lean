/-
  Solana/Protocols/CoralMultisig/Global.lean — Formal Security Verification of Coral / Serum Multisig
  Program ID: `msigUdDBsR4zSUYqYEDrc1LcgtmuSDDM7KxpRUXNC6U` (`lib.rs:26`)
  Workspace `Cargo.toml:7`: `overflow-checks = true` in `[profile.release]` (`anchor-lang = 0.25.0`).
  First-Principles Verification (`Solana.Ecosystem.FirstPrinciples`):
    1. CEI / Missing Pre-CPI Flush Counterexample (`lib.rs:153-189`) → violates Law I (`NoRiskFreeExtraction`).
    2. Soundness Proofs: `assert_unique_owners` + threshold bounds (NO lockout), `owner_set_seqno`
       invalidation with checked `u32` increment, and `multisig_signer` PDA isolation.
    3. All 3 Universal First-Principles Laws proved on the CEI + pre-CPI flush patched model.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.CoralMultisig
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
/-! ### 1. Constants & Core State (`lib.rs:245-337`) -/
def MAX_CPI_DEPTH : Nat := 4
def U32_MAX       : Nat := 4294967295
structure TransactionAccount where
  pubkey     : Pubkey
  isSigner   : Bool
  isWritable : Bool
  deriving DecidableEq, Repr, Inhabited
structure Multisig where
  owners        : List Pubkey
  threshold     : Nat
  nonce         : Nat
  ownerSetSeqno : Nat
  deriving DecidableEq, Repr, Inhabited
def Multisig.ownerIndexOpt (m : Multisig) (key : Pubkey) : Option Nat := m.owners.findIdx? (· == key)
structure Transaction where
  multisig      : Pubkey
  programId     : Pubkey
  accounts      : List TransactionAccount
  signers       : List Bool
  didExecute    : Bool
  ownerSetSeqno : Nat
  outflow       : Nat
  deriving DecidableEq, Repr, Inhabited
def Transaction.numSigners (tx : Transaction) : Nat := (tx.signers.filter id).length
inductive CoralError where
  | invalidOwner | invalidOwnersLen | notEnoughSigners | overflow
  | alreadyExecuted | invalidThreshold | uniqueOwners
  | ownerSetChanged | multisigMismatch | notMultisigSigner
  deriving DecidableEq, Repr
abbrev CoralResult (α : Type) := Except CoralError α
/-- `lib.rs:307-315` — `assert_unique_owners`. -/
def hasUniqueOwners : List Pubkey → Bool
  | []      => true
  | x :: xs => !(xs.any (· == x)) && hasUniqueOwners xs
theorem hasUniqueOwners_iff_nodup (owners : List Pubkey) :
    hasUniqueOwners owners = true ↔ owners.Nodup := by
  induction owners with
  | nil => simp [hasUniqueOwners]
  | cons x xs ih =>
    simp only [hasUniqueOwners, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq, List.nodup_cons, ih]
    exact ⟨fun ⟨hM, hN⟩ => ⟨fun h => hM x h rfl, hN⟩,
           fun ⟨hM, hN⟩ => ⟨fun _ h e => hM (e ▸ h), hN⟩⟩
/-! ### 2. Verbatim Instruction Translations (`lib.rs:33-192`) -/
/-- `lib.rs:33-52` — `create_multisig`. -/
def createMultisig (owners : List Pubkey) (threshold nonce : Nat) : CoralResult Multisig :=
  if !hasUniqueOwners owners then .error .uniqueOwners
  else if threshold == 0 || threshold > owners.length then .error .invalidThreshold
  else if owners.isEmpty then .error .invalidOwnersLen
  else .ok ⟨owners, threshold, nonce, 0⟩
/-- `lib.rs:56-84` — `create_transaction`. -/
def createTransaction (m : Multisig) (multisigPk proposer pid : Pubkey)
    (accs : List TransactionAccount) (outflow : Nat) : CoralResult Transaction :=
  match m.ownerIndexOpt proposer with
  | none => .error .invalidOwner
  | some idx =>
    let signers := (List.replicate m.owners.length false).set idx true
    .ok ⟨multisigPk, pid, accs, signers, false, m.ownerSetSeqno, outflow⟩
/-- `lib.rs:87-99, 211-218` — `approve`. -/
def approveTx (m : Multisig) (multisigPk owner : Pubkey) (tx : Transaction) :
    CoralResult Transaction :=
  if tx.multisig != multisigPk then .error .multisigMismatch
  else if m.ownerSetSeqno != tx.ownerSetSeqno then .error .ownerSetChanged
  else match m.ownerIndexOpt owner with
  | none => .error .invalidOwner
  | some idx => .ok { tx with signers := tx.signers.set idx true }
/-- `lib.rs:121-135, 221-229` — `set_owners` (checked `u32` add per `Cargo.toml:7`). -/
def setOwners (m : Multisig) (signerPdaIsSigner : Bool) (owners : List Pubkey) :
    CoralResult Multisig :=
  if !signerPdaIsSigner then .error .notMultisigSigner
  else if !hasUniqueOwners owners then .error .uniqueOwners
  else if owners.isEmpty then .error .invalidOwnersLen
  else if m.ownerSetSeqno ≥ U32_MAX then .error .overflow
  else
    let newThreshold := if owners.length < m.threshold then owners.length else m.threshold
    .ok { m with owners := owners, threshold := newThreshold, ownerSetSeqno := m.ownerSetSeqno + 1 }
/-- `lib.rs:140-148, 221-229` — `change_threshold`. -/
def changeThreshold (m : Multisig) (signerPdaIsSigner : Bool) (threshold : Nat) :
    CoralResult Multisig :=
  if !signerPdaIsSigner then .error .notMultisigSigner
  else if threshold == 0 then .error .invalidThreshold
  else if threshold > m.owners.length then .error .invalidThreshold
  else .ok { m with threshold := threshold }
/-- `lib.rs:102-117` — `set_owners_and_change_threshold`. -/
def setOwnersAndChangeThreshold (m : Multisig) (signerPdaIsSigner : Bool)
    (owners : List Pubkey) (threshold : Nat) : CoralResult Multisig :=
  match setOwners m signerPdaIsSigner owners with
  | .error e => .error e
  | .ok m'   => changeThreshold m' signerPdaIsSigner threshold
/-- `lib.rs:151-167, 232-243` — `execute_transaction` pre-CPI validation (100% permissionless!). -/
def validateExecute (m : Multisig) (multisigPk : Pubkey) (tx : Transaction) : CoralResult Unit :=
  if tx.multisig != multisigPk then .error .multisigMismatch
  else if m.ownerSetSeqno != tx.ownerSetSeqno then .error .ownerSetChanged
  else if tx.didExecute then .error .alreadyExecuted
  else if tx.numSigners < m.threshold then .error .notEnoughSigners
  else .ok ()
/-- `lib.rs:171-181` — `multisig_signer` elevation map for CPI `Instruction.accounts`. -/
def injectMultisigSigner (multisigSigner : Pubkey) (accs : List TransactionAccount) :
    List TransactionAccount :=
  accs.map fun acc => if acc.pubkey == multisigSigner then { acc with isSigner := true } else acc
/-! ### 3. Core Soundness Theorems (Unique Owners, `owner_set_seqno`, PDA Isolation) -/
def MultisigValid (m : Multisig) : Prop :=
  m.owners.Nodup ∧ 1 ≤ m.threshold ∧ m.threshold ≤ m.owners.length
/-- **Theorem 1a (`lib.rs:39-44`)**: `create_multisig` establishes `MultisigValid`. -/
theorem createMultisig_valid {owners : List Pubkey} {threshold nonce : Nat} {m : Multisig}
    (h : createMultisig owners threshold nonce = .ok m) : MultisigValid m := by
  unfold createMultisig at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hUniq hThr _
  injection h with hEq; subst hEq
  have hUniqT : hasUniqueOwners owners = true := by
    cases hu : hasUniqueOwners owners <;> simp [hu] at hUniq ⊢
  have hNd := (hasUniqueOwners_iff_nodup owners).mp hUniqT
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hThr
  exact ⟨hNd, by dsimp; omega, by dsimp; omega⟩
/-- **Theorem 1b (`lib.rs:121-135`)**: `set_owners` preserves `MultisigValid` (NO threshold lockout!). -/
theorem setOwners_preserves_valid {m m' : Multisig} {isSig : Bool} {owners : List Pubkey}
    (hValid : MultisigValid m) (h : setOwners m isSig owners = .ok m') : MultisigValid m' := by
  unfold setOwners at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hUniq hEmpty _
  injection h with hEq; subst hEq
  have hUniqT : hasUniqueOwners owners = true := by
    cases hu : hasUniqueOwners owners <;> simp [hu] at hUniq ⊢
  have hNd := (hasUniqueOwners_iff_nodup owners).mp hUniqT
  have hLenPos : 0 < owners.length := by cases owners <;> simp at hEmpty ⊢
  rcases hValid with ⟨_, hThrLo, _⟩
  refine ⟨hNd, ?_, ?_⟩ <;> dsimp only <;> split <;> omega
/-- **Theorem 1c (`lib.rs:140-148`)**: `change_threshold` preserves `MultisigValid`. -/
theorem changeThreshold_preserves_valid {m m' : Multisig} {isSig : Bool} {threshold : Nat}
    (hValid : MultisigValid m) (h : changeThreshold m isSig threshold = .ok m') :
    MultisigValid m' := by
  unfold changeThreshold at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hZero hGt
  injection h with hEq; subst hEq
  simp only [beq_iff_eq] at hZero
  exact ⟨hValid.1, by dsimp; omega, by dsimp; omega⟩
/-- **Theorem 1d (`lib.rs:102-117`)**: `set_owners_and_change_threshold` preserves `MultisigValid`. -/
theorem setOwnersAndChangeThreshold_preserves_valid {m m' : Multisig} {isSig : Bool}
    {owners : List Pubkey} {threshold : Nat} (hValid : MultisigValid m)
    (h : setOwnersAndChangeThreshold m isSig owners threshold = .ok m') : MultisigValid m' := by
  unfold setOwnersAndChangeThreshold at h
  cases hSet : setOwners m isSig owners with
  | error e => rw [hSet] at h; cases h
  | ok m1 => rw [hSet] at h; exact changeThreshold_preserves_valid (setOwners_preserves_valid hValid hSet) h
/-- **Theorem 2 (`lib.rs:132, 212, 233`, `Cargo.toml:7`)**:
    `set_owners` strictly increments `owner_set_seqno` (no `u32` wraparound), invalidating
    both `approve` and `execute_transaction` on all prior transactions. -/
theorem owner_set_seqno_invalidates_stale_tx
    {m m' : Multisig} {multisigPk owner : Pubkey} {tx : Transaction} {owners : List Pubkey}
    (hPk : tx.multisig = multisigPk) (hSeq : tx.ownerSetSeqno = m.ownerSetSeqno)
    (hSet : setOwners m true owners = .ok m') :
    approveTx m' multisigPk owner tx = .error .ownerSetChanged ∧
    validateExecute m' multisigPk tx = .error .ownerSetChanged := by
  unfold setOwners at hSet
  split at hSet; · cases hSet
  split at hSet; · cases hSet
  split at hSet; · cases hSet
  split at hSet; · cases hSet
  injection hSet with hEq; subst hEq
  have hNe : (m.ownerSetSeqno + 1 != tx.ownerSetSeqno) = true := by rw [hSeq]; simp
  have hPkF : (tx.multisig != multisigPk) = false := by simp [hPk]
  exact ⟨by unfold approveTx; simp [hPkF, hNe], by unfold validateExecute; simp [hPkF, hNe]⟩
/-- **Theorem 3 (`lib.rs:171-181`)**:
    `injectMultisigSigner` NEVER escalates `isSigner` for any account other than `multisigSigner`. -/
theorem pda_signer_escalation_impossible
    (multisigSigner : Pubkey) (accs : List TransactionAccount) (acc : TransactionAccount)
    (hMem : acc ∈ injectMultisigSigner multisigSigner accs)
    (hNe : acc.pubkey ≠ multisigSigner) : acc ∈ accs := by
  unfold injectMultisigSigner at hMem
  rw [List.mem_map] at hMem
  rcases hMem with ⟨a, haMem, haEq⟩
  by_cases hPk : a.pubkey = multisigSigner
  · simp [hPk] at haEq; exfalso; exact hNe (by rw [← haEq])
  · simp [hPk] at haEq; exact haEq ▸ haMem
/-! ### 4. Raw Coral Multisig Ecosystem (Intra-Step CPI Frame Splitting) & Counterexample -/
structure CoralEcoState where
  multisigPk        : Pubkey
  signerPda         : Pubkey
  vaultPk           : Pubkey
  multisig          : Multisig
  tx                : Transaction
  onChainDidExecute : Bool     -- on-chain `AccountInfo.data` flag (flushed ONLY on Anchor exit!)
  vaultBal          : Nat
  attackerBal       : Nat
  approvedOutflow   : Nat
  cpiDepth          : Nat
  deriving DecidableEq, Repr, Inhabited
inductive CoralAction where
  | approve (owner : Pubkey)
  | enterExecute    -- `lib.rs:151-186`: PERMISSIONLESS! Runs `invoke_signed` BEFORE `did_execute = true`!
  | resumeExecute   -- `lib.rs:189` + Anchor exit: writes `did_execute = true` AFTER CPI returns!
  deriving DecidableEq, Repr
/-- **RAW `execute_transaction` (`lib.rs:151-192`)** — faithful CEI + Anchor-flush-violating step! -/
def coralRawStep (s : CoralEcoState) (a : CoralAction) : RuntimeResult CoralEcoState :=
  match a with
  | .approve owner =>
    match approveTx s.multisig s.multisigPk owner s.tx with
    | .error _ => .error (.ProgramError 1) | .ok tx' => .ok { s with tx := tx' }
  | .enterExecute =>
    if s.cpiDepth ≥ MAX_CPI_DEPTH then .error .CpiDepthExceeded
    else
      let onChainTx := { s.tx with didExecute := s.onChainDidExecute }
      match validateExecute s.multisig s.multisigPk onChainTx with
      | .error _ => .error (.ProgramError 2)
      | .ok () =>
        if s.vaultBal < s.tx.outflow then .error (.InsufficientLamports s.vaultBal s.tx.outflow)
        else .ok { s with vaultBal := s.vaultBal - s.tx.outflow,
                          attackerBal := s.attackerBal + s.tx.outflow, cpiDepth := s.cpiDepth + 1 }
  | .resumeExecute =>
    if s.cpiDepth = 0 then .error (.ProgramError 3)
    else .ok { s with tx := { s.tx with didExecute := true }, onChainDidExecute := true,
                      cpiDepth := s.cpiDepth - 1 }
def coralRawInit (s : CoralEcoState) : Prop :=
  s.cpiDepth = 0 ∧ s.attackerBal = 0 ∧ s.tx.didExecute = false ∧ s.onChainDidExecute = false ∧
  s.tx.multisig = s.multisigPk ∧ s.tx.ownerSetSeqno = s.multisig.ownerSetSeqno ∧
  s.tx.outflow = s.approvedOutflow ∧ s.vaultBal ≥ s.tx.outflow ∧ MultisigValid s.multisig
/-- Raw Coral Multisig `DeFiEcosystem` instantiation (zero artificial wrappers!). -/
def coralRawEco : DeFiEcosystem CoralEcoState CoralAction where
  sys              := { init := coralRawInit, step := coralRawStep }
  isPermissionless := fun a => match a with | .approve _ => False | _ => True
  netValue         := fun _ s => s.attackerBal - s.approvedOutflow
  vaultBal         := fun s _ => s.vaultBal
  vaultLiabilities := fun s _ => if !s.onChainDidExecute then s.tx.outflow else 0
  maturedClaim     := fun _ _ s => if !s.onChainDidExecute then s.tx.outflow else 0
  receivedValue    := fun _ s s' => s'.attackerBal - s.attackerBal
/-- **COUNTEREXAMPLE (HIGH — `lib.rs:153-189`)**:
    `execute_transaction` is **100% permissionless** and calls `invoke_signed` BEFORE setting
    (and flushing) `transaction.did_execute = true`. A single approved 100-token transaction
    targeting a callback-capable program or Token-2022 `TransferHook` can be reentrantly replayed
    to drain 200 tokens (up to `MAX_CPI_DEPTH = 4`x), violating **Law I (`NoRiskFreeExtraction`)**! -/
theorem cei_reentrancy_violates_noRiskFreeExtraction (attacker : Pubkey) :
    ¬ NoRiskFreeExtraction coralRawEco attacker := by
  intro hLaw
  let m  : Multisig := ⟨[1, 2], 2, 255, 0⟩
  let tx : Transaction := ⟨10, 99, [], [true, true], false, 0, 100⟩
  let s0 : CoralEcoState := ⟨10, 11, 20, m, tx, false, 500, 0, 100, 0⟩
  let s1 : CoralEcoState := { s0 with vaultBal := 400, attackerBal := 100, cpiDepth := 1 }
  let s2 : CoralEcoState := { s0 with vaultBal := 300, attackerBal := 200, cpiDepth := 2 }
  have hInit : coralRawInit s0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [s0, tx]; omega, ⟨by decide, by decide, by decide⟩⟩
  have hStep1 : coralRawStep s0 .enterExecute = .ok s1 := by
    simp [coralRawStep, validateExecute, Transaction.numSigners, MAX_CPI_DEPTH, s0, s1, m, tx]
  have hStep2 : coralRawStep s1 .enterExecute = .ok s2 := by
    simp [coralRawStep, validateExecute, Transaction.numSigners, MAX_CPI_DEPTH, s0, s1, s2, m, tx]
  have hP : coralRawEco.isPermissionless .enterExecute := trivial
  have hPerm : ReachablePermissionless coralRawEco s0 s2 :=
    .step (.step .refl hP hStep1) hP hStep2
  have hLe := hLaw s0 s2 (.init hInit) hPerm
  simp [coralRawEco, s0, s2] at hLe
/-! ### 5. Patched Coral Multisig (CEI + Pre-CPI `.exit()` Flush) — All 3 Universal Laws PROVED -/
/-- **PATCHED `execute_transaction`**: sets `did_execute = true` AND flushes to `AccountInfo.data`
    via `ctx.accounts.transaction.exit(ctx.program_id)?` BEFORE calling `invoke_signed`! -/
def coralPatchedStep (s : CoralEcoState) (a : CoralAction) : RuntimeResult CoralEcoState :=
  match a with
  | .approve owner =>
    match approveTx s.multisig s.multisigPk owner s.tx with
    | .error _ => .error (.ProgramError 1) | .ok tx' => .ok { s with tx := tx' }
  | .enterExecute =>
    if s.cpiDepth ≥ MAX_CPI_DEPTH then .error .CpiDepthExceeded
    else
      let onChainTx := { s.tx with didExecute := s.onChainDidExecute }
      match validateExecute s.multisig s.multisigPk onChainTx with
      | .error _ => .error (.ProgramError 2)
      | .ok () =>
        if s.vaultBal < s.tx.outflow then .error (.InsufficientLamports s.vaultBal s.tx.outflow)
        else .ok { s with tx := { s.tx with didExecute := true }, onChainDidExecute := true,
                          vaultBal := s.vaultBal - s.tx.outflow,
                          attackerBal := s.attackerBal + s.tx.outflow, cpiDepth := s.cpiDepth + 1 }
  | .resumeExecute =>
    if s.cpiDepth = 0 then .error (.ProgramError 3)
    else .ok { s with cpiDepth := s.cpiDepth - 1 }
def coralPatchedEco : DeFiEcosystem CoralEcoState CoralAction where
  sys              := { init := coralRawInit, step := coralPatchedStep }
  isPermissionless := fun a => match a with | .approve _ => False | _ => True
  netValue         := fun _ s => s.attackerBal - s.approvedOutflow
  vaultBal         := fun s _ => s.vaultBal
  vaultLiabilities := fun s _ => if !s.onChainDidExecute then s.tx.outflow else 0
  maturedClaim     := fun _ _ s => if !s.onChainDidExecute then s.tx.outflow else 0
  receivedValue    := fun _ s s' => s'.attackerBal - s.attackerBal
def coralPatchedInv (s : CoralEcoState) : Prop :=
  s.tx.didExecute = s.onChainDidExecute ∧ s.tx.multisig = s.multisigPk ∧
  s.tx.ownerSetSeqno = s.multisig.ownerSetSeqno ∧ s.tx.outflow = s.approvedOutflow ∧
  MultisigValid s.multisig ∧
  (if !s.onChainDidExecute then s.attackerBal = 0 ∧ s.vaultBal ≥ s.tx.outflow
   else s.attackerBal ≤ s.approvedOutflow)
theorem coralPatchedInv_init {s : CoralEcoState} (h : coralRawInit s) : coralPatchedInv s := by
  rcases h with ⟨_, hAtt, hDid, hOn, hPk, hSeq, hOut, hBal, hValid⟩
  exact ⟨by rw [hDid, hOn], hPk, hSeq, hOut, hValid, by simp [hOn, hAtt, hBal]⟩
theorem coralPatchedInv_step {s s' : CoralEcoState} {a : CoralAction}
    (hInv : coralPatchedInv s) (hStep : coralPatchedStep s a = .ok s') : coralPatchedInv s' := by
  rcases hInv with ⟨hSync, hPk, hSeq, hOut, hValid, hAcc⟩
  cases a with
  | approve owner =>
    simp only [coralPatchedStep] at hStep
    cases hApp : approveTx s.multisig s.multisigPk owner s.tx with
    | error _ => rw [hApp] at hStep; cases hStep
    | ok tx' =>
      rw [hApp] at hStep; injection hStep with hEq; subst hEq
      unfold approveTx at hApp
      split at hApp; · cases hApp
      split at hApp; · cases hApp
      cases hIdx : s.multisig.ownerIndexOpt owner with
      | none => simp [hIdx] at hApp
      | some idx =>
        simp only [hIdx, Except.ok.injEq] at hApp; subst hApp
        exact ⟨hSync, hPk, hSeq, hOut, hValid, hAcc⟩
  | enterExecute =>
    simp only [coralPatchedStep] at hStep
    split at hStep; · cases hStep
    cases hVal : validateExecute s.multisig s.multisigPk { s.tx with didExecute := s.onChainDidExecute } with
    | error _ => rw [hVal] at hStep; cases hStep
    | ok _ =>
      rw [hVal] at hStep; dsimp only at hStep
      split at hStep; · cases hStep
      injection hStep with hEq; subst hEq
      unfold validateExecute at hVal
      split at hVal; · cases hVal
      split at hVal; · cases hVal
      split at hVal; · cases hVal
      rename_i _ _ hNotExec
      have hOnF : s.onChainDidExecute = false := by
        cases hc : s.onChainDidExecute <;> simp [hc] at hNotExec ⊢
      simp only [hOnF, Bool.not_false, ↓reduceIte] at hAcc
      exact ⟨rfl, hPk, hSeq, hOut, hValid, by simp [hAcc.1, hOut]⟩
  | resumeExecute =>
    simp only [coralPatchedStep] at hStep
    split at hStep; · cases hStep
    injection hStep with hEq; subst hEq
    exact ⟨hSync, hPk, hSeq, hOut, hValid, hAcc⟩
/-- **Law I PROVED (Patched)**: No permissionless sequence can extract risk-free profit. -/
theorem patched_noRiskFreeExtraction (attacker : Pubkey) :
    NoRiskFreeExtraction coralPatchedEco attacker := by
  have hReach : ∀ s, Reachable coralPatchedEco.sys s → coralPatchedInv s :=
    inductive_invariant coralPatchedEco.sys coralPatchedInv
      (fun _ h => coralPatchedInv_init h) (fun _ _ _ hi hs => coralPatchedInv_step hi hs)
  apply noRiskFreeExtraction_of_step coralPatchedEco coralPatchedInv attacker hReach
    (fun _ _ _ hi hs => coralPatchedInv_step hi hs)
  intro s a s' hInv _ hStep
  rcases coralPatchedInv_step hInv hStep with ⟨_, _, _, _, _, hAcc'⟩
  cases hOn' : s'.onChainDidExecute with
  | false => simp only [hOn', Bool.not_false, ↓reduceIte] at hAcc'; simp [coralPatchedEco, hAcc'.1]
  | true  => simp only [hOn', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc'; simp only [coralPatchedEco]; omega
/-- **Law II PROVED (Patched)**: Actual vault balance always covers pending liabilities. -/
theorem patched_globalVaultSolvency : GlobalVaultSolvency coralPatchedEco := by
  apply globalVaultSolvency_of_inv coralPatchedEco coralPatchedInv
    (fun _ h => coralPatchedInv_init h) (fun _ _ _ hi hs => coralPatchedInv_step hi hs)
  intro s _ hInv
  rcases hInv with ⟨_, _, _, _, _, hAcc⟩
  cases hOn : s.onChainDidExecute with
  | false => simp only [hOn, Bool.not_false, ↓reduceIte] at hAcc; simp [coralPatchedEco, hOn, hAcc.2]
  | true  => simp [coralPatchedEco, hOn]
/-- **Law III PROVED (Patched)**: Every approved pending transaction has a succeeding
    permissionless `enterExecute` delivering `≥ maturedClaim`. -/
theorem patched_vaultLiveness :
    VaultLiveness coralPatchedEco
      (fun s => s.tx.numSigners ≥ s.multisig.threshold ∧ s.cpiDepth < MAX_CPI_DEPTH) := by
  apply vaultLiveness_of_inv coralPatchedEco coralPatchedInv
    (fun s => s.tx.numSigners ≥ s.multisig.threshold ∧ s.cpiDepth < MAX_CPI_DEPTH)
    (fun _ h => coralPatchedInv_init h) (fun _ _ _ hi hs => coralPatchedInv_step hi hs)
  intro s _ _ hInv ⟨hQuorum, hDepth⟩ hPos
  rcases hInv with ⟨_, hPk, hSeq, _, _, hAcc⟩
  cases hOn : s.onChainDidExecute with
  | true => simp [coralPatchedEco, hOn] at hPos
  | false =>
    simp only [hOn, Bool.not_false, ↓reduceIte] at hAcc
    have hVal : validateExecute s.multisig s.multisigPk { s.tx with didExecute := false } = .ok () := by
      unfold validateExecute
      have h1 : (s.tx.multisig != s.multisigPk) = false := by simp [hPk]
      have h2 : (s.multisig.ownerSetSeqno != s.tx.ownerSetSeqno) = false := by simp [hSeq]
      have h3 : ¬ (({ s.tx with didExecute := false } : Transaction).numSigners < s.multisig.threshold) := by
        simpa [Transaction.numSigners] using Nat.not_lt.mpr hQuorum
      simp [h1, h2, h3]
    let s' : CoralEcoState := { s with
      tx := { s.tx with didExecute := true }, onChainDidExecute := true,
      vaultBal := s.vaultBal - s.tx.outflow, attackerBal := s.attackerBal + s.tx.outflow,
      cpiDepth := s.cpiDepth + 1 }
    refine ⟨.enterExecute, s', trivial, ?_, ?_⟩
    · simp only [coralPatchedEco, coralPatchedStep, hOn]
      have hDep : ¬ (s.cpiDepth ≥ MAX_CPI_DEPTH) := by omega
      have hBal : ¬ (s.vaultBal < s.tx.outflow) := by omega
      simp [hDep, hVal, hBal, s']
    · simp only [coralPatchedEco, hOn, Bool.not_false, ↓reduceIte, s']; omega
end Solana.Protocols.CoralMultisig
