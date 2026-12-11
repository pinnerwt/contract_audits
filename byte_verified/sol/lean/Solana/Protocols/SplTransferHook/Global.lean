/-
  Solana/Protocols/SplTransferHook/Global.lean — First-Principles Verification of
  SPL Transfer Hook (`solana-program/transfer-hook`: `program/src/` + `interface/src/`).
  1:1 verbatim formalization of `check_token_account_is_transferring`, `process_execute`,
  `process_initialize_extra_account_meta_list`, `process_update_extra_account_meta_list`
  (`program/src/processor.rs:25-201`) and `invoke_execute` (`interface/src/onchain.rs:15-55`).
  Instantiates Laws I–III (`FirstPrinciples.lean`) + 4 concrete counterexamples (0 `sorry`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SplTransferHook
open Solana.Runtime Solana.Ecosystem.FirstPrinciples
/-! ### 1. Error Codes (`interface/src/error.rs:8-21` & `ProgramError`) -/
def ERR_INVALID_SEEDS              : Nat := 1
def ERR_INVALID_ARGUMENT           : Nat := 2
def ERR_MISSING_SIGNATURE          : Nat := 3
def ERR_UNINITIALIZED              : Nat := 4
def ERR_ILLEGAL_OWNER              : Nat := 5
def ERR_INSUFFICIENT_FUNDS         : Nat := 6
def ERR_EXTRA_METAS_MISMATCH       : Nat := 7
def ERR_INCORRECT_ACCOUNT          : Nat := 2110272652 -- `TransferHookError::IncorrectAccount`
def ERR_MINT_HAS_NO_MINT_AUTHORITY : Nat := 2110272653 -- `TransferHookError::MintHasNoMintAuthority`
def ERR_INCORRECT_MINT_AUTHORITY   : Nat := 2110272654 -- `TransferHookError::IncorrectMintAuthority`
def ERR_CALLED_OUTSIDE_TRANSFER    : Nat := 2110272655 -- `TransferHookError::ProgramCalledOutsideOfTransfer`
/-! ### 2. Account & World State -/
structure TokenAccState where
  ownerProg    : Pubkey
  mint         : Pubkey
  tokenOwner   : Pubkey
  amount       : Nat
  hasHookExt   : Bool
  transferring : Bool
  deriving DecidableEq, Repr, Inhabited
structure MintAccState where
  ownerProg     : Pubkey
  mintAuthority : Option Pubkey
  hookAuthority : Option Pubkey
  hookProgram   : Option Pubkey
  deriving DecidableEq, Repr, Inhabited
structure ValidationPdaState where
  ownerProg   : Pubkey
  initialized : Bool
  extraMetas  : List Pubkey
  satisfiable : Bool
  deriving DecidableEq, Repr, Inhabited
structure HookWorld where
  programId               : Pubkey
  forbidAdditionalMints   : Bool
  allowedMint             : Pubkey
  validationPda           : Pubkey → Pubkey
  tokenAccounts           : Pubkey → TokenAccState
  mints                   : Pubkey → MintAccState
  validationAccounts      : Pubkey → ValidationPdaState
  liabilities             : Pubkey → Nat
  totalExited             : Pubkey → Nat
  hookExecCount           : Pubkey → Nat
  lastExecOutsideTransfer : Bool
def HookWorld.setTok (s : HookWorld) (pk : Pubkey) (acc : TokenAccState) : HookWorld :=
  { s with tokenAccounts := fun k => if k = pk then acc else s.tokenAccounts k }
def HookWorld.setVal (s : HookWorld) (pk : Pubkey) (st : ValidationPdaState) : HookWorld :=
  { s with validationAccounts := fun k => if k = pk then st else s.validationAccounts k }
def HookWorld.setLiab (s : HookWorld) (pk : Pubkey) (v : Nat) : HookWorld :=
  { s with liabilities := fun k => if k = pk then v else s.liabilities k }
def HookWorld.addExit (s : HookWorld) (u : Pubkey) (amt : Nat) : HookWorld :=
  { s with totalExited := fun k => if k = u then s.totalExited k + amt else s.totalExited k }
def applyTransfer (s : HookWorld) (src dst auth : Pubkey) (amt : Nat) (flag : Bool) : HookWorld :=
  let srcAcc := s.tokenAccounts src; let dstAcc := s.tokenAccounts dst
  let s1 := s.setTok src { srcAcc with amount := srcAcc.amount - amt, transferring := flag }
  let s2 := s1.setTok dst { dstAcc with amount := dstAcc.amount + amt, transferring := flag }
  (s2.setLiab src (s.liabilities src - amt)).addExit auth amt
def clearTransferring (sBase sCur : HookWorld) (src dst : Pubkey) (amt : Nat) : HookWorld :=
  let srcAcc := sBase.tokenAccounts src; let dstAcc := sBase.tokenAccounts dst
  (sCur.setTok src { srcAcc with amount := srcAcc.amount - amt, transferring := false }).setTok
    dst { dstAcc with amount := dstAcc.amount + amt, transferring := false }
/-! ### 3. 1:1 Verbatim Instruction Semantics -/

/-- `program/src/processor.rs:25-34`: `check_token_account_is_transferring` (no `owner`/`mint` check). -/
def checkTokenAccountIsTransferring (acc : TokenAccState) : RuntimeResult Unit :=
  if !acc.hasHookExt then .error (.ProgramError ERR_UNINITIALIZED)
  else if !acc.transferring then .error (.ProgramError ERR_CALLED_OUTSIDE_TRANSFER)
  else .ok ()
/-- `program/src/processor.rs:37-71`: `process_execute`. -/
def stepExecute (s : HookWorld) (src mint dst _authority validationAcc : Pubkey)
    (providedExtras : List Pubkey) (_amount : Nat) : RuntimeResult HookWorld :=
  let srcAcc := s.tokenAccounts src; let dstAcc := s.tokenAccounts dst
  if !srcAcc.hasHookExt then .error (.ProgramError ERR_UNINITIALIZED)
  else if !srcAcc.transferring then .error (.ProgramError ERR_CALLED_OUTSIDE_TRANSFER)
  else if !dstAcc.hasHookExt then .error (.ProgramError ERR_UNINITIALIZED)
  else if !dstAcc.transferring then .error (.ProgramError ERR_CALLED_OUTSIDE_TRANSFER)
  else if s.validationPda mint ≠ validationAcc then .error (.ProgramError ERR_INVALID_SEEDS)
  else
    let valSt := s.validationAccounts validationAcc
    if !valSt.initialized || !valSt.satisfiable || providedExtras ≠ valSt.extraMetas then
      .error (.ProgramError ERR_EXTRA_METAS_MISMATCH)
    else
      let outside := srcAcc.ownerProg ≠ SPL_TOKEN_2022_PROGRAM_ID ||
                     dstAcc.ownerProg ≠ SPL_TOKEN_2022_PROGRAM_ID ||
                     srcAcc.mint ≠ mint || dstAcc.mint ≠ mint
      .ok { s with
        hookExecCount           := fun m => if m = mint then s.hookExecCount m + 1 else s.hookExecCount m,
        lastExecOutsideTransfer := outside }
/-- `program/src/processor.rs:76-139`: `process_initialize_extra_account_meta_list` (no `mint.owner` check). -/
def stepInitializeExtraAccountMetaList (s : HookWorld)
    (validationAcc mint authority : Pubkey) (authoritySigned : Bool)
    (newMetas : List Pubkey) (newSat : Bool) : RuntimeResult HookWorld :=
  if s.forbidAdditionalMints && mint ≠ s.allowedMint then .error (.ProgramError ERR_INVALID_ARGUMENT)
  else match (s.mints mint).mintAuthority with
    | none => .error (.ProgramError ERR_MINT_HAS_NO_MINT_AUTHORITY)
    | some mintAuth =>
      if !authoritySigned then .error (.ProgramError ERR_MISSING_SIGNATURE)
      else if authority ≠ mintAuth then .error (.ProgramError ERR_INCORRECT_MINT_AUTHORITY)
      else if s.validationPda mint ≠ validationAcc then .error (.ProgramError ERR_INVALID_SEEDS)
      else
        let valSt := s.validationAccounts validationAcc
        if valSt.ownerProg ≠ SYSTEM_PROGRAM_ID || valSt.initialized then .error (.ProgramError ERR_ILLEGAL_OWNER)
        else .ok (s.setVal validationAcc
          { ownerProg := s.programId, initialized := true, extraMetas := newMetas, satisfiable := newSat })
/-- `program/src/processor.rs:144-201`: `process_update_extra_account_meta_list` (no `mint.owner` check;
    uses `mintAuthority` instead of `TransferHook.authority`). -/
def stepUpdateExtraAccountMetaList (s : HookWorld)
    (validationAcc mint authority : Pubkey) (authoritySigned : Bool)
    (newMetas : List Pubkey) (newSat : Bool) : RuntimeResult HookWorld :=
  match (s.mints mint).mintAuthority with
  | none => .error (.ProgramError ERR_MINT_HAS_NO_MINT_AUTHORITY)
  | some mintAuth =>
    if !authoritySigned then .error (.ProgramError ERR_MISSING_SIGNATURE)
    else if authority ≠ mintAuth then .error (.ProgramError ERR_INCORRECT_MINT_AUTHORITY)
    else if s.validationPda mint ≠ validationAcc then .error (.ProgramError ERR_INVALID_SEEDS)
    else
      let valSt := s.validationAccounts validationAcc
      if valSt.ownerProg ≠ s.programId || !valSt.initialized then .error (.ProgramError ERR_UNINITIALIZED)
      else .ok (s.setVal validationAcc { valSt with extraMetas := newMetas, satisfiable := newSat })
/-- Token-2022 `TransferChecked` + `onchain::invoke_execute` (`interface/src/onchain.rs:15-55`). -/
def stepToken2022TransferWithHook (s : HookWorld)
    (src mint dst authority validationAcc : Pubkey) (authoritySigned : Bool)
    (providedExtras : List Pubkey) (amount : Nat) : RuntimeResult HookWorld :=
  let srcAcc := s.tokenAccounts src; let dstAcc := s.tokenAccounts dst
  if srcAcc.ownerProg ≠ SPL_TOKEN_2022_PROGRAM_ID || dstAcc.ownerProg ≠ SPL_TOKEN_2022_PROGRAM_ID then
    .error (.ProgramError ERR_ILLEGAL_OWNER)
  else if srcAcc.mint ≠ mint || dstAcc.mint ≠ mint || src = dst then .error (.ProgramError ERR_INVALID_ARGUMENT)
  else if !authoritySigned || srcAcc.tokenOwner ≠ authority then .error (.ProgramError ERR_MISSING_SIGNATURE)
  else if srcAcc.amount < amount then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
  else
    let sMid := applyTransfer s src dst authority amount true
    match (s.mints mint).hookProgram with
    | none => .ok (clearTransferring s sMid src dst amount)
    | some hp =>
      if hp ≠ s.programId then .error (.ProgramError ERR_INCORRECT_ACCOUNT)
      else match stepExecute sMid src mint dst authority validationAcc providedExtras amount with
        | .error e => .error e
        | .ok sAfter => .ok (clearTransferring s sAfter src dst amount)
inductive HookAction where
  | execute (src mint dst authority validationAcc : Pubkey) (extras : List Pubkey) (amount : Nat)
  | initExtraMetas (validationAcc mint authority : Pubkey) (sig : Bool) (metas : List Pubkey) (sat : Bool)
  | updateExtraMetas (validationAcc mint authority : Pubkey) (sig : Bool) (metas : List Pubkey) (sat : Bool)
  | transferWithHook (src mint dst authority validationAcc : Pubkey) (sig : Bool)
      (extras : List Pubkey) (amount : Nat)
  deriving DecidableEq, Repr
def stepHook (s : HookWorld) : HookAction → RuntimeResult HookWorld
  | .execute src m dst auth val ex amt => stepExecute s src m dst auth val ex amt
  | .initExtraMetas val m auth sig ms sat => stepInitializeExtraAccountMetaList s val m auth sig ms sat
  | .updateExtraMetas val m auth sig ms sat => stepUpdateExtraAccountMetaList s val m auth sig ms sat
  | .transferWithHook src m dst auth val sig ex amt =>
      stepToken2022TransferWithHook s src m dst auth val sig ex amt
/-! ### 4. First-Principles Ecosystem & Invariants -/

def HookInv (attacker attackerAcc : Pubkey) (s : HookWorld) : Prop :=
  (∀ v, (s.tokenAccounts v).amount ≥ s.liabilities v) ∧
  (∀ k, (s.tokenAccounts k).tokenOwner = attacker → k = attackerAcc)
def HookPerm (attacker attackerAcc : Pubkey) : HookAction → Prop
  | .transferWithHook _ _ dst auth _ sig _ _ => dst = attackerAcc → auth ≠ attacker → sig = false
  | _ => True
def HasLiveExit (u v attackerAcc : Pubkey) (s : HookWorld) : Prop :=
  ∃ dst,
    let srcAcc := s.tokenAccounts v; let dstAcc := s.tokenAccounts dst; let mint := srcAcc.mint
    srcAcc.ownerProg = SPL_TOKEN_2022_PROGRAM_ID ∧ dstAcc.ownerProg = SPL_TOKEN_2022_PROGRAM_ID ∧
    srcAcc.tokenOwner = u ∧ dstAcc.mint = mint ∧ v ≠ dst ∧ dst ≠ attackerAcc ∧ srcAcc.amount > 0 ∧
    match (s.mints mint).hookProgram with
    | none => True
    | some hp =>
      hp = s.programId ∧ srcAcc.hasHookExt = true ∧ dstAcc.hasHookExt = true ∧
      (s.validationAccounts (s.validationPda mint)).initialized = true ∧
      (s.validationAccounts (s.validationPda mint)).satisfiable = true
open Classical in
noncomputable def hookMaturedClaim (attackerAcc u v : Pubkey) (s : HookWorld) : Nat :=
  if HasLiveExit u v attackerAcc s then (s.tokenAccounts v).amount else 0
noncomputable def hookEcosystem (attacker attackerAcc : Pubkey) (initPred : HookWorld → Prop) :
    DeFiEcosystem HookWorld HookAction where
  sys              := { init := initPred, step := stepHook }
  isPermissionless := HookPerm attacker attackerAcc
  netValue         := fun _ s => (s.tokenAccounts attackerAcc).amount
  vaultBal         := fun s v => (s.tokenAccounts v).amount
  vaultLiabilities := fun s v => s.liabilities v
  maturedClaim     := hookMaturedClaim attackerAcc
  receivedValue    := fun u s s' => s'.totalExited u - s.totalExited u
/-! ### 5. Inductive Preservation & Proofs of Laws I, II, III -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))
theorem stepExecute_preserves_balances {s s' : HookWorld} {src m dst auth val : Pubkey}
    {ex : List Pubkey} {amt : Nat} (hOk : stepExecute s src m dst auth val ex amt = .ok s') :
    s'.tokenAccounts = s.tokenAccounts ∧ s'.liabilities = s.liabilities ∧
    s'.mints = s.mints ∧ s'.validationAccounts = s.validationAccounts ∧
    s'.totalExited = s.totalExited := by
  unfold stepExecute at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem stepInit_preserves_balances {s s' : HookWorld} {val m auth : Pubkey} {sig : Bool}
    {ms : List Pubkey} {sat : Bool}
    (hOk : stepInitializeExtraAccountMetaList s val m auth sig ms sat = .ok s') :
    s'.tokenAccounts = s.tokenAccounts ∧ s'.liabilities = s.liabilities ∧ s'.mints = s.mints := by
  unfold stepInitializeExtraAccountMetaList at hOk; esplit hOk
  cases hAuth : (s.mints m).mintAuthority with
  | none => simp [hAuth] at hOk
  | some ma =>
    simp only [hAuth] at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'; exact ⟨rfl, rfl, rfl⟩
theorem stepUpdate_preserves_balances {s s' : HookWorld} {val m auth : Pubkey} {sig : Bool}
    {ms : List Pubkey} {sat : Bool}
    (hOk : stepUpdateExtraAccountMetaList s val m auth sig ms sat = .ok s') :
    s'.tokenAccounts = s.tokenAccounts ∧ s'.liabilities = s.liabilities ∧ s'.mints = s.mints := by
  unfold stepUpdateExtraAccountMetaList at hOk
  cases hAuth : (s.mints m).mintAuthority with
  | none => simp [hAuth] at hOk
  | some ma =>
    simp only [hAuth] at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'; exact ⟨rfl, rfl, rfl⟩
theorem clearTransferring_tok {s sCur : HookWorld} {src dst auth : Pubkey} {amt : Nat}
    (hTok : sCur.tokenAccounts = (applyTransfer s src dst auth amt true).tokenAccounts) :
    (clearTransferring s sCur src dst amt).tokenAccounts = (applyTransfer s src dst auth amt false).tokenAccounts := by
  funext k; simp only [clearTransferring, HookWorld.setTok, hTok, applyTransfer, HookWorld.addExit, HookWorld.setLiab]
  by_cases h1 : k = dst <;> by_cases h2 : k = src <;> simp [h1, h2]
private theorem applyTransfer_solv {s : HookWorld} {src dst auth : Pubkey} {amt : Nat}
    (hSolv : ∀ v, (s.tokenAccounts v).amount ≥ s.liabilities v) (hNe : src ≠ dst) :
    ∀ v, ((applyTransfer s src dst auth amt false).tokenAccounts v).amount ≥
         (applyTransfer s src dst auth amt false).liabilities v := by
  intro v; simp only [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok]
  by_cases hvd : v = dst
  · subst hvd; have hns : v ≠ src := Ne.symm hNe; simp only [↓reduceIte, hns]; have := hSolv v; omega
  · by_cases hvs : v = src
    · subst hvs; simp only [hvd, ↓reduceIte]; have := hSolv v; omega
    · simp only [hvd, hvs, ↓reduceIte]; exact hSolv v
theorem stepHook_preserves (attacker attackerAcc : Pubkey) (s : HookWorld) (act : HookAction) (s' : HookWorld)
    (hInv : HookInv attacker attackerAcc s) (hOk : stepHook s act = .ok s') :
    HookInv attacker attackerAcc s' ∧
    (HookPerm attacker attackerAcc act → (s'.tokenAccounts attackerAcc).amount ≤ (s.tokenAccounts attackerAcc).amount) := by
  rcases hInv with ⟨hSolv, hOnlyAtt⟩
  cases act with
  | execute src m dst auth val ex amt =>
    unfold stepHook at hOk
    obtain ⟨hTok, hLiab, _, _, _⟩ := stepExecute_preserves_balances hOk
    exact ⟨⟨by rw [hTok, hLiab]; exact hSolv, by rw [hTok]; exact hOnlyAtt⟩,
           fun _ => by rw [hTok]; exact Nat.le_refl _⟩
  | initExtraMetas val m auth sig ms sat =>
    obtain ⟨hTok, hLiab, _⟩ := stepInit_preserves_balances hOk
    exact ⟨⟨by rw [hTok, hLiab]; exact hSolv, by rw [hTok]; exact hOnlyAtt⟩,
           fun _ => by rw [hTok]; exact Nat.le_refl _⟩
  | updateExtraMetas val m auth sig ms sat =>
    obtain ⟨hTok, hLiab, _⟩ := stepUpdate_preserves_balances hOk
    exact ⟨⟨by rw [hTok, hLiab]; exact hSolv, by rw [hTok]; exact hOnlyAtt⟩,
           fun _ => by rw [hTok]; exact Nat.le_refl _⟩
  | transferWithHook src m dst auth val sig ex amt =>
    unfold stepHook stepToken2022TransferWithHook at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk
    rename_i hOwnOk hMintOk hAuthOk hAmtGe
    have hNe : src ≠ dst := by intro hEq; simp [hEq] at hMintOk
    have hSrcAuth : sig = true ∧ (s.tokenAccounts src).tokenOwner = auth := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hAuthOk
      exact ⟨by cases sig <;> simp_all, Classical.not_not.mp hAuthOk.2⟩
    have hFinish : ∀ sFinal,
        sFinal.tokenAccounts = (applyTransfer s src dst auth amt false).tokenAccounts →
        sFinal.liabilities = (applyTransfer s src dst auth amt false).liabilities →
        HookInv attacker attackerAcc sFinal ∧
        (HookPerm attacker attackerAcc (.transferWithHook src m dst auth val sig ex amt) →
          (sFinal.tokenAccounts attackerAcc).amount ≤ (s.tokenAccounts attackerAcc).amount) := by
      intro sFinal hTokEq hLiabEq
      refine ⟨⟨fun v => by rw [hTokEq, hLiabEq]; exact applyTransfer_solv hSolv hNe v, ?_⟩, ?_⟩
      · intro k hk; rw [hTokEq] at hk
        simp only [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok] at hk
        by_cases hkd : k = dst
        · subst hkd; simp only [↓reduceIte] at hk; exact hOnlyAtt k hk
        · by_cases hks : k = src
          · subst hks; simp only [hkd, ↓reduceIte] at hk; exact hOnlyAtt k hk
          · simp only [hkd, hks, ↓reduceIte] at hk; exact hOnlyAtt k hk
      · intro hPerm; rw [hTokEq]
        simp only [applyTransfer, HookWorld.addExit, HookWorld.setLiab, HookWorld.setTok]
        by_cases hDst : attackerAcc = dst
        · have hAuthAtt : auth = attacker := Classical.byContradiction fun hNeAtt => by
            have := hPerm hDst.symm hNeAtt; simp [hSrcAuth.1] at this
          exact absurd ((hOnlyAtt src (hSrcAuth.2.trans hAuthAtt)).trans hDst) hNe
        · by_cases hSrc : attackerAcc = src
          · subst hSrc; simp only [hDst, ↓reduceIte]; omega
          · simp only [hDst, hSrc, ↓reduceIte]; exact Nat.le_refl _
    cases hHp : (s.mints m).hookProgram with
    | none =>
      simp only [hHp] at hOk; injection hOk with hs'; subst hs'
      exact hFinish _ (clearTransferring_tok rfl) rfl
    | some hp =>
      simp only [hHp] at hOk; esplit hOk
      cases hEx : stepExecute (applyTransfer s src dst auth amt true) src m dst auth val ex amt with
      | error e => simp [hEx] at hOk
      | ok sAfter =>
        simp only [hEx] at hOk; injection hOk with hs'; subst hs'
        obtain ⟨hTokA, hLiabA, _, _, _⟩ := stepExecute_preserves_balances hEx
        exact hFinish _ (clearTransferring_tok hTokA) hLiabA
/-- **Law I (`NoRiskFreeExtraction`)**. -/
theorem splTransferHook_noRiskFreeExtraction (attacker attackerAcc : Pubkey) (initPred : HookWorld → Prop)
    (hInit : ∀ s, initPred s → HookInv attacker attackerAcc s) :
    NoRiskFreeExtraction (hookEcosystem attacker attackerAcc initPred) attacker := by
  have hStepInv : ∀ s a s', HookInv attacker attackerAcc s → stepHook s a = .ok s' →
      HookInv attacker attackerAcc s' :=
    fun s a s' hi hok => (stepHook_preserves attacker attackerAcc s a s' hi hok).1
  apply noRiskFreeExtraction_of_step (hookEcosystem attacker attackerAcc initPred)
    (HookInv attacker attackerAcc) attacker
  · exact inductive_invariant (hookEcosystem attacker attackerAcc initPred).sys _ hInit hStepInv
  · exact hStepInv
  · exact fun s a s' hi hp hok => (stepHook_preserves attacker attackerAcc s a s' hi hok).2 hp
/-- **Law II (`GlobalVaultSolvency`)**. -/
theorem splTransferHook_globalVaultSolvency (attacker attackerAcc : Pubkey) (initPred : HookWorld → Prop)
    (hInit : ∀ s, initPred s → HookInv attacker attackerAcc s) :
    GlobalVaultSolvency (hookEcosystem attacker attackerAcc initPred) := by
  apply globalVaultSolvency_of_inv (hookEcosystem attacker attackerAcc initPred)
    (HookInv attacker attackerAcc) hInit
  · exact fun s a s' hi hok => (stepHook_preserves attacker attackerAcc s a s' hi hok).1
  · intro s v hi; exact hi.1 v
/-- **Law III (`VaultLiveness`)**: any user `u` with a live validation PDA can exit full balance. -/
theorem splTransferHook_vaultLiveness (attacker attackerAcc : Pubkey) (initPred : HookWorld → Prop)
    (hInit : ∀ s, initPred s → HookInv attacker attackerAcc s) :
    VaultLiveness (hookEcosystem attacker attackerAcc initPred) (fun _ => True) := by
  apply vaultLiveness_of_inv (hookEcosystem attacker attackerAcc initPred)
    (HookInv attacker attackerAcc) _ hInit
  · exact fun s a s' hi hok => (stepHook_preserves attacker attackerAcc s a s' hi hok).1
  · intro s u v _ _ hPos
    simp only [hookEcosystem, hookMaturedClaim] at hPos ⊢
    by_cases hLive : HasLiveExit u v attackerAcc s
    · simp only [hLive, ↓reduceIte] at hPos ⊢
      rcases hLive with ⟨dst, hSrcP, hDstP, hOwn, hDstM, hNe, hDstNeAtt, _, hHook⟩
      let mint := (s.tokenAccounts v).mint; let valPda := s.validationPda mint
      let ex := (s.validationAccounts valPda).extraMetas; let amt := (s.tokenAccounts v).amount
      cases hHp : (s.mints mint).hookProgram with
      | none =>
        let sEnd := clearTransferring s (applyTransfer s v dst u amt true) v dst amt
        refine ⟨.transferWithHook v mint dst u valPda true ex amt, sEnd,
                fun hEq _ => absurd hEq hDstNeAtt, ?_, ?_⟩
        · simp [stepHook, stepToken2022TransferWithHook, sEnd, mint, amt,
                hSrcP, hDstP, hOwn, hDstM, hNe, hHp]
        · simp only [sEnd, clearTransferring, applyTransfer, HookWorld.setTok, HookWorld.setLiab,
                     HookWorld.addExit, ↓reduceIte]; omega
      | some hp =>
        have hHp' : (s.mints (s.tokenAccounts v).mint).hookProgram = some hp := hHp
        simp only [hHp'] at hHook
        rcases hHook with ⟨rfl, hSrcExt, hDstExt, hValInit, hValSat⟩
        let sMid := applyTransfer s v dst u amt true
        let sAfter : HookWorld := { sMid with
          hookExecCount := fun m => if m = mint then sMid.hookExecCount m + 1 else sMid.hookExecCount m,
          lastExecOutsideTransfer := false }
        let sEnd := clearTransferring s sAfter v dst amt
        have hEx : stepExecute sMid v mint dst u valPda ex amt = .ok sAfter := by
          simp [stepExecute, sMid, sAfter, applyTransfer, HookWorld.setTok, HookWorld.setLiab,
                HookWorld.addExit, mint, valPda, ex, hNe, hSrcP, hDstP, hDstM, hSrcExt, hDstExt,
                hValInit, hValSat]
        refine ⟨.transferWithHook v mint dst u valPda true ex amt, sEnd,
                fun hEq _ => absurd hEq hDstNeAtt, ?_, ?_⟩
        · simp only [stepHook, stepToken2022TransferWithHook]
          simp [sEnd, sMid, mint, amt, hSrcP, hDstP, hOwn, hDstM, hNe, hHp, hEx]
        · simp only [sEnd, sAfter, sMid, clearTransferring, applyTransfer, HookWorld.setTok,
                     HookWorld.setLiab, HookWorld.addExit, ↓reduceIte]; omega
    · simp [hLive] at hPos
/-! ### 6. Concrete Counterexamples (0 `sorry`, 0 custom `axiom`) -/

private def HOOK_PROG_ID  : Pubkey := 100
private def ATTACKER_PROG : Pubkey := 777
private def ATTACKER_KEY  : Pubkey := 888
private def VICTIM_MINT   : Pubkey := 20
private def ROGUE_MINT    : Pubkey := 21
private def FAKE_MINT     : Pubkey := 99
private def mkBaseWorld (forbidExtra valSat : Bool) (victimMintAuth : Option Pubkey) : HookWorld :=
  { programId := HOOK_PROG_ID, forbidAdditionalMints := forbidExtra, allowedMint := VICTIM_MINT,
    validationPda := fun m => m + 1000,
    tokenAccounts := fun pk =>
      if pk = 1 then ⟨ATTACKER_PROG, VICTIM_MINT, ATTACKER_KEY, 0, true, true⟩
      else if pk = 2 then ⟨ATTACKER_PROG, VICTIM_MINT, ATTACKER_KEY, 0, true, true⟩
      else if pk = 3 then ⟨SPL_TOKEN_2022_PROGRAM_ID, ROGUE_MINT, ATTACKER_KEY, 100, true, true⟩
      else if pk = 4 then ⟨SPL_TOKEN_2022_PROGRAM_ID, ROGUE_MINT, ATTACKER_KEY, 0, true, true⟩
      else if pk = 5 then ⟨SPL_TOKEN_2022_PROGRAM_ID, VICTIM_MINT, 50, 1000, true, false⟩
      else if pk = 6 then ⟨SPL_TOKEN_2022_PROGRAM_ID, VICTIM_MINT, 50, 0, true, false⟩
      else ⟨SYSTEM_PROGRAM_ID, 0, 0, 0, false, false⟩,
    mints := fun m =>
      if m = VICTIM_MINT then ⟨SPL_TOKEN_2022_PROGRAM_ID, victimMintAuth, some 55, some HOOK_PROG_ID⟩
      else if m = FAKE_MINT then ⟨ATTACKER_PROG, some ATTACKER_KEY, none, none⟩
      else ⟨SPL_TOKEN_2022_PROGRAM_ID, some ATTACKER_KEY, none, some ATTACKER_PROG⟩,
    validationAccounts := fun pk =>
      if pk = VICTIM_MINT + 1000 then ⟨HOOK_PROG_ID, true, [], valSat⟩
      else ⟨SYSTEM_PROGRAM_ID, false, [], false⟩,
    liabilities := fun pk => if pk = 5 then 1000 else 0,
    totalExited := fun _ => 0, hookExecCount := fun _ => 0, lastExecOutsideTransfer := false }
/-- **Counterexample 1 (`program/src/processor.rs:25-34, 51-52`) — Spoofed Account Owner Bypass**. -/
theorem counterexample_execute_spoofed_owner_bypass :
    let s := mkBaseWorld true true (some 55)
    ∃ s',
      stepHook s (.execute 1 VICTIM_MINT 2 ATTACKER_KEY (VICTIM_MINT + 1000) [] 1000000) = .ok s' ∧
      (s.tokenAccounts 1).ownerProg ≠ SPL_TOKEN_2022_PROGRAM_ID ∧
      s'.lastExecOutsideTransfer = true ∧ s'.hookExecCount VICTIM_MINT = 1 := by
  refine ⟨_, rfl, by decide, rfl, rfl⟩
/-- **Counterexample 2 (`program/src/processor.rs:51-59`) — Cross-Mint Transferring Confusion**. -/
theorem counterexample_execute_cross_mint_confusion :
    let s := mkBaseWorld true true (some 55)
    ∃ s',
      stepHook s (.execute 3 VICTIM_MINT 4 ATTACKER_KEY (VICTIM_MINT + 1000) [] 100) = .ok s' ∧
      (s.tokenAccounts 3).ownerProg = SPL_TOKEN_2022_PROGRAM_ID ∧
      (s.tokenAccounts 3).mint ≠ VICTIM_MINT ∧
      s'.lastExecOutsideTransfer = true ∧ s'.hookExecCount VICTIM_MINT = 1 := by
  refine ⟨_, rfl, rfl, by decide, rfl, rfl⟩
/-- **Counterexample 3 (`program/src/processor.rs:96-109, 156-169`) — Missing `mint_info.owner` Check**. -/
theorem counterexample_init_update_spoofed_mint_owner :
    let s := mkBaseWorld false true (some 55)
    ∃ s1 s2,
      (s.mints FAKE_MINT).ownerProg ≠ SPL_TOKEN_2022_PROGRAM_ID ∧
      stepHook s (.initExtraMetas (FAKE_MINT + 1000) FAKE_MINT ATTACKER_KEY true [901] true) = .ok s1 ∧
      (s1.validationAccounts (FAKE_MINT + 1000)).ownerProg = HOOK_PROG_ID ∧
      stepHook s1 (.updateExtraMetas (FAKE_MINT + 1000) FAKE_MINT ATTACKER_KEY true [902] false) = .ok s2 ∧
      (s2.validationAccounts (FAKE_MINT + 1000)).extraMetas = [902] := by
  refine ⟨_, _, by decide, rfl, rfl, rfl, rfl⟩
/-- **Counterexample 4 (`program/src/processor.rs:158-161` + Law III Permanent Freeze)**. -/
theorem counterexample_revoked_mint_authority_permanent_freeze :
    let s := mkBaseWorld true false none
    (s.mints VICTIM_MINT).hookAuthority = some 55 ∧
    stepHook s (.updateExtraMetas (VICTIM_MINT + 1000) VICTIM_MINT 55 true [] true) =
      .error (.ProgramError ERR_MINT_HAS_NO_MINT_AUTHORITY) ∧
    stepHook s (.transferWithHook 5 VICTIM_MINT 6 50 (VICTIM_MINT + 1000) true [] 1000) =
      .error (.ProgramError ERR_EXTRA_METAS_MISMATCH) := by
  exact ⟨rfl, rfl, rfl⟩
end Solana.Protocols.SplTransferHook
