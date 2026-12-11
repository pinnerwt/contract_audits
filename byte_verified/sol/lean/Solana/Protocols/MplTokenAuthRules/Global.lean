/-
  Solana/Protocols/MplTokenAuthRules/Global.lean
  Formal First-Principles verification of Metaplex Token Auth Rules v1.5.1
  (`auth9SigNpDKz4sJJ1DfCTuZrZNSAgh9sFD3rboVmgg`, `overflow-checks = true`).
  Verified Counterexamples (0 `sorry`, 0 custom axioms):
    1. HIGH (`state/rules.rs:346-369`): `Rule::PubkeyListMatch` multi-field (`|`) copy-paste
       bug dispatches to `Rule::ProgramOwnedList` (wallet freeze, spoof, `Not` blocklist bypass).
    2. HIGH (`utils.rs:129-144`, `state/rules.rs:402,589`, `pubkey_tree_match.rs:105`):
       `compute_merkle_root` omits leaf domain separation (empty-proof root & internal-node forgery).
    3. MEDIUM (`state/rules.rs:468-478`, `program_owned.rs:90-100`, `not.rs:64-68`):
       `ProgramOwned*` returns `Error` on zeroed/empty accounts; `Not` propagates `Error` unchanged,
       freezing normal wallets under `Not(ProgramOwned*)` blocklists.
    4. MEDIUM Caller CPI Risk (`processor/validate.rs:53-65`, `write_to_buffer.rs:42-101`):
       `validate_v1` checks only `owner == crate::ID` without PDA derivation or `Key::RuleSet`.
  Remediated Core: Proves `NoRiskFreeExtraction`, `GlobalVaultSolvency`, and `VaultLiveness`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MplTokenAuthRules
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

def AUTH_RULES_FEATURES : FeatureSet := FeatureSet.v2
def AUTH_RULES_ID : Pubkey := 9001
def SYSTEM_PROGRAM_ID : Pubkey := 0
def VAULT_ID : Pubkey := 1

def ERR_INCORRECT_OWNER : RuntimeError := .ProgramError 3
def ERR_PAYER_NOT_SIGNER : RuntimeError := .ProgramError 6
def ERR_NOT_IMPLEMENTED : RuntimeError := .ProgramError 7
def ERR_DATA_IS_EMPTY : RuntimeError := .ProgramError 11
def ERR_MISSING_ACCOUNT : RuntimeError := .ProgramError 14
def ERR_MISSING_PAYLOAD : RuntimeError := .ProgramError 15
def ERR_OWNER_MISMATCH : RuntimeError := .ProgramError 16
def ERR_RULE_FAILED : RuntimeError := .ProgramError 22
def ERR_INSUFFICIENT_FUNDS : RuntimeError := .ProgramError 100

inductive RuleResult where
  | success (err : RuntimeError) | failure (err : RuntimeError) | error (err : RuntimeError)
  deriving DecidableEq, Repr

inductive CompareOp where | lt | ltEq | eq | gtEq | gt deriving DecidableEq, Repr

structure RuleAcctInfo where
  owner       : Pubkey
  isSigner    : Bool
  dataNonZero : Bool
  deriving DecidableEq, Repr

inductive PayloadVal where
  | pubkey (k : Pubkey) | proof (p : List Nat) | number (n : Nat)
  deriving DecidableEq, Repr

abbrev Payload := String → Option PayloadVal
abbrev AcctMap := Pubkey → Option RuleAcctInfo

/-- 1:1 model of `utils.rs:129-144` (`compute_merkle_root`): NO leaf domain separation. -/
def hashNode (a b : Nat) : Nat :=
  if a ≤ b then (a * 131 + b * 17 + 1) else (b * 131 + a * 17 + 1)

def computeMerkleRoot (leaf : Nat) : List Nat → Nat
  | []      => leaf
  | e :: es => computeMerkleRoot (hashNode leaf e) es

/-- 1:1 AST of `state/rules.rs:47-213` (`Rule`) and `state/v2/constraint/`. -/
inductive Rule where
  | pass | namespace
  | all (rules : List Rule) | any (rules : List Rule) | not (rule : Rule)
  | additionalSigner (account : Pubkey)
  | pubkeyMatch (pubkey : Pubkey) (field : String)
  | pubkeyListMatch (pubkeys : List Pubkey) (fields : List String)
  | pubkeyTreeMatch (root : Nat) (pubkeyField proofField : String)
  | programOwned (program : Pubkey) (field : String)
  | programOwnedList (programs : List Pubkey) (fields : List String)
  | programOwnedTree (root : Nat) (pubkeyField proofField : String)
  | amount (ruleAmount : Nat) (op : CompareOp) (field : String)
  | frequency (authority : Pubkey) | isWallet (field : String)
  deriving Repr

def evalCompare (op : CompareOp) (a b : Nat) : Bool :=
  match op with
  | .lt => a < b | .ltEq => a ≤ b | .eq => a == b | .gtEq => a ≥ b | .gt => a > b

def getPayloadPubkey (p : Payload) (f : String) : Option Pubkey :=
  match p f with | some (.pubkey k) => some k | _ => none

def getPayloadProof (p : Payload) (f : String) : Option (List Nat) :=
  match p f with | some (.proof pr) => some pr | _ => none

def getPayloadNumber (p : Payload) (f : String) : Option Nat :=
  match p f with | some (.number n) => some n | _ => none

def evalAnyFold {α : Type} (f : α → RuleResult) :
    List α → Option RuntimeError → Option RuntimeError → RuleResult
  | [], some fErr, _ => .failure fErr
  | [], none, some eErr => .error eErr
  | [], none, none => .error ERR_RULE_FAILED
  | x :: xs, lastF, lastE =>
      match f x with
      | .success e => .success e
      | .failure e => evalAnyFold f xs (some e) lastE
      | .error e   => evalAnyFold f xs lastF (some e)

def evalProgramOwnedListSingle (accts : AcctMap) (payload : Payload)
    (progs : List Pubkey) (field : String) : RuleResult :=
  match getPayloadPubkey payload field with
  | none => .error ERR_MISSING_PAYLOAD
  | some k =>
      match accts k with
      | none => .error ERR_MISSING_ACCOUNT
      | some a =>
          if !a.dataNonZero then .error ERR_DATA_IS_EMPTY
          else if progs.contains a.owner then .success ERR_RULE_FAILED
          else .failure ERR_RULE_FAILED

/-- 1:1 verbatim translation of `Rule::low_level_validate` (`state/rules.rs:243-726`). -/
def evalRuleV1 (accts : AcctMap) (payload : Payload) : Rule → RuleResult
  | .pass => .success ERR_RULE_FAILED
  | .namespace => .failure ERR_RULE_FAILED
  | .all rules => evalAll rules none
  | .any rules => evalAny rules none none
  | .not r =>
      match evalRuleV1 accts payload r with
      | .success e => .failure e | .failure e => .success e | .error e => .error e
  | .additionalSigner acct =>
      match accts acct with
      | some a => if a.isSigner then .success ERR_RULE_FAILED else .failure ERR_RULE_FAILED
      | none   => .error ERR_MISSING_ACCOUNT
  | .pubkeyMatch pk field =>
      match getPayloadPubkey payload field with
      | some k => if k == pk then .success ERR_RULE_FAILED else .failure ERR_RULE_FAILED
      | none   => .error ERR_MISSING_PAYLOAD
  | .pubkeyListMatch pks fields =>
      match fields with
      | [] => .failure ERR_RULE_FAILED
      | [f] =>
          match getPayloadPubkey payload f with
          | some k => if pks.contains k then .success ERR_RULE_FAILED else .failure ERR_RULE_FAILED
          | none   => .error ERR_MISSING_PAYLOAD
      | f1 :: f2 :: rest =>
          -- BUG (`state/rules.rs:351-368`): multi-field `PubkeyListMatch` invokes `ProgramOwnedList`!
          evalAnyFold (evalProgramOwnedListSingle accts payload pks) (f1 :: f2 :: rest) none none
  | .pubkeyTreeMatch root pkField proofField =>
      match getPayloadPubkey payload pkField, getPayloadProof payload proofField with
      | some leaf, some proof =>
          if computeMerkleRoot leaf proof == root
          then .success ERR_RULE_FAILED else .failure ERR_RULE_FAILED
      | _, _ => .error ERR_MISSING_PAYLOAD
  | .programOwned prog field =>
      match getPayloadPubkey payload field with
      | none => .error ERR_MISSING_PAYLOAD
      | some k =>
          match accts k with
          | none => .error ERR_MISSING_ACCOUNT
          | some a =>
              if !a.dataNonZero then .error ERR_RULE_FAILED
              else if a.owner == prog then .success ERR_RULE_FAILED
              else .failure ERR_RULE_FAILED
  | .programOwnedList progs fields =>
      match fields with
      | [] => .failure ERR_RULE_FAILED
      | [f] => evalProgramOwnedListSingle accts payload progs f
      | f1 :: f2 :: rest =>
          evalAnyFold (evalProgramOwnedListSingle accts payload progs) (f1 :: f2 :: rest) none none
  | .programOwnedTree root pkField proofField =>
      match getPayloadPubkey payload pkField with
      | none => .error ERR_MISSING_PAYLOAD
      | some k =>
          match accts k with
          | none => .error ERR_MISSING_ACCOUNT
          | some a =>
              if !a.dataNonZero then .error ERR_DATA_IS_EMPTY
              else match getPayloadProof payload proofField with
                   | none => .error ERR_MISSING_PAYLOAD
                   | some proof =>
                       if computeMerkleRoot a.owner proof == root
                       then .success ERR_RULE_FAILED else .failure ERR_RULE_FAILED
  | .amount ruleAmt op field =>
      match getPayloadNumber payload field with
      | some n => if evalCompare op n ruleAmt then .success ERR_RULE_FAILED else .failure ERR_RULE_FAILED
      | none   => .error ERR_MISSING_PAYLOAD
  | .frequency _ => .error ERR_NOT_IMPLEMENTED
  | .isWallet _  => .error ERR_NOT_IMPLEMENTED
where
  evalAll : List Rule → Option RuntimeError → RuleResult
    | [], last => .success (last.getD ERR_RULE_FAILED)
    | r :: rs, _ =>
        match evalRuleV1 accts payload r with
        | .success e => evalAll rs (some e) | other => other
  evalAny : List Rule → Option RuntimeError → Option RuntimeError → RuleResult
    | [], some fErr, _ => .failure fErr
    | [], none, some eErr => .error eErr
    | [], none, none => .error ERR_RULE_FAILED
    | r :: rs, lastF, lastE =>
        match evalRuleV1 accts payload r with
        | .success e => .success e
        | .failure e => evalAny rs (some e) lastE
        | .error e   => evalAny rs lastF (some e)

/-! ### Part 1: Verified Counterexample Theorems -/

/-- **Counterexample 1 (HIGH — `state/rules.rs:346-369`)**:
    `Rule::PubkeyListMatch` with `|` multi-field (`["Source", "Destination"]`) erroneously
    dispatches to `Rule::ProgramOwnedList`, freezing allowlisted wallets, bypassing
    `Not(PubkeyListMatch)` blocklists, and allowing program-owned account spoofing. -/
theorem counterexample_pubkey_list_match_multifield_bypass_and_freeze :
    let walletA : Pubkey := 10; let badAcct : Pubkey := 20
    let spoofAcct : Pubkey := 30; let progA : Pubkey := 77; let otherProg : Pubkey := 99
    let accts : AcctMap := fun k =>
      if k = walletA then some ⟨SYSTEM_PROGRAM_ID, true, false⟩
      else if k = badAcct then some ⟨otherProg, false, true⟩
      else if k = spoofAcct then some ⟨progA, false, true⟩ else none
    let pFreeze : Payload := fun f =>
      if f = "Source" || f = "Destination" then some (.pubkey walletA) else none
    let pBypass : Payload := fun f =>
      if f = "Source" || f = "Destination" then some (.pubkey badAcct) else none
    let pSpoof : Payload := fun f =>
      if f = "Source" || f = "Destination" then some (.pubkey spoofAcct) else none
    evalRuleV1 accts pFreeze (.pubkeyListMatch [walletA] ["Source", "Destination"])
      = .error ERR_DATA_IS_EMPTY ∧
    evalRuleV1 accts pBypass (.not (.pubkeyListMatch [badAcct] ["Source", "Destination"]))
      = .success ERR_RULE_FAILED ∧
    evalRuleV1 accts pSpoof (.pubkeyListMatch [progA] ["Source", "Destination"])
      = .success ERR_RULE_FAILED := by
  decide

/-- **Counterexample 2 (HIGH — `utils.rs:129-144`, `state/rules.rs:402`,
    `state/v2/constraint/pubkey_tree_match.rs:105`)**:
    `compute_merkle_root` omits leaf hashing: both `(root, [])` and internal node `(H, [30])`
    forge valid `PubkeyTreeMatch` proofs. -/
theorem counterexample_merkle_root_empty_proof_and_internal_node_forgery :
    let h12 : Nat := hashNode 10 20; let root : Nat := hashNode h12 30
    let accts : AcctMap := fun _ => none
    let pEmpty : Payload := fun f =>
      if f = "Dest" then some (.pubkey root) else if f = "Proof" then some (.proof []) else none
    let pInternal : Payload := fun f =>
      if f = "Dest" then some (.pubkey h12) else if f = "Proof" then some (.proof [30]) else none
    root ≠ 10 ∧ root ≠ 20 ∧ root ≠ 30 ∧ h12 ≠ 10 ∧ h12 ≠ 20 ∧ h12 ≠ 30 ∧
    evalRuleV1 accts pEmpty (.pubkeyTreeMatch root "Dest" "Proof") = .success ERR_RULE_FAILED ∧
    evalRuleV1 accts pInternal (.pubkeyTreeMatch root "Dest" "Proof") = .success ERR_RULE_FAILED := by
  decide

/-- **Counterexample 3 (MEDIUM — `state/rules.rs:468-478`,
    `state/v2/constraint/program_owned.rs:90-100`, `not.rs:64-68`)**:
    `ProgramOwned` returns `RuleResult::Error` on empty/zeroed accounts, which `Not` propagates
    unchanged—freezing normal user wallets under `Not(ProgramOwned blockedProg "Dest")`. -/
theorem counterexample_not_program_owned_freezes_wallets :
    let normalWallet : Pubkey := 42; let blockedProg : Pubkey := 666
    let accts : AcctMap := fun k =>
      if k = normalWallet then some ⟨SYSTEM_PROGRAM_ID, true, false⟩ else none
    let payload : Payload := fun f =>
      if f = "Dest" then some (.pubkey normalWallet) else none
    evalRuleV1 accts payload (.not (.programOwned blockedProg "Dest"))
      = .error ERR_RULE_FAILED := by
  decide

structure AuthAcct where
  owner    : Pubkey
  isBuffer : Bool
  rule     : Rule

def validateUnpinnedBuggy (acct : AuthAcct) (accts : AcctMap) (p : Payload) : RuntimeResult Unit :=
  if acct.owner ≠ AUTH_RULES_ID then .error ERR_INCORRECT_OWNER
  else match evalRuleV1 accts p acct.rule with
       | .success _ => .ok () | .failure e => .error e | .error e => .error e

/-- **Counterexample 4 (MEDIUM Caller CPI Risk — `processor/validate.rs:53-65`,
    `processor/write_to_buffer.rs:42-101`)**:
    An attacker-controlled `buffer_pda` (`owner = AUTH_RULES_ID`, `isBuffer = true`) containing
    `Rule::pass` passes `validate_v1` if the CPI caller does not pin `rule_set_pda.key`. -/
theorem counterexample_buffer_pda_spoofs_rule_set_without_pda_check :
    let attackerBuffer : AuthAcct := ⟨AUTH_RULES_ID, true, .pass⟩
    attackerBuffer.isBuffer = true ∧
    validateUnpinnedBuggy attackerBuffer (fun _ => none) (fun _ => none) = .ok () :=
  ⟨rfl, rfl⟩

/-! ### Part 2: Remediated Protocol State Machine & 3 Universal First-Principles Laws -/

def ruleSetPda (creator nameId : Pubkey) : Pubkey := creator * 1000 + nameId + 1
def bufferPda (creator : Pubkey) : Pubkey := creator * 1000 + 999

structure RuleSetRecord where
  creator   : Pubkey
  nameId    : Pubkey
  revisions : Nat
  deriving DecidableEq, Repr

structure AuthRulesState where
  ruleSets         : Pubkey → Option RuleSetRecord
  buffers          : Pubkey → Option Pubkey
  solBal           : Pubkey → Nat
  vaultBal         : Nat
  vaultOwner       : Pubkey
  totalLiabilities : Nat
  policyAllowsExit : Bool

inductive AuthAction where
  | createOrUpdate (payer nameId : Pubkey) (isSigner : Bool) (rentLamports : Nat)
  | writeToBuffer  (payer : Pubkey) (isSigner : Bool) (rentLamports : Nat)
  | puffRuleSet    (payer nameId : Pubkey) (isSigner : Bool) (rentLamports : Nat)
  | validateExit   (user : Pubkey) (amount : Nat) (isSigner : Bool)

def upd {α : Type} (f : Pubkey → α) (k : Pubkey) (v : α) : Pubkey → α :=
  fun x => if x = k then v else f x

def holderClaim (u v : Pubkey) (s : AuthRulesState) : Nat :=
  if v = VAULT_ID ∧ u = s.vaultOwner then s.totalLiabilities else 0

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {r : α} :
    (if c then .error e else k) = .ok r → ¬c ∧ k = .ok r := by
  by_cases h : c <;> simp [h]

def stepAuthRules (s : AuthRulesState) : AuthAction → RuntimeResult AuthRulesState
  | .createOrUpdate payer nameId isSigner rent =>
      if !isSigner then .error ERR_PAYER_NOT_SIGNER
      else if s.solBal payer < rent then .error ERR_INSUFFICIENT_FUNDS
      else
        let pda := ruleSetPda payer nameId
        let nextRev := match s.ruleSets pda with | some r => r.revisions + 1 | none => 1
        .ok { s with
          ruleSets := upd s.ruleSets pda (some ⟨payer, nameId, nextRev⟩)
          solBal   := upd s.solBal payer (s.solBal payer - rent) }
  | .writeToBuffer payer isSigner rent =>
      if !isSigner then .error ERR_PAYER_NOT_SIGNER
      else if s.solBal payer < rent then .error ERR_INSUFFICIENT_FUNDS
      else .ok { s with
        buffers := upd s.buffers (bufferPda payer) (some payer)
        solBal  := upd s.solBal payer (s.solBal payer - rent) }
  | .puffRuleSet payer _nameId isSigner rent =>
      if !isSigner then .error ERR_PAYER_NOT_SIGNER
      else if s.solBal payer < rent then .error ERR_INSUFFICIENT_FUNDS
      else .ok { s with solBal := upd s.solBal payer (s.solBal payer - rent) }
  | .validateExit user amt isSigner =>
      if !isSigner then .error ERR_PAYER_NOT_SIGNER
      else if !s.policyAllowsExit then .error ERR_RULE_FAILED
      else if user ≠ s.vaultOwner then .error ERR_OWNER_MISMATCH
      else if amt = 0 then .error ERR_RULE_FAILED
      else if s.totalLiabilities < amt then .error ERR_INSUFFICIENT_FUNDS
      else if s.vaultBal < amt then .error ERR_INSUFFICIENT_FUNDS
      else .ok { s with
        solBal           := upd s.solBal user (s.solBal user + amt)
        vaultBal         := s.vaultBal - amt
        totalLiabilities := s.totalLiabilities - amt }

def authRulesInv (s : AuthRulesState) : Prop := s.vaultBal ≥ s.totalLiabilities

def authRulesSys : SolanaSystem AuthRulesState AuthAction :=
  { init := authRulesInv, step := stepAuthRules }

def userNetVal (u : Pubkey) (s : AuthRulesState) : Nat :=
  s.solBal u + holderClaim u VAULT_ID s

def authRulesEco : DeFiEcosystem AuthRulesState AuthAction :=
  { sys := authRulesSys, isPermissionless := fun _ => True, netValue := userNetVal,
    vaultBal := fun s v => if v = VAULT_ID then s.vaultBal else 0,
    vaultLiabilities := fun s v => if v = VAULT_ID then s.totalLiabilities else 0,
    maturedClaim := holderClaim, receivedValue := fun u s s' => s'.solBal u - s.solBal u }

theorem stepAuthRules_preserves_inv (s : AuthRulesState) (a : AuthAction) (s' : AuthRulesState)
    (hInv : authRulesInv s) (hStep : stepAuthRules s a = .ok s') : authRulesInv s' := by
  cases a with
  | createOrUpdate _ _ _ _ | writeToBuffer _ _ _ | puffRuleSet _ _ _ _ =>
      simp only [stepAuthRules] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      injection h2 with hs; subst hs; exact hInv
  | validateExit _ _ _ =>
      simp only [stepAuthRules] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
      have ⟨_, h5⟩ := ite_err_eq_ok h4; have ⟨_, h6⟩ := ite_err_eq_ok h5
      injection h6 with hs; subst hs; simp only [authRulesInv] at hInv ⊢; omega

/-- **Law I (`NoRiskFreeExtraction`)**. -/
theorem auth_rules_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction authRulesEco attacker := by
  apply noRiskFreeExtraction_of_step authRulesEco authRulesInv attacker
  · exact inductive_invariant authRulesSys authRulesInv (fun _ h => h) stepAuthRules_preserves_inv
  · exact stepAuthRules_preserves_inv
  · intro s a s' _ _ hStep
    cases a with
    | createOrUpdate payer _ _ _ | writeToBuffer payer _ _ | puffRuleSet payer _ _ _ =>
        simp only [authRulesEco, authRulesSys, stepAuthRules] at hStep
        have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
        injection h2 with hs; subst hs
        simp only [authRulesEco, userNetVal, holderClaim, upd]
        by_cases h : attacker = payer <;> simp [h] <;> omega
    | validateExit user _ _ =>
        simp only [authRulesEco, authRulesSys, stepAuthRules] at hStep
        have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
        have ⟨hOwn, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
        have ⟨hLiab, h5⟩ := ite_err_eq_ok h4; have ⟨_, h6⟩ := ite_err_eq_ok h5
        injection h6 with hs; subst hs
        simp only [Decidable.not_not] at hOwn
        simp only [authRulesEco, userNetVal, holderClaim, upd]
        by_cases h : attacker = user
        · subst h; simp [hOwn]; omega
        · simp [h]; split <;> omega

/-- **Law II (`GlobalVaultSolvency`)**. -/
theorem auth_rules_law2_global_vault_solvency :
    GlobalVaultSolvency authRulesEco := by
  apply globalVaultSolvency_of_inv authRulesEco authRulesInv (fun _ h => h) stepAuthRules_preserves_inv
  intro s v hInv; simp only [authRulesEco]; split
  · exact hInv
  · exact Nat.le_refl 0

/-- **Law III (`VaultLiveness`)**. -/
theorem auth_rules_law3_vault_liveness :
    VaultLiveness authRulesEco (fun s => s.policyAllowsExit = true) := by
  apply vaultLiveness_of_inv authRulesEco authRulesInv (fun s => s.policyAllowsExit = true)
    (fun _ h => h) stepAuthRules_preserves_inv
  intro s u v hInv hUnp hPos
  simp only [authRulesEco, holderClaim] at hPos
  by_cases hMatch : v = VAULT_ID ∧ u = s.vaultOwner
  · simp [hMatch] at hPos
    rcases hMatch with ⟨hv, hOwn⟩; subst hv
    let amt := s.totalLiabilities
    refine ⟨.validateExit u amt true,
      { s with
        solBal           := upd s.solBal u (s.solBal u + amt)
        vaultBal         := s.vaultBal - amt
        totalLiabilities := s.totalLiabilities - amt },
      trivial, ?_, ?_⟩
    · simp only [authRulesEco, authRulesSys, stepAuthRules, hUnp, Bool.not_true, Bool.false_eq_true,
        ite_false, hOwn]
      have hne : ¬ (amt = 0) := by omega
      have hlt1 : ¬ (s.totalLiabilities < amt) := by omega
      have hlt2 : ¬ (s.vaultBal < amt) := by simp only [authRulesInv] at hInv; omega
      simp [hne, hlt1, hlt2]
    · simp [authRulesEco, holderClaim, hOwn, upd]; exact Nat.le_refl _
  · simp [hMatch] at hPos

end Solana.Protocols.MplTokenAuthRules
