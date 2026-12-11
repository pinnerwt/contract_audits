/-
  Solana/Protocols/HeliumModGov/Global.lean — Helium Modular Governance Formal Audit

  1:1 verbatim formalization of `/home/pgi/trading/audits/helium-mod-gov/programs/`:
    - `proposal/src/instructions/{vote_v0,update_state_v0}.rs`
    - `state_controller/src/{state,instructions/resolve_v0,instructions/update_state_v0}.rs`
    - `organization_wallet/src/instructions/execute_transaction_v0.rs` (CPI frame-split)
    - `token_voter/src/instructions/{deposit_v0,withdraw_v0,vote_v0,relinquish_vote_v0}.rs`

  Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`):
    1. Law II (`GlobalVaultSolvency`): PROVED (`helium_mod_gov_global_vault_solvency`).
    2. Law I (`NoRiskFreeExtraction`): 3 CRITICAL COUNTEREXAMPLES PROVED:
       - `counterexample_withdraw_while_voted_violates_law1` (`token_voter/withdraw_v0.rs:29-37`)
       - `counterexample_owner_draft_to_resolved_violates_law1` (`state_controller/update_state_v0.rs:24-29`)
       - `counterexample_exec_tx_reentrancy_violates_law1` (`organization_wallet/execute_transaction_v0.rs:22,107-130`)
    3. Law III (`VaultLiveness`):
       - COUNTEREXAMPLE PROVED (`counterexample_dust_donation_violates_law3`: `withdraw_v0.rs:140-142`)
       - PROVED under `CleanVault` (`helium_mod_gov_vault_liveness_clean_vault`).
    4. Tally Counterexample (`counterexample_choice_pct_of_current_wrong_index`: `state_controller/state.rs:275`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.HeliumModGov

open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

/-! ### 1. Core State Types -/

inductive ProposalState where
  | draft | cancelled | voting (startTs : Nat) | resolved (winningChoice endTs : Nat)
  deriving DecidableEq, Repr

structure Proposal where
  owner : Pubkey
  state : ProposalState
  choice0Weight : Nat
  threshold : Nat
  deriving DecidableEq, Repr

structure Receipt where
  holder : Pubkey
  active : Bool
  amount : Nat
  numActiveVotes : Nat
  vaultBal : Nat
  deriving DecidableEq, Repr

structure ChoiceTx where
  choiceIndex : Nat
  allowOffset : Nat
  disableOffset : Nat
  transferAmount : Nat
  closed : Bool
  deriving DecidableEq, Repr

structure CpiExecFrame where
  cachedTx : ChoiceTx
  deriving DecidableEq, Repr

structure ModGovState where
  vaultKey : Pubkey
  treasuryKey : Pubkey
  attacker : Pubkey
  trackedUser : Pubkey
  proposal : Proposal
  receipt : Receipt
  choiceTx : ChoiceTx
  treasuryBal : Nat
  attackerBal : Nat
  userBal : Nat
  now : Nat
  cpiStack : List CpiExecFrame
  deriving DecidableEq, Repr

/-! ### 2. `state_controller/src/state.rs:240-284` (`ChoicePercentageOfCurrent`) -/

def PERCENTAGE_DIVISOR : Nat := 1000000000
def pctThreshold (totalWeight pct : Nat) : Nat :=
  let prod := totalWeight * pct
  prod / PERCENTAGE_DIVISOR + if prod % PERCENTAGE_DIVISOR > 0 then 1 else 0
def choicePctOfCurrentBuggy (weights remaining : List Nat) (pct : Nat) : List Nat :=
  let total := remaining.foldl (fun acc c => acc + weights.getD c 0) 0
  let thr := pctThreshold total pct
  if thr == 0 then []
  else (remaining.zipIdx).filterMap fun (c, idx) => if weights.getD c 0 ≥ thr then some idx else none

theorem counterexample_choice_pct_of_current_wrong_index :
    choicePctOfCurrentBuggy [0, 100, 0] [1, 2] 500000000 = [0] := by decide

/-! ### 3. Verbatim 1:1 Rust State Transitions -/

/-- `token_voter/src/instructions/deposit_v0.rs:140-152` -/
def stepDeposit (s : ModGovState) (caller : Pubkey) (amount : Nat) : RuntimeResult ModGovState :=
  if s.receipt.active then .error (.ProgramError 1)
  else if caller = s.attacker then
    if s.attackerBal < amount then .error (.ProgramError 2)
    else .ok { s with attackerBal := s.attackerBal - amount, receipt := ⟨caller, true, amount, 0, amount⟩ }
  else if caller = s.trackedUser then
    if s.userBal < amount then .error (.ProgramError 3)
    else .ok { s with userBal := s.userBal - amount, receipt := ⟨caller, true, amount, 0, amount⟩ }
  else .error (.ProgramError 4)

/-- `token_voter/src/instructions/vote_v0.rs:64-105` + `proposal/src/instructions/vote_v0.rs:38-82` -/
def stepVote (s : ModGovState) (caller : Pubkey) : RuntimeResult ModGovState :=
  if !s.receipt.active then .error (.ProgramError 10)
  else if s.receipt.holder ≠ caller then .error (.MissingRequiredSignature caller)
  else match s.proposal.state with
    | .voting _ => .ok { s with
        receipt  := { s.receipt with numActiveVotes := s.receipt.numActiveVotes + 1 },
        proposal := { s.proposal with choice0Weight := s.proposal.choice0Weight + s.receipt.amount } }
    | _ => .error (.ProgramError 11)

/-- `token_voter/src/instructions/relinquish_vote_v0.rs:67-108` -/
def stepRelinquish (s : ModGovState) (caller : Pubkey) : RuntimeResult ModGovState :=
  if !s.receipt.active then .error (.ProgramError 20)
  else if s.receipt.holder ≠ caller then .error (.MissingRequiredSignature caller)
  else if s.receipt.numActiveVotes = 0 then .error (.ProgramError 21)
  else if s.proposal.choice0Weight < s.receipt.amount then .error (.ProgramError 22)
  else match s.proposal.state with
    | .voting _ => .ok { s with
        receipt  := { s.receipt with numActiveVotes := s.receipt.numActiveVotes - 1 },
        proposal := { s.proposal with choice0Weight := s.proposal.choice0Weight - s.receipt.amount } }
    | _ => .error (.ProgramError 23)

/-- `token_voter/src/instructions/withdraw_v0.rs:29-37, 125-145` (VERBATIM):
    BUG A: NEVER checks `numActiveVotes == 0`.
    BUG B: Transfers `receipt.amount` (L140), then `close_account(vault)` (L142) requiring `vaultBal = amount`. -/
def stepWithdraw (s : ModGovState) (caller : Pubkey) : RuntimeResult ModGovState :=
  if !s.receipt.active then .error (.ProgramError 30)
  else if s.receipt.holder ≠ caller then .error (.MissingRequiredSignature caller)
  else if s.receipt.vaultBal < s.receipt.amount then .error (.ProgramError 31)
  else if s.receipt.vaultBal - s.receipt.amount ≠ 0 then .error (.ProgramError 32)
  else if caller = s.attacker then
    .ok { s with attackerBal := s.attackerBal + s.receipt.amount,
                 receipt := { s.receipt with active := false, amount := 0, numActiveVotes := 0, vaultBal := 0 } }
  else if caller = s.trackedUser then
    .ok { s with userBal := s.userBal + s.receipt.amount,
                 receipt := { s.receipt with active := false, amount := 0, numActiveVotes := 0, vaultBal := 0 } }
  else .error (.ProgramError 33)

/-- Permissionless SPL Token transfer of `dust > 0` to the publicly known `vault` ATA. -/
def stepDonateDust (s : ModGovState) (dust : Nat) : RuntimeResult ModGovState :=
  if dust = 0 then .error (.ProgramError 40)
  else if !s.receipt.active then .error (.ProgramError 41)
  else if s.attackerBal < dust then .error (.ProgramError 42)
  else .ok { s with attackerBal := s.attackerBal - dust,
                    receipt := { s.receipt with vaultBal := s.receipt.vaultBal + dust } }

/-- `state_controller/src/instructions/resolve_v0.rs:31-54` -/
def stepResolve (s : ModGovState) : RuntimeResult ModGovState :=
  match s.proposal.state with
  | .voting _ =>
    if s.proposal.choice0Weight < s.proposal.threshold then .error (.ProgramError 50)
    else .ok { s with proposal := { s.proposal with state := .resolved 0 s.now } }
  | _ => .error (.ProgramError 51)

/-- `state_controller/src/instructions/update_state_v0.rs:24-56` (VERBATIM):
    BUG: `_ => true` allows `draft`/`cancelled` → `resolved` directly with 0 votes! -/
def stepOwnerUpdateState (s : ModGovState) (caller : Pubkey) (newState : ProposalState) :
    RuntimeResult ModGovState :=
  if caller ≠ s.proposal.owner then .error (.MissingRequiredSignature caller)
  else match s.proposal.state with
    | .voting _ =>
      if newState = .cancelled then .ok { s with proposal := { s.proposal with state := newState } }
      else .error (.ProgramError 60)
    | .resolved _ _ => .error (.ProgramError 61)
    | _ => .ok { s with proposal := { s.proposal with state := newState } }

/-- `organization_wallet/src/instructions/execute_transaction_v0.rs:20-35, 107-130` (ENTER):
    Executes CPI transferring `transferAmount` BEFORE Anchor `close = refund` runs! -/
def stepEnterExecTx (s : ModGovState) : RuntimeResult ModGovState :=
  if s.choiceTx.closed then .error (.ProgramError 70)
  else match s.proposal.state with
    | .resolved winChoice endTs =>
      if winChoice ≠ s.choiceTx.choiceIndex then .error (.ProgramError 71)
      else if s.now < endTs + s.choiceTx.allowOffset then .error (.ProgramError 72)
      else if s.now ≥ endTs + s.choiceTx.disableOffset then .error (.ProgramError 73)
      else if s.treasuryBal < s.choiceTx.transferAmount then .error (.ProgramError 74)
      else .ok { s with
        treasuryBal := s.treasuryBal - s.choiceTx.transferAmount,
        attackerBal := s.attackerBal + s.choiceTx.transferAmount,
        cpiStack    := ⟨s.choiceTx⟩ :: s.cpiStack }
    | _ => .error (.ProgramError 75)

/-- `organization_wallet/src/instructions/execute_transaction_v0.rs:22` (RESUME / Anchor `exit()`). -/
def stepResumeExecTx (s : ModGovState) : RuntimeResult ModGovState :=
  match s.cpiStack with
  | [] => .error (.ProgramError 80)
  | _ :: rest => .ok { s with choiceTx := { s.choiceTx with closed := true }, cpiStack := rest }

/-! ### 4. Transition System & First-Principles Ecosystem -/

inductive ModGovAction where
  | deposit (caller : Pubkey) (amount : Nat) | vote (caller : Pubkey) | relinquish (caller : Pubkey)
  | withdraw (caller : Pubkey) | donateDust (dust : Nat) | resolve
  | ownerUpdateState (caller : Pubkey) (newState : ProposalState) | enterExecTx | resumeExecTx
  deriving DecidableEq, Repr

def modGovStep (s : ModGovState) (a : ModGovAction) : RuntimeResult ModGovState :=
  match a with
  | .deposit c amt         => stepDeposit s c amt
  | .vote c                => stepVote s c
  | .relinquish c          => stepRelinquish s c
  | .withdraw c            => stepWithdraw s c
  | .donateDust d          => stepDonateDust s d
  | .resolve               => stepResolve s
  | .ownerUpdateState c st => stepOwnerUpdateState s c st
  | .enterExecTx           => stepEnterExecTx s
  | .resumeExecTx          => stepResumeExecTx s

def ModGovInv (s : ModGovState) : Prop :=
  (s.receipt.active = true → s.receipt.vaultBal ≥ s.receipt.amount) ∧
  (s.receipt.active = false → s.receipt.amount = 0 ∧ s.receipt.vaultBal = 0) ∧
  s.attacker ≠ s.trackedUser

def modGovInit (s : ModGovState) : Prop := ModGovInv s ∧ s.cpiStack = []
def modGovSys : SolanaSystem ModGovState ModGovAction := { init := modGovInit, step := modGovStep }

def modGovIsPerm (s_att : Pubkey) : ModGovAction → Prop
  | .deposit c _ | .vote c | .relinquish c | .ownerUpdateState c _ => c = s_att
  | .withdraw _ | .donateDust _ | .resolve | .enterExecTx | .resumeExecTx => True

def modGovEco (attacker : Pubkey) : DeFiEcosystem ModGovState ModGovAction := {
  sys := modGovSys, isPermissionless := modGovIsPerm attacker
  netValue := fun u s =>
    (if u = s.attacker then s.attackerBal else if u = s.trackedUser then s.userBal else 0) +
    (if s.receipt.active && s.receipt.holder = u then s.receipt.amount else 0)
  vaultBal := fun s v => if v = s.vaultKey then s.receipt.vaultBal else s.treasuryBal
  vaultLiabilities := fun s v => if v = s.vaultKey then s.receipt.amount else 0
  maturedClaim := fun u v s =>
    if v = s.vaultKey && s.receipt.active && s.receipt.holder = u &&
       (u = s.trackedUser || u = s.attacker) && s.receipt.numActiveVotes = 0
    then s.receipt.amount else 0
  receivedValue := fun u s s' =>
    if u = s.trackedUser then s'.userBal - s.userBal
    else if u = s.attacker then s'.attackerBal - s.attackerBal else 0
}

/-! ### 5. Law II (`GlobalVaultSolvency`) — PROVED -/

theorem modGovStep_preserves_inv (s : ModGovState) (a : ModGovAction) (s' : ModGovState)
    (hInv : ModGovInv s) (hStep : modGovStep s a = .ok s') : ModGovInv s' := by
  rcases hInv with ⟨hAct, hInact, hNeq⟩
  cases a with
  | deposit c amt =>
    dsimp [modGovStep] at hStep; unfold stepDeposit at hStep
    split at hStep; · cases hStep
    split at hStep
    · split at hStep; · cases hStep
      injection hStep with hEq; subst hEq; exact ⟨fun _ => Nat.le_refl _, (fun h => by cases h), hNeq⟩
    · split at hStep
      · split at hStep; · cases hStep
        injection hStep with hEq; subst hEq; exact ⟨fun _ => Nat.le_refl _, (fun h => by cases h), hNeq⟩
      · cases hStep
  | vote c =>
    dsimp [modGovStep] at hStep; unfold stepVote at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    cases hst : s.proposal.state <;> simp [hst] at hStep; subst hStep; exact ⟨hAct, hInact, hNeq⟩
  | relinquish c =>
    dsimp [modGovStep] at hStep; unfold stepRelinquish at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    cases hst : s.proposal.state <;> simp [hst] at hStep; subst hStep; exact ⟨hAct, hInact, hNeq⟩
  | withdraw c =>
    dsimp [modGovStep] at hStep; unfold stepWithdraw at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep
    · injection hStep with hEq; subst hEq; exact ⟨(fun h => by cases h), fun _ => ⟨rfl, rfl⟩, hNeq⟩
    · split at hStep
      · injection hStep with hEq; subst hEq; exact ⟨(fun h => by cases h), fun _ => ⟨rfl, rfl⟩, hNeq⟩
      · cases hStep
  | donateDust d =>
    dsimp [modGovStep] at hStep; unfold stepDonateDust at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    injection hStep with hEq; subst hEq; rename_i _ hNotInact _
    have hActive : s.receipt.active = true := by cases ha : s.receipt.active <;> simp_all
    refine ⟨fun _ => ?_, (fun h => by simp [hActive] at h), hNeq⟩; have := hAct hActive; dsimp only; omega
  | resolve =>
    dsimp [modGovStep] at hStep; unfold stepResolve at hStep
    cases hst : s.proposal.state <;> simp [hst] at hStep
    split at hStep; · cases hStep
    injection hStep with hEq; subst hEq; exact ⟨hAct, hInact, hNeq⟩
  | ownerUpdateState c st =>
    dsimp [modGovStep] at hStep; unfold stepOwnerUpdateState at hStep
    split at hStep; · cases hStep
    cases hst : s.proposal.state <;> simp [hst] at hStep
    · subst hStep; exact ⟨hAct, hInact, hNeq⟩
    · subst hStep; exact ⟨hAct, hInact, hNeq⟩
    · split at hStep
      · injection hStep with hEq; subst hEq; exact ⟨hAct, hInact, hNeq⟩
      · cases hStep
  | enterExecTx =>
    dsimp [modGovStep] at hStep; unfold stepEnterExecTx at hStep
    split at hStep; · cases hStep
    cases hst : s.proposal.state <;> simp [hst] at hStep
    split at hStep
    · split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      injection hStep with hEq; subst hEq; exact ⟨hAct, hInact, hNeq⟩
    · cases hStep
  | resumeExecTx =>
    dsimp [modGovStep] at hStep; unfold stepResumeExecTx at hStep
    cases hcs : s.cpiStack <;> simp [hcs] at hStep; subst hStep; exact ⟨hAct, hInact, hNeq⟩

theorem helium_mod_gov_global_vault_solvency (attacker : Pubkey) :
    GlobalVaultSolvency (modGovEco attacker) := by
  apply globalVaultSolvency_of_inv (modGovEco attacker) ModGovInv
  · intro s hInit; exact hInit.1
  · exact modGovStep_preserves_inv
  · intro s v ⟨hAct, hInact, _⟩
    dsimp [modGovEco]; split
    · cases ha : s.receipt.active
      · have ⟨h1, h2⟩ := hInact ha; omega
      · exact hAct ha
    · exact Nat.zero_le _

/-! ### 6. Law I (`NoRiskFreeExtraction`) — 3 CRITICAL COUNTEREXAMPLES PROVED -/

def pkVault : Pubkey := 1
def pkTreasury : Pubkey := 2
def pkAttacker : Pubkey := 3
def pkUser : Pubkey := 4
def pkDaoOwner : Pubkey := 5

theorem counterexample_withdraw_while_voted_violates_law1 :
    ¬ NoRiskFreeExtraction (modGovEco pkAttacker) pkAttacker := by
  intro hLaw1
  let s0 : ModGovState := ⟨pkVault, pkTreasury, pkAttacker, pkUser, ⟨pkDaoOwner, .voting 0, 0, 20⟩,
    ⟨pkAttacker, false, 0, 0, 0⟩, ⟨0, 0, 50, 100, false⟩, 100, 10, 0, 10, []⟩
  let s1 := { s0 with attackerBal := 0, receipt := ⟨pkAttacker, true, 10, 0, 10⟩ }
  let s2 := { s1 with receipt := { s1.receipt with numActiveVotes := 1 }, proposal := { s1.proposal with choice0Weight := 10 } }
  let s3 := { s2 with attackerBal := 10, receipt := { s2.receipt with active := false, amount := 0, numActiveVotes := 0, vaultBal := 0 } }
  let s4 := { s3 with attackerBal := 0, receipt := ⟨pkAttacker, true, 10, 0, 10⟩ }
  let s5 := { s4 with receipt := { s4.receipt with numActiveVotes := 1 }, proposal := { s4.proposal with choice0Weight := 20 } }
  let s6 := { s5 with attackerBal := 10, receipt := { s5.receipt with active := false, amount := 0, numActiveVotes := 0, vaultBal := 0 } }
  let s7 := { s6 with proposal := { s6.proposal with state := .resolved 0 10 } }
  let s8 := { s7 with treasuryBal := 0, attackerBal := 110, cpiStack := [⟨s7.choiceTx⟩] }
  have hReach0 : Reachable (modGovEco pkAttacker).sys s0 := Reachable.init ⟨⟨(fun h => by cases h), fun _ => ⟨rfl, rfl⟩, by decide⟩, rfl⟩
  have hPerm : ReachablePermissionless (modGovEco pkAttacker) s0 s8 :=
    .step (s := s7) (s' := s8) (a := .enterExecTx) (.step (s := s6) (s' := s7) (a := .resolve)
      (.step (s := s5) (s' := s6) (a := .withdraw pkAttacker) (.step (s := s4) (s' := s5) (a := .vote pkAttacker)
        (.step (s := s3) (s' := s4) (a := .deposit pkAttacker 10) (.step (s := s2) (s' := s3) (a := .withdraw pkAttacker)
          (.step (s := s1) (s' := s2) (a := .vote pkAttacker)
            (.step (s := s0) (s' := s1) (a := .deposit pkAttacker 10) .refl rfl rfl)
            rfl rfl) trivial rfl) rfl rfl) rfl rfl) trivial rfl) trivial rfl) trivial rfl
  have hLe := hLaw1 s0 s8 hReach0 hPerm; simp [modGovEco, s0, s1, s2, s3, s4, s5, s6, s7, s8] at hLe

theorem counterexample_owner_draft_to_resolved_violates_law1 :
    ¬ NoRiskFreeExtraction (modGovEco pkAttacker) pkAttacker := by
  intro hLaw1
  let s0 : ModGovState := ⟨pkVault, pkTreasury, pkAttacker, pkUser, ⟨pkAttacker, .voting 0, 0, 100⟩,
    ⟨pkAttacker, false, 0, 0, 0⟩, ⟨0, 0, 50, 100, false⟩, 100, 0, 0, 10, []⟩
  let s1 := { s0 with proposal := { s0.proposal with state := .cancelled } }
  let s2 := { s1 with proposal := { s1.proposal with state := .resolved 0 10 } }
  let s3 := { s2 with treasuryBal := 0, attackerBal := 100, cpiStack := [⟨s2.choiceTx⟩] }
  have hReach0 : Reachable (modGovEco pkAttacker).sys s0 := Reachable.init ⟨⟨(fun h => by cases h), fun _ => ⟨rfl, rfl⟩, by decide⟩, rfl⟩
  have hPerm : ReachablePermissionless (modGovEco pkAttacker) s0 s3 :=
    .step (s := s2) (s' := s3) (a := .enterExecTx) (.step (s := s1) (s' := s2) (a := .ownerUpdateState pkAttacker (.resolved 0 10))
      (.step (s := s0) (s' := s1) (a := .ownerUpdateState pkAttacker .cancelled) .refl rfl rfl) rfl rfl) trivial rfl
  have hLe := hLaw1 s0 s3 hReach0 hPerm; simp [modGovEco, s0, s1, s2, s3] at hLe

theorem counterexample_exec_tx_reentrancy_violates_law1 :
    ¬ NoRiskFreeExtraction (modGovEco pkAttacker) pkAttacker := by
  intro hLaw1
  let tx : ChoiceTx := ⟨0, 0, 50, 50, false⟩
  let s0 : ModGovState := ⟨pkVault, pkTreasury, pkAttacker, pkUser, ⟨pkDaoOwner, .resolved 0 0, 100, 50⟩,
    ⟨pkAttacker, false, 0, 0, 0⟩, tx, 100, 0, 0, 10, []⟩
  let s1 := { s0 with treasuryBal := 50, attackerBal := 50, cpiStack := [⟨tx⟩] }
  let s2 := { s1 with treasuryBal := 0, attackerBal := 100, cpiStack := [⟨tx⟩, ⟨tx⟩] }
  have hReach0 : Reachable (modGovEco pkAttacker).sys s0 := Reachable.init ⟨⟨(fun h => by cases h), fun _ => ⟨rfl, rfl⟩, by decide⟩, rfl⟩
  have hPerm : ReachablePermissionless (modGovEco pkAttacker) s0 s2 :=
    .step (s := s1) (s' := s2) (a := .enterExecTx) (.step (s := s0) (s' := s1) (a := .enterExecTx) .refl trivial rfl) trivial rfl
  have hLe := hLaw1 s0 s2 hReach0 hPerm; simp [modGovEco, s0, s1, s2] at hLe

/-! ### 7. Law III (`VaultLiveness`) — COUNTEREXAMPLE & CLEAN-VAULT PROOF -/

theorem counterexample_dust_donation_violates_law3 :
    ¬ VaultLiveness (modGovEco pkUser) (fun _ => True) := by
  intro hLive
  let s0 : ModGovState := ⟨pkVault, pkTreasury, pkAttacker, pkUser, ⟨pkDaoOwner, .draft, 0, 100⟩,
    ⟨pkUser, true, 1000, 0, 1000⟩, ⟨0, 0, 100, 0, true⟩, 0, 1, 0, 10, []⟩
  let s1 := { s0 with attackerBal := 0, receipt := { s0.receipt with vaultBal := 1001 } }
  have hR0 : Reachable (modGovEco pkUser).sys s0 := Reachable.init ⟨⟨fun _ => Nat.le_refl _, (fun h => by cases h), by decide⟩, rfl⟩
  have hR1 : Reachable (modGovEco pkUser).sys s1 := Reachable.step hR0 (a := .donateDust 1) rfl
  have hPos : (modGovEco pkUser).maturedClaim pkUser pkVault s1 > 0 := by decide
  obtain ⟨a, s', _, hOk, hRec⟩ := hLive s1 pkUser pkVault hR1 trivial hPos
  cases a with
  | deposit _ _ => dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepDeposit at hOk; simp [s1, s0] at hOk
  | vote _ => dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepVote at hOk; simp [s1, s0] at hOk; split at hOk <;> cases hOk
  | relinquish _ => dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepRelinquish at hOk; simp [s1, s0] at hOk; split at hOk <;> cases hOk
  | withdraw _ => dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepWithdraw at hOk; simp [s1, s0] at hOk; split at hOk <;> simp at hOk
  | donateDust _ =>
    dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepDonateDust at hOk
    simp [s1, s0] at hOk; split at hOk; · cases hOk
    split at hOk; · cases hOk
    omega
  | resolve => dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepResolve at hOk; simp [s1, s0] at hOk
  | ownerUpdateState _ _ =>
    dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepOwnerUpdateState at hOk
    simp [s1, s0] at hOk; split at hOk
    · injection hOk with hEq; subst hEq; dsimp [modGovEco, s1, s0] at hRec; omega
    · cases hOk
  | enterExecTx => dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepEnterExecTx at hOk; simp [s1, s0] at hOk
  | resumeExecTx => dsimp [modGovEco, modGovSys, modGovStep] at hOk; unfold stepResumeExecTx at hOk; simp [s1, s0] at hOk

def CleanVault (s : ModGovState) : Prop := s.receipt.vaultBal = s.receipt.amount

theorem helium_mod_gov_vault_liveness_clean_vault (attacker : Pubkey) :
    VaultLiveness (modGovEco attacker) CleanVault := by
  apply vaultLiveness_of_inv (modGovEco attacker) ModGovInv CleanVault
  · intro s hInit; exact hInit.1
  · exact modGovStep_preserves_inv
  · intro s u v ⟨_, _, hNeq⟩ hClean hPos
    dsimp [modGovEco] at hPos; split at hPos
    · rename_i hCond
      have hCond' := hCond; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hCond'
      rcases hCond' with ⟨⟨⟨⟨_, hAct⟩, hHold⟩, hWho⟩, _⟩
      have hBalLt : ¬ s.receipt.vaultBal < s.receipt.amount := by unfold CleanVault at hClean; omega
      have hDiffZero : s.receipt.vaultBal - s.receipt.amount = 0 := by unfold CleanVault at hClean; omega
      rcases hWho with hU | hU
      · subst hU; have hNotAtt : s.trackedUser ≠ s.attacker := Ne.symm hNeq
        refine ⟨.withdraw s.trackedUser,
          { s with userBal := s.userBal + s.receipt.amount, receipt := { s.receipt with active := false, amount := 0, numActiveVotes := 0, vaultBal := 0 } },
          trivial, ?_, ?_⟩
        · dsimp [modGovEco, modGovSys, modGovStep]; unfold stepWithdraw; simp [hAct, hHold, hBalLt, hDiffZero, hNotAtt]
        · dsimp [modGovEco]; simp; split <;> omega
      · subst hU
        refine ⟨.withdraw s.attacker,
          { s with attackerBal := s.attackerBal + s.receipt.amount, receipt := { s.receipt with active := false, amount := 0, numActiveVotes := 0, vaultBal := 0 } },
          trivial, ?_, ?_⟩
        · dsimp [modGovEco, modGovSys, modGovStep]; unfold stepWithdraw; simp [hAct, hHold, hBalLt, hDiffZero]
        · dsimp [modGovEco]; simp [hNeq]; split <;> omega
    · omega

end Solana.Protocols.HeliumModGov
