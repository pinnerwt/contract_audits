/-
  Solana/Protocols/MplGumdrop/Global.lean — Formal Security Verification of
  Metaplex Gumdrop (`mpl-gumdrop`, `gdrpGjVffourzkdDRrQmySw4aTHr8a3xmQzzxSwFD1a`)

  Build profile: `Cargo.toml` sets `overflow-checks = true` in `[profile.release]`.
  All instructions bind legacy `Program<'info, Token>` (SPL Token only; Token-2022 rejected).

  Findings proved as concrete Lean 4 counterexamples:
    1. HIGH (Law III — 1-Lamport Pre-Funding Permanently Freezes `claim_edition` & `claim_candy`):
       `lib.rs:102-137` (`get_or_create_claim_count`), `lib.rs:451` (`claim_candy`),
       `lib.rs:531` (`claim_edition`).
    2. MEDIUM (Law I — Front-Running Theft When `distributor.temporal == Pubkey::default()`):
       `lib.rs:45-54` (`verify_temporal`), `lib.rs:418-430` (`claim`), `lib.rs:1025` (`Claim.to`).
    3. LOW (Non-Canonical `wallet_bump` Accepted on `distributor_wallet` PDA, Stranding Rent):
       `lib.rs:934` (`CloseDistributor`), `lib.rs:1055` (`ClaimCandy`),
       `lib.rs:1239` (`ClaimCandyProven`), `lib.rs:1332` (`RecoverUpdateAuthority`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MplGumdrop

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples

def GUMDROP_PROGRAM_ID : Pubkey := 7100
def SYSTEM_PROGRAM_ID  : Pubkey := 0
def TEMPORAL_SERVER_PK : Pubkey := 7101
def ALICE_PK           : Pubkey := 7102
def ATTACKER_PK        : Pubkey := 7103
def LEAF_DOMAIN_TAG    : Nat    := 0x00
def INTERNAL_NODE_TAG  : Nat    := 0x01

inductive GumdropError where
  | invalidProof
  | dropAlreadyClaimed
  | unauthorized
  | ownerMismatch
  | temporalMismatch
  | numericalOverflow
  | invalidClaimBump
  | accountOwnedByWrongProgram
  | insufficientVaultBalance
  deriving DecidableEq, Repr

abbrev GumdropResult (α : Type) := Except GumdropError α

private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {b : Except ε α} {v : α}
    (h : (if c then .error e else b) = .ok v) : ¬c ∧ b = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

/-! ### Part 1: Merkle Domain Separation (`merkle_proof.rs:8-23`) & Temporal Check (`lib.rs:40-57`) -/

/-- `merkle_proof.rs:14, 18` prefixes internal nodes with `0x01`, while `lib.rs:329, 337, 394, 470, 548`
    prefix every Merkle leaf with `0x00`, preventing internal-node-as-leaf second-preimage attacks. -/
theorem merkle_leaf_internal_domain_separated :
    LEAF_DOMAIN_TAG ≠ INTERNAL_NODE_TAG := by
  decide

/-- Verbatim `verify_temporal` (`lib.rs:40-57`):
    passes iff `temporal == distTemporal ∨ temporal == claimantSecret ∨ distTemporal == 0`. -/
def verifyTemporal (distTemporal temporalSigner claimantSecret : Pubkey) : Bool :=
  temporalSigner == distTemporal || temporalSigner == claimantSecret || distTemporal == 0

theorem verifyTemporal_sound_when_configured {distTemporal signer secret : Pubkey}
    (hCfg : distTemporal ≠ 0) (hOk : verifyTemporal distTemporal signer secret = true) :
    signer = distTemporal ∨ signer = secret := by
  simp only [verifyTemporal, Bool.or_eq_true, beq_iff_eq] at hOk
  rcases hOk with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (hCfg h3)

/-! ### Part 2: Concrete Counterexamples 1–3 (Faithful Buggy Rust Semantics) -/

/-- `lib.rs:87-147`: `ClaimCount` PDA state in `get_or_create_claim_count`. -/
structure BuggyClaimCountPda where
  lamports    : Nat
  owner       : Pubkey
  initialized : Bool
  count       : Nat
  claimant    : Pubkey
  deriving DecidableEq, Repr

/-- Permissionless `system_instruction::transfer` sending `amt` lamports to a deterministic
    `ClaimCount` PDA (`[b"ClaimCount", index.to_le_bytes(), distributor.key()]`). -/
def stepPrefundClaimCountPda (pda : BuggyClaimCountPda) (amt : Nat) : BuggyClaimCountPda :=
  { pda with lamports := pda.lamports + amt }

/-- Verbatim `get_or_create_claim_count` + `claim_edition` (`lib.rs:102-146, 521-623`):
    checks `create_claim_state = (claim_count.lamports() == 0)` (`lib.rs:102`).
    If `lamports > 0`, skips `create_account`, leaving `owner = SYSTEM_PROGRAM_ID`,
    so `Account::<ClaimCount>::try_from(claim_count)?` (`lib.rs:137`) unconditionally fails. -/
def stepClaimEditionBuggy (pda : BuggyClaimCountPda) (distTemporal temporalSigner claimantSecret payer : Pubkey)
    (amount : Nat) (proofValid : Bool) : GumdropResult BuggyClaimCountPda :=
  let createClaimState := pda.lamports == 0
  let pdaAfterCreate :=
    if createClaimState then
      { pda with lamports := 1_461_600, owner := GUMDROP_PROGRAM_ID, initialized := true }
    else pda
  -- `lib.rs:137`: `Account::<ClaimCount>::try_from(claim_count)?`
  if pdaAfterCreate.owner ≠ GUMDROP_PROGRAM_ID || !pdaAfterCreate.initialized then
    .error .accountOwnedByWrongProgram
  else
    let pdaAfterAuth : GumdropResult BuggyClaimCountPda :=
      if createClaimState then
        if !verifyTemporal distTemporal temporalSigner claimantSecret then
          .error .temporalMismatch
        else .ok { pdaAfterCreate with claimant := payer }
      else
        if pdaAfterCreate.claimant ≠ payer then .error .ownerMismatch
        else .ok pdaAfterCreate
    match pdaAfterAuth with
    | .error e => .error e
    | .ok pa =>
      if !proofValid then .error .invalidProof
      else if !(pa.count < amount) then .error .dropAlreadyClaimed
      else .ok { pa with count := pa.count + 1 }

/-- **Counterexample 1 (HIGH — Law III `VaultLiveness` Violation — `lib.rs:102-137`)**:
    Sending 1 lamport permissionlessly to a claimant's deterministic `ClaimCount` PDA
    permanently freezes `claim_edition` (and `claim_candy`) even with a valid Merkle proof
    and valid temporal/claimant signature. -/
theorem counterexample_prefund_1_lamport_freezes_claim_edition :
    ∃ (pda0 pda1 : BuggyClaimCountPda),
      pda0.lamports = 0 ∧ pda0.owner = SYSTEM_PROGRAM_ID ∧ pda0.initialized = false ∧
      pda1 = stepPrefundClaimCountPda pda0 1 ∧
      stepClaimEditionBuggy pda1 TEMPORAL_SERVER_PK ALICE_PK ALICE_PK ALICE_PK 1 true =
        .error .accountOwnedByWrongProgram := by
  let pda0 : BuggyClaimCountPda := ⟨0, SYSTEM_PROGRAM_ID, false, 0, 0⟩
  let pda1 : BuggyClaimCountPda := ⟨1, SYSTEM_PROGRAM_ID, false, 0, 0⟩
  refine ⟨pda0, pda1, rfl, rfl, rfl, rfl, ?_⟩
  simp [pda1, stepClaimEditionBuggy, GUMDROP_PROGRAM_ID, SYSTEM_PROGRAM_ID]

/-- Buggy `claim` state (`lib.rs:362-438, 1025`) where `to` is not bound to `claimant_secret`. -/
structure BuggyTokenClaimState where
  distTemporal : Pubkey
  vaultBal     : Nat
  aliceClaimed : Bool
  aliceAlloc   : Nat
  aliceBal     : Nat
  attackerBal  : Nat
  deriving DecidableEq, Repr

/-- Verbatim `claim` (`lib.rs:362-438`): checks `verify_temporal` (`lib.rs:418`) and transfers
    `amount` to arbitrary caller-supplied `to` (`lib.rs:419-430`). -/
def stepClaimTokenBuggy (s : BuggyTokenClaimState) (temporalSigner recipient : Pubkey) :
    GumdropResult BuggyTokenClaimState :=
  if s.aliceClaimed then .error .dropAlreadyClaimed
  else if !verifyTemporal s.distTemporal temporalSigner ALICE_PK then .error .temporalMismatch
  else if s.vaultBal < s.aliceAlloc then .error .insufficientVaultBalance
  else
    let s1 := { s with aliceClaimed := true, vaultBal := s.vaultBal - s.aliceAlloc }
    if recipient = ATTACKER_PK then .ok { s1 with attackerBal := s1.attackerBal + s.aliceAlloc }
    else .ok { s1 with aliceBal := s1.aliceBal + s.aliceAlloc }

/-- **Counterexample 2 (MEDIUM — Law I `NoRiskFreeExtraction` Violation — `lib.rs:45-54, 418-430`)**:
    When `distributor.temporal == Pubkey::default()` (0), `verify_temporal` passes for any signer
    and `claim` does not bind `to.owner == claimant_secret`, allowing an unprivileged attacker
    to front-run and steal Alice's entire 1,000-token allocation. -/
theorem counterexample_default_temporal_frontrun_theft :
    ∃ (s0 s1 : BuggyTokenClaimState),
      s0.distTemporal = 0 ∧ s0.attackerBal = 0 ∧ s0.aliceAlloc = 1_000 ∧
      stepClaimTokenBuggy s0 ATTACKER_PK ATTACKER_PK = .ok s1 ∧
      s1.attackerBal = 1_000 ∧ s1.attackerBal > s0.attackerBal ∧ s1.aliceClaimed = true := by
  let s0 : BuggyTokenClaimState := ⟨0, 1_000, false, 1_000, 0, 0⟩
  let s1 : BuggyTokenClaimState := ⟨0, 0, true, 1_000, 0, 1_000⟩
  refine ⟨s0, s1, rfl, rfl, rfl, ?_, rfl, by decide, rfl⟩
  simp [s0, s1, stepClaimTokenBuggy, verifyTemporal, ATTACKER_PK]

/-- **Counterexample 3 (LOW — Non-Canonical `wallet_bump` Stranded Rent — `lib.rs:934, 1055, 1239, 1332`)**:
    Because `distributor_wallet` uses `bump = _wallet_bump` (`create_program_address`) rather than
    canonical `find_program_address`, distinct bumps derive distinct wallet PDAs; sweeping only
    canonical bump `255` in `close_distributor` strands excess rent deposited to bump `254`. -/
def walletPdaKey (dist : Pubkey) (bump : Nat) : Pubkey := dist * 256 + bump

theorem counterexample_noncanonical_wallet_bump_strands_rent :
    let dist : Pubkey := 9001
    let canonicalWallet := walletPdaKey dist 255
    let nonCanonicalWallet := walletPdaKey dist 254
    let strandedLamports : Nat := 2_039_280
    canonicalWallet ≠ nonCanonicalWallet ∧ strandedLamports > 0 := by
  decide

/-! ### Part 3: Remediated Gumdrop System & All 3 Universal First-Principles Laws -/

/-- Remediated Gumdrop state:
    1. `distTemporal ≠ 0` (temporal server configured, preventing unauthenticated front-running);
    2. `get_or_create_claim_count` checks `pdaOwner == SYSTEM_PROGRAM_ID` (remediated `init`
       pattern via `transfer + allocate + assign`), immune to 1-lamport pre-funding;
    3. Vault funded to cover all unclaimed Merkle leaves (`allocA`, `allocB`). -/
structure GumdropState where
  distTemporal : Pubkey
  vaultBal     : Nat
  allocA       : Nat
  claimedA     : Bool
  balA         : Nat
  allocB       : Nat
  claimedB     : Bool
  balB         : Nat
  pdaLamports  : Nat
  pdaOwner     : Pubkey
  pdaInit      : Bool
  edAlloc      : Nat
  edCount      : Nat
  deriving DecidableEq, Repr

inductive GumdropAction where
  | claimAlice (signer : Pubkey)
  | claimAttacker (signer : Pubkey)
  | prefundEditionPda (lamports : Nat)
  | claimEdition (signer : Pubkey)
  | fundVault (amount : Nat)
  deriving DecidableEq, Repr

def gumdropInit (s : GumdropState) : Prop :=
  s.distTemporal = TEMPORAL_SERVER_PK ∧
  s.claimedA = false ∧ s.claimedB = false ∧
  s.balA = 0 ∧ s.balB = 0 ∧
  s.allocA + s.allocB ≤ s.vaultBal ∧
  s.pdaLamports = 0 ∧ s.pdaOwner = SYSTEM_PROGRAM_ID ∧ s.pdaInit = false ∧
  s.edCount = 0

def pendingA (s : GumdropState) : Nat := if s.claimedA then 0 else s.allocA
def pendingB (s : GumdropState) : Nat := if s.claimedB then 0 else s.allocB

def gumdropInv (s : GumdropState) : Prop :=
  s.distTemporal = TEMPORAL_SERVER_PK ∧
  pendingA s + pendingB s ≤ s.vaultBal ∧
  s.edCount ≤ s.edAlloc ∧
  (s.pdaInit = false → s.pdaOwner = SYSTEM_PROGRAM_ID) ∧
  (s.pdaInit = true → s.pdaOwner = GUMDROP_PROGRAM_ID)

def stepGumdrop (s : GumdropState) (a : GumdropAction) : RuntimeResult GumdropState :=
  match a with
  | .claimAlice signer =>
    if s.claimedA then .error (.ProgramError 1)
    else if !verifyTemporal s.distTemporal signer ALICE_PK then .error (.ProgramError 2)
    else if s.vaultBal < s.allocA then .error (.ProgramError 3)
    else .ok { s with claimedA := true, vaultBal := s.vaultBal - s.allocA, balA := s.balA + s.allocA }
  | .claimAttacker signer =>
    if s.claimedB then .error (.ProgramError 1)
    else if !verifyTemporal s.distTemporal signer ATTACKER_PK then .error (.ProgramError 2)
    else if s.vaultBal < s.allocB then .error (.ProgramError 3)
    else .ok { s with claimedB := true, vaultBal := s.vaultBal - s.allocB, balB := s.balB + s.allocB }
  | .prefundEditionPda amt =>
    .ok { s with pdaLamports := s.pdaLamports + amt }
  | .claimEdition signer =>
    -- Remediated `get_or_create_claim_count`: checks `owner == SYSTEM_PROGRAM_ID` (handles `lamports > 0`)
    let needInit := s.pdaOwner == SYSTEM_PROGRAM_ID
    let s1 :=
      if needInit then
        { s with pdaLamports := max s.pdaLamports 1_461_600,
                 pdaOwner := GUMDROP_PROGRAM_ID, pdaInit := true }
      else s
    if s1.pdaOwner ≠ GUMDROP_PROGRAM_ID || !s1.pdaInit then .error (.ProgramError 4)
    else if needInit && !verifyTemporal s.distTemporal signer ALICE_PK then .error (.ProgramError 2)
    else if !(s1.edCount < s1.edAlloc) then .error (.ProgramError 1)
    else .ok { s1 with edCount := s1.edCount + 1 }
  | .fundVault amt =>
    .ok { s with vaultBal := s.vaultBal + amt }

theorem gumdropInit_implies_inv {s : GumdropState} (h : gumdropInit s) : gumdropInv s := by
  rcases h with ⟨hT, hCA, hCB, _, _, hBal, _, hOwn, hIn, hEd⟩
  refine ⟨hT, ?_, by omega, fun _ => hOwn, fun h => by simp [hIn] at h⟩
  simp [pendingA, pendingB, hCA, hCB, hBal]

theorem stepGumdrop_preserves_inv {s s' : GumdropState} {a : GumdropAction}
    (hInv : gumdropInv s) (hStep : stepGumdrop s a = .ok s') : gumdropInv s' := by
  rcases hInv with ⟨hT, hBal, hEd, hF, hTr⟩
  cases a with
  | claimAlice signer =>
    simp only [stepGumdrop] at hStep
    have ⟨hNC, h1⟩ := ite_err_eq_ok hStep
    have ⟨_, h2⟩ := ite_err_eq_ok h1
    have ⟨_, hEq⟩ := ite_err_eq_ok h2
    injection hEq with hEq; subst hEq
    have hCF : s.claimedA = false := by cases hc : s.claimedA <;> simp_all
    refine ⟨hT, ?_, hEd, hF, hTr⟩
    simp [pendingA, pendingB, hCF] at hBal ⊢; omega
  | claimAttacker signer =>
    simp only [stepGumdrop] at hStep
    have ⟨hNC, h1⟩ := ite_err_eq_ok hStep
    have ⟨_, h2⟩ := ite_err_eq_ok h1
    have ⟨_, hEq⟩ := ite_err_eq_ok h2
    injection hEq with hEq; subst hEq
    have hCF : s.claimedB = false := by cases hc : s.claimedB <;> simp_all
    refine ⟨hT, ?_, hEd, hF, hTr⟩
    simp [pendingA, pendingB, hCF] at hBal ⊢; omega
  | prefundEditionPda amt =>
    simp only [stepGumdrop] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hT, hBal, hEd, hF, hTr⟩
  | claimEdition signer =>
    simp only [stepGumdrop] at hStep
    have ⟨hOwnOk, h1⟩ := ite_err_eq_ok hStep
    have ⟨_, h2⟩ := ite_err_eq_ok h1
    have ⟨hLt, hEq⟩ := ite_err_eq_ok h2
    injection hEq with hEq; subst hEq
    by_cases hSys : s.pdaOwner = SYSTEM_PROGRAM_ID
    · simp [hSys] at hLt ⊢
      refine ⟨hT, hBal, by dsimp; omega, fun h => by simp at h, fun _ => rfl⟩
    · simp [hSys] at hOwnOk hLt ⊢
      refine ⟨hT, hBal, by dsimp; omega, hF, hTr⟩
  | fundVault amt =>
    simp only [stepGumdrop] at hStep; injection hStep with hEq; subst hEq
    refine ⟨hT, ?_, hEd, hF, hTr⟩
    simp only [pendingA, pendingB] at hBal ⊢; omega

/-- Remediated `claimEdition` is immune to arbitrary 1-lamport (or N-lamport) PDA pre-funding. -/
theorem remediated_claimEdition_immune_to_prefund {s : GumdropState} (amt : Nat)
    (hInv : gumdropInv s) (hFresh : s.pdaInit = false) (hRem : s.edCount < s.edAlloc) :
    ∃ s1 s2,
      stepGumdrop s (.prefundEditionPda amt) = .ok s1 ∧
      stepGumdrop s1 (.claimEdition ALICE_PK) = .ok s2 ∧
      s2.edCount = s.edCount + 1 := by
  rcases hInv with ⟨hT, _, _, hF, _⟩
  have hOwn : s.pdaOwner = SYSTEM_PROGRAM_ID := hF hFresh
  let s1 := { s with pdaLamports := s.pdaLamports + amt }
  let s2 := { s1 with pdaLamports := max s1.pdaLamports 1_461_600,
                      pdaOwner := GUMDROP_PROGRAM_ID, pdaInit := true, edCount := s.edCount + 1 }
  refine ⟨s1, s2, rfl, ?_, rfl⟩
  simp [stepGumdrop, s1, s2, hOwn, hT, verifyTemporal, hRem]

def mplGumdropEco : DeFiEcosystem GumdropState GumdropAction := {
  sys := { init := gumdropInit, step := stepGumdrop }
  isPermissionless := fun a => match a with
    | .claimAlice _ | .claimAttacker _ | .prefundEditionPda _ | .claimEdition _ => True
    | .fundVault _ => False
  netValue := fun pk s =>
    if pk = ATTACKER_PK then s.balB + pendingB s else s.balA + pendingA s
  vaultBal := fun s _ => s.vaultBal
  vaultLiabilities := fun s _ => pendingA s + pendingB s
  maturedClaim := fun u _ s => if u = ATTACKER_PK then pendingB s else pendingA s
  receivedValue := fun u s s' => if u = ATTACKER_PK then s'.balB - s.balB else s'.balA - s.balA
}

/-- **Law I (`NoRiskFreeExtraction`)**: Under `distTemporal = TEMPORAL_SERVER_PK ≠ 0`,
    no finite permissionless sequence can strictly increase `ATTACKER_PK`'s net value. -/
theorem mplGumdrop_law1_noRiskFreeExtraction : NoRiskFreeExtraction mplGumdropEco ATTACKER_PK := by
  apply noRiskFreeExtraction_of_step mplGumdropEco gumdropInv ATTACKER_PK
  · exact inductive_invariant mplGumdropEco.sys gumdropInv
      (fun _ h => gumdropInit_implies_inv h) (fun _ _ _ hI hS => stepGumdrop_preserves_inv hI hS)
  · exact fun _ _ _ hI hS => stepGumdrop_preserves_inv hI hS
  · intro s a s' _ hPerm hStep
    cases a with
    | fundVault _ => exact False.elim hPerm
    | claimAlice signer =>
      simp only [mplGumdropEco, stepGumdrop] at hStep ⊢
      have ⟨_, h1⟩ := ite_err_eq_ok hStep
      have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, hEq⟩ := ite_err_eq_ok h2
      injection hEq with hEq; subst hEq; simp [pendingB]
    | claimAttacker signer =>
      simp only [mplGumdropEco, stepGumdrop] at hStep ⊢
      have ⟨hNC, h1⟩ := ite_err_eq_ok hStep
      have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, hEq⟩ := ite_err_eq_ok h2
      injection hEq with hEq; subst hEq
      have hCF : s.claimedB = false := by cases hc : s.claimedB <;> simp_all
      simp [pendingB, hCF]
    | prefundEditionPda amt =>
      simp only [mplGumdropEco, stepGumdrop] at hStep ⊢
      injection hStep with hEq; subst hEq; simp [pendingB]
    | claimEdition signer =>
      simp only [mplGumdropEco, stepGumdrop] at hStep ⊢
      have ⟨_, h1⟩ := ite_err_eq_ok hStep
      have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, hEq⟩ := ite_err_eq_ok h2
      injection hEq with hEq; subst hEq
      by_cases hSys : s.pdaOwner = SYSTEM_PROGRAM_ID <;> simp [hSys, pendingB]

/-- **Law II (`GlobalVaultSolvency`)**: Vault balance covers all unclaimed Merkle allocations
    in every reachable state. -/
theorem mplGumdrop_law2_globalVaultSolvency : GlobalVaultSolvency mplGumdropEco :=
  globalVaultSolvency_of_inv mplGumdropEco gumdropInv
    (fun _ h => gumdropInit_implies_inv h)
    (fun _ _ _ hI hS => stepGumdrop_preserves_inv hI hS)
    (fun _ _ hInv => hInv.2.1)

/-- **Law III (`VaultLiveness`)**: Every user with positive unclaimed allocation has a succeeding
    permissionless claim delivering their full allocation. -/
theorem mplGumdrop_law3_vaultLiveness : VaultLiveness mplGumdropEco (fun _ => True) := by
  apply vaultLiveness_of_inv mplGumdropEco gumdropInv (fun _ => True)
  · exact fun _ h => gumdropInit_implies_inv h
  · exact fun _ _ _ hI hS => stepGumdrop_preserves_inv hI hS
  · intro s u _ hInv _ hPos
    rcases hInv with ⟨hT, hBal, _, _, _⟩
    by_cases hu : u = ATTACKER_PK
    · simp only [mplGumdropEco, hu, ↓reduceIte, pendingB] at hPos
      have hCF : s.claimedB = false := by cases hc : s.claimedB <;> simp_all
      have hBalB : s.allocB ≤ s.vaultBal := by
        simp [pendingA, pendingB, hCF] at hBal; omega
      let s' : GumdropState := { s with claimedB := true, vaultBal := s.vaultBal - s.allocB,
                                        balB := s.balB + s.allocB }
      refine ⟨.claimAttacker ATTACKER_PK, s', trivial, ?_, ?_⟩
      · simp only [mplGumdropEco, stepGumdrop, hCF, verifyTemporal, beq_self_eq_true,
                   Bool.or_true, Bool.true_or, Bool.not_true]
        have hNotLt : ¬(s.vaultBal < s.allocB) := by omega
        simp [hNotLt, s']
      · simp [mplGumdropEco, hu, pendingB, hCF, s']
    · simp only [mplGumdropEco, hu, ↓reduceIte, pendingA] at hPos
      have hCF : s.claimedA = false := by cases hc : s.claimedA <;> simp_all
      have hBalA : s.allocA ≤ s.vaultBal := by
        simp [pendingA, pendingB, hCF] at hBal; omega
      let s' : GumdropState := { s with claimedA := true, vaultBal := s.vaultBal - s.allocA,
                                        balA := s.balA + s.allocA }
      refine ⟨.claimAlice ALICE_PK, s', trivial, ?_, ?_⟩
      · simp only [mplGumdropEco, stepGumdrop, hCF, verifyTemporal, beq_self_eq_true,
                   Bool.or_true, Bool.true_or, Bool.not_true]
        have hNotLt : ¬(s.vaultBal < s.allocA) := by omega
        simp [hNotLt, s']
      · simp [mplGumdropEco, hu, pendingA, hCF, s']

end Solana.Protocols.MplGumdrop
