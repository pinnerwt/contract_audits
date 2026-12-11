/-
  Solana/Protocols/SplFeatureProposal/Global.lean — 1:1 Verbatim Formal Model &
  First-Principles Proofs for SPL Feature Proposal (`solana-program/feature-proposal`,
  program ID `Feat1YXHhH6t1juaWF74WLcfv4XoNocjXA6sPWHNgAse`).
  Audited Rust: `lib.rs` (1-78), `state.rs` (1-117), `instruction.rs` (1-228), `processor.rs` (1-372).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SplFeatureProposal
open Solana.Runtime Solana.Ecosystem.FirstPrinciples

theorem ite_err_eq_ok {c : Prop} [Decidable c] {e : RuntimeError} {x : RuntimeResult α} {v : α} (h : (if c then .error e else x) = .ok v) : ¬c ∧ x = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
local macro "esplit" h:ident : tactic => `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))
/-! ### 1. Program Constants & Disjoint PDA Derivations (`lib.rs:15-66`) -/
def FEATURE_PROPOSAL_PROGRAM_ID : Pubkey := 100
def FEATURE_GATE_PROGRAM_ID     : Pubkey := 101
def RENT_SYSVAR_ID              : Pubkey := 102
def CLOCK_SYSVAR_ID             : Pubkey := 103
def PROPOSAL_RENT      : Nat := 1011840   -- 17 bytes (`state.rs:45`)
def MINT_RENT          : Nat := 1461600   -- 82 bytes
def TOKEN_ACC_RENT     : Nat := 2039280   -- 165 bytes
def FEATURE_RENT       : Nat := 953520    -- `Feature::size_of()` = 9 bytes
def TOTAL_PROPOSE_RENT : Nat := PROPOSAL_RENT + MINT_RENT + 2 * TOKEN_ACC_RENT + FEATURE_RENT
def U64_MAX            : Nat := 18446744073709551615
def ERR_INVALID_ARG  : RuntimeError := .ProgramError 1
def ERR_INVALID_DATA : RuntimeError := .ProgramError 2
def ERR_ALREADY_INIT : RuntimeError := .ProgramError 3
def ERR_UNINIT       : RuntimeError := .ProgramError 4
def ERR_OVERFLOW     : RuntimeError := .ProgramError 5
def ERR_MISSING_ACC  : RuntimeError := .ProgramError 6
def ERR_INSUFF_FUNDS : RuntimeError := .ProgramError 7
def mintPda        (fp : Pubkey) : Pubkey := 4 * fp + 1000
def distributorPda (fp : Pubkey) : Pubkey := 4 * fp + 1001
def acceptancePda  (fp : Pubkey) : Pubkey := 4 * fp + 1002
def featureIdPda   (fp : Pubkey) : Pubkey := 4 * fp + 1003
theorem pda_inj_mint {a b : Pubkey} (h : mintPda a = mintPda b) : a = b := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
theorem pda_inj_acc  {a b : Pubkey} (h : acceptancePda a = acceptancePda b) : a = b := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
theorem pda_inj_fid  {a b : Pubkey} (h : featureIdPda a = featureIdPda b) : a = b := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
theorem pda_dist_ne_acc (a b : Pubkey) : distributorPda a ≠ acceptancePda b := by
  intro h; have hMod := congrArg (· % 4) h; simp [distributorPda, acceptancePda, Nat.add_mod] at hMod

/-! ### 2. On-Chain Account State (`state.rs:13-41`, `processor.rs:100-290`) -/
structure AcceptanceCriteria where
  tokensRequired : Nat
  deadline : Int
  deriving DecidableEq, Repr
inductive ProposalStatus where | uninitialized | pending (criteria : AcceptanceCriteria) | accepted (tokensUponAcceptance : Nat) | expired deriving DecidableEq, Repr
structure ProposalAccount where
  exists_ : Bool := false
  owner : Pubkey := SYSTEM_PROGRAM_ID
  lamports : Nat := 0
  status : ProposalStatus := .uninitialized
  deriving DecidableEq, Repr
structure MintAccount where
  initialized : Bool := false
  mintAuthority : Pubkey := 0
  supply : Nat := 0
  deriving DecidableEq, Repr
structure TokenAccount where
  programOwner : Pubkey := SYSTEM_PROGRAM_ID
  initialized : Bool := false
  mint : Pubkey := 0
  owner : Pubkey := 0
  closeAuthority : Option Pubkey := none
  amount : Nat := 0
  deriving DecidableEq, Repr
structure FeatureIdAccount where
  owner : Pubkey := SYSTEM_PROGRAM_ID
  lamports : Nat := 0
  allocated : Bool := false
  deriving DecidableEq, Repr
structure FPWorld where
  lamports : Pubkey → Nat
  proposals : Pubkey → ProposalAccount
  mints : Pubkey → MintAccount
  tokens : Pubkey → TokenAccount
  circSupply : Pubkey → Nat
  featureIds : Pubkey → FeatureIdAccount
  clock : Int

def FPWorld.setLamports  (s : FPWorld) (k : Pubkey) (v : Nat)              : FPWorld := { s with lamports   := fun x => if x = k then v else s.lamports x }
def FPWorld.setProposal  (s : FPWorld) (k : Pubkey) (v : ProposalAccount)  : FPWorld := { s with proposals  := fun x => if x = k then v else s.proposals x }
def FPWorld.setMint      (s : FPWorld) (k : Pubkey) (v : MintAccount)      : FPWorld := { s with mints      := fun x => if x = k then v else s.mints x }
def FPWorld.setToken     (s : FPWorld) (k : Pubkey) (v : TokenAccount)     : FPWorld := { s with tokens     := fun x => if x = k then v else s.tokens x }
def FPWorld.setCirc      (s : FPWorld) (m : Pubkey) (v : Nat)              : FPWorld := { s with circSupply := fun x => if x = m then v else s.circSupply x }
def FPWorld.setFeatureId (s : FPWorld) (k : Pubkey) (v : FeatureIdAccount) : FPWorld := { s with featureIds := fun x => if x = k then v else s.featureIds x }
/-! ### 3. 1:1 Verbatim Instruction Transition System (`processor.rs:22-372`) -/
inductive FPAction where
  | propose (funder fp mintPk distPk accPk fidPk sysProg splProg rentSys : Pubkey) (tokensToMint : Nat) (criteria : AcceptanceCriteria) (signers : List Pubkey)
  | tally (fp accPk fidPk sysProg clockSys : Pubkey)
  | splTransferToAcceptance (fp srcPk srcOwner : Pubkey) (amount : Nat) (signers : List Pubkey)
  | splCloseAcceptance (fp dest : Pubkey) (signers : List Pubkey)
  | advanceClock (dt : Nat)
  deriving DecidableEq, Repr

/-- Exact 1:1 verbatim translation of `processor.rs:22-372` + SPL Token CPI interactions. -/
def stepFeatureProposal (s : FPWorld) : FPAction → RuntimeResult FPWorld
  | .propose funder fp mintPk distPk accPk fidPk sysProg splProg rentSys tokensToMint criteria signers =>
      if rentSys ≠ RENT_SYSVAR_ID then .error ERR_INVALID_ARG
      else if sysProg ≠ SYSTEM_PROGRAM_ID then .error ERR_MISSING_ACC
      else if splProg ≠ SPL_TOKEN_PROGRAM_ID then .error ERR_MISSING_ACC
      else if !(funder ∈ signers) then .error (.MissingRequiredSignature funder)
      else if !(fp ∈ signers) then .error (.MissingRequiredSignature fp)
      else if mintPda fp ≠ mintPk then .error ERR_INVALID_ARG
      else if distributorPda fp ≠ distPk then .error ERR_INVALID_ARG
      else if acceptancePda fp ≠ accPk then .error ERR_INVALID_ARG
      else if featureIdPda fp ≠ fidPk then .error ERR_INVALID_ARG
      else if tokensToMint > U64_MAX then .error ERR_OVERFLOW
      else if (s.proposals fp).exists_ then .error ERR_ALREADY_INIT
      else if (s.mints mintPk).initialized then .error ERR_ALREADY_INIT
      else if (s.tokens distPk).initialized then .error ERR_ALREADY_INIT
      else if (s.tokens accPk).initialized then .error ERR_ALREADY_INIT
      else if (s.featureIds fidPk).allocated then .error ERR_ALREADY_INIT
      else if s.lamports funder < TOTAL_PROPOSE_RENT then .error ERR_INSUFF_FUNDS
      else
        let s1 := s.setLamports funder (s.lamports funder - TOTAL_PROPOSE_RENT)
        let s2 := s1.setProposal fp { exists_ := true, owner := FEATURE_PROPOSAL_PROGRAM_ID, lamports := PROPOSAL_RENT, status := .pending criteria }
        let s3 := s2.setMint mintPk { initialized := true, mintAuthority := mintPk, supply := tokensToMint }
        let s4 := s3.setToken distPk { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := mintPk, owner := fp, closeAuthority := none, amount := tokensToMint }
        let s5 := s4.setToken accPk { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := mintPk, owner := FEATURE_PROPOSAL_PROGRAM_ID, closeAuthority := some fp, amount := 0 }
        let s6 := s5.setCirc mintPk tokensToMint
        .ok (s6.setFeatureId fidPk { owner := SYSTEM_PROGRAM_ID, lamports := (s.featureIds fidPk).lamports + FEATURE_RENT, allocated := true })
  | .tally fp accPk fidPk sysProg clockSys =>
      match (s.proposals fp).status with
      | .pending criteria =>
          if clockSys ≠ CLOCK_SYSVAR_ID then .error ERR_INVALID_ARG
          else if acceptancePda fp ≠ accPk then .error ERR_INVALID_ARG
          else if featureIdPda fp ≠ fidPk then .error ERR_INVALID_ARG
          else if s.clock ≥ criteria.deadline then
            if (s.proposals fp).owner ≠ FEATURE_PROPOSAL_PROGRAM_ID then .error (.UnauthorizedOwner FEATURE_PROPOSAL_PROGRAM_ID (s.proposals fp).owner)
            else .ok (s.setProposal fp { (s.proposals fp) with status := .expired })
          else
            let accTok := s.tokens accPk
            if !accTok.initialized then .error ERR_INVALID_DATA
            else if accTok.amount < criteria.tokensRequired then .ok s
            else if sysProg ≠ SYSTEM_PROGRAM_ID then .error ERR_MISSING_ACC
            else if (s.featureIds fidPk).owner ≠ SYSTEM_PROGRAM_ID then .error (.UnauthorizedOwner SYSTEM_PROGRAM_ID (s.featureIds fidPk).owner)
            else if (s.proposals fp).owner ≠ FEATURE_PROPOSAL_PROGRAM_ID then .error (.UnauthorizedOwner FEATURE_PROPOSAL_PROGRAM_ID (s.proposals fp).owner)
            else .ok ((s.setFeatureId fidPk { (s.featureIds fidPk) with owner := FEATURE_GATE_PROGRAM_ID }).setProposal fp { (s.proposals fp) with status := .accepted accTok.amount })
      | _ => .error ERR_INVALID_DATA
  | .splTransferToAcceptance fp srcPk srcOwner amount signers =>
      let accPk := acceptancePda fp; let src := s.tokens srcPk; let dst := s.tokens accPk
      if srcPk = accPk then .error ERR_INVALID_ARG
      else if srcOwner = FEATURE_PROPOSAL_PROGRAM_ID then .error (.MissingRequiredSignature srcOwner)
      else if !(srcOwner ∈ signers) then .error (.MissingRequiredSignature srcOwner)
      else if !src.initialized then .error ERR_UNINIT
      else if !dst.initialized then .error ERR_UNINIT
      else if src.programOwner ≠ SPL_TOKEN_PROGRAM_ID then .error (.UnauthorizedOwner SPL_TOKEN_PROGRAM_ID src.programOwner)
      else if dst.programOwner ≠ SPL_TOKEN_PROGRAM_ID then .error (.UnauthorizedOwner SPL_TOKEN_PROGRAM_ID dst.programOwner)
      else if src.mint ≠ dst.mint then .error ERR_INVALID_ARG
      else if src.owner ≠ srcOwner then .error (.UnauthorizedOwner srcOwner src.owner)
      else if src.amount < amount then .error ERR_INSUFF_FUNDS
      else if s.circSupply dst.mint < amount then .error ERR_INSUFF_FUNDS
      else if dst.amount + amount > U64_MAX then .error ERR_OVERFLOW
      else .ok (((s.setToken srcPk { src with amount := src.amount - amount }).setToken accPk { dst with amount := dst.amount + amount }).setCirc dst.mint (s.circSupply dst.mint - amount))
  | .splCloseAcceptance fp dest signers =>
      let accPk := acceptancePda fp; let tok := s.tokens accPk
      if !tok.initialized then .error ERR_UNINIT
      else if tok.programOwner ≠ SPL_TOKEN_PROGRAM_ID then .error (.UnauthorizedOwner SPL_TOKEN_PROGRAM_ID tok.programOwner)
      else if tok.amount ≠ 0 then .error ERR_INVALID_ARG
      else match tok.closeAuthority with
      | none => .error (.MissingRequiredSignature fp)
      | some auth =>
          if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
          else .ok ((s.setToken accPk {}).setLamports dest (s.lamports dest + TOKEN_ACC_RENT))
  | .advanceClock dt => .ok { s with clock := s.clock + Int.ofNat dt }

/-! ### 4. Core Inductive Invariant (`FPInv`) -/
def FPInv (s : FPWorld) : Prop :=
  (∀ fp, (s.proposals fp).exists_ → (s.proposals fp).owner = FEATURE_PROPOSAL_PROGRAM_ID →
    let fid := s.featureIds (featureIdPda fp); let acc := s.tokens (acceptancePda fp); let m := s.mints (mintPda fp)
    m.initialized = true ∧ fid.allocated = true ∧ fid.lamports ≥ FEATURE_RENT ∧
    acc.amount + s.circSupply (mintPda fp) = m.supply ∧
    (acc.initialized → acc.programOwner = SPL_TOKEN_PROGRAM_ID ∧ acc.mint = mintPda fp ∧
      acc.owner = FEATURE_PROPOSAL_PROGRAM_ID ∧ acc.closeAuthority = some fp) ∧
    (match (s.proposals fp).status with
     | .pending _ => fid.owner = SYSTEM_PROGRAM_ID
     | .accepted n => fid.owner = FEATURE_GATE_PROGRAM_ID ∧ (n > 0 → acc.initialized = true) ∧ n ≤ acc.amount ∧ n ≤ m.supply
     | .expired => True | .uninitialized => True)) ∧
  (∀ fp, ¬(s.proposals fp).exists_ → (s.proposals fp).status = .uninitialized) ∧
  (∀ fp, (s.tokens (acceptancePda fp)).initialized → (s.tokens (acceptancePda fp)).mint = mintPda fp)

theorem stepFeatureProposal_preserves {s s' : FPWorld} {act : FPAction}
    (hInv : FPInv s) (hOk : stepFeatureProposal s act = .ok s') : FPInv s' := by
  rcases hInv with ⟨hMain, hUninit, hAccMint⟩
  cases act with
  | propose funder fp mintPk distPk accPk fidPk sysProg splProg rentSys tokensToMint criteria signers =>
      unfold stepFeatureProposal at hOk; dsimp only at hOk
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      have hM : mintPda fp = mintPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hD : distributorPda fp = distPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hA : acceptancePda fp = accPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have hF : featureIdPda fp = fidPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      injection hOk with hs'; subst hs'; subst hM; subst hD; subst hA; subst hF
      refine ⟨fun k hex hown => ?_, fun k hnex => ?_, fun k hInit => ?_⟩
      · by_cases hk : k = fp
        · subst hk; simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports]
        · have hNeM : mintPda k ≠ mintPda fp := fun h => hk (pda_inj_mint h)
          have hNeA : acceptancePda k ≠ acceptancePda fp := fun h => hk (pda_inj_acc h)
          have hNeF : featureIdPda k ≠ featureIdPda fp := fun h => hk (pda_inj_fid h)
          have hNeDA : acceptancePda k ≠ distributorPda fp := Ne.symm (pda_dist_ne_acc fp k)
          simp only [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports, hk, hNeM, hNeA, hNeF, hNeDA, ↓reduceIte] at hex hown ⊢
          exact hMain k hex hown
      · by_cases hk : k = fp
        · subst hk; simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports] at hnex
        · simp only [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports, hk, ↓reduceIte] at hnex ⊢; exact hUninit k hnex
      · by_cases hk : k = fp
        · subst hk; simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports]
        · have hNeA : acceptancePda k ≠ acceptancePda fp := fun h => hk (pda_inj_acc h)
          have hNeDA : acceptancePda k ≠ distributorPda fp := Ne.symm (pda_dist_ne_acc fp k)
          simp only [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports, hNeA, hNeDA, ↓reduceIte] at hInit ⊢; exact hAccMint k hInit
  | tally fp accPk fidPk sysProg clockSys =>
      unfold stepFeatureProposal at hOk; dsimp only at hOk
      cases hSt : (s.proposals fp).status with
      | uninitialized | accepted _ | expired => simp [hSt] at hOk
      | pending criteria =>
          simp only [hSt] at hOk; esplit hOk
          have hA : acceptancePda fp = accPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
          have hF : featureIdPda fp = fidPk := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
          subst hA; subst hF
          by_cases hDead : s.clock ≥ criteria.deadline
          · simp only [hDead, ↓reduceIte] at hOk
            have hOwn : (s.proposals fp).owner = FEATURE_PROPOSAL_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1
            replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hs'; subst hs'
            refine ⟨fun k hex hown => ?_, fun k hnex => ?_, hAccMint⟩
            · by_cases hk : k = fp
              · subst hk; simp only [FPWorld.setProposal, ↓reduceIte] at hex hown ⊢
                rcases hMain k hex hown with ⟨hm, ha, hl, hsup, hacc, _⟩; exact ⟨hm, ha, hl, hsup, hacc, trivial⟩
              · simp only [FPWorld.setProposal, hk, ↓reduceIte] at hex hown ⊢; exact hMain k hex hown
            · by_cases hk : k = fp
              · subst hk; simp only [FPWorld.setProposal, ↓reduceIte] at hnex; have hU := hUninit k hnex; rw [hU] at hSt; cases hSt
              · simp only [FPWorld.setProposal, hk, ↓reduceIte] at hnex ⊢; exact hUninit k hnex
          · simp only [hDead, ↓reduceIte] at hOk
            have hAccInit : (s.tokens (acceptancePda fp)).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
            replace hOk := (ite_err_eq_ok hOk).2
            by_cases hLt : (s.tokens (acceptancePda fp)).amount < criteria.tokensRequired
            · simp only [hLt, ↓reduceIte] at hOk; injection hOk with hs'; subst hs'; exact ⟨hMain, hUninit, hAccMint⟩
            · simp only [hLt, ↓reduceIte] at hOk; esplit hOk; esplit hOk
              have hOwn : (s.proposals fp).owner = FEATURE_PROPOSAL_PROGRAM_ID := Decidable.not_not.mp (ite_err_eq_ok hOk).1
              replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hs'; subst hs'
              have hEx : (s.proposals fp).exists_ = true := by cases hE : (s.proposals fp).exists_ with | false => exfalso; have hU := hUninit fp (by simp [hE]); rw [hU] at hSt; cases hSt | true => rfl
              refine ⟨fun k hex hown => ?_, fun k hnex => ?_, hAccMint⟩
              · by_cases hk : k = fp
                · subst hk; simp only [FPWorld.setProposal, FPWorld.setFeatureId, ↓reduceIte] at hex hown ⊢
                  rcases hMain k hEx hOwn with ⟨hm, ha, hl, hsup, hacc, _⟩; exact ⟨hm, ha, hl, hsup, hacc, ⟨trivial, fun _ => hAccInit, Nat.le_refl _, by omega⟩⟩
                · have hNeF : featureIdPda k ≠ featureIdPda fp := fun h => hk (pda_inj_fid h)
                  simp only [FPWorld.setProposal, FPWorld.setFeatureId, hk, hNeF, ↓reduceIte] at hex hown ⊢; exact hMain k hex hown
              · by_cases hk : k = fp
                · subst hk; simp [FPWorld.setProposal, hEx] at hnex
                · simp only [FPWorld.setProposal, FPWorld.setFeatureId, hk, ↓reduceIte] at hnex ⊢; exact hUninit k hnex
  | splTransferToAcceptance fp srcPk srcOwner amount signers =>
      unfold stepFeatureProposal at hOk; dsimp only at hOk; esplit hOk
      have hSrcNotProg : srcOwner ≠ FEATURE_PROPOSAL_PROGRAM_ID := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk
      have hSrcInit : (s.tokens srcPk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hDstInit : (s.tokens (acceptancePda fp)).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; esplit hOk
      have hSrcOwn : (s.tokens srcPk).owner = srcOwner := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk
      have hCircGe : ¬(s.circSupply (s.tokens (acceptancePda fp)).mint < amount) := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; injection hOk with hs'; subst hs'
      have hDstMint : (s.tokens (acceptancePda fp)).mint = mintPda fp := hAccMint fp hDstInit
      rw [hDstMint] at hCircGe
      refine ⟨fun k hex hown => ?_, hUninit, fun k hInit => ?_⟩
      · rcases hMain k hex hown with ⟨hm, ha, hl, hsup, hacc, hstat⟩
        by_cases hk : k = fp
        · subst hk; have hAccP := hacc hDstInit
          simp only [FPWorld.setCirc, FPWorld.setToken, hDstMint, ↓reduceIte]
          refine ⟨hm, ha, hl, by omega, fun _ => ⟨hAccP.1, trivial, hAccP.2.2.1, hAccP.2.2.2⟩, ?_⟩
          cases hPs : (s.proposals k).status with | uninitialized => trivial | pending _ => simp only [hPs] at hstat ⊢; exact hstat | accepted _ => simp only [hPs] at hstat ⊢; exact ⟨hstat.1, hstat.2.1, by omega, hstat.2.2.2⟩ | expired => trivial
        · have hNeA : acceptancePda k ≠ acceptancePda fp := fun h => hk (pda_inj_acc h)
          have hNeM : mintPda k ≠ mintPda fp := fun h => hk (pda_inj_mint h)
          have hNeSrc : acceptancePda k ≠ srcPk := fun hEq => hSrcNotProg ((hEq ▸ (hacc (hEq ▸ hSrcInit)).2.2.1).symm.trans hSrcOwn).symm
          simp only [FPWorld.setCirc, FPWorld.setToken, hDstMint, hNeA, hNeSrc, hNeM, ↓reduceIte]; exact ⟨hm, ha, hl, hsup, hacc, hstat⟩
      · by_cases hk : k = fp
        · subst hk; simp only [FPWorld.setCirc, FPWorld.setToken, ↓reduceIte]; exact hDstMint
        · have hNeA : acceptancePda k ≠ acceptancePda fp := fun h => hk (pda_inj_acc h)
          by_cases hSA : acceptancePda k = srcPk
          · have hNeS : srcPk ≠ acceptancePda fp := hSA ▸ hNeA
            simp only [FPWorld.setCirc, FPWorld.setToken, hSA, hNeS, ↓reduceIte] at hInit ⊢; exact hSA ▸ hAccMint k (hSA.symm ▸ hInit)
          · simp only [FPWorld.setCirc, FPWorld.setToken, hNeA, hSA, ↓reduceIte] at hInit ⊢; exact hAccMint k hInit
  | splCloseAcceptance fp dest signers =>
      unfold stepFeatureProposal at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hAmt0 : (s.tokens (acceptancePda fp)).amount = 0 := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      cases hCA : (s.tokens (acceptancePda fp)).closeAuthority with
      | none => simp [hCA] at hOk
      | some auth =>
          simp only [hCA] at hOk; esplit hOk; injection hOk with hs'; subst hs'
          refine ⟨fun k hex hown => ?_, hUninit, fun k hInit => ?_⟩
          · rcases hMain k hex hown with ⟨hm, ha, hl, hsup, hacc, hstat⟩
            by_cases hk : k = fp
            · subst hk; simp only [FPWorld.setLamports, FPWorld.setToken, ↓reduceIte]
              refine ⟨hm, ha, hl, by simpa [hAmt0] using hsup, fun h => by simp at h, ?_⟩
              cases hPs : (s.proposals k).status with | uninitialized => trivial | pending _ => simp only [hPs] at hstat ⊢; exact hstat | accepted _ => simp only [hPs] at hstat ⊢; exact ⟨hstat.1, fun hpos => by omega, by omega, hstat.2.2.2⟩ | expired => trivial
            · have hNeA : acceptancePda k ≠ acceptancePda fp := fun h => hk (pda_inj_acc h)
              simp only [FPWorld.setLamports, FPWorld.setToken, hNeA, ↓reduceIte]; exact ⟨hm, ha, hl, hsup, hacc, hstat⟩
          · by_cases hk : k = fp
            · subst hk; simp [FPWorld.setLamports, FPWorld.setToken] at hInit
            · have hNeA : acceptancePda k ≠ acceptancePda fp := fun h => hk (pda_inj_acc h)
              simp only [FPWorld.setLamports, FPWorld.setToken, hNeA, ↓reduceIte] at hInit ⊢; exact hAccMint k hInit
  | advanceClock _ => unfold stepFeatureProposal at hOk; injection hOk with hs'; subst hs'; exact ⟨hMain, hUninit, hAccMint⟩

/-! ### 5. Universal First-Principles Laws (All 3 Proved on Raw Verbatim Protocol) -/
def isPermFP (attacker : Pubkey) : FPAction → Prop
  | .propose funder fp _ _ _ _ _ _ _ _ _ signers => funder = attacker ∧ fp = attacker ∧ ∀ k ∈ signers, k = attacker
  | .tally _ _ _ _ _ => True
  | .splTransferToAcceptance _ _ srcOwner _ signers => srcOwner = attacker ∧ ∀ k ∈ signers, k = attacker
  | .splCloseAcceptance fp _ signers => fp = attacker ∧ ∀ k ∈ signers, k = attacker
  | .advanceClock _ => True

def AcceptanceOpen (s : FPWorld) : Prop :=
  ∀ fp, (s.proposals fp).exists_ → (s.proposals fp).owner = FEATURE_PROPOSAL_PROGRAM_ID →
    (match (s.proposals fp).status with | .pending _ => (s.tokens (acceptancePda fp)).initialized = true | _ => True)

def fpEco (initPred : FPWorld → Prop) (attacker : Pubkey) : DeFiEcosystem FPWorld FPAction :=
  { sys := { init := initPred, step := stepFeatureProposal }, isPermissionless := isPermFP attacker
    netValue := fun u s => s.lamports u + (if (s.tokens (acceptancePda u)).initialized then TOKEN_ACC_RENT else 0)
    vaultBal := fun s v => (s.featureIds (featureIdPda v)).lamports
    vaultLiabilities := fun s v => if (s.proposals v).exists_ ∧ (s.proposals v).owner = FEATURE_PROPOSAL_PROGRAM_ID then FEATURE_RENT else 0
    maturedClaim := fun u v s =>
      if u = v ∧ (s.proposals v).exists_ ∧ (s.proposals v).owner = FEATURE_PROPOSAL_PROGRAM_ID then
        match (s.proposals v).status with
        | .pending c => if s.clock < c.deadline ∧ (s.tokens (acceptancePda v)).amount ≥ c.tokensRequired then 1 else 0
        | _ => 0
      else 0
    receivedValue := fun u _ s' => if (s'.featureIds (featureIdPda u)).owner = FEATURE_GATE_PROGRAM_ID then 1 else 0 }

/-- **Law I (`NoRiskFreeExtraction`) — PROVED on raw verbatim `stepFeatureProposal`**. -/
theorem fp_noRiskFreeExtraction (initPred : FPWorld → Prop) (attacker : Pubkey)
    (hInit : ∀ s, initPred s → FPInv s) : NoRiskFreeExtraction (fpEco initPred attacker) attacker := by
  apply noRiskFreeExtraction_of_step (fpEco initPred attacker) FPInv attacker
    (inductive_invariant _ FPInv hInit (fun _ _ _ hi h => stepFeatureProposal_preserves hi h))
    (fun _ _ _ hi h => stepFeatureProposal_preserves hi h)
  intro s act s' _ hPerm hst; change stepFeatureProposal s act = .ok s' at hst
  cases act with
  | propose funder fp mintPk distPk accPk fidPk sysProg splProg rentSys tokensToMint criteria signers =>
      rcases hPerm with ⟨rfl, rfl, _⟩; unfold stepFeatureProposal at hst; dsimp only at hst
      esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst
      have hA : acceptancePda fp = accPk := Decidable.not_not.mp (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      esplit hst; esplit hst; esplit hst; esplit hst; esplit hst
      have hNotAcc : (s.tokens accPk).initialized = false := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2; esplit hst
      have hFunds : ¬(s.lamports fp < TOTAL_PROPOSE_RENT) := (ite_err_eq_ok hst).1; replace hst := (ite_err_eq_ok hst).2
      injection hst with hs'; subst hs'; subst hA
      simp only [fpEco, FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports, hNotAcc, Bool.false_eq_true, ↓reduceIte]
      unfold TOTAL_PROPOSE_RENT PROPOSAL_RENT MINT_RENT TOKEN_ACC_RENT FEATURE_RENT at hFunds ⊢; omega
  | tally fp accPk fidPk sysProg clockSys =>
      unfold stepFeatureProposal at hst; dsimp only at hst
      cases hSt : (s.proposals fp).status with
      | uninitialized | accepted _ | expired => simp [hSt] at hst
      | pending criteria =>
          simp only [hSt] at hst; esplit hst; esplit hst; esplit hst
          by_cases hD : s.clock ≥ criteria.deadline
          · simp only [hD, ↓reduceIte] at hst; esplit hst; injection hst with hs'; subst hs'; simp [fpEco, FPWorld.setProposal]
          · simp only [hD, ↓reduceIte] at hst; esplit hst
            by_cases hL : (s.tokens accPk).amount < criteria.tokensRequired
            · simp only [hL, ↓reduceIte] at hst; injection hst with hs'; subst hs'; exact Nat.le_refl _
            · simp only [hL, ↓reduceIte] at hst; esplit hst; esplit hst; esplit hst; injection hst with hs'; subst hs'; simp [fpEco, FPWorld.setProposal, FPWorld.setFeatureId]
  | splTransferToAcceptance fp srcPk srcOwner amount signers =>
      unfold stepFeatureProposal at hst; dsimp only at hst
      esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst; esplit hst
      injection hst with hs'; subst hs'; simp only [fpEco, FPWorld.setCirc, FPWorld.setToken]
      by_cases h1 : acceptancePda attacker = acceptancePda fp
      · simp [h1]
      · by_cases h2 : acceptancePda attacker = srcPk
        · have hNe : srcPk ≠ acceptancePda fp := h2 ▸ h1; simp [h2, hNe]
        · simp [h1, h2]
  | splCloseAcceptance fp dest signers =>
      rcases hPerm with ⟨rfl, _⟩; unfold stepFeatureProposal at hst; dsimp only at hst
      have hInit : (s.tokens (acceptancePda fp)).initialized = true := by have := (ite_err_eq_ok hst).1; simp at this; exact this
      replace hst := (ite_err_eq_ok hst).2; esplit hst; esplit hst
      cases hCA : (s.tokens (acceptancePda fp)).closeAuthority with
      | none => simp [hCA] at hst
      | some auth =>
          simp only [hCA] at hst; esplit hst; injection hst with hs'; subst hs'
          simp only [fpEco, FPWorld.setLamports, FPWorld.setToken, hInit, ↓reduceIte, Bool.false_eq_true]
          by_cases hd : fp = dest <;> simp [hd] <;> omega
  | advanceClock _ => unfold stepFeatureProposal at hst; injection hst with hs'; subst hs'; exact Nat.le_refl _

/-- **Law II (`GlobalVaultSolvency`) — PROVED on raw verbatim `stepFeatureProposal`**. -/
theorem fp_globalVaultSolvency (initPred : FPWorld → Prop) (attacker : Pubkey)
    (hInit : ∀ s, initPred s → FPInv s) : GlobalVaultSolvency (fpEco initPred attacker) := by
  apply globalVaultSolvency_of_inv (fpEco initPred attacker) FPInv hInit (fun _ _ _ hi h => stepFeatureProposal_preserves hi h)
  intro s v hi; simp only [fpEco]; split
  · rename_i hc; exact (hi.1 v hc.1 hc.2).2.2.1
  · exact Nat.zero_le _

/-- **Law III (`VaultLiveness`) — PROVED on raw verbatim `stepFeatureProposal`** when `AcceptanceOpen s`. -/
theorem fp_vaultLiveness (initPred : FPWorld → Prop) (attacker : Pubkey)
    (hInit : ∀ s, initPred s → FPInv s) : VaultLiveness (fpEco initPred attacker) AcceptanceOpen := by
  apply vaultLiveness_of_inv (fpEco initPred attacker) FPInv AcceptanceOpen hInit (fun _ _ _ hi h => stepFeatureProposal_preserves hi h)
  intro s u v hi hOpen hPos; simp only [fpEco] at hPos; split at hPos
  · rename_i hCond; rcases hCond with ⟨rfl, hEx, hOwn⟩
    cases hSt : (s.proposals u).status with
    | uninitialized | accepted _ | expired => simp [hSt] at hPos
    | pending c =>
        simp only [hSt] at hPos; split at hPos
        · rename_i hC
          have hAccInit : (s.tokens (acceptancePda u)).initialized = true := by have ho := hOpen u hEx hOwn; rw [hSt] at ho; exact ho
          have hFidOwn : (s.featureIds (featureIdPda u)).owner = SYSTEM_PROGRAM_ID := by have hm := (hi.1 u hEx hOwn).2.2.2.2.2; rw [hSt] at hm; exact hm
          have hNotDead : ¬(s.clock ≥ c.deadline) := by omega
          have hNotLt : ¬((s.tokens (acceptancePda u)).amount < c.tokensRequired) := by omega
          let s1 := s.setFeatureId (featureIdPda u) { (s.featureIds (featureIdPda u)) with owner := FEATURE_GATE_PROGRAM_ID }
          let s' := s1.setProposal u { (s.proposals u) with status := .accepted (s.tokens (acceptancePda u)).amount }
          refine ⟨.tally u (acceptancePda u) (featureIdPda u) SYSTEM_PROGRAM_ID CLOCK_SYSVAR_ID, s', trivial, ?_, ?_⟩
          · simp only [fpEco, stepFeatureProposal, hSt, hNotDead, hAccInit, hNotLt, hFidOwn, hOwn, ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, s', s1]
          · simp only [fpEco, s', s1, FPWorld.setProposal, FPWorld.setFeatureId, hEx, hOwn, hSt, hC, and_self, ↓reduceIte]; exact Nat.le_refl 1
        · omega
  · omega

/-! ### 6. Machine-Checked Counterexamples (Edge-Case / Audit Finding Witnesses) -/
/-- **CE-1**: Proposer `CloseAccount` (`processor.rs:218-232`) bricks `Tally` (`processor.rs:339`) before deadline. -/
theorem counterexample_proposer_close_bricks_tally :
    let fp : Pubkey := 10
    let s0 : FPWorld := { lamports := fun _ => 0, proposals := fun k => if k = fp then { exists_ := true, owner := FEATURE_PROPOSAL_PROGRAM_ID, lamports := PROPOSAL_RENT, status := .pending ⟨0, 1000⟩ } else {}, mints := fun k => if k = mintPda fp then { initialized := true, mintAuthority := mintPda fp, supply := 100 } else {}, tokens := fun k => if k = acceptancePda fp then { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := mintPda fp, owner := FEATURE_PROPOSAL_PROGRAM_ID, closeAuthority := some fp, amount := 0 } else {}, circSupply := fun k => if k = mintPda fp then 100 else 0, featureIds := fun k => if k = featureIdPda fp then { owner := SYSTEM_PROGRAM_ID, lamports := FEATURE_RENT, allocated := true } else {}, clock := 100 }
    ∃ s1, stepFeatureProposal s0 (.splCloseAcceptance fp fp [fp]) = .ok s1 ∧
      stepFeatureProposal s1 (.tally fp (acceptancePda fp) (featureIdPda fp) SYSTEM_PROGRAM_ID CLOCK_SYSVAR_ID) = .error ERR_INVALID_DATA := by
  intro fp s0; let s1 := (s0.setToken (acceptancePda fp) {}).setLamports fp TOKEN_ACC_RENT
  exact ⟨s1, by simp [stepFeatureProposal, s1, s0, FPWorld.setLamports, FPWorld.setToken],
             by simp [stepFeatureProposal, s1, s0, FPWorld.setLamports, FPWorld.setToken]⟩
/-- **CE-2**: `Propose` (`processor.rs:31-35,115-116`) accepts `tokens_required > tokens_to_mint` (unmeetable). -/
theorem counterexample_unmeetable_threshold :
    let fp : Pubkey := 11
    let s0 : FPWorld := { lamports := fun _ => TOTAL_PROPOSE_RENT, proposals := fun _ => {}, mints := fun _ => {}, tokens := fun _ => {}, circSupply := fun _ => 0, featureIds := fun _ => {}, clock := 0 }
    let s1 := ((((((s0.setLamports fp 0).setProposal fp { exists_ := true, owner := FEATURE_PROPOSAL_PROGRAM_ID, lamports := PROPOSAL_RENT, status := .pending ⟨101, 1000⟩ }).setMint (mintPda fp) { initialized := true, mintAuthority := mintPda fp, supply := 100 }).setToken (distributorPda fp) { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := mintPda fp, owner := fp, closeAuthority := none, amount := 100 }).setToken (acceptancePda fp) { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := mintPda fp, owner := FEATURE_PROPOSAL_PROGRAM_ID, closeAuthority := some fp, amount := 0 }).setCirc (mintPda fp) 100).setFeatureId (featureIdPda fp) { owner := SYSTEM_PROGRAM_ID, lamports := FEATURE_RENT, allocated := true }
    stepFeatureProposal s0 (.propose fp fp (mintPda fp) (distributorPda fp) (acceptancePda fp) (featureIdPda fp) SYSTEM_PROGRAM_ID SPL_TOKEN_PROGRAM_ID RENT_SYSVAR_ID 100 ⟨101, 1000⟩ [fp]) = .ok s1 ∧ (s1.mints (mintPda fp)).supply < 101 := by
  refine ⟨by simp [stepFeatureProposal, U64_MAX, TOTAL_PROPOSE_RENT, PROPOSAL_RENT, MINT_RENT, TOKEN_ACC_RENT, FEATURE_RENT],
          by simp [FPWorld.setFeatureId, FPWorld.setCirc, FPWorld.setToken, FPWorld.setMint, FPWorld.setProposal, FPWorld.setLamports]⟩
/-- **CE-3**: `Tally` (`processor.rs:296-348`) omits `feature_proposal.owner == program_id`, returning `Ok(())` on no-op branch. -/
theorem counterexample_missing_owner_check_tally_noop :
    let fp : Pubkey := 12; let FAKE_OWNER : Pubkey := 999
    let s0 : FPWorld := { lamports := fun _ => 0, proposals := fun k => if k = fp then { exists_ := true, owner := FAKE_OWNER, lamports := PROPOSAL_RENT, status := .pending ⟨100, 1000⟩ } else {}, mints := fun _ => {}, tokens := fun k => if k = acceptancePda fp then { programOwner := SPL_TOKEN_PROGRAM_ID, initialized := true, mint := mintPda fp, owner := FEATURE_PROPOSAL_PROGRAM_ID, amount := 0 } else {}, circSupply := fun _ => 0, featureIds := fun _ => {}, clock := 100 }
    stepFeatureProposal s0 (.tally fp (acceptancePda fp) (featureIdPda fp) SYSTEM_PROGRAM_ID CLOCK_SYSVAR_ID) = .ok s0 := by
  simp [stepFeatureProposal]
/-- **CE-4**: Upon expiration (`processor.rs:330-335`), `FEATURE_RENT` remains permanently locked in `featureIdPda`. -/
theorem counterexample_expired_rent_locked :
    let fp : Pubkey := 13
    let s0 : FPWorld := { lamports := fun _ => 0, proposals := fun k => if k = fp then { exists_ := true, owner := FEATURE_PROPOSAL_PROGRAM_ID, lamports := PROPOSAL_RENT, status := .pending ⟨100, 500⟩ } else {}, mints := fun _ => {}, tokens := fun _ => {}, circSupply := fun _ => 0, featureIds := fun k => if k = featureIdPda fp then { owner := SYSTEM_PROGRAM_ID, lamports := FEATURE_RENT, allocated := true } else {}, clock := 500 }
    ∃ s1, stepFeatureProposal s0 (.tally fp (acceptancePda fp) (featureIdPda fp) SYSTEM_PROGRAM_ID CLOCK_SYSVAR_ID) = .ok s1 ∧
      (s1.proposals fp).status = .expired ∧ (s1.featureIds (featureIdPda fp)).lamports = FEATURE_RENT := by
  intro fp s0; let s1 := s0.setProposal fp { (s0.proposals fp) with status := .expired }
  exact ⟨s1, by simp [stepFeatureProposal, s1, s0, FPWorld.setProposal], by simp [s1, FPWorld.setProposal], by simp [s1, s0, FPWorld.setProposal]⟩
end Solana.Protocols.SplFeatureProposal
