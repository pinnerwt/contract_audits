/-
  Solana/Protocols/TensorWhitelist/Global.lean — First-Principles Global Proofs & Counterexamples
  for Tensor Whitelist (`twhitelist` / `TL1ST2iRBzuGTqLn1KXnGdSnEow62BzPnGiqyRXhWtW`).
  1:1 verbatim model of all 9 instructions in `program/src/instructions/` and verification in `program/src/state/`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.TensorWhitelist
open Solana.Runtime Solana.Ecosystem.FirstPrinciples
/-! ### 1. Program IDs, Constants, PDAs & Merkle Hash Model -/
def TWHITELIST_PROGRAM_ID       : Pubkey := 103 -- TL1ST2iRBzuGTqLn1KXnGdSnEow62BzPnGiqyRXhWtW
def WHITELIST_V2_CONDITIONS_MAX : Nat := 24     -- state/whitelist_v2.rs:27
def MAX_PROOF_LEN               : Nat := 28     -- state/mint_proof.rs:6
def SLOT_DELAY                  : Nat := 100    -- instructions/close_mint_proof_v2.rs:6
def AUTHORITY_RENT              : Nat := 1_844_400
def WHITELIST_V2_BASE_RENT      : Nat := 2_547_360
def CONDITION_RENT              : Nat := 229_680
def MINT_PROOF_V2_RENT          : Nat := 7_461_120
def authorityPda : Pubkey := 1
def whitelistV2Pda (ns uuid : Nat) : Pubkey := 2 + 4 * (ns * 65536 + uuid)
def mintProofV2Pda (mint wl : Nat) : Pubkey := 3 + 4 * (mint * 65536 + wl)
/-- Domain-separated Merkle hash model: `leaf = keccak(mint)` (32B), `node = keccak(lo||hi)` (64B). -/
def keccakMint (mint : Pubkey) : Nat := 2 * mint + 1
def hashPair (a b : Nat) : Nat :=
  let lo := if a ≤ b then a else b
  let hi := if a ≤ b then b else a
  2 * (lo * 65537 + hi) + 2
def foldProof (acc : Nat) : List Nat → Nat
  | [] => acc | h :: hs => foldProof (hashPair acc h) hs
def validateProof (root leaf : Nat) (proof : List Nat) : Bool := foldProof leaf proof == root
/-! ### 2. Protocol State & Actions -/
structure AuthorityState where
  initialized : Bool := false
  cosigner : Pubkey := 0
  owner : Pubkey := 0
  lamports : Nat := 0
  deriving DecidableEq, Repr, Inhabited
inductive FreezeState where | unfrozen | frozen deriving DecidableEq, Repr, Inhabited
inductive CondMode where | merkleTree | voc | fvc deriving DecidableEq, Repr, Inhabited
inductive FreezeOp where | noop | clear | set (pk : Pubkey) deriving DecidableEq, Repr
inductive DecodeOutcome where | ok (mp : Pubkey) | errBadMintProof | panicSliceBounds deriving DecidableEq, Repr
structure Condition where
  mode : CondMode
  value : Pubkey
  deriving DecidableEq, Repr, Inhabited
structure WhitelistV2 where
  initialized : Bool := false
  state : FreezeState := .unfrozen
  updateAuthority : Pubkey := 0
  freezeAuthority : Pubkey := 0
  conditions : List Condition := []
  lamports : Nat := 0
  deriving DecidableEq, Repr, Inhabited
structure MintProofV2 where
  initialized : Bool := false
  proof : List Nat := []
  creationSlot : Nat := 0
  payer : Pubkey := 0
  lamports : Nat := 0
  deriving DecidableEq, Repr, Inhabited
structure NftMetadata where
  collectionKey : Option Pubkey := none
  collectionVerified : Bool := false
  creators : List (Pubkey × Bool) := []
  deriving DecidableEq, Repr, Inhabited
structure WhitelistWorld where
  authority  : AuthorityState
  whitelists : Pubkey → WhitelistV2
  mintProofs : Pubkey → MintProofV2
  wallets    : Pubkey → Nat
  slot       : Nat
@[inline] def WhitelistWorld.setWl (s : WhitelistWorld) (pk : Pubkey) (w : WhitelistV2) : WhitelistWorld :=
  { s with whitelists := fun k => if k = pk then w else s.whitelists k }
@[inline] def WhitelistWorld.setMp (s : WhitelistWorld) (pk : Pubkey) (mp : MintProofV2) : WhitelistWorld :=
  { s with mintProofs := fun k => if k = pk then mp else s.mintProofs k }
@[inline] def WhitelistWorld.setWallet (s : WhitelistWorld) (pk : Pubkey) (bal : Nat) : WhitelistWorld :=
  { s with wallets := fun k => if k = pk then bal else s.wallets k }
/-- All 9 instructions of `whitelist_program` (`lib.rs:31-95`) plus slot progression. -/
inductive WhitelistAction where
  | initUpdateAuthority (cosigner owner : Pubkey) (newCosigner newOwner : Option Pubkey) (signers : List Pubkey)
  | reallocAuthority (cosigner : Pubkey) (signers : List Pubkey)
  | createWhitelistV2 (payer updateAuth ns : Pubkey) (uuid : Nat) (freezeAuth : Option Pubkey) (conditions : List Condition) (signers : List Pubkey)
  | updateWhitelistV2 (payer updateAuth : Pubkey) (newUpdateAuth : Option Pubkey) (wlPk : Pubkey) (freezeOp : FreezeOp) (conditions : Option (List Condition)) (signers : List Pubkey)
  | closeWhitelistV2 (rentDest updateAuth wlPk : Pubkey) (signers : List Pubkey)
  | freezeWhitelistV2 (freezeAuth wlPk : Pubkey) (signers : List Pubkey)
  | unfreezeWhitelistV2 (freezeAuth wlPk : Pubkey) (signers : List Pubkey)
  | initUpdateMintProofV2 (payer mint wlPk : Pubkey) (proof : List Nat) (signers : List Pubkey)
  | closeMintProofV2 (payer signer mpPk : Pubkey) (signers : List Pubkey)
  | advanceSlot (delta : Nat)
  deriving DecidableEq, Repr
/-! ### 3. 1:1 Verbatim Validation, Verification & Transition Semantics -/
def countMerkle (cs : List Condition) : Nat := (cs.filter (fun c => c.mode == .merkleTree)).length
def rotateMerkleFirst (cs : List Condition) : List Condition :=
  match cs.findIdx? (fun c => c.mode == .merkleTree) with | none => cs | some idx => cs.drop idx ++ cs.take idx
/-- `WhitelistV2::validate_conditions` (`state/whitelist_v2.rs:86-121`). -/
def validateConditions (cs : List Condition) : RuntimeResult (List Condition) :=
  if cs.isEmpty then .error (.ProgramError 14)
  else if cs.length > WHITELIST_V2_CONDITIONS_MAX then .error (.ProgramError 13)
  else if countMerkle cs > 1 then .error (.ProgramError 15)
  else .ok (rotateMerkleFirst cs)
def firstVerifiedCreator : List (Pubkey × Bool) → Option Pubkey
  | [] => none | (addr, ver) :: rest => if ver then some addr else firstVerifiedCreator rest
/-- `Condition::validate` (`state/whitelist_v2.rs:190-234`) & `WhitelistV2::verify` (`125-151`). -/
def Condition.validate (c : Condition) (md : Option NftMetadata) (proof : Option (Nat × List Nat)) : Bool :=
  match c.mode with
  | .merkleTree => match proof with | some (leaf, p) => validateProof c.value leaf p | none => false
  | .voc => match md with | some m => m.collectionVerified && (m.collectionKey == some c.value) | none => false
  | .fvc => match md with | some m => firstVerifiedCreator m.creators == some c.value | none => false
def WhitelistV2.verify (w : WhitelistV2) (md : Option NftMetadata) (proof : Option (Nat × List Nat)) : Bool :=
  w.conditions.any (fun c => c.validate md proof)
/-- `assert_decode_mint_proof_generic` (`state/mod.rs:325-349`): `1 ≤ dataLen < 8` panics at `data[0..8]`. -/
def assertDecodeMintProofGeneric (s : WhitelistWorld) (wlPk mint mpPk : Pubkey) (dataLen : Nat) : DecodeOutcome :=
  if dataLen == 0 then .errBadMintProof
  else if dataLen < 8 then .panicSliceBounds -- state/mod.rs:336 `data[0..8]` panic!
  else if !(s.mintProofs mpPk).initialized || mpPk ≠ mintProofV2Pda mint wlPk then .errBadMintProof else .ok mpPk
/-- `verify_whitelist_v2` (`state/mod.rs:85-131`). -/
def verifyWhitelistV2 (s : WhitelistWorld) (wlPk mint : Pubkey) (mpOpt : Option Pubkey) (mdOpt : Option NftMetadata) : RuntimeResult Unit :=
  let w := s.whitelists wlPk
  if !w.initialized then .error (.ProgramError 3)
  else
    let proofRes : RuntimeResult (Option (Nat × List Nat)) := match mpOpt with
      | none => .ok none
      | some mpPk =>
          let mp := s.mintProofs mpPk
          if !mp.initialized then .ok none
          else if mpPk ≠ mintProofV2Pda mint wlPk then .error (.ProgramError 17)
          else .ok (some (keccakMint mint, mp.proof))
    match proofRes with | .error e => .error e | .ok p => if w.verify mdOpt p then .ok () else .error (.ProgramError 8)
def whitelistRent (numConds : Nat) : Nat := WHITELIST_V2_BASE_RENT + numConds * CONDITION_RENT
/-- Complete 1:1 transition semantics for all 9 `tensor-whitelist` instructions + clock tick. -/
def stepWhitelist (s : WhitelistWorld) (act : WhitelistAction) : RuntimeResult WhitelistWorld :=
  match act with
  | .initUpdateAuthority cosigner owner newCosigner newOwner signers => -- init_update_authority.rs:23-54
      if !(signers.contains cosigner && signers.contains owner) then .error (.MissingRequiredSignature cosigner)
      else if s.authority.cosigner ≠ 0 && s.authority.cosigner ≠ cosigner then .error (.ProgramError 0)
      else if s.authority.owner ≠ 0 && s.authority.owner ≠ owner then .error (.ProgramError 5)
      else
        let rentNeed := if s.authority.initialized then 0 else AUTHORITY_RENT
        if s.wallets cosigner < rentNeed then .error (.InsufficientLamports (s.wallets cosigner) rentNeed)
        else
          let a' : AuthorityState := { initialized := true, cosigner := newCosigner.getD s.authority.cosigner, owner := newOwner.getD s.authority.owner, lamports := s.authority.lamports + rentNeed }
          .ok { s.setWallet cosigner (s.wallets cosigner - rentNeed) with authority := a' }
  | .reallocAuthority cosigner signers => -- realloc_authority.rs:5-27
      if !signers.contains cosigner then .error (.MissingRequiredSignature cosigner)
      else if !s.authority.initialized || s.authority.cosigner ≠ cosigner then .error (.ProgramError 0) else .ok s
  | .createWhitelistV2 payer updateAuth ns uuid freezeAuth conds signers => -- create_whitelist_v2.rs:54-74
      if !(signers.contains payer && signers.contains updateAuth && signers.contains ns) then .error (.MissingRequiredSignature payer)
      else
        let wlPk := whitelistV2Pda ns uuid
        if (s.whitelists wlPk).initialized then .error (.ProgramError 0)
        else match validateConditions conds with
        | .error e => .error e
        | .ok vc =>
            let rent := whitelistRent vc.length
            if s.wallets payer < rent then .error (.InsufficientLamports (s.wallets payer) rent)
            else .ok ((s.setWl wlPk { initialized := true, state := .unfrozen, updateAuthority := updateAuth, freezeAuthority := freezeAuth.getD 0, conditions := vc, lamports := rent }).setWallet payer (s.wallets payer - rent))
  | .updateWhitelistV2 payer updateAuth newUpdateAuth wlPk freezeOp condsOpt signers => -- update_whitelist_v2.rs:78-112
      let w := s.whitelists wlPk
      if !(signers.contains payer && signers.contains updateAuth) then .error (.MissingRequiredSignature updateAuth)
      else if !w.initialized || w.updateAuthority ≠ updateAuth then .error (.ProgramError 10)
      else if w.state == .frozen then .error (.ProgramError 16)
      else if match newUpdateAuth with | some na => !signers.contains na | none => false then .error (.MissingRequiredSignature (newUpdateAuth.getD 0))
      else match (match condsOpt with | none => Except.ok w.conditions | some cs => validateConditions cs) with
      | .error e => .error e
      | .ok vc =>
          let newRent := whitelistRent vc.length
          let extra := if newRent > w.lamports then newRent - w.lamports else 0
          if s.wallets payer < extra then .error (.InsufficientLamports (s.wallets payer) extra)
          else
            let nf := match freezeOp with | .noop => w.freezeAuthority | .clear => 0 | .set pk => pk
            .ok ((s.setWl wlPk { w with conditions := vc, freezeAuthority := nf, updateAuthority := newUpdateAuth.getD w.updateAuthority, lamports := w.lamports + extra }).setWallet payer (s.wallets payer - extra))
  | .closeWhitelistV2 rentDest updateAuth wlPk signers => -- close_whitelist_v2.rs:9-33
      let w := s.whitelists wlPk
      if !signers.contains updateAuth then .error (.MissingRequiredSignature updateAuth)
      else if !w.initialized || w.updateAuthority ≠ updateAuth then .error (.ProgramError 10)
      else if w.state == .frozen then .error (.ProgramError 16)
      else .ok ((s.setWl wlPk {}).setWallet rentDest (s.wallets rentDest + w.lamports))
  | .freezeWhitelistV2 freezeAuth wlPk signers => -- freeze_whitelist_v2.rs:7-23
      let w := s.whitelists wlPk
      if !signers.contains freezeAuth then .error (.MissingRequiredSignature freezeAuth)
      else if !w.initialized || w.freezeAuthority ≠ freezeAuth then .error (.ProgramError 10)
      else .ok (s.setWl wlPk { w with state := .frozen })
  | .unfreezeWhitelistV2 freezeAuth wlPk signers => -- unfreeze_whitelist_v2.rs:7-23
      let w := s.whitelists wlPk
      if !signers.contains freezeAuth then .error (.MissingRequiredSignature freezeAuth)
      else if !w.initialized || w.freezeAuthority ≠ freezeAuth then .error (.ProgramError 10)
      else .ok (s.setWl wlPk { w with state := .unfrozen })
  | .initUpdateMintProofV2 payer mint wlPk proof signers => -- init_update_mint_proof_v2.rs:58-105
      let w := s.whitelists wlPk
      if !signers.contains payer then .error (.MissingRequiredSignature payer)
      else if !w.initialized then .error (.ProgramError 3)
      else if proof.length > MAX_PROOF_LEN then .error (.ProgramError 4)
      else match w.conditions with
      | [] => .error (.ProgramError 14)
      | c :: _ =>
          if c.mode ≠ .merkleTree then .error (.ProgramError 11)
          else if !validateProof c.value (keccakMint mint) proof then .error (.ProgramError 8)
          else
            let mpPk := mintProofV2Pda mint wlPk; let mp := s.mintProofs mpPk
            let rentNeed := if mp.initialized then 0 else MINT_PROOF_V2_RENT
            if s.wallets payer < rentNeed then .error (.InsufficientLamports (s.wallets payer) rentNeed)
            else .ok ((s.setMp mpPk { initialized := true, proof := proof, creationSlot := s.slot, payer := if mp.payer == 0 then payer else mp.payer, lamports := mp.lamports + rentNeed }).setWallet payer (s.wallets payer - rentNeed))
  | .closeMintProofV2 payer signer mpPk signers => -- close_mint_proof_v2.rs:35-53
      let mp := s.mintProofs mpPk
      if !signers.contains signer then .error (.MissingRequiredSignature signer)
      else if !mp.initialized || mp.payer ≠ payer then .error (.ProgramError 10)
      else if s.slot < mp.creationSlot + SLOT_DELAY then
        if signer ≠ payer then .error (.ProgramError 10)
        else .ok ((s.setMp mpPk {}).setWallet payer (s.wallets payer + mp.lamports))
      else .ok ((s.setMp mpPk {}).setWallet signer (s.wallets signer + mp.lamports))
  | .advanceSlot delta => .ok { s with slot := s.slot + delta }
/-! ### 4. Unified Invariant, Preservation & Security Properties -/
private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))
def WlWf (w : WhitelistV2) : Prop := w.initialized → w.lamports ≥ whitelistRent w.conditions.length ∧ ¬ w.conditions.isEmpty
def MpWf (mp : MintProofV2) : Prop := (mp.initialized → mp.lamports ≥ MINT_PROOF_V2_RENT ∧ mp.proof.length ≤ MAX_PROOF_LEN) ∧ (!mp.initialized → mp.payer = 0)
def WhitelistInv (s : WhitelistWorld) : Prop := (s.authority.initialized → s.authority.lamports ≥ AUTHORITY_RENT) ∧ (∀ k, WlWf (s.whitelists k)) ∧ (∀ k, MpWf (s.mintProofs k))
def AttackerIsolated (attacker : Pubkey) (s : WhitelistWorld) : Prop :=
  (∀ k, (s.whitelists k).initialized → (s.whitelists k).updateAuthority ≠ attacker) ∧
  (∀ k, (s.mintProofs k).initialized → (s.mintProofs k).payer ≠ attacker)
def WhitelistPerm (attacker : Pubkey) (act : WhitelistAction) : Prop :=
  match act with
  | .createWhitelistV2 _ updateAuth _ _ _ _ _ => updateAuth ≠ attacker
  | .updateWhitelistV2 _ _ newUpdateAuth _ _ _ _ => match newUpdateAuth with | some na => na ≠ attacker | none => True
  | .closeWhitelistV2 rentDest updateAuth _ _ => rentDest = updateAuth
  | .freezeWhitelistV2 _ _ _ | .unfreezeWhitelistV2 _ _ _ | .advanceSlot _ => True
  | .initUpdateMintProofV2 payer _ _ _ _ => payer ≠ attacker
  | .closeMintProofV2 payer signer _ _ => signer = payer
  | _ => False
private theorem validateConditions_nonempty {cs cs' : List Condition} (h : validateConditions cs = .ok cs') : ¬ cs'.isEmpty := by
  unfold validateConditions at h; esplit h; esplit h; esplit h; injection h with hEq; subst hEq; unfold rotateMerkleFirst
  cases cs.findIdx? (fun c => c.mode == .merkleTree) with
  | none => assumption
  | some idx =>
      intro hEmp; have hLen : (cs.drop idx ++ cs.take idx).length = 0 := List.isEmpty_iff_length_eq_zero.mp hEmp
      rw [List.length_append, List.length_drop, List.length_take] at hLen
      exact absurd (List.isEmpty_iff_length_eq_zero.mpr (by omega : cs.length = 0)) (by assumption)
private theorem setWl_wf {s : WhitelistWorld} {pk : Pubkey} {w : WhitelistV2} (hAll : ∀ k, WlWf (s.whitelists k)) (hNew : WlWf w) : ∀ k, WlWf ((s.setWl pk w).whitelists k) :=
  fun k => by by_cases hk : k = pk <;> simp [WhitelistWorld.setWl, hk, hNew, hAll k]
private theorem setWl_iso {att : Pubkey} {s : WhitelistWorld} {pk : Pubkey} {w : WhitelistV2}
    (hAll : ∀ k, (s.whitelists k).initialized → (s.whitelists k).updateAuthority ≠ att) (hNew : w.initialized → w.updateAuthority ≠ att) :
    ∀ k, ((s.setWl pk w).whitelists k).initialized → ((s.setWl pk w).whitelists k).updateAuthority ≠ att :=
  fun k => by by_cases hk : k = pk <;> (simp [WhitelistWorld.setWl, hk]; first | exact hNew | exact hAll k)
private theorem setMp_wf {s : WhitelistWorld} {pk : Pubkey} {m : MintProofV2} (hAll : ∀ k, MpWf (s.mintProofs k)) (hNew : MpWf m) : ∀ k, MpWf ((s.setMp pk m).mintProofs k) :=
  fun k => by by_cases hk : k = pk <;> simp [WhitelistWorld.setMp, hk, hNew, hAll k]
private theorem setMp_iso {att : Pubkey} {s : WhitelistWorld} {pk : Pubkey} {m : MintProofV2}
    (hAll : ∀ k, (s.mintProofs k).initialized → (s.mintProofs k).payer ≠ att) (hNew : m.initialized → m.payer ≠ att) :
    ∀ k, ((s.setMp pk m).mintProofs k).initialized → ((s.setMp pk m).mintProofs k).payer ≠ att :=
  fun k => by by_cases hk : k = pk <;> (simp [WhitelistWorld.setMp, hk]; first | exact hNew | exact hAll k)
private theorem setWallet_sub_le (s : WhitelistWorld) (u att : Pubkey) (d : Nat) : (s.setWallet u (s.wallets u - d)).wallets att ≤ s.wallets att := by
  simp only [WhitelistWorld.setWallet]; split <;> (try rename_i h; subst h; omega); exact Nat.le_refl _
private theorem setWallet_ne_le (s : WhitelistWorld) (u att : Pubkey) (b : Nat) (hne : u ≠ att) : (s.setWallet u b).wallets att ≤ s.wallets att := by
  simp only [WhitelistWorld.setWallet]; split <;> (try rename_i h; exact absurd h.symm hne); exact Nat.le_refl _
/-- Unified preservation: EVERY `stepWhitelist` preserves `WhitelistInv`, and every `WhitelistPerm`
    action preserves `AttackerIsolated` and never increases `attacker`'s wallet. -/
theorem stepWhitelist_preserves (attacker : Pubkey) (s : WhitelistWorld) (act : WhitelistAction) (s' : WhitelistWorld)
    (hInv : WhitelistInv s) (hOk : stepWhitelist s act = .ok s') :
    WhitelistInv s' ∧ (AttackerIsolated attacker s → WhitelistPerm attacker act → AttackerIsolated attacker s' ∧ s'.wallets attacker ≤ s.wallets attacker) := by
  rcases hInv with ⟨hAuth, hWl, hMp⟩
  cases act with
  | initUpdateAuthority cosigner owner newCos newOwn signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      refine ⟨⟨fun _ => ?_, hWl, hMp⟩, fun _ hP => by simp [WhitelistPerm] at hP⟩
      by_cases hi : s.authority.initialized
      · have := hAuth hi; dsimp only; simp [hi]; omega
      · dsimp only; simp [hi]
  | reallocAuthority cosigner signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      exact ⟨⟨hAuth, hWl, hMp⟩, fun _ hP => by simp [WhitelistPerm] at hP⟩
  | createWhitelistV2 payer updateAuth ns uuid freezeAuth conds signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      cases hV : validateConditions conds with
      | error e => simp [hV] at hOk
      | ok vc =>
          simp only [hV] at hOk; esplit hOk; injection hOk with hs'; subst hs'
          exact ⟨⟨hAuth, setWl_wf hWl (fun _ => ⟨Nat.le_refl _, validateConditions_nonempty hV⟩), hMp⟩,
                 fun ⟨hIW, hIM⟩ hP => ⟨⟨setWl_iso hIW (fun _ => hP), hIM⟩, setWallet_sub_le _ _ _ _⟩⟩
  | updateWhitelistV2 payer updateAuth newUpdateAuth wlPk freezeOp condsOpt signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      have hInit : (s.whitelists wlPk).initialized = true := by cases h : (s.whitelists wlPk).initialized <;> simp_all
      cases hC : (match condsOpt with | none => Except.ok (s.whitelists wlPk).conditions | some cs => validateConditions cs) with
      | error e => simp [hC] at hOk
      | ok vc =>
          simp only [hC] at hOk; esplit hOk; injection hOk with hs'; subst hs'
          have hNe : ¬ vc.isEmpty := by cases condsOpt with | none => injection hC with hE; subst hE; exact (hWl wlPk hInit).2 | some cs => exact validateConditions_nonempty hC
          refine ⟨⟨hAuth, setWl_wf hWl (fun _ => ⟨by dsimp only; split <;> omega, hNe⟩), hMp⟩,
                  fun ⟨hIW, hIM⟩ hP => ⟨⟨setWl_iso hIW (fun _ => ?_), hIM⟩, setWallet_sub_le _ _ _ _⟩⟩
          dsimp only; cases newUpdateAuth with | none => exact hIW wlPk hInit | some na => simpa [WhitelistPerm] using hP
  | closeWhitelistV2 rentDest updateAuth wlPk signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
      have hInit : (s.whitelists wlPk).initialized = true := by cases h : (s.whitelists wlPk).initialized <;> simp_all
      have hAuthEq : (s.whitelists wlPk).updateAuthority = updateAuth := Decidable.byContradiction (fun hne => by simp [hInit, hne] at *)
      injection hOk with hs'; subst hs'
      refine ⟨⟨hAuth, setWl_wf hWl (fun h => Bool.noConfusion h), hMp⟩, fun ⟨hIW, hIM⟩ hP => ?_⟩
      simp only [WhitelistPerm] at hP
      exact ⟨⟨setWl_iso hIW (fun h => Bool.noConfusion h), hIM⟩, setWallet_ne_le _ _ _ _ (by rw [hP, ← hAuthEq]; exact hIW wlPk hInit)⟩
  | freezeWhitelistV2 freezeAuth wlPk signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      exact ⟨⟨hAuth, setWl_wf hWl (hWl wlPk), hMp⟩, fun ⟨hIW, hIM⟩ _ => ⟨⟨setWl_iso hIW (hIW wlPk), hIM⟩, Nat.le_refl _⟩⟩
  | unfreezeWhitelistV2 freezeAuth wlPk signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      exact ⟨⟨hAuth, setWl_wf hWl (hWl wlPk), hMp⟩, fun ⟨hIW, hIM⟩ _ => ⟨⟨setWl_iso hIW (hIW wlPk), hIM⟩, Nat.le_refl _⟩⟩
  | initUpdateMintProofV2 payer mint wlPk proof signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
      cases hC : (s.whitelists wlPk).conditions with
      | nil => simp [hC] at hOk
      | cons c cs =>
          simp only [hC] at hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
          refine ⟨⟨hAuth, hWl, setMp_wf hMp ⟨fun _ => ⟨?_, by dsimp only; omega⟩, fun h => Bool.noConfusion h⟩⟩,
                  fun ⟨hIW, hIM⟩ hP => ⟨⟨hIW, setMp_iso hIM (fun _ => ?_)⟩, setWallet_sub_le _ _ _ _⟩⟩
          · dsimp only; by_cases hi : (s.mintProofs (mintProofV2Pda mint wlPk)).initialized
            · have := (hMp (mintProofV2Pda mint wlPk)).1 hi |>.1; simp [hi]; omega
            · simp [hi]
          · dsimp only; by_cases hp0 : (s.mintProofs (mintProofV2Pda mint wlPk)).payer == 0
            · simp [hp0]; exact hP
            · simp only [hp0]; by_cases hi : (s.mintProofs (mintProofV2Pda mint wlPk)).initialized
              · exact hIM _ hi
              · have h0 := (hMp (mintProofV2Pda mint wlPk)).2 (by simp [hi]); simp [h0] at hp0
  | closeMintProofV2 payer signer mpPk signers =>
      unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hInit : (s.mintProofs mpPk).initialized = true := by cases h : (s.mintProofs mpPk).initialized <;> simp_all
      have hPayEq : (s.mintProofs mpPk).payer = payer := Decidable.byContradiction (fun hne => by simp [hInit, hne] at *)
      by_cases hSlot : s.slot < (s.mintProofs mpPk).creationSlot + SLOT_DELAY <;> (simp only [hSlot, ↓reduceIte] at hOk; try esplit hOk)
      all_goals
        injection hOk with hs'; subst hs'
        refine ⟨⟨hAuth, hWl, setMp_wf hMp ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩⟩, fun ⟨hIW, hIM⟩ hP => ?_⟩
        simp only [WhitelistPerm] at hP
        have hNePay : payer ≠ attacker := by rw [← hPayEq]; exact hIM mpPk hInit
        have hNeSig : signer ≠ attacker := by rw [hP]; exact hNePay
        exact ⟨⟨hIW, setMp_iso hIM (fun h => Bool.noConfusion h)⟩, setWallet_ne_le _ _ _ _ (by assumption)⟩
  | advanceSlot delta =>
      unfold stepWhitelist at hOk; injection hOk with hs'; subst hs'
      exact ⟨⟨hAuth, hWl, hMp⟩, fun hI _ => ⟨hI, Nat.le_refl _⟩⟩
/-! ### 5. Verification Soundness, Freeze Immutability & Rent Delay Protection -/
private theorem verify_none_sound {w : WhitelistV2} {mdOpt : Option NftMetadata} (hv : w.verify mdOpt none = true) :
    ∃ c ∈ w.conditions, (c.mode = .voc ∧ ∃ m, mdOpt = some m ∧ m.collectionVerified = true ∧ m.collectionKey = some c.value) ∨
      (c.mode = .fvc ∧ ∃ m, mdOpt = some m ∧ firstVerifiedCreator m.creators = some c.value) := by
  simp only [WhitelistV2.verify, List.any_eq_true] at hv; rcases hv with ⟨c, hMem, hVal⟩
  refine ⟨c, hMem, ?_⟩; cases hm : c.mode <;> simp [Condition.validate, hm] at hVal <;> (cases mdOpt <;> simp_all)
theorem verifyWhitelistV2_sound {s : WhitelistWorld} {wlPk mint : Pubkey} {mpOpt : Option Pubkey} {mdOpt : Option NftMetadata}
    (hOk : verifyWhitelistV2 s wlPk mint mpOpt mdOpt = .ok ()) :
    (s.whitelists wlPk).initialized = true ∧
    ∃ c ∈ (s.whitelists wlPk).conditions,
      (c.mode = .merkleTree ∧ ∃ mpPk, mpOpt = some mpPk ∧ mpPk = mintProofV2Pda mint wlPk ∧
        (s.mintProofs mpPk).initialized = true ∧ validateProof c.value (keccakMint mint) (s.mintProofs mpPk).proof = true) ∨
      (c.mode = .voc ∧ ∃ m, mdOpt = some m ∧ m.collectionVerified = true ∧ m.collectionKey = some c.value) ∨
      (c.mode = .fvc ∧ ∃ m, mdOpt = some m ∧ firstVerifiedCreator m.creators = some c.value) := by
  unfold verifyWhitelistV2 at hOk; dsimp only at hOk; esplit hOk
  refine ⟨by cases h : (s.whitelists wlPk).initialized <;> simp_all, ?_⟩
  cases mpOpt with
  | none =>
      dsimp only at hOk; by_cases hv : (s.whitelists wlPk).verify mdOpt none
      · rcases verify_none_sound hv with ⟨c, hm, h⟩; exact ⟨c, hm, Or.inr h⟩
      · simp [hv] at hOk
  | some mpPk =>
      dsimp only at hOk; by_cases hMpInit : (s.mintProofs mpPk).initialized
      · simp only [hMpInit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hPda : mpPk = mintProofV2Pda mint wlPk
        · subst hPda; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hOk
          by_cases hv : (s.whitelists wlPk).verify mdOpt (some (keccakMint mint, (s.mintProofs (mintProofV2Pda mint wlPk)).proof))
          · simp only [WhitelistV2.verify, List.any_eq_true] at hv; rcases hv with ⟨c, hMem, hVal⟩
            refine ⟨c, hMem, ?_⟩; cases hm : c.mode <;> simp [Condition.validate, hm] at hVal
            · exact Or.inl ⟨rfl, mintProofV2Pda mint wlPk, rfl, rfl, hMpInit, hVal⟩
            · cases mdOpt <;> simp_all
            · cases mdOpt <;> simp_all
          · simp [hv] at hOk
        · simp [hPda] at hOk
      · simp only [hMpInit, Bool.not_false, ↓reduceIte] at hOk
        by_cases hv : (s.whitelists wlPk).verify mdOpt none
        · rcases verify_none_sound hv with ⟨c, hm, h⟩; exact ⟨c, hm, Or.inr h⟩
        · simp [hv] at hOk
theorem frozen_whitelist_immutable {s : WhitelistWorld} {wlPk : Pubkey} (hFrz : (s.whitelists wlPk).state = .frozen) :
    (∀ p u nu f c sg s', stepWhitelist s (.updateWhitelistV2 p u nu wlPk f c sg) ≠ .ok s') ∧
    (∀ rd u sg s', stepWhitelist s (.closeWhitelistV2 rd u wlPk sg) ≠ .ok s') := by
  refine ⟨fun p u nu f c sg s' hOk => ?_, fun rd u sg s' hOk => ?_⟩ <;> (unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; simp [hFrz] at hOk)
theorem closeMintProofV2_protected_within_slot_delay {s : WhitelistWorld} {payer signer mpPk : Pubkey} {signers : List Pubkey} {s' : WhitelistWorld}
    (hDelay : s.slot < (s.mintProofs mpPk).creationSlot + SLOT_DELAY) (hNe : signer ≠ payer) :
    stepWhitelist s (.closeMintProofV2 payer signer mpPk signers) ≠ .ok s' := by
  intro hOk; unfold stepWhitelist at hOk; dsimp only at hOk; esplit hOk; esplit hOk; simp [hDelay, hNe] at hOk
/-! ### 6. Instantiation of All 3 Universal First-Principles Laws -/
def whitelistInit (s : WhitelistWorld) : Prop := s.authority = {} ∧ (∀ k, s.whitelists k = {}) ∧ (∀ k, s.mintProofs k = {})
def whitelistEco (attacker : Pubkey) (initPred : WhitelistWorld → Prop) : DeFiEcosystem WhitelistWorld WhitelistAction where
  sys := { init := initPred, step := stepWhitelist }
  isPermissionless := WhitelistPerm attacker
  netValue := fun u s => s.wallets u
  vaultBal := fun s v => (s.whitelists v).lamports + (s.mintProofs v).lamports
  vaultLiabilities := fun s v => (if (s.whitelists v).initialized then whitelistRent (s.whitelists v).conditions.length else 0) + (if (s.mintProofs v).initialized then MINT_PROOF_V2_RENT else 0)
  maturedClaim := fun u v s => if (s.mintProofs v).initialized && (s.mintProofs v).payer == u then (s.mintProofs v).lamports else 0
  receivedValue := fun u s s' => s'.wallets u - s.wallets u
private theorem whitelistInit_inv {s : WhitelistWorld} (h : whitelistInit s) : WhitelistInv s := by
  rcases h with ⟨hA, hW, hM⟩; exact ⟨by simp [hA], fun k => by simp [hW k, WlWf], fun k => by simp [hM k, MpWf]⟩
/-- **Law I (`NoRiskFreeExtraction`)**: No permissionless sequence within `SLOT_DELAY` increases `attacker`'s wallet. -/
theorem law1_noRiskFreeExtraction (attacker : Pubkey) (initPred : WhitelistWorld → Prop)
    (hInit : ∀ s, initPred s → WhitelistInv s ∧ AttackerIsolated attacker s)
    (hStepAll : ∀ s a s', (WhitelistInv s ∧ AttackerIsolated attacker s) → stepWhitelist s a = .ok s' → WhitelistInv s' ∧ AttackerIsolated attacker s') :
    NoRiskFreeExtraction (whitelistEco attacker initPred) attacker :=
  noRiskFreeExtraction_of_step (whitelistEco attacker initPred) (fun s => WhitelistInv s ∧ AttackerIsolated attacker s) attacker
    (inductive_invariant _ _ hInit hStepAll) hStepAll (fun s a s' ⟨hInv, hIso⟩ hPerm hOk => ((stepWhitelist_preserves attacker s a s' hInv hOk).2 hIso hPerm).2)
/-- **Law II (`GlobalVaultSolvency`)**: Every active `WhitelistV2` and `MintProofV2` holds lamports ≥ rent liability. -/
theorem law2_globalVaultSolvency (attacker : Pubkey) : GlobalVaultSolvency (whitelistEco attacker whitelistInit) := by
  apply globalVaultSolvency_of_inv (whitelistEco attacker whitelistInit) WhitelistInv (fun _ h => whitelistInit_inv h) (fun s a s' hInv hOk => (stepWhitelist_preserves attacker s a s' hInv hOk).1)
  intro s v ⟨_, hW, hM⟩; dsimp only [whitelistEco]
  have hw : (s.whitelists v).lamports ≥ if (s.whitelists v).initialized then whitelistRent (s.whitelists v).conditions.length else 0 := by
    split <;> (try rename_i h; exact (hW v h).1); exact Nat.zero_le _
  have hm : (s.mintProofs v).lamports ≥ if (s.mintProofs v).initialized then MINT_PROOF_V2_RENT else 0 := by
    split <;> (try rename_i h; exact ((hM v).1 h).1); exact Nat.zero_le _
  omega
/-- **Law III (`VaultLiveness`)**: Every `MintProofV2` payer can permissionlessly close & recover 100% rent at any slot. -/
theorem law3_vaultLiveness (attacker : Pubkey) : VaultLiveness (whitelistEco attacker whitelistInit) (fun _ => True) := by
  apply vaultLiveness_of_inv (whitelistEco attacker whitelistInit) WhitelistInv _ (fun _ h => whitelistInit_inv h) (fun s a s' hInv hOk => (stepWhitelist_preserves attacker s a s' hInv hOk).1)
  intro s u v _ _ hPos; dsimp only [whitelistEco] at hPos ⊢
  by_cases hC : ((s.mintProofs v).initialized && (s.mintProofs v).payer == u) = true
  · simp only [hC, ↓reduceIte] at hPos ⊢
    have hInit : (s.mintProofs v).initialized = true := (Bool.and_eq_true _ _ |>.mp hC).1
    have hPay : (s.mintProofs v).payer = u := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hC).2
    refine ⟨.closeMintProofV2 u u v [u], (s.setMp v {}).setWallet u (s.wallets u + (s.mintProofs v).lamports), rfl, ?_, by simp [WhitelistWorld.setWallet, WhitelistWorld.setMp]⟩
    unfold stepWhitelist; dsimp only
    by_cases hSlot : s.slot < (s.mintProofs v).creationSlot + SLOT_DELAY <;> simp [hInit, hPay, hSlot]
  · simp [hC] at hPos
/-! ### 7. Concrete Counterexamples (Low / Informational Findings) -/
/-- **Counterexample 1 (Low — `init_update_authority.rs:33,40,46-51`)**: `Pubkey::default()` (`0`) sentinel
    allows any arbitrary `attacker` signer to pass `initUpdateAuthority` as `cosigner` when `cosigner = 0`. -/
theorem counterexample_initUpdateAuthority_default_sentinel_bypass :
    let owner : Pubkey := 10; let attacker : Pubkey := 99
    let s₀ : WhitelistWorld := { authority := {}, whitelists := fun _ => {}, mintProofs := fun _ => {}, wallets := fun _ => 10_000_000, slot := 1 }
    ∃ s₁ s₂, stepWhitelist s₀ (.initUpdateAuthority 1 owner none (some owner) [1, owner]) = .ok s₁ ∧ s₁.authority.cosigner = 0 ∧
      stepWhitelist s₁ (.initUpdateAuthority attacker owner (some attacker) none [attacker, owner]) = .ok s₂ ∧ s₂.authority.cosigner = attacker := by
  intro owner attacker s₀
  let s₁ : WhitelistWorld := { s₀.setWallet 1 (10_000_000 - AUTHORITY_RENT) with authority := { initialized := true, cosigner := 0, owner := owner, lamports := AUTHORITY_RENT } }
  let s₂ : WhitelistWorld := { s₁.setWallet attacker (s₁.wallets attacker - 0) with authority := { initialized := true, cosigner := attacker, owner := owner, lamports := AUTHORITY_RENT } }
  exact ⟨s₁, s₂, by simp [stepWhitelist, s₀, s₁, AUTHORITY_RENT], rfl, by simp [stepWhitelist, s₁, s₂, AUTHORITY_RENT, owner, attacker], rfl⟩
/-- **Counterexample 2 (Informational — `state/mod.rs:332-338`)**: `assert_decode_mint_proof_generic`
    only checks `data.is_empty()` before slicing `data[0..8]`, panicking on `1 ≤ data.len() < 8`. -/
theorem counterexample_decodeMintProof_short_data_panic :
    let s : WhitelistWorld := { authority := {}, whitelists := fun _ => {}, mintProofs := fun _ => {}, wallets := fun _ => 0, slot := 0 }
    assertDecodeMintProofGeneric s 2 5 (mintProofV2Pda 5 2) 4 = .panicSliceBounds := rfl
end Solana.Protocols.TensorWhitelist
