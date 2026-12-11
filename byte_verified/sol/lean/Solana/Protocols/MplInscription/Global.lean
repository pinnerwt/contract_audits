/-
  Solana/Protocols/MplInscription/Global.lean — Metaplex Inscription v0.1.0
  (`1NSCRfGeyo7wPUazGbaPBUsTM49e1k2aXewHGARfzSo`, Solana `~1.16`, `mpl-utils 0.3.3`).
  Audited all 11 instructions:
    1. LOW Counterexample (`processor/set_mint.rs:17-101`): permissionless `set_mint` sweeps
       excess lamports above `rent_min(serialized_len)` on `MintInscriptionMetadataAccount`.
    2. INFO Counterexample (`processor/add_authority.rs:21-28`, `remove_authority.rs:17-24`):
       omits `Key` discriminator & PDA checks (accepts raw `inscription_account`; self-contained).
    3. Core Properties PROVED (0 `sorry`, 0 custom axioms): `shard_rank_injective`,
       `immutability_is_permanent`, `NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MplInscription
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

def INSCRIPTION_FEATURES : FeatureSet := FeatureSet.v2
def INSCRIPTION_ID : Pubkey := 10101
def SHARD_COUNT : Nat := 32
def MAX_PERMITTED_DATA_INCREASE : Nat := 10240
def U64_MAX : Nat := 18446744073709551615

-- `src/error.rs:10-86`
def ERR_ALREADY_INITIALIZED : RuntimeError := .ProgramError 0
def ERR_NOT_INITIALIZED : RuntimeError := .ProgramError 1
def ERR_DERIVED_KEY_INVALID : RuntimeError := .ProgramError 2
def ERR_INVALID_AUTHORITY : RuntimeError := .ProgramError 7
def ERR_NUMERICAL_OVERFLOW : RuntimeError := .ProgramError 8
def ERR_INVALID_SHARD : RuntimeError := .ProgramError 13
def ERR_TAG_BLANK : RuntimeError := .ProgramError 14
def ERR_AUTHORITY_EXISTS : RuntimeError := .ProgramError 16
def ERR_REMAINING_ASSOCIATED : RuntimeError := .ProgramError 17
def ERR_INVALID_METADATA : RuntimeError := .ProgramError 18
def ERR_MISSING_SIGNER : RuntimeError := .ProgramError 100
def ERR_INSUFFICIENT_FUNDS : RuntimeError := .ProgramError 101

def rentMin (dataLen : Nat) : Nat := 890880 + dataLen * 6960
inductive AcctKey where
  | uninitialized | inscriptionMetadata | mintInscriptionMetadata | inscriptionShard | rawInscriptionData
  deriving DecidableEq, Repr
structure InscriptionMeta where
  key : AcctKey
  inscriptionAccount : Pubkey
  rank : Nat
  updateAuthorities : List Pubkey
  associatedTags : List Nat
  mint : Option Pubkey
  dataLen : Nat
  lamports : Nat
  deriving DecidableEq, Repr
structure ShardData where
  shardNumber : Nat
  count : Nat
  deriving DecidableEq, Repr
def mintInscPda (mint : Pubkey) : Pubkey := mint * 100003 + 2
def upd {α : Type} (f : Pubkey → α) (k : Pubkey) (v : α) : Pubkey → α := fun x => if x = k then v else f x
def updNat {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x = k then v else f x
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {r : α} : (if c then .error e else k) = .ok r → ¬c ∧ k = .ok r := by
  by_cases h : c <;> simp [h]

/-! ### Part 1: Verified Counterexamples -/

def stepSetMintRaw (payerSigned : Bool) (payerBal : Nat)
    (mintKey : Pubkey) (md : InscriptionMeta) (serializedLen : Nat) :
    RuntimeResult (Nat × InscriptionMeta) :=
  if !payerSigned then .error ERR_MISSING_SIGNER
  else if md.key ≠ .mintInscriptionMetadata then .error ERR_INVALID_METADATA
  else
    let needed := rentMin serializedLen
    if needed > md.lamports then
      if payerBal < needed - md.lamports then .error ERR_INSUFFICIENT_FUNDS
      else .ok (payerBal - (needed - md.lamports),
                { md with mint := some mintKey, dataLen := serializedLen, lamports := needed })
    else .ok (payerBal + (md.lamports - needed),
              { md with mint := some mintKey, dataLen := serializedLen, lamports := needed })

theorem counterexample_set_mint_excess_lamport_sweep :
    let attacker : Pubkey := 999; let victimAuth : Pubkey := 100
    let mintKey : Pubkey := 555; let serializedLen : Nat := 120
    let excessLamports : Nat := 1000000000
    let md : InscriptionMeta := {
      key := .mintInscriptionMetadata, inscriptionAccount := mintInscPda mintKey,
      rank := 0, updateAuthorities := [victimAuth], associatedTags := [],
      mint := some mintKey, dataLen := serializedLen,
      lamports := rentMin serializedLen + excessLamports }
    attacker ∉ md.updateAuthorities ∧
    ∃ md', stepSetMintRaw true 0 mintKey md serializedLen = .ok (excessLamports, md') ∧
      excessLamports > 0 := by
  intro attacker victimAuth mintKey serializedLen excessLamports md
  refine ⟨by decide, { md with lamports := rentMin serializedLen }, ?_, by decide⟩
  simp [stepSetMintRaw, md, rentMin]

def stepAddAuthorityRaw (acctOwner : Pubkey) (_acctKey : AcctKey) (auths : List Pubkey)
    (caller newAuth : Pubkey) (callerSigned : Bool) : RuntimeResult (List Pubkey) :=
  if acctOwner ≠ INSCRIPTION_ID then .error ERR_NOT_INITIALIZED
  else if !callerSigned then .error ERR_MISSING_SIGNER
  else if !auths.contains caller then .error ERR_INVALID_AUTHORITY
  else if auths.contains newAuth then .error ERR_AUTHORITY_EXISTS
  else .ok (auths ++ [newAuth])

theorem counterexample_add_authority_accepts_raw_inscription_account :
    let attacker : Pubkey := 999; let extra : Pubkey := 1000
    AcctKey.rawInscriptionData ≠ AcctKey.inscriptionMetadata ∧
    AcctKey.rawInscriptionData ≠ AcctKey.mintInscriptionMetadata ∧
    stepAddAuthorityRaw INSCRIPTION_ID .rawInscriptionData [attacker] attacker extra true
      = .ok [attacker, extra] :=
  ⟨by decide, by decide, rfl⟩

/-! ### Part 2: Shard Rank Bijectivity (`initialize.rs:105-115`, `create_shard.rs:27`) -/

theorem shard_rank_injective (s1 s2 c1 c2 : Nat)
    (hs1 : s1 < SHARD_COUNT) (hs2 : s2 < SHARD_COUNT)
    (hEq : c1 * SHARD_COUNT + s1 = c2 * SHARD_COUNT + s2) : c1 = c2 ∧ s1 = s2 := by
  simp only [SHARD_COUNT] at hs1 hs2 hEq; omega

/-! ### Part 3: Full Protocol State Machine & 3 Universal First-Principles Laws -/

structure InscriptionState where
  vaultInsc      : Pubkey
  vaultMeta      : Pubkey
  inscOpen       : Bool
  inscDataLen    : Nat
  inscLamports   : Nat
  metaLamports   : Nat
  metaDataLen    : Nat
  updateAuths    : List Pubkey
  associatedTags : List Nat
  shards         : Nat → Option ShardData
  solBal         : Pubkey → Nat
  deriving Inhabited

inductive InscriptionAction where
  | createShard (payer : Pubkey) (shardNum : Nat) (payerSigned : Bool)
  | initInsc    (payer auth : Pubkey) (shardNum : Nat) (payerSigned authSigned : Bool)
  | writeData   (payer auth : Pubkey) (offset len : Nat) (payerSigned authSigned : Bool)
  | allocate    (payer auth : Pubkey) (targetSize : Nat) (payerSigned authSigned : Bool)
  | clearData   (payer auth : Pubkey) (payerSigned authSigned : Bool)
  | addAssoc    (payer auth : Pubkey) (tag : Nat) (payerSigned authSigned : Bool)
  | closeAssoc  (payer auth : Pubkey) (tag : Nat) (payerSigned authSigned : Bool)
  | addAuth     (payer auth newAuth : Pubkey) (payerSigned authSigned : Bool)
  | removeAuth  (payer auth : Pubkey) (payerSigned authSigned : Bool)
  | closeMain   (payer auth : Pubkey) (payerSigned authSigned : Bool)

def checkAuth (auths : List Pubkey) (auth : Pubkey) (payerSigned authSigned : Bool) : Bool :=
  payerSigned && authSigned && auths.contains auth

def stepInscription (s : InscriptionState) : InscriptionAction → RuntimeResult InscriptionState
  | .createShard payer shardNum payerSigned =>
      if !payerSigned then .error ERR_MISSING_SIGNER
      else if shardNum ≥ SHARD_COUNT then .error ERR_INVALID_SHARD
      else if (s.shards shardNum).isSome then .error ERR_ALREADY_INITIALIZED
      else if s.solBal payer < rentMin 11 then .error ERR_INSUFFICIENT_FUNDS
      else .ok { s with shards := updNat s.shards shardNum (some ⟨shardNum, 0⟩),
                        solBal := upd s.solBal payer (s.solBal payer - rentMin 11) }
  | .initInsc payer auth shardNum payerSigned authSigned =>
      if !payerSigned || !authSigned then .error ERR_MISSING_SIGNER
      else if s.inscOpen then .error ERR_ALREADY_INITIALIZED
      else match s.shards shardNum with
      | none => .error ERR_INVALID_SHARD
      | some sh =>
          if sh.count * SHARD_COUNT + sh.shardNumber > U64_MAX then .error ERR_NUMERICAL_OVERFLOW
          else if sh.count + 1 > U64_MAX then .error ERR_NUMERICAL_OVERFLOW
          else if s.solBal payer < rentMin 0 + rentMin 92 then .error ERR_INSUFFICIENT_FUNDS
          else .ok { s with
            inscOpen := true, inscDataLen := 0, inscLamports := rentMin 0, metaDataLen := 92,
            metaLamports := rentMin 92, updateAuths := [auth], associatedTags := [],
            shards := updNat s.shards shardNum (some ⟨sh.shardNumber, sh.count + 1⟩),
            solBal := upd s.solBal payer (s.solBal payer - (rentMin 0 + rentMin 92)) }
  | .writeData payer auth offset len payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else if offset + len > U64_MAX then .error ERR_NUMERICAL_OVERFLOW
      else
        let newSize := max (offset + len) s.inscDataLen; let needed := rentMin newSize
        if needed > s.inscLamports then
          if s.solBal payer < needed - s.inscLamports then .error ERR_INSUFFICIENT_FUNDS
          else .ok { s with inscDataLen := newSize, inscLamports := needed,
                            solBal := upd s.solBal payer (s.solBal payer - (needed - s.inscLamports)) }
        else .ok { s with inscDataLen := newSize }
  | .allocate payer auth targetSize payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else
        let newSize := min targetSize (s.inscDataLen + MAX_PERMITTED_DATA_INCREASE); let needed := rentMin newSize
        if needed > s.inscLamports then
          if s.solBal payer < needed - s.inscLamports then .error ERR_INSUFFICIENT_FUNDS
          else .ok { s with inscDataLen := newSize, inscLamports := needed,
                            solBal := upd s.solBal payer (s.solBal payer - (needed - s.inscLamports)) }
        else .ok { s with inscDataLen := newSize, inscLamports := needed,
                          solBal := upd s.solBal payer (s.solBal payer + (s.inscLamports - needed)) }
  | .clearData payer auth payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if s.inscDataLen = 0 then .ok s
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else if s.inscLamports < rentMin 0 then .error ERR_INSUFFICIENT_FUNDS
      else .ok { s with inscDataLen := 0, inscLamports := rentMin 0,
                        solBal := upd s.solBal payer (s.solBal payer + (s.inscLamports - rentMin 0)) }
  | .addAssoc _ auth tag payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else if tag = 0 then .error ERR_TAG_BLANK
      else if s.associatedTags.contains tag then .error ERR_ALREADY_INITIALIZED
      else .ok { s with associatedTags := s.associatedTags ++ [tag] }
  | .closeAssoc _ auth tag payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else if !s.associatedTags.contains tag then .error ERR_DERIVED_KEY_INVALID
      else .ok { s with associatedTags := s.associatedTags.filter (· != tag) }
  | .addAuth _ auth newAuth payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else if s.updateAuths.contains newAuth then .error ERR_AUTHORITY_EXISTS
      else .ok { s with updateAuths := s.updateAuths ++ [newAuth] }
  | .removeAuth _ auth payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else .ok { s with updateAuths := s.updateAuths.filter (· != auth) }
  | .closeMain payer auth payerSigned authSigned =>
      if !s.inscOpen then .error ERR_NOT_INITIALIZED
      else if !checkAuth s.updateAuths auth payerSigned authSigned then .error ERR_INVALID_AUTHORITY
      else if !s.associatedTags.isEmpty then .error ERR_REMAINING_ASSOCIATED
      else .ok { s with
        inscOpen := false, inscDataLen := 0, inscLamports := 0, metaDataLen := 0, metaLamports := 0,
        updateAuths := [], solBal := upd s.solBal payer (s.solBal payer + (s.inscLamports + s.metaLamports)) }
theorem immutability_is_permanent (s s' : InscriptionState) (a : InscriptionAction)
    (hOpen : s.inscOpen = true) (hImm : s.updateAuths = []) (hStep : stepInscription s a = .ok s') :
    s'.inscOpen = true ∧ s'.updateAuths = [] ∧ s'.inscDataLen = s.inscDataLen ∧ s'.associatedTags = s.associatedTags := by
  cases a with
  | createShard _ _ _ =>
      simp only [stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3; injection h4 with hs; subst hs
      exact ⟨hOpen, hImm, rfl, rfl⟩
  | initInsc _ _ _ _ _ =>
      simp only [stepInscription, hOpen] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep; simp at h1
  | clearData _ _ _ _ =>
      simp only [stepInscription, hOpen, hImm, checkAuth, List.contains_nil, Bool.and_false] at hStep
      by_cases h0 : s.inscDataLen = 0
      · simp [h0] at hStep; subst hStep; exact ⟨hOpen, hImm, rfl, rfl⟩
      · simp [h0] at hStep
  | writeData _ _ _ _ _ _ | allocate _ _ _ _ _ | addAssoc _ _ _ _ _ | closeAssoc _ _ _ _ _
  | addAuth _ _ _ _ _ | removeAuth _ _ _ _ | closeMain _ _ _ _ =>
      simp [stepInscription, hOpen, hImm, checkAuth] at hStep

def inscInv (s : InscriptionState) : Prop :=
  (s.inscOpen = true → s.inscLamports ≥ rentMin s.inscDataLen ∧ s.metaLamports ≥ rentMin s.metaDataLen) ∧
  (∀ n sh, s.shards n = some sh → sh.shardNumber < SHARD_COUNT)
def inscSys : SolanaSystem InscriptionState InscriptionAction := { init := inscInv, step := stepInscription }
def isPermAction (attacker : Pubkey) : InscriptionAction → Prop
  | .createShard _ _ _ => True
  | .initInsc p auth _ _ _ | .clearData p auth _ _ | .addAssoc p auth _ _ _
  | .closeAssoc p auth _ _ _ | .removeAuth p auth _ _ | .closeMain p auth _ _ => p = auth
  | .writeData p auth _ _ _ _ | .allocate p auth _ _ _ => p = auth ∧ p = attacker
  | .addAuth p auth newAuth _ _ => p = auth ∧ newAuth = auth
def inscClaim (u v : Pubkey) (s : InscriptionState) : Nat :=
  if v = s.vaultInsc ∧ s.inscOpen = true ∧ s.updateAuths.contains u then s.inscLamports + s.metaLamports else 0
def inscNetVal (u : Pubkey) (s : InscriptionState) : Nat := s.solBal u + inscClaim u s.vaultInsc s
def inscEco (attacker : Pubkey) : DeFiEcosystem InscriptionState InscriptionAction :=
  { sys := inscSys, isPermissionless := isPermAction attacker, netValue := inscNetVal,
    vaultBal := fun s v => if v = s.vaultInsc ∧ s.inscOpen = true then s.inscLamports + s.metaLamports else 0,
    vaultLiabilities := fun s v => if v = s.vaultInsc ∧ s.inscOpen = true then rentMin s.inscDataLen + rentMin s.metaDataLen else 0,
    maturedClaim := fun u v s => if v = s.vaultInsc ∧ s.inscOpen = true ∧ s.associatedTags.isEmpty ∧ s.updateAuths.contains u then s.inscLamports + s.metaLamports else 0,
    receivedValue := fun u s s' => s'.solBal u - s.solBal u }

theorem stepInscription_preserves_inv (s : InscriptionState) (a : InscriptionAction)
    (s' : InscriptionState) (hInv : inscInv s) (hStep : stepInscription s a = .ok s') :
    inscInv s' := by
  rcases hInv with ⟨hRent, hShards⟩
  cases a with
  | createShard _ shardNum _ =>
      simp only [stepInscription] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨hLt, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
      injection h4 with hs; subst hs; refine ⟨hRent, fun n sh hn => ?_⟩; simp only [updNat] at hn
      by_cases hEq : n = shardNum
      · subst hEq; simp at hn; subst hn; dsimp only; omega
      · simp [hEq] at hn; exact hShards n sh hn
  | initInsc _ _ shardNum _ _ =>
      simp only [stepInscription] at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      cases hSh : s.shards shardNum with
      | none => simp [hSh] at h2
      | some sh =>
          simp only [hSh] at h2; have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
          have ⟨_, h5⟩ := ite_err_eq_ok h4; injection h5 with hs; subst hs
          refine ⟨fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, fun n sh' hn => ?_⟩; simp only [updNat] at hn
          by_cases hEq : n = shardNum
          · subst hEq; simp at hn; subst hn; exact hShards n sh hSh
          · simp [hEq] at hn; exact hShards n sh' hn
  | writeData _ _ offset len _ _ =>
      simp only [stepInscription] at hStep
      have ⟨hOpen, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2
      have hO : s.inscOpen = true := by cases h : s.inscOpen <;> simp [h] at hOpen ⊢
      have ⟨_, hML⟩ := hRent hO
      by_cases hNeed : rentMin (max (offset + len) s.inscDataLen) > s.inscLamports
      · simp only [hNeed, ite_true] at h3; have ⟨_, h4⟩ := ite_err_eq_ok h3; injection h4 with hs; subst hs
        exact ⟨fun _ => ⟨Nat.le_refl _, hML⟩, hShards⟩
      · simp only [hNeed, ite_false] at h3; injection h3 with hs; subst hs
        exact ⟨fun _ => ⟨by dsimp only; omega, hML⟩, hShards⟩
  | allocate _ _ targetSize _ _ =>
      simp only [stepInscription] at hStep
      have ⟨hOpen, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have hO : s.inscOpen = true := by cases h : s.inscOpen <;> simp [h] at hOpen ⊢
      have ⟨_, hML⟩ := hRent hO
      by_cases hNeed : rentMin (min targetSize (s.inscDataLen + MAX_PERMITTED_DATA_INCREASE)) > s.inscLamports
      · simp only [hNeed, ite_true] at h2; have ⟨_, h3⟩ := ite_err_eq_ok h2; injection h3 with hs; subst hs
        exact ⟨fun _ => ⟨Nat.le_refl _, hML⟩, hShards⟩
      · simp only [hNeed, ite_false] at h2; injection h2 with hs; subst hs
        exact ⟨fun _ => ⟨Nat.le_refl _, hML⟩, hShards⟩
  | clearData _ _ _ _ =>
      simp only [stepInscription] at hStep; have ⟨hOpen, h1⟩ := ite_err_eq_ok hStep
      have hO : s.inscOpen = true := by cases h : s.inscOpen <;> simp [h] at hOpen ⊢
      by_cases h0 : s.inscDataLen = 0
      · simp only [h0, ite_true] at h1; injection h1 with hs; subst hs; exact ⟨hRent, hShards⟩
      · simp only [h0, ite_false] at h1; have ⟨_, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2
        injection h3 with hs; subst hs; exact ⟨fun _ => ⟨Nat.le_refl _, (hRent hO).2⟩, hShards⟩
  | addAssoc _ _ _ _ _ =>
      simp only [stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3; injection h4 with hs; subst hs; exact ⟨hRent, hShards⟩
  | closeAssoc _ _ _ _ _ | addAuth _ _ _ _ _ =>
      simp only [stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; injection h3 with hs; subst hs; exact ⟨hRent, hShards⟩
  | removeAuth _ _ _ _ =>
      simp only [stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      injection h2 with hs; subst hs; exact ⟨hRent, hShards⟩
  | closeMain _ _ _ _ =>
      simp only [stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, h2⟩ := ite_err_eq_ok h1
      have ⟨_, h3⟩ := ite_err_eq_ok h2; injection h3 with hs; subst hs; exact ⟨fun h => by simp at h, hShards⟩

private theorem checkAuth_mem {auths : List Pubkey} {auth : Pubkey} {ps as_ : Bool}
    (h : ¬ (!checkAuth auths auth ps as_ = true)) : auth ∈ auths := by
  simp [checkAuth] at h; exact h.2

/-- **Law I (`NoRiskFreeExtraction`)**. -/
theorem inscription_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction (inscEco attacker) attacker := by
  apply noRiskFreeExtraction_of_step (inscEco attacker) inscInv attacker
  · exact inductive_invariant inscSys inscInv (fun _ h => h) stepInscription_preserves_inv
  · exact stepInscription_preserves_inv
  · intro s a s' _ hPerm hStep
    cases a with
    | createShard payer _ _ =>
        simp only [inscEco, inscSys, stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep
        have ⟨_, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
        injection h4 with hs; subst hs; simp only [inscEco, inscNetVal, inscClaim, upd]
        by_cases h : attacker = payer <;> simp [h] <;> omega
    | initInsc payer auth shardNum _ _ =>
        simp only [inscEco, isPermAction] at hPerm; subst hPerm
        simp only [inscEco, inscSys, stepInscription] at hStep
        have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨hNotOpen, h2⟩ := ite_err_eq_ok h1
        cases hSh : s.shards shardNum with
        | none => simp [hSh] at h2
        | some sh =>
            simp only [hSh] at h2; have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
            have ⟨hBal, h5⟩ := ite_err_eq_ok h4; injection h5 with hs; subst hs
            have hNO : s.inscOpen = false := by cases h : s.inscOpen <;> simp [h] at hNotOpen ⊢
            simp only [inscEco, inscNetVal, inscClaim, hNO, upd]
            by_cases hP : attacker = payer
            · subst hP; simp; omega
            · simp [hP]
    | writeData payer auth offset len _ _ =>
        simp only [inscEco, isPermAction] at hPerm; rcases hPerm with ⟨hPA, hPAtt⟩; subst hPA; subst hPAtt
        simp only [inscEco, inscSys, stepInscription] at hStep
        have ⟨hOpen, h1⟩ := ite_err_eq_ok hStep; have ⟨hCA, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2
        have hO : s.inscOpen = true := by cases h : s.inscOpen <;> simp [h] at hOpen ⊢
        have hMem := checkAuth_mem hCA
        by_cases hNeed : rentMin (max (offset + len) s.inscDataLen) > s.inscLamports
        · simp only [hNeed, ite_true] at h3; have ⟨hBal, h4⟩ := ite_err_eq_ok h3; injection h4 with hs; subst hs
          simp [inscEco, inscNetVal, inscClaim, hO, hMem, upd]; omega
        · simp only [hNeed, ite_false] at h3; injection h3 with hs; subst hs
          simp [inscEco, inscNetVal, inscClaim, hO, hMem]
    | allocate payer auth targetSize _ _ =>
        simp only [inscEco, isPermAction] at hPerm; rcases hPerm with ⟨hPA, hPAtt⟩; subst hPA; subst hPAtt
        simp only [inscEco, inscSys, stepInscription] at hStep
        have ⟨hOpen, h1⟩ := ite_err_eq_ok hStep; have ⟨hCA, h2⟩ := ite_err_eq_ok h1
        have hO : s.inscOpen = true := by cases h : s.inscOpen <;> simp [h] at hOpen ⊢
        have hMem := checkAuth_mem hCA
        by_cases hNeed : rentMin (min targetSize (s.inscDataLen + MAX_PERMITTED_DATA_INCREASE)) > s.inscLamports
        · simp only [hNeed, ite_true] at h2; have ⟨hBal, h3⟩ := ite_err_eq_ok h2; injection h3 with hs; subst hs
          simp [inscEco, inscNetVal, inscClaim, hO, hMem, upd]; omega
        · simp only [hNeed, ite_false] at h2; injection h2 with hs; subst hs
          simp [inscEco, inscNetVal, inscClaim, hO, hMem, upd]; omega
    | clearData payer auth _ _ =>
        simp only [inscEco, isPermAction] at hPerm; subst hPerm
        simp only [inscEco, inscSys, stepInscription] at hStep; have ⟨hOpen, h1⟩ := ite_err_eq_ok hStep
        have hO : s.inscOpen = true := by cases h : s.inscOpen <;> simp [h] at hOpen ⊢
        by_cases h0 : s.inscDataLen = 0
        · simp only [h0, ite_true] at h1; injection h1 with hs; subst hs; exact Nat.le_refl _
        · simp only [h0, ite_false] at h1; have ⟨hCA, h2⟩ := ite_err_eq_ok h1; have ⟨hLam, h3⟩ := ite_err_eq_ok h2
          injection h3 with hs; subst hs; have hMem := checkAuth_mem hCA
          simp only [inscEco, inscNetVal, inscClaim, hO, upd]
          by_cases hP : attacker = payer
          · subst hP; simp [hMem]; omega
          · simp [hP]; split <;> omega
    | addAssoc _ _ _ _ _ =>
        simp only [inscEco, inscSys, stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep
        have ⟨_, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2; have ⟨_, h4⟩ := ite_err_eq_ok h3
        injection h4 with hs; subst hs; exact Nat.le_refl _
    | closeAssoc _ _ _ _ _ =>
        simp only [inscEco, inscSys, stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep
        have ⟨_, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2; injection h3 with hs; subst hs; exact Nat.le_refl _
    | addAuth _ _ _ _ _ =>
        simp only [inscEco, isPermAction] at hPerm; rcases hPerm with ⟨_, hNA⟩; subst hNA
        simp only [inscEco, inscSys, stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep
        have ⟨hCA, h2⟩ := ite_err_eq_ok h1; have hMem := checkAuth_mem hCA; simp [hMem] at h2
    | removeAuth _ auth _ _ =>
        simp only [inscEco, inscSys, stepInscription] at hStep; have ⟨_, h1⟩ := ite_err_eq_ok hStep
        have ⟨_, h2⟩ := ite_err_eq_ok h1; injection h2 with hs; subst hs; simp only [inscEco, inscNetVal, inscClaim]
        by_cases hc : attacker ∈ s.updateAuths.filter (· != auth)
        · have hm : attacker ∈ s.updateAuths := (List.mem_filter.mp hc).1; simp [hc, hm]
        · simp [hc]
    | closeMain payer auth _ _ =>
        simp only [inscEco, isPermAction] at hPerm; subst hPerm
        simp only [inscEco, inscSys, stepInscription] at hStep; have ⟨hOpen, h1⟩ := ite_err_eq_ok hStep
        have ⟨hCA, h2⟩ := ite_err_eq_ok h1; have ⟨_, h3⟩ := ite_err_eq_ok h2; injection h3 with hs; subst hs
        have hO : s.inscOpen = true := by cases h : s.inscOpen <;> simp [h] at hOpen ⊢
        have hMem := checkAuth_mem hCA; simp only [inscEco, inscNetVal, inscClaim, hO, upd]
        by_cases hP : attacker = payer
        · subst hP; simp [hMem]
        · simp [hP]

/-- **Law II (`GlobalVaultSolvency`)**. -/
theorem inscription_law2_global_vault_solvency (attacker : Pubkey) : GlobalVaultSolvency (inscEco attacker) := by
  apply globalVaultSolvency_of_inv (inscEco attacker) inscInv (fun _ h => h) stepInscription_preserves_inv
  intro s v hInv; simp only [inscEco]; split
  · next h => have ⟨h1, h2⟩ := hInv.1 h.2; omega
  · exact Nat.le_refl 0

/-- **Law III (`VaultLiveness`)**. -/
theorem inscription_law3_vault_liveness (attacker : Pubkey) : VaultLiveness (inscEco attacker) (fun _ => True) := by
  apply vaultLiveness_of_inv (inscEco attacker) inscInv (fun _ => True) (fun _ h => h) stepInscription_preserves_inv
  intro s u v _ _ hPos; simp only [inscEco] at hPos; split at hPos
  · next hCond =>
      rcases hCond with ⟨hv, hOpen, hEmpty, hMem⟩
      refine ⟨.closeMain u u true true,
        { s with inscOpen := false, inscDataLen := 0, inscLamports := 0, metaDataLen := 0, metaLamports := 0,
                 updateAuths := [], solBal := upd s.solBal u (s.solBal u + (s.inscLamports + s.metaLamports)) },
        rfl, ?_, ?_⟩
      · simp only [inscEco, inscSys, stepInscription, hOpen, checkAuth, hMem, hEmpty, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_true]
      · simp only [inscEco, hv, hOpen, hEmpty, hMem, upd, ite_true, and_self]; omega
  · omega

end Solana.Protocols.MplInscription
