/-
  Solana/Protocols/SplTokenMetaGroup/Global.lean — First-Principles Verification of
  SPL Token Metadata (`solana-program/token-metadata`) & SPL Token Group (`solana-program/token-group`).
  Instantiates Law I (`NoRiskFreeExtraction`), Law II (`GlobalVaultSolvency`), and
  Law III (`VaultLiveness`) via wrapper-free `compose2`, plus 4 concrete counterexamples.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SplTokenMetaGroup
open Solana.Runtime Solana.Ecosystem.FirstPrinciples
/-! ### 1. Constants, Error Codes & State (`error.rs`, `state.rs`) -/
def U64_MAX : Nat := 18446744073709551615
def ERR_META_INCORRECT_MINT_AUTH   : Nat := 901952959
def ERR_META_INCORRECT_UPDATE_AUTH : Nat := 901952960
def ERR_META_IMMUTABLE             : Nat := 901952961
def ERR_META_KEY_NOT_FOUND         : Nat := 901952962
def ERR_GRP_SIZE_EXCEEDS_NEW_MAX   : Nat := 3406457176
def ERR_GRP_SIZE_EXCEEDS_MAX       : Nat := 3406457177
def ERR_GRP_IMMUTABLE              : Nat := 3406457178
def ERR_GRP_INCORRECT_MINT_AUTH    : Nat := 3406457179
def ERR_GRP_INCORRECT_UPDATE_AUTH  : Nat := 3406457180
def ERR_GRP_MEMBER_IS_GROUP        : Nat := 3406457181
inductive MetaField where | name | symbol | uri | key (k : String) deriving DecidableEq, Repr, Inhabited
structure MintAccount where
  ownerProg : Pubkey
  initialized : Bool
  mintAuthority : Option Pubkey
  deriving DecidableEq, Repr, Inhabited
structure TokenMetadata where
  updateAuthority : Option Pubkey
  mint : Pubkey
  name : String
  symbol : String
  uri : String
  additionalMetadata : List (String × String)
  deriving DecidableEq, Repr, Inhabited
structure TokenGroup where
  updateAuthority : Option Pubkey
  mint : Pubkey
  size : Nat
  maxSize : Nat
  deriving DecidableEq, Repr, Inhabited
structure TokenGroupMember where
  mint : Pubkey
  group : Pubkey
  memberNumber : Nat
  deriving DecidableEq, Repr, Inhabited
structure TlvAccount where
  ownerProg : Pubkey
  lamports : Nat
  space : Nat
  metadata : Option TokenMetadata
  group : Option TokenGroup
  member : Option TokenGroupMember
  deriving DecidableEq, Repr, Inhabited
structure MetaGroupWorld where
  metaProg : Pubkey
  groupProg : Pubkey
  accounts : Pubkey → TlvAccount
  mints : Pubkey → MintAccount
  wallets : Pubkey → Nat
  rentMin : Nat → Nat
  lastReturnLen : Option Nat
def MetaGroupWorld.setAcc (s : MetaGroupWorld) (pk : Pubkey) (acc : TlvAccount) : MetaGroupWorld :=
  { s with accounts := fun k => if k = pk then acc else s.accounts k }

/-! ### 2. Pure Helpers (`state.rs`, `check_update_authority`) -/
def setKeyValue : List (String × String) → String → String → List (String × String)
  | [], nk, nv => [(nk, nv)]
  | (k, v) :: rest, nk, nv => if k = nk then (k, nv) :: rest else (k, v) :: setKeyValue rest nk nv
def TokenMetadata.updateField (m : TokenMetadata) : MetaField → String → TokenMetadata
  | .name, val => { m with name := val } | .symbol, val => { m with symbol := val }
  | .uri, val  => { m with uri := val }  | .key k, val  => { m with additionalMetadata := setKeyValue m.additionalMetadata k val }
def removeKeyAux : List (String × String) → String → Bool × List (String × String)
  | [], _ => (false, [])
  | (k, v) :: rest, key => let (f, r') := removeKeyAux rest key; if k = key then (true, r') else (f, (k, v) :: r')
def kvPackedLen : List (String × String) → Nat
  | [] => 0 | (k, v) :: rest => 8 + k.length + v.length + kvPackedLen rest
def TokenMetadata.packedLen (m : TokenMetadata) : Nat :=
  76 + m.name.length + m.symbol.length + m.uri.length + kvPackedLen m.additionalMetadata
def TokenMetadata.tlvSize (m : TokenMetadata) : Nat := 12 + m.packedLen
def getSliceLen (dataLen : Nat) (startOpt endOpt : Option Nat) : Option Nat :=
  let st := startOpt.getD 0; let en := endOpt.getD dataLen
  if st ≤ en && en ≤ dataLen then some (en - st) else none
def TlvAccount.hasAnyTlv (a : TlvAccount) : Bool := a.metadata.isSome || a.group.isSome || a.member.isSome
def KeysUnique : List (String × String) → Prop
  | [] => True | (k, _) :: rest => (∀ p ∈ rest, p.1 ≠ k) ∧ KeysUnique rest

def checkUpdateAuth (auth : Pubkey) (signed : Bool) (expected : Option Pubkey) (errImm errWrong : Nat) : RuntimeResult Unit :=
  if !signed then .error (.ProgramError 3)
  else match expected with
  | none => .error (.ProgramError errImm)
  | some exp => if exp ≠ auth then .error (.ProgramError errWrong) else .ok ()

def withMetaAuth (s : MetaGroupWorld) (metaPk auth : Pubkey) (signed : Bool)
    (k : TlvAccount → TokenMetadata → RuntimeResult MetaGroupWorld) : RuntimeResult MetaGroupWorld :=
  let acc := s.accounts metaPk
  if acc.ownerProg ≠ s.metaProg then .error (.ProgramError 2)
  else match acc.metadata with
  | none => .error (.ProgramError 8)
  | some tm =>
    match checkUpdateAuth auth signed tm.updateAuthority ERR_META_IMMUTABLE ERR_META_INCORRECT_UPDATE_AUTH with
    | .error e => .error e | .ok () => k acc tm

def withGroupAuth (s : MetaGroupWorld) (groupPk auth : Pubkey) (signed : Bool)
    (k : TlvAccount → TokenGroup → RuntimeResult MetaGroupWorld) : RuntimeResult MetaGroupWorld :=
  let acc := s.accounts groupPk
  if acc.ownerProg ≠ s.groupProg then .error (.ProgramError 2)
  else match acc.group with
  | none => .error (.ProgramError 8)
  | some grp =>
    match checkUpdateAuth auth signed grp.updateAuthority ERR_GRP_IMMUTABLE ERR_GRP_INCORRECT_UPDATE_AUTH with
    | .error e => .error e | .ok () => k acc grp

/-! ### 3. Actions & 1:1 Verbatim Transition Functions (`processor.rs`) -/
inductive MetaAction where
  | initMeta (metaPk updateAuth mintPk mintAuth : Pubkey) (mintAuthSigned : Bool) (name symbol uri : String)
  | updateField (metaPk updateAuth : Pubkey) (updateAuthSigned : Bool) (field : MetaField) (value : String)
  | removeKey (metaPk updateAuth : Pubkey) (updateAuthSigned : Bool) (key : String) (idempotent : Bool)
  | updateAuthority (metaPk currentAuth : Pubkey) (currentAuthSigned : Bool) (newAuth : Option Pubkey)
  | emit (metaPk : Pubkey) (startOpt endOpt : Option Nat)
  deriving DecidableEq, Repr

inductive GroupAction where
  | initializeGroup (groupPk mintPk mintAuth : Pubkey) (mintAuthSigned : Bool) (updateAuth : Option Pubkey) (maxSize : Nat)
  | updateGroupMaxSize (groupPk updateAuth : Pubkey) (updateAuthSigned : Bool) (newMaxSize : Nat)
  | updateGroupAuthority (groupPk currentAuth : Pubkey) (currentAuthSigned : Bool) (newAuth : Option Pubkey)
  | initializeMember (memberPk memberMintPk memberMintAuth groupPk groupUpdateAuth : Pubkey) (mSig gSig : Bool)
  deriving DecidableEq, Repr

/-- `spl-token-metadata/program/src/processor.rs:45-93` (no `mintPk` owner check at 59-63). -/
def stepMetaInitialize (s : MetaGroupWorld) (metaPk updateAuth mintPk mintAuth : Pubkey)
    (mintAuthSigned : Bool) (name symbol uri : String) : RuntimeResult MetaGroupWorld :=
  let mintAcc := s.mints mintPk; let acc := s.accounts metaPk
  if !mintAcc.initialized then .error (.ProgramError 4)
  else if !mintAuthSigned then .error (.ProgramError 3)
  else if mintAcc.mintAuthority ≠ some mintAuth then .error (.ProgramError ERR_META_INCORRECT_MINT_AUTH)
  else if updateAuth = SYSTEM_PROGRAM_ID then .error (.ProgramError 1)
  else if acc.ownerProg ≠ s.metaProg then .error (.ProgramError 2)
  else if acc.metadata.isSome then .error (.ProgramError 7)
  else
    let tm : TokenMetadata := ⟨some updateAuth, mintPk, name, symbol, uri, []⟩
    if acc.space < tm.tlvSize then .error (.ProgramError 9)
    else if acc.lamports < s.rentMin acc.space then .error (.ProgramError 6)
    else .ok (s.setAcc metaPk { acc with metadata := some tm })

/-- `spl-token-metadata/program/src/processor.rs:96-196`. -/
def stepMetaUpdateField (s : MetaGroupWorld) (metaPk updateAuth : Pubkey) (signed : Bool)
    (field : MetaField) (value : String) : RuntimeResult MetaGroupWorld :=
  withMetaAuth s metaPk updateAuth signed fun acc tm =>
    let tm' := tm.updateField field value; let newSpace := tm'.tlvSize
    if acc.lamports < s.rentMin newSpace then .error (.ProgramError 6)
    else .ok (s.setAcc metaPk { acc with space := newSpace, metadata := some tm' })

def stepMetaRemoveKey (s : MetaGroupWorld) (metaPk updateAuth : Pubkey) (signed : Bool)
    (key : String) (idempotent : Bool) : RuntimeResult MetaGroupWorld :=
  withMetaAuth s metaPk updateAuth signed fun acc tm =>
    let (found, kvs') := removeKeyAux tm.additionalMetadata key
    if !found && !idempotent then .error (.ProgramError ERR_META_KEY_NOT_FOUND)
    else
      let tm' := { tm with additionalMetadata := kvs' }; let newSpace := tm'.tlvSize
      if acc.lamports < s.rentMin newSpace then .error (.ProgramError 6)
      else .ok (s.setAcc metaPk { acc with space := newSpace, metadata := some tm' })

def stepMetaUpdateAuthority (s : MetaGroupWorld) (metaPk currentAuth : Pubkey)
    (signed : Bool) (newAuth : Option Pubkey) : RuntimeResult MetaGroupWorld :=
  withMetaAuth s metaPk currentAuth signed fun acc tm =>
    .ok (s.setAcc metaPk { acc with metadata := some { tm with updateAuthority := newAuth } })

def stepMetaEmit (s : MetaGroupWorld) (metaPk : Pubkey) (startOpt endOpt : Option Nat) : RuntimeResult MetaGroupWorld :=
  let acc := s.accounts metaPk
  if acc.ownerProg ≠ s.metaProg then .error (.ProgramError 2)
  else match acc.metadata with
  | none => .error (.ProgramError 8)
  | some tm => .ok { s with lastReturnLen := (getSliceLen tm.packedLen startOpt endOpt).or s.lastReturnLen }

def stepMeta (s : MetaGroupWorld) : MetaAction → RuntimeResult MetaGroupWorld
  | .initMeta mp ua mpk ma sig n sym u => stepMetaInitialize s mp ua mpk ma sig n sym u
  | .updateField mp ua sig f v         => stepMetaUpdateField s mp ua sig f v
  | .removeKey mp ua sig k idem        => stepMetaRemoveKey s mp ua sig k idem
  | .updateAuthority mp ca sig na      => stepMetaUpdateAuthority s mp ca sig na
  | .emit mp st en                     => stepMetaEmit s mp st en

/-- `spl-token-group/program/src/processor.rs:41-80` (no `mintPk` owner check at 59-63). -/
def stepGroupInitialize (s : MetaGroupWorld) (groupPk mintPk mintAuth : Pubkey)
    (mintAuthSigned : Bool) (updateAuth : Option Pubkey) (maxSize : Nat) : RuntimeResult MetaGroupWorld :=
  let mintAcc := s.mints mintPk; let acc := s.accounts groupPk
  if !mintAcc.initialized then .error (.ProgramError 4)
  else if !mintAuthSigned then .error (.ProgramError 3)
  else if mintAcc.mintAuthority ≠ some mintAuth then .error (.ProgramError ERR_GRP_INCORRECT_MINT_AUTH)
  else if maxSize > U64_MAX then .error (.ProgramError 1)
  else if acc.ownerProg ≠ s.groupProg then .error (.ProgramError 2)
  else if acc.group.isSome then .error (.ProgramError 7)
  else if acc.lamports < s.rentMin acc.space then .error (.ProgramError 6)
  else .ok (s.setAcc groupPk { acc with group := some ⟨updateAuth, mintPk, 0, maxSize⟩ })

/-- `spl-token-group/program/src/processor.rs:84-201` (blocks `memberPk = groupPk`, NOT 2-cycles or same-mint). -/
def stepGroupUpdateMaxSize (s : MetaGroupWorld) (groupPk updateAuth : Pubkey) (signed : Bool) (newMaxSize : Nat) : RuntimeResult MetaGroupWorld :=
  if newMaxSize > U64_MAX then .error (.ProgramError 1)
  else withGroupAuth s groupPk updateAuth signed fun acc grp =>
    if newMaxSize < grp.size then .error (.ProgramError ERR_GRP_SIZE_EXCEEDS_NEW_MAX)
    else .ok (s.setAcc groupPk { acc with group := some { grp with maxSize := newMaxSize } })

def stepGroupUpdateAuthority (s : MetaGroupWorld) (groupPk currentAuth : Pubkey) (signed : Bool) (newAuth : Option Pubkey) : RuntimeResult MetaGroupWorld :=
  withGroupAuth s groupPk currentAuth signed fun acc grp =>
    .ok (s.setAcc groupPk { acc with group := some { grp with updateAuthority := newAuth } })

def stepGroupInitializeMember (s : MetaGroupWorld) (memberPk memberMintPk memberMintAuth groupPk groupUpdateAuth : Pubkey)
    (memberMintAuthSigned groupUpdateAuthSigned : Bool) : RuntimeResult MetaGroupWorld :=
  let mMint := s.mints memberMintPk; let memAcc := s.accounts memberPk
  if !mMint.initialized then .error (.ProgramError 4)
  else if !memberMintAuthSigned then .error (.ProgramError 3)
  else if mMint.mintAuthority ≠ some memberMintAuth then .error (.ProgramError ERR_GRP_INCORRECT_MINT_AUTH)
  else if memberPk = groupPk then .error (.ProgramError ERR_GRP_MEMBER_IS_GROUP)
  else if memAcc.ownerProg ≠ s.groupProg then .error (.ProgramError 2)
  else withGroupAuth s groupPk groupUpdateAuth groupUpdateAuthSigned fun grpAcc grp =>
    if grp.size + 1 > U64_MAX then .error (.ProgramError 5)
    else if grp.size + 1 > grp.maxSize then .error (.ProgramError ERR_GRP_SIZE_EXCEEDS_MAX)
    else if memAcc.member.isSome then .error (.ProgramError 7)
    else if memAcc.lamports < s.rentMin memAcc.space then .error (.ProgramError 6)
    else
      let newSize := grp.size + 1
      let s1 := s.setAcc groupPk { grpAcc with group := some { grp with size := newSize } }
      .ok (s1.setAcc memberPk { memAcc with member := some ⟨memberMintPk, groupPk, newSize⟩ })

def stepGroup (s : MetaGroupWorld) : GroupAction → RuntimeResult MetaGroupWorld
  | .initializeGroup g m ma sig ua ms         => stepGroupInitialize s g m ma sig ua ms
  | .updateGroupMaxSize g ua sig nms          => stepGroupUpdateMaxSize s g ua sig nms
  | .updateGroupAuthority g ca sig na         => stepGroupUpdateAuthority s g ca sig na
  | .initializeMember m mm mma g gua msig gsig => stepGroupInitializeMember s m mm mma g gua msig gsig

/-! ### 4. Inductive Invariant, Wrapper-Free `compose2` Ecosystem & Proofs -/
def AccountInv (s : MetaGroupWorld) (pk : Pubkey) : Prop :=
  let a := s.accounts pk
  (a.hasAnyTlv = true → a.lamports ≥ s.rentMin a.space) ∧
  (∀ g, a.group = some g → g.size ≤ g.maxSize ∧ g.maxSize ≤ U64_MAX) ∧
  (∀ m, a.metadata = some m → KeysUnique m.additionalMetadata)
def MetaGroupInv (s : MetaGroupWorld) : Prop := ∀ pk, AccountInv s pk
def metaGroupEcosystem (initPred : MetaGroupWorld → Prop) : DeFiEcosystem MetaGroupWorld (Action2 MetaAction GroupAction) where
  sys := compose2 initPred stepMeta stepGroup; isPermissionless := fun _ => True
  netValue := fun u s => s.wallets u; vaultBal := fun s v => (s.accounts v).lamports
  vaultLiabilities := fun s v => if (s.accounts v).hasAnyTlv then s.rentMin (s.accounts v).space else 0
  maturedClaim := fun _ v s =>
    if (s.accounts v).ownerProg = s.metaProg then match (s.accounts v).metadata with | some tm => tm.packedLen | none => 0 else 0
  receivedValue := fun _ _ s' => s'.lastReturnLen.getD 0
private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))
theorem withMetaAuth_eq_ok {s s' : MetaGroupWorld} {pk auth : Pubkey} {sig : Bool}
    {k : TlvAccount → TokenMetadata → RuntimeResult MetaGroupWorld} (h : withMetaAuth s pk auth sig k = .ok s') :
    (s.accounts pk).ownerProg = s.metaProg ∧ ∃ tm, (s.accounts pk).metadata = some tm ∧ k (s.accounts pk) tm = .ok s' := by
  unfold withMetaAuth at h; dsimp only at h; esplit h
  cases hM : (s.accounts pk).metadata with
  | none => simp [hM] at h
  | some tm =>
    simp only [hM] at h
    cases hC : checkUpdateAuth auth sig tm.updateAuthority ERR_META_IMMUTABLE ERR_META_INCORRECT_UPDATE_AUTH with
    | error e => simp [hC] at h | ok u => simp only [hC] at h; exact ⟨Classical.not_not.mp (by assumption), tm, rfl, h⟩
theorem withGroupAuth_eq_ok {s s' : MetaGroupWorld} {pk auth : Pubkey} {sig : Bool}
    {k : TlvAccount → TokenGroup → RuntimeResult MetaGroupWorld} (h : withGroupAuth s pk auth sig k = .ok s') :
    (s.accounts pk).ownerProg = s.groupProg ∧ ∃ grp, (s.accounts pk).group = some grp ∧ k (s.accounts pk) grp = .ok s' := by
  unfold withGroupAuth at h; dsimp only at h; esplit h
  cases hG : (s.accounts pk).group with
  | none => simp [hG] at h
  | some grp =>
    simp only [hG] at h
    cases hC : checkUpdateAuth auth sig grp.updateAuthority ERR_GRP_IMMUTABLE ERR_GRP_INCORRECT_UPDATE_AUTH with
    | error e => simp [hC] at h | ok u => simp only [hC] at h; exact ⟨Classical.not_not.mp (by assumption), grp, rfl, h⟩
private theorem mem_setKeyValue {kvs : List (String × String)} {k v : String} {p : String × String} (hp : p ∈ setKeyValue kvs k v) : p.1 = k ∨ p ∈ kvs := by
  induction kvs with
  | nil => simp [setKeyValue] at hp; exact Or.inl (congrArg Prod.fst hp)
  | cons hd tl ih =>
    unfold setKeyValue at hp; split at hp
    · simp at hp; rcases hp with rfl | htl; exact Or.inl (by assumption); exact Or.inr (List.mem_cons_of_mem _ htl)
    · simp at hp; rcases hp with rfl | htl; exact Or.inr (List.mem_cons_self ..); rcases ih htl with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2)
private theorem keysUnique_setKeyValue {kvs : List (String × String)} (h : KeysUnique kvs) (k v : String) : KeysUnique (setKeyValue kvs k v) := by
  induction kvs with
  | nil => simp [setKeyValue, KeysUnique]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩; rcases h with ⟨hNotIn, hTl⟩; unfold setKeyValue; split
    · exact ⟨hNotIn, hTl⟩
    · rename_i hNe; refine ⟨fun p hp => ?_, ih hTl⟩
      rcases mem_setKeyValue hp with hEq | hIn; intro hBad; exact hNe (hBad.symm.trans hEq); exact hNotIn p hIn
private theorem mem_removeKeyAux {kvs : List (String × String)} {key : String} {p : String × String} (hp : p ∈ (removeKeyAux kvs key).2) : p ∈ kvs := by
  induction kvs with
  | nil => simp [removeKeyAux] at hp
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩; unfold removeKeyAux at hp; dsimp only at hp; split at hp
    · exact List.mem_cons_of_mem _ (ih hp)
    · simp at hp; rcases hp with rfl | htl; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (ih htl)
private theorem keysUnique_removeKeyAux {kvs : List (String × String)} (h : KeysUnique kvs) (key : String) : KeysUnique (removeKeyAux kvs key).2 := by
  induction kvs with
  | nil => simp [removeKeyAux, KeysUnique]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩; rcases h with ⟨hNotIn, hTl⟩; unfold removeKeyAux; dsimp only; split
    · exact ih hTl
    · exact ⟨fun p hp => hNotIn p (mem_removeKeyAux hp), ih hTl⟩
private theorem setAcc_inv {s : MetaGroupWorld} {pk : Pubkey} {acc : TlvAccount} (hInv : MetaGroupInv s)
    (hRent : acc.hasAnyTlv = true → acc.lamports ≥ s.rentMin acc.space)
    (hGrp  : ∀ g, acc.group = some g → g.size ≤ g.maxSize ∧ g.maxSize ≤ U64_MAX)
    (hMeta : ∀ m, acc.metadata = some m → KeysUnique m.additionalMetadata) : MetaGroupInv (s.setAcc pk acc) := by
  intro k; simp only [AccountInv, MetaGroupWorld.setAcc]; split; exact ⟨hRent, hGrp, hMeta⟩; exact hInv k

theorem stepMeta_preserves (s : MetaGroupWorld) (act : MetaAction) (s' : MetaGroupWorld)
    (hInv : MetaGroupInv s) (hOk : stepMeta s act = .ok s') : MetaGroupInv s' ∧ s'.wallets = s.wallets := by
  cases act with
  | initMeta mp ua mpk ma sig n sym u =>
    unfold stepMeta stepMetaInitialize at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    exact ⟨setAcc_inv hInv (fun _ => by dsimp only; omega) (hInv mp).2.1 (fun m hm => by injection hm with h'; subst h'; trivial), rfl⟩
  | updateField mp ua sig f v =>
    unfold stepMeta stepMetaUpdateField at hOk; obtain ⟨_, tm, hM, hk⟩ := withMetaAuth_eq_ok hOk; esplit hk; injection hk with hs'; subst hs'
    have hKU : KeysUnique (tm.updateField f v).additionalMetadata := by
      have hP := (hInv mp).2.2 tm hM; cases f <;> simp [TokenMetadata.updateField]
      · exact hP
      · exact hP
      · exact hP
      · exact keysUnique_setKeyValue hP _ _
    exact ⟨setAcc_inv hInv (fun _ => by dsimp only; omega) (hInv mp).2.1 (fun m hm => by injection hm with h'; subst h'; exact hKU), rfl⟩
  | removeKey mp ua sig k idem =>
    unfold stepMeta stepMetaRemoveKey at hOk; obtain ⟨_, tm, hM, hk⟩ := withMetaAuth_eq_ok hOk; esplit hk; esplit hk; injection hk with hs'; subst hs'
    exact ⟨setAcc_inv hInv (fun _ => by dsimp only; omega) (hInv mp).2.1
      (fun m hm => by injection hm with h'; subst h'; exact keysUnique_removeKeyAux ((hInv mp).2.2 tm hM) k), rfl⟩
  | updateAuthority mp ca sig na =>
    unfold stepMeta stepMetaUpdateAuthority at hOk; obtain ⟨_, tm, hM, hk⟩ := withMetaAuth_eq_ok hOk; injection hk with hs'; subst hs'
    exact ⟨setAcc_inv hInv (fun _ => (hInv mp).1 (by simp [TlvAccount.hasAnyTlv, hM])) (hInv mp).2.1
      (fun m hm => by injection hm with h'; subst h'; exact (hInv mp).2.2 tm hM), rfl⟩
  | emit mp st en =>
    unfold stepMeta stepMetaEmit at hOk; dsimp only at hOk; esplit hOk
    cases hM : (s.accounts mp).metadata with | none => simp [hM] at hOk | some tm => simp only [hM] at hOk; injection hOk with hs'; subst hs'; exact ⟨hInv, rfl⟩

theorem stepGroup_preserves (s : MetaGroupWorld) (act : GroupAction) (s' : MetaGroupWorld)
    (hInv : MetaGroupInv s) (hOk : stepGroup s act = .ok s') : MetaGroupInv s' ∧ s'.wallets = s.wallets := by
  cases act with
  | initializeGroup g m ma sig ua ms =>
    unfold stepGroup stepGroupInitialize at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    exact ⟨setAcc_inv hInv (fun _ => by dsimp only; omega) (fun grp hg => by injection hg with h'; subst h'; dsimp only; exact ⟨Nat.zero_le _, by omega⟩) (hInv g).2.2, rfl⟩
  | updateGroupMaxSize g ua sig nms =>
    unfold stepGroup stepGroupUpdateMaxSize at hOk; esplit hOk; obtain ⟨_, grp, hG, hk⟩ := withGroupAuth_eq_ok hOk; esplit hk; injection hk with hs'; subst hs'
    exact ⟨setAcc_inv hInv (fun _ => (hInv g).1 (by simp [TlvAccount.hasAnyTlv, hG]))
      (fun grp' hg => by injection hg with h'; subst h'; dsimp only; exact ⟨by omega, by omega⟩) (hInv g).2.2, rfl⟩
  | updateGroupAuthority g ca sig na =>
    unfold stepGroup stepGroupUpdateAuthority at hOk; obtain ⟨_, grp, hG, hk⟩ := withGroupAuth_eq_ok hOk; injection hk with hs'; subst hs'
    exact ⟨setAcc_inv hInv (fun _ => (hInv g).1 (by simp [TlvAccount.hasAnyTlv, hG]))
      (fun grp' hg => by injection hg with h'; subst h'; exact (hInv g).2.1 grp hG) (hInv g).2.2, rfl⟩
  | initializeMember m mm mma g gua msig gsig =>
    unfold stepGroup stepGroupInitializeMember at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; obtain ⟨_, grp, hG, hk⟩ := withGroupAuth_eq_ok hOk
    esplit hk; esplit hk; esplit hk; esplit hk; injection hk with hs'; subst hs'
    have hSzG := (hInv g).2.1 grp hG
    let accG' : TlvAccount := { s.accounts g with group := some { grp with size := grp.size + 1 } }
    have hInv1 : MetaGroupInv (s.setAcc g accG') := setAcc_inv hInv (fun _ => (hInv g).1 (by simp [TlvAccount.hasAnyTlv, hG]))
      (fun grp' hg => by injection hg with h'; subst h'; dsimp only; exact ⟨by omega, hSzG.2⟩) (hInv g).2.2
    exact ⟨setAcc_inv hInv1 (fun _ => by dsimp only [MetaGroupWorld.setAcc]; omega) (hInv m).2.1 (hInv m).2.2, rfl⟩

/-! ### 5. All 3 Universal First-Principles Laws (Wrapper-Free `compose2`) -/
theorem splMetaGroup_noRiskFreeExtraction (attacker : Pubkey) (initPred : MetaGroupWorld → Prop)
    (hInit : ∀ s, initPred s → MetaGroupInv s) : NoRiskFreeExtraction (metaGroupEcosystem initPred) attacker := by
  have hReach := compose2_inductive_invariant initPred MetaGroupInv stepMeta stepGroup hInit
    (fun s a s' hi hok => (stepMeta_preserves s a s' hi hok).1) (fun s b s' hi hok => (stepGroup_preserves s b s' hi hok).1)
  apply noRiskFreeExtraction_of_step (metaGroupEcosystem initPred) MetaGroupInv attacker hReach
  · intro s act s' hi hok; cases act with | a x => exact (stepMeta_preserves s x s' hi hok).1 | b y => exact (stepGroup_preserves s y s' hi hok).1
  · intro s act s' hi _ hok; cases act with
    | a x => simp only [metaGroupEcosystem]; rw [(stepMeta_preserves s x s' hi hok).2]; exact Nat.le_refl _
    | b y => simp only [metaGroupEcosystem]; rw [(stepGroup_preserves s y s' hi hok).2]; exact Nat.le_refl _
theorem splMetaGroup_globalVaultSolvency (initPred : MetaGroupWorld → Prop)
    (hInit : ∀ s, initPred s → MetaGroupInv s) : GlobalVaultSolvency (metaGroupEcosystem initPred) := by
  apply globalVaultSolvency_of_inv (metaGroupEcosystem initPred) MetaGroupInv hInit
  · intro s act s' hi hok; cases act with | a x => exact (stepMeta_preserves s x s' hi hok).1 | b y => exact (stepGroup_preserves s y s' hi hok).1
  · intro s v hi; simp only [metaGroupEcosystem]; cases hTlv : (s.accounts v).hasAnyTlv; · simp
    · simp only [↓reduceIte]; exact (hi v).1 hTlv
theorem splMetaGroup_vaultLiveness_emit (initPred : MetaGroupWorld → Prop)
    (hInit : ∀ s, initPred s → MetaGroupInv s) : VaultLiveness (metaGroupEcosystem initPred) (fun _ => True) := by
  apply vaultLiveness_of_inv (metaGroupEcosystem initPred) MetaGroupInv _ hInit
  · intro s act s' hi hok; cases act with | a x => exact (stepMeta_preserves s x s' hi hok).1 | b y => exact (stepGroup_preserves s y s' hi hok).1
  · intro s u v _ _ hPos; simp only [metaGroupEcosystem] at hPos ⊢
    by_cases hOwn : (s.accounts v).ownerProg = s.metaProg
    · simp only [hOwn, ↓reduceIte] at hPos
      cases hM : (s.accounts v).metadata with
      | none => simp [hM] at hPos
      | some tm =>
        simp only [hM] at hPos
        refine ⟨.a (.emit v none none), { s with lastReturnLen := some tm.packedLen }, trivial, ?_, ?_⟩
        · simp [compose2, stepMeta, stepMetaEmit, hOwn, hM, getSliceLen]
        · simp [hOwn]
    · simp [hOwn] at hPos
/-! ### 6. Concrete Counterexamples (0 `sorry`, 0 custom `axiom`) -/
private def META_PROG  : Pubkey := 100
private def GROUP_PROG : Pubkey := 200
private def mkTestWorld (mintOwner : Pubkey) : MetaGroupWorld :=
  { metaProg := META_PROG, groupProg := GROUP_PROG
    accounts := fun pk =>
      if pk = 1 then ⟨GROUP_PROG, 5000, 200, none, some ⟨some 50, 10, 0, 10⟩, none⟩
      else if pk = 2 then ⟨GROUP_PROG, 5000, 200, none, some ⟨some 50, 20, 0, 10⟩, none⟩
      else if pk = 3 then ⟨META_PROG, 5000, 200, none, none, none⟩
      else if pk = 4 then ⟨GROUP_PROG, 5000, 200, none, none, none⟩
      else ⟨SYSTEM_PROGRAM_ID, 0, 0, none, none, none⟩
    mints := fun pk => if pk = 10 || pk = 20 then ⟨mintOwner, true, some 50⟩ else ⟨SYSTEM_PROGRAM_ID, false, none⟩
    wallets := fun _ => 10000, rentMin := fun sp => sp * 10, lastReturnLen := none }
/-- **CE1 (Group 2-Cycle `A ∈ B ∧ B ∈ A`)**: `spl-token-group/program/src/processor.rs:180-182`. -/
theorem counterexample_group_two_cycle :
    let s0 := mkTestWorld SPL_TOKEN_2022_PROGRAM_ID
    ∃ s1 s2, stepGroup s0 (.initializeMember 1 10 50 2 50 true true) = .ok s1 ∧
      stepGroup s1 (.initializeMember 2 20 50 1 50 true true) = .ok s2 ∧
      (s2.accounts 1).member = some ⟨10, 2, 1⟩ ∧ (s2.accounts 2).member = some ⟨20, 1, 1⟩ := by
  let s0 := mkTestWorld SPL_TOKEN_2022_PROGRAM_ID
  let s1 := (s0.setAcc 2 { s0.accounts 2 with group := some ⟨some 50, 20, 1, 10⟩ }).setAcc 1 { s0.accounts 1 with member := some ⟨10, 2, 1⟩ }
  let s2 := (s1.setAcc 1 { s1.accounts 1 with group := some ⟨some 50, 10, 1, 10⟩ }).setAcc 2 { s1.accounts 2 with member := some ⟨20, 1, 1⟩ }
  refine ⟨s1, s2, ?_, ?_, rfl, rfl⟩
  · simp [s0, s1, stepGroup, stepGroupInitializeMember, withGroupAuth, checkUpdateAuth, mkTestWorld, GROUP_PROG, U64_MAX]
  · simp [s0, s1, s2, stepGroup, stepGroupInitializeMember, withGroupAuth, checkUpdateAuth, mkTestWorld, MetaGroupWorld.setAcc, GROUP_PROG, U64_MAX]
/-- **CE2 (Same-Mint Self-Membership)**: `spl-token-group/program/src/processor.rs:180-198`. -/
theorem counterexample_same_mint_self_membership :
    let s0 := mkTestWorld SPL_TOKEN_2022_PROGRAM_ID
    ∃ s1, stepGroup s0 (.initializeMember 4 10 50 1 50 true true) = .ok s1 ∧
      (s1.accounts 1).group = some ⟨some 50, 10, 1, 10⟩ ∧ (s1.accounts 4).member = some ⟨10, 1, 1⟩ := by
  let s0 := mkTestWorld SPL_TOKEN_2022_PROGRAM_ID
  let s1 := (s0.setAcc 1 { s0.accounts 1 with group := some ⟨some 50, 10, 1, 10⟩ }).setAcc 4 { s0.accounts 4 with member := some ⟨10, 1, 1⟩ }
  refine ⟨s1, ?_, rfl, rfl⟩; simp [s0, s1, stepGroup, stepGroupInitializeMember, withGroupAuth, checkUpdateAuth, mkTestWorld, GROUP_PROG, U64_MAX]
/-- **CE3 (Unchecked `mint.owner` Spoofing — SPO-1)**: `processor.rs:59-63` in both crates. -/
theorem counterexample_spoofed_mint_owner :
    let attackerProg : Pubkey := 777; let s0 := mkTestWorld attackerProg
    (∃ sM, stepMeta s0 (.initMeta 3 50 10 50 true "Fake" "FK" "https://x") = .ok sM ∧ (sM.accounts 3).metadata.isSome = true) ∧
    (∃ sG, stepGroup s0 (.initializeGroup 4 10 50 true (some 50) 5) = .ok sG ∧ (sG.accounts 4).group.isSome = true) ∧
    attackerProg ≠ SPL_TOKEN_PROGRAM_ID ∧ attackerProg ≠ SPL_TOKEN_2022_PROGRAM_ID := by
  let s0 := mkTestWorld 777
  refine ⟨⟨s0.setAcc 3 { s0.accounts 3 with metadata := some ⟨some 50, 10, "Fake", "FK", "https://x", []⟩ }, ?_, rfl⟩,
          ⟨s0.setAcc 4 { s0.accounts 4 with group := some ⟨some 50, 10, 0, 5⟩ }, ?_, rfl⟩, by decide, by decide⟩
  · simp [s0, stepMeta, stepMetaInitialize, mkTestWorld, META_PROG, SYSTEM_PROGRAM_ID, TokenMetadata.tlvSize, TokenMetadata.packedLen, kvPackedLen]; decide
  · simp [s0, stepGroup, stepGroupInitialize, mkTestWorld, GROUP_PROG, U64_MAX]
/-- **CE4 (Irreversible Immutability)**: `updateAuthority = none` permanently locks updates. -/
theorem counterexample_immutability_permanent :
    let s0 := mkTestWorld SPL_TOKEN_2022_PROGRAM_ID
    let sImm := (s0.setAcc 3 ⟨META_PROG, 5000, 200, some ⟨none, 10, "A", "B", "C", []⟩, none, none⟩).setAcc
                  1 ⟨GROUP_PROG, 5000, 200, none, some ⟨none, 10, 0, 10⟩, none⟩
    stepMeta sImm (.updateField 3 50 true .name "X") = .error (.ProgramError ERR_META_IMMUTABLE) ∧
    stepGroup sImm (.updateGroupMaxSize 1 50 true 20) = .error (.ProgramError ERR_GRP_IMMUTABLE) := by
  constructor
  · simp [stepMeta, stepMetaUpdateField, withMetaAuth, checkUpdateAuth, mkTestWorld, MetaGroupWorld.setAcc, META_PROG]
  · simp [stepGroup, stepGroupUpdateMaxSize, withGroupAuth, checkUpdateAuth, mkTestWorld, MetaGroupWorld.setAcc, GROUP_PROG, U64_MAX]
end Solana.Protocols.SplTokenMetaGroup
