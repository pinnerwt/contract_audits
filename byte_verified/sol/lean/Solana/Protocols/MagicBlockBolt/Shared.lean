/-
  Solana/Protocols/MagicBlockBolt/Shared.lean — 1:1 Verbatim State & Transitions
  for MagicBlock BOLT ECS (`world`, `bolt-component`, `bolt-system`, `bolt-lang` macros).

  Verbatim 1:1 translation of:
    - `crates/programs/world/src/lib.rs` (lines 29–744)
    - `crates/bolt-lang/attribute/bolt-program/src/lib.rs` (lines 122–290)
    - `crates/bolt-lang/attribute/delegate/src/lib.rs` (lines 58–196)
-/

import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MagicBlockBolt

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {x : RuntimeResult α} {v : α}
    (h : (if c then .error e else x) = .ok v) : ¬ c ∧ x = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

/-! ### 1. Program Constants & PDA Helpers -/

def WORLD_PROGRAM_ID : Pubkey := 1
def SESSION_KEYS_ID  : Pubkey := 2
def ATTACKER         : Pubkey := 10
def VICTIM           : Pubkey := 20
def EVIL_SYSTEM      : Pubkey := 30
def GOOD_SYSTEM      : Pubkey := 31
def COMP_0           : Pubkey := 40
def ENTITY_0         : Pubkey := 50
def SESSION_0        : Pubkey := 60
def UPGRADE_AUTH     : Pubkey := 70

def RENT_PER_BYTE    : Nat := 10
def BASE_WORLD_SPACE : Nat := 33
def COMP_RENT        : Nat := 1_000

def worldPda (id : Nat) : Pubkey := 1000 + id
def worldSpace (numAuths numSystems : Nat) : Nat := BASE_WORLD_SPACE + 32 * numAuths + 32 * numSystems
def minBalance (space : Nat) : Nat := space * RENT_PER_BYTE

/-! ### 2. Account State & List Rent Summations -/

structure Registry where
  initialized : Bool := false
  worlds      : Nat  := 0
  deriving DecidableEq, Repr

structure WorldAccount where
  initialized     : Bool        := false
  id              : Nat         := 0
  entities        : Nat         := 0
  authorities     : List Pubkey := []
  permissionless  : Bool        := true
  approvedSystems : List Pubkey := []
  lamports        : Nat         := 0
  deriving DecidableEq, Repr

structure EntityAccount where
  initialized : Bool := false
  id          : Nat  := 0
  worldId     : Nat  := 0
  deriving DecidableEq, Repr

structure ComponentAccount where
  initialized : Bool   := false
  entityPk    : Pubkey := 0
  worldId     : Nat    := 0
  authority   : Pubkey := 0
  data        : Nat    := 0
  lamports    : Nat    := 0
  delegated   : Bool   := false
  deriving DecidableEq, Repr

structure SessionTokenAccount where
  owner         : Pubkey := 0
  authority     : Pubkey := 0
  sessionSigner : Pubkey := 0
  targetProgram : Pubkey := 0
  validUntil    : Nat    := 0
  deriving DecidableEq, Repr

structure BoltState where
  registry    : Registry
  worlds      : Pubkey → WorldAccount
  entities    : Pubkey → EntityAccount
  components  : Pubkey → ComponentAccount
  sessions    : Pubkey → SessionTokenAccount
  lamports    : Pubkey → Nat
  worldPks    : List Pubkey
  compPks     : List Pubkey
  clock       : Nat
  upgradeAuth : Pubkey

def BoltState.setWorld (s : BoltState) (k : Pubkey) (w : WorldAccount) : BoltState :=
  { s with worlds := fun x => if x = k then w else s.worlds x }

def BoltState.setEntity (s : BoltState) (k : Pubkey) (e : EntityAccount) : BoltState :=
  { s with entities := fun x => if x = k then e else s.entities x }

def BoltState.setComp (s : BoltState) (k : Pubkey) (c : ComponentAccount) : BoltState :=
  { s with components := fun x => if x = k then c else s.components x }

def BoltState.setLamports (s : BoltState) (k : Pubkey) (v : Nat) : BoltState :=
  { s with lamports := fun x => if x = k then v else s.lamports x }

def sumCompRent (u : Pubkey) (pks : List Pubkey) (f : Pubkey → ComponentAccount) : Nat :=
  match pks with
  | [] => 0
  | k :: tl => (if (f k).initialized && (f k).authority == u then (f k).lamports else 0) + sumCompRent u tl f

def sumWorldRent (u : Pubkey) (pks : List Pubkey) (f : Pubkey → WorldAccount) : Nat :=
  match pks with
  | [] => 0
  | k :: tl => (if (f k).initialized && (f k).authorities.contains u then (f k).lamports else 0) + sumWorldRent u tl f

theorem sumCompRent_not_mem {u pk : Pubkey} {pks : List Pubkey} {f : Pubkey → ComponentAccount} {v : ComponentAccount}
    (hNot : pk ∉ pks) : sumCompRent u pks (fun x => if x = pk then v else f x) = sumCompRent u pks f := by
  induction pks with
  | nil => rfl
  | cons hd tl ih =>
      have hne : hd ≠ pk := fun h => hNot (h ▸ List.Mem.head _)
      simp only [sumCompRent, hne, ↓reduceIte, ih (fun h => hNot (List.Mem.tail _ h))]

theorem sumCompRent_update {u pk : Pubkey} {pks : List Pubkey} {f : Pubkey → ComponentAccount} {v : ComponentAccount}
    (hNd : pks.Nodup) (hMem : pk ∈ pks) :
    sumCompRent u pks (fun x => if x = pk then v else f x) +
      (if (f pk).initialized && (f pk).authority == u then (f pk).lamports else 0) =
    sumCompRent u pks f + (if v.initialized && v.authority == u then v.lamports else 0) := by
  induction pks with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases List.nodup_cons.mp hNd with ⟨hNotHd, hNdTl⟩
      cases hMem with
      | head => simp only [sumCompRent, ↓reduceIte, sumCompRent_not_mem hNotHd]; omega
      | tail _ hIn =>
          have hne : hd ≠ pk := fun h => hNotHd (h ▸ hIn)
          simp only [sumCompRent, hne, ↓reduceIte]; have := ih hNdTl hIn; omega

theorem sumWorldRent_not_mem {u pk : Pubkey} {pks : List Pubkey} {f : Pubkey → WorldAccount} {v : WorldAccount}
    (hNot : pk ∉ pks) : sumWorldRent u pks (fun x => if x = pk then v else f x) = sumWorldRent u pks f := by
  induction pks with
  | nil => rfl
  | cons hd tl ih =>
      have hne : hd ≠ pk := fun h => hNot (h ▸ List.Mem.head _)
      simp only [sumWorldRent, hne, ↓reduceIte, ih (fun h => hNot (List.Mem.tail _ h))]

theorem sumWorldRent_update {u pk : Pubkey} {pks : List Pubkey} {f : Pubkey → WorldAccount} {v : WorldAccount}
    (hNd : pks.Nodup) (hMem : pk ∈ pks) :
    sumWorldRent u pks (fun x => if x = pk then v else f x) +
      (if (f pk).initialized && (f pk).authorities.contains u then (f pk).lamports else 0) =
    sumWorldRent u pks f + (if v.initialized && v.authorities.contains u then v.lamports else 0) := by
  induction pks with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases List.nodup_cons.mp hNd with ⟨hNotHd, hNdTl⟩
      cases hMem with
      | head => simp only [sumWorldRent, ↓reduceIte, sumWorldRent_not_mem hNotHd]; omega
      | tail _ hIn =>
          have hne : hd ≠ pk := fun h => hNotHd (h ▸ hIn)
          simp only [sumWorldRent, hne, ↓reduceIte]; have := ih hNdTl hIn; omega

/-! ### 3. Instructions & Verbatim 1:1 Transition (`stepBolt`) -/

inductive BoltAction where
  | initRegistry (payer : Pubkey)
  | initNewWorld (payer : Pubkey)
  | addAuthority (worldId : Nat) (authority newAuth : Pubkey)
  | removeAuthority (worldId : Nat) (authority authToDel : Pubkey)
  | approveSystem (worldPk authority systemPk : Pubkey)
  | removeSystem (worldPk authority systemPk : Pubkey)
  | addEntity (worldPk entityPk payer : Pubkey)
  | initComponent (payer compPk entityPk authority : Pubkey) (authIsSigner : Bool)
  | destroyComponent (authority receiver entityPk compPk : Pubkey)
  | apply (worldPk boltSystem authority compPk : Pubkey) (newData : Nat) (newAuth : Pubkey)
  | applyWithSession (worldPk boltSystem authority compPk sessionPk : Pubkey) (newData : Nat) (newAuth : Pubkey)
  | delegateComponent (payer compPk : Pubkey)
  deriving DecidableEq, Repr

def stepBolt (s : BoltState) (a : BoltAction) : RuntimeResult BoltState :=
  match a with
  | .initRegistry _ =>
      if s.registry.initialized then .error (.ProgramError 1)
      else .ok { s with registry := { initialized := true, worlds := 0 } }
  | .initNewWorld payer => -- world/src/lib.rs:33-38 (BUG MB-4: empty authorities)
      if !s.registry.initialized then .error (.ProgramError 2)
      else
        let wid := s.registry.worlds; let wpk := worldPda wid; let req := minBalance (worldSpace 0 0)
        if (s.worlds wpk).initialized then .error (.ProgramError 1)
        else if s.lamports payer < req then .error (.InsufficientLamports (s.lamports payer) req)
        else
          let s1 := (s.setLamports payer (s.lamports payer - req)).setWorld wpk
            { initialized := true, id := wid, entities := 0, authorities := [], permissionless := true, approvedSystems := [], lamports := req }
          let wpks := if wpk ∈ s.worldPks then s.worldPks else wpk :: s.worldPks
          .ok { s1 with registry := { initialized := true, worlds := wid + 1 }, worldPks := wpks }
  | .addAuthority worldId authority newAuth => -- world/src/lib.rs:41-89 (BUG MB-4: is_empty allows anyone)
      let wpk := worldPda worldId; let w := s.worlds wpk
      if !w.initialized then .error (.ProgramError 2)
      else if w.authorities.isEmpty || (w.authorities.contains authority && !w.authorities.contains newAuth) then
        let newAuths := w.authorities ++ [newAuth]
        let diff := minBalance (worldSpace newAuths.length w.approvedSystems.length) - w.lamports
        if s.lamports authority < diff then .error (.InsufficientLamports (s.lamports authority) diff)
        else .ok ((s.setLamports authority (s.lamports authority - diff)).setWorld wpk { w with authorities := newAuths, lamports := w.lamports + diff })
      else .ok s
  | .removeAuthority worldId authority authToDel => -- world/src/lib.rs:92-138 (BUG MB-3: inverted saturating_sub)
      let wpk := worldPda worldId; let w := s.worlds wpk
      if !w.initialized then .error (.ProgramError 2)
      else if !w.authorities.contains authority then .error (.ProgramError 6000)
      else if !w.authorities.contains authToDel then .error (.ProgramError 6004)
      else
        let newAuths := w.authorities.erase authToDel
        let diff := minBalance (worldSpace newAuths.length w.approvedSystems.length) - w.lamports
        if diff > 0 then .error (.ProgramError 3) else .ok (s.setWorld wpk { w with authorities := newAuths })
  | .approveSystem worldPk authority systemPk => -- world/src/lib.rs:140-194
      let w := s.worlds worldPk
      if !w.initialized then .error (.ProgramError 2)
      else if !w.authorities.contains authority then .error (.ProgramError 6000)
      else
        let newSys := if w.approvedSystems.contains systemPk then w.approvedSystems else w.approvedSystems ++ [systemPk]
        let diff := minBalance (worldSpace w.authorities.length newSys.length) - w.lamports
        if s.lamports authority < diff then .error (.InsufficientLamports (s.lamports authority) diff)
        else .ok ((s.setLamports authority (s.lamports authority - diff)).setWorld worldPk { w with permissionless := false, approvedSystems := newSys, lamports := w.lamports + diff })
  | .removeSystem worldPk authority systemPk => -- world/src/lib.rs:196-247 (BUG MB-3)
      let w := s.worlds worldPk
      if !w.initialized then .error (.ProgramError 2)
      else if !w.authorities.contains authority then .error (.ProgramError 6000)
      else
        let newSys := w.approvedSystems.erase systemPk
        let diff := minBalance (worldSpace w.authorities.length newSys.length) - w.lamports
        if diff > 0 then .error (.ProgramError 3)
        else .ok (s.setWorld worldPk { w with approvedSystems := newSys, permissionless := newSys.isEmpty })
  | .addEntity worldPk entityPk _ => -- world/src/lib.rs:250-258
      let w := s.worlds worldPk
      if !w.initialized then .error (.ProgramError 2)
      else if worldPk ≠ worldPda w.id then .error (.ProgramError 6002)
      else if (s.entities entityPk).initialized then .error (.ProgramError 1)
      else .ok ((s.setEntity entityPk { initialized := true, id := w.entities, worldId := w.id }).setWorld worldPk { w with entities := w.entities + 1 })
  | .initComponent payer compPk entityPk authority authIsSigner => -- world:260-266 + bolt-program:186-215 (BUG MB-1: init_if_needed)
      if !authIsSigner && authority ≠ WORLD_PROGRAM_ID then .error (.ProgramError 6000)
      else if !(s.entities entityPk).initialized then .error (.ProgramError 2)
      else
        let c := s.components compPk
        if c.initialized then .ok (s.setComp compPk { c with data := 0, authority := authority })
        else if s.lamports payer < COMP_RENT then .error (.InsufficientLamports (s.lamports payer) COMP_RENT)
        else
          let s1 := (s.setLamports payer (s.lamports payer - COMP_RENT)).setComp compPk
            { initialized := true, entityPk := entityPk, worldId := (s.entities entityPk).worldId,
              authority := authority, data := 0, lamports := COMP_RENT, delegated := false }
          let cpks := if compPk ∈ s.compPks then s.compPks else compPk :: s.compPks
          .ok { s1 with compPks := cpks }
  | .destroyComponent authority receiver entityPk compPk => -- world:268-271 + bolt-program:126-177
      let c := s.components compPk
      if !c.initialized then .error (.ProgramError 2)
      else if c.entityPk ≠ entityPk then .error (.ProgramError 4)
      else if authority ≠ c.authority && authority ≠ s.upgradeAuth then .error (.ProgramError 6000)
      else .ok ((s.setLamports receiver (s.lamports receiver + c.lamports)).setComp compPk {})
  | .apply worldPk boltSystem authority compPk newData newAuth => -- world:273-324,385-433 + bolt-program:225-236 (BUG MB-2)
      let w := s.worlds worldPk; let c := s.components compPk
      if !w.initialized || !c.initialized then .error (.ProgramError 2)
      else if c.delegated then .error (.ProgramError 5)
      else if !w.permissionless && !w.approvedSystems.contains boltSystem then .error (.ProgramError 6005)
      else if c.authority ≠ WORLD_PROGRAM_ID && c.authority ≠ authority then .error (.ProgramError 6000)
      else .ok (s.setComp compPk { c with data := newData, authority := newAuth })
  | .applyWithSession worldPk boltSystem authority compPk sessionPk newData newAuth => -- bolt-program:240-262 (BUG MB-5)
      let w := s.worlds worldPk; let c := s.components compPk; let st := s.sessions sessionPk
      if !w.initialized || !c.initialized then .error (.ProgramError 2)
      else if c.delegated then .error (.ProgramError 5)
      else if st.owner ≠ SESSION_KEYS_ID then .error (.ProgramError 5)
      else if !w.permissionless && !w.approvedSystems.contains boltSystem then .error (.ProgramError 6005)
      else if c.authority = WORLD_PROGRAM_ID then
        if !(s.clock < st.validUntil) then .error (.ProgramError 6006)
        else .ok (s.setComp compPk { c with data := newData, authority := newAuth })
      else if !(s.clock < st.validUntil && st.sessionSigner = authority &&
                st.targetProgram = WORLD_PROGRAM_ID && st.authority = c.authority) then .error (.ProgramError 6006)
      else .ok (s.setComp compPk { c with data := newData, authority := newAuth })
  | .delegateComponent _ compPk => -- delegate/src/lib.rs:140-195 (BUG MB-6)
      let c := s.components compPk
      if !c.initialized then .error (.ProgramError 2)
      else .ok (s.setComp compPk { c with delegated := true })

/-! ### 4. Minimally Patched Transition (`stepBoltHardened`) -/

def stepBoltHardened (s : BoltState) (a : BoltAction) : RuntimeResult BoltState :=
  match a with
  | .initRegistry _ =>
      if s.registry.initialized then .error (.ProgramError 1)
      else .ok { s with registry := { initialized := true, worlds := 0 } }
  | .initNewWorld payer =>
      if !s.registry.initialized then .error (.ProgramError 2)
      else
        let wid := s.registry.worlds; let wpk := worldPda wid; let req := minBalance (worldSpace 1 0)
        if (s.worlds wpk).initialized then .error (.ProgramError 1)
        else if s.lamports payer < req then .error (.InsufficientLamports (s.lamports payer) req)
        else
          let s1 := (s.setLamports payer (s.lamports payer - req)).setWorld wpk
            { initialized := true, id := wid, entities := 0, authorities := [payer], permissionless := true, approvedSystems := [], lamports := req }
          let wpks := if wpk ∈ s.worldPks then s.worldPks else wpk :: s.worldPks
          .ok { s1 with registry := { initialized := true, worlds := wid + 1 }, worldPks := wpks }
  | .addAuthority worldId authority newAuth =>
      let wpk := worldPda worldId; let w := s.worlds wpk
      if !w.initialized then .error (.ProgramError 2)
      else if !w.authorities.contains authority then .error (.ProgramError 6000)
      else if w.authorities.contains newAuth then .ok s
      else
        let newAuths := w.authorities ++ [newAuth]
        let diff := minBalance (worldSpace newAuths.length w.approvedSystems.length) - w.lamports
        if s.lamports authority < diff then .error (.InsufficientLamports (s.lamports authority) diff)
        else .ok ((s.setLamports authority (s.lamports authority - diff)).setWorld wpk { w with authorities := newAuths, lamports := w.lamports + diff })
  | .removeAuthority worldId authority authToDel =>
      let wpk := worldPda worldId; let w := s.worlds wpk
      if !w.initialized then .error (.ProgramError 2)
      else if !w.authorities.contains authority then .error (.ProgramError 6000)
      else if !w.authorities.contains authToDel then .error (.ProgramError 6004)
      else if w.authorities.length ≤ 1 then .error (.ProgramError 6000)
      else
        let newAuths := w.authorities.erase authToDel
        let refund := w.lamports - minBalance (worldSpace newAuths.length w.approvedSystems.length)
        .ok ((s.setLamports authority (s.lamports authority + refund)).setWorld wpk { w with authorities := newAuths, lamports := w.lamports - refund })
  | .approveSystem worldPk authority systemPk =>
      let w := s.worlds worldPk
      if !w.initialized then .error (.ProgramError 2)
      else if !w.authorities.contains authority then .error (.ProgramError 6000)
      else
        let newSys := if w.approvedSystems.contains systemPk then w.approvedSystems else w.approvedSystems ++ [systemPk]
        let diff := minBalance (worldSpace w.authorities.length newSys.length) - w.lamports
        if s.lamports authority < diff then .error (.InsufficientLamports (s.lamports authority) diff)
        else .ok ((s.setLamports authority (s.lamports authority - diff)).setWorld worldPk { w with permissionless := false, approvedSystems := newSys, lamports := w.lamports + diff })
  | .removeSystem worldPk authority systemPk =>
      let w := s.worlds worldPk
      if !w.initialized then .error (.ProgramError 2)
      else if !w.authorities.contains authority then .error (.ProgramError 6000)
      else
        let newSys := w.approvedSystems.erase systemPk
        let refund := w.lamports - minBalance (worldSpace w.authorities.length newSys.length)
        .ok ((s.setLamports authority (s.lamports authority + refund)).setWorld worldPk { w with approvedSystems := newSys, lamports := w.lamports - refund })
  | .addEntity worldPk entityPk _ =>
      let w := s.worlds worldPk
      if !w.initialized then .error (.ProgramError 2)
      else if worldPk ≠ worldPda w.id then .error (.ProgramError 6002)
      else if (s.entities entityPk).initialized then .error (.ProgramError 1)
      else .ok ((s.setEntity entityPk { initialized := true, id := w.entities, worldId := w.id }).setWorld worldPk { w with entities := w.entities + 1 })
  | .initComponent payer compPk entityPk authority authIsSigner =>
      if !authIsSigner && authority ≠ WORLD_PROGRAM_ID then .error (.ProgramError 6000)
      else if !(s.entities entityPk).initialized then .error (.ProgramError 2)
      else if (s.components compPk).initialized then .error (.ProgramError 1)
      else if s.lamports payer < COMP_RENT then .error (.InsufficientLamports (s.lamports payer) COMP_RENT)
      else
        let s1 := (s.setLamports payer (s.lamports payer - COMP_RENT)).setComp compPk
          { initialized := true, entityPk := entityPk, worldId := (s.entities entityPk).worldId,
            authority := authority, data := 0, lamports := COMP_RENT, delegated := false }
        let cpks := if compPk ∈ s.compPks then s.compPks else compPk :: s.compPks
        .ok { s1 with compPks := cpks }
  | .destroyComponent authority receiver entityPk compPk =>
      let c := s.components compPk
      if !c.initialized then .error (.ProgramError 2)
      else if c.entityPk ≠ entityPk then .error (.ProgramError 4)
      else if authority ≠ c.authority && authority ≠ s.upgradeAuth then .error (.ProgramError 6000)
      else .ok ((s.setLamports receiver (s.lamports receiver + c.lamports)).setComp compPk {})
  | .apply worldPk boltSystem authority compPk newData _ =>
      let w := s.worlds worldPk; let c := s.components compPk
      if !w.initialized || !c.initialized then .error (.ProgramError 2)
      else if worldPk ≠ worldPda c.worldId then .error (.ProgramError 6002)
      else if c.delegated then .error (.ProgramError 5)
      else if !w.permissionless && !w.approvedSystems.contains boltSystem then .error (.ProgramError 6005)
      else if c.authority ≠ WORLD_PROGRAM_ID && c.authority ≠ authority then .error (.ProgramError 6000)
      else .ok (s.setComp compPk { c with data := newData })
  | .applyWithSession worldPk boltSystem authority compPk sessionPk newData _ =>
      let w := s.worlds worldPk; let c := s.components compPk; let st := s.sessions sessionPk
      if !w.initialized || !c.initialized then .error (.ProgramError 2)
      else if worldPk ≠ worldPda c.worldId then .error (.ProgramError 6002)
      else if c.delegated then .error (.ProgramError 5)
      else if st.owner ≠ SESSION_KEYS_ID then .error (.ProgramError 5)
      else if !w.permissionless && !w.approvedSystems.contains boltSystem then .error (.ProgramError 6005)
      else if !(s.clock < st.validUntil && st.sessionSigner = authority &&
                st.targetProgram = WORLD_PROGRAM_ID && st.authority = c.authority) then .error (.ProgramError 6006)
      else .ok (s.setComp compPk { c with data := newData })
  | .delegateComponent payer compPk =>
      let c := s.components compPk
      if !c.initialized then .error (.ProgramError 2)
      else if payer ≠ c.authority then .error (.ProgramError 6000)
      else .ok (s.setComp compPk { c with delegated := true })

end Solana.Protocols.MagicBlockBolt
