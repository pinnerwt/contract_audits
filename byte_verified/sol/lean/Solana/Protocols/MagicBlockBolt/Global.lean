/-
  Solana/Protocols/MagicBlockBolt/Global.lean — First-Principles Proofs & Counterexamples
  for MagicBlock BOLT ECS (`world`, `bolt-component`, `bolt-system`, `bolt-lang` macros).

  Instantiates all 3 Universal Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`):
    - Proves 6 concrete counterexample theorems on verbatim `stepBolt` (MB-1..MB-6).
    - Proves all 3 Universal Laws on minimally patched `stepBoltHardened`.
-/

import Solana.Protocols.MagicBlockBolt.Shared

namespace Solana.Protocols.MagicBlockBolt

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. First-Principles Ecosystem & Machine-Checked Counterexamples (MB-1..MB-6) -/

def isPermBolt (caller : Pubkey) : BoltAction → Prop
  | .initRegistry p | .initNewWorld p | .addEntity _ _ p | .delegateComponent p _ => p = caller
  | .addAuthority _ a _ | .removeAuthority _ a _ | .approveSystem _ a _ | .removeSystem _ a _
  | .destroyComponent a _ _ _ | .apply _ _ a _ _ _ | .applyWithSession _ _ a _ _ _ _ => a = caller
  | .initComponent p _ _ a isSig => p = caller ∧ (isSig = true → a = caller)

def mkRawBoltEco (initPred : BoltState → Prop) : DeFiEcosystem BoltState BoltAction :=
  { sys := { init := initPred, step := stepBolt }, isPermissionless := isPermBolt ATTACKER
    netValue := fun u s => s.lamports u, vaultBal := fun s k => (s.components k).lamports
    vaultLiabilities := fun s k => if (s.components k).initialized then COMP_RENT else 0
    maturedClaim := fun u k s => if (s.components k).initialized ∧ (s.components k).authority = u then (s.components k).lamports else 0
    receivedValue := fun u s s' => s'.lamports u - s.lamports u }

def victimBaseState (compAuth : Pubkey) : BoltState :=
  { registry := { initialized := true, worlds := 1 }
    worlds := fun k => if k = worldPda 0 then { initialized := true, id := 0, entities := 1, authorities := [VICTIM], permissionless := false, approvedSystems := [GOOD_SYSTEM], lamports := minBalance (worldSpace 1 1) } else {}
    entities := fun k => if k = ENTITY_0 then { initialized := true, id := 0, worldId := 0 } else {}
    components := fun k => if k = COMP_0 then { initialized := true, entityPk := ENTITY_0, worldId := 0, authority := compAuth, data := 42, lamports := COMP_RENT, delegated := false } else {}
    sessions := fun k => if k = SESSION_0 then { owner := SESSION_KEYS_ID, authority := VICTIM, sessionSigner := VICTIM, targetProgram := 999, validUntil := 1_000 } else {}
    lamports := fun k => if k = ATTACKER then 500 else if k = VICTIM then 5_000 else 0
    worldPks := [worldPda 0], compPks := [COMP_0], clock := 100, upgradeAuth := UPGRADE_AUTH }

/-- **COUNTEREXAMPLE 1 (MB-1 — CRITICAL, Law I Violated)**: `init_if_needed` hijacks VICTIM's component & steals `COMP_RENT`. -/
theorem counterexample_mb1_init_if_needed_theft_violates_noExtraction :
    ¬ NoRiskFreeExtraction (mkRawBoltEco (fun s => s = victimBaseState VICTIM)) ATTACKER := by
  intro hLaw; let s0 := victimBaseState VICTIM; let eco := mkRawBoltEco (fun s => s = s0)
  let s1 := s0.setComp COMP_0 { (s0.components COMP_0) with data := 0, authority := ATTACKER }
  have h1 : eco.sys.step s0 (.initComponent ATTACKER COMP_0 ENTITY_0 ATTACKER true) = .ok s1 := by
    simp [eco, mkRawBoltEco, stepBolt, s1, s0, victimBaseState, COMP_0, ENTITY_0, ATTACKER, VICTIM]
  let s2 := (s1.setLamports ATTACKER (s1.lamports ATTACKER + COMP_RENT)).setComp COMP_0 {}
  have h2 : eco.sys.step s1 (.destroyComponent ATTACKER ATTACKER ENTITY_0 COMP_0) = .ok s2 := by
    simp [eco, mkRawBoltEco, stepBolt, s2, s1, s0, victimBaseState, BoltState.setComp, COMP_0, ENTITY_0, ATTACKER, VICTIM, COMP_RENT]
  have hp1 : eco.isPermissionless (.initComponent ATTACKER COMP_0 ENTITY_0 ATTACKER true) := ⟨rfl, fun _ => rfl⟩
  have hp2 : eco.isPermissionless (.destroyComponent ATTACKER ATTACKER ENTITY_0 COMP_0) := rfl
  have hLe := hLaw s0 s2 (Reachable.init rfl)
    (ReachablePermissionless.step (ReachablePermissionless.step ReachablePermissionless.refl hp1 h1) hp2 h2)
  simp [mkRawBoltEco, s2, s1, s0, victimBaseState, BoltState.setComp, BoltState.setLamports, ATTACKER, COMP_RENT] at hLe

/-- **COUNTEREXAMPLE 2 (MB-2 — CRITICAL, Law I Violated)**: Unbound `world` in `apply` + `set_inner` hijacks World-owned component. -/
theorem counterexample_mb2_world_spoof_apply_violates_noExtraction :
    ¬ NoRiskFreeExtraction (mkRawBoltEco (fun s => s = victimBaseState WORLD_PROGRAM_ID)) ATTACKER := by
  intro hLaw; let s0 := victimBaseState WORLD_PROGRAM_ID; let eco := mkRawBoltEco (fun s => s = s0)
  let req := minBalance (worldSpace 0 0)
  let s1a := (s0.setLamports ATTACKER (s0.lamports ATTACKER - req)).setWorld (worldPda 1)
    { initialized := true, id := 1, entities := 0, authorities := [], permissionless := true, approvedSystems := [], lamports := req }
  let s1 := { s1a with registry := { initialized := true, worlds := 2 }, worldPks := worldPda 1 :: s0.worldPks }
  have h1 : eco.sys.step s0 (.initNewWorld ATTACKER) = .ok s1 := by
    simp [eco, mkRawBoltEco, stepBolt, s1, s1a, s0, victimBaseState, req, minBalance, worldSpace, BASE_WORLD_SPACE, RENT_PER_BYTE, worldPda, ATTACKER]
  let s2 := s1.setComp COMP_0 { (s1.components COMP_0) with data := 0, authority := ATTACKER }
  have h2 : eco.sys.step s1 (.apply (worldPda 1) EVIL_SYSTEM ATTACKER COMP_0 0 ATTACKER) = .ok s2 := by
    simp [eco, mkRawBoltEco, stepBolt, s2, s1, s1a, s0, victimBaseState, BoltState.setWorld, BoltState.setLamports, worldPda, COMP_0, ATTACKER, EVIL_SYSTEM, WORLD_PROGRAM_ID]
  let s3 := (s2.setLamports ATTACKER (s2.lamports ATTACKER + COMP_RENT)).setComp COMP_0 {}
  have h3 : eco.sys.step s2 (.destroyComponent ATTACKER ATTACKER ENTITY_0 COMP_0) = .ok s3 := by
    simp [eco, mkRawBoltEco, stepBolt, s3, s2, s1, s1a, s0, victimBaseState, BoltState.setComp, BoltState.setWorld, BoltState.setLamports, COMP_0, ENTITY_0, ATTACKER, COMP_RENT]
  have hp1 : eco.isPermissionless (.initNewWorld ATTACKER) := rfl
  have hp2 : eco.isPermissionless (.apply (worldPda 1) EVIL_SYSTEM ATTACKER COMP_0 0 ATTACKER) := rfl
  have hp3 : eco.isPermissionless (.destroyComponent ATTACKER ATTACKER ENTITY_0 COMP_0) := rfl
  have hLe := hLaw s0 s3 (Reachable.init rfl)
    (ReachablePermissionless.step (ReachablePermissionless.step (ReachablePermissionless.step ReachablePermissionless.refl hp1 h1) hp2 h2) hp3 h3)
  simp [mkRawBoltEco, s3, s2, s1, s1a, s0, victimBaseState, BoltState.setComp, BoltState.setWorld, BoltState.setLamports, req, minBalance, worldSpace, BASE_WORLD_SPACE, RENT_PER_BYTE, ATTACKER, COMP_RENT] at hLe

/-- **COUNTEREXAMPLE 3 (MB-3 — HIGH)**: Inverted `saturating_sub` in `remove_authority` permanently traps excess rent. -/
theorem counterexample_mb3_remove_authority_traps_rent :
    let s0 := victimBaseState VICTIM
    ∃ s1, stepBolt s0 (.removeAuthority 0 VICTIM VICTIM) = .ok s1 ∧
      s1.lamports VICTIM = s0.lamports VICTIM ∧ (s1.worlds (worldPda 0)).lamports > minBalance (worldSpace 0 1) := by
  let s0 := victimBaseState VICTIM
  refine ⟨s0.setWorld (worldPda 0) { (s0.worlds (worldPda 0)) with authorities := [] }, ?_, rfl, ?_⟩
  · simp [stepBolt, s0, victimBaseState, worldPda, minBalance, worldSpace, BASE_WORLD_SPACE, RENT_PER_BYTE, VICTIM]
  · simp [s0, victimBaseState, BoltState.setWorld, worldPda, minBalance, worldSpace, BASE_WORLD_SPACE, RENT_PER_BYTE]

/-- **COUNTEREXAMPLE 4 (MB-4 — CRITICAL)**: `initialize_new_world` leaves `authorities = []`, enabling front-run takeover. -/
theorem counterexample_mb4_empty_authorities_frontrun :
    let s0 := victimBaseState VICTIM
    ∃ s1 s2, stepBolt s0 (.initNewWorld VICTIM) = .ok s1 ∧
      stepBolt s1 (.addAuthority 1 ATTACKER ATTACKER) = .ok s2 ∧ (s2.worlds (worldPda 1)).authorities = [ATTACKER] := by
  let s0 := victimBaseState VICTIM; let req0 := minBalance (worldSpace 0 0); let req1 := minBalance (worldSpace 1 0)
  let s1a := (s0.setLamports VICTIM (s0.lamports VICTIM - req0)).setWorld (worldPda 1)
    { initialized := true, id := 1, entities := 0, authorities := [], permissionless := true, approvedSystems := [], lamports := req0 }
  let s1 := { s1a with registry := { initialized := true, worlds := 2 }, worldPks := worldPda 1 :: s0.worldPks }
  let s2 := (s1.setLamports ATTACKER (s1.lamports ATTACKER - (req1 - req0))).setWorld (worldPda 1)
    { (s1.worlds (worldPda 1)) with authorities := [ATTACKER], lamports := req0 + (req1 - req0) }
  refine ⟨s1, s2, ?_, ?_, by simp [s2, BoltState.setWorld]⟩
  · simp [stepBolt, s1, s1a, s0, victimBaseState, req0, minBalance, worldSpace, BASE_WORLD_SPACE, RENT_PER_BYTE, worldPda, VICTIM, ATTACKER]
  · simp [stepBolt, s2, s1, s1a, s0, victimBaseState, BoltState.setWorld, BoltState.setLamports, req0, req1, minBalance, worldSpace, BASE_WORLD_SPACE, RENT_PER_BYTE, worldPda, ATTACKER, VICTIM]

/-- **COUNTEREXAMPLE 5 (MB-5 — HIGH)**: `update_with_session` skips `validate()` when `authority == World::id()`. -/
theorem counterexample_mb5_session_bypass_world_authority :
    let s0 := victimBaseState WORLD_PROGRAM_ID
    ∃ s1, stepBolt s0 (.applyWithSession (worldPda 0) GOOD_SYSTEM ATTACKER COMP_0 SESSION_0 999 ATTACKER) = .ok s1 ∧
      (s1.components COMP_0).authority = ATTACKER ∧ (s1.components COMP_0).data = 999 := by
  let s0 := victimBaseState WORLD_PROGRAM_ID
  refine ⟨s0.setComp COMP_0 { (s0.components COMP_0) with data := 999, authority := ATTACKER }, ?_, by simp [BoltState.setComp], by simp [BoltState.setComp]⟩
  simp [stepBolt, s0, victimBaseState, worldPda, COMP_0, SESSION_0, SESSION_KEYS_ID, GOOD_SYSTEM, WORLD_PROGRAM_ID, ATTACKER]

/-- **COUNTEREXAMPLE 6 (MB-6 — HIGH)**: `delegate` omits authority check, freezing L1 `apply`. -/
theorem counterexample_mb6_permissionless_delegate_freeze :
    let s0 := victimBaseState VICTIM
    ∃ s1, stepBolt s0 (.delegateComponent ATTACKER COMP_0) = .ok s1 ∧
      ∀ wPk sysPk auth newData newAuth s2, stepBolt s1 (.apply wPk sysPk auth COMP_0 newData newAuth) ≠ .ok s2 := by
  let s0 := victimBaseState VICTIM; let s1 := s0.setComp COMP_0 { (s0.components COMP_0) with delegated := true }
  refine ⟨s1, by simp [stepBolt, s1, s0, victimBaseState, COMP_0], fun wPk sysPk auth newData newAuth s2 hOk => ?_⟩
  unfold stepBolt at hOk; dsimp only at hOk
  by_cases hw : (s1.worlds wPk).initialized = true
  · simp [s1, s0, victimBaseState, BoltState.setComp, COMP_0] at hOk; split at hOk <;> cases hOk
  · simp [hw] at hOk

/-! ### 2. Inductive Invariant & All 3 Universal First-Principles Laws (`stepBoltHardened`) -/

def BoltHardenedInv (s : BoltState) : Prop :=
  (∀ k, (s.components k).initialized = true → (s.components k).lamports ≥ COMP_RENT ∧ k ∈ s.compPks) ∧
  (∀ k, (s.worlds k).initialized = true →
    (s.worlds k).lamports ≥ minBalance (worldSpace (s.worlds k).authorities.length (s.worlds k).approvedSystems.length) ∧
    (s.worlds k).authorities.length ≥ 1 ∧ k ∈ s.worldPks) ∧
  s.worldPks.Nodup ∧ s.compPks.Nodup ∧ s.upgradeAuth ≠ ATTACKER

theorem stepBoltHardened_preserves_inv {s s' : BoltState} {a : BoltAction}
    (hInv : BoltHardenedInv s) (hOk : stepBoltHardened s a = .ok s') : BoltHardenedInv s' := by
  rcases hInv with ⟨hComp, hWorld, hNdW, hNdC, hUpg⟩
  cases a with
  | initRegistry _ => unfold stepBoltHardened at hOk; esplit hOk; injection hOk with h; subst h; exact ⟨hComp, hWorld, hNdW, hNdC, hUpg⟩
  | initNewWorld payer =>
      unfold stepBoltHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
      refine ⟨hComp, fun k hk => ?_, ?_, hNdC, hUpg⟩
      · by_cases hke : k = worldPda s.registry.worlds
        · subst hke; simp only [BoltState.setWorld, ↓reduceIte]; split <;> simp_all
        · simp only [BoltState.setWorld, hke, ↓reduceIte] at hk ⊢; have hw := hWorld k hk; exact ⟨hw.1, hw.2.1, by split <;> simp_all⟩
      · dsimp only; split
        · exact hNdW
        · exact List.nodup_cons.mpr ⟨by assumption, hNdW⟩
  | addAuthority wid auth newAuth =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds (worldPda wid)).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
      by_cases hHas : (s.worlds (worldPda wid)).authorities.contains newAuth = true
      · simp only [hHas, ↓reduceIte] at hOk; injection hOk with h; subst h; exact ⟨hComp, hWorld, hNdW, hNdC, hUpg⟩
      · simp only [hHas] at hOk; esplit hOk; injection hOk with h; subst h
        refine ⟨hComp, fun k hk => ?_, hNdW, hNdC, hUpg⟩
        by_cases hke : k = worldPda wid
        · subst hke; simp [BoltState.setWorld, BoltState.setLamports]; exact ⟨by omega, (hWorld _ hwi).2.2⟩
        · simp [BoltState.setWorld, BoltState.setLamports, hke] at hk ⊢; exact hWorld k hk
  | removeAuthority wid auth authDel =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds (worldPda wid)).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
      have hMemDel : authDel ∈ (s.worlds (worldPda wid)).authorities := by
        have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hLen : ¬ (s.worlds (worldPda wid)).authorities.length ≤ 1 := (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
      refine ⟨hComp, fun k hk => ?_, hNdW, hNdC, hUpg⟩
      by_cases hke : k = worldPda wid
      · subst hke; have hW := hWorld (worldPda wid) hwi; have hErEq := List.length_erase_of_mem hMemDel
        have hLe : minBalance (worldSpace ((s.worlds (worldPda wid)).authorities.erase authDel).length (s.worlds (worldPda wid)).approvedSystems.length) ≤
                   minBalance (worldSpace (s.worlds (worldPda wid)).authorities.length (s.worlds (worldPda wid)).approvedSystems.length) := by simp only [minBalance, worldSpace, RENT_PER_BYTE]; omega
        simp [BoltState.setWorld, BoltState.setLamports]; exact ⟨by omega, by omega, hW.2.2⟩
      · simp [BoltState.setWorld, BoltState.setLamports, hke] at hk ⊢; exact hWorld k hk
  | approveSystem wpk auth sysPk =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds wpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; injection hOk with h; subst h
      refine ⟨hComp, fun k hk => ?_, hNdW, hNdC, hUpg⟩
      by_cases hke : k = wpk
      · subst hke; simp [BoltState.setWorld, BoltState.setLamports]; exact ⟨by omega, (hWorld k hwi).2.1, (hWorld k hwi).2.2⟩
      · simp [BoltState.setWorld, BoltState.setLamports, hke] at hk ⊢; exact hWorld k hk
  | removeSystem wpk auth sysPk =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds wpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; injection hOk with h; subst h
      refine ⟨hComp, fun k hk => ?_, hNdW, hNdC, hUpg⟩
      by_cases hke : k = wpk
      · subst hke; have hW := hWorld k hwi; have hErLe := List.length_erase_le (l := (s.worlds k).approvedSystems) (a := sysPk)
        have hLe : minBalance (worldSpace (s.worlds k).authorities.length ((s.worlds k).approvedSystems.erase sysPk).length) ≤
                   minBalance (worldSpace (s.worlds k).authorities.length (s.worlds k).approvedSystems.length) := by simp only [minBalance, worldSpace, RENT_PER_BYTE]; omega
        simp [BoltState.setWorld, BoltState.setLamports]; exact ⟨by omega, hW.2.1, hW.2.2⟩
      · simp [BoltState.setWorld, BoltState.setLamports, hke] at hk ⊢; exact hWorld k hk
  | addEntity wpk epk _ =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds wpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; injection hOk with h; subst h
      refine ⟨hComp, fun k hk => ?_, hNdW, hNdC, hUpg⟩
      by_cases hke : k = wpk
      · subst hke; simp [BoltState.setWorld, BoltState.setEntity]; exact hWorld k hwi
      · simp [BoltState.setWorld, BoltState.setEntity, hke] at hk ⊢; exact hWorld k hk
  | initComponent payer cpk epk auth isSig =>
      unfold stepBoltHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
      refine ⟨fun k hk => ?_, hWorld, hNdW, ?_, hUpg⟩
      · by_cases hke : k = cpk
        · subst hke; simp only [BoltState.setComp, ↓reduceIte]; split <;> simp_all
        · simp only [BoltState.setComp, hke, ↓reduceIte] at hk ⊢; have hc := hComp k hk; exact ⟨hc.1, by split <;> simp_all⟩
      · dsimp only; split
        · exact hNdC
        · exact List.nodup_cons.mpr ⟨by assumption, hNdC⟩
  | destroyComponent auth recv epk cpk =>
      unfold stepBoltHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
      refine ⟨fun k hk => ?_, hWorld, hNdW, hNdC, hUpg⟩
      by_cases hke : k = cpk
      · subst hke; simp [BoltState.setComp] at hk
      · simp [BoltState.setComp, hke] at hk ⊢; exact hComp k hk
  | apply wpk sys auth cpk newData newAuth =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hci : (s.components cpk).initialized = true := by have := (ite_err_eq_ok hOk).1; cases hc : (s.components cpk).initialized <;> simp_all
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
      refine ⟨fun k hk => ?_, hWorld, hNdW, hNdC, hUpg⟩
      by_cases hke : k = cpk
      · subst hke; simp [BoltState.setComp]; exact hComp k hci
      · simp [BoltState.setComp, hke] at hk ⊢; exact hComp k hk
  | applyWithSession wpk sys auth cpk spk newData newAuth =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hci : (s.components cpk).initialized = true := by have := (ite_err_eq_ok hOk).1; cases hc : (s.components cpk).initialized <;> simp_all
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
      refine ⟨fun k hk => ?_, hWorld, hNdW, hNdC, hUpg⟩
      by_cases hke : k = cpk
      · subst hke; simp [BoltState.setComp]; exact hComp k hci
      · simp [BoltState.setComp, hke] at hk ⊢; exact hComp k hk
  | delegateComponent payer cpk =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hci : (s.components cpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; injection hOk with h; subst h
      refine ⟨fun k hk => ?_, hWorld, hNdW, hNdC, hUpg⟩
      by_cases hke : k = cpk
      · subst hke; simp [BoltState.setComp]; exact hComp k hci
      · simp [BoltState.setComp, hke] at hk ⊢; exact hComp k hk

def mkHardenedEco (initPred : BoltState → Prop) (caller : Pubkey) : DeFiEcosystem BoltState BoltAction :=
  { sys := { init := initPred, step := stepBoltHardened }, isPermissionless := isPermBolt caller
    netValue := fun u s => s.lamports u + sumCompRent u s.compPks s.components + sumWorldRent u s.worldPks s.worlds
    vaultBal := fun s k => (s.components k).lamports
    vaultLiabilities := fun s k => if (s.components k).initialized then COMP_RENT else 0
    maturedClaim := fun u k s => if (s.components k).initialized ∧ (s.components k).authority = u ∧ u = caller then (s.components k).lamports else 0
    receivedValue := fun u s s' => s'.lamports u - s.lamports u }

/-- **LAW II (`GlobalVaultSolvency`) — PROVED** on `stepBoltHardened`. -/
theorem boltHardened_globalVaultSolvency (initPred : BoltState → Prop) (caller : Pubkey)
    (hInit : ∀ s, initPred s → BoltHardenedInv s) : GlobalVaultSolvency (mkHardenedEco initPred caller) := by
  apply globalVaultSolvency_of_inv (mkHardenedEco initPred caller) BoltHardenedInv hInit (fun _ _ _ => stepBoltHardened_preserves_inv)
  intro s v hi; simp only [mkHardenedEco]
  cases hc : (s.components v).initialized
  · simp
  · simp; exact (hi.1 v hc).1

/-- **LAW I (`NoRiskFreeExtraction`) — PROVED** on `stepBoltHardened`. -/
theorem boltHardened_noRiskFreeExtraction (initPred : BoltState → Prop)
    (hInit : ∀ s, initPred s → BoltHardenedInv s) : NoRiskFreeExtraction (mkHardenedEco initPred ATTACKER) ATTACKER := by
  apply noRiskFreeExtraction_of_step (mkHardenedEco initPred ATTACKER) BoltHardenedInv ATTACKER
    (inductive_invariant _ BoltHardenedInv hInit (fun _ _ _ => stepBoltHardened_preserves_inv)) (fun _ _ _ => stepBoltHardened_preserves_inv)
  intro s a s' ⟨hComp, hWorld, hNdW, hNdC, hUpg⟩ hPerm hOk
  simp only [mkHardenedEco] at hOk
  cases a with
  | initRegistry _ => unfold stepBoltHardened at hOk; esplit hOk; injection hOk with h; subst h; exact Nat.le_refl _
  | initNewWorld payer =>
      subst hPerm; unfold stepBoltHardened at hOk; dsimp only at hOk; esplit hOk
      have hNotInit : (s.worlds (worldPda s.registry.worlds)).initialized = false := by
        have := (ite_err_eq_ok hOk).1; cases hw : (s.worlds (worldPda s.registry.worlds)).initialized <;> simp_all
      replace hOk := (ite_err_eq_ok hOk).2
      have hGe : ¬ s.lamports ATTACKER < minBalance (worldSpace 1 0) := (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
      simp only [mkHardenedEco, BoltState.setLamports, BoltState.setWorld, ↓reduceIte]
      by_cases hMem : worldPda s.registry.worlds ∈ s.worldPks
      · simp only [hMem, ↓reduceIte]
        have hUp := sumWorldRent_update (u := ATTACKER) (pk := worldPda s.registry.worlds) (f := s.worlds)
          (v := { initialized := true, id := s.registry.worlds, entities := 0, authorities := [ATTACKER], permissionless := true, approvedSystems := [], lamports := minBalance (worldSpace 1 0) }) hNdW hMem
        simp only [hNotInit, Bool.false_and, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.true_and] at hUp; omega
      · simp only [hMem, ↓reduceIte, sumWorldRent, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.true_and]; rw [sumWorldRent_not_mem hMem]; omega
  | addAuthority wid auth newAuth =>
      subst hPerm; unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds (worldPda wid)).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hCont : (s.worlds (worldPda wid)).authorities.contains ATTACKER = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact List.contains_iff_mem.mpr this
      replace hOk := (ite_err_eq_ok hOk).2
      by_cases hHas : (s.worlds (worldPda wid)).authorities.contains newAuth = true
      · simp only [hHas, ↓reduceIte] at hOk; injection hOk with h; subst h; exact Nat.le_refl _
      · simp only [hHas] at hOk; have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
        have hUp := sumWorldRent_update (u := ATTACKER) (pk := worldPda wid) (f := s.worlds)
          (v := { (s.worlds (worldPda wid)) with authorities := (s.worlds (worldPda wid)).authorities ++ [newAuth], lamports := (s.worlds (worldPda wid)).lamports + (minBalance (worldSpace ((s.worlds (worldPda wid)).authorities ++ [newAuth]).length (s.worlds (worldPda wid)).approvedSystems.length) - (s.worlds (worldPda wid)).lamports) }) hNdW (hWorld _ hwi).2.2
        have hCont2 : ((s.worlds (worldPda wid)).authorities ++ [newAuth]).contains ATTACKER = true :=
          List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp hCont))
        simp only [mkHardenedEco, BoltState.setLamports, BoltState.setWorld, hwi, hCont, hCont2, Bool.true_and, ↓reduceIte] at hUp ⊢; omega
  | removeAuthority wid auth authDel =>
      subst hPerm; unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds (worldPda wid)).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hCont : (s.worlds (worldPda wid)).authorities.contains ATTACKER = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact List.contains_iff_mem.mpr this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; injection hOk with h; subst h
      have hUp := sumWorldRent_update (u := ATTACKER) (pk := worldPda wid) (f := s.worlds)
        (v := { (s.worlds (worldPda wid)) with authorities := (s.worlds (worldPda wid)).authorities.erase authDel, lamports := (s.worlds (worldPda wid)).lamports - ((s.worlds (worldPda wid)).lamports - minBalance (worldSpace ((s.worlds (worldPda wid)).authorities.erase authDel).length (s.worlds (worldPda wid)).approvedSystems.length)) }) hNdW (hWorld _ hwi).2.2
      simp only [mkHardenedEco, BoltState.setLamports, BoltState.setWorld, hwi, hCont, Bool.true_and, ↓reduceIte] at hUp ⊢; split at hUp <;> omega
  | approveSystem wpk auth sysPk =>
      subst hPerm; unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds wpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hCont : (s.worlds wpk).authorities.contains ATTACKER = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact List.contains_iff_mem.mpr this
      replace hOk := (ite_err_eq_ok hOk).2; have hGe := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
      have hUp := sumWorldRent_update (u := ATTACKER) (pk := wpk) (f := s.worlds)
        (v := { (s.worlds wpk) with permissionless := false, approvedSystems := if (s.worlds wpk).approvedSystems.contains sysPk then (s.worlds wpk).approvedSystems else (s.worlds wpk).approvedSystems ++ [sysPk], lamports := (s.worlds wpk).lamports + (minBalance (worldSpace (s.worlds wpk).authorities.length (if (s.worlds wpk).approvedSystems.contains sysPk then (s.worlds wpk).approvedSystems else (s.worlds wpk).approvedSystems ++ [sysPk]).length) - (s.worlds wpk).lamports) }) hNdW (hWorld _ hwi).2.2
      simp only [mkHardenedEco, BoltState.setLamports, BoltState.setWorld, hwi, hCont, Bool.true_and, ↓reduceIte] at hUp ⊢; omega
  | removeSystem wpk auth sysPk =>
      subst hPerm; unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds wpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2
      have hCont : (s.worlds wpk).authorities.contains ATTACKER = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact List.contains_iff_mem.mpr this
      replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
      have hUp := sumWorldRent_update (u := ATTACKER) (pk := wpk) (f := s.worlds)
        (v := { (s.worlds wpk) with approvedSystems := (s.worlds wpk).approvedSystems.erase sysPk, lamports := (s.worlds wpk).lamports - ((s.worlds wpk).lamports - minBalance (worldSpace (s.worlds wpk).authorities.length ((s.worlds wpk).approvedSystems.erase sysPk).length)) }) hNdW (hWorld _ hwi).2.2
      simp only [mkHardenedEco, BoltState.setLamports, BoltState.setWorld, hwi, hCont, Bool.true_and, ↓reduceIte] at hUp ⊢; omega
  | addEntity wpk epk _ =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hwi : (s.worlds wpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; injection hOk with h; subst h
      have hUp := sumWorldRent_update (u := ATTACKER) (pk := wpk) (f := s.worlds) (v := { (s.worlds wpk) with entities := (s.worlds wpk).entities + 1 }) hNdW (hWorld _ hwi).2.2
      simp only [mkHardenedEco, BoltState.setWorld, BoltState.setEntity] at hUp ⊢; omega
  | initComponent payer cpk epk auth isSig =>
      rcases hPerm with ⟨hPayer, _⟩; subst hPayer; unfold stepBoltHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk
      have hNotInit : (s.components cpk).initialized = false := by have := (ite_err_eq_ok hOk).1; cases hc : (s.components cpk).initialized <;> simp_all
      replace hOk := (ite_err_eq_ok hOk).2; have hGe : ¬ s.lamports ATTACKER < COMP_RENT := (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
      simp only [mkHardenedEco, BoltState.setLamports, BoltState.setComp, ↓reduceIte]
      by_cases hMem : cpk ∈ s.compPks
      · simp only [hMem, ↓reduceIte]
        have hUp := sumCompRent_update (u := ATTACKER) (pk := cpk) (f := s.components)
          (v := { initialized := true, entityPk := epk, worldId := (s.entities epk).worldId, authority := auth, data := 0, lamports := COMP_RENT, delegated := false }) hNdC hMem
        simp only [hNotInit, Bool.false_and, Bool.true_and] at hUp
        by_cases hA : auth = ATTACKER <;> simp [hA] at hUp ⊢ <;> omega
      · simp only [hMem, ↓reduceIte, sumCompRent, Bool.true_and]; rw [sumCompRent_not_mem hMem]
        by_cases hA : auth = ATTACKER <;> simp [hA] <;> omega
  | destroyComponent auth recv epk cpk =>
      subst hPerm; unfold stepBoltHardened at hOk; dsimp only at hOk
      have hci : (s.components cpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk
      have hAuth : (s.components cpk).authority = ATTACKER := by
        have h := (ite_err_eq_ok hOk).1; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
        exact Classical.byContradiction fun hne => h (Ne.symm hne) (Ne.symm hUpg)
      replace hOk := (ite_err_eq_ok hOk).2; injection hOk with h; subst h
      have hUp := sumCompRent_update (u := ATTACKER) (pk := cpk) (f := s.components) (v := {}) hNdC (hComp _ hci).2
      simp only [mkHardenedEco, BoltState.setLamports, BoltState.setComp, hci, hAuth, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hUp ⊢
      by_cases hR : ATTACKER = recv <;> simp [hR] at hUp ⊢ <;> omega
  | apply wpk sys auth cpk newData newAuth =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hci : (s.components cpk).initialized = true := by have := (ite_err_eq_ok hOk).1; cases hc : (s.components cpk).initialized <;> simp_all
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
      have hUp := sumCompRent_update (u := ATTACKER) (pk := cpk) (f := s.components) (v := { (s.components cpk) with data := newData }) hNdC (hComp _ hci).2
      simp only [mkHardenedEco, BoltState.setComp] at hUp ⊢; omega
  | applyWithSession wpk sys auth cpk spk newData newAuth =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hci : (s.components cpk).initialized = true := by have := (ite_err_eq_ok hOk).1; cases hc : (s.components cpk).initialized <;> simp_all
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with h; subst h
      have hUp := sumCompRent_update (u := ATTACKER) (pk := cpk) (f := s.components) (v := { (s.components cpk) with data := newData }) hNdC (hComp _ hci).2
      simp only [mkHardenedEco, BoltState.setComp] at hUp ⊢; omega
  | delegateComponent payer cpk =>
      unfold stepBoltHardened at hOk; dsimp only at hOk
      have hci : (s.components cpk).initialized = true := by have := (ite_err_eq_ok hOk).1; simp at this; exact this
      replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; injection hOk with h; subst h
      have hUp := sumCompRent_update (u := ATTACKER) (pk := cpk) (f := s.components) (v := { (s.components cpk) with delegated := true }) hNdC (hComp _ hci).2
      simp only [mkHardenedEco, BoltState.setComp] at hUp ⊢; omega

/-- **LAW III (`VaultLiveness`) — PROVED** on `stepBoltHardened`. -/
theorem boltHardened_vaultLiveness (initPred : BoltState → Prop) (caller : Pubkey)
    (hInit : ∀ s, initPred s → BoltHardenedInv s) : VaultLiveness (mkHardenedEco initPred caller) (fun _ => True) := by
  apply vaultLiveness_of_inv (mkHardenedEco initPred caller) BoltHardenedInv (fun _ => True) hInit (fun _ _ _ => stepBoltHardened_preserves_inv)
  intro s u k _ _ hPos; simp only [mkHardenedEco] at hPos
  split at hPos
  · rename_i hCond; rcases hCond with ⟨hci, hAuth, hEq⟩
    let c := s.components k; let s' := (s.setLamports u (s.lamports u + c.lamports)).setComp k {}
    refine ⟨.destroyComponent u u c.entityPk k, s', hEq, ?_, ?_⟩
    · simp only [mkHardenedEco, stepBoltHardened, s', c, hci, hAuth, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false, decide_false, Bool.false_and, ↓reduceIte]
    · simp only [mkHardenedEco, s', c, BoltState.setComp, BoltState.setLamports, hci, hAuth, hEq, and_self, ↓reduceIte]; omega
  · omega

end Solana.Protocols.MagicBlockBolt
