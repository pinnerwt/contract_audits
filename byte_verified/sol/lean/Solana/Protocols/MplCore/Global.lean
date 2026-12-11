/-
  Solana/Protocols/MplCore/Global.lean — Formal Security Verification of Metaplex Core (`mpl-core`)
  Program: `mpl-core` (`CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d`, native Rust, `overflow-checks = true`)

  Findings proved as concrete Lean 4 counterexamples:
    1. HIGH (Lockup Bypass & `Authority::None` Immutability Break):
       `processor/transfer.rs:101-112` + `plugins/internal/owner_managed/freeze_execute.rs:42-105` —
       `transfer` unconditionally resets `record.authority = Authority::Owner` for all owner-managed
       plugins (`manager() == Authority::Owner`), including `FreezeExecute { frozen: true }` (which
       does not block `transfer`) and plugins locked with `Authority::None`. A permissionless
       self-transfer (`new_owner = owner`) lets the owner reclaim authority and unfreeze/remove
       `FreezeExecute` (and also leaks 32 trailing bytes when shrinking `Address` -> `Owner`).
    2. HIGH (Permanent Freeze Lockup Bypass):
       `plugins/internal/permanent/permanent_freeze_delegate.rs:41-90` &
       `permanent_freeze_execute.rs:41-83` + `processor/revoke_plugin_authority.rs:65-104` —
       Unlike `FreezeDelegate`/`FreezeExecute`, neither `PermanentFreezeDelegate` nor
       `PermanentFreezeExecute` overrides `validate_revoke_plugin_authority`. While `frozen == true`
       and delegated to a third-party escrow (`Authority::Address`), `UpdateAuthority` can revoke
       the delegate's authority and immediately unfreeze the asset.
    3. MEDIUM (Law III `VaultLiveness` — Permanent Group Brick):
       `plugins/internal/permanent/permanent_burn_delegate.rs:41-52` + `plugins/lifecycle.rs:733` +
       `utils/mod.rs:283-285` + `processor/remove_assets_from_group.rs:83` + `close_group.rs:48-54` —
       `PermanentBurnDelegate` (discriminant 8) precedes `Groups` (discriminant 18) in `BTreeMap`
       and returns `ForceApproved`, short-circuiting `Groups::validate_burn`. Burning a group-member
       asset leaves its key stranded in `GroupV1.assets`; `remove_assets_from_group_v1` then fails
       deserializing the `Key::Uninitialized` asset, permanently bricking `close_group_v1`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MplCore

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples

def ASSET_RENT_KEY : Pubkey := 9001
def GROUP_RENT_KEY : Pubkey := 9002

inductive CoreError where
  | invalidAuthority | noApprovals | invalidPlugin | invalidPluginSetting
  | deserializationError | groupMustBeEmpty | numericalOverflow
  deriving DecidableEq, Repr

abbrev CoreResult (α : Type) := Except CoreError α

private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {b : Except ε α} {v : α}
    (h : (if c then .error e else b) = .ok v) : ¬c ∧ b = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

/-! ### Part 1: Core Authority, Fee-Split & Royalties Primitives -/

/-- `state/mod.rs`: `Authority` enum for plugin records. -/
inductive CoreAuthority where
  | none | owner | updateAuthority | address (pk : Pubkey)
  deriving DecidableEq, Repr

/-- Serialized Borsh byte length of `CoreAuthority` (`1` for unit variants, `33` for `Address`). -/
def CoreAuthority.serializedLen : CoreAuthority → Nat
  | .address _ => 33
  | _ => 1

/-- `processor/collect.rs:43-85`: 50/50 protocol fee split above rent-exempt minimum. -/
def calcCollectSplit (accountLamports rentMin : Nat) : CoreResult (Nat × Nat × Nat) :=
  if accountLamports < rentMin then .error .numericalOverflow
  else
    let fee := accountLamports - rentMin
    let split1 := fee / 2
    .ok (split1, fee - split1, rentMin)

theorem calcCollectSplit_conserves {lamports rentMin s1 s2 rem : Nat}
    (hOk : calcCollectSplit lamports rentMin = .ok (s1, s2, rem)) :
    s1 + s2 + rem = lamports ∧ rem = rentMin ∧ rentMin ≤ lamports := by
  unfold calcCollectSplit at hOk
  have ⟨hGe, hEq⟩ := ite_err_eq_ok hOk
  injection hEq with hEq; cases hEq; omega

/-- `plugins/internal/authority_managed/royalties.rs:79-92`: royalty bounds check. -/
def validateRoyalties (basisPoints : Nat) (percentages : List Nat) : CoreResult Unit :=
  if basisPoints > 10000 then .error .invalidPluginSetting
  else if percentages.foldl (fun acc p => min 255 (acc + p)) 0 ≠ 100 then .error .invalidPluginSetting
  else .ok ()

theorem validateRoyalties_bp_le {bp : Nat} {ps : List Nat}
    (hOk : validateRoyalties bp ps = .ok ()) : bp ≤ 10000 := by
  unfold validateRoyalties at hOk
  have ⟨hLe, _⟩ := ite_err_eq_ok hOk; omega

/-! ### Part 2: Concrete Counterexamples 1–3 (Actual Buggy `mpl-core` Logic) -/

/-- State modeling an Asset with `FreezeExecute`, `PermanentFreezeDelegate`,
    `PermanentBurnDelegate`, and `Groups` membership. -/
structure BuggyCoreState where
  (owner updateAuthority assetKey groupKey : Pubkey)
  (assetUninitialized freezeExecPresent freezeExecFrozen : Bool)
  freezeExecAuthority : CoreAuthority
  (permFreezePresent permFreezeFrozen : Bool)
  permFreezeAuthority : CoreAuthority
  permBurnPresent     : Bool
  permBurnAuthority   : CoreAuthority
  (inGroup groupClosed : Bool)
  (accountDataLen liveDataLen : Nat)
  deriving DecidableEq, Repr

/-- `utils/mod.rs:476-508`: `resolve_pubkey_to_authorities`. -/
def matchesAuthority (s : BuggyCoreState) (signer : Pubkey) : CoreAuthority → Bool
  | .none => false
  | .owner => signer == s.owner
  | .updateAuthority => signer == s.updateAuthority
  | .address pk => signer == pk

/-- `processor/transfer.rs:78-115` (ACTUAL BUGGY CODE):
    `FreezeExecute` has `check_transfer == None` (`lifecycle.rs:176-185`), resets EVERY owner-managed
    plugin to `Authority::Owner` (`transfer.rs:104-108`), and saves without resizing (`transfer.rs:111`). -/
def stepTransferBuggy (s : BuggyCoreState) (signer newOwner : Pubkey) : CoreResult BuggyCoreState :=
  if s.assetUninitialized then .error .deserializationError
  else if s.permFreezePresent ∧ s.permFreezeFrozen then .error .invalidAuthority
  else if signer ≠ s.owner then .error .noApprovals
  else
    let oldLen := s.freezeExecAuthority.serializedLen
    let newAuth := if s.freezeExecPresent then CoreAuthority.owner else s.freezeExecAuthority
    .ok { s with
      owner := newOwner
      freezeExecAuthority := newAuth
      liveDataLen := s.liveDataLen - (oldLen - newAuth.serializedLen) }

/-- `processor/update_plugin.rs:55-90` for `FreezeExecute`. -/
def stepUpdateFreezeExec (s : BuggyCoreState) (signer : Pubkey) (newFrozen : Bool) : CoreResult BuggyCoreState :=
  if s.assetUninitialized then .error .deserializationError
  else if ¬s.freezeExecPresent then .error .invalidPlugin
  else if ¬matchesAuthority s signer s.freezeExecAuthority then .error .noApprovals
  else .ok { s with freezeExecFrozen := newFrozen }

/-- `processor/execute.rs:66-85` + `freeze_execute.rs:45-54`. -/
def stepExecuteCheck (s : BuggyCoreState) (signer : Pubkey) : CoreResult Unit :=
  if s.assetUninitialized then .error .deserializationError
  else if s.freezeExecPresent ∧ s.freezeExecFrozen then .error .invalidAuthority
  else if signer ≠ s.owner then .error .noApprovals
  else .ok ()

/-- `processor/revoke_plugin_authority.rs:65-104` + `permanent_freeze_delegate.rs:41-90` (ACTUAL BUGGY CODE):
    `PermanentFreezeDelegate` omits `validate_revoke_plugin_authority`, so `frozen == true` is unchecked. -/
def stepRevokePermFreezeBuggy (s : BuggyCoreState) (signer : Pubkey) : CoreResult BuggyCoreState :=
  if s.assetUninitialized then .error .deserializationError
  else if ¬s.permFreezePresent then .error .invalidPlugin
  else if s.permFreezeAuthority == .none then .error .invalidAuthority
  else if signer ≠ s.updateAuthority ∧ ¬matchesAuthority s signer s.permFreezeAuthority then
    .error .noApprovals
  else .ok { s with permFreezeAuthority := .updateAuthority }

/-- `processor/update_plugin.rs:55-90` for `PermanentFreezeDelegate`. -/
def stepUpdatePermFreeze (s : BuggyCoreState) (signer : Pubkey) (newFrozen : Bool) : CoreResult BuggyCoreState :=
  if s.assetUninitialized then .error .deserializationError
  else if ¬s.permFreezePresent then .error .invalidPlugin
  else if ¬matchesAuthority s signer s.permFreezeAuthority then .error .noApprovals
  else .ok { s with permFreezeFrozen := newFrozen }

/-- `processor/burn.rs:86-107` + `permanent_burn_delegate.rs:41-52` + `lifecycle.rs:733` (ACTUAL BUGGY CODE):
    `PermanentBurnDelegate` returns `ForceApproved`, short-circuiting `Groups::validate_burn`. -/
def stepBurnBuggy (s : BuggyCoreState) (signer : Pubkey) : CoreResult BuggyCoreState :=
  if s.assetUninitialized then .error .deserializationError
  else if s.permBurnPresent && matchesAuthority s signer s.permBurnAuthority then
    .ok { s with assetUninitialized := true }
  else if s.permFreezePresent ∧ s.permFreezeFrozen then .error .invalidAuthority
  else if s.inGroup then .error .invalidAuthority
  else if signer ≠ s.owner then .error .noApprovals
  else .ok { s with assetUninitialized := true }

/-- `processor/remove_assets_from_group.rs:83`: `AssetV1::load` fails on burned (`Key::Uninitialized`) assets. -/
def stepRemoveAssetFromGroup (s : BuggyCoreState) : CoreResult BuggyCoreState :=
  if s.assetUninitialized then .error .deserializationError
  else if ¬s.inGroup then .error .invalidPlugin
  else .ok { s with inGroup := false }

/-- `processor/close_group.rs:48-54`: requires `group.assets.is_empty()`. -/
def stepCloseGroup (s : BuggyCoreState) : CoreResult BuggyCoreState :=
  if s.inGroup then .error .groupMustBeEmpty
  else .ok { s with groupClosed := true }

/-- **COUNTEREXAMPLE 1 (HIGH — `transfer.rs:101-112` + `freeze_execute.rs:42-105`)**:
    Self-transfer resets `FreezeExecute` authority from `Address 500` (or `Authority::None`) to `.owner`,
    leaking 32 trailing bytes and letting the owner immediately unfreeze and execute. -/
theorem counterexample_transfer_bypasses_freeze_execute_and_authority_none :
    let sAddr : BuggyCoreState := {
      owner := 10, updateAuthority := 20, assetKey := 100, groupKey := 200,
      assetUninitialized := false,
      freezeExecPresent := true, freezeExecFrozen := true, freezeExecAuthority := .address 500,
      permFreezePresent := false, permFreezeFrozen := false, permFreezeAuthority := .updateAuthority,
      permBurnPresent := false, permBurnAuthority := .updateAuthority,
      inGroup := false, groupClosed := false, accountDataLen := 180, liveDataLen := 180 }
    let sNone : BuggyCoreState := { sAddr with freezeExecAuthority := .none, accountDataLen := 148, liveDataLen := 148 }
    (stepExecuteCheck sAddr 10 = .error .invalidAuthority) ∧
    (∃ s1 s2,
      stepTransferBuggy sAddr 10 10 = .ok s1 ∧ s1.freezeExecAuthority = .owner ∧
      s1.liveDataLen + 32 = s1.accountDataLen ∧
      stepUpdateFreezeExec s1 10 false = .ok s2 ∧ stepExecuteCheck s2 10 = .ok ()) ∧
    (∃ s1' s2',
      stepTransferBuggy sNone 10 10 = .ok s1' ∧ s1'.freezeExecAuthority = .owner ∧
      stepUpdateFreezeExec s1' 10 false = .ok s2' ∧ stepExecuteCheck s2' 10 = .ok ()) := by
  exact ⟨rfl, ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl, rfl⟩⟩

/-- **COUNTEREXAMPLE 2 (HIGH — `permanent_freeze_delegate.rs:41-90` + `revoke_plugin_authority.rs:65-104`)**:
    While `PermanentFreezeDelegate { frozen: true }` is delegated to escrow `Address 500`,
    `updateAuthority` (20) revokes the escrow's authority, unfreezes, and transfers out. -/
theorem counterexample_revoke_bypasses_permanent_freeze_delegate :
    let s0 : BuggyCoreState := {
      owner := 10, updateAuthority := 20, assetKey := 100, groupKey := 200,
      assetUninitialized := false,
      freezeExecPresent := false, freezeExecFrozen := false, freezeExecAuthority := .owner,
      permFreezePresent := true, permFreezeFrozen := true, permFreezeAuthority := .address 500,
      permBurnPresent := false, permBurnAuthority := .updateAuthority,
      inGroup := false, groupClosed := false, accountDataLen := 180, liveDataLen := 180 }
    stepTransferBuggy s0 10 99 = .error .invalidAuthority ∧
    ∃ s1 s2 s3,
      stepRevokePermFreezeBuggy s0 20 = .ok s1 ∧ s1.permFreezeAuthority = .updateAuthority ∧
      stepUpdatePermFreeze s1 20 false = .ok s2 ∧
      stepTransferBuggy s2 10 99 = .ok s3 ∧ s3.owner = 99 := by
  exact ⟨rfl, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- **COUNTEREXAMPLE 3 (MEDIUM — Law III `VaultLiveness`: `permanent_burn_delegate.rs:41-52` + `close_group.rs:48-54`)**:
    `PermanentBurnDelegate` burns a group-member asset by short-circuiting `Groups::validate_burn`,
    leaving `inGroup = true` on a `Key::Uninitialized` asset and permanently bricking `close_group_v1`. -/
theorem counterexample_perm_burn_bricks_group_liveness :
    let s0 : BuggyCoreState := {
      owner := 10, updateAuthority := 20, assetKey := 100, groupKey := 200,
      assetUninitialized := false,
      freezeExecPresent := false, freezeExecFrozen := false, freezeExecAuthority := .owner,
      permFreezePresent := false, permFreezeFrozen := false, permFreezeAuthority := .updateAuthority,
      permBurnPresent := true, permBurnAuthority := .updateAuthority,
      inGroup := true, groupClosed := false, accountDataLen := 180, liveDataLen := 180 }
    ∃ s1,
      stepBurnBuggy s0 20 = .ok s1 ∧ s1.assetUninitialized = true ∧ s1.inGroup = true ∧
      stepRemoveAssetFromGroup s1 = .error .deserializationError ∧
      stepCloseGroup s1 = .error .groupMustBeEmpty := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 3: Remediated Metaplex Core System & All 3 Universal First-Principles Laws -/

structure MplCoreState where
  (owner updateAuthority : Pubkey)
  (assetRentMin assetLamports groupRentMin groupLamports recipient1Bal recipient2Bal ownerLamports : Nat)
  (assetBurned frozen inGroup groupClosed : Bool)
  deriving DecidableEq, Repr

inductive MplCoreAction where
  | transfer (signer newOwner : Pubkey)
  | collectFees
  | removeFromGroup (signer : Pubkey)
  | burnAsset (signer : Pubkey)
  | closeGroup (signer : Pubkey)
  | setFreeze (signer : Pubkey) (newFrozen : Bool)
  deriving DecidableEq, Repr

def mplCoreStep (s : MplCoreState) (a : MplCoreAction) : RuntimeResult MplCoreState :=
  match a with
  | .transfer signer newOwner =>
      if s.assetBurned ∨ s.frozen ∨ signer ≠ s.owner then .error (.ProgramError 1)
      else .ok { s with owner := newOwner }
  | .collectFees =>
      if s.assetBurned then .error (.ProgramError 1)
      else if s.assetLamports < s.assetRentMin then .error (.ProgramError 2)
      else
        let fee := s.assetLamports - s.assetRentMin
        let s1 := fee / 2
        .ok { s with
          assetLamports := s.assetRentMin
          recipient1Bal := s.recipient1Bal + s1
          recipient2Bal := s.recipient2Bal + (fee - s1) }
  | .removeFromGroup signer =>
      if s.assetBurned ∨ ¬s.inGroup ∨ signer ≠ s.updateAuthority then .error (.ProgramError 1)
      else .ok { s with inGroup := false }
  | .burnAsset signer =>
      if s.assetBurned ∨ s.frozen ∨ s.inGroup ∨ signer ≠ s.owner then .error (.ProgramError 1)
      else if s.assetLamports < s.assetRentMin then .error (.ProgramError 2)
      else .ok { s with
        assetBurned := true
        assetLamports := s.assetLamports - s.assetRentMin
        ownerLamports := s.ownerLamports + s.assetRentMin }
  | .closeGroup signer =>
      if s.groupClosed ∨ s.inGroup ∨ signer ≠ s.updateAuthority then .error (.ProgramError 1)
      else if s.groupLamports < s.groupRentMin then .error (.ProgramError 2)
      else .ok { s with groupClosed := true, groupLamports := s.groupLamports - s.groupRentMin }
  | .setFreeze signer newFrozen =>
      if s.assetBurned ∨ signer ≠ s.updateAuthority then .error (.ProgramError 1)
      else .ok { s with frozen := newFrozen }

def mplCoreInit (s : MplCoreState) : Prop :=
  s.assetBurned = false ∧ s.groupClosed = false ∧ s.assetRentMin > 0 ∧
  s.assetLamports ≥ s.assetRentMin ∧ s.groupLamports ≥ s.groupRentMin

def mplCoreInv (s : MplCoreState) : Prop :=
  (s.assetBurned = false → s.assetLamports ≥ s.assetRentMin) ∧
  (s.groupClosed = false → s.groupLamports ≥ s.groupRentMin) ∧
  (s.inGroup = true → s.assetBurned = false)

theorem mplCoreInv_init {s : MplCoreState} (h : mplCoreInit s) : mplCoreInv s := by
  rcases h with ⟨hB, _, _, hAR, hGR⟩; exact ⟨fun _ => hAR, fun _ => hGR, fun _ => hB⟩

theorem mplCoreInv_step {s s' : MplCoreState} {a : MplCoreAction}
    (hInv : mplCoreInv s) (hStep : mplCoreStep s a = .ok s') : mplCoreInv s' := by
  rcases hInv with ⟨hAR, hGR, hGrp⟩
  cases a with
  | transfer _ _ =>
      unfold mplCoreStep at hStep; have ⟨_, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      exact ⟨hAR, hGR, hGrp⟩
  | collectFees =>
      unfold mplCoreStep at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1; injection hEq with hEq; subst hEq
      exact ⟨fun _ => Nat.le_refl _, hGR, hGrp⟩
  | removeFromGroup _ =>
      unfold mplCoreStep at hStep; have ⟨_, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      exact ⟨hAR, hGR, by intro h; simp at h⟩
  | burnAsset _ =>
      unfold mplCoreStep at hStep
      have ⟨hCond, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1; injection hEq with hEq; subst hEq
      refine ⟨by intro h; simp at h, hGR, fun hIn => absurd hIn (fun hin => hCond (Or.inr (Or.inr (Or.inl hin))))⟩
  | closeGroup _ =>
      unfold mplCoreStep at hStep
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1; injection hEq with hEq; subst hEq
      exact ⟨hAR, by intro h; simp at h, hGrp⟩
  | setFreeze _ _ =>
      unfold mplCoreStep at hStep; have ⟨_, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
      exact ⟨hAR, hGR, hGrp⟩

def mplCoreEco (attacker : Pubkey) : DeFiEcosystem MplCoreState MplCoreAction where
  sys := { init := mplCoreInit, step := mplCoreStep }
  isPermissionless := fun a =>
    match a with
    | .collectFees => True
    | .transfer signer _ => signer = attacker
    | .burnAsset _ => True
    | _ => False
  netValue := fun pk s =>
    if pk == s.owner then s.ownerLamports + (if s.assetBurned then 0 else s.assetRentMin) else 0
  vaultBal := fun s v =>
    if v == ASSET_RENT_KEY then s.assetLamports
    else if v == GROUP_RENT_KEY then s.groupLamports else 0
  vaultLiabilities := fun s v =>
    if v == ASSET_RENT_KEY then (if s.assetBurned then 0 else s.assetRentMin)
    else if v == GROUP_RENT_KEY then (if s.groupClosed then 0 else s.groupRentMin) else 0
  maturedClaim := fun u v s =>
    if v == ASSET_RENT_KEY && u == s.owner && !s.assetBurned && !s.inGroup then s.assetRentMin else 0
  receivedValue := fun u s s' =>
    if u == s.owner then s'.ownerLamports - s.ownerLamports else 0

/-- **Law I (`NoRiskFreeExtraction`)** for remediated `mpl-core`. -/
theorem mpl_core_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction (mplCoreEco attacker) attacker := by
  have hReach : ∀ s, Reachable (mplCoreEco attacker).sys s → mplCoreInv s :=
    inductive_invariant (mplCoreEco attacker).sys mplCoreInv (fun _ h => mplCoreInv_init h)
      (fun _ _ _ hi hs => mplCoreInv_step hi hs)
  apply noRiskFreeExtraction_of_step (mplCoreEco attacker) mplCoreInv attacker hReach
  · intro s a s' hi hs; exact mplCoreInv_step hi hs
  · intro s a s' _ hPerm hStep
    dsimp only [mplCoreEco] at hStep hPerm
    cases a with
    | collectFees =>
        unfold mplCoreStep at hStep
        have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1; injection hEq with hEq; subst hEq
        simp [mplCoreEco]
    | transfer signer newOwner =>
        have hSig : signer = attacker := hPerm; subst hSig
        unfold mplCoreStep at hStep
        have ⟨hCond, hEq⟩ := ite_err_eq_ok hStep; injection hEq with hEq; subst hEq
        have hNotBurn : s.assetBurned = false := by
          cases hb : s.assetBurned
          · rfl
          · exact absurd (Or.inl hb) hCond
        have hOwn : signer = s.owner := by
          by_cases hEqO : signer = s.owner
          · exact hEqO
          · exact absurd (Or.inr (Or.inr hEqO)) hCond
        simp only [mplCoreEco, hNotBurn, Bool.false_eq_true, ↓reduceIte, hOwn, beq_self_eq_true]
        by_cases h1 : s.owner = newOwner <;> simp [h1]
    | burnAsset _ =>
        unfold mplCoreStep at hStep
        have ⟨hCond, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1; injection hEq with hEq; subst hEq
        have hNotBurn : s.assetBurned = false := by
          cases hb : s.assetBurned
          · rfl
          · exact absurd (Or.inl hb) hCond
        simp only [mplCoreEco, hNotBurn, Bool.false_eq_true, ↓reduceIte]
        by_cases h : attacker = s.owner <;> simp [h] <;> omega
    | removeFromGroup _ => cases hPerm
    | closeGroup _ => cases hPerm
    | setFreeze _ _ => cases hPerm

/-- **Law II (`GlobalVaultSolvency`)** for remediated `mpl-core`. -/
theorem mpl_core_law2_global_vault_solvency (attacker : Pubkey) :
    GlobalVaultSolvency (mplCoreEco attacker) := by
  apply globalVaultSolvency_of_inv (mplCoreEco attacker) mplCoreInv
  · intro s h; exact mplCoreInv_init h
  · intro s a s' hi hs; exact mplCoreInv_step hi hs
  · intro s v hInv
    rcases hInv with ⟨hAR, hGR, _⟩; simp only [mplCoreEco]
    by_cases hv1 : v = ASSET_RENT_KEY
    · subst hv1; simp only [beq_self_eq_true, ↓reduceIte]
      cases hb : s.assetBurned
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hAR hb
      · simp
    · have hNe1 : (v == ASSET_RENT_KEY) = false := beq_false_of_ne hv1
      simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
      by_cases hv2 : v = GROUP_RENT_KEY
      · subst hv2; simp only [beq_self_eq_true, ↓reduceIte]
        cases hc : s.groupClosed
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hGR hc
        · simp
      · have hNe2 : (v == GROUP_RENT_KEY) = false := beq_false_of_ne hv2; simp [hNe2]

/-- **Law III (`VaultLiveness`)** for remediated `mpl-core`. -/
theorem mpl_core_law3_vault_liveness (attacker : Pubkey) :
    VaultLiveness (mplCoreEco attacker) (fun s => s.assetBurned = false ∧ s.frozen = false) := by
  apply vaultLiveness_of_inv (mplCoreEco attacker) mplCoreInv (fun s => s.assetBurned = false ∧ s.frozen = false)
  · intro s h; exact mplCoreInv_init h
  · intro s a s' hi hs; exact mplCoreInv_step hi hs
  · intro s u v hInv hUnp hPos
    rcases hInv with ⟨hAR, _, _⟩; rcases hUnp with ⟨hNotBurn, hNotFrz⟩
    simp only [mplCoreEco] at hPos
    split at hPos
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
      rcases hCond with ⟨⟨⟨hv, hu⟩, _⟩, hNotGrp⟩; subst hu
      have hGe : s.assetLamports ≥ s.assetRentMin := hAR hNotBurn
      refine ⟨.burnAsset s.owner, { s with
          assetBurned := true,
          assetLamports := s.assetLamports - s.assetRentMin,
          ownerLamports := s.ownerLamports + s.assetRentMin },
        trivial, ?_, ?_⟩
      · dsimp only [mplCoreEco]; unfold mplCoreStep
        have hNotLt : ¬(s.assetLamports < s.assetRentMin) := Nat.not_lt.mpr hGe
        simp [hNotBurn, hNotFrz, hNotGrp, hNotLt]
      · simp only [mplCoreEco, beq_self_eq_true, ↓reduceIte, hNotBurn, hNotGrp, hv,
          Bool.not_false, Bool.and_self]; omega
    · omega

end Solana.Protocols.MplCore
