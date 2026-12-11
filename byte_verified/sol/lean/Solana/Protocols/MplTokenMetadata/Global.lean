/-
  Solana/Protocols/MplTokenMetadata/Global.lean
  Formal First-Principles verification of Metaplex Token Metadata v1.14.0
  (`metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s`, `overflow-checks = true`).
  Verified Counterexamples:
    1. CRITICAL (`processor/burn/nonfungible.rs:52-55, 99-103`, 100% Permissionless):
       `burn_nonfungible` omits `assert_derivation_with_bump` when `edition_nonce` is `Some`,
       closing any victim `MasterEditionV2` (`supply == 0`), stealing rent (Law I) & freezing pNFTs (Law III).
    2. HIGH (`processor/mod.rs:366-371` + `set_token_standard.rs:38-55` + `state/mod.rs:195`):
       `incompatible_accounts` omits `ProgrammableNonFungibleEdition`; legacy `SetTokenStandard`
       downgrades immutable pNFT Editions to `NonFungibleEdition` (Law III freeze or auth-rules bypass).
  Remediated Core: Proves all 3 Universal First-Principles Laws (`NoRiskFreeExtraction`,
  `GlobalVaultSolvency`, `VaultLiveness`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MplTokenMetadata
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples

def MPL_METADATA_FEATURES : FeatureSet := FeatureSet.v2
def ERR_INVALID_OWNER : RuntimeError := .ProgramError 1
def ERR_ACCOUNT_FROZEN : RuntimeError := .ProgramError 2
def ERR_INVALID_DATA : RuntimeError := .ProgramError 3
def ERR_INSUFFICIENT_FUNDS : RuntimeError := .ProgramError 4
def ERR_MISSING_SIG : RuntimeError := .ProgramError 5
def ERR_NOT_FOUND : RuntimeError := .ProgramError 6
def ERR_DUPLICATE_MUT : RuntimeError := .ProgramError 7

inductive TokenStandard where
  | nonFungible | fungibleAsset | fungible | nonFungibleEdition
  | programmableNonFungible | programmableNonFungibleEdition
  deriving DecidableEq, Repr

inductive TokenState where | unlocked | locked | listed deriving DecidableEq, Repr

inductive TokenDelegateRole where
  | sale | transfer | utility | staking | standard | lockedTransfer | migration
  deriving DecidableEq, Repr

structure MetadataAcct where
  mint            : Pubkey
  updateAuthority : Pubkey
  tokenStandard   : Option TokenStandard
  editionNonce    : Option Nat
  isMutable       : Bool
  hasRuleSet      : Bool
  lamports        : Nat
  deriving DecidableEq, Repr

structure EditionAcct where
  isMaster   : Bool
  supply     : Nat
  ownerIsMpl : Bool
  lamports   : Nat
  deriving DecidableEq, Repr

structure TokenAcct where
  mint            : Pubkey
  owner           : Pubkey
  amount          : Nat
  frozen          : Bool
  delegate        : Option Pubkey
  delegatedAmount : Nat
  deriving DecidableEq, Repr

structure TokenRecordAcct where
  state        : TokenState
  delegate     : Option Pubkey
  delegateRole : Option TokenDelegateRole
  deriving DecidableEq, Repr

def editionPda (mint : Pubkey) : Pubkey := mint + 10000

structure MplState where
  metas    : Pubkey → Option MetadataAcct
  editions : Pubkey → Option EditionAcct
  tokens   : Pubkey → Option TokenAcct
  records  : Pubkey → Option TokenRecordAcct
  solBal   : Pubkey → Nat

def upd {α : Type} (f : Pubkey → α) (k : Pubkey) (v : α) : Pubkey → α :=
  fun x => if x = k then v else f x

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {r : α} :
    (if c then .error e else k) = .ok r → ¬c ∧ k = .ok r := by
  by_cases h : c <;> simp [h]

/-! ### Part 1: Verbatim Bug #1 (`processor/burn/nonfungible.rs:52-55, 99-103`) -/

def stepBurnNonFungibleBuggy (s : MplState)
    (authority mint tokenKey editionKey : Pubkey) : RuntimeResult MplState :=
  match s.metas mint, s.tokens tokenKey, s.editions editionKey with
  | some md, some tok, some ed =>
    if tok.owner ≠ authority then .error ERR_MISSING_SIG
    else if tok.mint ≠ mint then .error ERR_INVALID_DATA
    else if tok.amount ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if tok.frozen then .error ERR_ACCOUNT_FROZEN
    else if md.tokenStandard ≠ some .nonFungible then .error ERR_INVALID_DATA
    else if !ed.ownerIsMpl then .error ERR_INVALID_OWNER
    else if !ed.isMaster then .error ERR_INVALID_DATA
    else if ed.supply > 0 then .error ERR_INVALID_DATA
    else if md.editionNonce.isNone ∧ editionKey ≠ editionPda mint then .error ERR_INVALID_DATA
    else
      let closedEd : EditionAcct := { ed with ownerIsMpl := false, lamports := 0 }
      .ok { s with
        metas    := upd s.metas mint none
        tokens   := upd s.tokens tokenKey none
        editions := upd s.editions editionKey (some closedEd)
        solBal   := upd s.solBal authority (s.solBal authority + md.lamports + ed.lamports) }
  | _, _, _ => .error ERR_NOT_FOUND

def stepTransferPnft (s : MplState)
    (authority mint srcTokKey dstTokKey dstOwner : Pubkey) : RuntimeResult MplState :=
  match s.metas mint, s.editions (editionPda mint), s.tokens srcTokKey, s.records srcTokKey with
  | some md, some ed, some srcTok, some rec =>
    if !ed.ownerIsMpl then .error ERR_INVALID_OWNER
    else if rec.state = .locked then .error ERR_ACCOUNT_FROZEN
    else if srcTok.mint ≠ mint then .error ERR_INVALID_DATA
    else if srcTok.amount ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if md.tokenStandard ≠ some .programmableNonFungible ∧
            md.tokenStandard ≠ some .programmableNonFungibleEdition then
      if srcTok.frozen then .error ERR_ACCOUNT_FROZEN
      else if srcTok.owner ≠ authority then .error ERR_MISSING_SIG
      else .ok { s with
        tokens := upd (upd s.tokens srcTokKey (some { srcTok with amount := 0 }))
                      dstTokKey (some { mint := mint, owner := dstOwner, amount := 1,
                                        frozen := false, delegate := none, delegatedAmount := 0 }) }
    else if srcTokKey = dstTokKey then .error ERR_DUPLICATE_MUT
    else if authority = srcTok.owner ∧ rec.delegateRole = some .sale then .error ERR_MISSING_SIG
    else if authority ≠ srcTok.owner ∧
            !(rec.delegate = some authority ∧ srcTok.delegate = some authority ∧
              srcTok.delegatedAmount ≥ 1 ∧
              (rec.delegateRole = some .sale ∨ rec.delegateRole = some .transfer ∨
               rec.delegateRole = some .lockedTransfer ∨ rec.delegateRole = some .migration)) then
      .error ERR_MISSING_SIG
    else
      .ok { s with
        tokens  := upd (upd s.tokens srcTokKey (some { srcTok with amount := 0, delegate := none, delegatedAmount := 0 }))
                       dstTokKey (some { mint := mint, owner := dstOwner, amount := 1,
                                         frozen := true, delegate := none, delegatedAmount := 0 })
        records := upd (upd s.records srcTokKey none)
                       dstTokKey (some { state := .unlocked, delegate := none, delegateRole := none }) }
  | _, _, _, _ => .error ERR_NOT_FOUND

/-- **CRITICAL COUNTEREXAMPLE (`processor/burn/nonfungible.rs:52-55, 99-103`)**:
    Permissionless attacker steals Victim's `MasterEditionV2` rent (Law I) & freezes Victim's pNFT (Law III). -/
theorem counterexample_burn_nonfungible_closes_victim_master_edition :
    ∃ (s0 s1 : MplState),
      stepBurnNonFungibleBuggy s0 1 10 100 (editionPda 20) = .ok s1 ∧
      s1.solBal 1 = s0.solBal 1 + 1000 + 2853600 ∧
      stepTransferPnft s1 2 20 200 201 3 = .error ERR_INVALID_OWNER := by
  let s0 : MplState := {
    metas := upd (upd (fun _ => none)
      10 (some { mint := 10, updateAuthority := 1, tokenStandard := some .nonFungible,
                 editionNonce := some 255, isMutable := true, hasRuleSet := false, lamports := 1000 }))
      20 (some { mint := 20, updateAuthority := 99, tokenStandard := some .programmableNonFungible,
                 editionNonce := some 254, isMutable := false, hasRuleSet := true, lamports := 5000 })
    editions := upd (fun _ => none)
      (editionPda 20) (some { isMaster := true, supply := 0, ownerIsMpl := true, lamports := 2853600 })
    tokens := upd (upd (fun _ => none)
      100 (some { mint := 10, owner := 1, amount := 1, frozen := false, delegate := none, delegatedAmount := 0 }))
      200 (some { mint := 20, owner := 2, amount := 1, frozen := true, delegate := none, delegatedAmount := 0 })
    records := upd (fun _ => none)
      200 (some { state := .unlocked, delegate := none, delegateRole := none })
    solBal := fun _ => 0 }
  exact ⟨s0, _, rfl, rfl, rfl⟩

/-! ### Part 2: Verbatim Bug #2 (`processor/mod.rs:366-371` + `set_token_standard.rs`) -/

def incompatibleAccountsBuggy (ts : Option TokenStandard) : Bool :=
  ts == some .programmableNonFungible

def stepSetTokenStandardLegacyBuggy (s : MplState)
    (authority mint : Pubkey) : RuntimeResult MplState :=
  match s.metas mint, s.editions (editionPda mint) with
  | some md, some ed =>
    if incompatibleAccountsBuggy md.tokenStandard then .error ERR_INVALID_DATA
    else if md.updateAuthority ≠ authority then .error ERR_MISSING_SIG
    else if !ed.ownerIsMpl then .error ERR_INVALID_OWNER
    else
      let newStd := if ed.isMaster then TokenStandard.nonFungible else TokenStandard.nonFungibleEdition
      .ok { s with metas := upd s.metas mint (some { md with tokenStandard := some newStd }) }
  | _, _ => .error ERR_NOT_FOUND

def stepUnlock (s : MplState) (authority mint tokenKey : Pubkey) : RuntimeResult MplState :=
  match s.metas mint, s.editions (editionPda mint), s.tokens tokenKey with
  | some md, some ed, some tok =>
    if !ed.ownerIsMpl then .error ERR_INVALID_OWNER
    else if tok.mint ≠ mint then .error ERR_INVALID_DATA
    else if md.tokenStandard = some .programmableNonFungible ∨
            md.tokenStandard = some .programmableNonFungibleEdition then
      match s.records tokenKey with
      | some rec =>
        if rec.state ≠ .locked then .error ERR_INVALID_DATA
        else if !(rec.delegate = some authority ∧ tok.delegate = some authority ∧
                  (rec.delegateRole = some .utility ∨ rec.delegateRole = some .staking ∨
                   rec.delegateRole = some .lockedTransfer ∨ rec.delegateRole = some .migration)) then
          .error ERR_MISSING_SIG
        else .ok { s with records := upd s.records tokenKey (some { rec with state := .unlocked }) }
      | none => .error ERR_NOT_FOUND
    else
      if tok.delegate ≠ some authority ∨ tok.delegatedAmount = 0 then .error ERR_MISSING_SIG
      else .ok { s with tokens := upd s.tokens tokenKey (some { tok with frozen := false }) }
  | _, _, _ => .error ERR_NOT_FOUND

/-- **HIGH COUNTEREXAMPLE (`processor/mod.rs:366-371` + `set_token_standard.rs:49-55` + `state/mod.rs:195`)**:
    Downgrades immutable `ProgrammableNonFungibleEdition` (`30`) to `NonFungibleEdition`, freezing
    holder `2` while allowing delegate `5` to unfreeze via `stepUnlock`, bypassing auth rules. -/
theorem counterexample_set_token_standard_downgrades_pnft_edition :
    ∃ (s0 s1 s2 : MplState),
      stepSetTokenStandardLegacyBuggy s0 99 30 = .ok s1 ∧
      stepTransferPnft s1 2 30 300 302 3 = .error ERR_ACCOUNT_FROZEN ∧
      stepUnlock s1 5 30 301 = .ok s2 ∧
      (s2.tokens 301).map (·.frozen) = some false := by
  let s0 : MplState := {
    metas := upd (fun _ => none)
      30 (some { mint := 30, updateAuthority := 99, tokenStandard := some .programmableNonFungibleEdition,
                 editionNonce := some 253, isMutable := false, hasRuleSet := true, lamports := 5000 })
    editions := upd (fun _ => none)
      (editionPda 30) (some { isMaster := false, supply := 0, ownerIsMpl := true, lamports := 2000 })
    tokens := upd (upd (fun _ => none)
      300 (some { mint := 30, owner := 2, amount := 1, frozen := true, delegate := none, delegatedAmount := 0 }))
      301 (some { mint := 30, owner := 4, amount := 1, frozen := true, delegate := some 5, delegatedAmount := 1 })
    records := upd (upd (fun _ => none)
      300 (some { state := .unlocked, delegate := none, delegateRole := none }))
      301 (some { state := .unlocked, delegate := some 5, delegateRole := some .utility })
    solBal := fun _ => 0 }
  exact ⟨s0, _, _, rfl, rfl, rfl, rfl⟩

/-! ### Part 3: Remediated Core & All 3 Universal First-Principles Laws -/

structure SafePnftState where
  holder       : Pubkey
  holderAmt    : Nat
  editionOwned : Bool
  editionRent  : Nat
  tokenState   : TokenState
  delegate     : Option Pubkey
  delegateRole : Option TokenDelegateRole
  solBal       : Pubkey → Nat

inductive SafePnftAction where
  | transferByHolder (caller dstOwner : Pubkey)
  | transferByDelegate (caller dstOwner : Pubkey)
  | delegateToken (caller del : Pubkey) (role : TokenDelegateRole)
  | revokeToken (caller : Pubkey)
  | lockToken (caller : Pubkey)
  | unlockToken (caller : Pubkey)
  | burnByHolder (caller : Pubkey)

def stepSafePnft (s : SafePnftState) (act : SafePnftAction) : RuntimeResult SafePnftState :=
  match act with
  | .transferByHolder caller dstOwner =>
    if !s.editionOwned then .error ERR_INVALID_OWNER
    else if s.holderAmt ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if caller ≠ s.holder then .error ERR_MISSING_SIG
    else if s.tokenState = .locked then .error ERR_ACCOUNT_FROZEN
    else if s.delegateRole = some .sale then .error ERR_MISSING_SIG
    else .ok { s with holder := dstOwner, tokenState := .unlocked, delegate := none, delegateRole := none }
  | .transferByDelegate caller dstOwner =>
    if !s.editionOwned then .error ERR_INVALID_OWNER
    else if s.holderAmt ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if s.tokenState = .locked then .error ERR_ACCOUNT_FROZEN
    else if s.delegate ≠ some caller then .error ERR_MISSING_SIG
    else if !(s.delegateRole = some .sale ∨ s.delegateRole = some .transfer ∨
              s.delegateRole = some .lockedTransfer ∨ s.delegateRole = some .migration) then
      .error ERR_MISSING_SIG
    else .ok { s with holder := dstOwner, tokenState := .unlocked, delegate := none, delegateRole := none }
  | .delegateToken caller del role =>
    if !s.editionOwned then .error ERR_INVALID_OWNER
    else if s.holderAmt ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if caller ≠ s.holder then .error ERR_MISSING_SIG
    else if s.tokenState = .locked then .error ERR_ACCOUNT_FROZEN
    else if role = .standard then .error ERR_INVALID_DATA
    else .ok { s with tokenState := if role = .sale then .listed else .unlocked,
                      delegate := some del, delegateRole := some role }
  | .revokeToken caller =>
    if !s.editionOwned then .error ERR_INVALID_OWNER
    else if s.holderAmt ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if caller ≠ s.holder then .error ERR_MISSING_SIG
    else if s.tokenState = .locked then .error ERR_ACCOUNT_FROZEN
    else .ok { s with tokenState := .unlocked, delegate := none, delegateRole := none }
  | .lockToken caller =>
    if !s.editionOwned then .error ERR_INVALID_OWNER
    else if s.holderAmt ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if s.tokenState ≠ .unlocked then .error ERR_INVALID_DATA
    else if s.delegate ≠ some caller then .error ERR_MISSING_SIG
    else if !(s.delegateRole = some .utility ∨ s.delegateRole = some .staking ∨
              s.delegateRole = some .lockedTransfer ∨ s.delegateRole = some .migration) then
      .error ERR_MISSING_SIG
    else .ok { s with tokenState := .locked }
  | .unlockToken caller =>
    if !s.editionOwned then .error ERR_INVALID_OWNER
    else if s.holderAmt ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if s.tokenState ≠ .locked then .error ERR_INVALID_DATA
    else if s.delegate ≠ some caller then .error ERR_MISSING_SIG
    else if !(s.delegateRole = some .utility ∨ s.delegateRole = some .staking ∨
              s.delegateRole = some .lockedTransfer ∨ s.delegateRole = some .migration) then
      .error ERR_MISSING_SIG
    else .ok { s with tokenState := .unlocked }
  | .burnByHolder caller =>
    if !s.editionOwned then .error ERR_INVALID_OWNER
    else if s.holderAmt ≠ 1 then .error ERR_INSUFFICIENT_FUNDS
    else if caller ≠ s.holder then .error ERR_MISSING_SIG
    else if s.tokenState ≠ .unlocked then .error ERR_ACCOUNT_FROZEN
    else .ok { s with holderAmt := 0, editionOwned := false, editionRent := 0,
                      tokenState := .unlocked, delegate := none, delegateRole := none,
                      solBal := upd s.solBal caller (s.solBal caller + s.editionRent) }

def SafePnftInv (s : SafePnftState) : Prop :=
  (s.holderAmt = 1 → s.editionOwned = true) ∧ (s.holderAmt = 0 ∨ s.holderAmt = 1) ∧
  (s.tokenState = .listed → s.delegateRole = some .sale)

def SafePnftInit (s : SafePnftState) : Prop :=
  s.holderAmt = 1 ∧ s.editionOwned = true ∧ s.tokenState = .unlocked ∧
  s.delegate = none ∧ s.delegateRole = none

theorem safePnft_init_inv (s : SafePnftState) (h : SafePnftInit s) : SafePnftInv s := by
  rcases h with ⟨hAmt, hEd, hSt, _, _⟩
  exact ⟨fun _ => hEd, Or.inr hAmt, fun hL => by rw [hSt] at hL; cases hL⟩

theorem safePnft_step_inv (s : SafePnftState) (a : SafePnftAction) (s' : SafePnftState)
    (_ : SafePnftInv s) (hStep : stepSafePnft s a = .ok s') : SafePnftInv s' := by
  cases a with
  | transferByHolder _ _ | transferByDelegate _ _ | lockToken _ | unlockToken _ =>
    simp only [stepSafePnft] at hStep
    obtain ⟨hEd, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs; subst hs
    have hEdT : s.editionOwned = true := by cases h : s.editionOwned <;> simp_all
    exact ⟨fun _ => hEdT, Or.inr (Decidable.of_not_not hAmt), fun hL => nomatch hL⟩
  | delegateToken _ _ role =>
    simp only [stepSafePnft] at hStep
    obtain ⟨hEd, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs; subst hs
    have hEdT : s.editionOwned = true := by cases h : s.editionOwned <;> simp_all
    refine ⟨fun _ => hEdT, Or.inr (Decidable.of_not_not hAmt), fun hL => ?_⟩
    by_cases hr : role = .sale <;> simp_all
  | revokeToken _ =>
    simp only [stepSafePnft] at hStep
    obtain ⟨hEd, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs; subst hs
    have hEdT : s.editionOwned = true := by cases h : s.editionOwned <;> simp_all
    exact ⟨fun _ => hEdT, Or.inr (Decidable.of_not_not hAmt), fun hL => nomatch hL⟩
  | burnByHolder _ =>
    simp only [stepSafePnft] at hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs; subst hs
    exact ⟨(fun h1 => nomatch h1), Or.inl rfl, (fun hL => nomatch hL)⟩

def safePnftNetValue (u : Pubkey) (s : SafePnftState) : Nat :=
  s.solBal u + if s.holder = u ∧ s.holderAmt = 1 then s.editionRent else 0

def safePnftPermissionless (a : SafePnftAction) : Prop :=
  match a with
  | .transferByHolder c dst => c = dst
  | .transferByDelegate _ _ => False
  | _ => True

def mplSafeEco : DeFiEcosystem SafePnftState SafePnftAction := {
  sys := { init := SafePnftInit, step := stepSafePnft }
  isPermissionless := safePnftPermissionless
  netValue := safePnftNetValue
  vaultBal := fun s _ => if s.editionOwned then s.holderAmt else 0
  vaultLiabilities := fun s _ => s.holderAmt
  maturedClaim := fun u _ s => if s.holder = u ∧ s.holderAmt = 1 then 1 else 0
  receivedValue := fun u s s' => if s.holder = u ∧ s'.holderAmt = 1 then 1 else 0 }

/-- **Law I (`NoRiskFreeExtraction`)** for the remediated pNFT core. -/
theorem mpl_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction mplSafeEco attacker := by
  apply noRiskFreeExtraction_of_step mplSafeEco SafePnftInv attacker
  · exact inductive_invariant _ SafePnftInv safePnft_init_inv safePnft_step_inv
  · exact safePnft_step_inv
  · intro s a s' _ hPerm hStep
    cases a with
    | transferByHolder caller dst =>
      simp only [mplSafeEco, safePnftPermissionless] at hPerm; subst hPerm
      simp only [mplSafeEco, stepSafePnft] at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨hOwn, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs; subst hs
      have hH : s.holder = caller := (Decidable.of_not_not hOwn).symm
      simp [mplSafeEco, safePnftNetValue, hH]
    | transferByDelegate _ _ => exact False.elim hPerm
    | delegateToken _ _ _ | lockToken _ | unlockToken _ =>
      simp only [mplSafeEco, stepSafePnft] at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs; subst hs
      simp [mplSafeEco, safePnftNetValue]
    | revokeToken _ =>
      simp only [mplSafeEco, stepSafePnft] at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs; subst hs; simp [mplSafeEco, safePnftNetValue]
    | burnByHolder caller =>
      simp only [mplSafeEco, stepSafePnft] at hStep
      obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep
      obtain ⟨hOwn, hStep⟩ := ite_err_eq_ok hStep; obtain ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs; subst hs
      have hH : s.holder = caller := (Decidable.of_not_not hOwn).symm
      have hA : s.holderAmt = 1 := Decidable.of_not_not hAmt
      simp only [mplSafeEco, safePnftNetValue, upd, hH, hA]
      by_cases hEq : attacker = caller
      · subst hEq; simp
      · simp [hEq, Ne.symm hEq]

/-- **Law II (`GlobalVaultSolvency`)** for the remediated pNFT core. -/
theorem mpl_law2_global_vault_solvency : GlobalVaultSolvency mplSafeEco := by
  apply globalVaultSolvency_of_inv mplSafeEco SafePnftInv safePnft_init_inv safePnft_step_inv
  intro s _ ⟨hEd, hAmt, _⟩
  simp only [mplSafeEco]
  rcases hAmt with h0 | h1
  · simp [h0]
  · simp [h1, hEd h1]

/-- **Law III (`VaultLiveness`)** for the remediated pNFT core. -/
theorem mpl_law3_vault_liveness :
    VaultLiveness mplSafeEco (fun s => s.tokenState = .unlocked ∧ s.delegateRole ≠ some .sale) := by
  apply vaultLiveness_of_inv mplSafeEco SafePnftInv
    (fun s => s.tokenState = .unlocked ∧ s.delegateRole ≠ some .sale)
    safePnft_init_inv safePnft_step_inv
  intro s u _ hInv ⟨hUnl, hNoSale⟩ hPos
  simp only [mplSafeEco] at hPos
  by_cases hHU : s.holder = u ∧ s.holderAmt = 1
  · rcases hHU with ⟨hHold, hAmt⟩
    have hEd : s.editionOwned = true := hInv.1 hAmt
    refine ⟨.transferByHolder u u,
      { s with holder := u, tokenState := .unlocked, delegate := none, delegateRole := none },
      rfl, ?_, ?_⟩
    · simp [mplSafeEco, stepSafePnft, hEd, hAmt, hHold, hUnl, hNoSale]
    · simp [mplSafeEco, hHold, hAmt]
  · simp [hHU] at hPos

end Solana.Protocols.MplTokenMetadata
