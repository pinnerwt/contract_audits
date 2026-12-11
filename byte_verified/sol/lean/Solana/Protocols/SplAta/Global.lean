/-
  Solana/Protocols/SplAta/Global.lean — First-Principles Verification of SPL Associated Token Account
  (`spl-ata`: Classic `program/src/` + Pinocchio `pinocchio/program/src/`).
  Instantiates Law I (`NoRiskFreeExtraction`), Law II (`GlobalVaultSolvency`), Law III (`VaultLiveness`),
  and proves 3 concrete counterexamples (TransferHook permanent freeze, Pinocchio unverified CPI + active
  borrow across `unsafe`, and Pinocchio `CreateIdempotent` whitelist differential).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.SplAta
open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-! ### 1. Error Codes & Account State -/
def ERR_INVALID_OWNER         : Nat := 0   -- `AssociatedTokenAccountError::InvalidOwner`
def ERR_INVALID_SEEDS         : Nat := 1   -- `ProgramError::InvalidSeeds`
def ERR_ILLEGAL_OWNER         : Nat := 2   -- `ProgramError::IllegalOwner`
def ERR_INVALID_ACCOUNT_DATA  : Nat := 3   -- `ProgramError::InvalidAccountData`
def ERR_INCORRECT_PROGRAM_ID  : Nat := 4   -- `ProgramError::IncorrectProgramId`
def ERR_MISSING_SIGNATURE     : Nat := 5   -- `ProgramError::MissingRequiredSignature`
def ERR_INSUFFICIENT_FUNDS    : Nat := 6   -- `ProgramError::InsufficientFunds`
def ERR_UNINITIALIZED         : Nat := 7   -- `ProgramError::UninitializedAccount`
def ERR_TRANSFER_HOOK_MISSING : Nat := 10  -- Token-2022 `TransferHook` missing extra accounts
def ERR_WITHHELD_TOKENS       : Nat := 11  -- Token-2022 `CloseAccount` with `withheld_amount > 0`

inductive CreateMode where | always | idempotent
  deriving DecidableEq, Repr, Inhabited

structure MintInfo where
  ownerProg       : Pubkey
  decimals        : Nat
  hasTransferFee  : Bool
  hasTransferHook : Bool
  requiredSpace   : Nat
  deriving DecidableEq, Repr, Inhabited

structure AtaAccount where
  ownerProg      : Pubkey
  lamports       : Nat
  space          : Nat
  initialized    : Bool
  immutableOwner : Bool
  tokenOwner     : Pubkey
  mint           : Pubkey
  amount         : Nat
  withheldFee    : Nat
  deriving DecidableEq, Repr, Inhabited

structure MultisigInfo where
  initialized : Bool
  m           : Nat
  signers     : List Pubkey
  deriving DecidableEq, Repr, Inhabited

structure AtaWorld where
  ataPda                : Pubkey → Pubkey → Pubkey → Pubkey
  accounts              : Pubkey → AtaAccount
  mints                 : Pubkey → MintInfo
  multisigs             : Pubkey → Option MultisigInfo
  wallets               : Pubkey → Nat
  rentMin               : Nat → Nat
  lastCpiTarget         : Option Pubkey
  activeMintBorrowOnCpi : Bool

def AtaWorld.setAcc (s : AtaWorld) (pk : Pubkey) (acc : AtaAccount) : AtaWorld :=
  { s with accounts := fun k => if k = pk then acc else s.accounts k }

def AtaWorld.setWallet (s : AtaWorld) (pk : Pubkey) (bal : Nat) : AtaWorld :=
  { s with wallets := fun k => if k = pk then bal else s.wallets k }

/-- `pinocchio/program/src/recover.rs:181-217`: distinct configured multisig signer count. -/
def multisigAuthorized (msig : MultisigInfo) (provided : List Pubkey) : Bool :=
  msig.initialized && ((msig.signers.filter (fun pk => provided.contains pk)).eraseDups.length ≥ msig.m)
/-- Required lamport top-up under pre-funding (`tools/account.rs:26-29`, `CreateAccountAllowPrefund`). -/
def prefundRequired (rentMinLamports existingLamports : Nat) : Nat :=
  max rentMinLamports 1 - existingLamports
/-- Pinocchio space calculation (`pinocchio/program/src/create.rs:126-135`, `size.rs:31-76`). -/
def pinocchioReqSpace (tokenProg : Pubkey) (mInfo : MintInfo) (lenHint : Option Nat) : Nat :=
  match lenHint with
  | some h => if tokenProg = SPL_TOKEN_2022_PROGRAM_ID then h else mInfo.requiredSpace
  | none   => mInfo.requiredSpace
/-- Shared post-validation state update for `RecoverNested` (transfer_checked + close_account). -/
def applyRecoverNested (s : AtaWorld) (nestedAta destAta wallet cpiTarget : Pubkey)
    (activeMintBorrow : Bool) : AtaWorld :=
  let nestedAcc := s.accounts nestedAta; let destAcc := s.accounts destAta
  let closedNested : AtaAccount := {
    nestedAcc with ownerProg := SYSTEM_PROGRAM_ID, lamports := 0, space := 0,
                   initialized := false, amount := 0, withheldFee := 0
  }
  let s1 := ((s.setAcc nestedAta closedNested).setAcc destAta
              { destAcc with amount := destAcc.amount + nestedAcc.amount }).setWallet
              wallet (s.wallets wallet + nestedAcc.lamports)
  { s1 with lastCpiTarget := some cpiTarget, activeMintBorrowOnCpi := activeMintBorrow }
/-- Shared post-auth account validation & CPI execution for `RecoverNested`
    (`program/src/processor.rs:216-308`, `pinocchio/program/src/recover.rs:116-177`). -/
def validateAndRecoverNested (s : AtaWorld)
    (nestedAta nestedMint destAta ownerAta ownerMint wallet ownerTokenProg nestedTokenProg : Pubkey)
    (activeMintBorrow : Bool) : RuntimeResult AtaWorld :=
  if (s.mints ownerMint).ownerProg ≠ ownerTokenProg then .error (.ProgramError ERR_ILLEGAL_OWNER)
  else
    let ownerAcc := s.accounts ownerAta; let nestedAcc := s.accounts nestedAta
    let destAcc := s.accounts destAta; let nMint := s.mints nestedMint
    if ownerAcc.ownerProg ≠ ownerTokenProg || !ownerAcc.initialized then .error (.ProgramError ERR_ILLEGAL_OWNER)
    else if ownerAcc.tokenOwner ≠ wallet then .error (.ProgramError ERR_INVALID_OWNER)
    else if nestedAcc.ownerProg ≠ nestedTokenProg || !nestedAcc.initialized then .error (.ProgramError ERR_ILLEGAL_OWNER)
    else if nestedAcc.tokenOwner ≠ ownerAta then .error (.ProgramError ERR_INVALID_OWNER)
    else if nMint.ownerProg ≠ nestedTokenProg then .error (.ProgramError ERR_ILLEGAL_OWNER)
    else if !destAcc.initialized || destAcc.ownerProg ≠ nestedTokenProg then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else if nestedAcc.mint ≠ nestedMint || destAcc.mint ≠ nestedMint then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else if nestedAta = destAta then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else if nMint.hasTransferHook then .error (.ProgramError ERR_TRANSFER_HOOK_MISSING)
    else if nestedAcc.withheldFee > 0 then .error (.ProgramError ERR_WITHHELD_TOKENS)
    else .ok (applyRecoverNested s nestedAta destAta wallet nestedTokenProg activeMintBorrow)

/-! ### 2. Actions & 1:1 Verbatim Transition Functions -/

inductive AtaAction where
  | createClassic (payer ata wallet mint tokenProg : Pubkey) (mode : CreateMode) (payerSigned : Bool)
  | createPinocchio (payer ata wallet mint tokenProg : Pubkey) (mode : CreateMode)
      (payerSigned : Bool) (lenHint : Option Nat)
  | recoverNestedClassic (nestedAta nestedMint destAta ownerAta ownerMint wallet tokenProg : Pubkey)
      (walletSigned : Bool)
  | recoverNestedPinocchio (nestedAta nestedMint destAta ownerAta ownerMint wallet
      ownerTokenProg nestedTokenProg : Pubkey) (walletSigned : Bool) (msigSigners : List Pubkey)
  | harvestWithheldFee (nestedAta : Pubkey)
  deriving DecidableEq, Repr

/-- Classic `Create` / `CreateIdempotent` (`program/src/processor.rs:62-158`, `tools/account.rs:16-97`). -/
def stepCreateClassic (s : AtaWorld) (payer ata wallet mint tokenProg : Pubkey)
    (mode : CreateMode) (payerSigned : Bool) : RuntimeResult AtaWorld :=
  if s.ataPda wallet tokenProg mint ≠ ata then .error (.ProgramError ERR_INVALID_SEEDS)
  else
    let acc := s.accounts ata
    if mode = .idempotent && acc.ownerProg = tokenProg && acc.initialized then
      if acc.tokenOwner ≠ wallet then .error (.ProgramError ERR_INVALID_OWNER)
      else if acc.mint ≠ mint then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
      else .ok s
    else if acc.ownerProg ≠ SYSTEM_PROGRAM_ID then .error (.ProgramError ERR_ILLEGAL_OWNER)
    else if !payerSigned then .error (.ProgramError ERR_MISSING_SIGNATURE)
    else if (s.mints mint).ownerProg ≠ tokenProg then .error (.ProgramError ERR_ILLEGAL_OWNER)
    else
      let reqSpace := (s.mints mint).requiredSpace
      let reqLamports := prefundRequired (s.rentMin reqSpace) acc.lamports
      if reqLamports > s.wallets payer then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
      else
        let newAcc : AtaAccount := {
          ownerProg := tokenProg, lamports := acc.lamports + reqLamports, space := reqSpace,
          initialized := true, immutableOwner := true, tokenOwner := wallet, mint := mint,
          amount := 0, withheldFee := 0
        }
        .ok ((s.setWallet payer (s.wallets payer - reqLamports)).setAcc ata newAcc)

/-- Pinocchio `Create` / `CreateIdempotent` / `CreateWithArgs` (`pinocchio/program/src/create.rs:20-174`). -/
def stepCreatePinocchio (s : AtaWorld) (payer ata wallet mint tokenProg : Pubkey)
    (mode : CreateMode) (payerSigned : Bool) (lenHint : Option Nat) : RuntimeResult AtaWorld :=
  let acc := s.accounts ata
  -- `create.rs:42-89`: Idempotent fast path runs BEFORE token_program whitelist check!
  if mode = .idempotent && acc.ownerProg = tokenProg && acc.initialized then
    if s.ataPda wallet tokenProg mint ≠ ata then .error (.ProgramError ERR_INVALID_SEEDS)
    else if acc.tokenOwner ≠ wallet then .error (.ProgramError ERR_INVALID_OWNER)
    else if acc.mint ≠ mint then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else .ok s
  else if s.ataPda wallet tokenProg mint ≠ ata then .error (.ProgramError ERR_INVALID_SEEDS)
  else if acc.ownerProg ≠ SYSTEM_PROGRAM_ID then .error (.ProgramError ERR_ILLEGAL_OWNER)
  -- `create.rs:125-138`: token_program whitelist (SPL Token or Token-2022 only)
  else if tokenProg ≠ SPL_TOKEN_PROGRAM_ID && tokenProg ≠ SPL_TOKEN_2022_PROGRAM_ID then
    .error (.ProgramError ERR_INCORRECT_PROGRAM_ID)
  else if !payerSigned then .error (.ProgramError ERR_MISSING_SIGNATURE)
  else if (s.mints mint).ownerProg ≠ tokenProg then .error (.ProgramError ERR_ILLEGAL_OWNER)
  else
    let reqSpace := pinocchioReqSpace tokenProg (s.mints mint) lenHint
    if reqSpace < (s.mints mint).requiredSpace then .error (.ProgramError ERR_INVALID_ACCOUNT_DATA)
    else
      let reqLamports := prefundRequired (s.rentMin reqSpace) acc.lamports
      if reqLamports > s.wallets payer then .error (.ProgramError ERR_INSUFFICIENT_FUNDS)
      else
        let newAcc : AtaAccount := {
          ownerProg := tokenProg, lamports := acc.lamports + reqLamports, space := reqSpace,
          initialized := true, immutableOwner := (tokenProg = SPL_TOKEN_2022_PROGRAM_ID),
          tokenOwner := wallet, mint := mint, amount := 0, withheldFee := 0
        }
        .ok ((s.setWallet payer (s.wallets payer - reqLamports)).setAcc ata newAcc)

/-- Classic `RecoverNested` (`program/src/processor.rs:161-308`). -/
def stepRecoverNestedClassic (s : AtaWorld)
    (nestedAta nestedMint destAta ownerAta ownerMint wallet tokenProg : Pubkey)
    (walletSigned : Bool) : RuntimeResult AtaWorld :=
  if s.ataPda wallet tokenProg ownerMint ≠ ownerAta then .error (.ProgramError ERR_INVALID_SEEDS)
  else if s.ataPda ownerAta tokenProg nestedMint ≠ nestedAta then .error (.ProgramError ERR_INVALID_SEEDS)
  else if s.ataPda wallet tokenProg nestedMint ≠ destAta then .error (.ProgramError ERR_INVALID_SEEDS)
  else if !walletSigned then .error (.ProgramError ERR_MISSING_SIGNATURE)
  else validateAndRecoverNested s nestedAta nestedMint destAta ownerAta ownerMint wallet tokenProg tokenProg false

/-- Pinocchio `RecoverNested` (`pinocchio/program/src/recover.rs:49-217`, `batch.rs:62-105`).
    NOTE: Neither `ownerTokenProg` nor `nestedTokenProg` is whitelisted, and `nested_mint_data`
    is never dropped before `unsafe { batch.invoke_signed_with_program_unchecked(...) }`! -/
def stepRecoverNestedPinocchio (s : AtaWorld)
    (nestedAta nestedMint destAta ownerAta ownerMint wallet ownerTokenProg nestedTokenProg : Pubkey)
    (walletSigned : Bool) (msigSigners : List Pubkey) : RuntimeResult AtaWorld :=
  if s.ataPda wallet ownerTokenProg ownerMint ≠ ownerAta then .error (.ProgramError ERR_INVALID_SEEDS)
  else if s.ataPda ownerAta nestedTokenProg nestedMint ≠ nestedAta then .error (.ProgramError ERR_INVALID_SEEDS)
  else if s.ataPda wallet nestedTokenProg nestedMint ≠ destAta then .error (.ProgramError ERR_INVALID_SEEDS)
  else
    let authOk : Bool := match s.multisigs wallet with
      | some msig => multisigAuthorized msig msigSigners
      | none      => walletSigned
    if !authOk then .error (.ProgramError ERR_MISSING_SIGNATURE)
    else validateAndRecoverNested s nestedAta nestedMint destAta ownerAta ownerMint wallet
           ownerTokenProg nestedTokenProg true

/-- Permissionless Token-2022 `HarvestWithheldTokensToMint`: clears `nestedAta.withheldFee` to 0. -/
def stepHarvestWithheldFee (s : AtaWorld) (nestedAta : Pubkey) : RuntimeResult AtaWorld :=
  let acc := s.accounts nestedAta
  if !acc.initialized then .error (.ProgramError ERR_UNINITIALIZED)
  else .ok (s.setAcc nestedAta { acc with withheldFee := 0 })

def stepAta (s : AtaWorld) : AtaAction → RuntimeResult AtaWorld
  | .createClassic p a w m tp mode sig => stepCreateClassic s p a w m tp mode sig
  | .createPinocchio p a w m tp mode sig lh => stepCreatePinocchio s p a w m tp mode sig lh
  | .recoverNestedClassic na nm da oa om w tp sig => stepRecoverNestedClassic s na nm da oa om w tp sig
  | .recoverNestedPinocchio na nm da oa om w otp ntp sig ms =>
      stepRecoverNestedPinocchio s na nm da oa om w otp ntp sig ms
  | .harvestWithheldFee na => stepHarvestWithheldFee s na

/-! ### 3. Solvency & First-Principles Ecosystem -/

def AccountSolvent (s : AtaWorld) (pk : Pubkey) : Prop :=
  (s.accounts pk).initialized = true → (s.accounts pk).lamports ≥ s.rentMin (s.accounts pk).space

def AtaInv (attacker : Pubkey) (s : AtaWorld) : Prop :=
  (∀ pk, AccountSolvent s pk) ∧ s.multisigs attacker = none

def AtaPerm (attacker : Pubkey) : AtaAction → Prop
  | .recoverNestedClassic _ _ _ _ _ w _ sig => w = attacker → sig = false
  | .recoverNestedPinocchio _ _ _ _ _ w _ _ sig _ => w = attacker → sig = false
  | _ => True

def HasValidHookFreeNestedClaim (u v : Pubkey) (s : AtaWorld) : Prop :=
  ∃ om nm tp da oa,
    s.ataPda u tp om = oa ∧ s.ataPda oa tp nm = v ∧ s.ataPda u tp nm = da ∧
    (s.mints om).ownerProg = tp ∧ (s.mints nm).ownerProg = tp ∧ (s.mints nm).hasTransferHook = false ∧
    (s.accounts oa).ownerProg = tp ∧ (s.accounts oa).initialized = true ∧ (s.accounts oa).tokenOwner = u ∧
    (s.accounts v).ownerProg = tp ∧ (s.accounts v).initialized = true ∧ (s.accounts v).tokenOwner = oa ∧
    (s.accounts v).mint = nm ∧ (s.accounts v).withheldFee = 0 ∧
    (s.accounts da).ownerProg = tp ∧ (s.accounts da).initialized = true ∧ (s.accounts da).mint = nm ∧ v ≠ da

open Classical in
noncomputable def ataMaturedClaim (u v : Pubkey) (s : AtaWorld) : Nat :=
  if HasValidHookFreeNestedClaim u v s then (s.accounts v).lamports else 0

noncomputable def ataEcosystem (attacker : Pubkey) (initPred : AtaWorld → Prop) :
    DeFiEcosystem AtaWorld AtaAction where
  sys              := { init := initPred, step := stepAta }
  isPermissionless := AtaPerm attacker
  netValue         := fun u s => s.wallets u
  vaultBal         := fun s v => (s.accounts v).lamports
  vaultLiabilities := fun s v => if (s.accounts v).initialized then s.rentMin (s.accounts v).space else 0
  maturedClaim     := ataMaturedClaim
  receivedValue    := fun u s s' => s'.wallets u - s.wallets u

/-! ### 4. Inductive Preservation & All 3 Universal First-Principles Laws -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

private theorem setAcc_solv {s : AtaWorld} {pk : Pubkey} {acc : AtaAccount}
    (hAll : ∀ k, AccountSolvent s k)
    (hNew : acc.initialized = true → acc.lamports ≥ s.rentMin acc.space) :
    ∀ k, AccountSolvent (s.setAcc pk acc) k := by
  intro k; simp only [AccountSolvent, AtaWorld.setAcc]; split
  · exact hNew
  · exact hAll k

private theorem validateAndRecover_eq_ok {s s' : AtaWorld}
    {na nm da oa om w otp ntp : Pubkey} {b : Bool}
    (hOk : validateAndRecoverNested s na nm da oa om w otp ntp b = .ok s') :
    s' = applyRecoverNested s na da w ntp b ∧ na ≠ da := by
  unfold validateAndRecoverNested at hOk
  esplit hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  injection hOk with hs'; exact ⟨hs'.symm, by assumption⟩

private theorem applyRecover_solv {s : AtaWorld} {na da w cpi : Pubkey} {b : Bool}
    (hAll : ∀ k, AccountSolvent s k) :
    ∀ k, AccountSolvent (applyRecoverNested s na da w cpi b) k := by
  intro k; simp only [AccountSolvent, applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc]
  by_cases hkd : k = da
  · subst hkd; simp only [↓reduceIte]; exact hAll k
  · simp only [hkd, ↓reduceIte]; by_cases hkn : k = na
    · subst hkn; simp only [↓reduceIte]; intro h; cases h
    · simp only [hkn, ↓reduceIte]; exact hAll k

theorem stepAta_preserves (attacker : Pubkey) (s : AtaWorld) (act : AtaAction) (s' : AtaWorld)
    (hInv : AtaInv attacker s) (hOk : stepAta s act = .ok s') :
    AtaInv attacker s' ∧ (AtaPerm attacker act → s'.wallets attacker ≤ s.wallets attacker) := by
  rcases hInv with ⟨hSolv, hMsNone⟩
  cases act with
  | createClassic p a w m tp mode sig =>
    unfold stepAta stepCreateClassic at hOk; esplit hOk; dsimp only at hOk
    by_cases hIdem : (mode = .idempotent && (s.accounts a).ownerProg = tp && (s.accounts a).initialized) = true
    · simp only [hIdem, ↓reduceIte] at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      exact ⟨⟨hSolv, hMsNone⟩, fun _ => Nat.le_refl _⟩
    · simp only [hIdem, Bool.false_eq_true, ↓reduceIte] at hOk
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hRent : (s.accounts a).lamports + prefundRequired (s.rentMin (s.mints m).requiredSpace) (s.accounts a).lamports ≥
                   s.rentMin (s.mints m).requiredSpace := by unfold prefundRequired; omega
      refine ⟨⟨setAcc_solv hSolv (fun _ => hRent), hMsNone⟩, fun _ => ?_⟩
      simp only [AtaWorld.setAcc, AtaWorld.setWallet]
      split; · rename_i h; subst h; omega
      · exact Nat.le_refl _
  | createPinocchio p a w m tp mode sig lh =>
    unfold stepAta stepCreatePinocchio at hOk; dsimp only at hOk
    by_cases hIdem : (mode = .idempotent && (s.accounts a).ownerProg = tp && (s.accounts a).initialized) = true
    · simp only [hIdem, ↓reduceIte] at hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      exact ⟨⟨hSolv, hMsNone⟩, fun _ => Nat.le_refl _⟩
    · simp only [hIdem, Bool.false_eq_true, ↓reduceIte] at hOk
      esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      injection hOk with hs'; subst hs'
      have hRent : (s.accounts a).lamports +
                   prefundRequired (s.rentMin (pinocchioReqSpace tp (s.mints m) lh)) (s.accounts a).lamports ≥
                   s.rentMin (pinocchioReqSpace tp (s.mints m) lh) := by unfold prefundRequired; omega
      refine ⟨⟨setAcc_solv hSolv (fun _ => hRent), hMsNone⟩, fun _ => ?_⟩
      simp only [AtaWorld.setAcc, AtaWorld.setWallet]
      split; · rename_i h; subst h; omega
      · exact Nat.le_refl _
  | recoverNestedClassic na nm da oa om w tp sig =>
    unfold stepAta stepRecoverNestedClassic at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk
    obtain ⟨hs', _⟩ := validateAndRecover_eq_ok hOk; subst hs'
    refine ⟨⟨applyRecover_solv hSolv, hMsNone⟩, fun hP => ?_⟩
    have hWne : attacker ≠ w := by intro hEq; subst hEq; have := hP rfl; simp_all
    simp only [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, hWne, ↓reduceIte]; exact Nat.le_refl _
  | recoverNestedPinocchio na nm da oa om w otp ntp sig ms =>
    unfold stepAta stepRecoverNestedPinocchio at hOk
    esplit hOk; esplit hOk; esplit hOk; dsimp only at hOk; esplit hOk
    obtain ⟨hs', _⟩ := validateAndRecover_eq_ok hOk; subst hs'
    refine ⟨⟨applyRecover_solv hSolv, hMsNone⟩, fun hP => ?_⟩
    have hWne : attacker ≠ w := by intro hEq; subst hEq; have := hP rfl; simp_all
    simp only [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, hWne, ↓reduceIte]; exact Nat.le_refl _
  | harvestWithheldFee na =>
    unfold stepAta stepHarvestWithheldFee at hOk; dsimp only at hOk
    esplit hOk; injection hOk with hs'; subst hs'
    exact ⟨⟨setAcc_solv hSolv (hSolv na), hMsNone⟩, fun _ => Nat.le_refl _⟩

/-- **Law I (`NoRiskFreeExtraction`)** -/
theorem splAta_noRiskFreeExtraction (attacker : Pubkey) (initPred : AtaWorld → Prop)
    (hInit : ∀ s, initPred s → AtaInv attacker s) :
    NoRiskFreeExtraction (ataEcosystem attacker initPred) attacker := by
  have hStepInv : ∀ s a s', AtaInv attacker s → stepAta s a = .ok s' → AtaInv attacker s' :=
    fun s a s' hi hok => (stepAta_preserves attacker s a s' hi hok).1
  apply noRiskFreeExtraction_of_step (ataEcosystem attacker initPred) (AtaInv attacker) attacker
  · exact inductive_invariant (ataEcosystem attacker initPred).sys (AtaInv attacker) hInit hStepInv
  · exact hStepInv
  · exact fun s a s' hi hp hok => (stepAta_preserves attacker s a s' hi hok).2 hp
/-- **Law II (`GlobalVaultSolvency`)** -/
theorem splAta_globalVaultSolvency (attacker : Pubkey) (initPred : AtaWorld → Prop)
    (hInit : ∀ s, initPred s → AtaInv attacker s) :
    GlobalVaultSolvency (ataEcosystem attacker initPred) := by
  apply globalVaultSolvency_of_inv (ataEcosystem attacker initPred) (AtaInv attacker) hInit
  · exact fun s a s' hi hok => (stepAta_preserves attacker s a s' hi hok).1
  · intro s v hi; simp only [ataEcosystem]
    cases hInitV : (s.accounts v).initialized
    · simp
    · simp only [↓reduceIte]; exact hi.1 v hInitV
/-- **Law III (`VaultLiveness`)**: every hook-free, fee-harvested nested ATA is recoverable. -/
theorem splAta_vaultLiveness_hookFree (attacker : Pubkey) (initPred : AtaWorld → Prop)
    (hInit : ∀ s, initPred s → AtaInv attacker s) :
    VaultLiveness (ataEcosystem attacker initPred)
      (fun s => ∀ oa, (s.accounts oa).initialized = true → (s.accounts oa).tokenOwner ≠ attacker) := by
  apply vaultLiveness_of_inv (ataEcosystem attacker initPred) (AtaInv attacker) _ hInit
  · exact fun s a s' hi hok => (stepAta_preserves attacker s a s' hi hok).1
  · intro s u v _ hUnp hPos
    simp only [ataEcosystem, ataMaturedClaim] at hPos ⊢
    by_cases hClaim : HasValidHookFreeNestedClaim u v s
    · simp only [hClaim, ↓reduceIte] at hPos ⊢
      rcases hClaim with ⟨om, nm, tp, da, oa, hPdaO, hPdaN, hPdaD, hOm, hNm, hNoHook,
                          hOaP, hOaI, hOaO, hVP, hVI, hVO, hVM, hVW, hDaP, hDaI, hDaM, hVNeD⟩
      have hNe : u ≠ attacker := by intro hEq; subst hEq; exact hUnp oa hOaI hOaO
      refine ⟨.recoverNestedClassic v nm da oa om u tp true,
              applyRecoverNested s v da u tp false, fun hEq => absurd hEq hNe, ?_, ?_⟩
      · simp [stepAta, stepRecoverNestedClassic, validateAndRecoverNested,
              hPdaO, hPdaN, hPdaD, hOm, hNm, hNoHook,
              hOaP, hOaI, hOaO, hVP, hVI, hVO, hVM, hVW, hDaP, hDaI, hDaM, hVNeD]
      · simp only [applyRecoverNested, AtaWorld.setWallet, AtaWorld.setAcc, ↓reduceIte]; omega
    · simp [hClaim] at hPos

/-! ### 5. Concrete Counterexamples (0 `sorry`, 0 custom `axiom`) -/
private def mkTestAcc (prog owner mint amt : Pubkey) : AtaAccount :=
  ⟨prog, 2000, 170, true, true, owner, mint, amt, 0⟩
private def emptyAcc : AtaAccount := ⟨SYSTEM_PROGRAM_ID, 0, 0, false, false, 0, 0, 0, 0⟩
private def mkTestWorld (nestedTokenProg : Pubkey) (hasHook : Bool) : AtaWorld :=
  { ataPda := fun w tp m =>
      if w = 10 && tp = SPL_TOKEN_2022_PROGRAM_ID && m = 20 then 30
      else if w = 30 && tp = nestedTokenProg && m = 21 then 31
      else if w = 10 && tp = nestedTokenProg && m = 21 then 32 else 999
    accounts := fun pk =>
      if pk = 30 then mkTestAcc SPL_TOKEN_2022_PROGRAM_ID 10 20 0
      else if pk = 31 then mkTestAcc nestedTokenProg 30 21 500
      else if pk = 32 then mkTestAcc nestedTokenProg 10 21 0
      else emptyAcc
    mints := fun m =>
      if m = 20 then ⟨SPL_TOKEN_2022_PROGRAM_ID, 6, false, false, 170⟩
      else ⟨nestedTokenProg, 6, false, hasHook, 170⟩
    multisigs := fun _ => none, wallets := fun _ => 10000, rentMin := fun sp => sp * 10,
    lastCpiTarget := none, activeMintBorrowOnCpi := false }
/-- **Counterexample 1**: TransferHook mints permanently freeze nested ATAs (Classic & Pinocchio). -/
theorem counterexample_recoverNested_transferHook_permanent_freeze :
    let s := mkTestWorld SPL_TOKEN_2022_PROGRAM_ID true
    stepAta s (.recoverNestedClassic 31 21 32 30 20 10 SPL_TOKEN_2022_PROGRAM_ID true) =
      .error (.ProgramError ERR_TRANSFER_HOOK_MISSING) ∧
    stepAta s (.recoverNestedPinocchio 31 21 32 30 20 10 SPL_TOKEN_2022_PROGRAM_ID SPL_TOKEN_2022_PROGRAM_ID true []) =
      .error (.ProgramError ERR_TRANSFER_HOOK_MISSING) := by
  constructor <;> rfl
/-- **Counterexample 2**: Pinocchio `RecoverNested` (`recover.rs:68,153-177`) delegates `owner_ata`
    PDA signature to unverified `attackerProg = 777` with `nested_mint_data` still borrowed. -/
theorem counterexample_pinocchio_recoverNested_unverified_cpi_and_active_borrow :
    let attackerProg : Pubkey := 777
    let s := mkTestWorld attackerProg false
    ∃ s',
      stepAta s (.recoverNestedPinocchio 31 21 32 30 20 10 SPL_TOKEN_2022_PROGRAM_ID attackerProg true []) = .ok s' ∧
      s'.lastCpiTarget = some attackerProg ∧
      attackerProg ≠ SPL_TOKEN_PROGRAM_ID ∧ attackerProg ≠ SPL_TOKEN_2022_PROGRAM_ID ∧
      s'.activeMintBorrowOnCpi = true := by
  refine ⟨applyRecoverNested (mkTestWorld 777 false) 31 32 10 777 true, rfl, rfl, by decide, by decide, rfl⟩
/-- **Counterexample 3**: Pinocchio `CreateIdempotent` (`create.rs:42-89`) accepts unverified
    `attackerProg = 777` before the whitelist at `create.rs:125-138`. -/
theorem counterexample_pinocchio_createIdempotent_accepts_unverified_program :
    let attackerProg : Pubkey := 777
    let sBase := mkTestWorld attackerProg false
    let sUninit := sBase.setAcc 32 emptyAcc
    stepAta sUninit (.createPinocchio 10 32 10 21 attackerProg .always true none) =
      .error (.ProgramError ERR_INCORRECT_PROGRAM_ID) ∧
    stepAta sBase (.createPinocchio 10 32 10 21 attackerProg .idempotent false none) = .ok sBase := by
  constructor <;> rfl

end Solana.Protocols.SplAta
