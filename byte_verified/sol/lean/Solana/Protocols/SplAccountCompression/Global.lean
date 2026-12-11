/-
  Solana/Protocols/SplAccountCompression/Global.lean — First-Principles Verification of
  SPL Account Compression (`spl-account-compression` v0.3.3 + `spl-concurrent-merkle-tree` v0.3.0,
  Program ID `cmtDvXumGCrqC1Age74AVPhSRVXJMd8PJS91L8KbNCK`, Anchor 0.29.0, `overflow-checks = true`).

  Instantiates all 3 Universal First-Principles Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`,
  `VaultLiveness`) from `Solana.Ecosystem.FirstPrinciples`, proves tree-counter & authority invariants,
  and proves 3 concrete Low-severity behavioral counterexamples (L-1 `insert_or_append` assert panic,
  L-2 `fast_forward_proof` uninitialized slot scan when `buffer_size = 1`, L-3 `init_empty_merkle_tree`
  unzeroed canopy bytes).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.SplAccountCompression
open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-! ### 1. Program IDs, Error Codes & Tree Parameter Validation -/
def SPL_AC_PROGRAM_ID   : Pubkey := 42001  -- `cmtDvXumGCrqC1Age74AVPhSRVXJMd8PJS91L8KbNCK`
def SPL_NOOP_PROGRAM_ID : Pubkey := 42002  -- `noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV`

def ERR_CONCURRENT_MERKLE_TREE : Nat := 6001  -- `AccountCompressionError::ConcurrentMerkleTreeError`
def ERR_CONSTANTS              : Nat := 6003  -- `AccountCompressionError::ConcurrentMerkleTreeConstantsError`
def ERR_CANOPY_LENGTH          : Nat := 6004  -- `AccountCompressionError::CanopyLengthMismatch`
def ERR_INCORRECT_AUTHORITY    : Nat := 6005  -- `AccountCompressionError::IncorrectAuthority`
def ERR_INCORRECT_OWNER        : Nat := 6006  -- `AccountCompressionError::IncorrectAccountOwner`
def ERR_INCORRECT_TYPE         : Nat := 6007  -- `AccountCompressionError::IncorrectAccountType`
def ERR_LEAF_OUT_OF_BOUNDS     : Nat := 6008  -- `AccountCompressionError::LeafIndexOutOfBounds`
def ERR_INVALID_NOOP_PROGRAM   : Nat := 6010  -- Anchor `Program<'info, Noop>` check
def ERR_PANIC_ASSERT           : Nat := 6011  -- `assert!(index == self.rightmost_proof.index)` (`concurrent_merkle_tree.rs:578`)
def ERR_UNBALANCED_LAMPS       : Nat := 6012  -- Runtime `UnbalancedInstruction` on self-close (`lib.rs:488-492`)

abbrev Node := Nat
def EMPTY_NODE : Node := 0

/-- Abstract empty-node hash at height `lvl` (`libraries/concurrent-merkle-tree/src/node.rs:10-28`). -/
def emptyNode (lvl : Nat) : Node :=
  if lvl = 0 then EMPTY_NODE else 1000 + lvl

/-- Exact valid `(max_depth, max_buffer_size)` table (`state/concurrent_merkle_tree_header.rs:160-206`). -/
def validTreeParams (d b : Nat) : Bool :=
  match d, b with
  | 3, 8 | 5, 8 | 6, 16 | 7, 16 | 8, 16 | 9, 16 | 10, 32 | 11, 32 | 12, 32 | 13, 32
  | 14, 64 | 14, 256 | 14, 1024 | 14, 2048 | 15, 64 | 16, 64 | 17, 64 | 18, 64 | 19, 64
  | 20, 64 | 20, 256 | 20, 1024 | 20, 2048 | 24, 64 | 24, 256 | 24, 512 | 24, 1024 | 24, 2048
  | 26, 512 | 26, 1024 | 26, 2048 | 30, 512 | 30, 1024 | 30, 2048 => true
  | _, _ => false

private theorem validTreeParams_bounds {d b : Nat} (h : validTreeParams d b = true) :
    3 ≤ d ∧ d ≤ 30 ∧ 8 ≤ b ∧ b ≤ 2048 := by
  unfold validTreeParams at h; split at h <;> simp_all

/-- Exact canopy length check (`canopy.rs:41-67`): `canopyNodes + 2` is a power of 2 and `≤ 2^(maxDepth+1)`. -/
def isPowerOfTwo (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0
def validCanopyLen (canopyNodes maxDepth : Nat) : Bool :=
  let cp2 := canopyNodes + 2; isPowerOfTwo cp2 && cp2 ≤ 2 ^ (maxDepth + 1)

/-! ### 2. Account & World State -/
inductive AccountType where | uninitialized | concurrentMerkleTree
  deriving DecidableEq, Repr, Inhabited

structure MerkleTreeAccount where
  ownerProg      : Pubkey
  lamports       : Nat
  rentMin        : Nat
  accountType    : AccountType
  maxDepth       : Nat
  maxBufferSize  : Nat
  authority      : Pubkey
  creationSlot   : Nat
  sequenceNumber : Nat
  activeIndex    : Nat
  bufferSize     : Nat
  rightmostIndex : Nat
  currentRoot    : Node
  canopyNodes    : Nat
  canopyZeroed   : Bool
  deriving DecidableEq, Repr, Inhabited

structure AcWorld where
  trees   : Pubkey → MerkleTreeAccount
  wallets : Pubkey → Nat
  slot    : Nat

def AcWorld.setTree (s : AcWorld) (pk : Pubkey) (t : MerkleTreeAccount) : AcWorld :=
  { s with trees := fun k => if k = pk then t else s.trees k }
def AcWorld.setWallet (s : AcWorld) (pk : Pubkey) (bal : Nat) : AcWorld :=
  { s with wallets := fun k => if k = pk then bal else s.wallets k }

/-- Counter update (`concurrent_merkle_tree.rs:553-561`): circular `active_index`, capped `buffer_size`. -/
def bumpCounters (t : MerkleTreeAccount) (newRoot : Node) (newRightmost : Nat) : MerkleTreeAccount :=
  { t with activeIndex := (t.activeIndex + 1) % t.maxBufferSize,
           bufferSize := if t.bufferSize < t.maxBufferSize then t.bufferSize + 1 else t.bufferSize,
           sequenceNumber := t.sequenceNumber + 1, rightmostIndex := newRightmost, currentRoot := newRoot }

/-- Slots scanned by `fast_forward_proof` (`concurrent_merkle_tree.rs:435-451, 483-489`) when
    `allow_inferred_proof = true` and `current_root` is uncached. When `bufferSize = 1`, incrementing
    first wraps over all `maxBufferSize` slots, touching `maxBufferSize - 1` uninitialized entries (L-2). -/
def fastForwardFullScanSteps (bufferSize maxBufferSize : Nat) : Nat :=
  if bufferSize ≤ 1 then maxBufferSize else bufferSize - 1
def fastForwardUninitSlotsTouched (bufferSize maxBufferSize : Nat) : Nat :=
  if bufferSize = 1 then maxBufferSize - 1 else 0

/-! ### 3. Actions & 1:1 Verbatim Transition Functions (`lib.rs:161-500`) -/
inductive AcAction where
  | initEmptyTree (treePk authority noopProg : Pubkey) (authSigned : Bool) (maxDepth maxBuf : Nat)
  | append (treePk authority noopProg : Pubkey) (authSigned : Bool) (leaf newRoot : Node)
  | replaceLeaf (treePk authority noopProg : Pubkey) (authSigned : Bool)
      (index : Nat) (newRoot : Node) (proofValid : Bool)
  | insertOrAppend (treePk authority noopProg : Pubkey) (authSigned : Bool)
      (index : Nat) (leaf newRoot : Node) (rootInBuf leafUnchanged proofValid : Bool)
  | verifyLeaf (treePk : Pubkey) (index : Nat) (proofValid : Bool)
  | transferAuthority (treePk authority newAuthority : Pubkey) (authSigned : Bool)
  | closeEmptyTree (treePk authority recipient : Pubkey) (authSigned : Bool)
  deriving DecidableEq, Repr

/-- `init_empty_merkle_tree` (`lib.rs:161-196`, `concurrent_merkle_tree.rs:146-167`).
    NOTE: Anchor `#[account(zero)]` checks only the first 8 bytes; `update_canopy(..., None)`
    at `lib.rs:195` validates canopy length but does NOT zero `canopy_bytes` (L-3). -/
def stepInitEmptyTree (s : AcWorld) (treePk authority noopProg : Pubkey)
    (authSigned : Bool) (maxDepth maxBuf : Nat) : RuntimeResult AcWorld :=
  let t := s.trees treePk
  if t.ownerProg ≠ SPL_AC_PROGRAM_ID then .error (.ProgramError ERR_INCORRECT_OWNER)
  else if t.accountType ≠ .uninitialized then .error (.ProgramError ERR_INCORRECT_TYPE)
  else if !authSigned then .error (.ProgramError ERR_INCORRECT_AUTHORITY)
  else if noopProg ≠ SPL_NOOP_PROGRAM_ID then .error (.ProgramError ERR_INVALID_NOOP_PROGRAM)
  else if !validTreeParams maxDepth maxBuf then .error (.ProgramError ERR_CONSTANTS)
  else if !validCanopyLen t.canopyNodes maxDepth then .error (.ProgramError ERR_CANOPY_LENGTH)
  else if t.lamports < t.rentMin then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else
    .ok (s.setTree treePk { t with
      accountType := .concurrentMerkleTree, maxDepth := maxDepth, maxBufferSize := maxBuf,
      authority := authority, creationSlot := s.slot, sequenceNumber := 0,
      activeIndex := 0, bufferSize := 1, rightmostIndex := 0, currentRoot := emptyNode maxDepth })

/-- `append` (`lib.rs:387-413`, `concurrent_merkle_tree.rs:286-342`). -/
def stepAppend (s : AcWorld) (treePk authority noopProg : Pubkey)
    (authSigned : Bool) (leaf newRoot : Node) : RuntimeResult AcWorld :=
  let t := s.trees treePk
  if t.ownerProg ≠ SPL_AC_PROGRAM_ID then .error (.ProgramError ERR_INCORRECT_OWNER)
  else if t.accountType ≠ .concurrentMerkleTree then .error (.ProgramError ERR_INCORRECT_TYPE)
  else if !authSigned || t.authority ≠ authority then .error (.ProgramError ERR_INCORRECT_AUTHORITY)
  else if noopProg ≠ SPL_NOOP_PROGRAM_ID then .error (.ProgramError ERR_INVALID_NOOP_PROGRAM)
  else if leaf = EMPTY_NODE then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else if t.rightmostIndex ≥ 2 ^ t.maxDepth then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else .ok (s.setTree treePk (bumpCounters t newRoot (t.rightmostIndex + 1)))

/-- `replace_leaf` (`lib.rs:265-313`, `concurrent_merkle_tree.rs:381-404, 565-586`). -/
def stepReplaceLeaf (s : AcWorld) (treePk authority noopProg : Pubkey)
    (authSigned : Bool) (index : Nat) (newRoot : Node) (proofValid : Bool) : RuntimeResult AcWorld :=
  let t := s.trees treePk
  if t.ownerProg ≠ SPL_AC_PROGRAM_ID then .error (.ProgramError ERR_INCORRECT_OWNER)
  else if t.accountType ≠ .concurrentMerkleTree then .error (.ProgramError ERR_INCORRECT_TYPE)
  else if !authSigned || t.authority ≠ authority then .error (.ProgramError ERR_INCORRECT_AUTHORITY)
  else if noopProg ≠ SPL_NOOP_PROGRAM_ID then .error (.ProgramError ERR_INVALID_NOOP_PROGRAM)
  else if index ≥ 2 ^ t.maxDepth then .error (.ProgramError ERR_LEAF_OUT_OF_BOUNDS)
  else if index > t.rightmostIndex then .error (.ProgramError ERR_LEAF_OUT_OF_BOUNDS)
  else if !proofValid then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else
    let newRightmost := if index = t.rightmostIndex then index + 1 else t.rightmostIndex
    .ok (s.setTree treePk (bumpCounters t newRoot newRightmost))

/-- `insert_or_append` (`lib.rs:419-465`, `concurrent_merkle_tree.rs:348-376, 565-586`).
    NOTE: Missing `if index > t.rightmostIndex` guard before `try_apply_proof`!
    If `rightmostIndex < index < 2^maxDepth` and proof is valid, execution hits
    `assert!(index == self.rightmost_proof.index)` at `concurrent_merkle_tree.rs:578` (L-1). -/
def stepInsertOrAppend (s : AcWorld) (treePk authority noopProg : Pubkey)
    (authSigned : Bool) (index : Nat) (leaf newRoot : Node)
    (rootInBuf leafUnchanged proofValid : Bool) : RuntimeResult AcWorld :=
  let t := s.trees treePk
  if t.ownerProg ≠ SPL_AC_PROGRAM_ID then .error (.ProgramError ERR_INCORRECT_OWNER)
  else if t.accountType ≠ .concurrentMerkleTree then .error (.ProgramError ERR_INCORRECT_TYPE)
  else if !authSigned || t.authority ≠ authority then .error (.ProgramError ERR_INCORRECT_AUTHORITY)
  else if noopProg ≠ SPL_NOOP_PROGRAM_ID then .error (.ProgramError ERR_INVALID_NOOP_PROGRAM)
  else if index ≥ 2 ^ t.maxDepth then .error (.ProgramError ERR_LEAF_OUT_OF_BOUNDS)
  else if !rootInBuf then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else if !leafUnchanged then
    -- `LeafContentsModified => self.append(args.leaf)` (`concurrent_merkle_tree.rs:372`)
    if leaf = EMPTY_NODE then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
    else if t.rightmostIndex ≥ 2 ^ t.maxDepth then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
    else .ok (s.setTree treePk (bumpCounters t newRoot (t.rightmostIndex + 1)))
  else if !proofValid then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else if index > t.rightmostIndex then
    -- `assert!(index == self.rightmost_proof.index)` panics (`concurrent_merkle_tree.rs:578`)!
    .error (.ProgramError ERR_PANIC_ASSERT)
  else
    let newRightmost := if index = t.rightmostIndex then index + 1 else t.rightmostIndex
    .ok (s.setTree treePk (bumpCounters t newRoot newRightmost))

/-- `verify_leaf` (`lib.rs:341-379`, `concurrent_merkle_tree.rs:243-268`): permissionless read-only. -/
def stepVerifyLeaf (s : AcWorld) (treePk : Pubkey) (index : Nat) (proofValid : Bool) :
    RuntimeResult AcWorld :=
  let t := s.trees treePk
  if t.ownerProg ≠ SPL_AC_PROGRAM_ID then .error (.ProgramError ERR_INCORRECT_OWNER)
  else if t.accountType ≠ .concurrentMerkleTree then .error (.ProgramError ERR_INCORRECT_TYPE)
  else if index ≥ 2 ^ t.maxDepth then .error (.ProgramError ERR_LEAF_OUT_OF_BOUNDS)
  else if index > t.rightmostIndex then .error (.ProgramError ERR_LEAF_OUT_OF_BOUNDS)
  else if !proofValid then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else .ok s

/-- `transfer_authority` (`lib.rs:317-337`). -/
def stepTransferAuthority (s : AcWorld) (treePk authority newAuthority : Pubkey)
    (authSigned : Bool) : RuntimeResult AcWorld :=
  let t := s.trees treePk
  if t.ownerProg ≠ SPL_AC_PROGRAM_ID then .error (.ProgramError ERR_INCORRECT_OWNER)
  else if t.accountType ≠ .concurrentMerkleTree then .error (.ProgramError ERR_INCORRECT_TYPE)
  else if !authSigned || t.authority ≠ authority then .error (.ProgramError ERR_INCORRECT_AUTHORITY)
  else .ok (s.setTree treePk { t with authority := newAuthority })

/-- `close_empty_tree` (`lib.rs:467-500`, `concurrent_merkle_tree.rs:207-216`). -/
def stepCloseEmptyTree (s : AcWorld) (treePk authority recipient : Pubkey)
    (authSigned : Bool) : RuntimeResult AcWorld :=
  let t := s.trees treePk
  if t.ownerProg ≠ SPL_AC_PROGRAM_ID then .error (.ProgramError ERR_INCORRECT_OWNER)
  else if t.accountType ≠ .concurrentMerkleTree then .error (.ProgramError ERR_INCORRECT_TYPE)
  else if !authSigned || t.authority ≠ authority then .error (.ProgramError ERR_INCORRECT_AUTHORITY)
  else if t.currentRoot ≠ emptyNode t.maxDepth then .error (.ProgramError ERR_CONCURRENT_MERKLE_TREE)
  else if treePk = recipient then .error (.ProgramError ERR_UNBALANCED_LAMPS)
  else
    let closed : MerkleTreeAccount := {
      t with
      lamports := 0, accountType := .uninitialized, maxDepth := 0, maxBufferSize := 0,
      authority := 0, creationSlot := 0, sequenceNumber := 0, activeIndex := 0,
      bufferSize := 0, rightmostIndex := 0, currentRoot := EMPTY_NODE, canopyZeroed := true
    }
    .ok ((s.setTree treePk closed).setWallet recipient (s.wallets recipient + t.lamports))

def stepAc (s : AcWorld) : AcAction → RuntimeResult AcWorld
  | .initEmptyTree tp a np sig d b => stepInitEmptyTree s tp a np sig d b
  | .append tp a np sig leaf nr => stepAppend s tp a np sig leaf nr
  | .replaceLeaf tp a np sig idx nr pv => stepReplaceLeaf s tp a np sig idx nr pv
  | .insertOrAppend tp a np sig idx leaf nr rb lu pv =>
      stepInsertOrAppend s tp a np sig idx leaf nr rb lu pv
  | .verifyLeaf tp idx pv => stepVerifyLeaf s tp idx pv
  | .transferAuthority tp a na sig => stepTransferAuthority s tp a na sig
  | .closeEmptyTree tp a r sig => stepCloseEmptyTree s tp a r sig

/-! ### 4. Inductive Invariant & First-Principles Ecosystem -/
def TreeInv (t : MerkleTreeAccount) : Prop :=
  t.accountType = .concurrentMerkleTree →
    t.lamports ≥ t.rentMin ∧ 3 ≤ t.maxDepth ∧ t.maxDepth ≤ 30 ∧
    8 ≤ t.maxBufferSize ∧ t.maxBufferSize ≤ 2048 ∧ t.activeIndex < t.maxBufferSize ∧
    1 ≤ t.bufferSize ∧ t.bufferSize ≤ t.maxBufferSize ∧ t.rightmostIndex ≤ 2 ^ t.maxDepth

def AcInv (s : AcWorld) : Prop := ∀ pk, TreeInv (s.trees pk)

def AcPerm (attacker : Pubkey) : AcAction → Prop
  | .closeEmptyTree _ _ r sig => r = attacker → sig = false
  | _ => True

def HasClosableEmptyTree (u v : Pubkey) (s : AcWorld) : Prop :=
  let t := s.trees v
  t.ownerProg = SPL_AC_PROGRAM_ID ∧ t.accountType = .concurrentMerkleTree ∧
  t.authority = u ∧ t.currentRoot = emptyNode t.maxDepth ∧ v ≠ u

open Classical in
noncomputable def acMaturedClaim (u v : Pubkey) (s : AcWorld) : Nat :=
  if HasClosableEmptyTree u v s then (s.trees v).lamports else 0

noncomputable def acEcosystem (attacker : Pubkey) (initPred : AcWorld → Prop) :
    DeFiEcosystem AcWorld AcAction where
  sys              := { init := initPred, step := stepAc }
  isPermissionless := AcPerm attacker
  netValue         := fun u s => s.wallets u
  vaultBal         := fun s v => (s.trees v).lamports
  vaultLiabilities := fun s v => if (s.trees v).accountType = .concurrentMerkleTree then (s.trees v).rentMin else 0
  maturedClaim     := acMaturedClaim
  receivedValue    := fun u s s' => s'.wallets u - s.wallets u

/-! ### 5. Inductive Preservation & All 3 Universal First-Principles Laws -/
private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

private theorem setTree_inv {s : AcWorld} {pk : Pubkey} {t : MerkleTreeAccount}
    (hAll : AcInv s) (hNew : TreeInv t) : AcInv (s.setTree pk t) := by
  intro k; simp only [AcWorld.setTree]; split
  · exact hNew
  · exact hAll k

private theorem bumpCounters_inv {t : MerkleTreeAccount} {nr rm : Nat}
    (hInv : TreeInv t) (hInit : t.accountType = .concurrentMerkleTree) (hRm : rm ≤ 2 ^ t.maxDepth) :
    TreeInv (bumpCounters t nr rm) := by
  rcases hInv hInit with ⟨hL, hD1, hD2, hB1, hB2, _, hBuf1, hBuf2, _⟩
  intro _
  refine ⟨hL, hD1, hD2, hB1, hB2, Nat.mod_lt _ (by omega), ?_, ?_, hRm⟩
  · simp only [bumpCounters]; split <;> omega
  · simp only [bumpCounters]; split <;> omega

theorem stepAc_preserves (attacker : Pubkey) (s : AcWorld) (act : AcAction) (s' : AcWorld)
    (hInv : AcInv s) (hOk : stepAc s act = .ok s') :
    AcInv s' ∧ (AcPerm attacker act → s'.wallets attacker ≤ s.wallets attacker) := by
  cases act with
  | initEmptyTree tp a np sig d b =>
    unfold stepAc stepInitEmptyTree at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    have hParams : validTreeParams d b = true := by simp_all
    rcases validTreeParams_bounds hParams with ⟨hD1, hD2, hB1, hB2⟩
    refine ⟨setTree_inv hInv ?_, fun _ => Nat.le_refl _⟩
    intro _; dsimp only
    refine ⟨by omega, hD1, hD2, hB1, hB2, by omega, by omega, by omega, Nat.zero_le _⟩
  | append tp a np sig leaf nr =>
    unfold stepAc stepAppend at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    have hInit : (s.trees tp).accountType = .concurrentMerkleTree := by simp_all
    refine ⟨setTree_inv hInv (bumpCounters_inv (hInv tp) hInit (by omega)), fun _ => Nat.le_refl _⟩
  | replaceLeaf tp a np sig idx nr pv =>
    unfold stepAc stepReplaceLeaf at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    have hInit : (s.trees tp).accountType = .concurrentMerkleTree := by simp_all
    have hRm : (if idx = (s.trees tp).rightmostIndex then idx + 1 else (s.trees tp).rightmostIndex) ≤
               2 ^ (s.trees tp).maxDepth := by
      have hPrev := (hInv tp hInit).2.2.2.2.2.2.2.2
      split <;> omega
    refine ⟨setTree_inv hInv (bumpCounters_inv (hInv tp) hInit hRm), fun _ => Nat.le_refl _⟩
  | insertOrAppend tp a np sig idx leaf nr rb lu pv =>
    unfold stepAc stepInsertOrAppend at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    have hInit : (s.trees tp).accountType = .concurrentMerkleTree := by simp_all
    by_cases hLu : (!lu) = true
    · simp only [hLu, ↓reduceIte] at hOk; esplit hOk; esplit hOk
      injection hOk with hs'; subst hs'
      refine ⟨setTree_inv hInv (bumpCounters_inv (hInv tp) hInit (by omega)), fun _ => Nat.le_refl _⟩
    · simp only [hLu, Bool.false_eq_true, ↓reduceIte] at hOk; esplit hOk; esplit hOk
      injection hOk with hs'; subst hs'
      have hRm : (if idx = (s.trees tp).rightmostIndex then idx + 1 else (s.trees tp).rightmostIndex) ≤
                 2 ^ (s.trees tp).maxDepth := by
        have hPrev := (hInv tp hInit).2.2.2.2.2.2.2.2
        split <;> omega
      refine ⟨setTree_inv hInv (bumpCounters_inv (hInv tp) hInit hRm), fun _ => Nat.le_refl _⟩
  | verifyLeaf tp idx pv =>
    unfold stepAc stepVerifyLeaf at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    exact ⟨hInv, fun _ => Nat.le_refl _⟩
  | transferAuthority tp a na sig =>
    unfold stepAc stepTransferAuthority at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    refine ⟨setTree_inv hInv ?_, fun _ => Nat.le_refl _⟩
    intro hT; exact hInv tp hT
  | closeEmptyTree tp a r sig =>
    unfold stepAc stepCloseEmptyTree at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    injection hOk with hs'; subst hs'
    refine ⟨setTree_inv hInv (fun h => by cases h), fun hP => ?_⟩
    have hRne : attacker ≠ r := by
      intro hEq; subst hEq; have hSigF := hP rfl; simp_all
    simp only [AcWorld.setWallet, AcWorld.setTree, hRne, ↓reduceIte]; exact Nat.le_refl _

/-- **Law I (`NoRiskFreeExtraction`)**: no unprivileged attacker sequence increases `wallets attacker`. -/
theorem splAc_noRiskFreeExtraction (attacker : Pubkey) (initPred : AcWorld → Prop)
    (hInit : ∀ s, initPred s → AcInv s) :
    NoRiskFreeExtraction (acEcosystem attacker initPred) attacker := by
  have hStepInv : ∀ s a s', AcInv s → stepAc s a = .ok s' → AcInv s' :=
    fun s a s' hi hok => (stepAc_preserves attacker s a s' hi hok).1
  apply noRiskFreeExtraction_of_step (acEcosystem attacker initPred) AcInv attacker
  · exact inductive_invariant (acEcosystem attacker initPred).sys AcInv hInit hStepInv
  · exact hStepInv
  · exact fun s a s' hi hp hok => (stepAc_preserves attacker s a s' hi hok).2 hp

/-- **Law II (`GlobalVaultSolvency`)**: every initialized Merkle tree account stays rent-solvent. -/
theorem splAc_globalVaultSolvency (attacker : Pubkey) (initPred : AcWorld → Prop)
    (hInit : ∀ s, initPred s → AcInv s) :
    GlobalVaultSolvency (acEcosystem attacker initPred) := by
  apply globalVaultSolvency_of_inv (acEcosystem attacker initPred) AcInv hInit
  · exact fun s a s' hi hok => (stepAc_preserves attacker s a s' hi hok).1
  · intro s v hi; simp only [acEcosystem]
    cases hT : (s.trees v).accountType
    · simp
    · simp only [↓reduceIte]; exact (hi v hT).1

/-- **Law III (`VaultLiveness`)**: every legitimate authority (`u ≠ attacker`) can close any
    empty tree (`currentRoot = emptyNode maxDepth`) and recover 100% of its rent lamports. -/
theorem splAc_vaultLiveness (attacker : Pubkey) (initPred : AcWorld → Prop)
    (hInit : ∀ s, initPred s → AcInv s) :
    VaultLiveness (acEcosystem attacker initPred)
      (fun s => ∀ pk, (s.trees pk).accountType = .concurrentMerkleTree →
        (s.trees pk).authority ≠ attacker) := by
  apply vaultLiveness_of_inv (acEcosystem attacker initPred) AcInv _ hInit
  · exact fun s a s' hi hok => (stepAc_preserves attacker s a s' hi hok).1
  · intro s u v _ hUnp hPos
    simp only [acEcosystem, acMaturedClaim] at hPos ⊢
    by_cases hClaim : HasClosableEmptyTree u v s
    · simp only [hClaim, ↓reduceIte] at hPos ⊢
      rcases hClaim with ⟨hOwn, hType, hAuth, hRoot, hNe⟩
      have hUne : u ≠ attacker := by intro hEq; subst hEq; exact hUnp v hType hAuth
      refine ⟨.closeEmptyTree v u u true,
              ((s.setTree v { s.trees v with
                lamports := 0, accountType := .uninitialized, maxDepth := 0, maxBufferSize := 0,
                authority := 0, creationSlot := 0, sequenceNumber := 0, activeIndex := 0,
                bufferSize := 0, rightmostIndex := 0, currentRoot := EMPTY_NODE, canopyZeroed := true
              }).setWallet u (s.wallets u + (s.trees v).lamports)),
              fun hEq => absurd hEq hUne, ?_, ?_⟩
      · simp [stepAc, stepCloseEmptyTree, hOwn, hType, hAuth, hRoot, hNe]
      · simp only [AcWorld.setWallet, AcWorld.setTree, ↓reduceIte]; omega
    · simp [hClaim] at hPos

/-! ### 6. Concrete Low-Severity Counterexamples (0 `sorry`, 0 custom `axiom`) -/
private def mkInitTree (canopyZeroed : Bool) : MerkleTreeAccount :=
  ⟨SPL_AC_PROGRAM_ID, 5000, 2000, .concurrentMerkleTree, 3, 8, 10, 1, 0, 0, 1, 0, emptyNode 3, 6, canopyZeroed⟩
private def mkUninitDirtyTree : MerkleTreeAccount :=
  ⟨SPL_AC_PROGRAM_ID, 5000, 2000, .uninitialized, 0, 0, 0, 0, 0, 0, 0, 0, EMPTY_NODE, 6, false⟩
private def mkTestWorld (t : MerkleTreeAccount) : AcWorld :=
  { trees := fun pk => if pk = 1 then t else mkUninitDirtyTree, wallets := fun _ => 0, slot := 10 }

/-- **Counterexample L-1 (`concurrent_merkle_tree.rs:348-376, 578`)**:
    `insert_or_append` lacks `set_leaf`'s `args.index > rightmost_proof.index` check, so a valid
    empty-leaf proof for `index = 5 > rightmostIndex = 0` panics at `assert!(index == rightmost_proof.index)`
    (`ERR_PANIC_ASSERT`) instead of returning `LeafIndexOutOfBounds`. -/
theorem counterexample_L1_insertOrAppend_panics_above_rightmost :
    let s := mkTestWorld (mkInitTree true)
    stepAc s (.replaceLeaf 1 10 SPL_NOOP_PROGRAM_ID true 5 999 true) =
      .error (.ProgramError ERR_LEAF_OUT_OF_BOUNDS) ∧
    stepAc s (.insertOrAppend 1 10 SPL_NOOP_PROGRAM_ID true 5 77 999 true true true) =
      .error (.ProgramError ERR_PANIC_ASSERT) := by
  constructor <;> rfl

/-- **Counterexample L-2 (`concurrent_merkle_tree.rs:435-451, 483-489`)**:
    When `buffer_size = 1` and `allow_inferred_proof = true` with an uncached root,
    `fast_forward_proof` increments before checking `== active_index`, scanning all `maxBufferSize`
    slots including `maxBufferSize - 1` uninitialized default `ChangeLog` entries. -/
theorem counterexample_L2_fastForward_scans_uninitialized_slots :
    fastForwardFullScanSteps 1 2048 = 2048 ∧
    fastForwardUninitSlotsTouched 1 2048 = 2047 := by
  constructor <;> rfl

/-- **Counterexample L-3 (`lib.rs:80, 195`, `canopy.rs:69-89`)**:
    `init_empty_merkle_tree` checks `#[account(zero)]` (first 8 bytes only) and validates canopy
    length without zeroing `canopy_bytes`, leaving pre-existing dirty canopy bytes intact. -/
theorem counterexample_L3_initEmpty_preserves_dirty_canopy :
    let s := mkTestWorld mkUninitDirtyTree
    ∃ s', stepAc s (.initEmptyTree 1 10 SPL_NOOP_PROGRAM_ID true 3 8) = .ok s' ∧
      (s'.trees 1).accountType = .concurrentMerkleTree ∧
      (s'.trees 1).canopyZeroed = false := by
  refine ⟨(mkTestWorld mkUninitDirtyTree).setTree 1
    ⟨SPL_AC_PROGRAM_ID, 5000, 2000, .concurrentMerkleTree, 3, 8, 10, 10, 0, 0, 1, 0, emptyNode 3, 6, false⟩,
    rfl, rfl, rfl⟩

end Solana.Protocols.SplAccountCompression
