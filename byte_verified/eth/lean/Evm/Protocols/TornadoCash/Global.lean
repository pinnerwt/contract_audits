/-
  Evm/Protocols/TornadoCash/Global.lean — Formal Model & Verification of Tornado Cash
  Verbatim Lean 4 translation of `Tornado.sol`, `MerkleTreeWithHistory.sol`, and `ETHTornado.sol`.
  Defensive formal verification of ZK nullifier double-spend prevention, exact ETH pool solvency,
  and the `ROOT_HISTORY_SIZE = 30` ring-buffer eviction seam via wrapper-free `compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.TornadoCash
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim `MerkleTreeWithHistory` Ring-Buffer Helpers (`MerkleTreeWithHistory.sol:33, 89-115`) -/
def ROOT_HISTORY_SIZE : Nat := 30  -- MerkleTreeWithHistory.sol:33

@[inline] def updBool (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x == k then v else m x

@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- `MerkleTreeWithHistory.sol:89-91`: `newRootIndex = (currentRootIndex + 1) % ROOT_HISTORY_SIZE; roots[newRootIndex] = root`.
    Exact sliding-window representation of the `rootHistorySize`-slot ring buffer. -/
@[inline] def pushRoot (roots : List Nat) (newRoot historySize : Nat) : List Nat :=
  (newRoot :: roots).take historySize

/-- `MerkleTreeWithHistory.sol:99-115`: `isKnownRoot(_root)` returns `false` if `_root == 0`,
    otherwise scans the `ROOT_HISTORY_SIZE` ring buffer for `_root`. -/
@[inline] def isKnownRoot (knownRoots : List Nat) (root : Nat) : Bool :=
  root != 0 && knownRoots.contains root

/-! ### 2. Multi-Account Adversarial Pool State (`Tornado.sol:22-28`, `MerkleTreeWithHistory.sol:32-35`) -/
structure TornadoWorld where
  denomination    : Nat            -- Tornado.sol:24 (`uint256 public denomination`)
  poolEthBal      : Nat            -- address(this).balance (`ETHTornado.sol`)
  commitmentCount : Nat            -- MerkleTreeWithHistory.sol:35 (`nextIndex`)
  nullifierCount  : Nat            -- count of distinct spent nullifiers
  maxLeaves       : Nat            -- MerkleTreeWithHistory.sol:70 (`uint32(2)**levels`)
  commitments     : Nat → Bool     -- Tornado.sol:28 (`mapping(bytes32 => bool) public commitments`)
  nullifierUsed   : Nat → Bool     -- Tornado.sol:26 (`mapping(bytes32 => bool) public nullifierHashes`)
  knownRoots      : List Nat       -- MerkleTreeWithHistory.sol:32 (`roots[0..ROOT_HISTORY_SIZE-1]`)
  rootHistorySize : Nat            -- MerkleTreeWithHistory.sol:33 (`ROOT_HISTORY_SIZE = 30`)
  userEthBal      : Address → Nat  -- multi-account adversarial ETH balances

/-! ### 3. Raw Subsystem A: `deposit` (`Tornado.sol:55-63`, `MerkleTreeWithHistory.sol:68-94`, `ETHTornado.sol:25-27`) -/
inductive DepositAction where
  | deposit (depositor : Address) (commitment : Nat) (newRoot : Nat) (msgValue : Nat)

def stepDeposit (s : TornadoWorld) (act : DepositAction) : RuntimeResult TornadoWorld :=
  match act with
  | .deposit depositor commitment newRoot msgValue =>
    if s.commitments commitment then
      .error (.Revert "The commitment has been submitted")                              -- Tornado.sol:56
    else if s.commitmentCount == s.maxLeaves then
      .error (.Revert "Merkle tree is full. No more leaves can be added")               -- MerkleTreeWithHistory.sol:70
    else if msgValue ≠ s.denomination then
      .error (.Revert "Please send `mixDenomination` ETH along with transaction")       -- ETHTornado.sol:26
    else if s.userEthBal depositor < msgValue then
      .error .InsufficientBalance                                                       -- EVM value transfer
    else
      .ok { s with
        poolEthBal      := s.poolEthBal + msgValue,
        commitmentCount := s.commitmentCount + 1,                                       -- MerkleTreeWithHistory.sol:92
        commitments     := updBool s.commitments commitment true,                       -- Tornado.sol:59
        knownRoots      := pushRoot s.knownRoots newRoot s.rootHistorySize,             -- MerkleTreeWithHistory.sol:89-91
        userEthBal      := updAddr s.userEthBal depositor (s.userEthBal depositor - msgValue) }

/-! ### 4. Raw Subsystem B: `withdraw` (`Tornado.sol:76-99`, `ETHTornado.sol:29-45`) -/
inductive WithdrawAction where
  | withdraw (recipient relayer : Address) (root nullifierHash fee refund msgValue : Nat) (proofValid : Bool)

def stepWithdraw (s : TornadoWorld) (act : WithdrawAction) : RuntimeResult TornadoWorld :=
  match act with
  | .withdraw recipient relayer root nullifierHash fee refund msgValue proofValid =>
    if fee > s.denomination then
      .error (.Revert "Fee exceeds transfer value")                                     -- Tornado.sol:85
    else if s.nullifierUsed nullifierHash then
      .error (.Revert "The note has been already spent")                                -- Tornado.sol:86
    else if !isKnownRoot s.knownRoots root then
      .error (.Revert "Cannot find your merkle root")                                   -- Tornado.sol:87
    else if !proofValid then
      .error (.Revert "Invalid withdraw proof")                                         -- Tornado.sol:88-94
    else if msgValue ≠ 0 then
      .error (.Revert "Message value is supposed to be zero for ETH instance")          -- ETHTornado.sol:36
    else if refund ≠ 0 then
      .error (.Revert "Refund value is supposed to be zero for ETH instance")           -- ETHTornado.sol:37
    else if s.poolEthBal < s.denomination then
      .error .InsufficientBalance                                                       -- ETHTornado.sol:39-44 (EVM CALL)
    else
      let balAfterRecip := updAddr s.userEthBal recipient (s.userEthBal recipient + (s.denomination - fee))
      let balAfterRel   := updAddr balAfterRecip relayer (balAfterRecip relayer + fee)
      .ok { s with
        poolEthBal     := s.poolEthBal - s.denomination,                                -- (denomination - fee) + fee
        nullifierCount := s.nullifierCount + 1,
        nullifierUsed  := updBool s.nullifierUsed nullifierHash true,                   -- Tornado.sol:96
        userEthBal     := balAfterRel }

/-! ### 5. Exact Pool Solvency & Nullifier No-Double-Spend (`compose2_inductive_invariant`) -/
def GlobalInv (s : TornadoWorld) : Prop :=
  s.denomination > 0 ∧
  s.rootHistorySize = ROOT_HISTORY_SIZE ∧
  s.nullifierCount ≤ s.commitmentCount ∧
  s.commitmentCount ≤ s.maxLeaves ∧
  s.poolEthBal = (s.commitmentCount - s.nullifierCount) * s.denomination ∧
  s.knownRoots.length ≤ s.rootHistorySize

private theorem stepDeposit_preserves (s : TornadoWorld) (a : DepositAction) (s' : TornadoWorld)
    (hInv : GlobalInv s) (hStep : stepDeposit s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hDen, hHist, hNullLe, hMax, hBal, _⟩
  cases a with
  | deposit depositor commitment newRoot msgValue =>
    simp only [stepDeposit] at hStep
    split at hStep; · contradiction
    split at hStep; · contradiction
    split at hStep; · contradiction
    split at hStep; · contradiction
    rename_i _ hNotFull hValEq _
    have hVal : msgValue = s.denomination := Classical.not_not.mp hValEq
    have hLtMax : s.commitmentCount < s.maxLeaves := by
      have hNe : s.commitmentCount ≠ s.maxLeaves := fun hEq => hNotFull (by simp [hEq])
      omega
    injection hStep with hEq; subst hEq
    refine ⟨hDen, hHist, by dsimp only; omega, by dsimp only; omega, ?_, List.length_take_le _ _⟩
    dsimp only
    have hSub : s.commitmentCount + 1 - s.nullifierCount = (s.commitmentCount - s.nullifierCount) + 1 := by omega
    rw [hSub, Nat.add_mul, Nat.one_mul, hBal, hVal]

private theorem stepWithdraw_preserves (s : TornadoWorld) (a : WithdrawAction) (s' : TornadoWorld)
    (hInv : GlobalInv s) (hStep : stepWithdraw s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hDen, hHist, hNullLe, hMax, hBal, hLen⟩
  cases a with
  | withdraw recipient relayer root nullifierHash fee refund msgValue proofValid =>
    simp only [stepWithdraw] at hStep
    repeat (split at hStep; · contradiction)
    rename_i _ _ _ _ _ _ hNotLt
    have hGeDen : s.poolEthBal ≥ s.denomination := Nat.le_of_not_lt hNotLt
    have hDiffPos : s.commitmentCount - s.nullifierCount ≥ 1 := by
      cases hD : s.commitmentCount - s.nullifierCount with
      | zero => rw [hD, Nat.zero_mul] at hBal; omega
      | succ k => omega
    injection hStep with hEq; subst hEq
    refine ⟨hDen, hHist, by dsimp only; omega, hMax, ?_, hLen⟩
    dsimp only
    have hStepSub : (s.commitmentCount - s.nullifierCount) * s.denomination =
        (s.commitmentCount - (s.nullifierCount + 1)) * s.denomination + s.denomination := by
      have hSub : s.commitmentCount - s.nullifierCount = (s.commitmentCount - (s.nullifierCount + 1)) + 1 := by omega
      rw [hSub, Nat.add_mul, Nat.one_mul]
    rw [hBal, hStepSub, Nat.add_sub_cancel]

/-- Nullifier monotonicity: once `nullifierUsed nh = true`, neither `deposit` nor `withdraw` can ever unset it. -/
theorem tornado_nullifier_monotonic (s s' : TornadoWorld) (nh : Nat)
    (act : Action2 DepositAction WithdrawAction) (hUsed : s.nullifierUsed nh = true)
    (hStep : (compose2 (fun _ => True) stepDeposit stepWithdraw).step s act = .ok s') :
    s'.nullifierUsed nh = true := by
  cases act with
  | a da =>
    cases da; simp only [compose2, stepDeposit] at hStep
    repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact hUsed
  | b wa =>
    cases wa with
    | withdraw _ _ _ nh' _ _ _ _ =>
      simp only [compose2, stepWithdraw] at hStep
      repeat (split at hStep; · contradiction)
      injection hStep with hEq; subst hEq
      dsimp only [updBool]; split
      · rfl
      · exact hUsed

/-- **Theorem (Tornado Cash Exact Pool Solvency & Nullifier No-Double-Spend — Wrapper-Free `compose2`)**:
    (1) Every reachable state preserves exact pool backing `poolEthBal = (commitmentCount - nullifierCount) * denomination`
        and `nullifierCount ≤ commitmentCount` (`Tornado.sol:55-99`, `ETHTornado.sol:25-45`).
    (2) Any already-spent nullifier unconditionally fails `stepWithdraw` (`Tornado.sol:86`). -/
theorem tornado_solvency_and_no_double_spend_inductive
    (init : TornadoWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    (∀ s, Reachable (compose2 init stepDeposit stepWithdraw) s → GlobalInv s) ∧
    (∀ s (recipient relayer : Address) root nh fee refund msgVal proofValid s',
      s.nullifierUsed nh = true →
      stepWithdraw s (.withdraw recipient relayer root nh fee refund msgVal proofValid) ≠ .ok s') := by
  constructor
  · exact compose2_inductive_invariant init GlobalInv stepDeposit stepWithdraw hInit
      stepDeposit_preserves stepWithdraw_preserves
  · intro s recipient relayer root nh fee refund msgVal proofValid s' hUsed hOk
    simp only [stepWithdraw, hUsed, ↓reduceIte] at hOk
    split at hOk <;> contradiction

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem: `ROOT_HISTORY_SIZE = 30` Eviction -/
/-- Helper: apply `n` sequential deposits with distinct commitments `base + k` and roots `100 + base + k`. -/
def applyDeposits (s : TornadoWorld) (depositor : Address) (base : Nat) : Nat → RuntimeResult TornadoWorld
  | 0     => .ok s
  | n + 1 =>
    match applyDeposits s depositor base n with
    | .ok sPrev => stepDeposit sPrev (.deposit depositor (base + n) (100 + base + n) sPrev.denomination)
    | .error e  => .error e

private theorem applyDeposits_reachable (s₀ : TornadoWorld) (depositor : Address) (base : Nat) :
    ∀ n s', applyDeposits s₀ depositor base n = .ok s' →
      Reachable (compose2 (· = s₀) stepDeposit stepWithdraw) s'
  | 0, s', h => by simp only [applyDeposits] at h; injection h with hEq; subst hEq; exact .init rfl
  | n + 1, s', h => by
    simp only [applyDeposits] at h
    cases hPrev : applyDeposits s₀ depositor base n with
    | error e => rw [hPrev] at h; contradiction
    | ok sPrev =>
      rw [hPrev] at h
      exact .step (applyDeposits_reachable s₀ depositor base n sPrev hPrev)
        (a := Action2.a (.deposit depositor (base + n) (100 + base + n) sPrev.denomination)) h

/-- **Counterexample Seam (`ROOT_HISTORY_SIZE = 30` Ring-Buffer Eviction)**:
    A valid zkSNARK proof generated against an earlier root `r0` succeeds in `s₀`, but once 30
    subsequent deposits overwrite the `ROOT_HISTORY_SIZE = 30` ring buffer (`MerkleTreeWithHistory.sol:33, 89-91`),
    `isKnownRoot(r0)` becomes `false` and the exact same valid proof reverts with
    `"Cannot find your merkle root"` (`Tornado.sol:87`). -/
theorem counterexample_tornado_root_history_eviction_seam :
    ∃ (s₀ sW s₃₀ : TornadoWorld) (depositor recipient relayer : Address) (r0 nh : Nat),
      GlobalInv s₀ ∧
      isKnownRoot s₀.knownRoots r0 = true ∧
      stepWithdraw s₀ (.withdraw recipient relayer r0 nh 0 0 0 true) = .ok sW ∧
      applyDeposits s₀ depositor 1 30 = .ok s₃₀ ∧
      Reachable (compose2 (· = s₀) stepDeposit stepWithdraw) s₃₀ ∧
      s₃₀.knownRoots.length = ROOT_HISTORY_SIZE ∧
      isKnownRoot s₃₀.knownRoots r0 = false ∧
      stepWithdraw s₃₀ (.withdraw recipient relayer r0 nh 0 0 0 true) =
        .error (.Revert "Cannot find your merkle root") := by
  let depositor := addr 1
  let recipient := addr 2
  let relayer   := addr 3
  let r0 : Nat  := 1
  let nh : Nat  := 777
  let s₀ : TornadoWorld := {
    denomination    := 1,
    poolEthBal      := 1,
    commitmentCount := 1,
    nullifierCount  := 0,
    maxLeaves       := 1048576,  -- 2^20 (`levels = 20`)
    commitments     := updBool (fun _ => false) 0 true,
    nullifierUsed   := fun _ => false,
    knownRoots      := [r0],
    rootHistorySize := ROOT_HISTORY_SIZE,
    userEthBal      := updAddr (fun _ => 0) depositor 100 }
  let sW  : TornadoWorld := match stepWithdraw s₀ (.withdraw recipient relayer r0 nh 0 0 0 true) with
    | .ok s => s | .error _ => s₀
  let s₃₀ : TornadoWorld := match applyDeposits s₀ depositor 1 30 with
    | .ok s => s | .error _ => s₀
  have hInv0 : GlobalInv s₀ := ⟨by decide, rfl, by decide, by decide, by decide, by decide⟩
  have h30 : applyDeposits s₀ depositor 1 30 = .ok s₃₀ := rfl
  exact ⟨s₀, sW, s₃₀, depositor, recipient, relayer, r0, nh,
    hInv0, rfl, rfl, h30, applyDeposits_reachable s₀ depositor 1 30 s₃₀ h30, rfl, rfl, rfl⟩

end Evm.Protocols.TornadoCash
