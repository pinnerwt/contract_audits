/-
  Evm/Protocols/HopBridge/Global.lean — Formal Verification of Hop Protocol Bridge
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/hop/contracts/bridges/`):
    `Accounting.sol` (29-30, 44-53, 110-128, 148-178), `Bridge.sol` (21-25, 61-65, 215-279, 342-384),
    `L1_Bridge.sol` (19-26, 34-49, 120-166, 184-251, 275-398, 402-417, 445-457).
  Composes raw subsystems (`stepAccounting` + `stepTransferRoot`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.HopBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

abbrev AccountId := Nat
abbrev RootId := Nat
def TIME_SLOT_SIZE : Nat := 14400              -- `L1_Bridge.sol:49` (4 hours)
def CHALLENGE_PERIOD : Nat := 86400            -- `L1_Bridge.sol:44` (1 day = 6 time slots)
def CHALLENGE_RESOLUTION_PERIOD : Nat := 864000 -- `L1_Bridge.sol:45` (10 days)
def MIN_BOND_DELAY : Nat := 900                -- `L1_Bridge.sol:46` (15 minutes)
def CHALLENGE_AMOUNT_DIVISOR : Nat := 10       -- `L1_Bridge.sol:48`
def getTimeSlot (t : Nat) : Nat := t / TIME_SLOT_SIZE                -- `L1_Bridge.sol:455-457`
def challengeAmt (amt : Nat) : Nat := amt / CHALLENGE_AMOUNT_DIVISOR -- `L1_Bridge.sol:450-453`
def bondAmt (amt : Nat) : Nat := amt + challengeAmt amt              -- `L1_Bridge.sol:445-448`

/-- Verbatim `L1_Bridge.TransferBond` (`L1_Bridge.sol:19-26`). -/
structure TransferBond where
  bonder : AccountId := 0
  createdAt : Nat := 0
  totalAmount : Nat := 0
  challengeStartTime : Nat := 0
  challenger : AccountId := 0
  challengeResolved : Bool := false
  deriving DecidableEq, Repr

/-- Multi-account Hop Protocol `L1_Bridge` + `Bridge` + `Accounting` state. -/
structure HopWorld where
  token : TokenSpec
  timestamp : Nat
  escrowBal : Nat
  isBonder : AccountId → Bool              -- `Accounting.sol:83-85`
  credit : AccountId → Nat                 -- `Accounting.sol:29`
  debit : AccountId → Nat                  -- `Accounting.sol:30`
  trackedAccounts : List AccountId
  slotBonded : Nat → AccountId → Nat       -- `L1_Bridge.sol:37` (`timeSlotToAmountBonded`)
  spentTransfer : Nat → Bool               -- `Bridge.sol:62`
  bondedWithdrawal : AccountId → Nat → Nat -- `Bridge.sol:63`
  rootTotal : RootId → Nat                 -- `Bridge.sol:22, 61`
  rootWithdrawn : RootId → Nat             -- `Bridge.sol:23`
  rootCommittedAt : RootId → Nat           -- `L1_Bridge.sol:35` (`transferRootCommittedAt`)
  bonds : RootId → TransferBond            -- `L1_Bridge.sol:36` (`transferBonds`)
  trackedRoots : List RootId

def sumFn (xs : List Nat) (f : Nat → Nat) : Nat := match xs with | [] => 0 | a :: r => f a + sumFn r f
private theorem sumFn_congr (xs : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ xs, f x = g x) : sumFn xs f = sumFn xs g := by
  induction xs with | nil => rfl | cons a r ih => simp only [sumFn]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem sumFn_upd_mem (xs : List Nat) (hnd : xs.Nodup) (f : Nat → Nat) (t v : Nat) (hmem : t ∈ xs) :
    sumFn xs (fun x => if x == t then v else f x) + f t = sumFn xs f + v := by
  induction xs with | nil => cases hmem | cons a r ih =>
    simp only [sumFn]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq; rw [sumFn_congr r _ f (fun x hx => by have hne : x ≠ a := fun h => hnm (h ▸ hx); simp [hne])]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ r := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
private theorem sumFn_add_tracked (xs : List Nat) (hnd : xs.Nodup) (f : Nat → Nat) (h0 : ∀ x, x ∉ xs → f x = 0) (a amt : Nat) :
    sumFn (if a ∈ xs then xs else a :: xs) (fun x => if x == a then f x + amt else f x) = sumFn xs f + amt := by
  by_cases hm : a ∈ xs
  · rw [ite_eq_left hm]; have hu := sumFn_upd_mem xs hnd f a (f a + amt) hm
    rw [sumFn_congr xs _ (fun x => if x == a then f a + amt else f x) (fun x _ => by by_cases h : x = a <;> simp [h])]; omega
  · rw [ite_eq_right hm]; simp only [sumFn, beq_self_eq_true, ↓reduceIte, h0 a hm]
    rw [sumFn_congr xs _ f (fun x hx => by have hne : x ≠ a := fun h => hm (h ▸ hx); simp [hne])]; omega
private theorem sumFn_same_tracked (xs : List Nat) (f : Nat → Nat) (h0 : ∀ x, x ∉ xs → f x = 0) (a : Nat) :
    sumFn (if a ∈ xs then xs else a :: xs) f = sumFn xs f := by
  split
  · rfl
  · simp [sumFn, h0 a ‹_›]
private theorem sumFn_sub_tracked (xs : List Nat) (hnd : xs.Nodup) (f : Nat → Nat) (h0 : ∀ x, x ∉ xs → f x = 0) (a amt : Nat) (hle : amt ≤ f a) :
    sumFn xs (fun x => if x == a then f x - amt else f x) + amt = sumFn xs f := by
  by_cases hm : a ∈ xs
  · have hu := sumFn_upd_mem xs hnd f a (f a - amt) hm
    rw [sumFn_congr xs _ (fun x => if x == a then f a - amt else f x) (fun x _ => by by_cases h : x = a <;> simp [h])]; omega
  · have ha0 : amt = 0 := by have := h0 a hm; omega
    subst ha0; rw [sumFn_congr xs _ f (fun x _ => by by_cases h : x = a <;> simp [h])]; omega
private theorem nodup_ins (xs : List Nat) (h : xs.Nodup) (a : Nat) : (if a ∈ xs then xs else a :: xs).Nodup := by
  split
  · exact h
  · exact List.nodup_cons.mpr ⟨‹_›, h⟩
private theorem not_mem_ins {xs : List Nat} {a x : Nat} (hx : x ∉ (if a ∈ xs then xs else a :: xs)) : x ≠ a ∧ x ∉ xs := by
  by_cases hm : a ∈ xs
  · rw [ite_eq_left hm] at hx; exact ⟨fun h => hx (h ▸ hm), hx⟩
  · rw [ite_eq_right hm, List.mem_cons, not_or] at hx; exact hx
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h

/-- Verbatim `L1_Bridge._additionalDebit` (`L1_Bridge.sol:388-398`): sums 6 slots (`cs - 0..5`); excludes `cs - 6`. -/
def additionalDebit (s : HopWorld) (bonder : AccountId) : Nat :=
  let cs := getTimeSlot s.timestamp
  s.slotBonded cs bonder + (if cs ≥ 1 then s.slotBonded (cs - 1) bonder else 0) + (if cs ≥ 2 then s.slotBonded (cs - 2) bonder else 0) +
  (if cs ≥ 3 then s.slotBonded (cs - 3) bonder else 0) + (if cs ≥ 4 then s.slotBonded (cs - 4) bonder else 0) + (if cs ≥ 5 then s.slotBonded (cs - 5) bonder else 0)
def totalCredit (s : HopWorld) : Nat := sumFn s.trackedAccounts s.credit
def totalDebit (s : HopWorld) : Nat := sumFn s.trackedAccounts s.debit
def activeChallengeSum (s : HopWorld) (g : Nat → Nat) : Nat :=
  sumFn s.trackedRoots (fun r => if (s.bonds r).challengeStartTime != 0 && !(s.bonds r).challengeResolved then g (s.bonds r).totalAmount else 0)

inductive AccountingAction where
  | stake (bonder : AccountId) (amount : Nat) | unstake (bonder : AccountId) (amount : Nat)
  | bondWithdrawal (bonder : AccountId) (transferId amount : Nat) | sendToL2 (amount : Nat) | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
inductive TransferRootAction where
  | bondTransferRoot (bonder : AccountId) (rootId totalAmount : Nat) | confirmTransferRoot (rootId totalAmount committedAt : Nat)
  | challengeTransferBond (challenger : AccountId) (rootId : Nat) | resolveChallenge (rootId : Nat)
  deriving DecidableEq, Repr

/-- Raw Accounting + Bridge withdrawal subsystem (`Accounting.sol:148-178`, `Bridge.sol:215-237`, `L1_Bridge.sol:120-140`). -/
def stepAccounting (s : HopWorld) (act : AccountingAction) : RuntimeResult HopWorld := match act with
  | .stake bonder amount => .ok { s with escrowBal := s.escrowBal + deliveredAmount s.token amount, credit := fun x => if x == bonder then s.credit x + amount else s.credit x, trackedAccounts := if bonder ∈ s.trackedAccounts then s.trackedAccounts else bonder :: s.trackedAccounts }
  | .unstake bonder amount =>
      if s.credit bonder < amount then .error (.Revert "SafeMath: subtraction overflow")
      else if s.credit bonder - amount < s.debit bonder + additionalDebit s bonder then .error (.Revert "ACT: Not enough available credit")
      else if s.escrowBal < amount then .error .InsufficientBalance
      else .ok { s with escrowBal := s.escrowBal - amount, credit := fun x => if x == bonder then s.credit x - amount else s.credit x }
  | .bondWithdrawal bonder tid amount =>
      if !s.isBonder bonder then .error (.Revert "ACT: Caller is not registered bonder")
      else if s.bondedWithdrawal bonder tid != 0 then .error (.Revert "BRG: Withdrawal has already been bonded")
      else if s.spentTransfer tid then .error (.Revert "BRG: The transfer has already been withdrawn")
      else if s.credit bonder < s.debit bonder + amount + additionalDebit s bonder then .error (.Revert "ACT: Not enough available credit")
      else if s.escrowBal < amount then .error .InsufficientBalance
      else .ok { s with escrowBal := s.escrowBal - amount, debit := fun x => if x == bonder then s.debit x + amount else s.debit x, trackedAccounts := if bonder ∈ s.trackedAccounts then s.trackedAccounts else bonder :: s.trackedAccounts, spentTransfer := fun id => if id == tid then true else s.spentTransfer id, bondedWithdrawal := fun b id => if b == bonder && id == tid then amount else s.bondedWithdrawal b id }
  | .sendToL2 amount => if amount == 0 then .error (.Revert "L1_BRG: Must transfer a non-zero amount") else .ok { s with escrowBal := s.escrowBal + deliveredAmount s.token amount }
  | .advanceTime dt => .ok { s with timestamp := s.timestamp + dt }

/-- Raw TransferRoot bonding, confirmation, challenge & slashing subsystem (`L1_Bridge.sol:184-384`). -/
def stepTransferRoot (s : HopWorld) (act : TransferRootAction) : RuntimeResult HopWorld := match act with
  | .bondTransferRoot bonder rootId totalAmount =>
      if !s.isBonder bonder then .error (.Revert "ACT: Caller is not registered bonder")
      else if totalAmount == 0 then .error (.Revert "BRG: Cannot set TransferRoot totalAmount of 0")
      else if s.rootCommittedAt rootId != 0 then .error (.Revert "L1_BRG: TransferRoot has already been confirmed")
      else if (s.bonds rootId).createdAt != 0 then .error (.Revert "L1_BRG: TransferRoot has already been bonded")
      else if s.rootTotal rootId != 0 then .error (.Revert "BRG: Transfer root already set")
      else if s.timestamp == 0 then .error (.Revert "timestamp zero")
      else let bAmt := bondAmt totalAmount; let cs := getTimeSlot s.timestamp
           if s.credit bonder < s.debit bonder + additionalDebit s bonder + bAmt then .error (.Revert "ACT: Not enough available credit")
           else .ok { s with slotBonded := fun sl b => if sl == cs && b == bonder then s.slotBonded sl b + bAmt else s.slotBonded sl b, rootTotal := fun r => if r == rootId then totalAmount else s.rootTotal r, bonds := fun r => if r == rootId then { bonder := bonder, createdAt := s.timestamp, totalAmount := totalAmount } else s.bonds r, trackedRoots := if rootId ∈ s.trackedRoots then s.trackedRoots else rootId :: s.trackedRoots }
  | .confirmTransferRoot rootId totalAmount committedAt =>
      if s.rootCommittedAt rootId != 0 then .error (.Revert "L1_BRG: TransferRoot already confirmed")
      else if committedAt == 0 then .error (.Revert "L1_BRG: rootCommittedAt must be greater than 0")
      else .ok { s with rootCommittedAt := fun r => if r == rootId then committedAt else s.rootCommittedAt r, rootTotal := fun r => if r == rootId && (s.bonds rootId).createdAt == 0 && s.rootTotal rootId == 0 then totalAmount else s.rootTotal r }
  | .challengeTransferBond challenger rootId =>
      let tb := s.bonds rootId
      if s.rootCommittedAt rootId != 0 then .error (.Revert "L1_BRG: TransferRoot has already been confirmed")
      else if tb.createdAt == 0 then .error (.Revert "L1_BRG: TransferRoot has not been bonded")
      else if tb.createdAt + CHALLENGE_PERIOD < s.timestamp then .error (.Revert "L1_BRG: TransferRoot cannot be challenged after challenge period")
      else if tb.challengeStartTime != 0 then .error (.Revert "L1_BRG: TransferRoot already challenged")
      else if s.timestamp == 0 then .error (.Revert "timestamp zero")
      else let bAmt := bondAmt tb.totalAmount; let cStake := challengeAmt tb.totalAmount; let sl := getTimeSlot tb.createdAt
           if s.slotBonded sl tb.bonder < bAmt then .error (.Revert "SafeMath: subtraction overflow")
           else .ok { s with escrowBal := s.escrowBal + deliveredAmount s.token cStake, debit := fun x => if x == tb.bonder then s.debit x + bAmt else s.debit x, trackedAccounts := if tb.bonder ∈ s.trackedAccounts then s.trackedAccounts else tb.bonder :: s.trackedAccounts, slotBonded := fun k b => if k == sl && b == tb.bonder then s.slotBonded k b - bAmt else s.slotBonded k b, bonds := fun r => if r == rootId then { tb with challengeStartTime := s.timestamp, challenger := challenger } else s.bonds r }
  | .resolveChallenge rootId =>
      let tb := s.bonds rootId
      if tb.challengeStartTime == 0 then .error (.Revert "L1_BRG: TransferRoot has not been challenged")
      else if s.timestamp ≤ tb.challengeStartTime + CHALLENGE_RESOLUTION_PERIOD then .error (.Revert "L1_BRG: Challenge period has not ended")
      else if tb.challengeResolved then .error (.Revert "L1_BRG: TransferRoot already resolved")
      else let bAmt := bondAmt tb.totalAmount; let cStake := challengeAmt tb.totalAmount
           if s.rootCommittedAt rootId > 0 then -- Invalid challenge (`L1_Bridge.sol:357-374`)
             if s.debit tb.bonder < bAmt then .error (.Revert "SafeMath: subtraction overflow")
             else let w := if tb.createdAt > s.rootCommittedAt rootId + MIN_BOND_DELAY then tb.bonder else tb.challenger
                  .ok { s with credit := fun x => if x == w then s.credit x + cStake else s.credit x, debit := fun x => if x == tb.bonder then s.debit x - bAmt else s.debit x, trackedAccounts := if w ∈ s.trackedAccounts then s.trackedAccounts else w :: s.trackedAccounts, bonds := fun r => if r == rootId then { tb with challengeResolved := true } else s.bonds r }
           else -- Valid challenge / 25% burn + 175% reward slashing (`L1_Bridge.sol:375-381`)
             let burnAmt := cStake / 4; let rewardAmt := (cStake * 7) / 4
             if s.escrowBal < burnAmt then .error .InsufficientBalance
             else .ok { s with escrowBal := s.escrowBal - burnAmt, credit := fun x => if x == tb.challenger then s.credit x + rewardAmt else s.credit x, trackedAccounts := if tb.challenger ∈ s.trackedAccounts then s.trackedAccounts else tb.challenger :: s.trackedAccounts, bonds := fun r => if r == rootId then { tb with challengeResolved := true } else s.bonds r }

/-- Global Hop Bridge invariant: safe ERC-20, multi-account escrow+debit solvency, and TransferRoot withdrawal cap. -/
def HopGlobalInv (s : HopWorld) : Prop :=
  isSafeErc20 s.token ∧ s.trackedAccounts.Nodup ∧ s.trackedRoots.Nodup ∧ (∀ a, a ∉ s.trackedAccounts → s.credit a = 0 ∧ s.debit a = 0) ∧
  (∀ r, r ∉ s.trackedRoots → (s.bonds r).createdAt = 0 ∧ (s.bonds r).challengeStartTime = 0 ∧ (s.bonds r).challengeResolved = false) ∧
  (∀ r, (s.bonds r).createdAt = 0 → (s.bonds r).challengeStartTime = 0) ∧ (∀ r, (s.bonds r).challengeStartTime = 0 → (s.bonds r).challengeResolved = false) ∧
  (∀ r, s.rootWithdrawn r ≤ s.rootTotal r) ∧ s.escrowBal + totalDebit s ≥ totalCredit s + activeChallengeSum s challengeAmt + activeChallengeSum s bondAmt

theorem stepAccounting_preserves_inv (s : HopWorld) (act : AccountingAction) (s' : HopWorld) (hInv : HopGlobalInv s) (hStep : stepAccounting s act = .ok s') : HopGlobalInv s' := by
  rcases hInv with ⟨hSafe, hNdA, hNdR, hSuppA, hSuppR, hZB, hZR, hCap, hSolv⟩; cases act with
  | stake bonder amount =>
    simp only [stepAccounting] at hStep; injection hStep with hEq; subst hEq; have hDel := safeErc20_exact_delivery s.token amount hSafe
    have hC := sumFn_add_tracked s.trackedAccounts hNdA s.credit (fun x hx => (hSuppA x hx).1) bonder amount; have hD := sumFn_same_tracked s.trackedAccounts s.debit (fun x hx => (hSuppA x hx).2) bonder
    refine ⟨hSafe, nodup_ins _ hNdA _, hNdR, fun x hx => by rcases not_mem_ins hx with ⟨h1, h2⟩; simp [h1, (hSuppA x h2).1, (hSuppA x h2).2], hSuppR, hZB, hZR, hCap, ?_⟩
    unfold totalCredit totalDebit activeChallengeSum at *; dsimp only; rw [hC, hD, hDel]; omega
  | unstake bonder amount =>
    simp only [stepAccounting] at hStep; rcases ite_err_eq_ok hStep with ⟨hCr, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩; injection hStep with hEq; subst hEq
    have hSub := sumFn_sub_tracked s.trackedAccounts hNdA s.credit (fun x hx => (hSuppA x hx).1) bonder amount (by omega)
    refine ⟨hSafe, hNdA, hNdR, fun x hx => by have h0 := hSuppA x hx; dsimp only; split <;> simp [h0.1, h0.2], hSuppR, hZB, hZR, hCap, ?_⟩
    unfold totalCredit totalDebit activeChallengeSum at *; dsimp only
    have hEqC : sumFn s.trackedAccounts (fun x => if x == bonder then s.credit x - amount else s.credit x) = sumFn s.trackedAccounts s.credit - amount := by omega
    rw [hEqC]; omega
  | bondWithdrawal bonder tid amount =>
    simp only [stepAccounting] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩; injection hStep with hEq; subst hEq
    have hD := sumFn_add_tracked s.trackedAccounts hNdA s.debit (fun x hx => (hSuppA x hx).2) bonder amount; have hC := sumFn_same_tracked s.trackedAccounts s.credit (fun x hx => (hSuppA x hx).1) bonder
    refine ⟨hSafe, nodup_ins _ hNdA _, hNdR, fun x hx => by rcases not_mem_ins hx with ⟨h1, h2⟩; simp [h1, (hSuppA x h2).1, (hSuppA x h2).2], hSuppR, hZB, hZR, hCap, ?_⟩
    unfold totalCredit totalDebit activeChallengeSum at *; dsimp only; rw [hC, hD]; omega
  | sendToL2 amount =>
    simp only [stepAccounting] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    refine ⟨hSafe, hNdA, hNdR, hSuppA, hSuppR, hZB, hZR, hCap, ?_⟩; unfold totalCredit totalDebit activeChallengeSum at *; dsimp only; omega
  | advanceTime dt => simp only [stepAccounting] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSafe, hNdA, hNdR, hSuppA, hSuppR, hZB, hZR, hCap, hSolv⟩

theorem stepTransferRoot_preserves_inv (s : HopWorld) (act : TransferRootAction) (s' : HopWorld) (hInv : HopGlobalInv s) (hStep : stepTransferRoot s act = .ok s') : HopGlobalInv s' := by
  rcases hInv with ⟨hSafe, hNdA, hNdR, hSuppA, hSuppR, hZB, hZR, hCap, hSolv⟩; cases act with
  | bondTransferRoot bonder rootId totalAmount =>
    simp only [stepTransferRoot] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBC0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hRT0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hTs, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    have hCS0 : (s.bonds rootId).challengeStartTime = 0 := hZB rootId (by simpa using hBC0)
    have hSame : ∀ g, sumFn (if rootId ∈ s.trackedRoots then s.trackedRoots else rootId :: s.trackedRoots) (fun r => if (if r == rootId then { bonder := bonder, createdAt := s.timestamp, totalAmount := totalAmount : TransferBond } else s.bonds r).challengeStartTime != 0 && !(if r == rootId then { bonder := bonder, createdAt := s.timestamp, totalAmount := totalAmount : TransferBond } else s.bonds r).challengeResolved then g (if r == rootId then { bonder := bonder, createdAt := s.timestamp, totalAmount := totalAmount : TransferBond } else s.bonds r).totalAmount else 0) = activeChallengeSum s g := fun g => by
      rw [sumFn_congr _ _ (fun r => if (s.bonds r).challengeStartTime != 0 && !(s.bonds r).challengeResolved then g (s.bonds r).totalAmount else 0) (fun r _ => by by_cases hr : r = rootId <;> simp [hr, hCS0])]; exact sumFn_same_tracked s.trackedRoots _ (fun r hr => by simp [(hSuppR r hr).2.1]) rootId
    refine ⟨hSafe, hNdA, nodup_ins _ hNdR _, hSuppA, fun r hr => by rcases not_mem_ins hr with ⟨h1, h2⟩; simp [h1, hSuppR r h2], fun r hr => ?_, fun r hr => ?_, fun r => ?_, ?_⟩
    · by_cases heq : r = rootId
      · subst heq; simp at hr; exact absurd (by simpa using hr) hTs
      · simp [heq] at hr ⊢; exact hZB r hr
    · by_cases heq : r = rootId
      · subst heq; simp
      · simp [heq] at hr ⊢; exact hZR r hr
    · by_cases hr : r = rootId
      · subst hr; have := hCap r; have h0 : s.rootTotal r = 0 := (by simpa using hRT0); dsimp only; rw [beq_self_eq_true]; simp only [↓reduceIte]; omega
      · simp [hr, hCap r]
    · unfold activeChallengeSum at hSame ⊢; dsimp only [totalCredit, totalDebit] at *; rw [hSame challengeAmt, hSame bondAmt]; exact hSolv
  | confirmTransferRoot rootId totalAmount committedAt =>
    simp only [stepTransferRoot] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    refine ⟨hSafe, hNdA, hNdR, hSuppA, hSuppR, hZB, hZR, fun r => ?_, hSolv⟩
    by_cases h : r == rootId && (s.bonds rootId).createdAt == 0 && s.rootTotal rootId == 0
    · simp only [h, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hr, _⟩, h0⟩; have := hCap r; subst hr; omega
    · simp [h, hCap r]
  | challengeTransferBond challenger rootId =>
    simp only [stepTransferRoot] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBCne, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hCS0, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hTs, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; let tb := s.bonds rootId
    have hMemR : rootId ∈ s.trackedRoots := Classical.byContradiction fun hnm => hBCne (by simp [(hSuppR rootId hnm).1])
    have hCS0' : tb.challengeStartTime = 0 := (by simpa using hCS0); have hResF : tb.challengeResolved = false := hZR rootId hCS0'; have hTsNe : (s.timestamp != 0) = true := (by simpa using hTs)
    have hD := sumFn_add_tracked s.trackedAccounts hNdA s.debit (fun x hx => (hSuppA x hx).2) tb.bonder (bondAmt tb.totalAmount); have hC := sumFn_same_tracked s.trackedAccounts s.credit (fun x hx => (hSuppA x hx).1) tb.bonder; have hDel := safeErc20_exact_delivery s.token (challengeAmt tb.totalAmount) hSafe
    have hUpd : ∀ g, sumFn s.trackedRoots (fun r => if (if r == rootId then { tb with challengeStartTime := s.timestamp, challenger := challenger } else s.bonds r).challengeStartTime != 0 && !(if r == rootId then { tb with challengeStartTime := s.timestamp, challenger := challenger } else s.bonds r).challengeResolved then g (if r == rootId then { tb with challengeStartTime := s.timestamp, challenger := challenger } else s.bonds r).totalAmount else 0) = activeChallengeSum s g + g tb.totalAmount := fun g => by
      have hu := sumFn_upd_mem s.trackedRoots hNdR (fun r => if (s.bonds r).challengeStartTime != 0 && !(s.bonds r).challengeResolved then g (s.bonds r).totalAmount else 0) rootId (g tb.totalAmount) hMemR
      rw [sumFn_congr s.trackedRoots _ (fun r => if r == rootId then g tb.totalAmount else if (s.bonds r).challengeStartTime != 0 && !(s.bonds r).challengeResolved then g (s.bonds r).totalAmount else 0) (fun r _ => by by_cases hr : r = rootId <;> simp [hr, hTsNe, hResF])]
      dsimp only [tb] at hCS0'; simp only [hCS0', bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hu; unfold activeChallengeSum; omega
    refine ⟨hSafe, nodup_ins _ hNdA _, hNdR, fun x hx => by rcases not_mem_ins hx with ⟨h1, h2⟩; simp [h1, (hSuppA x h2).1, (hSuppA x h2).2], fun r hr => by have hne : r ≠ rootId := fun h => hr (h ▸ hMemR); simp [hne, hSuppR r hr],
      fun r hr => by have hne : r ≠ rootId := fun h => hBCne (by subst h; simpa using hr); simp [hne] at hr ⊢; exact hZB r hr, fun r hr => ?_, hCap, ?_⟩
    · by_cases heq : r = rootId
      · subst heq; simp at hr; exact absurd (by simpa using hr) hTs
      · simp [heq] at hr ⊢; exact hZR r hr
    · unfold totalCredit totalDebit activeChallengeSum at hSolv ⊢; unfold activeChallengeSum at hUpd; dsimp only [tb] at hUpd hC hD hDel ⊢; rw [hC, hD, hDel, hUpd challengeAmt, hUpd bondAmt]; omega
  | resolveChallenge rootId =>
    simp only [stepTransferRoot] at hStep; rcases ite_err_eq_ok hStep with ⟨hCSne, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hResF, hStep⟩; let tb := s.bonds rootId
    have hMemR : rootId ∈ s.trackedRoots := Classical.byContradiction fun hnm => hCSne (by simp [(hSuppR rootId hnm).2.1])
    have hCSne' : (tb.challengeStartTime != 0) = true := (by simpa using hCSne); have hResF' : tb.challengeResolved = false := (by simpa using hResF)
    have hDrop : ∀ g, sumFn s.trackedRoots (fun r => if (if r == rootId then { tb with challengeResolved := true } else s.bonds r).challengeStartTime != 0 && !(if r == rootId then { tb with challengeResolved := true } else s.bonds r).challengeResolved then g (if r == rootId then { tb with challengeResolved := true } else s.bonds r).totalAmount else 0) + g tb.totalAmount = activeChallengeSum s g := fun g => by
      have hu := sumFn_upd_mem s.trackedRoots hNdR (fun r => if (s.bonds r).challengeStartTime != 0 && !(s.bonds r).challengeResolved then g (s.bonds r).totalAmount else 0) rootId 0 hMemR
      rw [sumFn_congr s.trackedRoots _ (fun r => if r == rootId then 0 else if (s.bonds r).challengeStartTime != 0 && !(s.bonds r).challengeResolved then g (s.bonds r).totalAmount else 0) (fun r _ => by by_cases hr : r = rootId <;> simp [hr])]
      dsimp only [tb] at hCSne' hResF'; simp only [hCSne', hResF', Bool.not_false, Bool.and_self, ↓reduceIte] at hu; unfold activeChallengeSum; omega
    have hZB' : ∀ r, (if r == rootId then { tb with challengeResolved := true } else s.bonds r).createdAt = 0 → (if r == rootId then { tb with challengeResolved := true } else s.bonds r).challengeStartTime = 0 := fun r hr => by
      by_cases heq : r = rootId
      · subst heq; exact absurd (hZB r (by simpa using hr)) (by simpa using hCSne)
      · simp [heq] at hr ⊢; exact hZB r hr
    split at hStep
    · rcases ite_err_eq_ok hStep with ⟨hDeb, hStep⟩; injection hStep with hEq; subst hEq
      let w := if tb.createdAt > s.rootCommittedAt rootId + MIN_BOND_DELAY then tb.bonder else tb.challenger; let xs' := if w ∈ s.trackedAccounts then s.trackedAccounts else w :: s.trackedAccounts
      have hC := sumFn_add_tracked s.trackedAccounts hNdA s.credit (fun x hx => (hSuppA x hx).1) w (challengeAmt tb.totalAmount)
      have hD0 : sumFn xs' s.debit = sumFn s.trackedAccounts s.debit := sumFn_same_tracked s.trackedAccounts s.debit (fun x hx => (hSuppA x hx).2) w
      have hDebSub := sumFn_sub_tracked xs' (nodup_ins _ hNdA w) s.debit (fun x hx => (hSuppA x (not_mem_ins hx).2).2) tb.bonder (bondAmt tb.totalAmount) (by dsimp only [tb]; omega)
      refine ⟨hSafe, nodup_ins _ hNdA w, hNdR, fun x hx => by rcases not_mem_ins hx with ⟨h1, h2⟩; have h0 := hSuppA x h2; dsimp only; exact ⟨by simp [h1, h0.1], by split <;> simp [h0.2]⟩, fun r hr => by have hne : r ≠ rootId := fun h => hr (h ▸ hMemR); simp [hne, hSuppR r hr], hZB', fun r hr => by have hne : r ≠ rootId := fun h => hCSne (by subst h; simpa using hr); simp [hne] at hr ⊢; exact hZR r hr, hCap, ?_⟩
      have hd1 := hDrop challengeAmt; have hd2 := hDrop bondAmt; unfold totalCredit totalDebit activeChallengeSum at *; dsimp only [tb, w, xs'] at hd1 hd2 hC hD0 hDebSub ⊢
      have hDebEq : sumFn (if (if (s.bonds rootId).createdAt > s.rootCommittedAt rootId + MIN_BOND_DELAY then (s.bonds rootId).bonder else (s.bonds rootId).challenger) ∈ s.trackedAccounts then s.trackedAccounts else (if (s.bonds rootId).createdAt > s.rootCommittedAt rootId + MIN_BOND_DELAY then (s.bonds rootId).bonder else (s.bonds rootId).challenger) :: s.trackedAccounts)
          (fun x => if x == (s.bonds rootId).bonder then s.debit x - bondAmt (s.bonds rootId).totalAmount else s.debit x) = sumFn s.trackedAccounts s.debit - bondAmt (s.bonds rootId).totalAmount := by omega
      rw [hC, hDebEq]; omega
    · rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩; injection hStep with hEq; subst hEq
      have hC := sumFn_add_tracked s.trackedAccounts hNdA s.credit (fun x hx => (hSuppA x hx).1) tb.challenger ((challengeAmt tb.totalAmount * 7) / 4); have hD := sumFn_same_tracked s.trackedAccounts s.debit (fun x hx => (hSuppA x hx).2) tb.challenger
      refine ⟨hSafe, nodup_ins _ hNdA _, hNdR, fun x hx => by rcases not_mem_ins hx with ⟨h1, h2⟩; simp [h1, (hSuppA x h2).1, (hSuppA x h2).2], fun r hr => by have hne : r ≠ rootId := fun h => hr (h ▸ hMemR); simp [hne, hSuppR r hr], hZB', fun r hr => by have hne : r ≠ rootId := fun h => hCSne (by subst h; simpa using hr); simp [hne] at hr ⊢; exact hZR r hr, hCap, ?_⟩
      have hd1 := hDrop challengeAmt; have hd2 := hDrop bondAmt; have hBA : bondAmt tb.totalAmount = tb.totalAmount + challengeAmt tb.totalAmount := rfl
      unfold totalCredit totalDebit activeChallengeSum at *; dsimp only [tb] at hd1 hd2 hC hD hBA ⊢; rw [hC, hD]; omega

/-- **Theorem 1 (Hop Bridge Escrow + Bonder Credit-Debit Solvency — Wrapper-Free 2-Way Composition)**. -/
theorem hop_bridge_solvency_inductive (init : HopWorld → Prop) (hInit : ∀ s, init s → HopGlobalInv s) :
    ∀ s, Reachable (compose2 init stepAccounting stepTransferRoot) s →
      isSafeErc20 s.token ∧ (∀ r, s.rootWithdrawn r ≤ s.rootTotal r) ∧
      s.escrowBal + totalDebit s ≥ totalCredit s + activeChallengeSum s challengeAmt + activeChallengeSum s bondAmt := by
  intro s hReach
  have h := compose2_inductive_invariant init HopGlobalInv stepAccounting stepTransferRoot hInit stepAccounting_preserves_inv stepTransferRoot_preserves_inv s hReach
  exact ⟨h.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

def specFotToken : TokenSpec := { tokenAddr := Evm.Vm.addr 0xF070, flags := { feeBps := 200 } }
def mkInitHop (tok : TokenSpec) : HopWorld :=
  { token := tok, timestamp := 14399, escrowBal := 0, isBonder := fun a => a == 1, credit := fun _ => 0, debit := fun _ => 0, trackedAccounts := [], slotBonded := fun _ _ => 0, spentTransfer := fun _ => false, bondedWithdrawal := fun _ _ => 0, rootTotal := fun _ => 0, rootWithdrawn := fun _ => 0, rootCommittedAt := fun _ => 0, bonds := fun _ => {}, trackedRoots := [] }

/-- **Theorem 2 (Counterexample — Off-by-One Time-Slot Unstake Seam, Challenge Expiry & FoT Shortfall)**:
    Bonder `1` stakes `1100` at `t = 14399` (slot `0`) & bonds root `7` (`1000`, `bondAmt = 1100`). At `t = 86400` (slot `6`),
    `_additionalDebit` (`L1_Bridge.sol:388-398`) drops to `0` while `100799 ≥ 86400` (`:318-319`), allowing full `unstake 1100`,
    then `challengeTransferBond` sets `debit 1 = 1100 > 0 = credit 1`; at `t = 100800` challenges revert; 2% FoT `stake 1000` leaves `980 < 1000`. -/
theorem counterexample_hop_timeslot_and_fot_seam :
    ∃ s1 s2 s3 s4 s5 sExp sFot,
      HopGlobalInv (mkInitHop specWeth) ∧ stepAccounting (mkInitHop specWeth) (.stake 1 1100) = .ok s1 ∧
      stepTransferRoot s1 (.bondTransferRoot 1 7 1000) = .ok s2 ∧ stepAccounting s2 (.advanceTime 72001) = .ok s3 ∧
      additionalDebit s3 1 = 0 ∧ stepAccounting s3 (.unstake 1 1100) = .ok s4 ∧
      stepTransferRoot s4 (.challengeTransferBond 2 7) = .ok s5 ∧ s5.credit 1 = 0 ∧ s5.debit 1 = 1100 ∧ s5.credit 1 < s5.debit 1 ∧
      stepAccounting s2 (.advanceTime 86401) = .ok sExp ∧
      stepTransferRoot sExp (.challengeTransferBond 2 7) = .error (.Revert "L1_BRG: TransferRoot cannot be challenged after challenge period") ∧
      classifyToken specFotToken = .tier1FeeOnTransfer ∧ stepAccounting (mkInitHop specFotToken) (.stake 1 1000) = .ok sFot ∧
      sFot.escrowBal = 980 ∧ sFot.credit 1 = 1000 ∧ sFot.escrowBal < sFot.credit 1 ∧
      stepAccounting sFot (.unstake 1 1000) = .error .InsufficientBalance := by
  let s0 := mkInitHop specWeth
  let s1 : HopWorld := { s0 with escrowBal := 1100, credit := fun x => if x == 1 then s0.credit x + 1100 else s0.credit x, trackedAccounts := [1] }
  let s2 : HopWorld := { s1 with slotBonded := fun sl b => if sl == 0 && b == 1 then s1.slotBonded sl b + 1100 else s1.slotBonded sl b, rootTotal := fun r => if r == 7 then 1000 else s1.rootTotal r, bonds := fun r => if r == 7 then { bonder := 1, createdAt := 14399, totalAmount := 1000 } else s1.bonds r, trackedRoots := [7] }
  let s3 : HopWorld := { s2 with timestamp := 86400 }; let s4 : HopWorld := { s3 with escrowBal := 0, credit := fun x => if x == 1 then s3.credit x - 1100 else s3.credit x }
  let s5 : HopWorld := { s4 with escrowBal := 100, debit := fun x => if x == 1 then s4.debit x + 1100 else s4.debit x, slotBonded := fun k b => if k == 0 && b == 1 then s4.slotBonded k b - 1100 else s4.slotBonded k b, bonds := fun r => if r == 7 then { bonder := 1, createdAt := 14399, totalAmount := 1000, challengeStartTime := 86400, challenger := 2 } else s4.bonds r }
  let sExp : HopWorld := { s2 with timestamp := 100800 }; let sFot : HopWorld := { mkInitHop specFotToken with escrowBal := 980, credit := fun x => if x == 1 then (mkInitHop specFotToken).credit x + 1000 else (mkInitHop specFotToken).credit x, trackedAccounts := [1] }
  refine ⟨s1, s2, s3, s4, s5, sExp, sFot,
    ⟨⟨rfl, rfl, rfl, rfl⟩, List.nodup_nil, List.nodup_nil, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ => Nat.le_refl 0, Nat.le_refl 0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, ?_, ?_⟩ <;>
    simp [s0, s1, s2, s3, s4, s5, sExp, sFot, mkInitHop, specWeth, specFotToken, stepAccounting, stepTransferRoot,
          deliveredAmount, additionalDebit, getTimeSlot, TIME_SLOT_SIZE, CHALLENGE_PERIOD, bondAmt, challengeAmt, CHALLENGE_AMOUNT_DIVISOR]
end Evm.Protocols.HopBridge
