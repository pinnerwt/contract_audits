/-
  Evm/Protocols/Prisma/Global.lean — Formal Model & Verification of Prisma Finance (`mkUSD` LST CDP)
  Verbatim Solidity `0.8.19` references (`/home/pgi/trading/audits/evm-next125/prisma/contracts/`):
    - `dependencies/DelegatedOps.sol:22-32`: `isApprovedDelegate`, `callerOrDelegated(_account)`, `setDelegateApproval`
    - `dependencies/PrismaBase.sol:10-18`: `DECIMAL_PRECISION = 1e18`, `CCR = 150%` (15000 bps), `PERCENT_DIVISOR = 200`
    - `core/BorrowerOperations.sol:176-244, 293-423`: `openTrove`, `adjustTrove`, `closeTrove` (`callerOrDelegated(account)`)
    - `core/TroveManager.sol:49, 646-735, 981-1083`: `MCR`, `redeemCollateral`, `openTrove`, `updateTroveFromAdjustment`, `closeTrove`
    - `core/LiquidationManager.sol:122-128`: `liquidate` (liquidates troves with `ICR < MCR`)
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.Prisma
open Evm.Vm Evm.Runtime

def BPS : Nat := 10000
def CCR_BPS : Nat := 15000 -- 150% (`PrismaBase.sol:13`)
def sumLedger (accs : List Address) (f : Address → Nat) : Nat :=
  match accs with | [] => 0 | a :: rest => f a + sumLedger rest f
theorem sumLedger_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) :
    sumLedger accs f = sumLedger accs g := by
  induction accs with | nil => rfl | cons a rest ih =>
    simp only [sumLedger]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
theorem sumLedger_upd_mem (accs : List Address) (hnd : accs.Nodup) (f : Address → Nat)
    (t : Address) (v : Nat) (hmem : t ∈ accs) :
    sumLedger accs (fun x => if x == t then v else f x) + f t = sumLedger accs f + v := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumLedger]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq
      rw [sumLedger_congr rest (fun x => if x == a then v else f x) f
        (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun (h : x = a) => hnm (h ▸ hx)); simp [hne])]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
theorem ledger_le_sum (accs : List Address) (f : Address → Nat) (a : Address) (hmem : a ∈ accs) :
    f a ≤ sumLedger accs f := by
  induction accs with | nil => cases hmem | cons x rest ih =>
    simp only [sumLedger]; cases hmem with | head => omega | tail _ hm => have := ih hm; omega

/-! ### Protocol State (`PrismaWorld`) & Raw Subsystems (Zero Wrapper Guards) -/
structure PrismaWorld where
  activeColl                 : Nat
  totalDebt                  : Nat
  troveColl                  : Address → Nat
  troveDebt                  : Address → Nat
  delegateApproved           : Address → Bool
  unvalidatedAccountCallback : Bool
  mcrBps                     : Nat
  collPrice                  : Nat
  trackedOwners              : List Address

def updOwner (s : PrismaWorld) (owner : Address) (newColl newDebt : Nat) : PrismaWorld :=
  { s with troveColl := fun x => if x == owner then newColl else s.troveColl x,
           troveDebt := fun x => if x == owner then newDebt else s.troveDebt x,
           trackedOwners := if owner ∈ s.trackedOwners then s.trackedOwners else owner :: s.trackedOwners }
inductive TroveAction where
  | openTrove (caller account : Address) (coll debt : Nat)
  | adjustTrove (caller account : Address) (collAdd collSub debtAdd debtSub : Nat)
  | closeTrove (caller account : Address)
  deriving DecidableEq, Repr
inductive DelegateLiqAction where
  | setDelegateApproval (owner : Address) (approved : Bool)
  | liquidate (borrower : Address)
  | redeemCollateral (borrower : Address) (debtRedeem collDrawn : Nat)
  | migrateTroveZapCallback (caller account : Address) (collWithdraw : Nat)
  deriving DecidableEq, Repr

/-- Raw BorrowerOperations + TroveManager trove lifecycle (`BorrowerOperations.sol:176-423`, `TroveManager.sol:981-1083`). -/
def stepTrove (s : PrismaWorld) (act : TroveAction) : RuntimeResult PrismaWorld := match act with
  | .openTrove caller account coll debt =>
      if !(caller == account || s.delegateApproved account) then .error (.Revert "Delegate not approved")
      else if s.troveDebt account != 0 || s.troveColl account != 0 then .error (.Revert "BorrowerOps: Trove is active")
      else if debt == 0 then .error (.Revert "BorrowerOps: Min net debt")
      else if coll * s.collPrice * BPS < debt * s.mcrBps then .error (.Revert "BorrowerOps: ICR < MCR")
      else if (s.activeColl + coll) * s.collPrice * BPS < (s.totalDebt + debt) * CCR_BPS then .error (.Revert "BorrowerOps: TCR < CCR")
      else let s1 := updOwner s account coll debt; .ok { s1 with activeColl := s.activeColl + coll, totalDebt := s.totalDebt + debt }
  | .adjustTrove caller account collAdd collSub debtAdd debtSub =>
      if !(caller == account || s.delegateApproved account) then .error (.Revert "Delegate not approved")
      else if s.troveDebt account == 0 then .error (.Revert "Trove closed or does not exist")
      else if collSub > s.troveColl account || debtSub ≥ s.troveDebt account then .error (.Revert "BorrowerOps: Underflow")
      else
        let newColl := s.troveColl account + collAdd - collSub; let newDebt := s.troveDebt account + debtAdd - debtSub
        if newColl * s.collPrice * BPS < newDebt * s.mcrBps then .error (.Revert "BorrowerOps: ICR < MCR")
        else let s1 := updOwner s account newColl newDebt
             .ok { s1 with activeColl := s.activeColl + collAdd - collSub, totalDebt := s.totalDebt + debtAdd - debtSub }
  | .closeTrove caller account =>
      if !(caller == account || s.delegateApproved account) then .error (.Revert "Delegate not approved")
      else if s.troveDebt account == 0 then .error (.Revert "Trove closed or does not exist")
      else let c := s.troveColl account; let d := s.troveDebt account
           let s1 := updOwner s account 0 0; .ok { s1 with activeColl := s.activeColl - c, totalDebt := s.totalDebt - d }

/-- Raw DelegatedOps + LiquidationManager + Redemption + MigrateTroveZap callback (`DelegatedOps.sol:29-32`,
    `LiquidationManager.sol:122-128`, `TroveManager.sol:646-735`). -/
def stepDelegateLiq (s : PrismaWorld) (act : DelegateLiqAction) : RuntimeResult PrismaWorld := match act with
  | .setDelegateApproval owner approved =>
      .ok { s with delegateApproved := fun x => if x == owner then approved else s.delegateApproved x }
  | .liquidate borrower =>
      if s.troveDebt borrower == 0 then .error (.Revert "TroveManager: Trove does not exist or is closed")
      else if s.troveColl borrower * s.collPrice * BPS ≥ s.troveDebt borrower * s.mcrBps then .error (.Revert "LiquidationManager: ICR >= MCR")
      else let c := s.troveColl borrower; let d := s.troveDebt borrower
           let s1 := updOwner s borrower 0 0; .ok { s1 with activeColl := s.activeColl - c, totalDebt := s.totalDebt - d }
  | .redeemCollateral borrower debtRedeem collDrawn =>
      if s.totalDebt == 0 || s.activeColl * s.collPrice * BPS < s.totalDebt * s.mcrBps then .error (.Revert "Cannot redeem when TCR < MCR")
      else if debtRedeem == 0 || debtRedeem > s.troveDebt borrower || collDrawn > s.troveColl borrower then .error (.Revert "Redeem: Invalid amount")
      else let s1 := updOwner s borrower (s.troveColl borrower - collDrawn) (s.troveDebt borrower - debtRedeem)
           .ok { s1 with activeColl := s.activeColl - collDrawn, totalDebt := s.totalDebt - debtRedeem }
  | .migrateTroveZapCallback caller account collWithdraw =>
      if !s.delegateApproved account then .error (.Revert "Delegate not approved")
      else if !s.unvalidatedAccountCallback && caller != account then .error (.Revert "Zap: caller != account")
      else if collWithdraw == 0 || collWithdraw > s.troveColl account then .error (.Revert "Zap: invalid collWithdraw")
      else if (s.troveColl account - collWithdraw) * s.collPrice * BPS < s.troveDebt account * s.mcrBps then .error (.Revert "BorrowerOps: ICR < MCR")
      else let s1 := updOwner s account (s.troveColl account - collWithdraw) (s.troveDebt account)
           .ok { s1 with activeColl := s.activeColl - collWithdraw, totalDebt := s.totalDebt }

/-! ### Global Invariant & Inductive Solvency/Conservation Proof -/
def initPrisma (s : PrismaWorld) : Prop :=
  s.activeColl = 0 ∧ s.totalDebt = 0 ∧ s.trackedOwners = [] ∧ (∀ a, s.troveColl a = 0) ∧ (∀ a, s.troveDebt a = 0) ∧ s.mcrBps ≥ BPS

def GlobalInv (s : PrismaWorld) : Prop :=
  s.trackedOwners.Nodup ∧ (∀ a, a ∉ s.trackedOwners → s.troveColl a = 0 ∧ s.troveDebt a = 0) ∧
  s.activeColl = sumLedger s.trackedOwners s.troveColl ∧ s.totalDebt = sumLedger s.trackedOwners s.troveDebt ∧ s.mcrBps ≥ BPS

theorem updOwner_props (s : PrismaWorld) (owner : Address) (newColl newDebt : Nat)
    (hnd : s.trackedOwners.Nodup) (hsupp : ∀ a, a ∉ s.trackedOwners → s.troveColl a = 0 ∧ s.troveDebt a = 0) :
    (updOwner s owner newColl newDebt).trackedOwners.Nodup ∧
    (∀ a, a ∉ (updOwner s owner newColl newDebt).trackedOwners →
      (updOwner s owner newColl newDebt).troveColl a = 0 ∧ (updOwner s owner newColl newDebt).troveDebt a = 0) ∧
    sumLedger (updOwner s owner newColl newDebt).trackedOwners (updOwner s owner newColl newDebt).troveColl + s.troveColl owner =
      sumLedger s.trackedOwners s.troveColl + newColl ∧
    sumLedger (updOwner s owner newColl newDebt).trackedOwners (updOwner s owner newColl newDebt).troveDebt + s.troveDebt owner =
      sumLedger s.trackedOwners s.troveDebt + newDebt := by
  unfold updOwner; by_cases hmem : owner ∈ s.trackedOwners
  · simp only [hmem, ↓reduceIte]
    refine ⟨hnd, fun a ha => by
      have hne : (a == owner) = false := beq_false_of_ne (fun (h : a = owner) => ha (h ▸ hmem)); simp [hne, hsupp a ha],
      sumLedger_upd_mem s.trackedOwners hnd s.troveColl owner newColl hmem,
      sumLedger_upd_mem s.trackedOwners hnd s.troveDebt owner newDebt hmem⟩
  · simp only [hmem, ↓reduceIte]; have h0 := hsupp owner hmem
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => by
      have hne : (a == owner) = false := beq_false_of_ne (fun (h : a = owner) => ha (h ▸ List.Mem.head _))
      simp [hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))], ?_, ?_⟩
    · simp only [sumLedger, beq_self_eq_true, ↓reduceIte, h0.1]
      rw [sumLedger_congr s.trackedOwners _ s.troveColl (fun x hx => by
        have hne : (x == owner) = false := beq_false_of_ne (fun (h : x = owner) => hmem (h ▸ hx)); simp [hne])]; omega
    · simp only [sumLedger, beq_self_eq_true, ↓reduceIte, h0.2]
      rw [sumLedger_congr s.trackedOwners _ s.troveDebt (fun x hx => by
        have hne : (x == owner) = false := beq_false_of_ne (fun (h : x = owner) => hmem (h ▸ hx)); simp [hne])]; omega

theorem owner_le_totals (s : PrismaWorld) (hInv : GlobalInv s) (a : Address) :
    s.troveColl a ≤ s.activeColl ∧ s.troveDebt a ≤ s.totalDebt := by
  rcases hInv with ⟨_, hsupp, hC, hD, _⟩; by_cases hmem : a ∈ s.trackedOwners
  · exact ⟨hC ▸ ledger_le_sum s.trackedOwners s.troveColl a hmem, hD ▸ ledger_le_sum s.trackedOwners s.troveDebt a hmem⟩
  · have h0 := hsupp a hmem; omega

theorem stepTrove_preserves_inv (s : PrismaWorld) (act : TroveAction) (s' : PrismaWorld)
    (hInv : GlobalInv s) (hst : stepTrove s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hC, hD, hmcr⟩
  cases act with
  | openTrove caller account coll debt =>
    unfold stepTrove at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨h0, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'
    have ⟨hd0, hc0⟩ : s.troveDebt account = 0 ∧ s.troveColl account = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h0; exact h0
    rcases updOwner_props s account coll debt hnd hsupp with ⟨hnd1, hsupp1, hsumC, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hmcr⟩
  | adjustTrove caller account collAdd collSub debtAdd debtSub =>
    unfold stepTrove at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨hub, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have ⟨hcLe, hdLe⟩ := owner_le_totals s ⟨hnd, hsupp, hC, hD, hmcr⟩ account
    have hbounds : collSub ≤ s.troveColl account ∧ debtSub < s.troveDebt account := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hub; omega
    rcases updOwner_props s account (s.troveColl account + collAdd - collSub) (s.troveDebt account + debtAdd - debtSub) hnd hsupp
      with ⟨hnd1, hsupp1, hsumC, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hmcr⟩
  | closeTrove caller account =>
    unfold stepTrove at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have ⟨hcLe, hdLe⟩ := owner_le_totals s ⟨hnd, hsupp, hC, hD, hmcr⟩ account
    rcases updOwner_props s account 0 0 hnd hsupp with ⟨hnd1, hsupp1, hsumC, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hmcr⟩

theorem stepDelegateLiq_preserves_inv (s : PrismaWorld) (act : DelegateLiqAction) (s' : PrismaWorld)
    (hInv : GlobalInv s) (hst : stepDelegateLiq s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hC, hD, hmcr⟩
  cases act with
  | setDelegateApproval owner approved => unfold stepDelegateLiq at hst; injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hC, hD, hmcr⟩
  | liquidate borrower =>
    unfold stepDelegateLiq at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have ⟨hcLe, hdLe⟩ := owner_le_totals s ⟨hnd, hsupp, hC, hD, hmcr⟩ borrower
    rcases updOwner_props s borrower 0 0 hnd hsupp with ⟨hnd1, hsupp1, hsumC, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hmcr⟩
  | redeemCollateral borrower debtRedeem collDrawn =>
    unfold stepDelegateLiq at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hbd, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have ⟨hcLe, hdLe⟩ := owner_le_totals s ⟨hnd, hsupp, hC, hD, hmcr⟩ borrower
    have hle : debtRedeem ≤ s.troveDebt borrower ∧ collDrawn ≤ s.troveColl borrower := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbd; omega
    rcases updOwner_props s borrower (s.troveColl borrower - collDrawn) (s.troveDebt borrower - debtRedeem) hnd hsupp
      with ⟨hnd1, hsupp1, hsumC, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hmcr⟩
  | migrateTroveZapCallback caller account collWithdraw =>
    unfold stepDelegateLiq at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨hbd, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have ⟨hcLe, _⟩ := owner_le_totals s ⟨hnd, hsupp, hC, hD, hmcr⟩ account
    have hle : collWithdraw ≤ s.troveColl account := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbd; omega
    rcases updOwner_props s account (s.troveColl account - collWithdraw) (s.troveDebt account) hnd hsupp
      with ⟨hnd1, hsupp1, hsumC, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hmcr⟩

def prismaSystem : EvmSystem PrismaWorld (Action2 TroveAction DelegateLiqAction) :=
  compose2 initPrisma stepTrove stepDelegateLiq

/-- **Theorem (a) — CDP Collateral & Debt Conservation (`compose2_inductive_invariant`)**. -/
theorem prisma_solvency_inductive : ∀ s, Reachable prismaSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initPrisma GlobalInv stepTrove stepDelegateLiq
  · intro s ⟨hC, hD, hO, htc, htd, hmcr⟩
    exact ⟨by rw [hO]; exact List.nodup_nil, fun a _ => ⟨htc a, htd a⟩, by rw [hC, hO]; rfl, by rw [hD, hO]; rfl, hmcr⟩
  · exact stepTrove_preserves_inv
  · exact stepDelegateLiq_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Historical Prisma `MigrateTroveZap` Seam) -/
def sampleInit : PrismaWorld :=
  { activeColl := 0, totalDebt := 0, troveColl := fun _ => 0, troveDebt := fun _ => 0,
    delegateApproved := fun _ => false, unvalidatedAccountCallback := true,
    mcrBps := 11000, collPrice := 2, trackedOwners := [] }
theorem sampleInit_valid : initPrisma sampleInit := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, by decide⟩

/-- **Theorem (b) — Unrestricted `delegateApproval` + Unvalidated `MigrateTroveZap` Callback Hijack Seam**:
    When `victim` approves `MigrateTroveZap` (`DelegatedOps.sol:29-32`) and the flashloan callback
    omits `account == msg.sender` validation (`unvalidatedAccountCallback = true`), an arbitrary
    `attacker ≠ victim` extracts `400` units of `victim`'s collateral while preserving `GlobalInv`. -/
theorem counterexample_prisma_delegate_approval_hijack_seam :
    ∃ s2 s3 victim attacker,
      attacker ≠ victim ∧ Reachable prismaSystem s2 ∧ Reachable prismaSystem s3 ∧
      s2.troveColl victim = 1000 ∧ s3.troveColl victim = 600 ∧ s3.troveDebt victim = 1000 ∧ GlobalInv s3 := by
  let victim := addr 1; let attacker := addr 99
  let s1 := { updOwner sampleInit victim 1000 1000 with activeColl := 1000, totalDebt := 1000 }
  have h1 : prismaSystem.step sampleInit (.a (.openTrove victim victim 1000 1000)) = .ok s1 := by
    simp [prismaSystem, compose2, stepTrove, sampleInit, s1, BPS, CCR_BPS]
  let s2 := { s1 with delegateApproved := fun x => if x == victim then true else s1.delegateApproved x }
  have h2 : prismaSystem.step s1 (.b (.setDelegateApproval victim true)) = .ok s2 := by
    simp [prismaSystem, compose2, stepDelegateLiq, s1, s2]
  let s3 := { updOwner s2 victim 600 1000 with activeColl := 600, totalDebt := 1000 }
  have h3 : prismaSystem.step s2 (.b (.migrateTroveZapCallback attacker victim 400)) = .ok s3 := by
    simp [prismaSystem, compose2, stepDelegateLiq, s2, s1, s3, updOwner, sampleInit, BPS]
  have hr2 : Reachable prismaSystem s2 := Reachable.step (Reachable.step (Reachable.init sampleInit_valid) h1) h2
  have hr3 : Reachable prismaSystem s3 := Reachable.step hr2 h3
  refine ⟨s2, s3, victim, attacker, by decide, hr2, hr3, by simp [s2, s1, updOwner], by simp [s3, updOwner],
    by simp [s3, updOwner], prisma_solvency_inductive s3 hr3⟩

end Evm.Protocols.Prisma
