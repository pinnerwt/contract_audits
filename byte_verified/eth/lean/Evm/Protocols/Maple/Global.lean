/-
  Evm/Protocols/Maple/Global.lean — Formal Model & Verification of Maple Finance
  Verbatim Solidity refs (`/home/pgi/trading/audits/evm-next20/maple/`):
    - `PoolHealthChecker.sol`: L27-41 (`totalAssets >= balanceOf(pool)`), L105-128 (share conservation), L165-191 (`convertToExitShares`), L198-200 (`_toAssets`)
    - `PoolManagerHealthChecker.sol`: L23-50 (`totalAssets == cash + strategies`), L53-65 (`unrealizedLosses <= totalAssets`)
    - `WithdrawalManagerHealthChecker.sol`: L30-78, L232-295 (escrow share conservation); `OpenTermLoanManagerHealthChecker.sol`: L98-115, L142-154
    - `ProtocolActions.sol`: L379 (`requestRedeem`), L516 (`impairLoan`), L539 (`processRedemptions`), L621 (`triggerDefault`); `PartialImpairment.t.sol`: L91-95
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Ecosystem.FirstPrinciples
namespace Evm.Protocols.Maple
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
/-! ### Finite-Support Multi-Account Ledger Helpers -/
def sumMap (accs : List Address) (f : Address → Nat) : Nat := match accs with | [] => 0 | a :: r => f a + sumMap r f
theorem sumMap_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) : sumMap accs f = sumMap accs g := by
  induction accs with | nil => rfl | cons a r ih => simp only [sumMap]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
theorem sumMap_upd_mem (accs : List Address) (hnd : accs.Nodup) (f : Address → Nat) (t : Address) (v : Nat) (hmem : t ∈ accs) :
    sumMap accs (fun x => if x == t then v else f x) + f t = sumMap accs f + v := by
  induction accs with
  | nil => cases hmem
  | cons a r ih =>
    simp only [sumMap]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq; rw [sumMap_congr r _ f (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun (h : x = a) => hnm (h ▸ hx)); simp [hne])]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ r := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
theorem val_le_sumMap (accs : List Address) (f : Address → Nat) (hsupp : ∀ a, a ∉ accs → f a = 0) (u : Address) : f u ≤ sumMap accs f := by
  by_cases hm : u ∈ accs
  · clear hsupp; induction accs with | nil => cases hm | cons a r ih => simp only [sumMap]; cases hm with | head => omega | tail _ h => have := ih h; omega
  · rw [hsupp u hm]; omega

/-! ### Protocol State (`MapleWorld`), Views & Raw Subsystems (Zero Wrapper Guards) -/
structure MapleWorld where
  totalAssets        : Nat           -- `PoolManagerHealthChecker.sol:23`
  unrealizedLosses   : Nat           -- `PoolManagerHealthChecker.sol:53`
  totalShares        : Nat           -- `PoolHealthChecker.sol:105`
  actualLiquidBal    : Nat           -- `PoolHealthChecker.sol:34`
  principalOut       : Nat           -- `OpenTermLoanManagerHealthChecker.sol:98`
  queuedRedeemShares : Nat           -- `WithdrawalManagerHealthChecker.sol:54`
  asset              : TokenSpec     -- Underlying ERC-20 (`USDC`, `USDT`, etc.)
  shares             : Address → Nat -- Lender pool share balances
  escrowedShares     : Address → Nat -- Shares escrowed in `WithdrawalManagerQueue`
  poolDelegate       : Address       -- Authorized pool delegate
  trackedAccounts    : List Address
def convertToShares (s : MapleWorld) (assets : Nat) : Nat := -- `PoolHealthChecker.sol:89-102`
  if s.totalShares == 0 || s.totalAssets == 0 then assets else (assets * s.totalShares) / s.totalAssets
def convertToAssets (s : MapleWorld) (shareAmt : Nat) : Nat := -- `PoolHealthChecker.sol:198-200`
  if s.totalShares == 0 then shareAmt else (shareAmt * s.totalAssets) / s.totalShares
def convertToExitAssets (s : MapleWorld) (shareAmt : Nat) : Nat := -- `PartialImpairment.t.sol:91-92`
  let netAssets := s.totalAssets - s.unrealizedLosses
  if s.totalShares == 0 then shareAmt else (shareAmt * netAssets) / s.totalShares
def creditShares (s : MapleWorld) (to : Address) (amt : Nat) : MapleWorld :=
  { s with shares := fun x => if x == to then s.shares x + amt else s.shares x,
           trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }
def debitShares (s : MapleWorld) (fromAddr : Address) (amt : Nat) : MapleWorld :=
  { s with shares := fun x => if x == fromAddr then s.shares x - amt else s.shares x }
inductive LenderAction where
  | deposit (caller receiver : Address) (assets : Nat) | redeem (caller receiver : Address) (shareAmt : Nat)
  | requestRedeem (caller : Address) (shareAmt : Nat) | transfer (sender to : Address) (amount : Nat)
  deriving DecidableEq, Repr
inductive LoanAction where
  | fundLoan (caller : Address) (principal : Nat) | repayLoan (principalPaid interestPaid : Nat)
  | impairLoan (caller : Address) (lossAmt : Nat) | triggerDefault (caller : Address) (lossAmt : Nat)
  | processRedemptions (caller owner : Address) (shareAmt : Nat)
  deriving DecidableEq, Repr
def stepLender (s : MapleWorld) (act : LenderAction) : RuntimeResult MapleWorld := match act with
  | .deposit _caller receiver assets =>
      if assets == 0 then .error (.Revert "P:D:ZERO_ASSETS")
      else let delivered := deliveredAmount s.asset assets; let sh := convertToShares s delivered
           if delivered == 0 || sh == 0 then .error (.Revert "P:D:ZERO_SHARES")
           else let s1 := creditShares s receiver sh
                .ok { s1 with actualLiquidBal := s.actualLiquidBal + delivered, totalAssets := s.totalAssets + delivered, totalShares := s.totalShares + sh }
  | .redeem caller _receiver shareAmt =>
      if shareAmt == 0 then .error (.Revert "P:R:ZERO_SHARES")
      else if shareAmt > s.shares caller then .error .InsufficientBalance
      else if s.totalAssets ≤ s.unrealizedLosses then .error (.Revert "P:R:IMPAIRED")
      else let exitAssets := convertToExitAssets s shareAmt
           if exitAssets == 0 then .error (.Revert "P:R:ZERO_ASSETS")
           else if exitAssets > s.actualLiquidBal then .error (.Revert "P:R:INSUFFICIENT_LIQUIDITY")
           else let s1 := debitShares s caller shareAmt
                .ok { s1 with actualLiquidBal := s.actualLiquidBal - exitAssets, totalAssets := s.totalAssets - exitAssets, totalShares := s.totalShares - shareAmt }
  | .requestRedeem caller shareAmt =>
      if shareAmt == 0 then .error (.Revert "P:RR:ZERO_SHARES")
      else if shareAmt > s.shares caller then .error .InsufficientBalance
      else let s1 := debitShares s caller shareAmt
           .ok { s1 with escrowedShares := fun x => if x == caller then s.escrowedShares x + shareAmt else s.escrowedShares x, queuedRedeemShares := s.queuedRedeemShares + shareAmt }
  | .transfer sender to amount =>
      if amount > s.shares sender then .error .InsufficientBalance
      else if sender == to then .ok s else .ok (creditShares (debitShares s sender amount) to amount)
def stepLoanLifecycle (s : MapleWorld) (act : LoanAction) : RuntimeResult MapleWorld := match act with
  | .fundLoan caller principal =>
      if caller != s.poolDelegate then .error .Unauthorized
      else if principal == 0 then .error (.Revert "PM:FL:ZERO_PRINCIPAL")
      else if principal > s.actualLiquidBal then .error (.Revert "PM:FL:INSUFFICIENT_LIQUIDITY")
      else .ok { s with actualLiquidBal := s.actualLiquidBal - principal, principalOut := s.principalOut + principal }
  | .repayLoan principalPaid interestPaid =>
      if s.unrealizedLosses + principalPaid > s.principalOut then .error (.Revert "OTLM:RL:EXCEEDS_UNIMPAIRED")
      else let delivered := deliveredAmount s.asset (principalPaid + interestPaid)
           if delivered < principalPaid then .error (.Revert "OTLM:RL:SHORT_REPAY")
           else .ok { s with actualLiquidBal := s.actualLiquidBal + delivered, principalOut := s.principalOut - principalPaid, totalAssets := s.totalAssets + (delivered - principalPaid) }
  | .impairLoan caller lossAmt =>
      if caller != s.poolDelegate then .error .Unauthorized
      else if lossAmt == 0 then .error (.Revert "OTLM:IL:ZERO_LOSS")
      else if s.unrealizedLosses + lossAmt > s.principalOut || s.unrealizedLosses + lossAmt > s.totalAssets then .error (.Revert "OTLM:IL:LOSS_EXCEEDS_EXPOSURE")
      else .ok { s with unrealizedLosses := s.unrealizedLosses + lossAmt }
  | .triggerDefault caller lossAmt =>
      if caller != s.poolDelegate then .error .Unauthorized
      else if lossAmt == 0 then .error (.Revert "PM:TD:ZERO_LOSS")
      else if lossAmt > s.unrealizedLosses || lossAmt > s.principalOut || lossAmt > s.totalAssets then .error (.Revert "PM:TD:INVALID_LOSS")
      else .ok { s with principalOut := s.principalOut - lossAmt, totalAssets := s.totalAssets - lossAmt, unrealizedLosses := s.unrealizedLosses - lossAmt }
  | .processRedemptions caller owner shareAmt =>
      if caller != s.poolDelegate then .error .Unauthorized
      else if shareAmt == 0 then .error (.Revert "WM:PR:ZERO_SHARES")
      else if shareAmt > s.escrowedShares owner || shareAmt > s.queuedRedeemShares then .error .InsufficientBalance
      else if s.totalAssets ≤ s.unrealizedLosses then .error (.Revert "WM:PR:IMPAIRED")
      else let exitAssets := convertToExitAssets s shareAmt
           if exitAssets == 0 then .error (.Revert "WM:PR:ZERO_ASSETS")
           else if exitAssets > s.actualLiquidBal then .error (.Revert "WM:PR:INSUFFICIENT_LIQUIDITY")
           else .ok { s with actualLiquidBal := s.actualLiquidBal - exitAssets, totalAssets := s.totalAssets - exitAssets, totalShares := s.totalShares - shareAmt,
                             queuedRedeemShares := s.queuedRedeemShares - shareAmt, escrowedShares := fun x => if x == owner then s.escrowedShares x - shareAmt else s.escrowedShares x }

/-! ### Global Invariant & Inductive Pool Accounting Conservation Proof -/
def initMaple (s : MapleWorld) : Prop :=
  s.totalAssets = 0 ∧ s.unrealizedLosses = 0 ∧ s.totalShares = 0 ∧ s.actualLiquidBal = 0 ∧
  s.principalOut = 0 ∧ s.queuedRedeemShares = 0 ∧ s.trackedAccounts = [] ∧ (∀ a, s.shares a = 0 ∧ s.escrowedShares a = 0)
def GlobalInv (s : MapleWorld) : Prop :=
  s.actualLiquidBal + s.principalOut ≥ s.totalAssets - s.unrealizedLosses ∧
  s.actualLiquidBal + s.principalOut ≥ s.totalAssets ∧
  s.unrealizedLosses ≤ s.principalOut ∧ s.unrealizedLosses ≤ s.totalAssets ∧
  s.trackedAccounts.Nodup ∧ (∀ a, a ∉ s.trackedAccounts → s.shares a = 0 ∧ s.escrowedShares a = 0) ∧
  s.queuedRedeemShares = sumMap s.trackedAccounts s.escrowedShares ∧
  s.totalShares = sumMap s.trackedAccounts s.shares + s.queuedRedeemShares
theorem mkInv {s : MapleWorld} (hsol : s.actualLiquidBal + s.principalOut ≥ s.totalAssets) (hup : s.unrealizedLosses ≤ s.principalOut)
    (hut : s.unrealizedLosses ≤ s.totalAssets) (hnd : s.trackedAccounts.Nodup)
    (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0 ∧ s.escrowedShares a = 0)
    (hq : s.queuedRedeemShares = sumMap s.trackedAccounts s.escrowedShares)
    (ht : s.totalShares = sumMap s.trackedAccounts s.shares + s.queuedRedeemShares) : GlobalInv s :=
  ⟨by omega, hsol, hup, hut, hnd, hsupp, hq, ht⟩
theorem convertToExitAssets_le_net (s : MapleWorld) (sh : Nat) (hpos : s.totalShares > 0) (hle : sh ≤ s.totalShares) :
    convertToExitAssets s sh ≤ s.totalAssets - s.unrealizedLosses := by
  unfold convertToExitAssets; dsimp only; rw [beq_false_of_ne (Nat.ne_of_gt hpos)]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h2 := Nat.div_le_div_right (c := s.totalShares) (Nat.mul_le_mul_right (s.totalAssets - s.unrealizedLosses) hle); rwa [Nat.mul_div_right _ hpos] at h2
theorem creditShares_props (s : MapleWorld) (to : Address) (amt : Nat) (hnd : s.trackedAccounts.Nodup)
    (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0 ∧ s.escrowedShares a = 0) :
    (creditShares s to amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (creditShares s to amt).trackedAccounts → (creditShares s to amt).shares a = 0 ∧ (creditShares s to amt).escrowedShares a = 0) ∧
    sumMap (creditShares s to amt).trackedAccounts (creditShares s to amt).shares = sumMap s.trackedAccounts s.shares + amt ∧
    sumMap (creditShares s to amt).trackedAccounts (creditShares s to amt).escrowedShares = sumMap s.trackedAccounts s.escrowedShares := by
  unfold creditShares; by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]; have hupd := sumMap_upd_mem s.trackedAccounts hnd s.shares to (s.shares to + amt) hmem
    refine ⟨hnd, fun a ha => ⟨by have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ hmem)); simp [hne, (hsupp a ha).1], (hsupp a ha).2⟩, ?_, trivial⟩
    rw [sumMap_congr s.trackedAccounts _ (fun x => if x == to then s.shares to + amt else s.shares x) (fun x _ => by by_cases h : x = to <;> simp [h])]; omega
  · simp only [hmem, ↓reduceIte]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => ⟨by have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ List.Mem.head _)); simp [hne, (hsupp a (fun hm => ha (List.Mem.tail _ hm))).1], (hsupp a (fun hm => ha (List.Mem.tail _ hm))).2⟩, ?_, ?_⟩
    · simp only [sumMap, beq_self_eq_true, ↓reduceIte, (hsupp to hmem).1]
      rw [sumMap_congr s.trackedAccounts _ s.shares (fun x hx => by have hne : (x == to) = false := beq_false_of_ne (fun (h : x = to) => hmem (h ▸ hx)); simp [hne])]; omega
    · simp only [sumMap, (hsupp to hmem).2, Nat.zero_add]
theorem debitShares_props (s : MapleWorld) (fromAddr : Address) (amt : Nat) (hnd : s.trackedAccounts.Nodup)
    (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0 ∧ s.escrowedShares a = 0) (hle : amt ≤ s.shares fromAddr) :
    (debitShares s fromAddr amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (debitShares s fromAddr amt).trackedAccounts → (debitShares s fromAddr amt).shares a = 0 ∧ (debitShares s fromAddr amt).escrowedShares a = 0) ∧
    sumMap (debitShares s fromAddr amt).trackedAccounts (debitShares s fromAddr amt).shares + amt = sumMap s.trackedAccounts s.shares := by
  unfold debitShares; refine ⟨hnd, fun a ha => ⟨by have h0 := (hsupp a ha).1; dsimp only; split <;> omega, (hsupp a ha).2⟩, ?_⟩
  by_cases hmem : fromAddr ∈ s.trackedAccounts
  · have hupd := sumMap_upd_mem s.trackedAccounts hnd s.shares fromAddr (s.shares fromAddr - amt) hmem
    dsimp only; rw [sumMap_congr s.trackedAccounts _ (fun x => if x == fromAddr then s.shares fromAddr - amt else s.shares x) (fun x _ => by by_cases h : x = fromAddr <;> simp [h])]; omega
  · have h0 := (hsupp fromAddr hmem).1; have hamt0 : amt = 0 := by omega
    subst hamt0; dsimp only; rw [sumMap_congr s.trackedAccounts _ s.shares (fun x _ => by by_cases h : x = fromAddr <;> simp [h])]; omega
theorem stepLender_preserves_inv (s : MapleWorld) (act : LenderAction) (s' : MapleWorld) (hInv : GlobalInv s) (hst : stepLender s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨_, hsol, hup, hut, hnd, hsupp, hq, ht⟩
  cases act with
  | deposit caller receiver assets =>
    unfold stepLender at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases creditShares_props s receiver (convertToShares s (deliveredAmount s.asset assets)) hnd hsupp with ⟨hnd', hsupp', hsum', hesc'⟩
    exact mkInv (by dsimp [creditShares]; omega) (by dsimp [creditShares]; omega) (by dsimp [creditShares]; omega) hnd' hsupp'
      (by dsimp [creditShares] at hesc' ⊢; omega) (by dsimp [creditShares] at hsum' ⊢; omega)
  | redeem caller receiver shareAmt =>
    unfold stepLender at hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; have ⟨himp, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hliq, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hle : shareAmt ≤ s.shares caller := by omega
    have hshLe : s.shares caller ≤ sumMap s.trackedAccounts s.shares := val_le_sumMap _ _ (fun a ha => (hsupp a ha).1) caller
    have hnz' : shareAmt ≠ 0 := fun h => by simp [h] at hnz
    have hex := convertToExitAssets_le_net s shareAmt (by omega) (by omega)
    rcases debitShares_props s caller shareAmt hnd hsupp hle with ⟨hnd', hsupp', hsum'⟩
    exact mkInv (by dsimp [debitShares]; omega) (by dsimp [debitShares]; omega) (by dsimp [debitShares]; omega) hnd' hsupp' (by dsimp [debitShares]; exact hq) (by dsimp [debitShares] at hsum' ⊢; omega)
  | requestRedeem caller shareAmt =>
    unfold stepLender at hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hle : shareAmt ≤ s.shares caller := by omega
    have hnz' : shareAmt ≠ 0 := fun h => by simp [h] at hnz
    have hmem : caller ∈ s.trackedAccounts := Decidable.byContradiction fun hnm => by have := (hsupp caller hnm).1; omega
    rcases debitShares_props s caller shareAmt hnd hsupp hle with ⟨hnd', hsupp', hsum'⟩
    have hesc := sumMap_upd_mem s.trackedAccounts hnd s.escrowedShares caller (s.escrowedShares caller + shareAmt) hmem
    have hesc' : sumMap s.trackedAccounts (fun x => if x == caller then s.escrowedShares x + shareAmt else s.escrowedShares x) = sumMap s.trackedAccounts s.escrowedShares + shareAmt := by
      rw [sumMap_congr s.trackedAccounts _ (fun x => if x == caller then s.escrowedShares caller + shareAmt else s.escrowedShares x) (fun x _ => by by_cases h : x = caller <;> simp [h])]; omega
    exact mkInv (by dsimp [debitShares]; omega) (by dsimp [debitShares]; omega) (by dsimp [debitShares]; omega) hnd'
      (fun a ha => ⟨(hsupp' a ha).1, by have hne : (a == caller) = false := beq_false_of_ne (fun (h : a = caller) => ha (h ▸ hmem)); simp [hne, (hsupp a ha).2]⟩)
      (by dsimp [debitShares]; omega) (by dsimp [debitShares] at hsum' ⊢; omega)
  | transfer sender to amount =>
    unfold stepLender at hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    by_cases hsame : (sender == to) = true
    · simp [hsame] at hst; subst hst; exact mkInv hsol hup hut hnd hsupp hq ht
    · simp [hsame] at hst; subst hst
      rcases debitShares_props s sender amount hnd hsupp (by omega) with ⟨hnd1, hsupp1, hsum1⟩
      rcases creditShares_props (debitShares s sender amount) to amount hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2, hesc2⟩
      exact mkInv (by dsimp [creditShares, debitShares]; omega) (by dsimp [creditShares, debitShares]; omega) (by dsimp [creditShares, debitShares]; omega) hnd2 hsupp2
        (by dsimp [debitShares] at hesc2 ⊢; exact hq.trans hesc2.symm) (by change s.totalShares = _ + s.queuedRedeemShares; omega)
theorem stepLoanLifecycle_preserves_inv (s : MapleWorld) (act : LoanAction) (s' : MapleWorld) (hInv : GlobalInv s) (hst : stepLoanLifecycle s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨_, hsol, hup, hut, hnd, hsupp, hq, ht⟩
  cases act with
  | fundLoan caller principal =>
    unfold stepLoanLifecycle at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact mkInv (by dsimp; omega) (by dsimp; omega) hut hnd hsupp hq ht
  | repayLoan principalPaid interestPaid =>
    unfold stepLoanLifecycle at hst; have ⟨hup', hst⟩ := ite_err_eq_ok hst; have ⟨hsh, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact mkInv (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hnd hsupp hq ht
  | impairLoan caller lossAmt =>
    unfold stepLoanLifecycle at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hbd, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbd; exact mkInv hsol (by dsimp; omega) (by dsimp; omega) hnd hsupp hq ht
  | triggerDefault caller lossAmt =>
    unfold stepLoanLifecycle at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hbd, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbd; exact mkInv (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hnd hsupp hq ht
  | processRedemptions caller owner shareAmt =>
    unfold stepLoanLifecycle at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hle, hst⟩ := ite_err_eq_ok hst
    have ⟨himp, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hliq, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hle
    have hnz' : shareAmt ≠ 0 := fun h => by simp [h] at hnz
    have hmem : owner ∈ s.trackedAccounts := Decidable.byContradiction fun hnm => by have := (hsupp owner hnm).2; omega
    have hex := convertToExitAssets_le_net s shareAmt (by omega) (by omega)
    have hesc := sumMap_upd_mem s.trackedAccounts hnd s.escrowedShares owner (s.escrowedShares owner - shareAmt) hmem
    have hesc' : sumMap s.trackedAccounts (fun x => if x == owner then s.escrowedShares x - shareAmt else s.escrowedShares x) + shareAmt = sumMap s.trackedAccounts s.escrowedShares := by
      rw [sumMap_congr s.trackedAccounts _ (fun x => if x == owner then s.escrowedShares owner - shareAmt else s.escrowedShares x) (fun x _ => by by_cases h : x = owner <;> simp [h])]; omega
    exact mkInv (by dsimp; omega) hup (by dsimp; omega) hnd
      (fun a ha => ⟨(hsupp a ha).1, by have hne : (a == owner) = false := beq_false_of_ne (fun (h : a = owner) => ha (h ▸ hmem)); simp [hne, (hsupp a ha).2]⟩)
      (by dsimp; omega) (by dsimp; omega)
def mapleSystem : EvmSystem MapleWorld (Action2 LenderAction LoanAction) := compose2 initMaple stepLender stepLoanLifecycle
/-- **Theorem (a) — Pool Accounting Conservation (`compose2_inductive_invariant`)**. -/
theorem maple_solvency_inductive : ∀ s, Reachable mapleSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initMaple GlobalInv stepLender stepLoanLifecycle
  · intro s ⟨hta, hul, hts, hbal, hpo, hq, hacc, hsh⟩
    exact mkInv (by omega) (by omega) (by omega) (by rw [hacc]; exact List.nodup_nil) (fun a _ => hsh a) (by rw [hq, hacc]; rfl) (by rw [hts, hq, hacc]; rfl)
  · exact stepLender_preserves_inv
  · exact stepLoanLifecycle_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Real Audit Seam) -/
def sampleInit : MapleWorld :=
  { totalAssets := 0, unrealizedLosses := 0, totalShares := 0, actualLiquidBal := 0, principalOut := 0,
    queuedRedeemShares := 0, asset := specUsdc, shares := fun _ => 0, escrowedShares := fun _ => 0, poolDelegate := addr 1, trackedAccounts := [] }
theorem sampleInit_valid : initMaple sampleInit := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- **Counterexample (b) — Unrealized Loss Haircut (Law II) & Withdrawal Queue Liveness Block (Law III)**. -/
theorem counterexample_maple_impairment_haircut_and_queue_block :
    ∃ (s sQueued : MapleWorld) (user : Address), Reachable mapleSystem s ∧ s.unrealizedLosses > 0 ∧ s.shares user > 0 ∧
      convertToExitAssets s (s.shares user) < convertToAssets s (s.shares user) ∧ s.actualLiquidBal < convertToExitAssets s (s.shares user) ∧
      stepLender s (.redeem user user (s.shares user)) = .error (.Revert "P:R:INSUFFICIENT_LIQUIDITY") ∧
      stepLender s (.requestRedeem user (s.shares user)) = .ok sQueued ∧
      stepLoanLifecycle sQueued (.processRedemptions sQueued.poolDelegate user (sQueued.escrowedShares user)) = .error (.Revert "WM:PR:INSUFFICIENT_LIQUIDITY") := by
  let user := addr 42; let del := addr 1
  let s1 := { creditShares sampleInit user 1000 with actualLiquidBal := 1000, totalAssets := 1000, totalShares := 1000 }
  have h1 : mapleSystem.step sampleInit (.a (.deposit user user 1000)) = .ok s1 := by simp [mapleSystem, compose2, stepLender, deliveredAmount, specUsdc, convertToShares, sampleInit, s1]
  let s2 := { s1 with actualLiquidBal := 200, principalOut := 800 }
  have h2 : mapleSystem.step s1 (.b (.fundLoan del 800)) = .ok s2 := by simp [mapleSystem, compose2, stepLoanLifecycle, s1, s2, sampleInit, creditShares, del]
  let s3 := { s2 with unrealizedLosses := 300 }
  have h3 : mapleSystem.step s2 (.b (.impairLoan del 300)) = .ok s3 := by simp [mapleSystem, compose2, stepLoanLifecycle, s2, s3, s1, sampleInit, creditShares, del]
  let s4 := { debitShares s3 user 1000 with escrowedShares := fun x => if x == user then s3.escrowedShares x + 1000 else s3.escrowedShares x, queuedRedeemShares := 1000 }
  have h4 : stepLender s3 (.requestRedeem user (s3.shares user)) = .ok s4 := by simp [stepLender, s3, s4, s2, s1, sampleInit, creditShares]
  refine ⟨s3, s4, user, Reachable.step (Reachable.step (Reachable.step (Reachable.init sampleInit_valid) h1) h2) h3,
    by decide, by simp [s3, s2, s1, creditShares, sampleInit], by simp [convertToExitAssets, convertToAssets, s3, s2, s1, creditShares, sampleInit],
    by simp [convertToExitAssets, s3, s2, s1, creditShares, sampleInit], by simp [stepLender, convertToExitAssets, s3, s2, s1, creditShares, sampleInit], h4,
    by simp [stepLoanLifecycle, convertToExitAssets, s4, debitShares, s3, s2, s1, creditShares, sampleInit]⟩

end Evm.Protocols.Maple
