/-
  Evm/Protocols/CurveCrvUsd/Global.lean — Formal Model & Verification of Curve crvUSD
  Verbatim Vyper 0.4.3 (`# pragma nonreentrancy on`, `/home/pgi/trading/audits/evm-next125/crvusd/curve_stablecoin/`):
    - `controller.vy:190-198,209-259,340-388` : `minted`, `redeemed`, `_update_total_debt`, `debt`, `total_debt`
    - `controller.vy:639-776,868-915,933-1155`: `create_loan`, `borrow_more`, `_repay_full`, `_repay_partial`, `repay`
    - `controller.vy:1171-1208,1254-1415`     : `_health`, `health`, `liquidate` (`"Not enough rekt"`)
    - `AMM.vy:643-784,1016-1098,1281-1515`    : `deposit_range`, `withdraw`, `exchange`, `get_sum_xy`
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.CurveCrvUsd
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def BPS : Nat := 10000
@[inline] def updNat (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
def sumMap (accs : List Address) (f : Address → Nat) : Nat := match accs with | [] => 0 | a :: r => f a + sumMap r f
theorem sumMap_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) : sumMap accs f = sumMap accs g := by
  induction accs with | nil => rfl | cons a r ih => simp only [sumMap]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
theorem sumMap_upd_not_mem (accs : List Address) (f : Address → Nat) (t : Address) (v : Nat) (hnm : t ∉ accs) :
    sumMap accs (updNat f t v) = sumMap accs f :=
  sumMap_congr accs _ _ (fun x hx => by have hne : x ≠ t := fun h => hnm (h ▸ hx); simp [updNat, beq_false_of_ne hne])

theorem sumMap_upd_mem (accs : List Address) (hnd : accs.Nodup) (f : Address → Nat) (t : Address) (v : Nat) (hmem : t ∈ accs) :
    sumMap accs (updNat f t v) + f t = sumMap accs f + v := by
  induction accs with
  | nil => cases hmem
  | cons a r ih =>
    simp only [sumMap]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq; rw [sumMap_upd_not_mem r f a v hnm]; simp [updNat]; omega
    · have hmR : t ∈ r := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; simp only [updNat, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; omega

theorem le_sumMap_of_mem (accs : List Address) (f : Address → Nat) (t : Address) (hmem : t ∈ accs) : f t ≤ sumMap accs f := by
  induction accs with | nil => cases hmem | cons a r ih => simp only [sumMap]; cases hmem with | head => omega | tail _ hm => have := ih hm; omega

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp_all

/-! ### 1. Multi-Account Controller + LLAMMA State (`controller.vy:87-120`, `AMM.vy:1077-1078`) -/
structure CrvUsdWorld where
  minted                 : Nat           -- `controller.vy:190-191` (`lent + collected`)
  redeemed               : Nat           -- `controller.vy:196-197` (`repaid`)
  totalDebt              : Nat           -- `controller.vy:108,382-388` (`_total_debt`)
  ammColl                : Nat           -- `AMM.vy:692-704` (total collateral in LLAMMA bands)
  ammStable              : Nat           -- `AMM.vy:1077` (total crvUSD in LLAMMA bands)
  userColl               : Address → Nat -- `AMM.vy:1508-1515` (`get_sum_xy(u)[1]`)
  userStable             : Address → Nat -- `AMM.vy:1508-1515` (`get_sum_xy(u)[0]`)
  userDebt               : Address → Nat -- `controller.vy:106,359-365` (`debt(u)`)
  oraclePrice            : Nat           -- `AMM.vy:298-305` (`price_oracle()`, scaled by `BPS`)
  liquidationDiscountBps : Nat           -- `controller.vy:87,107` (`liquidation_discount` in bps)
  trackedUsers           : List Address  -- finite-support account ledger
  locked                 : Bool          -- `# pragma nonreentrancy on` (`controller.vy:2`, `AMM.vy:2`)
  collToken              : TokenSpec     -- `COLLATERAL_TOKEN` (`controller.vy:34`)
  borrowedToken          : TokenSpec     -- `BORROWED_TOKEN` (`controller.vy:36`)

def posValue (s : CrvUsdWorld) (u : Address) : Nat := s.userStable u + s.userColl u * s.oraclePrice / BPS
def effectiveValue (s : CrvUsdWorld) (u : Address) : Nat := posValue s u * (BPS - s.liquidationDiscountBps) / BPS
/-- Signed position health normalized to `BPS` (`controller.vy:1171-1208,1405-1415`). -/
def health (s : CrvUsdWorld) (u : Address) : Int :=
  if s.userDebt u == 0 then 0 else Int.ofNat (effectiveValue s u * BPS / s.userDebt u) - Int.ofNat BPS

/-! ### 2. Raw Subsystems: `stepLoan` & `stepLlammaLiq` (Zero Wrapper Guards) -/
inductive LoanAction where
  | createLoan (user : Address) (coll debt : Nat)
  | borrowMore (user : Address) (dColl dDebt : Nat)
  | repay      (user : Address) (walletRepay : Nat)
  deriving DecidableEq, Repr

def stepLoan (s : CrvUsdWorld) (act : LoanAction) : RuntimeResult CrvUsdWorld :=
  if s.locked then .error (.Revert "ReentrancyGuard")
  else match act with
  | .createLoan user coll debt => -- `controller.vy:639-716`
    if s.userDebt user != 0 then .error (.Revert "Loan already created")                -- :677
    else if coll == 0 || debt == 0 then .error (.Revert "Amount too low")               -- `AMM.vy:666`
    else if coll * s.oraclePrice / BPS * (BPS - s.liquidationDiscountBps) / BPS < debt then .error (.Revert "Debt too high") -- :681
    else .ok { s with
      minted := s.minted + debt, totalDebt := s.totalDebt + debt, ammColl := s.ammColl + coll,
      userColl := updNat s.userColl user (s.userColl user + coll), userDebt := updNat s.userDebt user debt,
      trackedUsers := if user ∈ s.trackedUsers then s.trackedUsers else user :: s.trackedUsers }
  | .borrowMore user dColl dDebt => -- `controller.vy:868-915, 720-776`
    if dDebt == 0 then .ok s                                                            -- :883-884
    else if s.userDebt user == 0 then .error (.Revert "Loan doesn't exist")             -- :737
    else if s.userStable user != 0 then .error (.Revert "Underwater")                   -- :741
    else if (s.userColl user + dColl) * s.oraclePrice / BPS * (BPS - s.liquidationDiscountBps) / BPS < s.userDebt user + dDebt then .error (.Revert "Debt too high") -- :749
    else .ok { s with
      minted := s.minted + dDebt, totalDebt := s.totalDebt + dDebt, ammColl := s.ammColl + dColl,
      userColl := updNat s.userColl user (s.userColl user + dColl), userDebt := updNat s.userDebt user (s.userDebt user + dDebt) }
  | .repay user walletRepay => -- `controller.vy:1100-1155, 933-1071`
    if s.userDebt user == 0 then .error (.Revert "Loan doesn't exist")                  -- :1122
    else
      let dDebt := min (walletRepay + s.userStable user) (s.userDebt user)              -- :1133
      if dDebt == 0 then .error (.Revert "No coins to repay")                           -- :1134
      else if dDebt == s.userDebt user then                                             -- `_repay_full:933-975`
        .ok { s with
          redeemed := s.redeemed + dDebt, totalDebt := s.totalDebt - dDebt, ammColl := s.ammColl - s.userColl user, ammStable := s.ammStable - s.userStable user,
          userColl := updNat s.userColl user 0, userStable := updNat s.userStable user 0, userDebt := updNat s.userDebt user 0 }
      else                                                                              -- `_repay_partial:978-1071`
        let ammUsed := min (s.userStable user) dDebt
        .ok { s with
          redeemed := s.redeemed + dDebt, totalDebt := s.totalDebt - dDebt, ammStable := s.ammStable - ammUsed,
          userStable := updNat s.userStable user (s.userStable user - ammUsed), userDebt := updNat s.userDebt user (s.userDebt user - dDebt) }

inductive LlammaLiqAction where
  | llammaSoftLiq (user : Address) (inStable outColl : Nat)
  | oracleUpdate  (newPrice : Nat)
  | liquidate     (user : Address) (repayAmt : Nat)
  deriving DecidableEq, Repr

def stepLlammaLiq (s : CrvUsdWorld) (act : LlammaLiqAction) : RuntimeResult CrvUsdWorld :=
  if s.locked then .error (.Revert "ReentrancyGuard")
  else match act with
  | .llammaSoftLiq user inStable outColl => -- `AMM.vy:1016-1098, 1281-1291`
    if inStable == 0 || outColl == 0 then .error (.Revert "Zero swap")                  -- :1059
    else if outColl > s.userColl user then .error (.Revert "Insufficient band coll")
    else .ok { s with
      ammColl := s.ammColl - outColl, ammStable := s.ammStable + inStable,
      userColl := updNat s.userColl user (s.userColl user - outColl), userStable := updNat s.userStable user (s.userStable user + inStable) }
  | .oracleUpdate newPrice => -- `AMM.vy:288-297`
    if newPrice == 0 then .error (.Revert "Zero oracle price") else .ok { s with oraclePrice := newPrice }
  | .liquidate user repayAmt => -- `controller.vy:1254-1378`
    if s.userDebt user == 0 then .error (.Revert "Loan doesn't exist")
    else if !(decide (health s user < 0)) then .error (.Revert "Not enough rekt")       -- :1278
    else
      let cleared := min (s.userStable user + repayAmt) (s.userDebt user)               -- :1303-1314
      .ok { s with
        redeemed := s.redeemed + cleared, totalDebt := s.totalDebt - cleared, ammColl := s.ammColl - s.userColl user, ammStable := s.ammStable - s.userStable user,
        userColl := updNat s.userColl user 0, userStable := updNat s.userStable user 0, userDebt := updNat s.userDebt user (s.userDebt user - cleared) }

/-! ### 3. Global Invariant & Wrapper-Free Inductive Solvency Proof -/
def initCrvUsd (s : CrvUsdWorld) : Prop :=
  s.minted = 0 ∧ s.redeemed = 0 ∧ s.totalDebt = 0 ∧ s.ammColl = 0 ∧ s.ammStable = 0 ∧
  (∀ u, s.userColl u = 0 ∧ s.userStable u = 0 ∧ s.userDebt u = 0) ∧
  s.trackedUsers = [] ∧ s.liquidationDiscountBps < BPS ∧ s.oraclePrice > 0 ∧ s.locked = false

def GlobalInv (s : CrvUsdWorld) : Prop :=
  s.trackedUsers.Nodup ∧ (∀ u, u ∉ s.trackedUsers → s.userDebt u = 0 ∧ s.userColl u = 0 ∧ s.userStable u = 0) ∧
  s.minted = s.redeemed + s.totalDebt ∧ s.totalDebt = sumMap s.trackedUsers s.userDebt ∧
  s.ammColl = sumMap s.trackedUsers s.userColl ∧ s.ammStable = sumMap s.trackedUsers s.userStable ∧
  s.liquidationDiscountBps < BPS ∧ s.oraclePrice > 0 ∧ s.locked = false

theorem initCrvUsd_implies_inv (s : CrvUsdWorld) (h : initCrvUsd s) : GlobalInv s := by
  rcases h with ⟨hm, hr, hd, hc, hs, hu, ht, hdisc, hp, hlk⟩
  exact ⟨by rw [ht]; exact List.nodup_nil, fun u _ => ⟨(hu u).2.2, (hu u).1, (hu u).2.1⟩,
    by omega, by rw [ht]; exact hd, by rw [ht]; exact hc, by rw [ht]; exact hs, hdisc, hp, hlk⟩

private theorem mem_of_pos {s : CrvUsdWorld} (hOut : ∀ u, u ∉ s.trackedUsers →
    s.userDebt u = 0 ∧ s.userColl u = 0 ∧ s.userStable u = 0) {u : Address}
    (h : s.userDebt u ≠ 0 ∨ s.userColl u ≠ 0) : u ∈ s.trackedUsers := by
  by_cases hm : u ∈ s.trackedUsers
  · exact hm
  · have ⟨hd, hc, _⟩ := hOut u hm; rcases h with h | h <;> exact absurd (by assumption) h

private theorem upd_zero_outside {s : CrvUsdWorld} {user : Address} {v1 v2 v3 : Nat}
    (hOut : ∀ u, u ∉ s.trackedUsers → s.userDebt u = 0 ∧ s.userColl u = 0 ∧ s.userStable u = 0)
    (hmem : user ∈ s.trackedUsers) (u : Address) (hu : u ∉ s.trackedUsers) :
    updNat s.userDebt user v1 u = 0 ∧ updNat s.userColl user v2 u = 0 ∧ updNat s.userStable user v3 u = 0 := by
  have hne : u ≠ user := fun h => hu (h ▸ hmem); have ⟨a, b, c⟩ := hOut u hu; simp [updNat, beq_false_of_ne hne, a, b, c]

theorem stepLoan_preserves_inv (s : CrvUsdWorld) (act : LoanAction) (s' : CrvUsdWorld)
    (hInv : GlobalInv s) (hStep : stepLoan s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hOut, hM, hD, hC, hS, hdisc, hp, hlk⟩
  cases act with
  | createLoan user coll debt =>
    simp only [stepLoan, hlk, Bool.false_eq_true, ↓reduceIte] at hStep
    have ⟨h0, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; dsimp only [GlobalInv]; have hd0 : s.userDebt user = 0 := by simpa using h0
    by_cases hmem : user ∈ s.trackedUsers
    · have hDu := sumMap_upd_mem s.trackedUsers hnd s.userDebt user debt hmem; have hCu := sumMap_upd_mem s.trackedUsers hnd s.userColl user (s.userColl user + coll) hmem
      refine ⟨by simp [hmem, hnd], fun u hu => ?_, by omega, by simp [hmem]; omega, by simp [hmem]; omega, by simp [hmem, hS], hdisc, hp, rfl⟩
      have hu' : u ∉ s.trackedUsers := by simpa [hmem] using hu
      have hne : u ≠ user := fun h => hu' (h ▸ hmem); have ⟨a, b, c⟩ := hOut u hu'; simp [updNat, beq_false_of_ne hne, a, b, c]
    · have ⟨_, hc0, hs0⟩ := hOut user hmem; have hDu := sumMap_upd_not_mem s.trackedUsers s.userDebt user debt hmem; have hCu := sumMap_upd_not_mem s.trackedUsers s.userColl user (s.userColl user + coll) hmem
      refine ⟨by simp [hmem, List.nodup_cons, hnd], fun u hu => ?_, by omega,
        by simp only [hmem, ↓reduceIte, sumMap, updNat, beq_self_eq_true, hDu]; omega,
        by simp only [hmem, ↓reduceIte, sumMap, updNat, beq_self_eq_true, hCu]; omega, by simp [hmem, sumMap, hs0, hS], hdisc, hp, rfl⟩
      simp only [hmem, ↓reduceIte, List.mem_cons, not_or] at hu; have ⟨a, b, c⟩ := hOut u hu.2; simp [updNat, beq_false_of_ne hu.1, a, b, c]
  | borrowMore user dColl dDebt =>
    simp only [stepLoan, hlk, Bool.false_eq_true, ↓reduceIte] at hStep
    split at hStep
    · injection hStep with hs'; subst hs'; exact ⟨hnd, hOut, hM, hD, hC, hS, hdisc, hp, hlk⟩
    · have ⟨h0, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs'; subst hs'; dsimp only [GlobalInv]; have hmem : user ∈ s.trackedUsers := mem_of_pos hOut (.inl (by simpa using h0))
      have hDu := sumMap_upd_mem s.trackedUsers hnd s.userDebt user (s.userDebt user + dDebt) hmem; have hCu := sumMap_upd_mem s.trackedUsers hnd s.userColl user (s.userColl user + dColl) hmem
      refine ⟨hnd, fun u hu => ?_, by omega, by omega, by omega, hS, hdisc, hp, rfl⟩
      have ⟨a, b, _⟩ := upd_zero_outside (v1 := s.userDebt user + dDebt) (v2 := s.userColl user + dColl) (v3 := 0) hOut hmem u hu; exact ⟨a, b, (hOut u hu).2.2⟩
  | repay user walletRepay =>
    simp only [stepLoan, hlk, Bool.false_eq_true, ↓reduceIte] at hStep
    have ⟨h0, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have hmem : user ∈ s.trackedUsers := mem_of_pos hOut (.inl (by simpa using h0))
    have hDle := le_sumMap_of_mem s.trackedUsers s.userDebt user hmem; have hCle := le_sumMap_of_mem s.trackedUsers s.userColl user hmem; have hSle := le_sumMap_of_mem s.trackedUsers s.userStable user hmem
    split at hStep
    · rename_i hFull; injection hStep with hs'; subst hs'; dsimp only [GlobalInv]
      have hEq : min (walletRepay + s.userStable user) (s.userDebt user) = s.userDebt user := by simpa using hFull
      have hDu := sumMap_upd_mem s.trackedUsers hnd s.userDebt user 0 hmem; have hCu := sumMap_upd_mem s.trackedUsers hnd s.userColl user 0 hmem; have hSu := sumMap_upd_mem s.trackedUsers hnd s.userStable user 0 hmem
      exact ⟨hnd, upd_zero_outside hOut hmem, by omega, by omega, by omega, by omega, hdisc, hp, rfl⟩
    · injection hStep with hs'; subst hs'; dsimp only [GlobalInv]
      have hDu := sumMap_upd_mem s.trackedUsers hnd s.userDebt user (s.userDebt user - min (walletRepay + s.userStable user) (s.userDebt user)) hmem
      have hSu := sumMap_upd_mem s.trackedUsers hnd s.userStable user (s.userStable user - min (s.userStable user) (min (walletRepay + s.userStable user) (s.userDebt user))) hmem
      refine ⟨hnd, fun u hu => ?_, by omega, by omega, hC, by omega, hdisc, hp, rfl⟩
      have ⟨a, _, c⟩ := upd_zero_outside (v1 := s.userDebt user - min (walletRepay + s.userStable user) (s.userDebt user)) (v2 := 0) (v3 := s.userStable user - min (s.userStable user) (min (walletRepay + s.userStable user) (s.userDebt user))) hOut hmem u hu; exact ⟨a, (hOut u hu).2.1, c⟩

theorem stepLlammaLiq_preserves_inv (s : CrvUsdWorld) (act : LlammaLiqAction) (s' : CrvUsdWorld)
    (hInv : GlobalInv s) (hStep : stepLlammaLiq s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hOut, hM, hD, hC, hS, hdisc, hp, hlk⟩
  cases act with
  | llammaSoftLiq user inStable outColl =>
    simp only [stepLlammaLiq, hlk, Bool.false_eq_true, ↓reduceIte] at hStep
    have ⟨h0, hStep⟩ := ite_err_eq_ok hStep; have ⟨hLe, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; dsimp only [GlobalInv]
    have hOutPos : outColl > 0 := by simp at h0; omega
    have hmem : user ∈ s.trackedUsers := mem_of_pos hOut (.inr (by omega)); have hCle := le_sumMap_of_mem s.trackedUsers s.userColl user hmem
    have hCu := sumMap_upd_mem s.trackedUsers hnd s.userColl user (s.userColl user - outColl) hmem; have hSu := sumMap_upd_mem s.trackedUsers hnd s.userStable user (s.userStable user + inStable) hmem
    refine ⟨hnd, fun u hu => ?_, hM, hD, by omega, by omega, hdisc, hp, rfl⟩
    have ⟨_, b, c⟩ := upd_zero_outside (v1 := 0) (v2 := s.userColl user - outColl) (v3 := s.userStable user + inStable) hOut hmem u hu; exact ⟨(hOut u hu).1, b, c⟩
  | oracleUpdate newPrice =>
    simp only [stepLlammaLiq, hlk, Bool.false_eq_true, ↓reduceIte] at hStep
    have ⟨h0, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; dsimp only [GlobalInv]
    exact ⟨hnd, hOut, hM, hD, hC, hS, hdisc, by simp at h0; omega, rfl⟩
  | liquidate user repayAmt =>
    simp only [stepLlammaLiq, hlk, Bool.false_eq_true, ↓reduceIte] at hStep
    have ⟨h0, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; dsimp only [GlobalInv]
    have hmem : user ∈ s.trackedUsers := mem_of_pos hOut (.inl (by simpa using h0))
    have hDle := le_sumMap_of_mem s.trackedUsers s.userDebt user hmem; have hCle := le_sumMap_of_mem s.trackedUsers s.userColl user hmem; have hSle := le_sumMap_of_mem s.trackedUsers s.userStable user hmem
    have hDu := sumMap_upd_mem s.trackedUsers hnd s.userDebt user (s.userDebt user - min (s.userStable user + repayAmt) (s.userDebt user)) hmem
    have hCu := sumMap_upd_mem s.trackedUsers hnd s.userColl user 0 hmem; have hSu := sumMap_upd_mem s.trackedUsers hnd s.userStable user 0 hmem
    exact ⟨hnd, upd_zero_outside hOut hmem, by omega, by omega, by omega, by omega, hdisc, hp, rfl⟩

def crvUsdSystem : EvmSystem CrvUsdWorld (Action2 LoanAction LlammaLiqAction) := compose2 initCrvUsd stepLoan stepLlammaLiq

/-- **(a) Controller Debt & AMM Conservation (`crvusd_solvency_inductive`)**. -/
theorem crvusd_solvency_inductive : ∀ s, Reachable crvUsdSystem s → GlobalInv s :=
  compose2_inductive_invariant initCrvUsd GlobalInv stepLoan stepLlammaLiq initCrvUsd_implies_inv stepLoan_preserves_inv stepLlammaLiq_preserves_inv

/-! ### 4. (b) Real Seam: Rapid Oracle Crash Outpaces LLAMMA Soft-Liq -> Permanent Bad Debt -/
private def s0Bad : CrvUsdWorld := {
  minted := 0, redeemed := 0, totalDebt := 0, ammColl := 0, ammStable := 0, userColl := fun _ => 0, userStable := fun _ => 0, userDebt := fun _ => 0,
  oraclePrice := 20000, liquidationDiscountBps := 1000, trackedUsers := [], locked := false, collToken := specWeth, borrowedToken := specUsdc }
private def s1Bad : CrvUsdWorld := { s0Bad with minted := 1500, totalDebt := 1500, ammColl := 1000, userColl := updNat s0Bad.userColl (addr 1) (s0Bad.userColl (addr 1) + 1000), userDebt := updNat s0Bad.userDebt (addr 1) 1500, trackedUsers := [addr 1] }
private def s2Bad : CrvUsdWorld := { s1Bad with oraclePrice := 10000 }
private def s3Bad : CrvUsdWorld := { s2Bad with redeemed := 1000, totalDebt := 500, ammColl := 0, ammStable := 0, userColl := updNat s2Bad.userColl (addr 1) 0, userStable := updNat s2Bad.userStable (addr 1) 0, userDebt := updNat s2Bad.userDebt (addr 1) 500 }

theorem counterexample_crvusd_soft_liq_outpaced_bad_debt_seam :
    ∃ s0 s1 s2 s3 : CrvUsdWorld,
      initCrvUsd s0 ∧ stepLoan s0 (.createLoan (addr 1) 1000 1500) = .ok s1 ∧ health s1 (addr 1) ≥ 0 ∧
      stepLlammaLiq s1 (.oracleUpdate 10000) = .ok s2 ∧ health s2 (addr 1) < 0 ∧
      stepLlammaLiq s2 (.liquidate (addr 1) 1000) = .ok s3 ∧
      s3.userColl (addr 1) = 0 ∧ s3.userStable (addr 1) = 0 ∧ s3.userDebt (addr 1) > 0 ∧
      s3.ammColl = 0 ∧ s3.ammStable = 0 ∧ s3.totalDebt > 0 :=
  ⟨s0Bad, s1Bad, s2Bad, s3Bad,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, by decide, by decide, rfl⟩,
    rfl, by decide, rfl, by decide, rfl, rfl, rfl, by decide, rfl, rfl, by decide⟩

end Evm.Protocols.CurveCrvUsd
