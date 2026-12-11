/-
  Evm/Protocols/LiquityV2/Global.lean — Formal Model & Verification of Liquity V2 (`BOLD`)
  Verbatim Solidity source (`/home/pgi/trading/audits/evm-next105/liquity-v2/contracts/src/`):
    - `TroveManager.sol:33-39,190-192`: immutable `CCR`, `MCR`, `SCR` thresholds
    - `TroveManager.sol:49-60,120`: `Trove` (`debt`, `coll`, `annualInterestRate`) & `shutdownTime`
    - `TroveManager.sol:417-511`: `batchLiquidateTroves` (`ICR < MCR`, `MIN_BOLD_IN_SP` floor, SP offset)
    - `TroveManager.sol:672-692,747-845`: `redeemCollateral` (lowest `annualInterestRate` first, `ICR >= 100%`)
    - `TroveManager.sol:934-938`: `shutdown()` sets `shutdownTime = block.timestamp`
    - `BorrowerOperations.sol:201-240,1219-1252,1311-1312`: `openTrove`, `shutdown`, `IsShutDown()` revert
    - `StabilityPool.sol:227-262,286-319,383-430`: `provideToSP`, `withdrawFromSP`, `offset`
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.LiquityV2
open Evm.Vm Evm.Runtime

def BPS_DENOM : Nat := 10000
def MIN_RATE_BPS : Nat := 50
def MIN_BOLD_IN_SP : Nat := 1
/-! ### Finite-Support Ledger Helpers -/
def sumMap (xs : List Address) (f : Address → Nat) : Nat := match xs with | [] => 0 | a :: rest => f a + sumMap rest f
theorem sumMap_congr (xs : List Address) (f g : Address → Nat) (h : ∀ x ∈ xs, f x = g x) : sumMap xs f = sumMap xs g := by
  induction xs with | nil => rfl | cons a rest ih => simp only [sumMap]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumMap_upd_mem (xs : List Address) (hnd : xs.Nodup) (f : Address → Nat) (t : Address) (v : Nat) (hmem : t ∈ xs) :
    sumMap xs (fun x => if x == t then v else f x) + f t = sumMap xs f + v := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumMap]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq
      rw [sumMap_congr rest (fun x => if x == a then v else f x) f
        (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun (h : x = a) => hnm (h ▸ hx)); simp [hne])]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Protocol State (`LiquityV2World`) & Raw Subsystems (Zero Wrapper Guards) -/
structure LiquityV2World where
  activeEth            : Nat
  totalBoldDebt        : Nat
  spBoldDeposits       : Nat
  spEthGains           : Nat
  ethPrice             : Nat
  troveEth             : Address → Nat
  troveDebt            : Address → Nat
  troveInterestRateBps : Address → Nat
  shutdownTime         : Nat
  mcrBps               : Nat
  ccrBps               : Nat
  scrBps               : Nat
  trackedTroves        : List Address
def updTrove (s : LiquityV2World) (owner : Address) (nc nd nr : Nat) : LiquityV2World :=
  { s with troveEth := fun x => if x == owner then nc else s.troveEth x,
           troveDebt := fun x => if x == owner then nd else s.troveDebt x,
           troveInterestRateBps := fun x => if x == owner then nr else s.troveInterestRateBps x,
           trackedTroves := if owner ∈ s.trackedTroves then s.trackedTroves else owner :: s.trackedTroves }
def hasLowestRate (s : LiquityV2World) (target : Address) : Bool :=
  s.trackedTroves.all (fun t => s.troveDebt t == 0 || s.troveInterestRateBps target ≤ s.troveInterestRateBps t)
inductive TroveAction where
  | openOrBorrow (owner : Address) (collAdd debtAdd rateBps : Nat) | repayAndWithdraw (owner : Address) (collSub debtSub : Nat)
  | provideToSP (topUp : Nat) | withdrawFromSP (amount : Nat)
  deriving DecidableEq, Repr
inductive LiquidateRedeemAction where
  | liquidate (troveId : Address) | redeemCollateral (targetTrove : Address) (boldAmount : Nat)
  | shutdown (nowTs : Nat) | setEthPrice (newPrice : Nat)
  deriving DecidableEq, Repr

/-- Subsystem 1: `BorrowerOperations` + `StabilityPool` user operations (no wrapper guards). -/
def stepTrove (s : LiquityV2World) (act : TroveAction) : RuntimeResult LiquityV2World := match act with
  | .openOrBorrow owner collAdd debtAdd rateBps => -- `BorrowerOperations.sol:201-240,1311-1312`
      if s.shutdownTime > 0 then .error (.Revert "LiquityV2/branch-shutdown")
      else if s.ethPrice == 0 then .error (.Revert "LiquityV2/zero-price")
      else if debtAdd == 0 then .error (.Revert "LiquityV2/zero-debt")
      else if rateBps < MIN_RATE_BPS then .error (.Revert "LiquityV2/rate-too-low")
      else if (s.troveEth owner + collAdd) * s.ethPrice * BPS_DENOM < (s.troveDebt owner + debtAdd) * s.mcrBps then
        .error (.Revert "LiquityV2/icr-below-mcr")
      else let s1 := updTrove s owner (s.troveEth owner + collAdd) (s.troveDebt owner + debtAdd) rateBps
           .ok { s1 with activeEth := s.activeEth + collAdd, totalBoldDebt := s.totalBoldDebt + debtAdd }
  | .repayAndWithdraw owner collSub debtSub => -- `BorrowerOperations.sol:414` (allowed during shutdown)
      if collSub > s.troveEth owner then .error (.Revert "LiquityV2/insufficient-coll")
      else if debtSub > s.troveDebt owner then .error (.Revert "LiquityV2/insufficient-debt")
      else if s.troveDebt owner - debtSub > 0 &&
              (s.troveEth owner - collSub) * s.ethPrice * BPS_DENOM < (s.troveDebt owner - debtSub) * s.mcrBps then
        .error (.Revert "LiquityV2/icr-below-mcr")
      else let s1 := updTrove s owner (s.troveEth owner - collSub) (s.troveDebt owner - debtSub) (s.troveInterestRateBps owner)
           .ok { s1 with activeEth := s.activeEth - collSub, totalBoldDebt := s.totalBoldDebt - debtSub }
  | .provideToSP topUp => -- `StabilityPool.sol:227-262`
      if topUp == 0 then .error (.Revert "LiquityV2/zero-sp-topup") else .ok { s with spBoldDeposits := s.spBoldDeposits + topUp }
  | .withdrawFromSP amount => -- `StabilityPool.sol:286-319`
      if amount > s.spBoldDeposits then .error (.Revert "LiquityV2/insufficient-sp")
      else if s.spBoldDeposits - amount < MIN_BOLD_IN_SP && s.spBoldDeposits ≥ MIN_BOLD_IN_SP then
        .error (.Revert "LiquityV2/sp-below-min")
      else .ok { s with spBoldDeposits := s.spBoldDeposits - amount }

/-- Subsystem 2: `TroveManager` liquidation, lowest-rate redemption & shutdown (no wrapper guards). -/
def stepLiquidateRedeem (s : LiquityV2World) (act : LiquidateRedeemAction) : RuntimeResult LiquityV2World :=
  match act with
  | .liquidate troveId => -- `TroveManager.sol:417-511`, `StabilityPool.sol:383-430`
      let debt := s.troveDebt troveId; let coll := s.troveEth troveId
      if debt == 0 then .error (.Revert "LiquityV2/nothing-to-liquidate")
      else if s.ethPrice == 0 then .error (.Revert "LiquityV2/zero-price")
      else if coll * s.ethPrice * BPS_DENOM ≥ debt * s.mcrBps then .error (.Revert "LiquityV2/icr-ge-mcr")
      else
        let debtToOffset := min debt (s.spBoldDeposits - min MIN_BOLD_IN_SP s.spBoldDeposits)
        let collToSP := if debtToOffset == debt then coll else (coll * debtToOffset) / debt
        let s1 := updTrove s troveId 0 0 0
        .ok { s1 with activeEth := s.activeEth - coll, totalBoldDebt := s.totalBoldDebt - debt,
                      spBoldDeposits := s.spBoldDeposits - debtToOffset, spEthGains := s.spEthGains + collToSP }
  | .redeemCollateral targetTrove boldAmount => -- `TroveManager.sol:672-692,747-845`
      let debt := s.troveDebt targetTrove; let coll := s.troveEth targetTrove
      if boldAmount == 0 || debt == 0 then .error (.Revert "LiquityV2/zero-redemption")
      else if s.ethPrice == 0 then .error (.Revert "LiquityV2/zero-price")
      else if !hasLowestRate s targetTrove then .error (.Revert "LiquityV2/not-lowest-rate")
      else if coll * s.ethPrice < debt then .error (.Revert "LiquityV2/icr-below-100")
      else
        let boldLot := min boldAmount debt; let collLot := boldLot / s.ethPrice
        let s1 := updTrove s targetTrove (coll - collLot) (debt - boldLot) (s.troveInterestRateBps targetTrove)
        .ok { s1 with activeEth := s.activeEth - collLot, totalBoldDebt := s.totalBoldDebt - boldLot }
  | .shutdown nowTs => -- `TroveManager.sol:934-938`, `BorrowerOperations.sol:1219-1252`
      if s.shutdownTime > 0 then .error (.Revert "LiquityV2/already-shutdown")
      else if nowTs == 0 then .error (.Revert "LiquityV2/zero-timestamp")
      else if s.ethPrice > 0 && s.activeEth * s.ethPrice * BPS_DENOM ≥ s.totalBoldDebt * s.scrBps then
        .error (.Revert "LiquityV2/tcr-ge-scr")
      else .ok { s with shutdownTime := nowTs }
  | .setEthPrice newPrice => .ok { s with ethPrice := newPrice }

/-! ### Global Invariant & Inductive Solvency / Conservation Proof -/
def initLiquityV2 (s : LiquityV2World) : Prop :=
  s.activeEth = 0 ∧ s.totalBoldDebt = 0 ∧ s.spBoldDeposits = 0 ∧ s.spEthGains = 0 ∧
  s.shutdownTime = 0 ∧ s.mcrBps ≥ BPS_DENOM ∧ s.ccrBps ≥ s.mcrBps ∧ s.scrBps ≥ BPS_DENOM ∧
  s.trackedTroves = [] ∧ (∀ a, s.troveEth a = 0 ∧ s.troveDebt a = 0)

def GlobalInv (s : LiquityV2World) : Prop :=
  s.trackedTroves.Nodup ∧ (∀ a, a ∉ s.trackedTroves → s.troveEth a = 0 ∧ s.troveDebt a = 0) ∧
  s.activeEth = sumMap s.trackedTroves s.troveEth ∧ s.totalBoldDebt = sumMap s.trackedTroves s.troveDebt ∧
  s.mcrBps ≥ BPS_DENOM ∧ s.ccrBps ≥ s.mcrBps ∧ s.scrBps ≥ BPS_DENOM

theorem updTrove_props (s : LiquityV2World) (owner : Address) (nc nd nr : Nat)
    (hnd : s.trackedTroves.Nodup) (hsupp : ∀ a, a ∉ s.trackedTroves → s.troveEth a = 0 ∧ s.troveDebt a = 0) :
    (updTrove s owner nc nd nr).trackedTroves.Nodup ∧
    (∀ a, a ∉ (updTrove s owner nc nd nr).trackedTroves →
      (updTrove s owner nc nd nr).troveEth a = 0 ∧ (updTrove s owner nc nd nr).troveDebt a = 0) ∧
    sumMap (updTrove s owner nc nd nr).trackedTroves (updTrove s owner nc nd nr).troveEth + s.troveEth owner = sumMap s.trackedTroves s.troveEth + nc ∧
    sumMap (updTrove s owner nc nd nr).trackedTroves (updTrove s owner nc nd nr).troveDebt + s.troveDebt owner = sumMap s.trackedTroves s.troveDebt + nd := by
  unfold updTrove; by_cases hmem : owner ∈ s.trackedTroves
  · simp only [hmem, ↓reduceIte]
    refine ⟨hnd, fun a ha => by have hne : (a == owner) = false := beq_false_of_ne (fun (h : a = owner) => ha (h ▸ hmem)); simp [hne, hsupp a ha],
      sumMap_upd_mem s.trackedTroves hnd s.troveEth owner nc hmem, sumMap_upd_mem s.trackedTroves hnd s.troveDebt owner nd hmem⟩
  · simp only [hmem, ↓reduceIte]; have h0 := hsupp owner hmem
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => by
      have hne : (a == owner) = false := beq_false_of_ne (fun (h : a = owner) => ha (h ▸ List.Mem.head _))
      simp [hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))], ?_, ?_⟩
    · simp only [sumMap, beq_self_eq_true, ↓reduceIte, h0.1]
      rw [sumMap_congr s.trackedTroves _ s.troveEth (fun x hx => by have hne : (x == owner) = false := beq_false_of_ne (fun (h : x = owner) => hmem (h ▸ hx)); simp [hne])]; omega
    · simp only [sumMap, beq_self_eq_true, ↓reduceIte, h0.2]
      rw [sumMap_congr s.trackedTroves _ s.troveDebt (fun x hx => by have hne : (x == owner) = false := beq_false_of_ne (fun (h : x = owner) => hmem (h ▸ hx)); simp [hne])]; omega

theorem stepTrove_preserves_inv (s : LiquityV2World) (act : TroveAction) (s' : LiquityV2World)
    (hInv : GlobalInv s) (hst : stepTrove s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hEth, hDebt, hMcr, hCcr, hScr⟩
  cases act with
  | openOrBorrow owner collAdd debtAdd rateBps =>
    unfold stepTrove at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases updTrove_props s owner (s.troveEth owner + collAdd) (s.troveDebt owner + debtAdd) rateBps hnd hsupp with ⟨hnd1, hsupp1, hsumE, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hMcr, hCcr, hScr⟩
  | repayAndWithdraw owner collSub debtSub =>
    unfold stepTrove at hst; have ⟨hc, hst⟩ := ite_err_eq_ok hst; have ⟨hd, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases updTrove_props s owner (s.troveEth owner - collSub) (s.troveDebt owner - debtSub) (s.troveInterestRateBps owner) hnd hsupp with ⟨hnd1, hsupp1, hsumE, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hMcr, hCcr, hScr⟩
  | provideToSP topUp => unfold stepTrove at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hEth, hDebt, hMcr, hCcr, hScr⟩
  | withdrawFromSP amount => unfold stepTrove at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hEth, hDebt, hMcr, hCcr, hScr⟩

theorem stepLiquidateRedeem_preserves_inv (s : LiquityV2World) (act : LiquidateRedeemAction) (s' : LiquityV2World)
    (hInv : GlobalInv s) (hst : stepLiquidateRedeem s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hEth, hDebt, hMcr, hCcr, hScr⟩
  cases act with
  | liquidate troveId =>
    unfold stepLiquidateRedeem at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases updTrove_props s troveId 0 0 0 hnd hsupp with ⟨hnd1, hsupp1, hsumE, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hMcr, hCcr, hScr⟩
  | redeemCollateral targetTrove boldAmount =>
    unfold stepLiquidateRedeem at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hicr, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hleC : min boldAmount (s.troveDebt targetTrove) / s.ethPrice ≤ s.troveEth targetTrove :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)
    rcases updTrove_props s targetTrove (s.troveEth targetTrove - min boldAmount (s.troveDebt targetTrove) / s.ethPrice)
      (s.troveDebt targetTrove - min boldAmount (s.troveDebt targetTrove)) (s.troveInterestRateBps targetTrove) hnd hsupp with ⟨hnd1, hsupp1, hsumE, hsumD⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, by dsimp; omega, hMcr, hCcr, hScr⟩
  | shutdown nowTs => unfold stepLiquidateRedeem at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hEth, hDebt, hMcr, hCcr, hScr⟩
  | setEthPrice newPrice => unfold stepLiquidateRedeem at hst; injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hEth, hDebt, hMcr, hCcr, hScr⟩

def liquityV2System : EvmSystem LiquityV2World (Action2 TroveAction LiquidateRedeemAction) :=
  compose2 initLiquityV2 stepTrove stepLiquidateRedeem

/-- **Theorem (a) — BOLD Branch Collateral & Debt Conservation (`compose2_inductive_invariant`)**. -/
theorem liquityv2_solvency_inductive : ∀ s, Reachable liquityV2System s → GlobalInv s := by
  apply compose2_inductive_invariant initLiquityV2 GlobalInv stepTrove stepLiquidateRedeem
  · intro s ⟨he, hd, _, _, _, hm, hc, hs, ht, hall⟩
    exact ⟨by rw [ht]; exact List.nodup_nil, fun a _ => hall a, by rw [he, ht]; rfl, by rw [hd, ht]; rfl, hm, hc, hs⟩
  · exact stepTrove_preserves_inv
  · exact stepLiquidateRedeem_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Real Audit Seams in Liquity V2) -/
def sampleInit : LiquityV2World :=
  { activeEth := 0, totalBoldDebt := 0, spBoldDeposits := 0, spEthGains := 0, ethPrice := 200,
    troveEth := fun _ => 0, troveDebt := fun _ => 0, troveInterestRateBps := fun _ => 0,
    shutdownTime := 0, mcrBps := 11000, ccrBps := 15000, scrBps := 11000, trackedTroves := [] }
theorem sampleInit_valid : initLiquityV2 sampleInit :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, fun _ => ⟨rfl, rfl⟩⟩
def tLowAddr : Address := addr 10
def tHighAddr : Address := addr 20
def ceS1 : LiquityV2World := { updTrove sampleInit tLowAddr 5 200 100 with activeEth := 5, totalBoldDebt := 200 }
def ceS2 : LiquityV2World := { updTrove ceS1 tHighAddr 6 1000 500 with activeEth := 11, totalBoldDebt := 1200 }
def ceSRed : LiquityV2World := { updTrove ceS2 tLowAddr 4 0 100 with activeEth := 10, totalBoldDebt := 1000 }
def ceSDrop : LiquityV2World := { ceSRed with ethPrice := 0 }
def ceSShut : LiquityV2World := { ceSDrop with shutdownTime := 1000 }

/-- **Theorem (b) — Lowest-Interest-Rate Redemption (Regardless of 500% ICR) & Shutdown Borrow Freeze**:
    `troveLowRate` (500% ICR, 1% rate) is redeemed before `troveHighRate` (120% ICR, 5% rate)
    (`TroveManager.sol:770,777-824`), and `shutdown` permanently blocks `openOrBorrow`
    (`TroveManager.sol:934-938`, `BorrowerOperations.sol:1219-1252,1311-1312`). -/
theorem counterexample_liquityv2_rate_redemption_and_shutdown_seam :
    ∃ sRed sShut troveLowRate troveHighRate,
      Reachable liquityV2System sRed ∧ Reachable liquityV2System sShut ∧
      sRed.troveEth troveLowRate = 4 ∧ sRed.troveDebt troveLowRate = 0 ∧
      sRed.troveEth troveHighRate = 6 ∧ sRed.troveDebt troveHighRate = 1000 ∧
      sShut.shutdownTime = 1000 ∧
      stepTrove sShut (.openOrBorrow (addr 30) 10 100 500) = .error (.Revert "LiquityV2/branch-shutdown") := by
  have hne : tHighAddr ≠ tLowAddr := by decide
  have hne' : tLowAddr ≠ tHighAddr := by decide
  have h1 : liquityV2System.step sampleInit (.a (.openOrBorrow tLowAddr 5 200 100)) = .ok ceS1 := by
    simp [liquityV2System, compose2, stepTrove, sampleInit, ceS1, BPS_DENOM, MIN_RATE_BPS]
  have h2 : liquityV2System.step ceS1 (.a (.openOrBorrow tHighAddr 6 1000 500)) = .ok ceS2 := by
    simp [liquityV2System, compose2, stepTrove, updTrove, sampleInit, ceS1, ceS2, hne, BPS_DENOM, MIN_RATE_BPS]
  have h3 : liquityV2System.step ceS2 (.b (.redeemCollateral tLowAddr 200)) = .ok ceSRed := by
    simp [liquityV2System, compose2, stepLiquidateRedeem, hasLowestRate, updTrove, sampleInit, ceS1, ceS2, ceSRed, hne, hne']
  have h4 : liquityV2System.step ceSRed (.b (.setEthPrice 0)) = .ok ceSDrop := rfl
  have h5 : liquityV2System.step ceSDrop (.b (.shutdown 1000)) = .ok ceSShut := by
    have hsd : ceSDrop.shutdownTime = 0 := by simp [ceSDrop, ceSRed, updTrove, ceS2, ceS1, sampleInit]
    have hep : ceSDrop.ethPrice = 0 := rfl
    simp [liquityV2System, compose2, stepLiquidateRedeem, hsd, hep, ceSShut]
  have hrRed : Reachable liquityV2System ceSRed := Reachable.step (Reachable.step (Reachable.step (Reachable.init sampleInit_valid) h1) h2) h3
  have hrShut : Reachable liquityV2System ceSShut := Reachable.step (Reachable.step hrRed h4) h5
  refine ⟨ceSRed, ceSShut, tLowAddr, tHighAddr, hrRed, hrShut, by simp [ceSRed, updTrove], by simp [ceSRed, updTrove],
    by simp [ceSRed, updTrove, ceS2, hne], by simp [ceSRed, updTrove, ceS2, hne], rfl, by simp [stepTrove, ceSShut]⟩

end Evm.Protocols.LiquityV2
