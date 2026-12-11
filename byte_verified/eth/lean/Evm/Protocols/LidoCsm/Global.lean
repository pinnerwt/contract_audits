/-
  Evm/Protocols/LidoCsm/Global.lean — Formal Model & Verification of Lido Community Staking Module (CSM v3)
  Audited Solidity (`/home/pgi/trading/audits/evm-next125/lido-csm/src/`):
    - `abstract/BondCore.sol` (L30-34, 85-92, 106-115, 144-159, 184-187, 215-280)
    - `abstract/BondLock.sol` (L34-43, 82-85, 89-114) & `abstract/BondCurve.sol` (L67-74)
    - `Accounting.sol` (L180-189, 215-228, 263-265, 311-332, 367-371, 458-502, 522-568)
    - `FeeDistributor.sol` (L36-39, 95-111, 114-173, 188-219) & `CSModule.sol` (L95-116)
  Wrapper-free composition of `stepBond` and `stepPenalty` via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.LidoCsm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

abbrev AccountId := Nat
def WAD : Nat := 10 ^ 18

/-! ### 1. Finite-Support Multi-Operator Ledger -/
def sumOps (ops : List AccountId) (f : AccountId → Nat) : Nat := match ops with | [] => 0 | o :: r => f o + sumOps r f
def updAdd (m : AccountId → Nat) (k v : Nat) : AccountId → Nat := fun x => if x == k then m x + v else m x
def updSub (m : AccountId → Nat) (k v : Nat) : AccountId → Nat := fun x => if x == k then m x - v else m x
def updSet (m : AccountId → Nat) (k v : Nat) : AccountId → Nat := fun x => if x == k then v else m x

private theorem sumOps_congr (ops : List AccountId) (f g : AccountId → Nat) (h : ∀ x ∈ ops, f x = g x) : sumOps ops f = sumOps ops g := by
  induction ops with | nil => rfl | cons a r ih => simp only [sumOps]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem mem_le_sumOps (ops : List AccountId) (f : AccountId → Nat) (k : AccountId) (hm : k ∈ ops) : f k ≤ sumOps ops f := by
  induction ops with | nil => cases hm | cons a r ih => simp only [sumOps]; cases hm with | head => omega | tail _ hr => have := ih hr; omega
private theorem updAdd_ne {m : AccountId → Nat} {k x v : Nat} (h : x ≠ k) : updAdd m k v x = m x := by simp [updAdd, beq_false_of_ne h]
private theorem updSub_ne {m : AccountId → Nat} {k x v : Nat} (h : x ≠ k) : updSub m k v x = m x := by simp [updSub, beq_false_of_ne h]
private theorem sumOps_updAdd_mem (ops : List AccountId) (f : AccountId → Nat) (k v : Nat) (hnd : ops.Nodup) (hm : k ∈ ops) :
    sumOps ops (updAdd f k v) = sumOps ops f + v := by
  induction ops with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumOps]
    cases hm with
    | head => have hc := sumOps_congr r (updAdd f k v) f (fun x hx => updAdd_ne (fun he : x = k => hnot (he ▸ hx))); simp [updAdd, hc]; omega
    | tail _ hr => rw [updAdd_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem sumOps_updSub_mem (ops : List AccountId) (f : AccountId → Nat) (k v : Nat) (hnd : ops.Nodup) (hm : k ∈ ops) (hle : v ≤ f k) :
    sumOps ops (updSub f k v) = sumOps ops f - v := by
  induction ops with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumOps]
    cases hm with
    | head => have hc := sumOps_congr r (updSub f k v) f (fun x hx => updSub_ne (fun he : x = k => hnot (he ▸ hx))); simp [updSub, hc]; omega
    | tail _ hr => have hsum := mem_le_sumOps r f k hr; rw [updSub_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega

/-! ### 2. Global CSM State & Verbatim Bond Math -/
structure LidoCsmWorld where
  totalBondShares        : Nat              -- `BondCoreStorage.totalBondShares` (`BondCore.sol:32`)
  actualAccountingShares : Nat              -- `LIDO.sharesOf(Accounting)` (`Accounting.sol:369`)
  totalClaimableShares   : Nat              -- `FeeDistributor.totalClaimableShares` (`FeeDistributor.sol:39`)
  actualFeeDistShares    : Nat              -- `STETH.sharesOf(FeeDistributor)` (`FeeDistributor.sol:122`)
  totalPooledEther       : Nat              -- Lido `stETH` pooled ETH (`BondCore.sol:218, 225`)
  totalStEthShares       : Nat              -- Lido `stETH` total shares (`BondCore.sol:218, 225`)
  bondPerKey             : Nat              -- Bond curve ETH per key (`BondCurve.sol:67-69`)
  bondLockPeriod         : Nat              -- `BondLockStorage.bondLockPeriod` (`BondLock.sol:37`)
  nowTs                  : Nat              -- `block.timestamp` (`BondLock.sol:84, 95-96`)
  paused                 : Bool             -- `Accounting` `PausableWithRoles` (`Accounting.sol:157, 220`)
  bondShares             : AccountId → Nat  -- `BondCoreStorage.bondShares` (`BondCore.sol:31`)
  bondDebt               : AccountId → Nat  -- `BondCoreStorage.bondDebt` (`BondCore.sol:33`)
  lockedBond             : AccountId → Nat  -- `BondLockStorage.bondLock[no].amount` (`BondLock.sol:39, 73`)
  lockUntil              : AccountId → Nat  -- `BondLockStorage.bondLock[no].until` (`BondLock.sol:39, 83`)
  nonWithdrawnKeys       : AccountId → Nat  -- `MODULE.getNodeOperatorNonWithdrawnKeys` (`Accounting.sol:529`)
  distributedShares      : AccountId → Nat  -- `FeeDistributor.distributedShares` (`FeeDistributor.sol:36`)
  trackedOps             : List AccountId   -- Finite support of operators with non-zero `bondShares`
  bondToken              : TokenSpec        -- Canonical `stETH` (`specStEth`)

def sharesByEth (s : LidoCsmWorld) (eth : Nat) : Nat := if eth == 0 || s.totalPooledEther == 0 then 0 else (eth * s.totalStEthShares) / s.totalPooledEther
def ethByShares (s : LidoCsmWorld) (sh : Nat) : Nat := if sh == 0 || s.totalStEthShares == 0 then 0 else (sh * s.totalPooledEther) / s.totalStEthShares
def requiredBond (s : LidoCsmWorld) (no : AccountId) : Nat := s.nonWithdrawnKeys no * s.bondPerKey + s.lockedBond no + s.bondDebt no
def claimableBondShares (s : LidoCsmWorld) (no : AccountId) : Nat := s.bondShares no - sharesByEth s (requiredBond s no)

/-- Verbatim `BondCore._burnWithoutCreatingDebt` (`BondCore.sol:235-263`). -/
def applyBurn (s : LidoCsmWorld) (no : AccountId) (amount : Nat) : LidoCsmWorld × Nat :=
  let sharesToBurn := sharesByEth s amount
  if sharesToBurn == 0 then (s, 0)
  else
    let effective := min sharesToBurn (s.bondShares no)
    if effective == 0 then (s, amount)
    else
      let rawNotBurned := ethByShares s sharesToBurn - ethByShares s effective
      ({ s with bondShares := updSub s.bondShares no effective, totalBondShares := s.totalBondShares - effective, actualAccountingShares := s.actualAccountingShares - effective },
       if rawNotBurned > 0 && sharesByEth s rawNotBurned == 0 then 0 else rawNotBurned)

/-- Verbatim `BondCore._creditBondShares` + `_coverBondDebt` (`BondCore.sol:106-115, 265-273`). -/
def creditAndCoverDebt (s : LidoCsmWorld) (no : AccountId) (sh : Nat) : LidoCsmWorld :=
  if sh == 0 then s
  else
    let s1 : LidoCsmWorld := { s with bondShares := updAdd s.bondShares no sh, totalBondShares := s.totalBondShares + sh, actualAccountingShares := s.actualAccountingShares + sh, trackedOps := if no ∈ s.trackedOps then s.trackedOps else no :: s.trackedOps }
    if s1.bondDebt no == 0 then s1
    else let (s2, notBurnedDebt) := applyBurn s1 no (s1.bondDebt no); { s2 with bondDebt := updSet s2.bondDebt no notBurnedDebt }

/-! ### 3. Raw Subsystems (Zero Wrapper Guards) -/
inductive BondAction where | depositStEth (no : AccountId) (ethAmt : Nat) | claimRewardsStEth (no : AccountId) (requestedEth : Nat) | distributeFees (no : AccountId) (cumulativeFeeShares : Nat) | recoverStEthShares deriving DecidableEq, Repr
inductive PenaltyAction where | lockBond (no : AccountId) (amount : Nat) | settleLockedBond (no : AccountId) | penalize (no : AccountId) (amount : Nat) | processOracleReport (distributed rebate : Nat) | stEthRebase (newPooledEther : Nat) deriving DecidableEq, Repr

def stepBond (s : LidoCsmWorld) (act : BondAction) : RuntimeResult LidoCsmWorld :=
  match act with
  | .depositStEth no ethAmt => if s.paused then .error (.Revert "ResumedExpected") else .ok (creditAndCoverDebt s no (sharesByEth s ethAmt))
  | .claimRewardsStEth no requestedEth =>
      if s.paused then .error (.Revert "ResumedExpected")
      else
        let claimable := claimableBondShares s no
        let sharesToClaim := if requestedEth < ethByShares s claimable then sharesByEth s requestedEth else claimable
        if sharesToClaim == 0 then .error (.Revert "NothingToClaim")
        else .ok { s with bondShares := updSub s.bondShares no sharesToClaim, totalBondShares := s.totalBondShares - sharesToClaim, actualAccountingShares := s.actualAccountingShares - sharesToClaim }
  | .distributeFees no cumulativeFeeShares =>
      if s.paused then .error (.Revert "ResumedExpected")
      else if s.distributedShares no > cumulativeFeeShares then .error (.Revert "FeeSharesDecrease")
      else
        let delta := cumulativeFeeShares - s.distributedShares no
        if delta == 0 then .ok s else if s.totalClaimableShares < delta then .error (.Revert "NotEnoughShares")
        else .ok (creditAndCoverDebt { s with totalClaimableShares := s.totalClaimableShares - delta, actualFeeDistShares := s.actualFeeDistShares - delta, distributedShares := updSet s.distributedShares no cumulativeFeeShares } no delta)
  | .recoverStEthShares => .ok { s with actualAccountingShares := s.actualAccountingShares - (s.actualAccountingShares - s.totalBondShares) }

def stepPenalty (s : LidoCsmWorld) (act : PenaltyAction) : RuntimeResult LidoCsmWorld :=
  match act with
  | .lockBond no amount => if amount == 0 then .error (.Revert "InvalidBondLockAmount") else .ok { s with lockedBond := updSet s.lockedBond no (if s.lockUntil no > s.nowTs then amount + s.lockedBond no else amount), lockUntil := updSet s.lockUntil no (max (s.lockUntil no) (s.nowTs + s.bondLockPeriod)) }
  | .settleLockedBond no =>
      let locked := s.lockedBond no
      if locked == 0 then .ok s
      else if s.lockUntil no != 0 && s.lockUntil no ≤ s.nowTs then .ok { s with lockedBond := updSet s.lockedBond no 0, lockUntil := updSet s.lockUntil no 0 }
      else let (s1, notBurned) := applyBurn s no locked; .ok { s1 with bondDebt := updAdd s1.bondDebt no notBurned, lockedBond := updSet s1.lockedBond no 0, lockUntil := updSet s1.lockUntil no 0 }
  | .penalize no amount => let (s1, notBurned) := applyBurn s no amount; .ok { s1 with bondDebt := updAdd s1.bondDebt no notBurned }
  | .processOracleReport distributed rebate => if s.totalClaimableShares + distributed + rebate > s.actualFeeDistShares then .error (.Revert "InvalidShares") else .ok { s with totalClaimableShares := s.totalClaimableShares + distributed, actualFeeDistShares := s.actualFeeDistShares - rebate }
  | .stEthRebase newPooledEther => if newPooledEther == 0 then .error (.Revert "ZeroPooledEther") else .ok { s with totalPooledEther := newPooledEther }

/-! ### 4. Global Invariant & Wrapper-Free Composition -/
def LidoCsmGlobalInv (s : LidoCsmWorld) : Prop :=
  s.trackedOps.Nodup ∧ (∀ x, x ∉ s.trackedOps → s.bondShares x = 0) ∧ sumOps s.trackedOps s.bondShares = s.totalBondShares ∧
  s.totalBondShares ≤ s.actualAccountingShares ∧ s.totalClaimableShares ≤ s.actualFeeDistShares ∧
  s.totalPooledEther > 0 ∧ s.totalStEthShares > 0

def lidoCsmSystem (init : LidoCsmWorld → Prop) : EvmSystem LidoCsmWorld (Action2 BondAction PenaltyAction) :=
  compose2 init stepBond stepPenalty

private theorem debit_preserves_inv (s : LidoCsmWorld) (no d : Nat) (hInv : LidoCsmGlobalInv s) (hLe : d ≤ s.bondShares no) :
    LidoCsmGlobalInv { s with bondShares := updSub s.bondShares no d, totalBondShares := s.totalBondShares - d, actualAccountingShares := s.actualAccountingShares - d } := by
  rcases hInv with ⟨hnd, hsupp, hsum, hsolv, hfee, hP, hS⟩
  by_cases hm : no ∈ s.trackedOps
  · have hmem := mem_le_sumOps s.trackedOps s.bondShares no hm
    have hsub := sumOps_updSub_mem s.trackedOps s.bondShares no d hnd hm hLe
    refine ⟨hnd, fun x hx => ?_, by dsimp; omega, by dsimp; omega, hfee, hP, hS⟩
    dsimp at hx ⊢; rw [updSub_ne (fun he : x = no => hx (he ▸ hm))]; exact hsupp x hx
  · have h0 := hsupp no hm; have hd0 : d = 0 := by omega
    subst hd0; have hEq : updSub s.bondShares no 0 = s.bondShares := by funext x; simp only [updSub]; split <;> omega
    exact ⟨hnd, fun x hx => by dsimp; rw [hEq]; exact hsupp x hx, by dsimp; rw [hEq]; omega, by dsimp; omega, hfee, hP, hS⟩

private theorem applyBurn_preserves_inv (s : LidoCsmWorld) (no amount : Nat) (hInv : LidoCsmGlobalInv s) :
    LidoCsmGlobalInv (applyBurn s no amount).1 := by
  unfold applyBurn; dsimp only; split
  · exact hInv
  · split
    · exact hInv
    · exact debit_preserves_inv s no (min (sharesByEth s amount) (s.bondShares no)) hInv (Nat.min_le_right _ _)

private theorem creditAndCoverDebt_preserves_inv (s : LidoCsmWorld) (no sh : Nat) (hInv : LidoCsmGlobalInv s) :
    LidoCsmGlobalInv (creditAndCoverDebt s no sh) := by
  unfold creditAndCoverDebt; dsimp only; split
  · exact hInv
  · have hInv1 : LidoCsmGlobalInv { s with bondShares := updAdd s.bondShares no sh, totalBondShares := s.totalBondShares + sh, actualAccountingShares := s.actualAccountingShares + sh, trackedOps := if no ∈ s.trackedOps then s.trackedOps else no :: s.trackedOps } := by
      rcases hInv with ⟨hnd, hsupp, hsum, hsolv, hfee, hP, hS⟩
      by_cases hm : no ∈ s.trackedOps
      · simp only [hm, ↓reduceIte]; have hadd := sumOps_updAdd_mem s.trackedOps s.bondShares no sh hnd hm
        refine ⟨hnd, fun x hx => ?_, by dsimp; omega, by dsimp; omega, hfee, hP, hS⟩
        dsimp at hx ⊢; rw [updAdd_ne (fun he : x = no => hx (he ▸ hm))]; exact hsupp x hx
      · simp only [hm, ↓reduceIte]; have hnd' := List.nodup_cons.mpr ⟨hm, hnd⟩; have h0 := hsupp no hm
        have hc := sumOps_congr s.trackedOps (updAdd s.bondShares no sh) s.bondShares (fun x hx => updAdd_ne (fun he : x = no => hm (he ▸ hx)))
        refine ⟨hnd', fun x hx => ?_, ?_, by dsimp; omega, hfee, hP, hS⟩
        · dsimp at hx ⊢; rw [updAdd_ne (fun he : x = no => hx (he ▸ List.Mem.head _))]; exact hsupp x (fun hr => hx (List.Mem.tail _ hr))
        · simp only [sumOps, updAdd, beq_self_eq_true, ↓reduceIte, hc, h0]; omega
    split
    · exact hInv1
    · rcases applyBurn_preserves_inv _ no (s.bondDebt no) hInv1 with ⟨a, b, c, d, e, f, g⟩; exact ⟨a, b, c, d, e, f, g⟩

private theorem sharesByEth_le_of_lt_ethByShares (s : LidoCsmWorld) (r c : Nat) (hP : s.totalPooledEther > 0)
    (hlt : r < ethByShares s c) : sharesByEth s r ≤ c := by
  unfold sharesByEth; split
  · exact Nat.zero_le c
  · unfold ethByShares at hlt; split at hlt
    · omega
    · have h1 := Nat.le_trans (Nat.mul_le_mul_right s.totalStEthShares (show r + 1 ≤ (c * s.totalPooledEther) / s.totalStEthShares from hlt)) (Nat.div_mul_le_self (c * s.totalPooledEther) s.totalStEthShares)
      have h2 : r * s.totalStEthShares ≤ s.totalPooledEther * c := by
        have := Nat.mul_le_mul_right s.totalStEthShares (show r ≤ r + 1 by omega); rw [Nat.mul_comm s.totalPooledEther c]; omega
      exact (Nat.div_le_iff_le_mul_add_pred hP).2 (by omega)

theorem stepBond_preserves_inv (s : LidoCsmWorld) (act : BondAction) (s' : LidoCsmWorld) (hInv : LidoCsmGlobalInv s) (hStep : stepBond s act = .ok s') : LidoCsmGlobalInv s' := by
  cases act with
  | depositStEth no ethAmt => simp only [stepBond] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact creditAndCoverDebt_preserves_inv s no _ hInv
  | claimRewardsStEth no req =>
      simp only [stepBond] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hLe : (if req < ethByShares s (claimableBondShares s no) then sharesByEth s req else claimableBondShares s no) ≤ s.bondShares no := by
        split
        · rename_i hlt; exact Nat.le_trans (sharesByEth_le_of_lt_ethByShares s req _ hInv.2.2.2.2.2.1 hlt) (Nat.sub_le _ _)
        · exact Nat.sub_le _ _
      exact debit_preserves_inv s no _ hInv hLe
  | distributeFees no cum =>
      simp only [stepBond] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; split at hStep
      · injection hStep with hEq; subst hEq; exact hInv
      · rcases ite_err_eq_ok hStep with ⟨hEnough, hStep⟩; injection hStep with hEq; subst hEq
        have hInv1 : LidoCsmGlobalInv { s with totalClaimableShares := s.totalClaimableShares - (cum - s.distributedShares no), actualFeeDistShares := s.actualFeeDistShares - (cum - s.distributedShares no), distributedShares := updSet s.distributedShares no cum } := by
          rcases hInv with ⟨hnd, hsupp, hsum, hsolv, hfee, hP, hS⟩; exact ⟨hnd, hsupp, hsum, hsolv, by dsimp; omega, hP, hS⟩
        exact creditAndCoverDebt_preserves_inv _ no _ hInv1
  | recoverStEthShares => simp only [stepBond] at hStep; injection hStep with hEq; subst hEq; rcases hInv with ⟨hnd, hsupp, hsum, hsolv, hfee, hP, hS⟩; exact ⟨hnd, hsupp, hsum, by dsimp; omega, hfee, hP, hS⟩

theorem stepPenalty_preserves_inv (s : LidoCsmWorld) (act : PenaltyAction) (s' : LidoCsmWorld) (hInv : LidoCsmGlobalInv s) (hStep : stepPenalty s act = .ok s') : LidoCsmGlobalInv s' := by
  cases act with
  | lockBond no amt => simp only [stepPenalty] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; rcases hInv with ⟨a, b, c, d, e, f, g⟩; exact ⟨a, b, c, d, e, f, g⟩
  | settleLockedBond no =>
      simp only [stepPenalty] at hStep; split at hStep
      · injection hStep with hEq; subst hEq; exact hInv
      · split at hStep
        · injection hStep with hEq; subst hEq; rcases hInv with ⟨a, b, c, d, e, f, g⟩; exact ⟨a, b, c, d, e, f, g⟩
        · injection hStep with hEq; subst hEq; rcases applyBurn_preserves_inv s no (s.lockedBond no) hInv with ⟨a, b, c, d, e, f, g⟩; exact ⟨a, b, c, d, e, f, g⟩
  | penalize no amt => simp only [stepPenalty] at hStep; injection hStep with hEq; subst hEq; rcases applyBurn_preserves_inv s no amt hInv with ⟨a, b, c, d, e, f, g⟩; exact ⟨a, b, c, d, e, f, g⟩
  | processOracleReport dist reb => simp only [stepPenalty] at hStep; rcases ite_err_eq_ok hStep with ⟨hBound, hStep⟩; injection hStep with hEq; subst hEq; rcases hInv with ⟨hnd, hsupp, hsum, hsolv, hfee, hP, hS⟩; exact ⟨hnd, hsupp, hsum, hsolv, by dsimp; omega, hP, hS⟩
  | stEthRebase newP => simp only [stepPenalty] at hStep; rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩; injection hStep with hEq; subst hEq; rcases hInv with ⟨hnd, hsupp, hsum, hsolv, hfee, _, hS⟩; exact ⟨hnd, hsupp, hsum, hsolv, hfee, (by dsimp; simp only [beq_iff_eq] at hNz; omega), hS⟩

/-- **Lido CSM Share Conservation & Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem lido_csm_solvency_inductive (init : LidoCsmWorld → Prop) (hInit : ∀ s, init s → LidoCsmGlobalInv s) :
    ∀ s, Reachable (lidoCsmSystem init) s → LidoCsmGlobalInv s :=
  compose2_inductive_invariant init LidoCsmGlobalInv stepBond stepPenalty hInit stepBond_preserves_inv stepPenalty_preserves_inv

/-! ### 5. Machine-Checked Counterexample (Negative stETH Rebase + Unbacked Penalty Debt Seam) -/
def witnessCsmState : LidoCsmWorld := {
  totalBondShares := 2 * WAD, actualAccountingShares := 2 * WAD, totalClaimableShares := 0, actualFeeDistShares := 10 * WAD,
  totalPooledEther := 1000 * WAD, totalStEthShares := 1000 * WAD, bondPerKey := 2 * WAD, bondLockPeriod := 86400, nowTs := 1000,
  paused := false, bondShares := fun n => if n == 1 then 2 * WAD else 0, bondDebt := fun _ => 0, lockedBond := fun _ => 0,
  lockUntil := fun _ => 0, nonWithdrawnKeys := fun n => if n == 1 then 1 else 0, distributedShares := fun _ => 0,
  trackedOps := [1], bondToken := specStEth }

theorem witnessCsmState_valid : LidoCsmGlobalInv witnessCsmState := by
  refine ⟨by decide, fun x hx => ?_, by decide, by decide, by decide, by decide, by decide⟩
  have hne : x ≠ 1 := fun h => hx (h ▸ List.Mem.head _); simp [witnessCsmState, hne]

/-- **Counterexample**: 20% negative stETH rebase drops operator 1's bond (`1.6 ETH < 2.0 ETH`, `CSModule.sol:95-98`);
    `settleLockedBond` (`Accounting.sol:311-326`, `BondCore.sol:184-187`) zeros `bondShares 1 = 0` and creates
    unbacked `bondDebt 1 = 0.4 ETH > 0` socialized across Lido stETH holders despite `LidoCsmGlobalInv` holding. -/
theorem counterexample_lido_csm_negative_rebase_unbacked_penalty_debt :
    ∃ s1 s2 s3,
      stepPenalty witnessCsmState (.stEthRebase (800 * WAD)) = .ok s1 ∧ ethByShares s1 (s1.bondShares 1) < requiredBond s1 1 ∧
      stepPenalty s1 (.lockBond 1 (2 * WAD)) = .ok s2 ∧ stepPenalty s2 (.settleLockedBond 1) = .ok s3 ∧
      LidoCsmGlobalInv s3 ∧ s3.bondShares 1 = 0 ∧ s3.bondDebt 1 = 4 * 10 ^ 17 := by
  let s1 : LidoCsmWorld := { witnessCsmState with totalPooledEther := 800 * WAD }
  let s2 : LidoCsmWorld := { s1 with lockedBond := updSet s1.lockedBond 1 (2 * WAD), lockUntil := updSet s1.lockUntil 1 (1000 + 86400) }
  let s3 : LidoCsmWorld := { (applyBurn s2 1 (2 * WAD)).1 with bondDebt := updAdd (applyBurn s2 1 (2 * WAD)).1.bondDebt 1 (applyBurn s2 1 (2 * WAD)).2, lockedBond := updSet (applyBurn s2 1 (2 * WAD)).1.lockedBond 1 0, lockUntil := updSet (applyBurn s2 1 (2 * WAD)).1.lockUntil 1 0 }
  have h1 : stepPenalty witnessCsmState (.stEthRebase (800 * WAD)) = .ok s1 := by simp [stepPenalty, witnessCsmState, s1, WAD]
  have h2 : stepPenalty s1 (.lockBond 1 (2 * WAD)) = .ok s2 := by simp [stepPenalty, s1, s2, witnessCsmState, WAD]
  have h3 : stepPenalty s2 (.settleLockedBond 1) = .ok s3 := by simp [stepPenalty, s2, s3, s1, witnessCsmState, updSet, WAD]
  have hInv3 := stepPenalty_preserves_inv _ _ _ (stepPenalty_preserves_inv _ _ _ (stepPenalty_preserves_inv _ _ _ witnessCsmState_valid h1) h2) h3
  refine ⟨s1, s2, s3, h1, ?_, h2, h3, hInv3, ?_, ?_⟩
  · unfold ethByShares requiredBond; simp [s1, witnessCsmState, WAD]
  · simp [s3, s2, s1, applyBurn, sharesByEth, updSub, witnessCsmState, WAD]
  · simp [s3, s2, s1, applyBurn, sharesByEth, ethByShares, updAdd, witnessCsmState, WAD]

end Evm.Protocols.LidoCsm
