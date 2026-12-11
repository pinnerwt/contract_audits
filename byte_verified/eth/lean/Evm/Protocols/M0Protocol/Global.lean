/-
  Evm/Protocols/M0Protocol/Global.lean — Formal Verification of M^0 (`M` Stablecoin Protocol)
  Audited Solidity (`/home/pgi/trading/audits/evm-next45/m0/src/`):
    `MToken.sol` (45-66, 91-182, 191-445), `MinterGateway.sol` (48-134, 177-377, 468-565, 730-865, 923-944, 1060-1070),
    `abstract/ContinuousIndexing.sol` (17-49, 63-114), `libs/ContinuousIndexingMath.sol` (15-82).
  Composes raw subsystems (`stepToken` + `stepMinter`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.M0Protocol
open Evm.Vm Evm.Runtime

inductive M0Account where | alice | bob | minter | ttgVault deriving DecidableEq, Repr, Inhabited
def M0Account.toAddr : M0Account → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .minter => addr 0x3197 | .ttgVault => addr 0x7760
def EXP_SCALED_ONE : Nat := 10 ^ 12 -- `ContinuousIndexingMath.sol:21`
def BPS_ONE        : Nat := 10_000  -- `MinterGateway.sol:85` (`ONE`)
def MAX_MINT_RATIO : Nat := 65_000  -- `MinterGateway.sol:88` (650%)

/-- Global M^0 protocol state (`MToken` + `MinterGateway`). -/
structure M0World where
  totalNonEarningSupply         : Nat              -- `MToken.sol:59`
  principalOfTotalEarningSupply : Nat              -- `MToken.sol:62`
  earnerIndex                   : Nat              -- `ContinuousIndexing.sol:17`, `MToken.sol:167-182`
  minterCollateral              : Nat              -- `MinterGateway.sol:72`
  minterOwedM                   : Nat              -- `MinterGateway.sol:127, 527-534`
  minterRatioBps                : Nat              -- `MinterGateway.sol:674-677`
  pendingMintAmount             : Nat              -- `MinterGateway.sol:54, 124`
  pendingMintDest               : M0Account        -- `MinterGateway.sol:52, 124`
  userBalance                   : M0Account → Nat  -- `MToken.sol:47, 65` (present or principal)
  isEarner                      : M0Account → Bool -- `MToken.sol:46, 65`

def updBal (f : M0Account → Nat) (a : M0Account) (v : Nat) : M0Account → Nat := fun x => if x == a then v else f x
def updBool (f : M0Account → Bool) (a : M0Account) (b : Bool) : M0Account → Bool := fun x => if x == a then b else f x
def sumNonEarning (bal : M0Account → Nat) (earn : M0Account → Bool) : Nat :=
  (if earn .alice then 0 else bal .alice) + (if earn .bob then 0 else bal .bob) +
  (if earn .minter then 0 else bal .minter) + (if earn .ttgVault then 0 else bal .ttgVault)
def sumEarning (bal : M0Account → Nat) (earn : M0Account → Bool) : Nat :=
  (if earn .alice then bal .alice else 0) + (if earn .bob then bal .bob else 0) +
  (if earn .minter then bal .minter else 0) + (if earn .ttgVault then bal .ttgVault else 0)
def divideDown   (x index : Nat) : Nat := (x * EXP_SCALED_ONE) / index             -- `ContinuousIndexingMath.sol:34-45`
def divideUp     (x index : Nat) : Nat := (x * EXP_SCALED_ONE + index - 1) / index -- `ContinuousIndexingMath.sol:51-62`
def multiplyDown (p index : Nat) : Nat := (p * index) / EXP_SCALED_ONE             -- `ContinuousIndexingMath.sol:68-72`
def balanceOf (s : M0World) (a : M0Account) : Nat := if s.isEarner a then multiplyDown (s.userBalance a) s.earnerIndex else s.userBalance a -- `MToken.sol:152-159`
def principalBalanceOf (s : M0World) (a : M0Account) : Nat := if s.isEarner a then s.userBalance a else 0 -- `MToken.sol:144-149`
def totalEarningSupply (s : M0World) : Nat := multiplyDown s.principalOfTotalEarningSupply s.earnerIndex  -- `MToken.sol:132-134`
def totalSupply (s : M0World) : Nat := s.totalNonEarningSupply + totalEarningSupply s                     -- `MToken.sol:137-141`
def maxAllowedOwedM (s : M0World) : Nat := (s.minterCollateral * s.minterRatioBps) / BPS_ONE              -- `MinterGateway.sol:537-542`

inductive TokenAction where
  | startEarning (caller : M0Account) | stopEarning (caller : M0Account)
  | transfer (sender recipient : M0Account) (amount : Nat) | accrueEarnerIndex (newIndex : Nat)
  deriving DecidableEq, Repr
inductive MinterAction where
  | proposeMint (amount : Nat) (dest : M0Account) | mintM
  | burnM (caller : M0Account) (amount : Nat) | updateCollateral (newCollateral : Nat) | penalize (penaltyBps : Nat)
  deriving DecidableEq, Repr

def stepToken (s : M0World) (act : TokenAction) : RuntimeResult M0World :=
  match act with
  | .startEarning caller => -- `MToken.sol:101-105, 271-297`
      if s.isEarner caller then .ok s
      else let amt := s.userBalance caller; let p := divideDown amt s.earnerIndex
           .ok { s with isEarner := updBool s.isEarner caller true, userBalance := updBal s.userBalance caller p
                        totalNonEarningSupply := s.totalNonEarningSupply - amt, principalOfTotalEarningSupply := s.principalOfTotalEarningSupply + p }
  | .stopEarning caller => -- `MToken.sol:108-117, 303-327`
      if !s.isEarner caller then .ok s
      else let p := s.userBalance caller; let amt := multiplyDown p s.earnerIndex
           .ok { s with isEarner := updBool s.isEarner caller false, userBalance := updBal s.userBalance caller amt
                        totalNonEarningSupply := s.totalNonEarningSupply + amt, principalOfTotalEarningSupply := s.principalOfTotalEarningSupply - p }
  | .transfer sender recipient amount => -- `MToken.sol:369-422`
      if s.isEarner sender == s.isEarner recipient then
        let delta := if s.isEarner sender then divideUp amount s.earnerIndex else amount
        if s.userBalance sender < delta then .error .InsufficientBalance
        else if sender == recipient then .ok s
        else let b1 := updBal s.userBalance sender (s.userBalance sender - delta)
             .ok { s with userBalance := updBal b1 recipient (b1 recipient + delta) }
      else if s.isEarner sender then
        let p := divideUp amount s.earnerIndex
        if s.userBalance sender < p then .error .InsufficientBalance
        else let b1 := updBal s.userBalance sender (s.userBalance sender - p)
             .ok { s with userBalance := updBal b1 recipient (b1 recipient + amount)
                          principalOfTotalEarningSupply := s.principalOfTotalEarningSupply - p, totalNonEarningSupply := s.totalNonEarningSupply + amount }
      else
        let p := divideDown amount s.earnerIndex
        if s.userBalance sender < amount then .error .InsufficientBalance
        else let b1 := updBal s.userBalance sender (s.userBalance sender - amount)
             .ok { s with userBalance := updBal b1 recipient (b1 recipient + p)
                          totalNonEarningSupply := s.totalNonEarningSupply - amount, principalOfTotalEarningSupply := s.principalOfTotalEarningSupply + p }
  | .accrueEarnerIndex newIndex => -- `ContinuousIndexing.sol:36-49`, `MToken.sol:167-182`
      if newIndex < s.earnerIndex then .error (.Revert "NonMonotonicIndex") else .ok { s with earnerIndex := newIndex }

def stepMinter (s : M0World) (act : MinterAction) : RuntimeResult M0World :=
  match act with
  | .proposeMint amount dest => -- `MinterGateway.sol:250-268, 1060-1070`
      if amount == 0 then .error (.Revert "ZeroMintAmount")
      else if s.minterOwedM + amount > maxAllowedOwedM s then .error (.Revert "Undercollateralized")
      else .ok { s with pendingMintAmount := amount, pendingMintDest := dest }
  | .mintM => -- `MinterGateway.sol:271-329`, `MToken.sol:236-265`
      let amount := s.pendingMintAmount; let dest := s.pendingMintDest
      if amount == 0 then .error (.Revert "InvalidMintProposal")
      else if s.minterOwedM + amount > maxAllowedOwedM s then .error (.Revert "Undercollateralized")
      else if s.isEarner dest then
        let p := divideDown amount s.earnerIndex
        .ok { s with pendingMintAmount := 0, minterOwedM := s.minterOwedM + amount
                     userBalance := updBal s.userBalance dest (s.userBalance dest + p), principalOfTotalEarningSupply := s.principalOfTotalEarningSupply + p }
      else .ok { s with pendingMintAmount := 0, minterOwedM := s.minterOwedM + amount
                        userBalance := updBal s.userBalance dest (s.userBalance dest + amount), totalNonEarningSupply := s.totalNonEarningSupply + amount }
  | .burnM caller amount => -- `MinterGateway.sol:332-377, 850-865`, `MToken.sol:217-229`
      let repay := Nat.min s.minterOwedM amount
      if amount == 0 || repay == 0 then .error (.Revert "ZeroBurnAmount")
      else if s.isEarner caller then
        let p := divideUp repay s.earnerIndex
        if s.userBalance caller < p then .error .InsufficientBalance
        else .ok { s with minterOwedM := s.minterOwedM - repay, userBalance := updBal s.userBalance caller (s.userBalance caller - p)
                          principalOfTotalEarningSupply := s.principalOfTotalEarningSupply - p }
      else if s.userBalance caller < repay then .error .InsufficientBalance
      else .ok { s with minterOwedM := s.minterOwedM - repay, userBalance := updBal s.userBalance caller (s.userBalance caller - repay)
                        totalNonEarningSupply := s.totalNonEarningSupply - repay }
  | .updateCollateral newCollateral => .ok { s with minterCollateral := newCollateral } -- `MinterGateway.sol:177-220, 923-944`
  | .penalize penaltyBps => -- `MinterGateway.sol:730-756, 792-840`
      if s.minterOwedM ≤ maxAllowedOwedM s then .ok s
      else .ok { s with minterOwedM := s.minterOwedM + ((s.minterOwedM - maxAllowedOwedM s) * penaltyBps) / BPS_ONE }

def M0GlobalInv (s : M0World) : Prop :=
  s.earnerIndex ≥ EXP_SCALED_ONE ∧ s.minterRatioBps ≤ MAX_MINT_RATIO ∧
  sumNonEarning s.userBalance s.isEarner = s.totalNonEarningSupply ∧
  sumEarning s.userBalance s.isEarner = s.principalOfTotalEarningSupply

def m0System (init : M0World → Prop) : EvmSystem M0World (Action2 TokenAction MinterAction) := compose2 init stepToken stepMinter

private theorem sum_upd_ne (bal : M0Account → Nat) (earn : M0Account → Bool) (a : M0Account) (v : Nat) (h : earn a = false) :
    sumNonEarning (updBal bal a v) earn + bal a = sumNonEarning bal earn + v ∧ sumEarning (updBal bal a v) earn = sumEarning bal earn ∧ bal a ≤ sumNonEarning bal earn := by
  cases a <;> simp [sumNonEarning, sumEarning, updBal, h] <;> omega
private theorem sum_upd_e (bal : M0Account → Nat) (earn : M0Account → Bool) (a : M0Account) (v : Nat) (h : earn a = true) :
    sumEarning (updBal bal a v) earn + bal a = sumEarning bal earn + v ∧ sumNonEarning (updBal bal a v) earn = sumNonEarning bal earn ∧ bal a ≤ sumEarning bal earn := by
  cases a <;> simp [sumNonEarning, sumEarning, updBal, h] <;> omega
private theorem sum_start (bal : M0Account → Nat) (earn : M0Account → Bool) (a : M0Account) (v : Nat) (h : earn a = false) :
    sumNonEarning (updBal bal a v) (updBool earn a true) + bal a = sumNonEarning bal earn ∧ sumEarning (updBal bal a v) (updBool earn a true) = sumEarning bal earn + v ∧ bal a ≤ sumNonEarning bal earn := by
  cases a <;> simp [sumNonEarning, sumEarning, updBal, updBool, h] <;> omega
private theorem sum_stop (bal : M0Account → Nat) (earn : M0Account → Bool) (a : M0Account) (v : Nat) (h : earn a = true) :
    sumNonEarning (updBal bal a v) (updBool earn a false) = sumNonEarning bal earn + v ∧ sumEarning (updBal bal a v) (updBool earn a false) + bal a = sumEarning bal earn ∧ bal a ≤ sumEarning bal earn := by
  cases a <;> simp [sumNonEarning, sumEarning, updBal, updBool, h] <;> omega

theorem stepToken_preserves_inv (s : M0World) (act : TokenAction) (s' : M0World)
    (hInv : M0GlobalInv s) (hStep : stepToken s act = .ok s') : M0GlobalInv s' := by
  rcases hInv with ⟨hIdx, hRat, hNE, hE⟩
  cases act with
  | startEarning caller =>
      simp only [stepToken] at hStep; cases hC : s.isEarner caller <;> simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep <;> (injection hStep with hEq; subst hEq)
      · have ⟨h1, h2, hLe⟩ := sum_start s.userBalance s.isEarner caller (divideDown (s.userBalance caller) s.earnerIndex) hC
        simp only [M0GlobalInv]; exact ⟨hIdx, hRat, by omega, by omega⟩
      · exact ⟨hIdx, hRat, hNE, hE⟩
  | stopEarning caller =>
      simp only [stepToken] at hStep; cases hC : s.isEarner caller <;> simp only [hC, Bool.not_false, Bool.not_true, ↓reduceIte] at hStep <;> (injection hStep with hEq; subst hEq)
      · exact ⟨hIdx, hRat, hNE, hE⟩
      · have ⟨h1, h2, hLe⟩ := sum_stop s.userBalance s.isEarner caller (multiplyDown (s.userBalance caller) s.earnerIndex) hC
        simp only [M0GlobalInv]; exact ⟨hIdx, hRat, by omega, by omega⟩
  | transfer sender recipient amount =>
      simp only [stepToken] at hStep
      cases hS : s.isEarner sender <;> cases hR : s.isEarner recipient <;> simp only [hS, hR, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hStep
      · rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
        by_cases hEqAcc : sender = recipient
        · simp [hEqAcc] at hStep; subst hStep; exact ⟨hIdx, hRat, hNE, hE⟩
        · simp [hEqAcc] at hStep; subst hStep; simp only [M0GlobalInv]
          have ⟨h1, h2, _⟩ := sum_upd_ne s.userBalance s.isEarner sender (s.userBalance sender - amount) hS
          have ⟨h3, h4, _⟩ := sum_upd_ne (updBal s.userBalance sender (s.userBalance sender - amount)) s.isEarner recipient (updBal s.userBalance sender (s.userBalance sender - amount) recipient + amount) hR
          exact ⟨hIdx, hRat, by omega, by omega⟩
      · rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; simp only [M0GlobalInv]
        have ⟨h1, h2, hLe⟩ := sum_upd_ne s.userBalance s.isEarner sender (s.userBalance sender - amount) hS
        have ⟨h3, h4, _⟩ := sum_upd_e (updBal s.userBalance sender (s.userBalance sender - amount)) s.isEarner recipient (updBal s.userBalance sender (s.userBalance sender - amount) recipient + divideDown amount s.earnerIndex) hR
        exact ⟨hIdx, hRat, by omega, by omega⟩
      · rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; simp only [M0GlobalInv]
        have ⟨h1, h2, hLe⟩ := sum_upd_e s.userBalance s.isEarner sender (s.userBalance sender - divideUp amount s.earnerIndex) hS
        have ⟨h3, h4, _⟩ := sum_upd_ne (updBal s.userBalance sender (s.userBalance sender - divideUp amount s.earnerIndex)) s.isEarner recipient (updBal s.userBalance sender (s.userBalance sender - divideUp amount s.earnerIndex) recipient + amount) hR
        exact ⟨hIdx, hRat, by omega, by omega⟩
      · rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
        by_cases hEqAcc : sender = recipient
        · simp [hEqAcc] at hStep; subst hStep; exact ⟨hIdx, hRat, hNE, hE⟩
        · simp [hEqAcc] at hStep; subst hStep; simp only [M0GlobalInv]
          have ⟨h1, h2, _⟩ := sum_upd_e s.userBalance s.isEarner sender (s.userBalance sender - divideUp amount s.earnerIndex) hS
          have ⟨h3, h4, _⟩ := sum_upd_e (updBal s.userBalance sender (s.userBalance sender - divideUp amount s.earnerIndex)) s.isEarner recipient (updBal s.userBalance sender (s.userBalance sender - divideUp amount s.earnerIndex) recipient + divideUp amount s.earnerIndex) hR
          exact ⟨hIdx, hRat, by omega, by omega⟩
  | accrueEarnerIndex newIndex =>
      simp only [stepToken] at hStep; rcases ite_err_eq_ok hStep with ⟨hGe, hStep⟩
      injection hStep with hEq; subst hEq; simp only [M0GlobalInv]; exact ⟨by omega, hRat, hNE, hE⟩

theorem stepMinter_preserves_inv (s : M0World) (act : MinterAction) (s' : M0World)
    (hInv : M0GlobalInv s) (hStep : stepMinter s act = .ok s') : M0GlobalInv s' := by
  rcases hInv with ⟨hIdx, hRat, hNE, hE⟩
  cases act with
  | proposeMint amount dest =>
      simp only [stepMinter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hIdx, hRat, hNE, hE⟩
  | mintM =>
      simp only [stepMinter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hD : s.isEarner s.pendingMintDest <;> simp only [hD, Bool.false_eq_true, ↓reduceIte] at hStep <;> (injection hStep with hEq; subst hEq; simp only [M0GlobalInv])
      · have ⟨h1, h2, _⟩ := sum_upd_ne s.userBalance s.isEarner s.pendingMintDest (s.userBalance s.pendingMintDest + s.pendingMintAmount) hD
        exact ⟨hIdx, hRat, by omega, by omega⟩
      · have ⟨h1, h2, _⟩ := sum_upd_e s.userBalance s.isEarner s.pendingMintDest (s.userBalance s.pendingMintDest + divideDown s.pendingMintAmount s.earnerIndex) hD
        exact ⟨hIdx, hRat, by omega, by omega⟩
  | burnM caller amount =>
      simp only [stepMinter] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hC : s.isEarner caller <;> simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep <;> (rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq; simp only [M0GlobalInv])
      · have ⟨h1, h2, hLe⟩ := sum_upd_ne s.userBalance s.isEarner caller (s.userBalance caller - Nat.min s.minterOwedM amount) hC
        exact ⟨hIdx, hRat, by omega, by omega⟩
      · have ⟨h1, h2, hLe⟩ := sum_upd_e s.userBalance s.isEarner caller (s.userBalance caller - divideUp (Nat.min s.minterOwedM amount) s.earnerIndex) hC
        exact ⟨hIdx, hRat, by omega, by omega⟩
  | updateCollateral newCollateral => simp only [stepMinter] at hStep; injection hStep with hEq; subst hEq; exact ⟨hIdx, hRat, hNE, hE⟩
  | penalize penaltyBps =>
      simp only [stepMinter] at hStep
      by_cases hOk : s.minterOwedM ≤ maxAllowedOwedM s <;> (simp [hOk] at hStep; subst hStep; exact ⟨hIdx, hRat, hNE, hE⟩)

/-- **Inductive Earning / Non-Earning Supply Conservation Theorem**. -/
theorem m0_supply_conservation_inductive (init : M0World → Prop) (hInit : ∀ s, init s → M0GlobalInv s) :
    ∀ s, Reachable (m0System init) s → M0GlobalInv s :=
  compose2_inductive_invariant init M0GlobalInv stepToken stepMinter hInit stepToken_preserves_inv stepMinter_preserves_inv
def witnessM0State : M0World := {
  totalNonEarningSupply := 10, principalOfTotalEarningSupply := 0, earnerIndex := 1_500_000_000_000
  minterCollateral := 1_000_000, minterOwedM := 900_000, minterRatioBps := 9_900, pendingMintAmount := 0
  pendingMintDest := .alice, userBalance := fun a => if a == .alice then 10 else 0, isEarner := fun _ => false }
def witnessS1 : M0World := { witnessM0State with
  isEarner := updBool witnessM0State.isEarner .alice true
  userBalance := updBal witnessM0State.userBalance .alice (divideDown (witnessM0State.userBalance .alice) witnessM0State.earnerIndex)
  totalNonEarningSupply := witnessM0State.totalNonEarningSupply - witnessM0State.userBalance .alice
  principalOfTotalEarningSupply := witnessM0State.principalOfTotalEarningSupply + divideDown (witnessM0State.userBalance .alice) witnessM0State.earnerIndex }
def witnessS2 : M0World := { witnessS1 with
  isEarner := updBool witnessS1.isEarner .alice false
  userBalance := updBal witnessS1.userBalance .alice (multiplyDown (witnessS1.userBalance .alice) witnessS1.earnerIndex)
  totalNonEarningSupply := witnessS1.totalNonEarningSupply + multiplyDown (witnessS1.userBalance .alice) witnessS1.earnerIndex
  principalOfTotalEarningSupply := witnessS1.principalOfTotalEarningSupply - witnessS1.userBalance .alice }
def witnessM1 : M0World := { witnessM0State with minterCollateral := 800_000 }
def witnessM2 : M0World := { witnessM1 with minterOwedM := witnessM1.minterOwedM + ((witnessM1.minterOwedM - maxAllowedOwedM witnessM1) * 500) / BPS_ONE }
theorem witnessM0State_valid : M0GlobalInv witnessM0State := ⟨by decide, by decide, by decide, by decide⟩
/-- **Real Seam / Counterexample Theorem** (`MToken.sol:287, 317`, `MinterGateway.sol:215, 259, 738, 826-829`). -/
theorem counterexample_m0_earner_rounding_and_minter_seam :
    M0GlobalInv witnessM0State ∧
    (∃ s1 s2, stepToken witnessM0State (.startEarning .alice) = .ok s1 ∧ stepToken s1 (.stopEarning .alice) = .ok s2 ∧
      M0GlobalInv s2 ∧ balanceOf s2 .alice < balanceOf witnessM0State .alice) ∧
    (∃ m1 m2, stepMinter witnessM0State (.updateCollateral 800_000) = .ok m1 ∧ M0GlobalInv m1 ∧
      m1.minterOwedM > maxAllowedOwedM m1 ∧ stepMinter m1 (.proposeMint 1 .alice) = .error (.Revert "Undercollateralized") ∧
      stepMinter m1 (.penalize 500) = .ok m2 ∧ M0GlobalInv m2 ∧ m2.minterOwedM > m1.minterOwedM) := by
  have hS1 : stepToken witnessM0State (.startEarning .alice) = .ok witnessS1 := rfl
  have hS2 : stepToken witnessS1 (.stopEarning .alice) = .ok witnessS2 := rfl
  have hM1 : stepMinter witnessM0State (.updateCollateral 800_000) = .ok witnessM1 := rfl
  have hM2 : stepMinter witnessM1 (.penalize 500) = .ok witnessM2 := rfl
  exact ⟨witnessM0State_valid,
    ⟨witnessS1, witnessS2, hS1, hS2, stepToken_preserves_inv _ _ _ (stepToken_preserves_inv _ _ _ witnessM0State_valid hS1) hS2, by decide⟩,
    ⟨witnessM1, witnessM2, hM1, stepMinter_preserves_inv _ _ _ witnessM0State_valid hM1, by decide, rfl, hM2,
      stepMinter_preserves_inv _ _ _ (stepMinter_preserves_inv _ _ _ witnessM0State_valid hM1) hM2, by decide⟩⟩
end Evm.Protocols.M0Protocol
