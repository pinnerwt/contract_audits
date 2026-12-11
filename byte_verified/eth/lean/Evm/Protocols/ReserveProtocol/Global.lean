/-
  Evm/Protocols/ReserveProtocol/Global.lean — Formal Verification of Reserve Protocol (`RTokens`)
  (`p1/RToken.sol` + `p1/BackingManager.sol` + `p1/StRSR.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/reserve/contracts/`):
    - `p1/RToken.sol`: `basketsNeeded` (`L56`), `issue`/`issueTo` (`L93-158`), `redeem`/`redeemTo` (`L163-231`),
      `melt` (`L391-397`), `setBasketsNeeded` (`L424-442`), `_scaleUp` (`L584-598`), `_scaleDown` (`L609-617`)
    - `p1/BackingManager.sol`: `rebalance` (`L108-177`, `seizeRSR` `L164-167`, haircut `L173-176`),
      `compromiseBasketsNeeded` (`L312-316`)
    - `p1/StRSR.sol`: `stake` (`L229-240`), `seizeRSR` (`L436-493`), `exchangeRate` (`L524-527`),
      `beginEra` (`L695-702`), `mintStakes` (`L746-760`)
  Composes raw `stepIssueRedeem` + `stepRebalanceSeize` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.ReserveProtocol
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive ReserveAccount where | alice | bob | furnace deriving DecidableEq, Repr, Inhabited
def FIX_ONE : Nat := 10 ^ 18  -- D18 fixed-point scale (`RToken.sol:22`, `StRSR.sol:68`)
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Global Reserve Protocol state (`RToken.sol:56`, `BackingManager.sol:129`, `StRSR.sol:64-65`). -/
structure ReserveWorld where
  rTokenSupply        : Nat                   -- `RToken.totalSupply()` (`RToken.sol:121, 597, 616`)
  basketsNeeded       : Nat                   -- `RToken.basketsNeeded` (`RToken.sol:56`)
  basketBacking       : Nat                   -- `BasketHandler.basketsHeldBy(backingManager).bottom` (`BackingManager.sol:129`)
  stRsrBacking        : Nat                   -- `StRSR.stakeRSR` (`StRSR.sol:65`)
  stRsrShares         : Nat                   -- `StRSR.totalStakes` (`StRSR.sol:64`)
  paused              : Bool                  -- `Main.tradingPausedOrFrozen` (`RToken.sol:106, 425`)
  collateralDefaulted : Bool                  -- `BasketHandler` collateral default flag (`RToken.sol:120`)
  userRToken          : ReserveAccount → Nat  -- `RToken.balanceOf(account)` (`RToken.sol:198`)

def sumAcc (f : ReserveAccount → Nat) : Nat := f .alice + f .bob + f .furnace
def updAcc (f : ReserveAccount → Nat) (a : ReserveAccount) (v : Nat) : ReserveAccount → Nat :=
  fun x => if x == a then v else f x
/-- `StRSR.exchangeRate()` (`StRSR.sol:524-527`): `D18{qRSR/qStRSR}`. -/
def stRsrExchangeRate (s : ReserveWorld) : Nat :=
  if s.stRsrShares == 0 then FIX_ONE else (s.stRsrBacking * FIX_ONE) / s.stRsrShares
/-- `RToken` basket exchange rate `D18{BU/rTok}` (`RToken.sol:55, 437`). -/
def rTokenBasketRate (s : ReserveWorld) : Nat :=
  if s.rTokenSupply == 0 then FIX_ONE else (s.basketsNeeded * FIX_ONE) / s.rTokenSupply

inductive IssueRedeemAction where
  | issue  (u : ReserveAccount) (amount : Nat)  -- `RToken.sol:93-158, 584-598`
  | redeem (u : ReserveAccount) (amount : Nat)  -- `RToken.sol:163-231, 609-617`
  | melt   (amount : Nat)                       -- `RToken.sol:391-397`
  deriving DecidableEq, Repr

inductive RebalanceSeizeAction where
  | stakeRSR          (rsrAmt : Nat)                     -- `StRSR.sol:229-240, 746-760`
  | collateralDefault (backingLoss : Nat)                -- collateral default drops `basketsHeld`
  | rebalanceSeizeRSR (seizeAmt recoveredBaskets : Nat)  -- `BackingManager.sol:164-167`, `StRSR.sol:436-493`
  | rebalanceHaircut                                     -- `BackingManager.sol:173-176, 312-316`, `RToken.sol:424-442`
  deriving DecidableEq, Repr

/-- Subsystem A: raw `RToken` issuance, redemption, and furnace melting (`RToken.sol:93-231, 391-397`). -/
def stepIssueRedeem (s : ReserveWorld) (act : IssueRedeemAction) : RuntimeResult ReserveWorld :=
  match act with
  | .issue u amount =>
      if s.paused then .error (.Revert "paused or frozen")                         -- `RToken.sol:106`
      else if amount == 0 then .error (.Revert "Cannot issue zero")                -- `RToken.sol:109`
      else if s.collateralDefaulted then .error (.Revert "basket not ready")       -- `RToken.sol:120`
      else if s.rTokenSupply > 0 && s.basketsNeeded == 0 then .error (.Revert "0 baskets")
      else
        let amtBaskets := if s.rTokenSupply == 0 then amount else ceilDiv (s.basketsNeeded * amount) s.rTokenSupply
        let amtRToken  := if s.rTokenSupply == 0 then amtBaskets else (amtBaskets * s.rTokenSupply) / s.basketsNeeded
        .ok { s with rTokenSupply := s.rTokenSupply + amtRToken, basketsNeeded := s.basketsNeeded + amtBaskets,
                     basketBacking := s.basketBacking + amtBaskets,
                     userRToken := updAcc s.userRToken u (s.userRToken u + amtRToken) }
  | .redeem u amount =>
      if s.paused then .error (.Revert "frozen")                                   -- `RToken.sol:187`
      else if amount == 0 then .error (.Revert "Cannot redeem zero")               -- `RToken.sol:196`
      else if amount > s.userRToken u then .error (.Revert "insufficient balance") -- `RToken.sol:198`
      else if s.basketBacking < s.basketsNeeded then .error (.Revert "partial redemption; use redeemCustom") -- `L199`
      else if s.rTokenSupply == 0 then .error (.Revert "0 supply")
      else
        let amtBaskets := (s.basketsNeeded * amount) / s.rTokenSupply              -- `RToken.sol:611`
        .ok { s with rTokenSupply := s.rTokenSupply - amount, basketsNeeded := s.basketsNeeded - amtBaskets,
                     basketBacking := s.basketBacking - amtBaskets,
                     userRToken := updAcc s.userRToken u (s.userRToken u - amount) }
  | .melt amount =>
      if amount == 0 then .error (.Revert "zero melt")
      else if amount > s.userRToken .furnace then .error (.Revert "insufficient balance") -- `RToken.sol:394`
      else .ok { s with rTokenSupply := s.rTokenSupply - amount,
                        userRToken := updAcc s.userRToken .furnace (s.userRToken .furnace - amount) }

/-- Subsystem B: raw `StRSR` staking/seizure & `BackingManager` rebalancing/haircut
    (`BackingManager.sol:108-177, 312-316`, `StRSR.sol:229-240, 436-493, 695-702`). -/
def stepRebalanceSeize (s : ReserveWorld) (act : RebalanceSeizeAction) : RuntimeResult ReserveWorld :=
  match act with
  | .stakeRSR rsrAmt =>
      if rsrAmt == 0 then .error (.Revert "AmountCannotBeZero")                    -- `StRSR.sol:230`
      else
        let newShares := if s.stRsrBacking == 0 then rsrAmt else s.stRsrShares + (s.stRsrShares * rsrAmt) / s.stRsrBacking
        .ok { s with stRsrBacking := s.stRsrBacking + rsrAmt, stRsrShares := newShares }
  | .collateralDefault backingLoss =>
      if backingLoss == 0 then .error (.Revert "zero loss")
      else if backingLoss > s.basketBacking then .error (.Revert "loss exceeds backing")
      else .ok { s with basketBacking := s.basketBacking - backingLoss, collateralDefaulted := true }
  | .rebalanceSeizeRSR seizeAmt recoveredBaskets =>
      if s.paused then .error (.Revert "trading paused or frozen")                 -- `BackingManager.sol:109`
      else if s.basketBacking ≥ s.basketsNeeded then .error (.Revert "already collateralized") -- `L130`
      else if seizeAmt == 0 then .error (.Revert "AmountCannotBeZero")             -- `StRSR.sol:438`
      else if seizeAmt > s.stRsrBacking then .error (.Revert "SeizeExceedsBalance") -- `StRSR.sol:446-448`
      else
        let newStRsr   := s.stRsrBacking - seizeAmt
        let newShares  := if newStRsr == 0 then 0 else s.stRsrShares               -- `StRSR.sol:466-469, 695-702`
        let newBacking := s.basketBacking + recoveredBaskets
        .ok { s with basketBacking := newBacking, stRsrBacking := newStRsr, stRsrShares := newShares,
                     collateralDefaulted := decide (newBacking < s.basketsNeeded) }
  | .rebalanceHaircut =>
      if s.paused then .error (.Revert "trading paused or frozen")                 -- `BackingManager.sol:109`
      else if s.basketBacking ≥ s.basketsNeeded then .error (.Revert "already collateralized") -- `L130`
      else if s.stRsrBacking > 0 then .error (.Revert "rsr still available")       -- `BackingManager.sol:160-173`
      else if s.rTokenSupply == 0 then .error (.Revert "0 supply")                 -- `RToken.sol:432`
      else .ok { s with basketsNeeded := s.basketBacking, collateralDefaulted := false } -- `BackingManager.sol:315`

/-- Global Reserve Protocol Basket & StRSR Conservation invariant:
    (1) `rTokenSupply = sumAcc userRToken`;
    (2) whenever collateral is sound (`collateralDefaulted = false`), `basketsNeeded ≤ basketBacking`;
    (3) `StRSR` era invariant (`StRSR.sol:115, 466-469`): `stRsrBacking = 0 ↔ stRsrShares = 0`. -/
def ReserveGlobalInv (s : ReserveWorld) : Prop :=
  s.rTokenSupply = sumAcc s.userRToken ∧
  (s.collateralDefaulted = false → s.basketsNeeded ≤ s.basketBacking) ∧
  (s.stRsrBacking = 0 ↔ s.stRsrShares = 0)

private theorem sumAcc_updAcc (f : ReserveAccount → Nat) (a : ReserveAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem le_sumAcc (f : ReserveAccount → Nat) (a : ReserveAccount) : f a ≤ sumAcc f := by
  cases a <;> simp [sumAcc] <;> omega
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepIssueRedeem_preserves_inv (s : ReserveWorld) (act : IssueRedeemAction) (s' : ReserveWorld)
    (hInv : ReserveGlobalInv s) (hStep : stepIssueRedeem s act = .ok s') : ReserveGlobalInv s' := by
  cases act with
  | issue u amount =>
      simp only [stepIssueRedeem] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hDef, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hSup := hInv.1
      have hDefF : s.collateralDefaulted = false := by cases hc : s.collateralDefaulted <;> simp_all
      have hB := hInv.2.1 hDefF
      have hU := sumAcc_updAcc s.userRToken u (s.userRToken u +
        if s.rTokenSupply == 0 then (if s.rTokenSupply == 0 then amount else ceilDiv (s.basketsNeeded * amount) s.rTokenSupply)
        else ((if s.rTokenSupply == 0 then amount else ceilDiv (s.basketsNeeded * amount) s.rTokenSupply) * s.rTokenSupply) / s.basketsNeeded)
      refine ⟨by dsimp only at hU ⊢; omega, fun _ => by dsimp only; omega, hInv.2.2⟩
  | redeem u amount =>
      simp only [stepIssueRedeem] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hColl, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSup, hStep⟩; injection hStep with hEq; subst hEq
      have hSupEq := hInv.1; have hLe := le_sumAcc s.userRToken u
      have hU := sumAcc_updAcc s.userRToken u (s.userRToken u - amount)
      have hAmtLeSup : amount ≤ s.rTokenSupply := by omega
      have hDivLe : (s.basketsNeeded * amount) / s.rTokenSupply ≤ s.basketsNeeded :=
        Nat.div_le_of_le_mul (by rw [Nat.mul_comm s.rTokenSupply]; exact Nat.mul_le_mul_left _ hAmtLeSup)
      refine ⟨by dsimp only at hU ⊢; omega, fun _ => by dsimp only; omega, hInv.2.2⟩
  | melt amount =>
      simp only [stepIssueRedeem] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSupEq := hInv.1; have hLe := le_sumAcc s.userRToken .furnace
      have hU := sumAcc_updAcc s.userRToken .furnace (s.userRToken .furnace - amount)
      exact ⟨by dsimp only at hU ⊢; omega, hInv.2.1, hInv.2.2⟩

theorem stepRebalanceSeize_preserves_inv (s : ReserveWorld) (act : RebalanceSeizeAction) (s' : ReserveWorld)
    (hInv : ReserveGlobalInv s) (hStep : stepRebalanceSeize s act = .ok s') : ReserveGlobalInv s' := by
  cases act with
  | stakeRSR rsrAmt =>
      simp only [stepRebalanceSeize] at hStep
      rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩; injection hStep with hEq; subst hEq
      have hPos : rsrAmt > 0 := by simp only [beq_iff_eq] at hAmt; omega
      refine ⟨hInv.1, hInv.2.1, ?_⟩; dsimp only; constructor <;> intro hZ
      · omega
      · by_cases hB0 : s.stRsrBacking = 0
        · simp [hB0] at hZ; omega
        · have hS0 : s.stRsrShares ≠ 0 := fun h => hB0 (hInv.2.2.mpr h)
          have hBeq : (s.stRsrBacking == 0) = false := beq_false_of_ne hB0
          simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hZ
          exact absurd (Nat.eq_zero_of_add_eq_zero_right hZ) hS0
  | collateralDefault backingLoss =>
      simp only [stepRebalanceSeize] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨hInv.1, fun h => by simp at h, hInv.2.2⟩
  | rebalanceSeizeRSR seizeAmt recoveredBaskets =>
      simp only [stepRebalanceSeize] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
      injection hStep with hEq; subst hEq
      refine ⟨hInv.1, fun hF => ?_, ?_⟩
      · dsimp only at hF ⊢; simp only [decide_eq_false_iff_not] at hF; omega
      · dsimp only; by_cases hZ : s.stRsrBacking - seizeAmt = 0
        · simp [hZ]
        · have hBeq : (s.stRsrBacking - seizeAmt == 0) = false := beq_false_of_ne hZ
          have hS0 : s.stRsrShares ≠ 0 := fun h => hZ (by have := hInv.2.2.mpr h; omega)
          simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact ⟨fun h => absurd h hZ, fun h => absurd h hS0⟩
  | rebalanceHaircut =>
      simp only [stepRebalanceSeize] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨hInv.1, fun _ => Nat.le_refl _, hInv.2.2⟩

def reserveSystem (init : ReserveWorld → Prop) :
    EvmSystem ReserveWorld (Action2 IssueRedeemAction RebalanceSeizeAction) :=
  compose2 init stepIssueRedeem stepRebalanceSeize
/-- **Theorem 1 (RToken Basket & StRSR Conservation — Wrapper-Free Inductive Composition)**. -/
theorem reserve_solvency_inductive (init : ReserveWorld → Prop) (hInit : ∀ s, init s → ReserveGlobalInv s) :
    ∀ s, Reachable (reserveSystem init) s → ReserveGlobalInv s :=
  compose2_inductive_invariant init ReserveGlobalInv stepIssueRedeem stepRebalanceSeize
    hInit stepIssueRedeem_preserves_inv stepRebalanceSeize_preserves_inv
/-- Concrete witness: Reserve Protocol RToken with `1000` StRSR overcollateralization. -/
def initReserveWorld : ReserveWorld :=
  { rTokenSupply := 0, basketsNeeded := 0, basketBacking := 0, stRsrBacking := 1000,
    stRsrShares := 1000, paused := false, collateralDefaulted := false, userRToken := fun _ => 0 }

/-- **Theorem 2 (Real Seam / Counterexample — Collateral Default -> `StRSR.seizeRSR` Wipeout -> RToken Haircut)**:
    Alice issues `1000` RToken (`basketsNeeded = basketBacking = 1000`). Collateral defaults (`-600` baskets,
    blocking `redeem`, `RToken.sol:199`). `BackingManager.rebalance` seizes ALL `1000` StRSR (`StRSR.sol:436-493,
    695-702`), wiping `stRsrBacking` & `stRsrShares` to `0` while recovering `300` baskets (`700 < 1000`).
    Exhausted StRSR forces `compromiseBasketsNeeded(700)` (`BackingManager.sol:173-176, 312-316`), permanently
    haircutting `basketsNeeded` (`1000 → 700`) and dropping `rTokenBasketRate` below `FIX_ONE` (`7e17 < 1e18`). -/
theorem counterexample_reserve_collateral_default_seize_seam :
    ∃ s1 s2 s3 s4,
      ReserveGlobalInv initReserveWorld ∧
      stepIssueRedeem initReserveWorld (.issue .alice 1000) = .ok s1 ∧ rTokenBasketRate s1 = FIX_ONE ∧
      stepRebalanceSeize s1 (.collateralDefault 600) = .ok s2 ∧
      stepIssueRedeem s2 (.redeem .alice 100) = .error (.Revert "partial redemption; use redeemCustom") ∧
      stepRebalanceSeize s2 (.rebalanceSeizeRSR 1000 300) = .ok s3 ∧
      s3.stRsrBacking = 0 ∧ s3.stRsrShares = 0 ∧ s3.basketBacking = 700 ∧
      stepRebalanceSeize s3 .rebalanceHaircut = .ok s4 ∧
      ReserveGlobalInv s4 ∧ s4.basketsNeeded = 700 ∧ rTokenBasketRate s4 < FIX_ONE := by
  let s1 : ReserveWorld :=
    { initReserveWorld with rTokenSupply := 1000, basketsNeeded := 1000, basketBacking := 1000,
                            userRToken := updAcc (fun _ => 0) .alice 1000 }
  let s2 : ReserveWorld := { s1 with basketBacking := 400, collateralDefaulted := true }
  let s3 : ReserveWorld := { s2 with basketBacking := 700, stRsrBacking := 0, stRsrShares := 0 }
  let s4 : ReserveWorld := { s3 with basketsNeeded := 700, collateralDefaulted := false }
  refine ⟨s1, s2, s3, s4, ⟨rfl, fun _ => Nat.le_refl 0, by simp [initReserveWorld]⟩, ?_, by decide, ?_, ?_, ?_,
          rfl, rfl, rfl, ?_, ⟨by simp [s4, s3, s2, s1, sumAcc, updAcc], fun _ => Nat.le_refl 700, by simp [s4, s3]⟩,
          rfl, by decide⟩
  · simp [s1, initReserveWorld, stepIssueRedeem]
  · simp [s2, s1, initReserveWorld, stepRebalanceSeize]
  · simp [s2, s1, initReserveWorld, stepIssueRedeem, updAcc]
  · simp [s3, s2, s1, initReserveWorld, stepRebalanceSeize]
  · simp [s4, s3, s2, s1, initReserveWorld, stepRebalanceSeize]

end Evm.Protocols.ReserveProtocol
