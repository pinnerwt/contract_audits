/-
  Evm/Protocols/Harvest/Global.lean — Formal Verification of Harvest Finance (`Vault.sol`)
  Yield Aggregator Vault (`fToken` ERC-20 shares + Strategy investment + `doHardWork`).
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/harvest/contracts/Vault.sol`):
    - `initializeVault` (`L48-76`): `toInvestNumerator <= toInvestDenominator`, `toInvestDenominator != 0`,
      `underlyingUnit = 10 ** decimals` (`L65`)
    - `doHardWork` (`L114-128`): optional `withdrawAllToVault` (`L116-118`), `invest()` (`L121`),
      `IStrategy.doHardWork()` (`L122`), `allowSharePriceDecrease` guard (`L125-127`)
    - `underlyingBalanceInVault` (`L133-135`), `underlyingBalanceWithInvestment` (`L140-146`)
    - `getPricePerFullShare` (`L148-152`): `totalSupply == 0 ? underlyingUnit : underlyingUnit * assets / totalSupply`
    - `availableToInvestOut` (`L245-259`), `invest` (`L261-267`), `withdrawAll` (`L286-288`)
    - `deposit` / `depositFor` / `_deposit` (`L273-284, L334-350`): `toMint = amount * underlyingUnit / pps` (no `toMint > 0` check)
    - `withdraw` (`L290-332`): `_burn` (`L294`) before `getPricePerFullShare` (`L296`), strategy pull (`L302-326`)
  Composes raw `stepUser` + `stepStrategy` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Harvest
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive HarvestAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited

def UNDERLYING_UNIT : Nat := 10 ^ 18  -- `underlyingUnit = 10 ** decimals` (`Vault.sol:65`)

/-- Global Harvest Finance Vault (`Vault.sol`) state. -/
structure HarvestWorld where
  vaultBal                : Nat                    -- `underlyingBalanceInVault()` (`Vault.sol:133-135`)
  strategyInvested        : Nat                    -- `IStrategy.investedUnderlyingBalance()` (`Vault.sol:145`)
  totalSupply             : Nat                    -- `ERC20.totalSupply()` fToken shares (`Vault.sol:17, 149`)
  userShares              : HarvestAccount → Nat   -- `ERC20.balanceOf(a)` fToken shares (`Vault.sol:17, 160`)
  toInvestNum             : Nat                    -- `vaultFractionToInvestNumerator()` (`Vault.sol:90-92`)
  toInvestDen             : Nat                    -- `vaultFractionToInvestDenominator()` (`Vault.sol:94-96`)
  allowSharePriceDecrease : Bool                   -- `allowSharePriceDecrease()` (`Vault.sol:241-243`)
  asset                   : TokenSpec              -- underlying ERC-20 risk profile (`Vault.sol:82-84`)

def updAcc {α : Type} (f : HarvestAccount → α) (a : HarvestAccount) (v : α) : HarvestAccount → α :=
  fun x => if x == a then v else f x

def sumShares (s : HarvestWorld) : Nat :=
  s.userShares .alice + s.userShares .bob + s.userShares .attacker

/-- Verbatim `Vault.underlyingBalanceWithInvestment()` (`Vault.sol:140-146`). -/
def underlyingBalanceWithInvestment (s : HarvestWorld) : Nat :=
  s.vaultBal + s.strategyInvested

/-- Verbatim `Vault.getPricePerFullShare()` (`Vault.sol:148-152`): zero virtual shares/assets. -/
def getPricePerFullShare (s : HarvestWorld) : Nat :=
  if s.totalSupply == 0 then UNDERLYING_UNIT
  else (UNDERLYING_UNIT * underlyingBalanceWithInvestment s) / s.totalSupply

/-- Verbatim `Vault.availableToInvestOut()` (`Vault.sol:245-259`). -/
def availableToInvestOut (s : HarvestWorld) : Nat :=
  if s.toInvestDen == 0 then 0
  else
    let wantInvestInTotal := (underlyingBalanceWithInvestment s * s.toInvestNum) / s.toInvestDen
    if s.strategyInvested ≥ wantInvestInTotal then 0
    else min (wantInvestInTotal - s.strategyInvested) s.vaultBal

inductive UserAction where
  | deposit (a : HarvestAccount) (amount : Nat)                -- `Vault.deposit` / `_deposit` (`L273-275, L334-350`)
  | donate (amount : Nat)                                      -- direct ERC-20 `transfer(vault, amount)` (`L133-135`)
  | withdraw (a : HarvestAccount) (numberOfShares : Nat)       -- `Vault.withdraw` (`L290-332`)
  | transfer (src dst : HarvestAccount) (shares : Nat)         -- fToken `ERC20.transfer` (`L17`)
  deriving DecidableEq, Repr

inductive StrategyAction where
  | invest                                                     -- `Vault.invest` (`L261-267`)
  | withdrawAll                                                -- `Vault.withdrawAll` (`L286-288`)
  | doHardWork (yieldDelta lossDelta : Nat) (withdrawBefore : Bool) -- `Vault.doHardWork` (`L114-128`)
  deriving DecidableEq, Repr

/-- Subsystem A: raw user actions (`deposit`, `donate`, `withdraw`, `transfer`). -/
def stepUser (s : HarvestWorld) (act : UserAction) : RuntimeResult HarvestWorld :=
  match act with
  | .deposit a amount =>
      if amount == 0 then .error (.Revert "Cannot deposit 0")                      -- `Vault.sol:335`
      else
        let pps := getPricePerFullShare s                                          -- `Vault.sol:342`
        if pps == 0 then .error (.Revert "SafeMath: division by zero")
        else
          let toMint := (amount * UNDERLYING_UNIT) / pps                           -- `Vault.sol:342` (no `toMint > 0` check)
          .ok { s with vaultBal := s.vaultBal + amount,
                       totalSupply := s.totalSupply + toMint,
                       userShares := updAcc s.userShares a (s.userShares a + toMint) }
  | .donate amount =>
      .ok { s with vaultBal := s.vaultBal + amount }                               -- direct transfer inflates `underlyingBalanceInVault`
  | .withdraw a numberOfShares =>
      if s.totalSupply == 0 then .error (.Revert "Vault has no shares")            -- `Vault.sol:291`
      else if numberOfShares == 0 then .error (.Revert "numberOfShares must be greater than 0") -- `Vault.sol:292`
      else if s.userShares a < numberOfShares then .error (.Revert "ERC20: burn exceeds balance") -- `Vault.sol:294`
      else if s.totalSupply < numberOfShares then .error (.Revert "ERC20: burn exceeds supply")
      else
        let sBurn := { s with totalSupply := s.totalSupply - numberOfShares,
                              userShares := updAcc s.userShares a (s.userShares a - numberOfShares) }
        let toWithdraw := (numberOfShares * getPricePerFullShare sBurn) / UNDERLYING_UNIT -- `Vault.sol:296-300`
        if toWithdraw ≤ sBurn.vaultBal then
          .ok { sBurn with vaultBal := sBurn.vaultBal - toWithdraw }               -- `Vault.sol:328`
        else if numberOfShares == s.totalSupply then
          .ok { sBurn with vaultBal := 0, strategyInvested := 0 }                  -- `Vault.sol:304-306`
        else
          let pulled := min (toWithdraw - sBurn.vaultBal) sBurn.strategyInvested   -- `Vault.sol:308-313`
          let sPulled := { sBurn with vaultBal := sBurn.vaultBal + pulled,
                                      strategyInvested := sBurn.strategyInvested - pulled }
          let updatedAmt := (numberOfShares * getPricePerFullShare sPulled) / UNDERLYING_UNIT -- `Vault.sol:315-319`
          let finalAmt := min updatedAmt sPulled.vaultBal                          -- `Vault.sol:321-324`
          .ok { sPulled with vaultBal := sPulled.vaultBal - finalAmt }             -- `Vault.sol:328`
  | .transfer src dst shares =>
      if s.userShares src < shares then .error (.Revert "ERC20: transfer exceeds balance")
      else if src == dst then .ok s
      else
        let u1 := updAcc s.userShares src (s.userShares src - shares)
        .ok { s with userShares := updAcc u1 dst (u1 dst + shares) }

/-- Subsystem B: raw strategy & controller actions (`invest`, `withdrawAll`, `doHardWork`). -/
def stepStrategy (s : HarvestWorld) (act : StrategyAction) : RuntimeResult HarvestWorld :=
  match act with
  | .invest =>
      let avail := availableToInvestOut s                                          -- `Vault.sol:262`
      .ok { s with vaultBal := s.vaultBal - avail, strategyInvested := s.strategyInvested + avail }
  | .withdrawAll =>
      .ok { s with vaultBal := s.vaultBal + s.strategyInvested, strategyInvested := 0 } -- `Vault.sol:286-288`
  | .doHardWork yieldDelta lossDelta withdrawBefore =>
      let ppsBefore := getPricePerFullShare s                                      -- `Vault.sol:115`
      let s1 := if withdrawBefore
                then { s with vaultBal := s.vaultBal + s.strategyInvested, strategyInvested := 0 }
                else s                                                             -- `Vault.sol:116-118`
      let avail := availableToInvestOut s1                                         -- `Vault.sol:121`
      let s2 := { s1 with vaultBal := s1.vaultBal - avail, strategyInvested := s1.strategyInvested + avail }
      let gross := s2.strategyInvested + yieldDelta
      let s3 := { s2 with strategyInvested := gross - min lossDelta gross }        -- `Vault.sol:122`
      let ppsAfter := getPricePerFullShare s3                                      -- `Vault.sol:123`
      if !s.allowSharePriceDecrease && ppsAfter < ppsBefore then
        .error (.Revert "Share price should not decrease")                         -- `Vault.sol:125-127`
      else
        .ok s3

/-- Global fToken Share Conservation & Vault Investment Ratio Invariant (`Vault.sol:53-54, 17`). -/
def HarvestGlobalInv (s : HarvestWorld) : Prop :=
  s.totalSupply = sumShares s ∧
  s.toInvestDen > 0 ∧
  s.toInvestNum ≤ s.toInvestDen

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepUser_preserves_inv (s : HarvestWorld) (act : UserAction) (s' : HarvestWorld)
    (hInv : HarvestGlobalInv s) (hStep : stepUser s act = .ok s') : HarvestGlobalInv s' := by
  rcases hInv with ⟨hSup, hDen, hNum⟩
  cases act with
  | deposit a amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hS; subst hS
      cases a <;> (refine ⟨?_, hDen, hNum⟩; simp [sumShares, updAcc] at hSup ⊢; omega)
  | donate amount =>
      simp only [stepUser] at hStep; injection hStep with hS; subst hS
      exact ⟨hSup, hDen, hNum⟩
  | withdraw a numberOfShares =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hLe : numberOfShares ≤ s.userShares a := Nat.not_lt.mp hBal
      split at hStep
      · injection hStep with hS; subst hS
        cases a <;> (refine ⟨?_, hDen, hNum⟩; simp [sumShares, updAcc] at hSup hLe ⊢; omega)
      · split at hStep
        · injection hStep with hS; subst hS
          cases a <;> (refine ⟨?_, hDen, hNum⟩; simp [sumShares, updAcc] at hSup hLe ⊢; omega)
        · injection hStep with hS; subst hS
          cases a <;> (refine ⟨?_, hDen, hNum⟩; simp [sumShares, updAcc] at hSup hLe ⊢; omega)
  | transfer src dst shares =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      have hLe : shares ≤ s.userShares src := Nat.not_lt.mp hBal
      by_cases hEq : src = dst
      · simp only [hEq, beq_self_eq_true, ↓reduceIte] at hStep
        injection hStep with hS; subst hS
        exact ⟨hSup, hDen, hNum⟩
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hStep
        injection hStep with hS; subst hS
        cases src <;> cases dst <;> try exact absurd rfl hEq
        all_goals (refine ⟨?_, hDen, hNum⟩; simp [sumShares, updAcc] at hSup hLe ⊢; omega)

theorem stepStrategy_preserves_inv (s : HarvestWorld) (act : StrategyAction) (s' : HarvestWorld)
    (hInv : HarvestGlobalInv s) (hStep : stepStrategy s act = .ok s') : HarvestGlobalInv s' := by
  rcases hInv with ⟨hSup, hDen, hNum⟩
  cases act with
  | invest => simp only [stepStrategy] at hStep; injection hStep with hS; subst hS; exact ⟨hSup, hDen, hNum⟩
  | withdrawAll => simp only [stepStrategy] at hStep; injection hStep with hS; subst hS; exact ⟨hSup, hDen, hNum⟩
  | doHardWork yieldDelta lossDelta withdrawBefore =>
      simp only [stepStrategy] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hS; subst hS; cases withdrawBefore <;> exact ⟨hSup, hDen, hNum⟩

/-- **Global Composition Theorem (fToken Share Conservation)**:
    Arbitrary interleavings of `stepUser` and `stepStrategy` preserve `HarvestGlobalInv` (0 wrappers). -/
theorem harvest_share_conservation_inductive (init : HarvestWorld → Prop)
    (hInit : ∀ s, init s → HarvestGlobalInv s) :
    ∀ s, Reachable (compose2 init stepUser stepStrategy) s → HarvestGlobalInv s :=
  compose2_inductive_invariant init HarvestGlobalInv stepUser stepStrategy
    hInit stepUser_preserves_inv stepStrategy_preserves_inv

def initEmptyHarvestWorld : HarvestWorld where
  vaultBal                := 0
  strategyInvested        := 0
  totalSupply             := 0
  userShares              := fun _ => 0
  toInvestNum             := 950
  toInvestDen             := 1000
  allowSharePriceDecrease := false
  asset                   := { tokenAddr := addr 0x6b17, flags := {} }

/-- **Real Seam / Counterexample Theorem (Empty-Vault First-Depositor Donation Inflation)**:
    Because `Vault.getPricePerFullShare` (`Vault.sol:148-152`) uses zero virtual shares/assets
    and `_deposit` (`Vault.sol:342-346`) does not require `toMint > 0`:
      1. `attacker` deposits `1` wei into an empty vault -> mints `1` fToken share (`totalSupply = 1`).
      2. `attacker` directly donates `2000` wei to the vault -> `getPricePerFullShare` spikes `2001x`
         (`2001 * 10^18`).
      3. `alice` deposits `1000` wei -> `toMint = (1000 * 10^18) / (2001 * 10^18) = 0` shares!
    `alice` loses her entire `1000` wei deposit (`userShares .alice = 0`, `vaultBal = 3001`) while
    `HarvestGlobalInv s3` still holds. -/
theorem counterexample_harvest_first_depositor_inflation_seam :
    ∃ s1 s2 s3,
      HarvestGlobalInv initEmptyHarvestWorld ∧
      stepUser initEmptyHarvestWorld (.deposit .attacker 1) = .ok s1 ∧
      stepUser s1 (.donate 2000) = .ok s2 ∧
      getPricePerFullShare s2 = 2001 * UNDERLYING_UNIT ∧
      stepUser s2 (.deposit .alice 1000) = .ok s3 ∧
      HarvestGlobalInv s3 ∧
      s3.userShares .alice = 0 ∧
      s3.vaultBal = 3001 ∧
      s3.totalSupply = 1 := by
  let s1 : HarvestWorld :=
    { initEmptyHarvestWorld with vaultBal := 1, totalSupply := 1,
                                 userShares := updAcc initEmptyHarvestWorld.userShares .attacker 1 }
  let s2 : HarvestWorld := { s1 with vaultBal := 2001 }
  let s3 : HarvestWorld := { s2 with vaultBal := 3001, totalSupply := 1, userShares := updAcc s2.userShares .alice 0 }
  refine ⟨s1, s2, s3, ⟨rfl, by decide, by decide⟩, rfl, rfl, by decide, ?_,
          ⟨rfl, by decide, by decide⟩, rfl, rfl, rfl⟩
  simp [stepUser, getPricePerFullShare, underlyingBalanceWithInvestment, UNDERLYING_UNIT,
        s1, s2, s3, initEmptyHarvestWorld, updAcc]

end Evm.Protocols.Harvest
