/-
  Evm/Protocols/Enzyme/Global.lean — Formal Verification of Enzyme Finance (`ComptrollerLib.sol` + `VaultLib.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/enzyme/contracts/`):
    - `release/core/fund/comptroller/ComptrollerLib.sol`:
      * Constants & storage (`L70-71`, `L99-103`: `SHARES_UNIT = 1e18`, `sharesActionTimelock`, `acctToLastSharesBoughtTimestamp`)
      * `__assertSharesActionNotTimelocked` (`L170-179`), `callOnExtension` (`L218-231`, `locksReentrance`)
      * `calcGav` (`L485-511`), `__calcGrossShareValue` (`L548-558`), `buyShares` / `__buyShares` (`L596-674`, `L705-716`)
      * `redeemSharesInKind` (`L783-831`), `__redeemSharesSetup` (`L949-991`), `preTransferSharesHook*` (`L999-1015`)
    - `release/core/fund/vault/VaultLib.sol`:
      * `burnShares` (`L253-255`), `mintShares` (`L309-311`), `withdrawAssetTo` (`L340-342`, `L550-554`)
      * `transfer` / `transferFrom` / `__invokePreTransferSharesHook` (`L574-599`)
  Composes raw `stepInvestor` + `stepManager` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Enzyme
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive EnzymeAccount where | alice | bob | manager deriving DecidableEq, Repr, Inhabited

def SHARES_UNIT : Nat := 10 ^ 18  -- `ComptrollerLib.sol:71`
def DENOM_UNIT  : Nat := 10 ^ 18  -- 18-decimal denomination asset unit (`ComptrollerLib.sol:651`)

/-- Global Enzyme Finance vault & comptroller state (`ComptrollerLib.sol:87-103`, `VaultLib.sol:253-342`). -/
structure EnzymeWorld where
  totalShares               : Nat                   -- `ERC20(vaultProxy).totalSupply()` (`ComptrollerLib.sol:651, 987`)
  gavAssets                 : Nat                   -- `calcGav()` in denomination asset (`ComptrollerLib.sol:485-511`)
  sharesActionTimelock      : Nat                   -- `sharesActionTimelock` (`ComptrollerLib.sol:102, 175`)
  lastSharesBoughtTimestamp : EnzymeAccount → Nat   -- `acctToLastSharesBoughtTimestamp` (`ComptrollerLib.sol:103, 668`)
  blockTimestamp            : Nat                   -- `block.timestamp` (`ComptrollerLib.sol:175, 668`)
  userShares                : EnzymeAccount → Nat   -- `ERC20(vaultProxy).balanceOf(u)` (`VaultLib.sol:254, 310`)
  asset                     : TokenSpec             -- `denominationAsset` (`ComptrollerLib.sol:87, 646`)

def sumAcc (f : EnzymeAccount → Nat) : Nat := f .alice + f .bob + f .manager
def updAcc (f : EnzymeAccount → Nat) (a : EnzymeAccount) (v : Nat) : EnzymeAccount → Nat :=
  fun x => if x == a then v else f x

/-- `__assertSharesActionNotTimelocked` (`ComptrollerLib.sol:170-179`) negated predicate (no pending migration). -/
def isTimelocked (s : EnzymeWorld) (u : EnzymeAccount) : Bool :=
  let last := s.lastSharesBoughtTimestamp u
  decide (last > 0 ∧ (s.blockTimestamp < last ∨ s.blockTimestamp - last < s.sharesActionTimelock))

/-- `__calcGrossShareValue` (`ComptrollerLib.sol:548-558`). -/
def calcGrossShareValue (s : EnzymeWorld) : Nat :=
  if s.totalShares == 0 then DENOM_UNIT else (s.gavAssets * SHARES_UNIT) / s.totalShares

/-- Pro-rata in-kind payout (`ComptrollerLib.sol:820`): `balanceOf(vault) * sharesToRedeem / sharesSupply`. -/
def calcRedeemPayout (s : EnzymeWorld) (sharesToRedeem : Nat) : Nat :=
  if s.totalShares == 0 then 0 else (s.gavAssets * sharesToRedeem) / s.totalShares

inductive InvestorAction where
  | buyShares (buyer : EnzymeAccount) (investmentAmount minSharesQuantity : Nat)
  | redeemSharesInKind (redeemer : EnzymeAccount) (sharesQuantity : Nat)
  | transferShares (sender recipient : EnzymeAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive ManagerAction where
  | executeTrade (isLoss : Bool) (delta : Nat)  -- `callOnExtension` (`ComptrollerLib.sol:218-231`)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: raw investor actions (`buyShares` `L596-674`, `redeemSharesInKind` `L783-831`,
    `VaultLib.transfer` `L574-599` + `preTransferSharesHook*` `ComptrollerLib.sol:999-1015`). -/
def stepInvestor (s : EnzymeWorld) (act : InvestorAction) : RuntimeResult EnzymeWorld :=
  match act with
  | .buyShares buyer investmentAmount minSharesQuantity =>
      if minSharesQuantity == 0 then .error (.Revert "__buyShares: _minSharesQuantity must be >0")  -- `L620`
      else
        let received := deliveredAmount s.asset investmentAmount  -- `L645-647`, `L705-716`
        let sharePrice := calcGrossShareValue s                   -- `L650-652`
        if sharePrice == 0 then .error (.Revert "SafeMath: division by zero")
        else
          let sharesIssued := (received * SHARES_UNIT) / sharePrice  -- `L653`
          if sharesIssued < minSharesQuantity then
            .error (.Revert "__buyShares: Shares received < _minSharesQuantity")  -- `L665`
          else
            let nextLast :=
              if s.sharesActionTimelock > 0 then updAcc s.lastSharesBoughtTimestamp buyer s.blockTimestamp  -- `L667-669`
              else s.lastSharesBoughtTimestamp
            .ok { s with
              totalShares               := s.totalShares + sharesIssued
              gavAssets                 := s.gavAssets + received
              lastSharesBoughtTimestamp := nextLast
              userShares                := updAcc s.userShares buyer (s.userShares buyer + sharesIssued) }
  | .redeemSharesInKind redeemer sharesQuantity =>
      if isTimelocked s redeemer then .error (.Revert "Shares action timelocked")  -- `L956`, `L173-178`
      else if sharesQuantity == 0 then .error (.Revert "__redeemSharesSetup: No shares to redeem")  -- `L967`
      else if sharesQuantity > s.userShares redeemer then .error .InsufficientBalance  -- `VaultLib.burnShares` `L253-255`
      else if s.totalShares == 0 then .error (.Revert "SafeMath: division by zero")
      else
        let payout := (s.gavAssets * sharesQuantity) / s.totalShares  -- `L820`
        if payout > s.gavAssets then .error (.Revert "ERC20: transfer amount exceeds balance")  -- `VaultLib.sol:551`
        else
          .ok { s with
            totalShares := s.totalShares - sharesQuantity
            gavAssets   := s.gavAssets - payout
            userShares  := updAcc s.userShares redeemer (s.userShares redeemer - sharesQuantity) }
  | .transferShares sender recipient amount =>
      if isTimelocked s sender then .error (.Revert "Shares action timelocked")  -- `VaultLib.sol:575, 593-599`
      else if amount > s.userShares sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else
        .ok { s with
          userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount))
                          recipient (s.userShares recipient + amount) }

/-- Subsystem B: raw fund manager extension trades (`callOnExtension` `L218-231`) & block time progression. -/
def stepManager (s : EnzymeWorld) (act : ManagerAction) : RuntimeResult EnzymeWorld :=
  match act with
  | .executeTrade isLoss delta =>
      if isLoss then
        if delta > s.gavAssets then .error (.Revert "insufficient vault balance")
        else .ok { s with gavAssets := s.gavAssets - delta }
      else .ok { s with gavAssets := s.gavAssets + delta }
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Global Enzyme Finance vault share-conservation invariant. -/
def EnzymeGlobalInv (s : EnzymeWorld) : Prop := s.totalShares = sumAcc s.userShares

private theorem sumAcc_updAcc (f : EnzymeAccount → Nat) (a : EnzymeAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by
  cases a <;> simp [sumAcc, updAcc] <;> omega

private theorem sumAcc_sub_add (f : EnzymeAccount → Nat) (a b : EnzymeAccount) (amt : Nat)
    (hle : amt ≤ f a) (hne : a ≠ b) :
    sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

theorem stepInvestor_preserves_inv (s : EnzymeWorld) (act : InvestorAction) (s' : EnzymeWorld)
    (hInv : EnzymeGlobalInv s) (hStep : stepInvestor s act = .ok s') : EnzymeGlobalInv s' := by
  cases act with
  | buyShares buyer investmentAmount minSharesQuantity =>
      simp only [stepInvestor] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares buyer
        (s.userShares buyer + deliveredAmount s.asset investmentAmount * SHARES_UNIT / calcGrossShareValue s)
      simp only [EnzymeGlobalInv] at hInv ⊢; omega
  | redeemSharesInKind redeemer sharesQuantity =>
      simp only [stepInvestor] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares redeemer (s.userShares redeemer - sharesQuantity)
      simp only [EnzymeGlobalInv] at hInv ⊢; omega
  | transferShares sender recipient amount =>
      simp only [stepInvestor] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq; exact hInv
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq
        have hS := sumAcc_sub_add s.userShares sender recipient amount (by omega) hEqAcc
        simp only [EnzymeGlobalInv] at hInv ⊢; omega

theorem stepManager_preserves_inv (s : EnzymeWorld) (act : ManagerAction) (s' : EnzymeWorld)
    (hInv : EnzymeGlobalInv s) (hStep : stepManager s act = .ok s') : EnzymeGlobalInv s' := by
  cases act with
  | executeTrade isLoss delta =>
      simp only [stepManager] at hStep
      cases isLoss
      · simp only [Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact hInv
      · simp only [↓reduceIte] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq; exact hInv
  | advanceTime dt =>
      simp only [stepManager] at hStep; injection hStep with hEq; subst hEq; exact hInv

def enzymeSystem (init : EnzymeWorld → Prop) : EvmSystem EnzymeWorld (Action2 InvestorAction ManagerAction) :=
  compose2 init stepInvestor stepManager

/-- **Theorem 1 (Vault Share Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepInvestor` and `stepManager`, `totalShares = sumAcc userShares` holds. -/
theorem enzyme_share_conservation_inductive (init : EnzymeWorld → Prop)
    (hInit : ∀ s, init s → EnzymeGlobalInv s) :
    ∀ s, Reachable (enzymeSystem init) s → EnzymeGlobalInv s :=
  compose2_inductive_invariant init EnzymeGlobalInv stepInvestor stepManager
    hInit stepInvestor_preserves_inv stepManager_preserves_inv

/-- Concrete witness: Enzyme vault with 24h `sharesActionTimelock` (`86400s`) and WETH denomination asset. -/
def initEnzymeVault : EnzymeWorld :=
  { totalShares := 0, gavAssets := 0, sharesActionTimelock := 86400, blockTimestamp := 1000
    lastSharesBoughtTimestamp := fun _ => 0, userShares := fun _ => 0, asset := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Real Seam / Counterexample — `sharesActionTimelock` Lock-In + Manager GAV Drop)**:
    1. Alice calls `buyShares(100 WETH, 1)`, minting `100e18` shares & setting `lastSharesBoughtTimestamp[alice] = 1000` (`L667-669`).
    2. Immediately, `redeemSharesInKind` (`L956`) & `transferShares` (`VaultLib.sol:575`, `L1002/1014`) revert (`"Shares action timelocked"`).
    3. While locked in, the manager's losing trade drops `gavAssets` by 40% (`100e18 → 60e18`); after `86400s`, Alice redeems only `60e18`. -/
theorem counterexample_enzyme_timelock_and_gav_drop_seam :
    ∃ s1 s2 s3 s4,
      EnzymeGlobalInv initEnzymeVault ∧
      stepInvestor initEnzymeVault (.buyShares .alice (100 * SHARES_UNIT) 1) = .ok s1 ∧
      stepInvestor s1 (.redeemSharesInKind .alice (100 * SHARES_UNIT)) = .error (.Revert "Shares action timelocked") ∧
      stepInvestor s1 (.transferShares .alice .bob (100 * SHARES_UNIT)) = .error (.Revert "Shares action timelocked") ∧
      stepManager s1 (.executeTrade true (40 * SHARES_UNIT)) = .ok s2 ∧
      stepManager s2 (.advanceTime 86400) = .ok s3 ∧
      calcRedeemPayout s3 (100 * SHARES_UNIT) = 60 * SHARES_UNIT ∧
      calcRedeemPayout s3 (100 * SHARES_UNIT) < 100 * SHARES_UNIT ∧
      stepInvestor s3 (.redeemSharesInKind .alice (100 * SHARES_UNIT)) = .ok s4 ∧
      EnzymeGlobalInv s4 ∧ s4.totalShares = 0 ∧ s4.gavAssets = 0 := by
  have hS : SHARES_UNIT > 0 := Nat.pow_pos (by omega)
  have hSD : DENOM_UNIT = SHARES_UNIT := rfl
  have h100 : 100 * SHARES_UNIT > 0 := by omega
  have hDiv1 : (100 * SHARES_UNIT * SHARES_UNIT) / SHARES_UNIT = 100 * SHARES_UNIT :=
    Nat.mul_div_cancel (100 * SHARES_UNIT) hS
  have hDiv2 : (60 * SHARES_UNIT * (100 * SHARES_UNIT)) / (100 * SHARES_UNIT) = 60 * SHARES_UNIT :=
    Nat.mul_div_cancel (60 * SHARES_UNIT) h100
  have hNeS : (SHARES_UNIT == 0) = false := beq_false_of_ne (by omega)
  have hNe100 : (100 * SHARES_UNIT == 0) = false := beq_false_of_ne (by omega)
  let lastAlice := updAcc initEnzymeVault.lastSharesBoughtTimestamp .alice 1000
  let sharesAlice := updAcc initEnzymeVault.userShares .alice (100 * SHARES_UNIT)
  let s1 : EnzymeWorld := { initEnzymeVault with totalShares := 100 * SHARES_UNIT, gavAssets := 100 * SHARES_UNIT, lastSharesBoughtTimestamp := lastAlice, userShares := sharesAlice }
  let s2 : EnzymeWorld := { initEnzymeVault with totalShares := 100 * SHARES_UNIT, gavAssets := 60 * SHARES_UNIT, lastSharesBoughtTimestamp := lastAlice, userShares := sharesAlice }
  let s3 : EnzymeWorld := { initEnzymeVault with totalShares := 100 * SHARES_UNIT, gavAssets := 60 * SHARES_UNIT, blockTimestamp := 87400, lastSharesBoughtTimestamp := lastAlice, userShares := sharesAlice }
  let s4 : EnzymeWorld := { initEnzymeVault with totalShares := 0, gavAssets := 0, blockTimestamp := 87400, lastSharesBoughtTimestamp := lastAlice, userShares := updAcc sharesAlice .alice 0 }
  have hT1 : isTimelocked s1 .alice = true := by
    simp only [isTimelocked, s1, lastAlice, updAcc, beq_self_eq_true, ↓reduceIte, initEnzymeVault]
    exact decide_eq_true (by omega)
  have hT3 : isTimelocked s3 .alice = false := by
    simp only [isTimelocked, s3, lastAlice, updAcc, beq_self_eq_true, ↓reduceIte, initEnzymeVault]
    exact decide_eq_false (by omega)
  refine ⟨s1, s2, s3, s4, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · have hGe1 : ¬ (100 * SHARES_UNIT < 1) := by omega
    simp [s1, lastAlice, sharesAlice, stepInvestor, initEnzymeVault, deliveredAmount,
          Evm.Protocols.TokenRisk.specWeth, calcGrossShareValue, hSD, hNeS, hDiv1, hGe1]
  · simp [stepInvestor, hT1]
  · simp [stepInvestor, hT1]
  · have hLe : ¬ (40 * SHARES_UNIT > 100 * SHARES_UNIT) := by omega
    simp [s1, s2, stepManager, hLe]; omega
  · simp only [stepManager, s2, s3, initEnzymeVault]
  · simp [s3, calcRedeemPayout, hNe100, hDiv2]
  · simp only [s3, calcRedeemPayout, hNe100, Bool.false_eq_true, ↓reduceIte, hDiv2]; omega
  · have hSub1 : 100 * SHARES_UNIT - 100 * SHARES_UNIT = 0 := Nat.sub_self _
    have hSub2 : 60 * SHARES_UNIT - 60 * SHARES_UNIT = 0 := Nat.sub_self _
    have hSh : sharesAlice .alice = 100 * SHARES_UNIT := by simp [sharesAlice, updAcc]
    simp only [stepInvestor, hT3, Bool.false_eq_true, ↓reduceIte, hNe100, s3, s4, hSh, Nat.lt_irrefl, hDiv2, hSub1, hSub2]
  · simp [s4, sharesAlice, EnzymeGlobalInv, sumAcc, updAcc, initEnzymeVault]

end Evm.Protocols.Enzyme
