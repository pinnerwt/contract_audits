/-
  Evm/Protocols/Beefy/Global.lean — Formal Verification of Beefy Finance (`BeefyVaultV7.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/beefy/contracts/BIFI/vaults/BeefyVaultV7.sol`):
    - Storage & StratCandidate (`L20-30`), `want` (`L58-60`), `balance` (`L67-69`), `available` (`L77-79`)
    - `getPricePerFullShare` (`L85-87`), `deposit` (`L100-115`, `nonReentrant`, ZERO virtual-shares offset)
    - `earn` (`L121-125`), `withdraw` (`L139-155`, no `nonReentrant`, CEI `_burn` before external call)
    - `proposeStrat` (`L161-170`), `upgradeStrat` (`L178-190`, `approvalDelay` timelock)
  Composes raw `stepUser` + `stepStrategy` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Beefy
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive BeefyAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
def WAD : Nat := 10 ^ 18
def MAX_BPS : Nat := 10000
def RETIRED_PROPOSED_TIME : Nat := 5000000000  -- `BeefyVaultV7.sol:187`

/-- Global Beefy Vault V7 autocompounder state (`BeefyVaultV7.sol:20-30, 67-69`). -/
structure BeefyWorld where
  vaultBal              : Nat                -- `want().balanceOf(address(this))` (`L68, L78`)
  strategyBal           : Nat                -- `IStrategyV7(strategy).balanceOf()` (`L68`)
  totalSupply           : Nat                -- `ERC20Upgradeable.totalSupply()` (`L86, L109, L140`)
  withdrawalFeeBps      : Nat                -- Strategy withdrawal fee in bps (`L148-151` `_diff < _withdraw`)
  approvalDelay         : Nat                -- `approvalDelay` (`L30, L180`)
  candidateProposedTime : Nat                -- `stratCandidate.proposedTime` (`L22, L166, L187`)
  hasCandidate          : Bool               -- `stratCandidate.implementation != address(0)` (`L179`)
  now                   : Nat                -- `block.timestamp` (`L166, L180`)
  userShares            : BeefyAccount → Nat -- `balanceOf[u]` (`L114, L141`)
  wantToken             : TokenSpec          -- `want()` underlying ERC-20 (`L58-60`)

def sumAcc (f : BeefyAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : BeefyAccount → Nat) (a : BeefyAccount) (v : Nat) : BeefyAccount → Nat :=
  fun x => if x == a then v else f x

/-- `balance()` (`BeefyVaultV7.sol:67-69`): `want().balanceOf(address(this)) + strategy.balanceOf()`. -/
def vaultBalance (s : BeefyWorld) : Nat := s.vaultBal + s.strategyBal

/-- `getPricePerFullShare()` (`BeefyVaultV7.sol:85-87`). -/
def getPricePerFullShare (s : BeefyWorld) : Nat :=
  if s.totalSupply == 0 then WAD else (vaultBalance s * WAD) / s.totalSupply

/-- Share minting formula (`BeefyVaultV7.sol:109-113`): ZERO virtual-shares / dead-shares offset. -/
def calcDepositShares (s : BeefyWorld) (delivered : Nat) : Nat :=
  if s.totalSupply == 0 then delivered else (delivered * s.totalSupply) / vaultBalance s

inductive UserAction where
  | deposit (caller : BeefyAccount) (amount : Nat)
  | withdraw (caller : BeefyAccount) (shares : Nat)
  | transfer (sender recipient : BeefyAccount) (amount : Nat)
  | donate (amount : Nat)  -- Direct ERC-20 `want().transfer(vault, amount)`
  deriving DecidableEq, Repr

inductive StrategyAction where
  | earn
  | harvest (yieldAmount : Nat)
  | proposeStrat
  | upgradeStrat
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
/-- Subsystem A: raw user actions (`deposit` `L100-115`, `withdraw` `L139-155`, ERC-20 `transfer`, direct `donate`). -/
def stepUser (s : BeefyWorld) (act : UserAction) : RuntimeResult BeefyWorld :=
  match act with
  | .deposit caller amount =>
      -- Solidity 0.8 checked division at `L112`: reverts if `totalSupply > 0 && balance() == 0`.
      if s.totalSupply > 0 && vaultBalance s == 0 then .error (.Revert "div by zero")
      else
        -- `L103-107`: `_pool = balance(); safeTransferFrom(...); earn(); _after = balance(); _amount = _after - _pool;`
        let delivered := deliveredAmount s.wantToken amount
        -- `L109-114`: zero virtual-shares offset and NO `shares > 0` check!
        let shares := calcDepositShares s delivered
        .ok { s with
          vaultBal    := 0
          strategyBal := s.strategyBal + s.vaultBal + delivered
          totalSupply := s.totalSupply + shares
          userShares  := updAcc s.userShares caller (s.userShares caller + shares) }
  | .withdraw caller shares =>
      if s.totalSupply == 0 then .error (.Revert "div by zero")  -- `L140`
      else if shares > s.userShares caller then .error .InsufficientBalance  -- `_burn` `L141`
      else
        let r := (vaultBalance s * shares) / s.totalSupply  -- `L140`
        if r ≤ s.vaultBal then
          .ok { s with
            vaultBal    := s.vaultBal - r
            totalSupply := s.totalSupply - shares
            userShares  := updAcc s.userShares caller (s.userShares caller - shares) }
        else
          let need := r - s.vaultBal  -- `L145`
          if need > s.strategyBal then .error (.Revert "strategy insufficient")
          else
            -- `L146-151`: `strategy.withdraw(_withdraw)` may return `_diff < _withdraw` due to withdrawal fee.
            let fee := (need * min s.withdrawalFeeBps MAX_BPS) / MAX_BPS
            .ok { s with
              vaultBal    := 0
              strategyBal := s.strategyBal - need + fee
              totalSupply := s.totalSupply - shares
              userShares  := updAcc s.userShares caller (s.userShares caller - shares) }
  | .transfer sender recipient amount =>
      if amount > s.userShares sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else
        .ok { s with
          userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount))
                          recipient (s.userShares recipient + amount) }
  | .donate amount =>
      .ok { s with vaultBal := s.vaultBal + deliveredAmount s.wantToken amount }

/-- Subsystem B: raw strategy & owner actions (`earn` `L121-125`, `harvest`, `proposeStrat` `L161-170`, `upgradeStrat` `L178-190`). -/
def stepStrategy (s : BeefyWorld) (act : StrategyAction) : RuntimeResult BeefyWorld :=
  match act with
  | .earn =>
      .ok { s with vaultBal := 0, strategyBal := s.strategyBal + s.vaultBal }
  | .harvest yieldAmount =>
      .ok { s with strategyBal := s.strategyBal + yieldAmount }
  | .proposeStrat =>
      .ok { s with hasCandidate := true, candidateProposedTime := s.now }
  | .upgradeStrat =>
      if !s.hasCandidate then .error (.Revert "There is no candidate")  -- `L179`
      else if !(s.candidateProposedTime + s.approvalDelay < s.now) then .error (.Revert "Delay has not passed")  -- `L180`
      else
        -- `L184-189`: `retireStrat()`, swap `strategy`, clear candidate (`proposedTime = 5000000000`), `earn()`.
        .ok { s with
          vaultBal              := 0
          strategyBal           := s.vaultBal + s.strategyBal
          hasCandidate          := false
          candidateProposedTime := RETIRED_PROPOSED_TIME }
  | .advanceTime dt =>
      .ok { s with now := s.now + dt }

/-- Global autocompounder share-conservation & fee-bound invariant. -/
def BeefyGlobalInv (s : BeefyWorld) : Prop :=
  s.totalSupply = sumAcc s.userShares ∧ s.withdrawalFeeBps ≤ MAX_BPS

private theorem sumAcc_updAcc (f : BeefyAccount → Nat) (a : BeefyAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by
  cases a <;> simp [sumAcc, updAcc] <;> omega

private theorem sumAcc_sub_add (f : BeefyAccount → Nat) (a b : BeefyAccount) (amt : Nat)
    (hle : amt ≤ f a) (hne : a ≠ b) :
    sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

theorem stepUser_preserves_inv (s : BeefyWorld) (act : UserAction) (s' : BeefyWorld)
    (hInv : BeefyGlobalInv s) (hStep : stepUser s act = .ok s') : BeefyGlobalInv s' := by
  rcases hInv with ⟨hSup, hFee⟩
  cases act with
  | deposit caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller + calcDepositShares s (deliveredAmount s.wantToken amount))
      simp only [BeefyGlobalInv]; exact ⟨by omega, hFee⟩
  | withdraw caller shares =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller - shares)
      by_cases hVault : (vaultBalance s * shares) / s.totalSupply ≤ s.vaultBal
      · simp only [hVault, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq
        simp only [BeefyGlobalInv]; exact ⟨by omega, hFee⟩
      · simp only [hVault, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        injection hStep with hEq; subst hEq
        simp only [BeefyGlobalInv]; exact ⟨by omega, hFee⟩
  | transfer sender recipient amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq; exact ⟨hSup, hFee⟩
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq
        have hS := sumAcc_sub_add s.userShares sender recipient amount (by omega) hEqAcc
        simp only [BeefyGlobalInv]; exact ⟨by omega, hFee⟩
  | donate amount =>
      simp only [stepUser] at hStep
      injection hStep with hEq; subst hEq
      exact ⟨hSup, hFee⟩

theorem stepStrategy_preserves_inv (s : BeefyWorld) (act : StrategyAction) (s' : BeefyWorld)
    (hInv : BeefyGlobalInv s) (hStep : stepStrategy s act = .ok s') : BeefyGlobalInv s' := by
  rcases hInv with ⟨hSup, hFee⟩
  cases act with
  | earn | harvest _ | proposeStrat | advanceTime _ =>
      simp only [stepStrategy] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hFee⟩
  | upgradeStrat =>
      simp only [stepStrategy] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, hFee⟩

def beefySystem (init : BeefyWorld → Prop) : EvmSystem BeefyWorld (Action2 UserAction StrategyAction) :=
  compose2 init stepUser stepStrategy

/-- **Theorem 1 (Autocompounder Share Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepUser` and `stepStrategy`, `totalSupply = sumAcc userShares`
    and `withdrawalFeeBps ≤ MAX_BPS` hold for every reachable state. -/
theorem beefy_share_conservation_inductive (init : BeefyWorld → Prop)
    (hInit : ∀ s, init s → BeefyGlobalInv s) :
    ∀ s, Reachable (beefySystem init) s → BeefyGlobalInv s :=
  compose2_inductive_invariant init BeefyGlobalInv stepUser stepStrategy
    hInit stepUser_preserves_inv stepStrategy_preserves_inv

/-- Concrete witness: freshly initialized empty `BeefyVaultV7` (`totalSupply = 0`, `balance() = 0`). -/
def emptyBeefyVault : BeefyWorld :=
  { vaultBal := 0, strategyBal := 0, totalSupply := 0, withdrawalFeeBps := 10
    approvalDelay := 86400, candidateProposedTime := 0, hasCandidate := false, now := 1000
    userShares := fun _ => 0, wantToken := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Real Seam / Counterexample — First-Depositor Inflation & Zero-Share Rounding)**:
    Because `BeefyVaultV7.deposit` (`L109-114`) has ZERO virtual-shares offset and NO `shares > 0` check,
    an attacker's 1-wei deposit into an empty vault + direct `10_000 WAD` donation inflates
    `getPricePerFullShare` above `WAD` and causes Bob's `10_000 WAD` deposit to mint `0` shares
    while crediting 100% of Bob's assets to the attacker's 1 share! -/
theorem counterexample_beefy_first_depositor_inflation_seam :
    ∃ s1 s2 s3,
      BeefyGlobalInv emptyBeefyVault ∧
      stepUser emptyBeefyVault (.deposit .attacker 1) = .ok s1 ∧
      stepUser s1 (.donate (10_000 * WAD)) = .ok s2 ∧
      getPricePerFullShare s2 > WAD ∧
      stepUser s2 (.deposit .bob (10_000 * WAD)) = .ok s3 ∧
      BeefyGlobalInv s3 ∧
      s3.userShares .bob = 0 ∧
      s3.userShares .attacker = 1 ∧
      s3.totalSupply = 1 ∧
      vaultBalance s3 = 1 + 20_000 * WAD := by
  let s1 : BeefyWorld :=
    { emptyBeefyVault with strategyBal := 1, totalSupply := 1, userShares := updAcc emptyBeefyVault.userShares .attacker 1 }
  let s2 : BeefyWorld := { s1 with vaultBal := 10_000 * WAD }
  let s3 : BeefyWorld :=
    { s2 with vaultBal := 0, strategyBal := 1 + 10_000 * WAD + 10_000 * WAD, userShares := updAcc s1.userShares .bob 0 }
  refine ⟨s1, s2, s3, ⟨by decide, by decide⟩, rfl, ?_, ?_, ?_, ⟨by decide, by decide⟩, rfl, rfl, rfl, ?_⟩
  · simp [s1, s2, stepUser, deliveredAmount, emptyBeefyVault, Evm.Protocols.TokenRisk.specWeth]
  · have hW : WAD > 0 := by decide
    simp only [s1, s2, getPricePerFullShare, vaultBalance, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.div_one]
    have hM : 2 * WAD ≤ (10_000 * WAD + 1) * WAD := Nat.mul_le_mul_right WAD (by omega)
    omega
  · have hDiv : (10_000 * WAD) / (10_000 * WAD + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [s1, s2, s3, stepUser, vaultBalance, deliveredAmount, calcDepositShares, emptyBeefyVault, Evm.Protocols.TokenRisk.specWeth, hDiv]; rfl
  · simp [s3, vaultBalance]; omega

end Evm.Protocols.Beefy
