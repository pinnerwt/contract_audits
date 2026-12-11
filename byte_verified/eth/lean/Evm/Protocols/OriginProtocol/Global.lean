/-
  Evm/Protocols/OriginProtocol/Global.lean — Formal Verification of Origin Protocol (`OETH` / `OUSD`)
  Rebasing Credits Token + Vault (`token/OUSD.sol` + `token/OETH.sol` + `vault/VaultCore.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/origin/contracts/contracts/`):
    - `token/OUSD.sol`: `rebasingCredits_` (`L79`), `rebasingCreditsPerToken_` (`L80`),
      `nonRebasingSupply` (`L82`), `RESOLUTION_INCREASE = 1e9` (`L98`), `balanceOf` (`L182-196`),
      `transfer` / `_executeTransfer` / `_adjustAccount` / `_adjustGlobals` (`L261-380`),
      `mint` (`L414-428`), `burn` (`L434-450`), `_balanceToRebasingCredits` (`L501-511`),
      `rebaseOptOut` (`L564-590`), `changeSupply` (`L597-626`)
    - `token/OETH.sol`: inherits `OUSD` rebasing credits accounting verbatim (`L10-22`)
    - `vault/VaultCore.sol`: `mint` / `_mint` (`L53-100`, backing guard `L81`),
      `requestWithdrawal` / `claimWithdrawal` (`L184-267`), `rebase` / `_rebase` (`L421-474`,
      solvency guard `L449`), `_nextYield` (`L491-534`), `totalValue` / `_checkBalance` (`L541-612`)
  Composes raw `stepUser` + `stepRebase` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.OriginProtocol
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20
inductive OriginAccount where | alice | bob | pool deriving DecidableEq, Repr, Inhabited
def ONE_E18  : Nat := 10 ^ 18   -- 18-decimal base token scale (`OUSD.sol:137, 189`)
def INIT_CPT : Nat := 10 ^ 27   -- initial high-res `rebasingCreditsPerToken_` (`OUSD.sol:98, 211`)

/-- Global Origin Protocol (`OETH`/`OUSD` + `VaultCore`) state. -/
structure OriginWorld where
  totalSupply             : Nat                    -- `OUSD.totalSupply` (`OUSD.sol:72`)
  rebasingCredits         : Nat                    -- `OUSD.rebasingCredits_` (`OUSD.sol:79`)
  rebasingCreditsPerToken : Nat                    -- `OUSD.rebasingCreditsPerToken_` (`OUSD.sol:80`)
  nonRebasingSupply       : Nat                    -- `OUSD.nonRebasingSupply` (`OUSD.sol:82`)
  vaultAssets             : Nat                    -- `VaultCore._totalValue()` (`VaultCore.sol:554-612`)
  userCredits             : OriginAccount → Nat    -- `OUSD.creditBalances[a]` (`OUSD.sol:77`)
  optedOut                : OriginAccount → Bool   -- `alternativeCreditsPerToken[a] > 0` (`OUSD.sol:83, 584`)
  oToken                  : TokenSpec              -- `OETH`/`OUSD` ERC-20 risk profile

def updAcc {α : Type} (f : OriginAccount → α) (a : OriginAccount) (v : α) : OriginAccount → α :=
  fun x => if x == a then v else f x
def sumRebasingCredits (s : OriginWorld) : Nat :=
  (if s.optedOut .alice then 0 else s.userCredits .alice) +
  (if s.optedOut .bob   then 0 else s.userCredits .bob) +
  (if s.optedOut .pool  then 0 else s.userCredits .pool)
def sumNonRebasingBal (s : OriginWorld) : Nat :=
  (if s.optedOut .alice then s.userCredits .alice else 0) +
  (if s.optedOut .bob   then s.userCredits .bob   else 0) +
  (if s.optedOut .pool  then s.userCredits .pool  else 0)
/-- Verbatim `OUSD.balanceOf` (`OUSD.sol:182-196`). -/
def balanceOf (s : OriginWorld) (a : OriginAccount) : Nat :=
  if s.optedOut a then s.userCredits a
  else if s.rebasingCreditsPerToken == 0 then 0
  else (s.userCredits a * ONE_E18) / s.rebasingCreditsPerToken
/-- Verbatim `OUSD._balanceToRebasingCredits` (rounds up, `OUSD.sol:501-511`). -/
def balanceToCredits (cpt bal : Nat) : Nat := (bal * cpt + ONE_E18 - 1) / ONE_E18

inductive UserAction where
  | mint (a : OriginAccount) (amount : Nat)                      -- `VaultCore._mint` (`L74-100`)
  | redeem (a : OriginAccount) (amount : Nat)                    -- `VaultCore.requestWithdrawal` (`L184-225`)
  | transfer (src dst : OriginAccount) (amount : Nat)            -- `OUSD._executeTransfer` (`L296-380`)
  | rebaseOptOut (a : OriginAccount)                             -- `OUSD.rebaseOptOut` (`L564-590`)
  deriving DecidableEq, Repr
inductive RebaseAction where
  | accrueYield (yieldAssets : Nat)                              -- strategy yield into `VaultCore._totalValue()`
  | rebase (yield : Nat)                                         -- `VaultCore._rebase` + `OUSD.changeSupply`
  deriving DecidableEq, Repr

/-- Subsystem A: raw user actions (`mint`, `redeem`, `transfer`, `rebaseOptOut`). -/
def stepUser (s : OriginWorld) (act : UserAction) : RuntimeResult OriginWorld :=
  match act with
  | .mint a amount =>
      if amount == 0 then .error (.Revert "ZeroAmount")                             -- `VaultCore.sol:75`
      else if s.vaultAssets < s.totalSupply then .error (.Revert "VaultUnderBacked") -- `VaultCore.sol:81`
      else if s.optedOut a then
        .ok { s with totalSupply := s.totalSupply + amount, nonRebasingSupply := s.nonRebasingSupply + amount,
                     vaultAssets := s.vaultAssets + amount, userCredits := updAcc s.userCredits a (s.userCredits a + amount) }
      else
        let newCredits := balanceToCredits s.rebasingCreditsPerToken (balanceOf s a + amount)
        .ok { s with totalSupply := s.totalSupply + amount,
                     rebasingCredits := s.rebasingCredits - s.userCredits a + newCredits,
                     vaultAssets := s.vaultAssets + amount, userCredits := updAcc s.userCredits a newCredits }
  | .redeem a amount =>
      if amount == 0 then .error (.Revert "ZeroAmount")                             -- `VaultCore.sol:191`
      else if balanceOf s a < amount then .error (.Revert "InsufficientBalance")    -- `OUSD.sol:322-324`
      else if amount > s.totalSupply then .error (.Revert "SupplyUnderflow")        -- `OUSD.sol:447`
      else if amount > s.vaultAssets then .error (.Revert "VaultInsolvent")         -- `VaultCore.sol:357, 606`
      else if s.optedOut a then
        .ok { s with totalSupply := s.totalSupply - amount, nonRebasingSupply := s.nonRebasingSupply - amount,
                     vaultAssets := s.vaultAssets - amount, userCredits := updAcc s.userCredits a (s.userCredits a - amount) }
      else if s.nonRebasingSupply > s.totalSupply - amount then .error (.Revert "NonRebasingExceedsSupply")
      else
        let newCredits := balanceToCredits s.rebasingCreditsPerToken (balanceOf s a - amount)
        .ok { s with totalSupply := s.totalSupply - amount,
                     rebasingCredits := s.rebasingCredits - s.userCredits a + newCredits,
                     vaultAssets := s.vaultAssets - amount, userCredits := updAcc s.userCredits a newCredits }
  | .transfer src dst amount =>
      if balanceOf s src < amount then .error (.Revert "TransferExceedsBalance")    -- `OUSD.sol:322-324`
      else if src == dst then .ok s
      else
        let creditsDelta := (amount * s.rebasingCreditsPerToken) / ONE_E18
        if s.optedOut src && s.optedOut dst then
          let u1 := updAcc s.userCredits src (s.userCredits src - amount)
          .ok { s with userCredits := updAcc u1 dst (u1 dst + amount) }
        else if !s.optedOut src && !s.optedOut dst then
          if creditsDelta > s.userCredits src then .error (.Revert "InsufficientCredits")
          else
            let u1 := updAcc s.userCredits src (s.userCredits src - creditsDelta)
            .ok { s with userCredits := updAcc u1 dst (u1 dst + creditsDelta) }
        else if !s.optedOut src && s.optedOut dst then
          if creditsDelta > s.userCredits src then .error (.Revert "InsufficientCredits")
          else if s.nonRebasingSupply + amount > s.totalSupply then .error (.Revert "NonRebasingExceedsSupply")
          else
            let u1 := updAcc s.userCredits src (s.userCredits src - creditsDelta)
            .ok { s with rebasingCredits := s.rebasingCredits - creditsDelta,
                         nonRebasingSupply := s.nonRebasingSupply + amount, userCredits := updAcc u1 dst (u1 dst + amount) }
        else
          let u1 := updAcc s.userCredits src (s.userCredits src - amount)
          .ok { s with rebasingCredits := s.rebasingCredits + creditsDelta,
                       nonRebasingSupply := s.nonRebasingSupply - amount, userCredits := updAcc u1 dst (u1 dst + creditsDelta) }
  | .rebaseOptOut a =>
      if s.optedOut a then .error (.Revert "AlreadyOptedOut")                       -- `OUSD.sol:569-572`
      else
        let bal := balanceOf s a
        if s.nonRebasingSupply + bal > s.totalSupply then .error (.Revert "NonRebasingExceedsSupply")
        else
          .ok { s with rebasingCredits := s.rebasingCredits - s.userCredits a, nonRebasingSupply := s.nonRebasingSupply + bal,
                       userCredits := updAcc s.userCredits a bal, optedOut := updAcc s.optedOut a true }

/-- Subsystem B: raw Vault yield accrual & `OUSD.changeSupply` rebase transitions. -/
def stepRebase (s : OriginWorld) (act : RebaseAction) : RuntimeResult OriginWorld :=
  match act with
  | .accrueYield yieldAssets => .ok { s with vaultAssets := s.vaultAssets + yieldAssets }
  | .rebase yield =>
      if s.totalSupply == 0 then .error (.Revert "ZeroSupply")                      -- `VaultCore.sol:441`, `OUSD.sol:598`
      else if yield == 0 then .error (.Revert "ZeroYield")                          -- `VaultCore.sol:449`
      else if s.totalSupply + yield > s.vaultAssets then .error (.Revert "ExceedsVaultValue") -- `VaultCore.sol:449`
      else if s.rebasingCredits == 0 then .error (.Revert "NoRebasingCredits")      -- `OUSD.sol:619`
      else
        let newSupply := s.totalSupply + yield
        let rebasingSupply := newSupply - s.nonRebasingSupply                       -- `OUSD.sol:613`
        let newCpt := (s.rebasingCredits * ONE_E18 + rebasingSupply - 1) / rebasingSupply -- `OUSD.sol:615-617`
        if newCpt == 0 then .error (.Revert "InvalidCpt")                           -- `OUSD.sol:619`
        else .ok { s with totalSupply := newSupply, rebasingCreditsPerToken := newCpt }

/-- Global Vault Backing & Rebasing Credits Conservation Invariant for Origin Protocol. -/
def OriginGlobalInv (s : OriginWorld) : Prop :=
  s.vaultAssets ≥ s.totalSupply ∧ s.rebasingCredits = sumRebasingCredits s ∧
  s.nonRebasingSupply = sumNonRebasingBal s ∧ s.nonRebasingSupply ≤ s.totalSupply ∧
  s.rebasingCreditsPerToken > 0

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepUser_preserves_inv (s : OriginWorld) (act : UserAction) (s' : OriginWorld)
    (hInv : OriginGlobalInv s) (hStep : stepUser s act = .ok s') : OriginGlobalInv s' := by
  rcases hInv with ⟨hBack, hCred, hNonReb, hPart, hCpt⟩
  cases act with
  | mint a amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hOpt : s.optedOut a <;> simp only [hOpt, Bool.false_eq_true, ↓reduceIte] at hStep <;>
        (injection hStep with hS; subst hS; cases a <;>
         (refine ⟨by dsimp only; omega, ?_, ?_, by dsimp only; omega, hCpt⟩ <;>
          simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOpt] at hCred hNonReb ⊢ <;> omega))
  | redeem a amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hOpt : s.optedOut a <;> simp only [hOpt, Bool.false_eq_true, ↓reduceIte] at hStep
      · rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hS; subst hS
        cases a <;> (refine ⟨by dsimp only; omega, ?_, ?_, by dsimp only; omega, hCpt⟩ <;>
         simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOpt] at hCred hNonReb ⊢ <;> omega)
      · injection hStep with hS; subst hS
        have hAmtLe : amount ≤ s.userCredits a := by simp [balanceOf, hOpt] at hBal; omega
        cases a <;> (refine ⟨by dsimp only; omega, ?_, ?_, by dsimp only; omega, hCpt⟩ <;>
         simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOpt] at hCred hNonReb ⊢ <;> omega)
  | transfer src dst amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEq : src = dst
      · simp only [hEq, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hS; subst hS; exact ⟨hBack, hCred, hNonReb, hPart, hCpt⟩
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hOs : s.optedOut src <;> cases hOd : s.optedOut dst <;>
          simp only [hOs, hOd, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hStep
        · rcases ite_err_eq_ok hStep with ⟨hCd, hStep⟩; injection hStep with hS; subst hS
          cases src <;> cases dst <;> try exact absurd rfl hEq
          all_goals (refine ⟨hBack, ?_, ?_, hPart, hCpt⟩ <;> simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOs, hOd] at hCred hNonReb ⊢ <;> omega)
        · rcases ite_err_eq_ok hStep with ⟨hCd, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNr, hStep⟩; injection hStep with hS; subst hS
          cases src <;> cases dst <;> try exact absurd rfl hEq
          all_goals (refine ⟨hBack, ?_, ?_, by dsimp only; omega, hCpt⟩ <;> simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOs, hOd] at hCred hNonReb ⊢ <;> omega)
        · injection hStep with hS; subst hS; have hAmtLe : amount ≤ s.userCredits src := by simp [balanceOf, hOs] at hBal; omega
          cases src <;> cases dst <;> try exact absurd rfl hEq
          all_goals (refine ⟨hBack, ?_, ?_, by dsimp only; omega, hCpt⟩ <;> simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOs, hOd] at hCred hNonReb ⊢ <;> omega)
        · injection hStep with hS; subst hS; have hAmtLe : amount ≤ s.userCredits src := by simp [balanceOf, hOs] at hBal; omega
          cases src <;> cases dst <;> try exact absurd rfl hEq
          all_goals (refine ⟨hBack, ?_, ?_, hPart, hCpt⟩ <;> simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOs, hOd] at hCred hNonReb ⊢ <;> omega)
  | rebaseOptOut a =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hNotOpt, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNr, hStep⟩
      injection hStep with hS; subst hS; have hOpt : s.optedOut a = false := by cases h : s.optedOut a <;> simp_all
      cases a <;> (refine ⟨hBack, ?_, ?_, by dsimp only; omega, hCpt⟩ <;> simp [sumRebasingCredits, sumNonRebasingBal, updAcc, hOpt] at hCred hNonReb ⊢ <;> omega)

theorem stepRebase_preserves_inv (s : OriginWorld) (act : RebaseAction) (s' : OriginWorld)
    (hInv : OriginGlobalInv s) (hStep : stepRebase s act = .ok s') : OriginGlobalInv s' := by
  rcases hInv with ⟨hBack, hCred, hNonReb, hPart, hCpt⟩
  cases act with
  | accrueYield yieldAssets =>
      simp only [stepRebase] at hStep; injection hStep with hS; subst hS; exact ⟨by dsimp only; omega, hCred, hNonReb, hPart, hCpt⟩
  | rebase yield =>
      simp only [stepRebase] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNewCpt, hStep⟩; injection hStep with hS; subst hS
      refine ⟨by dsimp only; omega, hCred, hNonReb, by dsimp only; omega, ?_⟩
      dsimp only; simp only [beq_iff_eq] at hNewCpt; exact Nat.pos_of_ne_zero hNewCpt

/-- **Global Composition Theorem (Vault Backing & Credits Conservation)**:
    Arbitrary interleavings of `stepUser` and `stepRebase` preserve `OriginGlobalInv` (0 wrappers). -/
theorem origin_solvency_inductive (init : OriginWorld → Prop) (hInit : ∀ s, init s → OriginGlobalInv s) :
    ∀ s, Reachable (compose2 init stepUser stepRebase) s → OriginGlobalInv s :=
  compose2_inductive_invariant init OriginGlobalInv stepUser stepRebase hInit stepUser_preserves_inv stepRebase_preserves_inv

def initOriginWorld : OriginWorld where
  totalSupply := 1000; rebasingCredits := 1000; rebasingCreditsPerToken := ONE_E18; nonRebasingSupply := 0; vaultAssets := 1000
  userCredits := fun a => match a with | .alice => 1000 | .bob => 0 | .pool => 0
  optedOut    := fun _ => false
  oToken      := { tokenAddr := addr 0x856c, flags := { isRebasing := true, isUpgradeable := true } }

/-- **Real Seam / Counterexample Theorem (Rebasing Credit Rounding Short-Delivery)**:
    After `accrueYield 3` + `rebase 3` (`OUSD.changeSupply`, `OUSD.sol:615-617`),
    `balanceOf s2 .alice = 1002 < 1003 = s2.totalSupply` (1 wei rounding loss on `balanceOf`), and
    transferring `100` wei from `alice` to rebasing `pool` short-delivers 1 wei (`balanceOf s3 .pool = 99 < 100`),
    breaking naive ERC-20 balance-accounting lending pools while `OriginGlobalInv s3` still holds. -/
theorem counterexample_origin_rebasing_rounding_seam :
    ∃ s1 s2 s3,
      OriginGlobalInv initOriginWorld ∧ stepRebase initOriginWorld (.accrueYield 3) = .ok s1 ∧
      stepRebase s1 (.rebase 3) = .ok s2 ∧ balanceOf s2 .alice = 1002 ∧ s2.totalSupply = 1003 ∧
      stepUser s2 (.transfer .alice .pool 100) = .ok s3 ∧ OriginGlobalInv s3 ∧
      balanceOf s3 .pool = 99 ∧ balanceOf s3 .pool < 100 := by
  let s1 : OriginWorld := { initOriginWorld with vaultAssets := 1003 }
  let s2 : OriginWorld := { s1 with totalSupply := 1003, rebasingCreditsPerToken := 997008973080757727 }
  let u1 := updAcc s2.userCredits .alice (s2.userCredits .alice - 99)
  let s3 : OriginWorld := { s2 with userCredits := updAcc u1 .pool (u1 .pool + 99) }
  have h1 : stepRebase s1 (.rebase 3) = .ok s2 := by
    dsimp only [stepRebase, s1, s2]
    simp only [show initOriginWorld.totalSupply = 1000 from rfl,
               show initOriginWorld.rebasingCredits = 1000 from rfl,
               show initOriginWorld.nonRebasingSupply = 0 from rfl, ONE_E18]; simp
  have h2 : stepUser s2 (.transfer .alice .pool 100) = .ok s3 := by
    dsimp only [stepUser, balanceOf, s1, s2, s3, u1]
    simp only [show initOriginWorld.optedOut = fun _ => false from rfl,
               show initOriginWorld.userCredits = (fun a => match a with | .alice => 1000 | .bob => 0 | .pool => 0) from rfl,
               ONE_E18]; simp
  exact ⟨s1, s2, s3, ⟨by decide, rfl, rfl, by decide, by decide⟩, rfl, h1,
         by decide, rfl, h2, ⟨by decide, by decide, rfl, by decide, by decide⟩, by decide, by decide⟩

end Evm.Protocols.OriginProtocol
