/-
  Evm/Protocols/Lombard/Global.lean — Formal Verification of Lombard Finance (`StakedLBTC` / `LBTC`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next45/lombard/`):
    - `LBTC.sol` (lines 16-75, 102-198, 208-230, 238-272, 311-448)
    - `src/contracts/LBTC/interfaces/IStakedLBTC.sol` (lines 10-30)
    - `src/contracts/LBTC/interfaces/IBaseLBTC.sol`   (lines 7-104)

  Composes raw user actions (`mintWithProof` / `redeemForBtc` / `transfer` / `burnSelf`) and
  Consortium/Admin actions (`mintByMinter` / `burnByMinter` / `setPaused` / `setBurnCommission` /
  `setMinter`) via `Evm.Runtime.compose2_inductive_invariant` (zero artificial wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Lombard

open Evm.Vm Evm.Runtime

inductive LombardAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def LombardAccount.toAddr : LombardAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def ONE_BTC    : Nat := 10 ^ 8  -- `LBTC.sol:228-230` (`decimals() = 8`, satoshis)
def DUST_LIMIT : Nat := 546     -- Bitcoin P2PKH dust threshold (satoshis), `LBTC.sol:208-219`

/-- Global Lombard Finance (`StakedLBTC` behind `TransparentUpgradeableProxy`) state. -/
structure LombardWorld where
  totalSupply       : Nat                   -- `ERC20Upgradeable._totalSupply`
  btcCustodyBacking : Nat                   -- Off-chain Bitcoin custody backing (satoshis)
  burnCommission    : Nat                   -- `LBTC.sol:52, 188-192, 258-265` (`redeemFee`)
  paused            : Bool                  -- `LBTC.sol:110, 144, 357, 397` (`ERC20Pausable`)
  userBal           : LombardAccount → Nat  -- `ERC20Upgradeable._balances`
  minter            : Address → Bool        -- `LBTC.sol:152, 314, 446` (`MINTER_ROLE`)

def sumUserBal (s : LombardWorld) : Nat :=
  s.userBal .alice + s.userBal .bob + s.userBal .attacker + s.userBal .treasury

def updBal (f : LombardAccount → Nat) (a : LombardAccount) (v : Nat) : LombardAccount → Nat :=
  fun x => if x == a then v else f x

def updMinter (f : Address → Bool) (a : Address) (v : Bool) : Address → Bool :=
  fun x => if x == a then v else f x

/-- Verbatim unstake amount & dust check (`LBTC.sol:208-219`, `calcUnstakeRequestAmount`). -/
def calcUnstakeRequestAmount (s : LombardWorld) (amount : Nat) : Nat × Bool :=
  if amount ≤ s.burnCommission then (0, false)
  else let afterFee := amount - s.burnCommission; (afterFee, afterFee ≥ DUST_LIMIT)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | mintWithProof (recipient : LombardAccount) (btcDeposit depositFee : Nat)
  | redeemForBtc  (caller : LombardAccount) (amount : Nat)
  | transfer      (sender recipient : LombardAccount) (amount : Nat)
  | burnSelf      (caller : LombardAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive ConsortiumAdminAction where
  | mintByMinter      (caller : Address) (to : LombardAccount) (amount custodyAdded : Nat)
  | burnByMinter      (caller : Address) (fromAcc : LombardAccount) (amount : Nat)
  | setPaused         (flag : Bool)
  | setBurnCommission (newCommission : Nat)
  | setMinter         (account : Address) (enabled : Bool)
  deriving DecidableEq, Repr

def stepUser (s : LombardWorld) (act : UserAction) : RuntimeResult LombardWorld :=
  match act with
  | .mintWithProof recipient btcDeposit depositFee => -- `LBTC.sol:337-346`, `IBaseLBTC.sol:45-46`
      if s.paused then .error (.Revert "EnforcedPause")
      else if btcDeposit == 0 then .error (.Revert "ZeroDeposit")
      else if depositFee > btcDeposit then .error (.Revert "FeeExceedsDeposit")
      else
        let afterUser := updBal s.userBal recipient (s.userBal recipient + (btcDeposit - depositFee))
        .ok { s with
          totalSupply := s.totalSupply + btcDeposit
          btcCustodyBacking := s.btcCustodyBacking + btcDeposit
          userBal := updBal afterUser .treasury (afterUser .treasury + depositFee) }
  | .redeemForBtc caller amount => -- `LBTC.sol:418-432, 208-219`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount > s.userBal caller then .error (.Revert "ERC20InsufficientBalance")
      else if amount ≤ s.burnCommission then .error (.Revert "AmountBelowCommission")
      else if amount - s.burnCommission < DUST_LIMIT then .error (.Revert "BelowDustLimit")
      else
        .ok { s with
          totalSupply := s.totalSupply - amount
          btcCustodyBacking := s.btcCustodyBacking - (amount - s.burnCommission)
          userBal := updBal s.userBal caller (s.userBal caller - amount) }
  | .transfer sender recipient amount => -- `ERC20PausableUpgradeable._update` (`LBTC.sol:110`)
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount > s.userBal sender then .error (.Revert "ERC20InsufficientBalance")
      else
        let afterSub := updBal s.userBal sender (s.userBal sender - amount)
        .ok { s with userBal := updBal afterSub recipient (afterSub recipient + amount) }
  | .burnSelf caller amount => -- `LBTC.sol:436-438` (`burn(uint256)`)
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount > s.userBal caller then .error (.Revert "ERC20InsufficientBalance")
      else
        .ok { s with
          totalSupply := s.totalSupply - amount
          userBal := updBal s.userBal caller (s.userBal caller - amount) }

def stepConsortiumAdmin (s : LombardWorld) (act : ConsortiumAdminAction) : RuntimeResult LombardWorld :=
  match act with
  | .mintByMinter caller to amount custodyAdded => -- `LBTC.sol:311-316` (`onlyRole(MINTER_ROLE)`)
      if s.paused then .error (.Revert "EnforcedPause")
      else if !s.minter caller then .error (.Revert "AccessControlUnauthorizedAccount")
      else
        .ok { s with
          totalSupply := s.totalSupply + amount
          btcCustodyBacking := s.btcCustodyBacking + custodyAdded
          userBal := updBal s.userBal to (s.userBal to + amount) }
  | .burnByMinter caller fromAcc amount => -- `LBTC.sol:443-448` (`burn(address,uint256)`)
      if s.paused then .error (.Revert "EnforcedPause")
      else if !s.minter caller then .error (.Revert "AccessControlUnauthorizedAccount")
      else if amount > s.userBal fromAcc then .error (.Revert "ERC20InsufficientBalance")
      else
        .ok { s with
          totalSupply := s.totalSupply - amount
          userBal := updBal s.userBal fromAcc (s.userBal fromAcc - amount) }
  | .setPaused flag => .ok { s with paused := flag } -- `LBTC.sol:110, 144` (`PAUSER_ROLE`)
  | .setBurnCommission newCommission => .ok { s with burnCommission := newCommission } -- `LBTC.sol:188-192`
  | .setMinter account enabled => .ok { s with minter := updMinter s.minter account enabled } -- `LBTC.sol:152`

/-! ### Global Invariant & Wrapper-Free Composition -/

def LombardGlobalInv (s : LombardWorld) : Prop :=
  sumUserBal s = s.totalSupply

def lombardSystem (init : LombardWorld → Prop) :
    EvmSystem LombardWorld (Action2 UserAction ConsortiumAdminAction) :=
  compose2 init stepUser stepConsortiumAdmin

private theorem sum_upd_add (f : LombardAccount → Nat) (a : LombardAccount) (d : Nat) :
    (updBal f a (f a + d) .alice + updBal f a (f a + d) .bob +
     updBal f a (f a + d) .attacker + updBal f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by
  cases a <;> simp [updBal] <;> omega

private theorem sum_upd_sub (f : LombardAccount → Nat) (a : LombardAccount) (d : Nat) (h : d ≤ f a) :
    (updBal f a (f a - d) .alice + updBal f a (f a - d) .bob +
     updBal f a (f a - d) .attacker + updBal f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by
  cases a <;> simp [updBal] <;> omega

theorem stepUser_preserves_inv (s : LombardWorld) (act : UserAction) (s' : LombardWorld)
    (hInv : LombardGlobalInv s) (hStep : stepUser s act = .ok s') : LombardGlobalInv s' := by
  cases act with
  | mintWithProof recipient btcDeposit depositFee =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩; injection hStep with hEq; subst hEq
      have h1 := sum_upd_add s.userBal recipient (btcDeposit - depositFee)
      have h2 := sum_upd_add (updBal s.userBal recipient (s.userBal recipient + (btcDeposit - depositFee)))
        .treasury depositFee
      simp only [LombardGlobalInv, sumUserBal] at *; omega
  | redeemForBtc caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userBal caller amount (by omega)
      simp only [LombardGlobalInv, sumUserBal] at *; omega
  | transfer sender recipient amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userBal sender amount (by omega)
      have hAdd := sum_upd_add (updBal s.userBal sender (s.userBal sender - amount)) recipient amount
      simp only [LombardGlobalInv, sumUserBal] at *; omega
  | burnSelf caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userBal caller amount (by omega)
      simp only [LombardGlobalInv, sumUserBal] at *; omega

theorem stepConsortiumAdmin_preserves_inv (s : LombardWorld) (act : ConsortiumAdminAction)
    (s' : LombardWorld) (hInv : LombardGlobalInv s)
    (hStep : stepConsortiumAdmin s act = .ok s') : LombardGlobalInv s' := by
  cases act with
  | mintByMinter caller to amount custodyAdded =>
      simp only [stepConsortiumAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userBal to amount
      simp only [LombardGlobalInv, sumUserBal] at *; omega
  | burnByMinter caller fromAcc amount =>
      simp only [stepConsortiumAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userBal fromAcc amount (by omega)
      simp only [LombardGlobalInv, sumUserBal] at *; omega
  | setPaused flag =>
      simp only [stepConsortiumAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | setBurnCommission newCommission =>
      simp only [stepConsortiumAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | setMinter account enabled =>
      simp only [stepConsortiumAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv

/-- **Inductive LBTC Supply Conservation Theorem**: `sumUserBal s = s.totalSupply` across all reachable states. -/
theorem lombard_supply_conservation_inductive (init : LombardWorld → Prop)
    (hInit : ∀ s, init s → LombardGlobalInv s) :
    ∀ s, Reachable (lombardSystem init) s → LombardGlobalInv s :=
  compose2_inductive_invariant init LombardGlobalInv stepUser stepConsortiumAdmin
    hInit stepUser_preserves_inv stepConsortiumAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Pause + Custodial Trust + Burn-Commission Dust Seam) -/

def consortiumMinterAddr : Address := addr 0xC045

def witnessLombardState : LombardWorld := {
  totalSupply       := 100 * ONE_BTC
  btcCustodyBacking := 100 * ONE_BTC
  burnCommission    := 10000 -- 0.0001 BTC redeem fee (`LBTC.sol:52, 258-265`)
  paused            := false
  userBal           := fun a =>
    if a == .alice then 60 * ONE_BTC else if a == .bob then 39 * ONE_BTC
    else if a == .attacker then ONE_BTC else 0
  minter            := fun a => a == consortiumMinterAddr }

theorem witnessLombardState_valid : LombardGlobalInv witnessLombardState := rfl

/-- **Real Seam / Counterexample Theorem**:
    1. **Burn-Commission Dust Seam** (`LBTC.sol:208-219, 418-432`): `redeemForBtc` with
       `amount - burnCommission < DUST_LIMIT` reverts (`"BelowDustLimit"`) even while unpaused.
    2. **Global Pause DoS Seam** (`LBTC.sol:110, 144, 421`): `PAUSER_ROLE` sets `paused = true`,
       preserving `LombardGlobalInv`, yet blocking `transfer` and `redeemForBtc` (`"EnforcedPause"`).
    3. **Consortium Custodial Trust Seam** (`LBTC.sol:311-316`): `MINTER_ROLE` mints `50 BTC` of LBTC
       with `0` BTC custody added, preserving `LombardGlobalInv` while breaking 1:1 backing. -/
theorem counterexample_lombard_pause_or_custody_seam :
    LombardGlobalInv witnessLombardState ∧
    stepUser witnessLombardState (.redeemForBtc .attacker 10500) = .error (.Revert "BelowDustLimit") ∧
    (∃ sPaused, stepConsortiumAdmin witnessLombardState (.setPaused true) = .ok sPaused ∧
      LombardGlobalInv sPaused ∧
      stepUser sPaused (.transfer .alice .bob ONE_BTC) = .error (.Revert "EnforcedPause") ∧
      stepUser sPaused (.redeemForBtc .alice ONE_BTC) = .error (.Revert "EnforcedPause")) ∧
    (∃ sUnbacked, stepConsortiumAdmin witnessLombardState
        (.mintByMinter consortiumMinterAddr .treasury (50 * ONE_BTC) 0) = .ok sUnbacked ∧
      LombardGlobalInv sUnbacked ∧
      sUnbacked.totalSupply > sUnbacked.btcCustodyBacking) :=
  ⟨witnessLombardState_valid, rfl,
   ⟨{ witnessLombardState with paused := true }, rfl, rfl, rfl, rfl⟩,
   ⟨{ witnessLombardState with
        totalSupply := 150 * ONE_BTC
        userBal := updBal witnessLombardState.userBal .treasury (50 * ONE_BTC) },
    rfl, rfl, by decide⟩⟩

end Evm.Protocols.Lombard
