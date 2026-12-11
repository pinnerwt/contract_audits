/-
  Evm/Protocols/SolvProtocol/Global.lean — Formal Verification of Solv Protocol (`SolvBTC`)
  Sources (`/home/pgi/trading/audits/evm-next65/solv/contracts/`):
    - `SolvBTC.sol` (29-30, 87-100), `SolvBTCV2_1.sol` (37-47, 101-120)
    - `SolvBTCV3.sol` (18-51), `SolvBTCV3_1.sol` (13-59)
    - `access/BlacklistableUpgradeable.sol` (15-18, 56-88, 142-159)
    - `SolvBTCMultiAssetPool.sol` (43-108), `SolvBTCRouter.sol` (248-329)
  Composes `stepUser` + `stepAdmin` via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.SolvProtocol
open Evm.Vm Evm.Runtime

inductive SolvAccount where | alice | bob | attacker | poolMinter deriving DecidableEq, Repr, Inhabited
def SolvAccount.toAddr : SolvAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .poolMinter => addr 0x5017

def ONE_BTC_WEI : Nat := 10 ^ 18  -- 1 SolvBTC (18 decimals, `ERC20Upgradeable`)

/-- Global Solv Protocol (`SolvBTCV3_1` + `SolvBTCMultiAssetPool`) state. -/
structure SolvWorld where
  totalSupply       : Nat                 -- `ERC20Upgradeable.totalSupply()`
  btcReserveBacking : Nat                 -- `SolvBTCMultiAssetPool.getSftSlotBalance`
  blacklisted       : SolvAccount → Bool  -- `BlacklistableUpgradeable._blacklisted` (`:16`)
  paused            : Bool                -- `PausableUpgradeable.paused()` (`SolvBTCV3_1.sol:13`)
  userBal           : SolvAccount → Nat   -- `ERC20Upgradeable.balanceOf`
  minter            : SolvAccount         -- `SOLVBTC_MINTER_ROLE` holder (`SolvBTCV2_1.sol:37`)

def sumUserBal (s : SolvWorld) : Nat :=
  s.userBal .alice + s.userBal .bob + s.userBal .attacker + s.userBal .poolMinter
def updBal (f : SolvAccount → Nat) (a : SolvAccount) (v : Nat) : SolvAccount → Nat :=
  fun x => if x == a then v else f x
def updBool (f : SolvAccount → Bool) (a : SolvAccount) (v : Bool) : SolvAccount → Bool :=
  fun x => if x == a then v else f x

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | transfer       (sender recipient : SolvAccount) (amount : Nat)
  | depositAndMint (user : SolvAccount) (amount : Nat)
  | redeemAndBurn  (user : SolvAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive AdminAction where
  | minterDirectMint  (caller recipient : SolvAccount) (amount : Nat)
  | addBlacklist      (acct : SolvAccount)
  | removeBlacklist   (acct : SolvAccount)
  | destroyBlackFunds (acct : SolvAccount) (amount : Nat)
  | pause
  | unpause
  | setMinter         (newMinter : SolvAccount)
  deriving DecidableEq, Repr

/-- Raw user transitions (`SolvBTCV3_1._update:57-59`, `SolvBTCV3._update:42-51`,
    `SolvBTCRouter.createSubscription:248-291`, `SolvBTCMultiAssetPool.deposit:43-78, withdraw:80-108`). -/
def stepUser (s : SolvWorld) (act : UserAction) : RuntimeResult SolvWorld :=
  match act with
  | .transfer sender recipient amount =>
      if s.paused then .error (.Revert "EnforcedPause")
      else if s.blacklisted sender || s.blacklisted recipient then
        .error (.Revert "BlacklistableBlacklistedAccount")
      else if amount > s.userBal sender then .error (.Revert "ERC20InsufficientBalance")
      else
        let afterSub := updBal s.userBal sender (s.userBal sender - amount)
        .ok { s with userBal := updBal afterSub recipient (afterSub recipient + amount) }
  | .depositAndMint user amount =>
      if amount == 0 then .error (.Revert "SolvBTCZeroValueNotAllowed")
      else if s.paused then .error (.Revert "EnforcedPause")
      else if s.blacklisted user || s.blacklisted s.minter then
        .error (.Revert "BlacklistableBlacklistedAccount")
      else
        .ok { s with
          totalSupply       := s.totalSupply + amount
          btcReserveBacking := s.btcReserveBacking + amount
          userBal           := updBal s.userBal user (s.userBal user + amount) }
  | .redeemAndBurn user amount =>
      if amount == 0 then .error (.Revert "SolvBTCZeroValueNotAllowed")
      else if s.paused then .error (.Revert "EnforcedPause")
      else if s.blacklisted user || s.blacklisted s.minter then
        .error (.Revert "BlacklistableBlacklistedAccount")
      else if amount > s.userBal user then .error (.Revert "ERC20InsufficientBalance")
      else if amount > s.btcReserveBacking then
        .error (.Revert "SolvBTCMultiAssetPool: insufficient balance")
      else
        .ok { s with
          totalSupply       := s.totalSupply - amount
          btcReserveBacking := s.btcReserveBacking - amount
          userBal           := updBal s.userBal user (s.userBal user - amount) }

/-- Raw admin / privileged-role transitions (`SolvBTCV2_1.mint:101-106`,
    `BlacklistableUpgradeable.addBlacklist:67-88`, `SolvBTCV3.destroyBlackFunds:24-30`,
    `SolvBTCV3_1.pause:49-55`). -/
def stepAdmin (s : SolvWorld) (act : AdminAction) : RuntimeResult SolvWorld :=
  match act with
  | .minterDirectMint caller recipient amount => -- `SolvBTCV2_1.sol:101-106` (no reserve check!)
      if caller != s.minter then .error (.Revert "AccessControlUnauthorizedAccount")
      else if amount == 0 then .error (.Revert "SolvBTCZeroValueNotAllowed")
      else if s.paused then .error (.Revert "EnforcedPause")
      else if s.blacklisted recipient || s.blacklisted caller then
        .error (.Revert "BlacklistableBlacklistedAccount")
      else
        .ok { s with
          totalSupply := s.totalSupply + amount
          userBal     := updBal s.userBal recipient (s.userBal recipient + amount) }
  | .addBlacklist acct => -- `BlacklistableUpgradeable.sol:67-69, 142-149`
      .ok { s with blacklisted := updBool s.blacklisted acct true }
  | .removeBlacklist acct => -- `BlacklistableUpgradeable.sol:86-88, 155-159`
      .ok { s with blacklisted := updBool s.blacklisted acct false }
  | .destroyBlackFunds acct amount => -- `SolvBTCV3.sol:24-30` (bypasses `notBlacklisted` via `super._update`)
      if !s.blacklisted acct then .error (.Revert "SolvBTCNotBlacklisted")
      else if amount > s.userBal acct then .error (.Revert "ERC20InsufficientBalance")
      else
        .ok { s with
          totalSupply := s.totalSupply - amount
          userBal     := updBal s.userBal acct (s.userBal acct - amount) }
  | .pause => -- `SolvBTCV3_1.sol:49-51`
      if s.paused then .error (.Revert "EnforcedPause")
      else .ok { s with paused := true }
  | .unpause => -- `SolvBTCV3_1.sol:53-55`
      if !s.paused then .error (.Revert "ExpectedPause")
      else .ok { s with paused := false }
  | .setMinter newMinter => -- `AccessControlUpgradeable.grantRole(SOLVBTC_MINTER_ROLE)`
      .ok { s with minter := newMinter }

/-! ### Global Invariant & Wrapper-Free Composition -/

/-- **SolvBTC Supply Conservation Invariant**: total supply equals the exact sum of all user balances. -/
def SolvGlobalInv (s : SolvWorld) : Prop :=
  sumUserBal s = s.totalSupply

def solvSystem (init : SolvWorld → Prop) :
    EvmSystem SolvWorld (Action2 UserAction AdminAction) :=
  compose2 init stepUser stepAdmin

private theorem sum_upd_add (f : SolvAccount → Nat) (a : SolvAccount) (d : Nat) :
    (updBal f a (f a + d) .alice + updBal f a (f a + d) .bob +
     updBal f a (f a + d) .attacker + updBal f a (f a + d) .poolMinter) =
    (f .alice + f .bob + f .attacker + f .poolMinter) + d := by
  cases a <;> simp [updBal] <;> omega

private theorem sum_upd_sub (f : SolvAccount → Nat) (a : SolvAccount) (d : Nat) (h : d ≤ f a) :
    (updBal f a (f a - d) .alice + updBal f a (f a - d) .bob +
     updBal f a (f a - d) .attacker + updBal f a (f a - d) .poolMinter) + d =
    (f .alice + f .bob + f .attacker + f .poolMinter) := by
  cases a <;> simp [updBal] <;> omega

private theorem user_le_sum (s : SolvWorld) (a : SolvAccount) : s.userBal a ≤ sumUserBal s := by
  cases a <;> simp [sumUserBal] <;> omega

theorem stepUser_preserves_inv (s : SolvWorld) (act : UserAction) (s' : SolvWorld)
    (hInv : SolvGlobalInv s) (hStep : stepUser s act = .ok s') : SolvGlobalInv s' := by
  cases act with
  | transfer sender recipient amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userBal sender amount (by omega)
      have hAdd := sum_upd_add (updBal s.userBal sender (s.userBal sender - amount)) recipient amount
      simp only [SolvGlobalInv, sumUserBal] at *; omega
  | depositAndMint user amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userBal user amount
      simp only [SolvGlobalInv, sumUserBal] at *; omega
  | redeemAndBurn user amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hLeSum := user_le_sum s user
      have hSub := sum_upd_sub s.userBal user amount (by omega)
      simp only [SolvGlobalInv, sumUserBal] at *; omega

theorem stepAdmin_preserves_inv (s : SolvWorld) (act : AdminAction) (s' : SolvWorld)
    (hInv : SolvGlobalInv s) (hStep : stepAdmin s act = .ok s') : SolvGlobalInv s' := by
  cases act with
  | minterDirectMint caller recipient amount =>
      simp only [stepAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userBal recipient amount
      simp only [SolvGlobalInv, sumUserBal] at *; omega
  | addBlacklist _    => simp only [stepAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | removeBlacklist _ => simp only [stepAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | destroyBlackFunds acct amount =>
      simp only [stepAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hLeSum := user_le_sum s acct
      have hSub := sum_upd_sub s.userBal acct amount (by omega)
      simp only [SolvGlobalInv, sumUserBal] at *; omega
  | pause => simp only [stepAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | unpause => simp only [stepAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | setMinter _ => simp only [stepAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv

/-- **Inductive SolvBTC Supply Conservation Theorem**:
    `sumUserBal = totalSupply` across all reachable states under raw `stepUser ⊕ stepAdmin`. -/
theorem solv_supply_conservation_inductive (init : SolvWorld → Prop)
    (hInit : ∀ s, init s → SolvGlobalInv s) :
    ∀ s, Reachable (solvSystem init) s → SolvGlobalInv s :=
  compose2_inductive_invariant init SolvGlobalInv stepUser stepAdmin
    hInit stepUser_preserves_inv stepAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Unbacked Minter Mint + Blacklist/Pause Freeze) -/

def witnessSolvState : SolvWorld := {
  totalSupply := 100 * ONE_BTC_WEI, btcReserveBacking := 100 * ONE_BTC_WEI
  blacklisted := fun _ => false, paused := false, minter := .poolMinter
  userBal     := fun a =>
    if a == .alice then 60 * ONE_BTC_WEI else if a == .bob then 39 * ONE_BTC_WEI
    else if a == .attacker then ONE_BTC_WEI else 0 }

theorem witnessSolvState_valid :
    SolvGlobalInv witnessSolvState ∧ witnessSolvState.btcReserveBacking = witnessSolvState.totalSupply := ⟨rfl, rfl⟩

/-- **Real Seam / Counterexample Theorem**:
    1. **Unbacked Minter Mint Seam** (`SolvBTC.sol:87-90`, `SolvBTCV2_1.sol:101-106`):
       `SOLVBTC_MINTER_ROLE` can call `mint` with zero BTC reserve deposit, preserving `SolvGlobalInv`
       yet breaking 1:1 backing (`btcReserveBacking < totalSupply`).
    2. **Blacklist Freeze & Confiscation Seam** (`BlacklistableUpgradeable.sol:67-69`,
       `SolvBTCV3.sol:24-30, 42-51`): `addBlacklist .alice` blocks `transfer` and `redeemAndBurn`
       (`BlacklistableBlacklistedAccount`) and enables unilateral `destroyBlackFunds` to `0`.
    3. **Global Pause Freeze Seam** (`SolvBTCV3_1.sol:49-51, 57-59`): `pause` preserves
       `SolvGlobalInv` yet reverts all user `transfer` and `redeemAndBurn` calls (`EnforcedPause`). -/
theorem counterexample_solv_minter_and_freeze_seam :
    SolvGlobalInv witnessSolvState ∧
    (∃ sUnbacked,
      stepAdmin witnessSolvState (.minterDirectMint .poolMinter .attacker (50 * ONE_BTC_WEI)) = .ok sUnbacked ∧
      SolvGlobalInv sUnbacked ∧ sUnbacked.btcReserveBacking < sUnbacked.totalSupply) ∧
    (∃ sBlk,
      stepAdmin witnessSolvState (.addBlacklist .alice) = .ok sBlk ∧
      SolvGlobalInv sBlk ∧
      stepUser sBlk (.transfer .alice .bob ONE_BTC_WEI) = .error (.Revert "BlacklistableBlacklistedAccount") ∧
      stepUser sBlk (.redeemAndBurn .alice ONE_BTC_WEI) = .error (.Revert "BlacklistableBlacklistedAccount") ∧
      (∃ sSeized, stepAdmin sBlk (.destroyBlackFunds .alice (60 * ONE_BTC_WEI)) = .ok sSeized ∧
        SolvGlobalInv sSeized ∧ sSeized.userBal .alice = 0)) ∧
    (∃ sPaused,
      stepAdmin witnessSolvState .pause = .ok sPaused ∧
      SolvGlobalInv sPaused ∧
      stepUser sPaused (.transfer .alice .bob ONE_BTC_WEI) = .error (.Revert "EnforcedPause") ∧
      stepUser sPaused (.redeemAndBurn .alice ONE_BTC_WEI) = .error (.Revert "EnforcedPause")) :=
  ⟨rfl,
   ⟨_, rfl, rfl, by decide⟩,
   ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl, rfl⟩⟩,
   ⟨_, rfl, rfl, rfl, rfl⟩⟩

end Evm.Protocols.SolvProtocol
