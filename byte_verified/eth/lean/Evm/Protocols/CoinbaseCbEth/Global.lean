/-
  Evm/Protocols/CoinbaseCbEth/Global.lean — Formal Model & Verification of Coinbase Wrapped Staked ETH (cbETH)

  Verbatim Ethereum mainnet Solidity 0.6.12 + SafeMath references:
    - `cbETH.sol` (`StakedTokenV1`): L33 (`is FiatTokenV2_1`), L38-47 (storage slots), L65-71 (`onlyOracle`),
        L77-91 (`updateOracle`), L97-107 (`updateExchangeRate`: ONLY `newExchangeRate > 0` — NO rate-change cap,
        NO `>= 1e18` floor, NO cooldown, NO `whenNotPaused`), L124-129 (`exchangeRate`)
    - `FiatTokenV1.sol`: L37, L113-136 (`mint`), L244-264 (`transferFrom`), L272-305 (`transfer`/`_transfer`), L347-361 (`burn`)
    - `Blacklistable.sol`: L34-35, L56-62 (`notBlacklisted`), L76-88 (`blacklist`/`unBlacklist`)
    - `Pausable.sol`: L48-49, L54-57 (`whenNotPaused`), L70-81 (`pause`/`unpause`)
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.CoinbaseCbEth
open Evm.Vm Evm.Runtime

def EXCHANGE_RATE_UNIT : Nat := 10 ^ 18   -- `cbETH.sol:121`
def ZERO_ADDR : Address := addr 0

/-! ### Finite-Support Multi-Account Ledger Helpers -/

def sumBalances (accs : List Address) (bal : Address → Nat) : Nat :=
  match accs with | [] => 0 | a :: rest => bal a + sumBalances rest bal

theorem sumBalances_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) :
    sumBalances accs f = sumBalances accs g := by
  induction accs with | nil => rfl | cons a rest ih => simp only [sumBalances]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumBalances_add_mem (accs : List Address) (hnd : accs.Nodup) (bal : Address → Nat) (target : Address) (amt : Nat) (hmem : target ∈ accs) :
    sumBalances accs (fun x => if x == target then bal x + amt else bal x) = sumBalances accs bal + amt := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumBalances]; rcases List.nodup_cons.mp hnd with ⟨hnm, hndR⟩
    by_cases heq : a = target
    · subst heq
      have hc : sumBalances rest (fun x => if x == a then bal x + amt else bal x) = sumBalances rest bal :=
        sumBalances_congr rest _ _ (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun h => hnm (h ▸ hx)); simp [hne])
      rw [hc]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : target ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      rw [ih hndR hmR, beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem sumBalances_sub_mem (accs : List Address) (hnd : accs.Nodup) (bal : Address → Nat) (target : Address) (amt : Nat)
    (hmem : target ∈ accs) (hle : amt ≤ bal target) :
    sumBalances accs (fun x => if x == target then bal x - amt else bal x) + amt = sumBalances accs bal := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumBalances]; rcases List.nodup_cons.mp hnd with ⟨hnm, hndR⟩
    by_cases heq : a = target
    · subst heq
      have hc : sumBalances rest (fun x => if x == a then bal x - amt else bal x) = sumBalances rest bal :=
        sumBalances_congr rest _ _ (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun h => hnm (h ▸ hx)); simp [hne])
      rw [hc]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : target ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Protocol State (`CbEthWorld`) & Raw Subsystems (Zero Wrapper Guards) -/

structure CbEthWorld where
  totalSupply     : Nat             -- `FiatTokenV1.sol:49`
  exchangeRate    : Nat             -- scaled by 1e18 (`cbETH.sol:45, 121-129`)
  paused          : Bool            -- `Pausable.sol:49`
  blacklisted     : Address → Bool  -- `Blacklistable.sol:35`
  balances        : Address → Nat   -- `FiatTokenV1.sol:47`
  minters         : Address → Bool  -- `FiatTokenV1.sol:50`
  minterAllowed   : Address → Nat   -- `FiatTokenV1.sol:51`
  oracle          : Address         -- `cbETH.sol:38, 113-118`
  pauser          : Address         -- `Pausable.sol:48`
  blacklister     : Address         -- `Blacklistable.sol:34`
  trackedAccounts : List Address

def backingValue (s : CbEthWorld) (account : Address) : Nat := (s.balances account * s.exchangeRate) / EXCHANGE_RATE_UNIT
def creditAccount (s : CbEthWorld) (to : Address) (amt : Nat) : CbEthWorld :=
  { s with balances := fun x => if x == to then s.balances x + amt else s.balances x
           trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }
def debitAccount (s : CbEthWorld) (fromAddr : Address) (amt : Nat) : CbEthWorld :=
  { s with balances := fun x => if x == fromAddr then s.balances x - amt else s.balances x }

inductive UserAction where | transfer (sender to : Address) (amount : Nat) deriving DecidableEq, Repr
inductive AdminAction where
  | mint (minter to : Address) (amount : Nat) | burn (minter : Address) (amount : Nat)
  | updateExchangeRate (caller : Address) (newRate : Nat)
  | blacklist (caller target : Address) | unBlacklist (caller target : Address)
  | pause (caller : Address) | unpause (caller : Address)
  deriving DecidableEq, Repr

/-- Subsystem A: Permissionless ERC-20 user actions (`FiatTokenV1.sol:272-305`). -/
def stepUser (s : CbEthWorld) (act : UserAction) : RuntimeResult CbEthWorld := match act with
  | .transfer sender to amount =>
      if s.paused then .error .Paused
      else if s.blacklisted sender || s.blacklisted to then .error .Blacklisted
      else if sender == ZERO_ADDR || to == ZERO_ADDR then .error (.Revert "ERC20: zero address")
      else if amount > s.balances sender then .error .InsufficientBalance
      else if sender == to then .ok s
      else .ok (creditAccount (debitAccount s sender amount) to amount)

/-- Subsystem B: Privileged minter / oracle / blacklister / pauser actions
    (`FiatTokenV1.sol:113-136, 347-361`, `cbETH.sol:97-107`, `Blacklistable.sol:76-88`, `Pausable.sol:70-81`). -/
def stepAdmin (s : CbEthWorld) (act : AdminAction) : RuntimeResult CbEthWorld := match act with
  | .mint minter to amount =>
      if s.paused then .error .Paused else if !s.minters minter then .error .Unauthorized
      else if s.blacklisted minter || s.blacklisted to then .error .Blacklisted
      else if to == ZERO_ADDR then .error (.Revert "FiatToken: mint to the zero address")
      else if amount == 0 then .error (.Revert "FiatToken: mint amount not greater than 0")
      else if amount > s.minterAllowed minter then .error (.Revert "FiatToken: mint amount exceeds minterAllowance")
      else
        let s1 := creditAccount s to amount
        .ok { s1 with totalSupply := s.totalSupply + amount,
                      minterAllowed := fun x => if x == minter then s.minterAllowed x - amount else s.minterAllowed x }
  | .burn minter amount =>
      if s.paused then .error .Paused else if !s.minters minter then .error .Unauthorized
      else if s.blacklisted minter then .error .Blacklisted
      else if amount == 0 then .error (.Revert "FiatToken: burn amount not greater than 0")
      else if amount > s.balances minter then .error .InsufficientBalance
      else .ok { debitAccount s minter amount with totalSupply := s.totalSupply - amount }
  | .updateExchangeRate caller newRate => -- `cbETH.sol:97-107`: ONLY checks `newRate > 0`
      if caller != s.oracle then .error .Unauthorized else if newRate == 0 then .error (.Revert "StakedTokenV1: new exchange rate cannot be 0") else .ok { s with exchangeRate := newRate }
  | .blacklist caller target => if caller != s.blacklister then .error .Unauthorized else .ok { s with blacklisted := fun x => if x == target then true else s.blacklisted x }
  | .unBlacklist caller target => if caller != s.blacklister then .error .Unauthorized else .ok { s with blacklisted := fun x => if x == target then false else s.blacklisted x }
  | .pause caller => if caller != s.pauser then .error .Unauthorized else .ok { s with paused := true }
  | .unpause caller => if caller != s.pauser then .error .Unauthorized else .ok { s with paused := false }

/-! ### Global Invariant & Compositional Proof (`compose2_inductive_invariant`) -/

def initCbEth (s : CbEthWorld) : Prop :=
  s.totalSupply = 0 ∧ s.exchangeRate > 0 ∧ s.paused = false ∧ s.trackedAccounts = [] ∧ (∀ a, s.balances a = 0)

def GlobalInv (s : CbEthWorld) : Prop :=
  s.trackedAccounts.Nodup ∧ (∀ a, a ∉ s.trackedAccounts → s.balances a = 0) ∧
  s.totalSupply = sumBalances s.trackedAccounts s.balances ∧ s.exchangeRate > 0

theorem creditAccount_props (s : CbEthWorld) (to : Address) (amt : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0) :
    (creditAccount s to amt).trackedAccounts.Nodup ∧
    (∀ a, a ∉ (creditAccount s to amt).trackedAccounts → (creditAccount s to amt).balances a = 0) ∧
    sumBalances (creditAccount s to amt).trackedAccounts (creditAccount s to amt).balances =
      sumBalances s.trackedAccounts s.balances + amt := by
  unfold creditAccount; by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]
    refine ⟨hnd, fun a ha => by have hne : (a == to) = false := beq_false_of_ne (fun h => ha (h ▸ hmem)); simp [hne, hsupp a ha],
      sumBalances_add_mem s.trackedAccounts hnd s.balances to amt hmem⟩
  · simp only [hmem, ↓reduceIte]; refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, ?_, ?_⟩
    · intro a ha; have hne : a ≠ to := fun h => ha (h ▸ List.Mem.head _); simp [beq_false_of_ne hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))]
    · simp only [sumBalances, beq_self_eq_true, ↓reduceIte, hsupp to hmem]
      have hc : sumBalances s.trackedAccounts (fun x => if x == to then s.balances x + amt else s.balances x) = sumBalances s.trackedAccounts s.balances :=
        sumBalances_congr _ _ _ (fun x hx => by have hne : (x == to) = false := beq_false_of_ne (fun h => hmem (h ▸ hx)); simp [hne])
      rw [hc]; omega

theorem debitAccount_props (s : CbEthWorld) (fromAddr : Address) (amt : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0) (hle : amt ≤ s.balances fromAddr) :
    (debitAccount s fromAddr amt).trackedAccounts.Nodup ∧
    (∀ a, a ∉ (debitAccount s fromAddr amt).trackedAccounts → (debitAccount s fromAddr amt).balances a = 0) ∧
    sumBalances (debitAccount s fromAddr amt).trackedAccounts (debitAccount s fromAddr amt).balances + amt =
      sumBalances s.trackedAccounts s.balances := by
  unfold debitAccount; refine ⟨hnd, ?_, ?_⟩
  · intro a ha; by_cases heq : a = fromAddr
    · subst heq; simp [hsupp a ha]
    · simp [beq_false_of_ne heq, hsupp a ha]
  · by_cases hmem : fromAddr ∈ s.trackedAccounts
    · exact sumBalances_sub_mem s.trackedAccounts hnd s.balances fromAddr amt hmem hle
    · have h0 := hsupp fromAddr hmem; have hamt0 : amt = 0 := by omega
      subst hamt0; dsimp only
      have hc : sumBalances s.trackedAccounts (fun x => if x == fromAddr then s.balances x - 0 else s.balances x) =
          sumBalances s.trackedAccounts s.balances := sumBalances_congr _ _ _ (fun x _ => by split <;> omega)
      rw [hc]; omega

theorem stepUser_preserves_inv (s : CbEthWorld) (act : UserAction) (s' : CbEthWorld)
    (hInv : GlobalInv s) (hst : stepUser s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hsum, hrate⟩
  cases act with | transfer sender to amount =>
    unfold stepUser at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    have hle : amount ≤ s.balances sender := by omega
    by_cases hsame : (sender == to) = true
    · simp [hsame] at hst; subst hst; exact ⟨hnd, hsupp, hsum, hrate⟩
    · simp [hsame] at hst; subst hst
      rcases debitAccount_props s sender amount hnd hsupp hle with ⟨hnd1, hsupp1, hsum1⟩
      rcases creditAccount_props (debitAccount s sender amount) to amount hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
      exact ⟨hnd2, hsupp2, by change s.totalSupply = _; omega, hrate⟩

theorem stepAdmin_preserves_inv (s : CbEthWorld) (act : AdminAction) (s' : CbEthWorld)
    (hInv : GlobalInv s) (hst : stepAdmin s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hsum, hrate⟩
  cases act with
  | mint minter to amount =>
    unfold stepAdmin at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'
    rcases creditAccount_props s to amount hnd hsupp with ⟨hnd', hsupp', hsum'⟩; exact ⟨hnd', hsupp', by simp [hsum, hsum'], hrate⟩
  | burn minter amount =>
    unfold stepAdmin at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; have hle : amount ≤ s.balances minter := by omega
    injection hst with hs'; subst hs'
    rcases debitAccount_props s minter amount hnd hsupp hle with ⟨hnd1, hsupp1, hsum1⟩; exact ⟨hnd1, hsupp1, by dsimp; omega, hrate⟩
  | updateExchangeRate caller newRate =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨h0, hst⟩ := ite_err_eq_ok hst
    have hpos : newRate > 0 := by cases newRate with | zero => simp at h0 | succ n => omega
    injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hsum, hpos⟩
  | blacklist _ _ | unBlacklist _ _ | pause _ | unpause _ =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hsum, hrate⟩

def cbethSystem : EvmSystem CbEthWorld (Action2 UserAction AdminAction) := compose2 initCbEth stepUser stepAdmin

/-- **Theorem (a)**: Total supply & multi-account balance conservation holds inductively (`compose2_inductive_invariant`). -/
theorem cbeth_supply_conservation_inductive : ∀ s, Reachable cbethSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initCbEth GlobalInv stepUser stepAdmin
  · intro s ⟨hsup, hrate, _, hacc, hbal⟩; exact ⟨by rw [hacc]; exact List.nodup_nil, fun a _ => hbal a, by rw [hsup, hacc]; rfl, hrate⟩
  · exact stepUser_preserves_inv
  · exact stepAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Real Audit Seam) -/
def sampleInit : CbEthWorld :=
  { totalSupply := 0, exchangeRate := 108 * 10 ^ 16, paused := false, blacklisted := fun _ => false,
    balances := fun _ => 0, minters := fun x => x == addr 4,
    minterAllowed := fun x => if x == addr 4 then 1000 * EXCHANGE_RATE_UNIT else 0,
    oracle := addr 1, pauser := addr 2, blacklister := addr 3, trackedAccounts := [] }
theorem sampleInit_valid : initCbEth sampleInit :=
  ⟨rfl, Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), rfl, rfl, fun _ => rfl⟩

/-- **Counterexample (b) — Blacklist Freeze While Unpaused + Uncapped Oracle Rate Drop Seam**
    (`Blacklistable.sol:76-79`, `FiatTokenV1.sol:275-277`, `cbETH.sol:97-107`). -/
theorem counterexample_cbeth_blacklist_and_rate_seam :
    ∃ (s2 s3 : CbEthWorld) (user : Address),
      Reachable cbethSystem s2 ∧ s2.paused = false ∧ s2.balances user > 0 ∧
      (∀ to amt, stepUser s2 (.transfer user to amt) = .error .Blacklisted) ∧
      stepAdmin s2 (.updateExchangeRate s2.oracle 1) = .ok s3 ∧
      GlobalInv s3 ∧ s3.balances user = s2.balances user ∧ backingValue s3 user < backingValue s2 user := by
  let user := addr 42; let amt := 10 * EXCHANGE_RATE_UNIT
  let s1 := { creditAccount sampleInit user amt with
              totalSupply := sampleInit.totalSupply + amt,
              minterAllowed := fun x => if x == addr 4 then sampleInit.minterAllowed x - amt else sampleInit.minterAllowed x }
  have hmint : cbethSystem.step sampleInit (.b (.mint (addr 4) user amt)) = .ok s1 := rfl
  let s2 := { s1 with blacklisted := fun x => if x == user then true else s1.blacklisted x }
  have hbl : cbethSystem.step s1 (.b (.blacklist (addr 3) user)) = .ok s2 := rfl
  let s3 := { s2 with exchangeRate := 1 }
  have hrate : stepAdmin s2 (.updateExchangeRate s2.oracle 1) = .ok s3 := rfl
  have hrateSys : cbethSystem.step s2 (.b (.updateExchangeRate s2.oracle 1)) = .ok s3 := hrate
  have hr2 : Reachable cbethSystem s2 := Reachable.step (Reachable.step (Reachable.init sampleInit_valid) hmint) hbl
  have hr3 : Reachable cbethSystem s3 := Reachable.step hr2 hrateSys
  refine ⟨s2, s3, user, hr2, rfl, by decide, ?_, hrate, cbeth_supply_conservation_inductive s3 hr3, rfl, ?_⟩
  · intro to transferAmt; simp [stepUser, s2, s1, sampleInit, creditAccount]
  · simp only [backingValue, s3, s2, s1, creditAccount, sampleInit, beq_self_eq_true, ↓reduceIte,
      Nat.zero_add, amt, EXCHANGE_RATE_UNIT]; decide

end Evm.Protocols.CoinbaseCbEth
