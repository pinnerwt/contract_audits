/-
  Evm/Protocols/BinanceWBeth/Global.lean — Formal Model & Verification of Binance Staked ETH (wBETH)

  Verbatim Ethereum mainnet Solidity 0.6.12 + SafeMath references:
    - `WrapTokenV3ETH.sol`: L22-31 (`deposit`), L46-57 (`moveToStakingAddress`), L63-71 (`requestWithdrawEth`)
    - `StakedTokenV3.sol`: L33 (`is FiatTokenV2_1`), L37 (`_EXCHANGE_RATE_UNIT = 1e18`),
        L183-190 (`updateExchangeRate`), L277-287 (`_mint`), L295-305 (`_burn`)
    - `Blacklistable.sol`: L34-35, L56-62 (`notBlacklisted`), L76-88 (`blacklist`/`unBlacklist`)
    - `Pausable.sol`: L48-49, L54-57 (`whenNotPaused`), L70-81 (`pause`/`unpause`)
    - `FiatTokenV1.sol`: L37, L244-305 (`transferFrom`, `transfer`, `_transfer`)
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.BinanceWBeth

open Evm.Vm Evm.Runtime

def EXCHANGE_RATE_UNIT : Nat := 10 ^ 18   -- `StakedTokenV3.sol:37`
def ZERO_ADDR : Address := addr 0

/-! ### Finite-Support Multi-Account Ledger Helpers -/

def sumBalances (accs : List Address) (bal : Address → Nat) : Nat :=
  match accs with
  | [] => 0
  | a :: rest => bal a + sumBalances rest bal

theorem sumBalances_congr (accs : List Address) (f g : Address → Nat)
    (h : ∀ x ∈ accs, f x = g x) : sumBalances accs f = sumBalances accs g := by
  induction accs with
  | nil => rfl
  | cons a rest ih =>
    simp only [sumBalances]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumBalances_add_mem (accs : List Address) (hnd : accs.Nodup) (bal : Address → Nat)
    (target : Address) (amt : Nat) (hmem : target ∈ accs) :
    sumBalances accs (fun x => if x == target then bal x + amt else bal x) =
      sumBalances accs bal + amt := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumBalances]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = target
    · subst heq
      have hc : sumBalances rest (fun x => if x == a then bal x + amt else bal x) = sumBalances rest bal :=
        sumBalances_congr rest _ _ (fun x hx => by
          have hne : (x == a) = false := beq_false_of_ne (fun h => hnm (h ▸ hx)); simp [hne])
      rw [hc]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : target ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      rw [ih hndR hmR, beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem sumBalances_sub_mem (accs : List Address) (hnd : accs.Nodup) (bal : Address → Nat)
    (target : Address) (amt : Nat) (hmem : target ∈ accs) (hle : amt ≤ bal target) :
    sumBalances accs (fun x => if x == target then bal x - amt else bal x) + amt =
      sumBalances accs bal := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumBalances]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = target
    · subst heq
      have hc : sumBalances rest (fun x => if x == a then bal x - amt else bal x) = sumBalances rest bal :=
        sumBalances_congr rest _ _ (fun x hx => by
          have hne : (x == a) = false := beq_false_of_ne (fun h => hnm (h ▸ hx)); simp [hne])
      rw [hc]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : target ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Protocol State (`WBethWorld`) & Raw Subsystems (Zero Wrapper Guards) -/

structure WBethWorld where
  totalSupply      : Nat
  ethBacking       : Nat
  exchangeRate     : Nat            -- scaled by 1e18 (`StakedTokenV3.sol:47,241`)
  maxRateChangeBps : Nat            -- 0 / unenforced on-chain in `StakedTokenV3.sol:183-190`
  paused           : Bool           -- `Pausable.sol:49`
  blacklisted      : Address → Bool -- `Blacklistable.sol:35`
  balances         : Address → Nat  -- `FiatTokenV1.sol:47`
  lastUpdateTime   : Nat            -- unenforced on-chain in `StakedTokenV3.sol:183-190`
  oracle           : Address        -- `StakedTokenV3.sol:42`
  pauser           : Address        -- `Pausable.sol:48`
  blacklister      : Address        -- `Blacklistable.sol:34`
  trackedAccounts  : List Address

def backingValue (s : WBethWorld) (account : Address) : Nat :=
  (s.balances account * s.exchangeRate) / EXCHANGE_RATE_UNIT -- `WrapTokenV3ETH.sol:67`

def creditAccount (s : WBethWorld) (to : Address) (amt : Nat) : WBethWorld :=
  { s with balances := fun x => if x == to then s.balances x + amt else s.balances x,
           trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }

def debitAccount (s : WBethWorld) (fromAddr : Address) (amt : Nat) : WBethWorld :=
  { s with balances := fun x => if x == fromAddr then s.balances x - amt else s.balances x }

inductive UserAction where
  | deposit (sender : Address) (ethAmount : Nat)
  | transfer (sender to : Address) (amount : Nat)
  | requestWithdrawEth (sender : Address) (wbethAmount : Nat)
  deriving DecidableEq, Repr

inductive AdminAction where
  | updateExchangeRate (caller : Address) (newRate timestamp : Nat)
  | blacklist (caller target : Address) | unBlacklist (caller target : Address)
  | pause (caller : Address) | unpause (caller : Address)
  deriving DecidableEq, Repr

/-- Subsystem A: Permissionless user actions (`WrapTokenV3ETH.sol` + `FiatTokenV1.sol`). -/
def stepUser (s : WBethWorld) (act : UserAction) : RuntimeResult WBethWorld := match act with
  | .deposit sender ethAmount => -- `WrapTokenV3ETH.sol:23,26` + `StakedTokenV3.sol:277-287`
      if ethAmount == 0 then .error (.Revert "zero ETH amount")
      else if s.exchangeRate == 0 then .error .DivisionByZero
      else
        let wbethAmount := (ethAmount * EXCHANGE_RATE_UNIT) / s.exchangeRate
        if s.paused then .error .Paused
        else if s.blacklisted sender then .error .Blacklisted
        else if sender == ZERO_ADDR then .error (.Revert "StakedTokenV1: mint to the zero address")
        else if wbethAmount == 0 then .error (.Revert "StakedTokenV1: mint amount not greater than 0")
        else
          let s1 := creditAccount s sender wbethAmount
          .ok { s1 with totalSupply := s.totalSupply + wbethAmount, ethBacking := s.ethBacking + ethAmount }
  | .transfer sender to amount => -- `FiatTokenV1.sol:275-277, 295-303`
      if s.paused then .error .Paused
      else if s.blacklisted sender || s.blacklisted to then .error .Blacklisted
      else if sender == ZERO_ADDR || to == ZERO_ADDR then .error (.Revert "ERC20: zero address")
      else if amount > s.balances sender then .error .InsufficientBalance
      else if sender == to then .ok s
      else .ok (creditAccount (debitAccount s sender amount) to amount)
  | .requestWithdrawEth sender wbethAmount => -- `WrapTokenV3ETH.sol:64,67` + `StakedTokenV3.sol:295-301`
      if wbethAmount == 0 then .error (.Revert "zero wBETH amount")
      else if s.paused then .error .Paused
      else if s.blacklisted sender then .error .Blacklisted
      else if wbethAmount > s.balances sender then .error .InsufficientBalance
      else
        let ethOut := (wbethAmount * s.exchangeRate) / EXCHANGE_RATE_UNIT
        let s1 := debitAccount s sender wbethAmount
        .ok { s1 with totalSupply := s.totalSupply - wbethAmount, ethBacking := s.ethBacking - ethOut }

/-- Subsystem B: Privileged oracle / blacklister / pauser actions
    (`StakedTokenV3.sol:183-190`, `Blacklistable.sol:76-88`, `Pausable.sol:70-81`). -/
def stepAdmin (s : WBethWorld) (act : AdminAction) : RuntimeResult WBethWorld := match act with
  | .updateExchangeRate caller newRate timestamp =>
      if caller != s.oracle then .error .Unauthorized
      else if newRate < EXCHANGE_RATE_UNIT then .error (.Revert "new exchange rate < 1e18") -- `StakedTokenV3.sol:184`
      else .ok { s with exchangeRate := newRate, lastUpdateTime := timestamp }
  | .blacklist caller target =>
      if caller != s.blacklister then .error .Unauthorized
      else .ok { s with blacklisted := fun x => if x == target then true else s.blacklisted x }
  | .unBlacklist caller target =>
      if caller != s.blacklister then .error .Unauthorized
      else .ok { s with blacklisted := fun x => if x == target then false else s.blacklisted x }
  | .pause caller => if caller != s.pauser then .error .Unauthorized else .ok { s with paused := true }
  | .unpause caller => if caller != s.pauser then .error .Unauthorized else .ok { s with paused := false }

/-! ### Global Invariant & Compositional Proof (`compose2_inductive_invariant`) -/

def initWBeth (s : WBethWorld) : Prop :=
  s.totalSupply = 0 ∧ s.ethBacking = 0 ∧ s.exchangeRate ≥ EXCHANGE_RATE_UNIT ∧
  s.paused = false ∧ s.trackedAccounts = [] ∧ (∀ a, s.balances a = 0)

def GlobalInv (s : WBethWorld) : Prop :=
  s.trackedAccounts.Nodup ∧ (∀ a, a ∉ s.trackedAccounts → s.balances a = 0) ∧
  s.totalSupply = sumBalances s.trackedAccounts s.balances ∧ s.exchangeRate ≥ EXCHANGE_RATE_UNIT

theorem creditAccount_props (s : WBethWorld) (to : Address) (amt : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0) :
    (creditAccount s to amt).trackedAccounts.Nodup ∧
    (∀ a, a ∉ (creditAccount s to amt).trackedAccounts → (creditAccount s to amt).balances a = 0) ∧
    sumBalances (creditAccount s to amt).trackedAccounts (creditAccount s to amt).balances =
      sumBalances s.trackedAccounts s.balances + amt := by
  unfold creditAccount
  by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]
    refine ⟨hnd, fun a ha => by
      have hne : (a == to) = false := beq_false_of_ne (fun h => ha (h ▸ hmem)); simp [hne, hsupp a ha],
      sumBalances_add_mem s.trackedAccounts hnd s.balances to amt hmem⟩
  · simp only [hmem, ↓reduceIte]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, ?_, ?_⟩
    · intro a ha
      have hne : a ≠ to := fun h => ha (h ▸ List.Mem.head _)
      simp [beq_false_of_ne hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))]
    · simp only [sumBalances, beq_self_eq_true, ↓reduceIte, hsupp to hmem]
      have hc : sumBalances s.trackedAccounts (fun x => if x == to then s.balances x + amt else s.balances x) =
          sumBalances s.trackedAccounts s.balances :=
        sumBalances_congr _ _ _ (fun x hx => by
          have hne : (x == to) = false := beq_false_of_ne (fun h => hmem (h ▸ hx)); simp [hne])
      rw [hc]; omega

theorem debitAccount_props (s : WBethWorld) (fromAddr : Address) (amt : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0)
    (hle : amt ≤ s.balances fromAddr) :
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
    · have h0 := hsupp fromAddr hmem
      have hamt0 : amt = 0 := by omega
      subst hamt0
      have hc : sumBalances s.trackedAccounts (fun x => if x == fromAddr then s.balances x - 0 else s.balances x) =
          sumBalances s.trackedAccounts s.balances :=
        sumBalances_congr _ _ _ (fun x _ => by split <;> omega)
      dsimp only; rw [hc]; omega

theorem stepUser_preserves_inv (s : WBethWorld) (act : UserAction) (s' : WBethWorld)
    (hInv : GlobalInv s) (hst : stepUser s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hsum, hrate⟩
  cases act with
  | deposit sender ethAmount =>
    unfold stepUser at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'
    rcases creditAccount_props s sender ((ethAmount * EXCHANGE_RATE_UNIT) / s.exchangeRate) hnd hsupp
      with ⟨hnd', hsupp', hsum'⟩
    exact ⟨hnd', hsupp', by simp [hsum, hsum'], hrate⟩
  | transfer sender to amount =>
    unfold stepUser at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    have hle : amount ≤ s.balances sender := by omega
    by_cases hsame : (sender == to) = true
    · simp [hsame] at hst; subst hst; exact ⟨hnd, hsupp, hsum, hrate⟩
    · simp [hsame] at hst; subst hst
      rcases debitAccount_props s sender amount hnd hsupp hle with ⟨hnd1, hsupp1, hsum1⟩
      rcases creditAccount_props (debitAccount s sender amount) to amount hnd1 hsupp1
        with ⟨hnd2, hsupp2, hsum2⟩
      exact ⟨hnd2, hsupp2, by change s.totalSupply = _; omega, hrate⟩
  | requestWithdrawEth sender wbethAmount =>
    unfold stepUser at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    have hle : wbethAmount ≤ s.balances sender := by omega
    injection hst with hs'; subst hs'
    rcases debitAccount_props s sender wbethAmount hnd hsupp hle with ⟨hnd1, hsupp1, hsum1⟩
    exact ⟨hnd1, hsupp1, by dsimp; omega, hrate⟩

theorem stepAdmin_preserves_inv (s : WBethWorld) (act : AdminAction) (s' : WBethWorld)
    (hInv : GlobalInv s) (hst : stepAdmin s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hsum, hrate⟩
  cases act with
  | updateExchangeRate caller newRate timestamp =>
    unfold stepAdmin at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hlt, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hsum, by dsimp; omega⟩
  | blacklist _ _ | unBlacklist _ _ | pause _ | unpause _ =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    injection hst with hs'; subst hs'; exact ⟨hnd, hsupp, hsum, hrate⟩

def wbethSystem : EvmSystem WBethWorld (Action2 UserAction AdminAction) :=
  compose2 initWBeth stepUser stepAdmin

/-- **Theorem (a)**: Total supply & multi-account balance conservation holds inductively
    across arbitrary interleavings of user & admin actions (`compose2_inductive_invariant`). -/
theorem wbeth_supply_conservation_inductive :
    ∀ s, Reachable wbethSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initWBeth GlobalInv stepUser stepAdmin
  · intro s ⟨hsup, _, hrate, _, hacc, hbal⟩
    exact ⟨by rw [hacc]; exact List.nodup_nil, fun a _ => hbal a, by rw [hsup, hacc]; rfl, hrate⟩
  · exact stepUser_preserves_inv
  · exact stepAdmin_preserves_inv

/-- **Theorem (a2)**: Any successful unpaused, non-blacklisted `transfer` conserves `totalSupply`. -/
theorem wbeth_transfer_preserves_supply (s s' : WBethWorld) (sender to : Address) (amt : Nat)
    (h : stepUser s (.transfer sender to amt) = .ok s') : s'.totalSupply = s.totalSupply := by
  unfold stepUser at h
  have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
  have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
  by_cases hsame : (sender == to) = true <;> (simp [hsame] at h; subst h; rfl)

/-! ### Machine-Checked Counterexample Theorems (Real Audit Seams) -/

def sampleInit : WBethWorld :=
  { totalSupply := 0, ethBacking := 0, exchangeRate := 105 * 10 ^ 16, maxRateChangeBps := 0,
    paused := false, blacklisted := fun _ => false, balances := fun _ => 0,
    lastUpdateTime := 0, oracle := addr 1, pauser := addr 2, blacklister := addr 3, trackedAccounts := [] }

theorem sampleInit_valid : initWBeth sampleInit := ⟨rfl, rfl, by decide, rfl, rfl, fun _ => rfl⟩

/-- **Counterexample (b1) — Blacklist Liveness Violation (Law III Seam)** (`Blacklistable.sol:76-79`):
    Reachable unpaused state where `user` holds positive wBETH, yet EVERY `transfer` and
    `requestWithdrawEth` reverts with `.error .Blacklisted` — freezing downstream liquidations. -/
theorem counterexample_wbeth_blacklist_freezes_transfers :
    ∃ (s : WBethWorld) (user : Address), Reachable wbethSystem s ∧ s.paused = false ∧ s.balances user > 0 ∧
      (∀ to amt, stepUser s (.transfer user to amt) = .error .Blacklisted) ∧
      (∀ amt, amt > 0 → stepUser s (.requestWithdrawEth user amt) = .error .Blacklisted) := by
  let user := addr 42; let minted := (10 * 10 ^ 18 * EXCHANGE_RATE_UNIT) / (105 * 10 ^ 16)
  let s1 := { creditAccount sampleInit user minted with totalSupply := minted, ethBacking := 10 * 10 ^ 18 }
  have hdep : wbethSystem.step sampleInit (.a (.deposit user (10 * 10 ^ 18))) = .ok s1 := rfl
  let s2 := { s1 with blacklisted := fun x => if x == user then true else s1.blacklisted x }
  have hbl : wbethSystem.step s1 (.b (.blacklist (addr 3) user)) = .ok s2 := rfl
  refine ⟨s2, user, Reachable.step (Reachable.step (Reachable.init sampleInit_valid) hdep) hbl, rfl, by decide, ?_, ?_⟩
  · intro to amt; simp [stepUser, s2, s1, sampleInit, creditAccount]
  · intro amt hamt; simp [stepUser, beq_false_of_ne (Nat.ne_of_gt hamt), s2, s1, sampleInit, creditAccount]

/-- **Counterexample (b2) — Centralized Oracle Rate-Drop Seam** (`StakedTokenV3.sol:183-190`):
    Only `newRate >= 1e18` is enforced (no rate cap or cooldown); a single oracle call drops
    `exchangeRate` from `1.05e18` to `1.00e18`, instantaneously reducing collateral valuation. -/
theorem counterexample_wbeth_rate_drop_reduces_backing_value :
    ∃ (s s' : WBethWorld) (user : Address), Reachable wbethSystem s ∧
      stepAdmin s (.updateExchangeRate s.oracle EXCHANGE_RATE_UNIT 1) = .ok s' ∧
      backingValue s' user < backingValue s user := by
  let user := addr 42; let minted := (105 * 10 ^ 17 * EXCHANGE_RATE_UNIT) / (105 * 10 ^ 16)
  let s1 := { creditAccount sampleInit user minted with totalSupply := minted, ethBacking := 105 * 10 ^ 17 }
  have hdep : wbethSystem.step sampleInit (.a (.deposit user (105 * 10 ^ 17))) = .ok s1 := rfl
  let s2 := { s1 with exchangeRate := EXCHANGE_RATE_UNIT, lastUpdateTime := 1 }
  have hupd : stepAdmin s1 (.updateExchangeRate s1.oracle EXCHANGE_RATE_UNIT 1) = .ok s2 := rfl
  refine ⟨s1, s2, user, Reachable.step (Reachable.init sampleInit_valid) hdep, hupd, ?_⟩
  simp only [backingValue, s2, s1, creditAccount, sampleInit, beq_self_eq_true, ↓reduceIte,
    Nat.zero_add, minted, EXCHANGE_RATE_UNIT]; decide

end Evm.Protocols.BinanceWBeth
