/-
  Evm/Protocols/Usdd/Global.lean — Formal Model & Verification of USDD (`USDD.sol`, Ethereum mainnet)
  Verbatim Solidity `^0.6.12` references (`/home/pgi/trading/audits/evm-next20/usdd/USDD.sol`):
    - L22-30: `wards`, `rely`, `deny`, `modifier auth { require(wards[msg.sender] == 1); }`
    - L37-41: `totalSupply`, `balanceOf`, `allowance`, `nonces` (NO `paused`, NO `blacklisted` in `USDD.sol`)
    - L47-52: checked `add` / `sub` (`uint256` overflow/underflow revert)
    - L55-68: `DOMAIN_SEPARATOR` cached in `constructor(uint256 chainId_)`, `wards[msg.sender] = 1`
    - L71-86: `transfer`, `transferFrom` (`uint(-1)` infinite-allowance sentinel)
    - L87-91: `mint(address usr, uint wad) external auth` — uncapped, zero collateral/backing check
    - L92-101: `burn(address usr, uint wad) external` — permissionless (self or allowance-authorized)
    - L102-117: `approve`, and `push`/`pull`/`move` aliases delegating to `transferFrom`
    - L120-142: `permit` (Dai-style boolean `allowed ? uint(-1) : 0`, `expiry == 0` never expires)
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.Usdd
open Evm.Vm Evm.Runtime

def UINT256_MAX : Nat := 2 ^ 256 - 1
def ZERO_ADDR : Address := addr 0

/-! ### Finite-Support Balance Ledger Helpers -/
def sumBalances (accs : List Address) (bal : Address → Nat) : Nat :=
  match accs with | [] => 0 | a :: rest => bal a + sumBalances rest bal

theorem sumBalances_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) :
    sumBalances accs f = sumBalances accs g := by
  induction accs with | nil => rfl | cons a rest ih => simp only [sumBalances]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumBalances_upd_mem (accs : List Address) (hnd : accs.Nodup) (bal : Address → Nat) (t : Address) (v : Nat) (hmem : t ∈ accs) :
    sumBalances accs (fun x => if x == t then v else bal x) + bal t = sumBalances accs bal + v := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumBalances]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq
      rw [sumBalances_congr rest (fun x => if x == a then v else bal x) bal
        (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun (h : x = a) => hnm (h ▸ hx)); simp [hne])]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Protocol State (`UsddWorld`) & Raw Subsystems (Zero Wrapper Guards) -/
structure UsddWorld where
  totalSupply     : Nat
  balances        : Address → Nat
  allowance       : Address → Address → Nat
  nonces          : Address → Nat
  wards           : Address → Nat
  trackedAccounts : List Address

def creditBal (s : UsddWorld) (to : Address) (wad : Nat) : UsddWorld :=
  { s with balances := fun x => if x == to then s.balances x + wad else s.balances x,
           trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }
def debitBal (s : UsddWorld) (src : Address) (wad : Nat) : UsddWorld :=
  { s with balances := fun x => if x == src then s.balances x - wad else s.balances x }
def setAllow (s : UsddWorld) (owner spender : Address) (wad : Nat) : UsddWorld :=
  { s with allowance := fun o sp => if o == owner && sp == spender then wad else s.allowance o sp }
def spendAllow (s : UsddWorld) (src caller : Address) (wad : Nat) : UsddWorld :=
  if src != caller && s.allowance src caller != UINT256_MAX then setAllow s src caller (s.allowance src caller - wad) else s

inductive UserAction where
  | transfer (caller dst : Address) (wad : Nat)
  | transferFrom (caller src dst : Address) (wad : Nat)
  | burn (caller usr : Address) (wad : Nat)
  | approve (caller usr : Address) (wad : Nat)
  | permit (holder spender : Address) (nonce expiry nowTs : Nat) (allowed sigValid : Bool)
  deriving DecidableEq, Repr

inductive WardAction where
  | rely (caller guy : Address) | deny (caller guy : Address) | mint (caller usr : Address) (wad : Nat)
  deriving DecidableEq, Repr

/-- Verbatim `transferFrom` (`USDD.sol:74-86`), shared by `transfer`/`push`/`pull`/`move`. -/
def execTransferFrom (s : UsddWorld) (caller src dst : Address) (wad : Nat) : RuntimeResult UsddWorld :=
  if wad > s.balances src then .error (.Revert "Usdd/insufficient-balance")
  else if src != caller && s.allowance src caller != UINT256_MAX && wad > s.allowance src caller then
    .error (.Revert "Usdd/insufficient-allowance")
  else
    let sAllow := spendAllow s src caller wad
    if src == dst then .ok sAllow
    else if sAllow.balances dst + wad > UINT256_MAX then .error (.Revert "Usdd/overflow")
    else .ok (creditBal (debitBal sAllow src wad) dst wad)

def stepUser (s : UsddWorld) (act : UserAction) : RuntimeResult UsddWorld := match act with
  | .transfer caller dst wad => execTransferFrom s caller caller dst wad -- `USDD.sol:71-73`
  | .transferFrom caller src dst wad => execTransferFrom s caller src dst wad -- `USDD.sol:74-86`
  | .burn caller usr wad => -- `USDD.sol:92-101` (permissionless self/allowance burn)
      if wad > s.balances usr then .error (.Revert "Usdd/insufficient-balance")
      else if usr != caller && s.allowance usr caller != UINT256_MAX && wad > s.allowance usr caller then
        .error (.Revert "Usdd/insufficient-allowance")
      else if wad > s.totalSupply then .error (.Revert "Usdd/underflow")
      else let sDeb := debitBal (spendAllow s usr caller wad) usr wad; .ok { sDeb with totalSupply := s.totalSupply - wad }
  | .approve caller usr wad => .ok (setAllow s caller usr wad) -- `USDD.sol:102-106`
  | .permit holder spender nonce expiry nowTs allowed sigValid => -- `USDD.sol:120-142`
      if holder == ZERO_ADDR then .error (.Revert "Usdd/invalid-address-0")
      else if !sigValid then .error (.Revert "Usdd/invalid-permit")
      else if !(expiry == 0 || nowTs ≤ expiry) then .error (.Revert "Usdd/permit-expired")
      else if nonce != s.nonces holder then .error (.Revert "Usdd/invalid-nonce")
      else let s1 := setAllow s holder spender (if allowed then UINT256_MAX else 0)
           .ok { s1 with nonces := fun x => if x == holder then s.nonces x + 1 else s.nonces x }

def stepWard (s : UsddWorld) (act : WardAction) : RuntimeResult UsddWorld := match act with
  | .rely caller guy => -- `USDD.sol:25, 27-30`
      if s.wards caller != 1 then .error (.Revert "Usdd/not-authorized")
      else .ok { s with wards := fun x => if x == guy then 1 else s.wards x }
  | .deny caller guy => -- `USDD.sol:26, 27-30`
      if s.wards caller != 1 then .error (.Revert "Usdd/not-authorized")
      else .ok { s with wards := fun x => if x == guy then 0 else s.wards x }
  | .mint caller usr wad => -- `USDD.sol:87-91` (uncapped authorized mint)
      if s.wards caller != 1 then .error (.Revert "Usdd/not-authorized")
      else if s.balances usr + wad > UINT256_MAX then .error (.Revert "Usdd/overflow")
      else if s.totalSupply + wad > UINT256_MAX then .error (.Revert "Usdd/overflow")
      else let s1 := creditBal s usr wad; .ok { s1 with totalSupply := s.totalSupply + wad }

/-! ### Global Invariant & Inductive Supply Conservation Proof -/
def initUsdd (s : UsddWorld) : Prop :=
  s.totalSupply = 0 ∧ s.trackedAccounts = [] ∧ (∀ a, s.balances a = 0)

def GlobalInv (s : UsddWorld) : Prop :=
  s.totalSupply ≤ UINT256_MAX ∧ s.trackedAccounts.Nodup ∧
  (∀ a, a ∉ s.trackedAccounts → s.balances a = 0) ∧
  s.totalSupply = sumBalances s.trackedAccounts s.balances

theorem spendAllow_frame (s : UsddWorld) (src caller : Address) (wad : Nat) :
    (spendAllow s src caller wad).totalSupply = s.totalSupply ∧
    (spendAllow s src caller wad).balances = s.balances ∧
    (spendAllow s src caller wad).trackedAccounts = s.trackedAccounts ∧
    (spendAllow s src caller wad).wards = s.wards ∧
    (spendAllow s src caller wad).nonces = s.nonces := by
  unfold spendAllow; split <;> simp [setAllow]

theorem creditBal_props (s : UsddWorld) (to : Address) (wad : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0) :
    (creditBal s to wad).trackedAccounts.Nodup ∧
    (∀ a, a ∉ (creditBal s to wad).trackedAccounts → (creditBal s to wad).balances a = 0) ∧
    sumBalances (creditBal s to wad).trackedAccounts (creditBal s to wad).balances = sumBalances s.trackedAccounts s.balances + wad := by
  unfold creditBal; by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]
    have hupd := sumBalances_upd_mem s.trackedAccounts hnd s.balances to (s.balances to + wad) hmem
    refine ⟨hnd, fun a ha => by have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ hmem)); simp [hne, hsupp a ha], ?_⟩
    rw [sumBalances_congr s.trackedAccounts _ (fun x => if x == to then s.balances to + wad else s.balances x) (fun x _ => by by_cases h : x = to <;> simp [h])]; omega
  · simp only [hmem, ↓reduceIte]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => by
      have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ List.Mem.head _))
      simp [hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))], ?_⟩
    simp only [sumBalances, beq_self_eq_true, ↓reduceIte, hsupp to hmem]
    rw [sumBalances_congr s.trackedAccounts _ s.balances (fun x hx => by have hne : (x == to) = false := beq_false_of_ne (fun (h : x = to) => hmem (h ▸ hx)); simp [hne])]; omega

theorem debitBal_props (s : UsddWorld) (src : Address) (wad : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0) (hle : wad ≤ s.balances src) :
    (debitBal s src wad).trackedAccounts.Nodup ∧
    (∀ a, a ∉ (debitBal s src wad).trackedAccounts → (debitBal s src wad).balances a = 0) ∧
    sumBalances (debitBal s src wad).trackedAccounts (debitBal s src wad).balances + wad = sumBalances s.trackedAccounts s.balances := by
  unfold debitBal
  refine ⟨hnd, fun a ha => by by_cases h : a = src; (subst h; simp [hsupp a ha]); simp [beq_false_of_ne h, hsupp a ha], ?_⟩
  by_cases hmem : src ∈ s.trackedAccounts
  · have hupd := sumBalances_upd_mem s.trackedAccounts hnd s.balances src (s.balances src - wad) hmem
    dsimp only; rw [sumBalances_congr s.trackedAccounts _ (fun x => if x == src then s.balances src - wad else s.balances x) (fun x _ => by by_cases h : x = src <;> simp [h])]; omega
  · have h0 := hsupp src hmem; have hwad0 : wad = 0 := by omega
    subst hwad0; dsimp only; rw [sumBalances_congr s.trackedAccounts _ s.balances (fun x _ => by by_cases h : x = src <;> simp [h])]; omega

theorem execTransferFrom_preserves_inv (s s' : UsddWorld) (caller src dst : Address) (wad : Nat)
    (hInv : GlobalInv s) (hst : execTransferFrom s caller src dst wad = .ok s') :
    GlobalInv s' ∧ s'.totalSupply = s.totalSupply := by
  rcases hInv with ⟨hmax, hnd, hsupp, hsum⟩
  unfold execTransferFrom at hst
  have ⟨hbal, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
  rcases spendAllow_frame s src caller wad with ⟨htsA, hbalA, haccA, _, _⟩
  by_cases hsame : (src == dst) = true
  · simp [hsame] at hst; subst hst
    exact ⟨⟨by omega, haccA ▸ hnd, fun a ha => by rw [hbalA]; exact hsupp a (haccA ▸ ha), by rw [htsA, haccA, hbalA]; exact hsum⟩, htsA⟩
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases debitBal_props (spendAllow s src caller wad) src wad (haccA ▸ hnd)
      (fun a ha => by rw [hbalA]; exact hsupp a (haccA ▸ ha)) (by rw [hbalA]; omega) with ⟨hnd1, hsupp1, hsum1⟩
    rcases creditBal_props (debitBal (spendAllow s src caller wad) src wad) dst wad hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
    refine ⟨⟨by change (spendAllow s src caller wad).totalSupply ≤ UINT256_MAX; omega, hnd2, hsupp2, ?_⟩, htsA⟩
    change (spendAllow s src caller wad).totalSupply = _; rw [htsA, hsum, ← haccA, ← hbalA]; omega

theorem stepUser_preserves_inv (s : UsddWorld) (act : UserAction) (s' : UsddWorld)
    (hInv : GlobalInv s) (hst : stepUser s act = .ok s') : GlobalInv s' := by
  cases act with
  | transfer caller dst wad => exact (execTransferFrom_preserves_inv s s' caller caller dst wad hInv hst).1
  | transferFrom caller src dst wad => exact (execTransferFrom_preserves_inv s s' caller src dst wad hInv hst).1
  | burn caller usr wad =>
    rcases hInv with ⟨hmax, hnd, hsupp, hsum⟩; unfold stepUser at hst
    have ⟨hbal, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨hts, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases spendAllow_frame s usr caller wad with ⟨_, hbalA, haccA, _, _⟩
    rcases debitBal_props (spendAllow s usr caller wad) usr wad (haccA ▸ hnd)
      (fun a ha => by rw [hbalA]; exact hsupp a (haccA ▸ ha)) (by rw [hbalA]; omega) with ⟨hnd1, hsupp1, hsum1⟩
    exact ⟨by dsimp; omega, hnd1, hsupp1, by dsimp; rw [hsum, ← haccA, ← hbalA]; omega⟩
  | approve caller usr wad => unfold stepUser at hst; injection hst with hs'; subst hs'; exact hInv
  | permit holder spender nonce expiry nowTs allowed sigValid =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact hInv

theorem stepWard_preserves_inv (s : UsddWorld) (act : WardAction) (s' : UsddWorld)
    (hInv : GlobalInv s) (hst : stepWard s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hmax, hnd, hsupp, hsum⟩
  cases act with
  | rely caller guy => unfold stepWard at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hmax, hnd, hsupp, hsum⟩
  | deny caller guy => unfold stepWard at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hmax, hnd, hsupp, hsum⟩
  | mint caller usr wad =>
    unfold stepWard at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨hcap, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases creditBal_props s usr wad hnd hsupp with ⟨hnd1, hsupp1, hsum1⟩
    exact ⟨by dsimp; omega, hnd1, hsupp1, by dsimp; omega⟩

def usddSystem : EvmSystem UsddWorld (Action2 UserAction WardAction) := compose2 initUsdd stepUser stepWard

/-- **Theorem (a) — Supply Conservation & Ledger Integrity (`compose2_inductive_invariant`)**. -/
theorem usdd_supply_conservation_inductive : ∀ s, Reachable usddSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initUsdd GlobalInv stepUser stepWard
  · intro s ⟨hts, hacc, hbal⟩
    exact ⟨by omega, by rw [hacc]; exact List.nodup_nil, fun a _ => hbal a, by rw [hts, hacc]; rfl⟩
  · exact stepUser_preserves_inv
  · exact stepWard_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Real Audit Seams in `USDD.sol`) -/
def sampleDeployer : Address := addr 1
def sampleInit : UsddWorld :=
  { totalSupply := 0, balances := fun _ => 0, allowance := fun _ _ => 0, nonces := fun _ => 0,
    wards := fun x => if x == sampleDeployer then 1 else 0, trackedAccounts := [] }
theorem sampleInit_valid : initUsdd sampleInit := ⟨rfl, rfl, fun _ => rfl⟩

/-- **Theorem (b) — Uncapped Ward Minting & Instant Timelock-Free Ward Takeover (`USDD.sol:24-30, 87-91`)**. -/
theorem counterexample_usdd_ward_unbacked_mint_or_freeze :
    ∃ s1 s3 attacker recipient,
      Reachable usddSystem s1 ∧ Reachable usddSystem s3 ∧
      s1.totalSupply = 10 ^ 30 ∧ s1.balances recipient = 10 ^ 30 ∧
      s3.wards attacker = 1 ∧ s3.wards sampleDeployer = 0 ∧
      stepWard s3 (.mint sampleDeployer sampleDeployer 1) = .error (.Revert "Usdd/not-authorized") := by
  let attacker := addr 99; let recipient := addr 42; let bigMint : Nat := 10 ^ 30
  let s1 := { creditBal sampleInit recipient bigMint with totalSupply := bigMint }
  have h1 : usddSystem.step sampleInit (.b (.mint sampleDeployer recipient bigMint)) = .ok s1 := by
    simp [usddSystem, compose2, stepWard, sampleInit, sampleDeployer, s1, bigMint, UINT256_MAX]
  let s2 := { s1 with wards := fun x => if x == attacker then 1 else s1.wards x }
  have h2 : usddSystem.step s1 (.b (.rely sampleDeployer attacker)) = .ok s2 := by
    simp [usddSystem, compose2, stepWard, s1, s2, creditBal, sampleInit, sampleDeployer]
  let s3 := { s2 with wards := fun x => if x == sampleDeployer then 0 else s2.wards x }
  have h3 : usddSystem.step s2 (.b (.deny attacker sampleDeployer)) = .ok s3 := by
    simp [usddSystem, compose2, stepWard, s2, s3, attacker]
  have hr1 : Reachable usddSystem s1 := Reachable.step (Reachable.init sampleInit_valid) h1
  have hr3 : Reachable usddSystem s3 := Reachable.step (Reachable.step hr1 h2) h3
  have hne : attacker ≠ sampleDeployer := by decide
  refine ⟨s1, s3, attacker, recipient, hr1, hr3, rfl, by simp [s1, creditBal, sampleInit, bigMint], ?_, ?_, ?_⟩
  · simp [s3, s2, hne]
  · simp [s3]
  · simp [stepWard, s3]

end Evm.Protocols.Usdd
