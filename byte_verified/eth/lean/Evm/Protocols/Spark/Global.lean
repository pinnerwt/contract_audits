/-
  Evm/Protocols/Spark/Global.lean — Formal Model & Verification of Spark Savings Vaults (sUSDS / sDAI)
  Verbatim Solidity 0.8.25 (`audits/evm-next20/spark-vaults/src/SparkVault.sol`):
    L42-43 (`MAX_VSR`, `RAY`), L58-77 (storage), L115-146 (`setDepositCap`, `setVsrBounds`, `setVsr`, `take`),
    L152-167 (`drip`), L181-195 (`transfer`), L277-313 (`deposit`, `mint`, `redeem`, `withdraw`),
    L384-400 (`totalAssets`, `assetsOutstanding`), L414-475 (`_burn`, `_mint`, `_pullAsset`, `_pushAsset`), L530-535 (`_divup`).
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.Spark
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

def RAY        : Nat     := 10 ^ 27                       -- `SparkVault.sol:43`
def MAX_VSR    : Nat     := 1000000021979553151239153027  -- ~100% APY (`SparkVault.sol:42`)
def ZERO_ADDR  : Address := addr 0
def VAULT_ADDR : Address := addr 0x59a2
def divup (x y : Nat) : Nat := if x ≠ 0 then ((x - 1) / y) + 1 else 0 -- `SparkVault.sol:530-535`
theorem ray_pos : RAY > 0 := by decide

theorem divup_mul_ge (x y : Nat) (hy : y > 0) : x ≤ divup x y * y := by
  unfold divup; by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
    have h1 := Nat.mod_lt (x - 1) hy
    have h2 : (x - 1) / y * y + (x - 1) % y = x - 1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (x - 1) y
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem div_add_div_le (a b d : Nat) (hd : d > 0) : a / d + b / d ≤ (a + b) / d := by
  have h1 : a / d * d ≤ a := by rw [Nat.mul_comm]; exact Nat.mul_div_le a d
  have h2 : b / d * d ≤ b := by rw [Nat.mul_comm]; exact Nat.mul_div_le b d
  exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.add_mul]; omega)

theorem mint_solv_step {S sh chi assets act alloc : Nat}
    (hmul : sh * chi ≤ assets * RAY) (hsolv : (S * chi) / RAY ≤ act + alloc) :
    ((S + sh) * chi) / RAY ≤ (act + assets) + alloc := by
  have h1 : ((S + sh) * chi) / RAY ≤ (S * chi) / RAY + assets :=
    calc ((S + sh) * chi) / RAY ≤ (S * chi + assets * RAY) / RAY := Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
      _ = (S * chi) / RAY + assets := Nat.add_mul_div_right _ _ ray_pos
  rw [Nat.add_right_comm]; exact Nat.le_trans h1 (Nat.add_le_add_right hsolv assets)

theorem sub_solv_step {a b c d e : Nat} (h1 : a + b ≤ c) (h2 : c ≤ d + e) (h3 : b ≤ d) : a ≤ (d - b) + e := by omega

/-! ### Finite-Support Multi-Account Share Ledger -/

def sumBalances (accs : List Address) (bal : Address → Nat) : Nat :=
  match accs with | [] => 0 | a :: r => bal a + sumBalances r bal
theorem sumBalances_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) :
    sumBalances accs f = sumBalances accs g := by
  induction accs with | nil => rfl | cons a r ih =>
    simp only [sumBalances]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
theorem mem_le_sum (accs : List Address) (bal : Address → Nat) (t : Address) (hm : t ∈ accs) : bal t ≤ sumBalances accs bal := by
  induction accs with | nil => cases hm | cons a r ih =>
    simp only [sumBalances]; cases hm with | head => omega | tail _ h => have := ih h; omega
theorem balance_le_sum (accs : List Address) (bal : Address → Nat) (hsupp : ∀ a, a ∉ accs → bal a = 0) (t : Address) :
    bal t ≤ sumBalances accs bal := by
  by_cases hm : t ∈ accs
  · exact mem_le_sum accs bal t hm
  · rw [hsupp t hm]; exact Nat.zero_le _
theorem sumBalances_set (accs : List Address) (hnd : accs.Nodup) (bal : Address → Nat) (t : Address) (v : Nat) (hm : t ∈ accs) :
    sumBalances accs (fun x => if x == t then v else bal x) + bal t = sumBalances accs bal + v := by
  induction accs with | nil => cases hm | cons a r ih =>
    simp only [sumBalances]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq
      rw [sumBalances_congr r _ bal (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun h => hnm (h ▸ hx)); simp [hne])]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ r := by cases hm with | head => exact absurd rfl heq | tail _ h => exact h
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Protocol State (`SparkWorld`) & Raw Subsystems (Zero Wrapper Guards) -/

structure SparkWorld where
  chi              : Nat            -- Rate accumulator in RAY (`SparkVault.sol:66`)
  rho              : Nat            -- Last drip timestamp (`SparkVault.sol:65`)
  vsr              : Nat            -- Vault savings rate in RAY (`SparkVault.sol:67`)
  minVsr           : Nat            -- Min VSR (`SparkVault.sol:68`)
  maxVsr           : Nat            -- Max VSR (`SparkVault.sol:69`)
  depositCap       : Nat            -- Deposit cap (`SparkVault.sol:71`)
  totalSupply      : Nat            -- Total vault shares (`SparkVault.sol:72`)
  actualUnderlying : Nat            -- On-vault `IERC20(asset).balanceOf(address(this))`
  allocatedOut     : Nat            -- Off-vault SLL liquidity line + accrued yield receivable
  balances         : Address → Nat  -- User shares (`SparkVault.sol:74`)
  trackedAccounts  : List Address
  admin            : Address        -- `DEFAULT_ADMIN_ROLE`
  setter           : Address        -- `SETTER_ROLE`
  taker            : Address        -- `TAKER_ROLE` (Spark Liquidity Layer / ALM)
  asset            : TokenSpec      -- Underlying ERC-20 (`SparkVault.sol:58`)

def convertToAssets (s : SparkWorld) (shares : Nat) : Nat := (shares * s.chi) / RAY  -- `SparkVault.sol:320`
def totalAssets (s : SparkWorld) : Nat := convertToAssets s s.totalSupply            -- `SparkVault.sol:385`
def creditShares (s : SparkWorld) (to : Address) (amt : Nat) : SparkWorld :=
  { s with balances := fun x => if x == to then s.balances x + amt else s.balances x,
           trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }
def debitShares (s : SparkWorld) (owner : Address) (amt : Nat) : SparkWorld :=
  { s with balances := fun x => if x == owner then s.balances x - amt else s.balances x }

inductive UserAction where
  | deposit (sender receiver : Address) (assets : Nat) | mint (sender receiver : Address) (shares : Nat)
  | redeem (sender receiver owner : Address) (shares : Nat) | withdraw (sender receiver owner : Address) (assets : Nat)
  | transfer (sender to : Address) (value : Nat) | drip (nowTs rpowFactor : Nat)
  deriving DecidableEq, Repr

inductive AdminAction where
  | take (caller : Address) (value : Nat) | returnLiquidity (caller : Address) (value : Nat)
  | setVsrBounds (caller : Address) (newMin newMax : Nat) | setVsr (caller : Address) (newVsr : Nat)
  | setDepositCap (caller : Address) (newCap : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: Permissionless ERC-4626 / ERC-20 / `drip` (`SparkVault.sol:152-313, 414-475`). -/
def stepUser (s : SparkWorld) (act : UserAction) : RuntimeResult SparkWorld := match act with
  | .deposit sender receiver assets =>
      if receiver == ZERO_ADDR || receiver == VAULT_ADDR then .error (.Revert "SparkVault/invalid-address")
      else if sender == s.taker || receiver == s.taker then .error (.Revert "SparkVault/taker-cannot-deposit")
      else if totalAssets s + assets > s.depositCap then .error (.Revert "SparkVault/deposit-cap-exceeded")
      else let sh := (assets * RAY) / s.chi
           .ok { creditShares s receiver sh with totalSupply := s.totalSupply + sh, actualUnderlying := s.actualUnderlying + deliveredAmount s.asset assets }
  | .mint sender receiver shares =>
      let assets := divup (shares * s.chi) RAY
      if receiver == ZERO_ADDR || receiver == VAULT_ADDR then .error (.Revert "SparkVault/invalid-address")
      else if sender == s.taker || receiver == s.taker then .error (.Revert "SparkVault/taker-cannot-deposit")
      else if totalAssets s + assets > s.depositCap then .error (.Revert "SparkVault/deposit-cap-exceeded")
      else .ok { creditShares s receiver shares with totalSupply := s.totalSupply + shares, actualUnderlying := s.actualUnderlying + deliveredAmount s.asset assets }
  | .redeem _ _ owner shares =>
      let assets := (shares * s.chi) / RAY
      if shares > s.balances owner then .error .InsufficientBalance
      else if assets > s.actualUnderlying then .error (.Revert "SparkVault/insufficient-liquidity")
      else .ok { debitShares s owner shares with totalSupply := s.totalSupply - shares, actualUnderlying := s.actualUnderlying - assets }
  | .withdraw _ _ owner assets =>
      let shares := divup (assets * RAY) s.chi
      if shares > s.balances owner then .error .InsufficientBalance
      else if assets > s.actualUnderlying then .error (.Revert "SparkVault/insufficient-liquidity")
      else .ok { debitShares s owner shares with totalSupply := s.totalSupply - shares, actualUnderlying := s.actualUnderlying - assets }
  | .transfer sender to value =>
      if to == ZERO_ADDR || to == VAULT_ADDR then .error (.Revert "SparkVault/invalid-address")
      else if value > s.balances sender then .error .InsufficientBalance
      else if sender == to then .ok s else .ok (creditShares (debitShares s sender value) to value)
  | .drip nowTs rpowFactor =>
      if nowTs ≤ s.rho then .ok s
      else if rpowFactor < RAY then .error (.Revert "SparkVault/invalid-rpow")
      else let nChi := (rpowFactor * s.chi) / RAY
           let diff := (s.totalSupply * nChi) / RAY - (s.totalSupply * s.chi) / RAY
           .ok { s with chi := nChi, rho := nowTs, allocatedOut := s.allocatedOut + diff }

/-- Subsystem B: Admin & Spark Liquidity Layer (`TAKER_ROLE`) (`SparkVault.sol:115-146`). -/
def stepAdmin (s : SparkWorld) (act : AdminAction) : RuntimeResult SparkWorld := match act with
  | .take caller value =>
      if caller != s.taker then .error .Unauthorized
      else if value > s.actualUnderlying then .error (.Revert "SparkVault/insufficient-liquidity")
      else .ok { s with actualUnderlying := s.actualUnderlying - value, allocatedOut := s.allocatedOut + value }
  | .returnLiquidity _ value =>
      let d := deliveredAmount s.asset value
      .ok { s with actualUnderlying := s.actualUnderlying + d, allocatedOut := s.allocatedOut - (if d ≤ s.allocatedOut then d else s.allocatedOut) }
  | .setVsrBounds caller newMin newMax =>
      if caller != s.admin then .error .Unauthorized
      else if newMin < RAY then .error (.Revert "SparkVault/vsr-too-low")
      else if newMax > MAX_VSR then .error (.Revert "SparkVault/vsr-too-high")
      else if newMin > newMax then .error (.Revert "SparkVault/min-vsr-gt-max-vsr")
      else .ok { s with minVsr := newMin, maxVsr := newMax }
  | .setVsr caller newVsr =>
      if caller != s.setter then .error .Unauthorized
      else if newVsr < s.minVsr then .error (.Revert "SparkVault/vsr-too-low")
      else if newVsr > s.maxVsr then .error (.Revert "SparkVault/vsr-too-high")
      else .ok { s with vsr := newVsr }
  | .setDepositCap caller newCap =>
      if caller != s.admin then .error .Unauthorized else .ok { s with depositCap := newCap }

/-! ### Global Invariant & Compositional Proof (`compose2_inductive_invariant`) -/

def RateInv (s : SparkWorld) : Prop :=
  s.chi ≥ RAY ∧ s.vsr ≥ RAY ∧ s.vsr ≤ MAX_VSR ∧ s.minVsr ≥ RAY ∧ s.maxVsr ≤ MAX_VSR ∧ s.minVsr ≤ s.maxVsr
theorem rateInv_of_eq {s1 s2 : SparkWorld} (h : RateInv s1)
    (h1 : s2.chi = s1.chi) (h2 : s2.vsr = s1.vsr) (h3 : s2.minVsr = s1.minVsr) (h4 : s2.maxVsr = s1.maxVsr) : RateInv s2 := by
  rcases h with ⟨a, b, c, d, e, f⟩; exact ⟨h1 ▸ a, h2 ▸ b, h2 ▸ c, h3 ▸ d, h4 ▸ e, h3 ▸ h4 ▸ f⟩

def initSpark (s : SparkWorld) : Prop :=
  s.chi = RAY ∧ s.vsr = RAY ∧ s.minVsr = RAY ∧ s.maxVsr = RAY ∧ s.totalSupply = 0 ∧
  s.actualUnderlying = 0 ∧ s.allocatedOut = 0 ∧ s.trackedAccounts = [] ∧ (∀ a, s.balances a = 0) ∧ isSafeErc20 s.asset
def GlobalInv (s : SparkWorld) : Prop :=
  s.trackedAccounts.Nodup ∧ (∀ a, a ∉ s.trackedAccounts → s.balances a = 0) ∧
  s.totalSupply = sumBalances s.trackedAccounts s.balances ∧
  RateInv s ∧ isSafeErc20 s.asset ∧ totalAssets s ≤ s.actualUnderlying + s.allocatedOut

theorem creditShares_props (s : SparkWorld) (to : Address) (amt : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0) :
    (creditShares s to amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (creditShares s to amt).trackedAccounts → (creditShares s to amt).balances a = 0) ∧
    sumBalances (creditShares s to amt).trackedAccounts (creditShares s to amt).balances = sumBalances s.trackedAccounts s.balances + amt := by
  unfold creditShares; by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]
    have hs := sumBalances_set s.trackedAccounts hnd s.balances to (s.balances to + amt) hmem
    have hc := sumBalances_congr s.trackedAccounts (fun x => if x == to then s.balances x + amt else s.balances x)
      (fun x => if x == to then s.balances to + amt else s.balances x) (fun x _ => by by_cases h : x = to <;> simp [h])
    exact ⟨hnd, fun a ha => by have hne : (a == to) = false := beq_false_of_ne (fun h => ha (h ▸ hmem)); simp [hne, hsupp a ha], by rw [hc]; omega⟩
  · simp only [hmem, ↓reduceIte]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => by
      have hne : a ≠ to := fun h => ha (h ▸ List.Mem.head _); simp [beq_false_of_ne hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))], ?_⟩
    simp only [sumBalances, beq_self_eq_true, ↓reduceIte, hsupp to hmem]
    rw [sumBalances_congr s.trackedAccounts _ s.balances (fun x hx => by have hne : (x == to) = false := beq_false_of_ne (fun h => hmem (h ▸ hx)); simp [hne])]; omega

theorem debitShares_props (s : SparkWorld) (owner : Address) (amt : Nat)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.balances a = 0) (hle : amt ≤ s.balances owner) :
    (debitShares s owner amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (debitShares s owner amt).trackedAccounts → (debitShares s owner amt).balances a = 0) ∧
    sumBalances (debitShares s owner amt).trackedAccounts (debitShares s owner amt).balances + amt = sumBalances s.trackedAccounts s.balances := by
  unfold debitShares; refine ⟨hnd, fun a ha => by have h0 := hsupp a ha; by_cases heq : a = owner <;> (try rw [heq] at h0) <;> simp [heq, h0], ?_⟩
  by_cases hmem : owner ∈ s.trackedAccounts
  · have hs := sumBalances_set s.trackedAccounts hnd s.balances owner (s.balances owner - amt) hmem
    have hc := sumBalances_congr s.trackedAccounts (fun x => if x == owner then s.balances x - amt else s.balances x)
      (fun x => if x == owner then s.balances owner - amt else s.balances x) (fun x _ => by by_cases h : x = owner <;> simp [h])
    dsimp only; rw [hc]; omega
  · have h0 : amt = 0 := by have := hsupp owner hmem; omega
    subst h0; dsimp only; rw [sumBalances_congr s.trackedAccounts _ s.balances (fun _ _ => by split <;> omega)]; omega

theorem stepUser_preserves_inv (s : SparkWorld) (act : UserAction) (s' : SparkWorld)
    (hInv : GlobalInv s) (hst : stepUser s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hsum, hrate, hsafe, hsolv⟩
  cases act with
  | deposit _ receiver assets =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases creditShares_props s receiver ((assets * RAY) / s.chi) hnd hsupp with ⟨hnd', hsupp', hsum'⟩
    refine ⟨hnd', hsupp', by dsimp only; rw [hsum', ← hsum], rateInv_of_eq hrate rfl rfl rfl rfl, by dsimp only [creditShares]; exact hsafe, ?_⟩
    dsimp only [totalAssets, convertToAssets, creditShares] at hsolv ⊢
    rw [safeErc20_exact_delivery s.asset assets hsafe]; exact mint_solv_step (Nat.div_mul_le_self _ _) hsolv
  | mint _ receiver shares =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases creditShares_props s receiver shares hnd hsupp with ⟨hnd', hsupp', hsum'⟩
    refine ⟨hnd', hsupp', by dsimp only; rw [hsum', ← hsum], rateInv_of_eq hrate rfl rfl rfl rfl, by dsimp only [creditShares]; exact hsafe, ?_⟩
    dsimp only [totalAssets, convertToAssets, creditShares] at hsolv ⊢
    rw [safeErc20_exact_delivery s.asset (divup (shares * s.chi) RAY) hsafe]; exact mint_solv_step (divup_mul_ge _ RAY ray_pos) hsolv
  | redeem _ _ owner shares =>
    unfold stepUser at hst; have ⟨h1, hst⟩ := ite_err_eq_ok hst; have ⟨h2, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hleB := Nat.le_of_not_lt h1
    have hleS : shares ≤ s.totalSupply := by rw [hsum]; exact Nat.le_trans hleB (balance_le_sum _ _ hsupp owner)
    rcases debitShares_props s owner shares hnd hsupp hleB with ⟨hnd', hsupp', hsum'⟩
    have hsplit : (s.totalSupply - shares) * s.chi + shares * s.chi = s.totalSupply * s.chi := by rw [← Nat.add_mul, Nat.sub_add_cancel hleS]
    have hdiv : ((s.totalSupply - shares) * s.chi) / RAY + (shares * s.chi) / RAY ≤ (s.totalSupply * s.chi) / RAY := by rw [← hsplit]; exact div_add_div_le _ _ RAY ray_pos
    exact ⟨hnd', hsupp', by dsimp only; omega, rateInv_of_eq hrate rfl rfl rfl rfl, by dsimp only [debitShares]; exact hsafe,
      by dsimp only [totalAssets, convertToAssets, debitShares] at hsolv ⊢; exact sub_solv_step hdiv hsolv (Nat.le_of_not_lt h2)⟩
  | withdraw _ _ owner assets =>
    unfold stepUser at hst; have ⟨h1, hst⟩ := ite_err_eq_ok hst; have ⟨h2, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hleB := Nat.le_of_not_lt h1
    have hleS : divup (assets * RAY) s.chi ≤ s.totalSupply := by rw [hsum]; exact Nat.le_trans hleB (balance_le_sum _ _ hsupp owner)
    rcases debitShares_props s owner (divup (assets * RAY) s.chi) hnd hsupp hleB with ⟨hnd', hsupp', hsum'⟩
    have hmul : assets * RAY ≤ divup (assets * RAY) s.chi * s.chi := divup_mul_ge (assets * RAY) s.chi (Nat.lt_of_lt_of_le ray_pos hrate.1)
    have hsplit : (s.totalSupply - divup (assets * RAY) s.chi) * s.chi + divup (assets * RAY) s.chi * s.chi = s.totalSupply * s.chi := by rw [← Nat.add_mul, Nat.sub_add_cancel hleS]
    have hdiv : ((s.totalSupply - divup (assets * RAY) s.chi) * s.chi) / RAY + assets ≤ (s.totalSupply * s.chi) / RAY :=
      calc ((s.totalSupply - divup (assets * RAY) s.chi) * s.chi) / RAY + assets
          = ((s.totalSupply - divup (assets * RAY) s.chi) * s.chi + assets * RAY) / RAY := (Nat.add_mul_div_right _ _ ray_pos).symm
        _ ≤ (s.totalSupply * s.chi) / RAY := Nat.div_le_div_right (by rw [← hsplit]; exact Nat.add_le_add_left hmul _)
    exact ⟨hnd', hsupp', by dsimp only; omega, rateInv_of_eq hrate rfl rfl rfl rfl, by dsimp only [debitShares]; exact hsafe,
      by dsimp only [totalAssets, convertToAssets, debitShares] at hsolv ⊢; exact sub_solv_step hdiv hsolv (Nat.le_of_not_lt h2)⟩
  | transfer sender to value =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    by_cases hsame : (sender == to) = true
    · simp [hsame] at hst; subst hst; exact ⟨hnd, hsupp, hsum, hrate, hsafe, hsolv⟩
    · simp [hsame] at hst; subst hst
      rcases debitShares_props s sender value hnd hsupp (Nat.le_of_not_lt hgt) with ⟨hnd1, hsupp1, hsum1⟩
      rcases creditShares_props (debitShares s sender value) to value hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
      exact ⟨hnd2, hsupp2, by change s.totalSupply = _; omega, rateInv_of_eq hrate rfl rfl rfl rfl,
        by dsimp only [creditShares, debitShares]; exact hsafe, by dsimp only [totalAssets, convertToAssets, creditShares, debitShares] at hsolv ⊢; exact hsolv⟩
  | drip nowTs rpowFactor =>
    unfold stepUser at hst; by_cases hts : nowTs ≤ s.rho
    · simp [hts] at hst; subst hst; exact ⟨hnd, hsupp, hsum, hrate, hsafe, hsolv⟩
    · simp only [hts, ↓reduceIte] at hst; have ⟨hrp, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
      have hgeChi : (rpowFactor * s.chi) / RAY ≥ s.chi :=
        calc s.chi = (RAY * s.chi) / RAY := (Nat.mul_div_right s.chi ray_pos).symm
          _ ≤ (rpowFactor * s.chi) / RAY := Nat.div_le_div_right (Nat.mul_le_mul_right s.chi (Nat.le_of_not_lt hrp))
      have hmono := Nat.div_le_div_right (c := RAY) (Nat.mul_le_mul_left s.totalSupply hgeChi)
      refine ⟨hnd, hsupp, hsum, ⟨Nat.le_trans hrate.1 hgeChi, hrate.2⟩, hsafe, ?_⟩
      dsimp only [totalAssets, convertToAssets] at hsolv ⊢
      rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le hmono).symm) (Nat.add_le_add_right hsolv _)

theorem stepAdmin_preserves_inv (s : SparkWorld) (act : AdminAction) (s' : SparkWorld)
    (hInv : GlobalInv s) (hst : stepAdmin s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hnd, hsupp, hsum, ⟨hc, hv1, hv2, hmn, hmx, hmm⟩, hsafe, hsolv⟩
  cases act with
  | take _ _ =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact ⟨hnd, hsupp, hsum, ⟨hc, hv1, hv2, hmn, hmx, hmm⟩, hsafe, by dsimp only [totalAssets, convertToAssets] at hsolv ⊢; have := Nat.le_of_not_lt hgt; omega⟩
  | returnLiquidity _ _ =>
    unfold stepAdmin at hst; injection hst with hs'; subst hs'
    exact ⟨hnd, hsupp, hsum, ⟨hc, hv1, hv2, hmn, hmx, hmm⟩, hsafe, by dsimp only [totalAssets, convertToAssets] at hsolv ⊢; split <;> omega⟩
  | setVsrBounds _ _ _ =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨h1, hst⟩ := ite_err_eq_ok hst
    have ⟨h2, hst⟩ := ite_err_eq_ok hst; have ⟨h3, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact ⟨hnd, hsupp, hsum, ⟨hc, hv1, hv2, Nat.le_of_not_lt h1, Nat.le_of_not_lt h2, Nat.le_of_not_lt h3⟩, hsafe, hsolv⟩
  | setVsr _ _ =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨h1, hst⟩ := ite_err_eq_ok hst
    have ⟨h2, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact ⟨hnd, hsupp, hsum, ⟨hc, Nat.le_trans hmn (Nat.le_of_not_lt h1), Nat.le_trans (Nat.le_of_not_lt h2) hmx, hmn, hmx, hmm⟩, hsafe, hsolv⟩
  | setDepositCap _ _ =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact ⟨hnd, hsupp, hsum, ⟨hc, hv1, hv2, hmn, hmx, hmm⟩, hsafe, hsolv⟩

def sparkSystem : EvmSystem SparkWorld (Action2 UserAction AdminAction) := compose2 initSpark stepUser stepAdmin

/-- **Theorem (a) — ERC-4626 Share/Chi Solvency (`compose2_inductive_invariant`)**. -/
theorem spark_solvency_inductive : ∀ s, Reachable sparkSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initSpark GlobalInv stepUser stepAdmin
  · intro s ⟨hchi, hvsr, hmin, hmax, hsup, _, _, hacc, hbal, hsafe⟩
    exact ⟨by rw [hacc]; exact List.nodup_nil, fun a _ => hbal a, by rw [hsup, hacc]; rfl,
      ⟨by omega, by omega, by rw [hvsr]; decide, by omega, by rw [hmax]; decide, by omega⟩, hsafe, by simp [totalAssets, convertToAssets, hsup]⟩
  · exact stepUser_preserves_inv
  · exact stepAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real Audit Seams) -/

def safeAsset : TokenSpec := { tokenAddr := addr 0xdC03, decimals := 18, flags := {} }
def sampleInit : SparkWorld :=
  { chi := RAY, rho := 0, vsr := RAY, minVsr := RAY, maxVsr := RAY, depositCap := 10 ^ 6, totalSupply := 0, actualUnderlying := 0,
    allocatedOut := 0, balances := fun _ => 0, trackedAccounts := [], admin := addr 1, setter := addr 2, taker := addr 3, asset := safeAsset }
theorem sampleInit_valid : initSpark sampleInit := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Counterexample (b1) — `take()` Withdrawal Liveness Seam (Law III Violation)** (`SparkVault.sol:142-146, 301-306, 469-475`). -/
theorem counterexample_spark_take_breaks_withdrawal_liveness :
    ∃ (s : SparkWorld) (user : Address), Reachable sparkSystem s ∧
      s.balances user > 0 ∧ convertToAssets s (s.balances user) > 0 ∧ s.actualUnderlying < totalAssets s ∧
      stepUser s (.redeem user user user (s.balances user)) = .error (.Revert "SparkVault/insufficient-liquidity") := by
  let user := addr 42; have hne : user ≠ ZERO_ADDR ∧ user ≠ VAULT_ADDR ∧ user ≠ addr 3 := by decide
  have hsh : (1000 * RAY) / RAY = 1000 := Nat.mul_div_cancel 1000 ray_pos
  let s1 := { creditShares sampleInit user 1000 with totalSupply := 1000, actualUnderlying := 1000 }
  have hdep : sparkSystem.step sampleInit (.a (.deposit user user 1000)) = .ok s1 := by
    simp [sparkSystem, compose2, stepUser, s1, sampleInit, safeAsset, deliveredAmount, totalAssets, convertToAssets, hne.1, hne.2.1, hne.2.2, hsh]
  let s2 := { s1 with actualUnderlying := 200, allocatedOut := 800 }
  have htake : sparkSystem.step s1 (.b (.take (addr 3) 800)) = .ok s2 := by simp [sparkSystem, compose2, stepAdmin, s2, s1, sampleInit, creditShares]
  exact ⟨s2, user, Reachable.step (Reachable.step (Reachable.init sampleInit_valid) hdep) htake,
    by simp [s2, s1, creditShares, sampleInit, user], by simp [convertToAssets, s2, s1, creditShares, sampleInit, user, hsh],
    by simp [totalAssets, convertToAssets, s2, s1, creditShares, sampleInit, hsh], by simp [stepUser, s2, s1, creditShares, sampleInit, user, hsh]⟩

/-- **Counterexample (b2) — `chi` Rounding Zero-Share Dust Deposit Seam** (`SparkVault.sol:277-280, 442-463`). -/
theorem counterexample_spark_chi_zero_share_deposit :
    ∃ (s s' : SparkWorld) (user : Address), Reachable sparkSystem s ∧
      stepUser s (.deposit user user 1) = .ok s' ∧ s'.actualUnderlying = s.actualUnderlying + 1 ∧ s'.balances user = s.balances user := by
  let user := addr 42; let rpow := RAY + 10 ^ 25; have hne : user ≠ ZERO_ADDR ∧ user ≠ VAULT_ADDR ∧ user ≠ addr 3 := by decide
  have hrp : ¬ (rpow < RAY) := by show ¬ (RAY + 10 ^ 25 < RAY); omega
  have hnChi : (rpow * RAY) / RAY = rpow := Nat.mul_div_cancel rpow ray_pos
  have hsh0 : RAY / rpow = 0 := Nat.div_eq_of_lt (by show RAY < RAY + 10 ^ 25; omega)
  let s1 := { sampleInit with chi := rpow, rho := 100, allocatedOut := 0 }
  have hdrip : sparkSystem.step sampleInit (.a (.drip 100 rpow)) = .ok s1 := by simp [sparkSystem, compose2, stepUser, s1, sampleInit, hrp, hnChi]
  let s2 := { creditShares s1 user 0 with totalSupply := 0, actualUnderlying := 1 }
  have hdep : stepUser s1 (.deposit user user 1) = .ok s2 := by
    simp [stepUser, s2, s1, sampleInit, safeAsset, deliveredAmount, totalAssets, convertToAssets, hne.1, hne.2.1, hne.2.2, hsh0]
  exact ⟨s1, s2, user, Reachable.step (Reachable.init sampleInit_valid) hdrip, hdep, rfl, by simp [s2, s1, creditShares, sampleInit, user]⟩

end Evm.Protocols.Spark
