/-
  Evm/Protocols/Ethena/Global.lean — Formal Model & Verification of Ethena (USDe + StakedUSDeV2 / sUSDe)
  Verbatim mainnet Solidity 0.8.19 references:
    - `USDe.sol`: L14-35 (`USDe`, `minter`, `mint`)
    - `src/contracts/StakedUSDe.sol`: L24-34 (roles, `VESTING_PERIOD = 8 hours`, `MIN_SHARES = 1 ether`),
        L87-93 (`transferInRewards`), L100-117 (`addToBlacklist`/`removeFromBlacklist`),
        L138-154 (`redistributeLockedAmount`), L161-180 (`totalAssets`, `getUnvestedAmount`),
        L190-193 (`_checkMinShares`), L202-244 (`_deposit`, `_withdraw`, `_updateVestingAmount`), L251-258 (`_beforeTokenTransfer`)
    - `sUSDe.sol` (`StakedUSDeV2`): L24-38 (`MAX_COOLDOWN_DURATION = 90 days`, `ensureCooldownOff/On`),
        L54-92 (`withdraw`, `redeem`, `unstake`), L96-130 (`cooldownAssets`, `cooldownShares`, `setCooldownDuration`)
    - `src/contracts/USDeSilo.sol`: L27-29 (`withdraw`)
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.Ethena
open Evm.Vm Evm.Runtime
def VESTING_PERIOD : Nat := 8 * 3600          -- `StakedUSDe.sol:32`
def MIN_SHARES : Nat := 10 ^ 18               -- `StakedUSDe.sol:34`
def MAX_COOLDOWN_DURATION : Nat := 90 * 86400 -- `sUSDe.sol:24`
def ZERO_ADDR : Address := addr 0

/-! ### Finite-Support Share Ledger Helpers -/
def sumShares (accs : List Address) (sh : Address → Nat) : Nat :=
  match accs with | [] => 0 | a :: rest => sh a + sumShares rest sh
theorem sumShares_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) :
    sumShares accs f = sumShares accs g := by
  induction accs with
  | nil => rfl
  | cons a rest ih => simp only [sumShares]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
theorem sumShares_upd_mem (accs : List Address) (hnd : accs.Nodup) (sh : Address → Nat) (t : Address) (v : Nat) (hmem : t ∈ accs) :
    sumShares accs (fun x => if x == t then v else sh x) + sh t = sumShares accs sh + v := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumShares]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq
      rw [sumShares_congr rest (fun x => if x == a then v else sh x) sh (fun x hx => by
        have hne : (x == a) = false := beq_false_of_ne (fun (h : x = a) => hnm (h ▸ hx)); simp [hne])]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
theorem share_le_sumShares (accs : List Address) (sh : Address → Nat) (hsupp : ∀ a, a ∉ accs → sh a = 0) (u : Address) :
    sh u ≤ sumShares accs sh := by
  by_cases hm : u ∈ accs
  · clear hsupp; induction accs with
    | nil => cases hm
    | cons a rest ih => simp only [sumShares]; cases hm with | head => omega | tail _ h => have := ih h; omega
  · rw [hsupp u hm]; omega

/-! ### Protocol State (`EthenaWorld`), Views & Raw Subsystems (Zero Wrapper Guards) -/
structure EthenaWorld where
  actualUsdeBal             : Nat
  vestingAmount             : Nat
  lastDistributionTimestamp : Nat
  blockTimestamp            : Nat
  totalShares               : Nat
  siloLocked                : Nat
  shares                    : Address → Nat
  cooldownEnd               : Address → Nat
  cooldownAmount            : Address → Nat
  softRestricted            : Address → Bool
  fullRestricted            : Address → Bool
  cooldownDuration          : Nat
  owner                     : Address
  rewarder                  : Address
  blacklistManager          : Address
  trackedAccounts           : List Address
def unvestedAmount (s : EthenaWorld) : Nat := -- `StakedUSDe.sol:168-180`
  let timeSince := s.blockTimestamp - s.lastDistributionTimestamp
  if timeSince ≥ VESTING_PERIOD then 0 else ((VESTING_PERIOD - timeSince) * s.vestingAmount) / VESTING_PERIOD
def effectiveTotalAssets (s : EthenaWorld) : Nat := s.actualUsdeBal - unvestedAmount s -- `StakedUSDe.sol:161-163`
def previewDeposit (s : EthenaWorld) (assets : Nat) : Nat :=
  let eff := effectiveTotalAssets s
  if s.totalShares == 0 || eff == 0 then assets else (assets * s.totalShares) / eff
def previewRedeem (s : EthenaWorld) (shareAmt : Nat) : Nat :=
  if s.totalShares == 0 then shareAmt else (shareAmt * effectiveTotalAssets s) / s.totalShares
def creditShares (s : EthenaWorld) (to : Address) (amt : Nat) : EthenaWorld :=
  { s with shares := fun x => if x == to then s.shares x + amt else s.shares x,
           trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }
def debitShares (s : EthenaWorld) (fromAddr : Address) (amt : Nat) : EthenaWorld :=
  { s with shares := fun x => if x == fromAddr then s.shares x - amt else s.shares x }
inductive UserAction where
  | deposit (caller receiver : Address) (assets : Nat) | redeem (caller receiver : Address) (shareAmt : Nat)
  | cooldownShares (caller : Address) (shareAmt : Nat) | unstake (caller : Address)
  | transfer (sender to : Address) (amount : Nat) | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
inductive AdminAction where
  | transferInRewards (caller : Address) (amount : Nat) | addToBlacklist (caller target : Address) (isFull : Bool)
  | removeFromBlacklist (caller target : Address) (isFull : Bool) | redistributeLockedAmount (caller fromAddr toAddr : Address)
  | setCooldownDuration (caller : Address) (duration : Nat)
  deriving DecidableEq, Repr
def stepUser (s : EthenaWorld) (act : UserAction) : RuntimeResult EthenaWorld := match act with
  | .deposit caller receiver assets => -- `StakedUSDe.sol:202-214, 255`
      if assets == 0 then .error (.Revert "InvalidAmount")
      else if s.softRestricted caller || s.softRestricted receiver then .error .Blacklisted
      else if s.fullRestricted receiver then .error .Blacklisted
      else let sh := previewDeposit s assets
           if sh == 0 then .error (.Revert "InvalidAmount")
           else if s.totalShares + sh > 0 && s.totalShares + sh < MIN_SHARES then .error (.Revert "MinSharesViolation")
           else let s1 := creditShares s receiver sh; .ok { s1 with actualUsdeBal := s.actualUsdeBal + assets, totalShares := s.totalShares + sh }
  | .redeem caller receiver shareAmt => -- `sUSDe.sol:67-75`, `StakedUSDe.sol:224-237`
      if s.cooldownDuration != 0 then .error (.Revert "OperationNotAllowed")
      else if shareAmt == 0 then .error (.Revert "InvalidAmount")
      else if shareAmt > s.shares caller then .error .InsufficientBalance
      else if s.fullRestricted caller || s.fullRestricted receiver then .error .Blacklisted
      else let assets := previewRedeem s shareAmt
           if assets == 0 then .error (.Revert "InvalidAmount")
           else if s.totalShares - shareAmt > 0 && s.totalShares - shareAmt < MIN_SHARES then .error (.Revert "MinSharesViolation")
           else let s1 := debitShares s caller shareAmt; .ok { s1 with actualUsdeBal := s.actualUsdeBal - assets, totalShares := s.totalShares - shareAmt }
  | .cooldownShares caller shareAmt => -- `sUSDe.sol:109-118`, `StakedUSDe.sol:224-237`
      if s.cooldownDuration == 0 then .error (.Revert "OperationNotAllowed")
      else if shareAmt == 0 then .error (.Revert "InvalidAmount")
      else if shareAmt > s.shares caller then .error .InsufficientBalance
      else if s.fullRestricted caller then .error .Blacklisted
      else let assets := previewRedeem s shareAmt
           if assets == 0 then .error (.Revert "InvalidAmount")
           else if s.totalShares - shareAmt > 0 && s.totalShares - shareAmt < MIN_SHARES then .error (.Revert "MinSharesViolation")
           else let s1 := debitShares s caller shareAmt
                .ok { s1 with actualUsdeBal := s.actualUsdeBal - assets, siloLocked := s.siloLocked + assets, totalShares := s.totalShares - shareAmt, cooldownEnd := fun x => if x == caller then s.blockTimestamp + s.cooldownDuration else s.cooldownEnd x, cooldownAmount := fun x => if x == caller then s.cooldownAmount x + assets else s.cooldownAmount x }
  | .unstake caller => -- `sUSDe.sol:80-92`, `USDeSilo.sol:27-29`
      if !(s.blockTimestamp >= s.cooldownEnd caller || s.cooldownDuration == 0) then .error (.Revert "InvalidCooldown")
      else .ok { s with siloLocked := s.siloLocked - s.cooldownAmount caller, cooldownEnd := fun x => if x == caller then 0 else s.cooldownEnd x, cooldownAmount := fun x => if x == caller then 0 else s.cooldownAmount x }
  | .transfer sender to amount => -- `StakedUSDe.sol:251-258`
      if s.fullRestricted sender && to != ZERO_ADDR then .error .Blacklisted
      else if s.fullRestricted to then .error .Blacklisted
      else if to == ZERO_ADDR then .error (.Revert "ERC20: zero address")
      else if amount > s.shares sender then .error .InsufficientBalance
      else if sender == to then .ok s else .ok (creditShares (debitShares s sender amount) to amount)
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }
def stepAdmin (s : EthenaWorld) (act : AdminAction) : RuntimeResult EthenaWorld := match act with
  | .transferInRewards caller amount => -- `StakedUSDe.sol:87-93, 239-244`
      if caller != s.rewarder then .error .Unauthorized
      else if amount == 0 then .error (.Revert "InvalidAmount")
      else if unvestedAmount s > 0 then .error (.Revert "StillVesting")
      else .ok { s with actualUsdeBal := s.actualUsdeBal + amount, vestingAmount := amount, lastDistributionTimestamp := s.blockTimestamp }
  | .addToBlacklist caller target isFull => -- `StakedUSDe.sol:100-107`
      if caller != s.blacklistManager then .error .Unauthorized
      else if target == s.owner then .error (.Revert "CantBlacklistOwner")
      else if isFull then .ok { s with fullRestricted := fun x => if x == target then true else s.fullRestricted x }
      else .ok { s with softRestricted := fun x => if x == target then true else s.softRestricted x }
  | .removeFromBlacklist caller target isFull => -- `StakedUSDe.sol:114-117`
      if caller != s.blacklistManager then .error .Unauthorized
      else if isFull then .ok { s with fullRestricted := fun x => if x == target then false else s.fullRestricted x }
      else .ok { s with softRestricted := fun x => if x == target then false else s.softRestricted x }
  | .redistributeLockedAmount caller fromAddr toAddr => -- `StakedUSDe.sol:138-154`
      if caller != s.owner then .error .Unauthorized
      else if !(s.fullRestricted fromAddr && !s.fullRestricted toAddr) then .error (.Revert "OperationNotAllowed")
      else let amt := s.shares fromAddr; let usdeToVest := previewRedeem s amt; let sBurn := debitShares s fromAddr amt
           if toAddr == ZERO_ADDR then
             if unvestedAmount s > 0 then .error (.Revert "StillVesting")
             else .ok { sBurn with totalShares := s.totalShares - amt, vestingAmount := usdeToVest, lastDistributionTimestamp := s.blockTimestamp }
           else let sMint := creditShares sBurn toAddr amt; .ok { sMint with totalShares := s.totalShares }
  | .setCooldownDuration caller duration => -- `sUSDe.sol:122-130`
      if caller != s.owner then .error .Unauthorized
      else if duration > MAX_COOLDOWN_DURATION then .error (.Revert "InvalidCooldown")
      else .ok { s with cooldownDuration := duration }

/-! ### Global Invariant & Inductive Solvency + Vesting Conservation Proof -/
def initEthena (s : EthenaWorld) : Prop :=
  s.actualUsdeBal = 0 ∧ s.vestingAmount = 0 ∧ s.totalShares = 0 ∧ s.siloLocked = 0 ∧
  s.cooldownDuration ≤ MAX_COOLDOWN_DURATION ∧ s.trackedAccounts = [] ∧ (∀ a, s.shares a = 0)
def GlobalInv (s : EthenaWorld) : Prop :=
  s.actualUsdeBal ≥ effectiveTotalAssets s + unvestedAmount s ∧ s.actualUsdeBal ≥ unvestedAmount s ∧
  s.cooldownDuration ≤ MAX_COOLDOWN_DURATION ∧ s.trackedAccounts.Nodup ∧
  (∀ a, a ∉ s.trackedAccounts → s.shares a = 0) ∧ s.totalShares = sumShares s.trackedAccounts s.shares
theorem mkInv {s : EthenaWorld} (hu : s.actualUsdeBal ≥ unvestedAmount s) (hcd : s.cooldownDuration ≤ MAX_COOLDOWN_DURATION)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0)
    (hsum : s.totalShares = sumShares s.trackedAccounts s.shares) : GlobalInv s :=
  ⟨by simp only [effectiveTotalAssets]; omega, hu, hcd, hnd, hsupp, hsum⟩
theorem unvestedAmount_le_vesting (s : EthenaWorld) : unvestedAmount s ≤ s.vestingAmount := by
  unfold unvestedAmount; dsimp only; split
  · omega
  · have h2 := Nat.div_le_div_right (c := VESTING_PERIOD) (Nat.mul_le_mul_right s.vestingAmount (by omega : VESTING_PERIOD - (s.blockTimestamp - s.lastDistributionTimestamp) ≤ VESTING_PERIOD))
    rwa [Nat.mul_div_right _ (by decide : 0 < VESTING_PERIOD)] at h2
theorem previewRedeem_le_effective (s : EthenaWorld) (sh : Nat) (hpos : s.totalShares > 0) (hle : sh ≤ s.totalShares) :
    previewRedeem s sh ≤ effectiveTotalAssets s := by
  unfold previewRedeem; rw [beq_false_of_ne (Nat.ne_of_gt hpos)]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h2 := Nat.div_le_div_right (c := s.totalShares) (Nat.mul_le_mul_right (effectiveTotalAssets s) hle)
  rwa [Nat.mul_div_right _ hpos] at h2
theorem previewRedeem_self (s : EthenaWorld) (hpos : s.totalShares > 0) : previewRedeem s s.totalShares = effectiveTotalAssets s := by
  unfold previewRedeem; rw [beq_false_of_ne (Nat.ne_of_gt hpos)]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.mul_div_cancel_left _ hpos
theorem creditShares_props (s : EthenaWorld) (to : Address) (amt : Nat) (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0) :
    (creditShares s to amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (creditShares s to amt).trackedAccounts → (creditShares s to amt).shares a = 0) ∧
    sumShares (creditShares s to amt).trackedAccounts (creditShares s to amt).shares = sumShares s.trackedAccounts s.shares + amt := by
  unfold creditShares; by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]
    have hupd := sumShares_upd_mem s.trackedAccounts hnd s.shares to (s.shares to + amt) hmem
    refine ⟨hnd, fun a ha => by have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ hmem)); simp [hne, hsupp a ha], ?_⟩
    rw [sumShares_congr s.trackedAccounts _ (fun x => if x == to then s.shares to + amt else s.shares x) (fun x _ => by by_cases h : x = to <;> simp [h])]; omega
  · simp only [hmem, ↓reduceIte]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => by have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ List.Mem.head _)); simp [hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))], ?_⟩
    simp only [sumShares, beq_self_eq_true, ↓reduceIte, hsupp to hmem]
    rw [sumShares_congr s.trackedAccounts _ s.shares (fun x hx => by have hne : (x == to) = false := beq_false_of_ne (fun (h : x = to) => hmem (h ▸ hx)); simp [hne])]; omega
theorem debitShares_props (s : EthenaWorld) (fromAddr : Address) (amt : Nat) (hnd : s.trackedAccounts.Nodup)
    (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0) (hle : amt ≤ s.shares fromAddr) :
    (debitShares s fromAddr amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (debitShares s fromAddr amt).trackedAccounts → (debitShares s fromAddr amt).shares a = 0) ∧
    sumShares (debitShares s fromAddr amt).trackedAccounts (debitShares s fromAddr amt).shares + amt = sumShares s.trackedAccounts s.shares := by
  unfold debitShares; refine ⟨hnd, fun a ha => ?_, ?_⟩
  · by_cases h : a = fromAddr
    · subst h; simp [hsupp a ha]
    · simp [beq_false_of_ne h, hsupp a ha]
  · by_cases hmem : fromAddr ∈ s.trackedAccounts
    · have hupd := sumShares_upd_mem s.trackedAccounts hnd s.shares fromAddr (s.shares fromAddr - amt) hmem
      dsimp only; rw [sumShares_congr s.trackedAccounts _ (fun x => if x == fromAddr then s.shares fromAddr - amt else s.shares x) (fun x _ => by by_cases h : x = fromAddr <;> simp [h])]; omega
    · have h0 := hsupp fromAddr hmem; have hamt0 : amt = 0 := by omega
      subst hamt0
      dsimp only; rw [sumShares_congr s.trackedAccounts _ s.shares (fun x _ => by by_cases h : x = fromAddr <;> simp [h])]; omega
theorem stepUser_preserves_inv (s : EthenaWorld) (act : UserAction) (s' : EthenaWorld) (hInv : GlobalInv s) (hst : stepUser s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨_, hunv, hcd, hnd, hsupp, hsum⟩
  cases act with
  | deposit caller receiver assets =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases creditShares_props s receiver (previewDeposit s assets) hnd hsupp with ⟨hnd', hsupp', hsum'⟩
    exact mkInv (by change unvestedAmount s ≤ s.actualUsdeBal + assets; omega) hcd hnd' hsupp' (by simp [hsum, hsum'])
  | redeem caller receiver shareAmt =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hle : shareAmt ≤ s.shares caller := by omega
    have hshLe : s.shares caller ≤ s.totalShares := by rw [hsum]; exact share_le_sumShares _ _ hsupp caller
    have hnz' : shareAmt ≠ 0 := fun h => by simp [h] at hnz
    have hpr := previewRedeem_le_effective s shareAmt (by omega) (Nat.le_trans hle hshLe)
    rcases debitShares_props s caller shareAmt hnd hsupp hle with ⟨hnd', hsupp', hsum'⟩
    exact mkInv (by change unvestedAmount s ≤ s.actualUsdeBal - previewRedeem s shareAmt; simp only [effectiveTotalAssets] at hpr; omega) hcd hnd' hsupp' (by dsimp; omega)
  | cooldownShares caller shareAmt =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hle : shareAmt ≤ s.shares caller := by omega
    have hshLe : s.shares caller ≤ s.totalShares := by rw [hsum]; exact share_le_sumShares _ _ hsupp caller
    have hnz' : shareAmt ≠ 0 := fun h => by simp [h] at hnz
    have hpr := previewRedeem_le_effective s shareAmt (by omega) (Nat.le_trans hle hshLe)
    rcases debitShares_props s caller shareAmt hnd hsupp hle with ⟨hnd', hsupp', hsum'⟩
    exact mkInv (by change unvestedAmount s ≤ s.actualUsdeBal - previewRedeem s shareAmt; simp only [effectiveTotalAssets] at hpr; omega) hcd hnd' hsupp' (by dsimp; omega)
  | unstake caller => unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact mkInv hunv hcd hnd hsupp hsum
  | transfer sender to amount =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    by_cases hsame : (sender == to) = true
    · simp [hsame] at hst; subst hst; exact mkInv hunv hcd hnd hsupp hsum
    · simp [hsame] at hst; subst hst
      rcases debitShares_props s sender amount hnd hsupp (by omega) with ⟨hnd1, hsupp1, hsum1⟩
      rcases creditShares_props (debitShares s sender amount) to amount hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
      exact mkInv hunv hcd hnd2 hsupp2 (by change s.totalShares = _; omega)
  | advanceTime dt =>
    unfold stepUser at hst; injection hst with hs'; subst hs'
    have hmono : unvestedAmount { s with blockTimestamp := s.blockTimestamp + dt } ≤ unvestedAmount s := by
      unfold unvestedAmount; dsimp only; split
      · omega
      · split
        · omega
        · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    exact mkInv (Nat.le_trans hmono hunv) hcd hnd hsupp hsum
theorem stepAdmin_preserves_inv (s : EthenaWorld) (act : AdminAction) (s' : EthenaWorld) (hInv : GlobalInv s) (hst : stepAdmin s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨_, hunv, hcd, hnd, hsupp, hsum⟩
  cases act with
  | transferInRewards caller amount =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hle := unvestedAmount_le_vesting { s with actualUsdeBal := s.actualUsdeBal + amount, vestingAmount := amount, lastDistributionTimestamp := s.blockTimestamp }
    exact mkInv (by dsimp at hle ⊢; omega) hcd hnd hsupp hsum
  | addToBlacklist caller target isFull =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    cases isFull <;> (simp at hst; subst hst; exact mkInv hunv hcd hnd hsupp hsum)
  | removeFromBlacklist caller target isFull =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    cases isFull <;> (simp at hst; subst hst; exact mkInv hunv hcd hnd hsupp hsum)
  | redistributeLockedAmount caller fromAddr toAddr =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    have hshLe : s.shares fromAddr ≤ s.totalShares := by rw [hsum]; exact share_le_sumShares _ _ hsupp fromAddr
    rcases debitShares_props s fromAddr (s.shares fromAddr) hnd hsupp (Nat.le_refl _) with ⟨hnd1, hsupp1, hsum1⟩
    by_cases hzero : (toAddr == ZERO_ADDR) = true
    · simp only [hzero, ↓reduceIte] at hst; have ⟨hu0, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
      have hunv0 : unvestedAmount s = 0 := by omega
      have hpr : previewRedeem s (s.shares fromAddr) ≤ s.actualUsdeBal := by
        by_cases htot : s.totalShares = 0
        · have h0 : s.shares fromAddr = 0 := by omega
          simp [previewRedeem, htot, h0]
        · have hle := previewRedeem_le_effective s (s.shares fromAddr) (by omega) hshLe
          simp only [effectiveTotalAssets, hunv0, Nat.sub_zero] at hle; exact hle
      have huv := unvestedAmount_le_vesting { debitShares s fromAddr (s.shares fromAddr) with totalShares := s.totalShares - s.shares fromAddr, vestingAmount := previewRedeem s (s.shares fromAddr), lastDistributionTimestamp := s.blockTimestamp }
      exact mkInv (by dsimp [debitShares] at huv ⊢; omega) hcd hnd1 hsupp1 (by dsimp; omega)
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hst; injection hst with hs'; subst hs'
      rcases creditShares_props (debitShares s fromAddr (s.shares fromAddr)) toAddr (s.shares fromAddr) hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
      exact mkInv hunv hcd hnd2 hsupp2 (by dsimp; omega)
  | setCooldownDuration caller duration =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    exact mkInv hunv (by dsimp; omega) hnd hsupp hsum
def ethenaSystem : EvmSystem EthenaWorld (Action2 UserAction AdminAction) := compose2 initEthena stepUser stepAdmin
/-- **Theorem (a) — Solvency & Vesting Conservation (`compose2_inductive_invariant`)**. -/
theorem ethena_solvency_inductive : ∀ s, Reachable ethenaSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initEthena GlobalInv stepUser stepAdmin
  · intro s ⟨hb, hv, hts, _, hcd, hacc, hsh⟩
    have hu0 : unvestedAmount s = 0 := by unfold unvestedAmount; dsimp only; rw [hv]; split <;> simp
    exact mkInv (by omega) hcd (by rw [hacc]; exact List.nodup_nil) (fun a _ => hsh a) (by rw [hts, hacc]; rfl)
  · exact stepUser_preserves_inv
  · exact stepAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real Audit Seams) -/
def sampleInit : EthenaWorld :=
  { actualUsdeBal := 0, vestingAmount := 0, lastDistributionTimestamp := 0, blockTimestamp := 1000, totalShares := 0, siloLocked := 0, shares := fun _ => 0, cooldownEnd := fun _ => 0, cooldownAmount := fun _ => 0, softRestricted := fun _ => false, fullRestricted := fun _ => false, cooldownDuration := 7 * 86400, owner := addr 1, rewarder := addr 2, blacklistManager := addr 3, trackedAccounts := [] }
theorem sampleInit_valid : initEthena sampleInit := ⟨rfl, rfl, rfl, rfl, by decide, rfl, fun _ => rfl⟩
/-- **Counterexample (b1) — Full-Restriction & Confiscation Seam (`FULL_RESTRICTED_STAKER_ROLE`)** (`StakedUSDe.sol:100-107, 138-154, 231, 252`). -/
theorem counterexample_ethena_full_restriction_confiscation :
    ∃ (s s' : EthenaWorld) (user treasury : Address), Reachable ethenaSystem s ∧ s.shares user > 0 ∧
      (∀ to amt, to ≠ ZERO_ADDR → stepUser s (.transfer user to amt) = .error .Blacklisted) ∧
      (∀ amt, amt > 0 → amt ≤ s.shares user → stepUser s (.cooldownShares user amt) = .error .Blacklisted) ∧
      stepAdmin s (.redistributeLockedAmount s.owner user treasury) = .ok s' ∧ s'.shares user = 0 ∧ s'.shares treasury = s.shares user := by
  let user := addr 42; let treasury := addr 99; let amt := 10 * MIN_SHARES
  let s1 := { creditShares sampleInit user amt with actualUsdeBal := amt, totalShares := amt }
  have hdep : ethenaSystem.step sampleInit (.a (.deposit user user amt)) = .ok s1 := by simp [ethenaSystem, compose2, stepUser, previewDeposit, sampleInit, s1, amt, MIN_SHARES]
  let s2 := { s1 with fullRestricted := fun x => if x == user then true else s1.fullRestricted x }
  have hbl : ethenaSystem.step s1 (.b (.addToBlacklist (addr 3) user true)) = .ok s2 := rfl
  let s3 := { creditShares (debitShares s2 user amt) treasury amt with totalShares := amt }
  have hne1 : treasury ≠ user := by decide
  have hne2 : treasury ≠ ZERO_ADDR := by decide
  have hne3 : user ≠ treasury := by decide
  have hred : stepAdmin s2 (.redistributeLockedAmount s2.owner user treasury) = .ok s3 := by simp [stepAdmin, s2, s1, s3, sampleInit, creditShares, hne1, hne2]
  refine ⟨s2, s3, user, treasury, Reachable.step (Reachable.step (Reachable.init sampleInit_valid) hdep) hbl, by simp [s2, s1, creditShares, amt, MIN_SHARES], ?_, ?_, hred, by simp [s3, creditShares, debitShares, s2, s1, sampleInit, hne3], by simp [s3, creditShares, debitShares, s2, s1, sampleInit, hne1]⟩
  · intro to a hne
    have hne' : (to != ZERO_ADDR) = true := by simp [bne, beq_false_of_ne hne]
    simp [stepUser, hne', s2]
  · intro a hpos hle
    have hle' : a ≤ amt := by simpa [s2, s1, creditShares, sampleInit] using hle
    have hgt : ¬(a > amt) := by omega
    simp [stepUser, beq_false_of_ne (Nat.ne_of_gt hpos), hgt, s2, s1, sampleInit, creditShares]
/-- **Counterexample (b2) — Cooldown Liveness Seam (`sUSDe.sol:29-32, 67-92, 109-118`)**. -/
theorem counterexample_ethena_cooldown_blocks_atomic_redeem :
    ∃ (s s' : EthenaWorld) (user : Address), Reachable ethenaSystem s ∧ s.cooldownDuration > 0 ∧ s.shares user > 0 ∧
      (∀ receiver amt, stepUser s (.redeem user receiver amt) = .error (.Revert "OperationNotAllowed")) ∧
      stepUser s (.cooldownShares user (s.shares user)) = .ok s' ∧ stepUser s' (.unstake user) = .error (.Revert "InvalidCooldown") := by
  let user := addr 42; let amt := 10 * MIN_SHARES
  let s1 := { creditShares sampleInit user amt with actualUsdeBal := amt, totalShares := amt }
  have hdep : ethenaSystem.step sampleInit (.a (.deposit user user amt)) = .ok s1 := by simp [ethenaSystem, compose2, stepUser, previewDeposit, sampleInit, s1, amt, MIN_SHARES]
  have hpr : previewRedeem s1 amt = amt := by simpa [s1, effectiveTotalAssets, unvestedAmount, sampleInit, creditShares] using previewRedeem_self s1 (by simp [s1, amt, MIN_SHARES])
  let s2 := { debitShares s1 user amt with actualUsdeBal := 0, siloLocked := amt, totalShares := 0, cooldownEnd := fun x => if x == user then 1000 + 7 * 86400 else 0, cooldownAmount := fun x => if x == user then amt else 0 }
  have hcd : stepUser s1 (.cooldownShares user (s1.shares user)) = .ok s2 := by
    have hsh : s1.shares user = amt := by simp [s1, creditShares, sampleInit]
    rw [hsh]; dsimp only [stepUser]; rw [hpr]; simp [s1, s2, sampleInit, creditShares, amt, MIN_SHARES]
  refine ⟨s1, s2, user, Reachable.step (Reachable.init sampleInit_valid) hdep, by simp [s1, creditShares, sampleInit], by simp [s1, creditShares, amt, MIN_SHARES], ?_, hcd, ?_⟩
  · intro receiver a; simp [stepUser, s1, sampleInit, creditShares]
  · simp [stepUser, s2, debitShares, s1, creditShares, sampleInit]

end Evm.Protocols.Ethena
