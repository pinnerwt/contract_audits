/-
  Evm/Protocols/FalconFinance/Global.lean — Formal Model & Verification of Falcon Finance (USDf + StakedUSDf / sUSDf)
  Verbatim mainnet Solidity >=0.8.28 references:
    - `USDf.sol`: L10 (`ERC20PermitUpgradeable`, `AccessControlUpgradeable`), L12-16 (`MINTER_ROLE`, `BURNER_ROLE`,
        `isRestricted`), L33-39 (`setRestriction`), L42-49 (`mint`, `burn`), L51-56 (`_update` restriction check)
    - `sUSDf.sol` (`StakedUSDf`): L15 (`AccessControlUpgradeable`, `ERC20PermitUpgradeable`, `ERC4626Upgradeable`),
        L20-24 (`REWARDER_ROLE`, `MAX_VESTING_PERIOD = 7 days`, `MIN_SHARES = 1e18`, `MAX_COOLDOWN_DURATION = 90 days`,
        `TREASURY`), L83-108 (`setRestrictedStatus`, `redistributeLockedAmount`), L112-118 (`transferInRewards`),
        L121-177 (`withdraw`, `redeem`, `cooldownAssets`, `cooldownShares`, `unstake`), L180-205 (`setCooldownDuration`,
        `setVestingPeriod`, `totalAssets`, `getUnvestedAmount`), L212-273 (`_updateVestingAmount`, `_checkMinShares`,
        `_deposit`, `_withdraw`, `_setVestingPeriod`, `_setCooldownDuration`). Note: no `Pausable`, no `ReentrancyGuard`,
        and no `_update` override on `sUSDf`.
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.FalconFinance
open Evm.Vm Evm.Runtime
def MAX_VESTING_PERIOD : Nat := 7 * 86400     -- `sUSDf.sol:21`
def MIN_SHARES : Nat := 10 ^ 18               -- `sUSDf.sol:22`
def MAX_COOLDOWN_DURATION : Nat := 90 * 86400 -- `sUSDf.sol:23`
def ZERO_ADDR : Address := addr 0

/-! ### Finite-Support Share Ledger Helpers -/
def sumShares (accs : List Address) (sh : Address → Nat) : Nat :=
  match accs with | [] => 0 | a :: rest => sh a + sumShares rest sh
theorem sumShares_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) : sumShares accs f = sumShares accs g := by
  induction accs with | nil => rfl | cons a rest ih => simp only [sumShares]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
theorem sumShares_upd_mem (accs : List Address) (hnd : accs.Nodup) (sh : Address → Nat) (t : Address) (v : Nat) (hmem : t ∈ accs) :
    sumShares accs (fun x => if x == t then v else sh x) + sh t = sumShares accs sh + v := by
  induction accs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [sumShares]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq; rw [sumShares_congr rest (fun x => if x == a then v else sh x) sh (fun x hx => by have hne : (x == a) = false := beq_false_of_ne (fun (h : x = a) => hnm (h ▸ hx)); simp [hne])]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
theorem share_le_sumShares (accs : List Address) (sh : Address → Nat) (hsupp : ∀ a, a ∉ accs → sh a = 0) (u : Address) : sh u ≤ sumShares accs sh := by
  by_cases hm : u ∈ accs
  · clear hsupp; induction accs with | nil => cases hm | cons a rest ih => simp only [sumShares]; cases hm with | head => omega | tail _ h => have := ih h; omega
  · rw [hsupp u hm]; omega

/-! ### Protocol State (`FalconWorld`), Views & Raw Subsystems (Zero Wrapper Guards) -/
structure FalconWorld where
  actualUsdfBal : Nat
  vestingAmount : Nat
  lastDistributionTimestamp : Nat
  vestingPeriod : Nat
  blockTimestamp : Nat
  totalShares : Nat
  siloLocked : Nat
  shares : Address → Nat
  cooldownEnd : Address → Nat
  cooldownAmount : Address → Nat
  restricted : Address → Bool
  cooldownDuration : Nat
  treasury : Address
  admin : Address
  rewarder : Address
  trackedAccounts : List Address
def unvestedAmount (s : FalconWorld) : Nat := -- `sUSDf.sol:195-205`
  let timeSince := s.blockTimestamp - s.lastDistributionTimestamp
  if timeSince ≥ s.vestingPeriod then 0 else ((s.vestingPeriod - timeSince) * s.vestingAmount) / s.vestingPeriod
def effectiveTotalAssets (s : FalconWorld) : Nat := s.actualUsdfBal - unvestedAmount s -- `sUSDf.sol:190-192`
def previewDeposit (s : FalconWorld) (assets : Nat) : Nat :=
  let eff := effectiveTotalAssets s; if s.totalShares == 0 || eff == 0 then assets else (assets * s.totalShares) / eff
def previewRedeem (s : FalconWorld) (shareAmt : Nat) : Nat :=
  if s.totalShares == 0 then shareAmt else (shareAmt * effectiveTotalAssets s) / s.totalShares
def creditShares (s : FalconWorld) (to : Address) (amt : Nat) : FalconWorld :=
  { s with shares := fun x => if x == to then s.shares x + amt else s.shares x, trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }
def debitShares (s : FalconWorld) (fromAddr : Address) (amt : Nat) : FalconWorld :=
  { s with shares := fun x => if x == fromAddr then s.shares x - amt else s.shares x }
inductive UserAction where
  | deposit (caller receiver : Address) (assets : Nat) | redeem (caller receiver : Address) (shareAmt : Nat)
  | cooldownShares (caller : Address) (shareAmt : Nat) | unstake (caller receiver : Address)
  | transfer (sender to : Address) (amount : Nat) | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
inductive AdminAction where
  | transferInRewards (caller : Address) (amount : Nat) | setRestrictedStatus (caller target : Address) (status : Bool)
  | redistributeLockedAmount (caller fromAddr : Address) (burnShares : Bool) | setCooldownDuration (caller : Address) (duration : Nat)
  deriving DecidableEq, Repr
def stepUser (s : FalconWorld) (act : UserAction) : RuntimeResult FalconWorld := match act with
  | .deposit caller receiver assets => -- `sUSDf.sol:226-234`
      if assets == 0 then .error (.Revert "ZeroAmount") else if s.restricted caller || s.restricted receiver then .error .Blacklisted
      else let sh := previewDeposit s assets
           if sh == 0 then .error (.Revert "ZeroAmount") else if s.totalShares + sh > 0 && s.totalShares + sh < MIN_SHARES then .error (.Revert "MinSharesViolation")
           else let s1 := creditShares s receiver sh; .ok { s1 with actualUsdfBal := s.actualUsdfBal + assets, totalShares := s.totalShares + sh }
  | .redeem caller receiver shareAmt => -- `sUSDf.sol:135-146, 236-254`
      if s.cooldownDuration != 0 then .error (.Revert "ExpectedCooldownOff") else if shareAmt == 0 then .error (.Revert "ZeroAmount")
      else if shareAmt > s.shares caller then .error .InsufficientBalance else if s.restricted caller || s.restricted receiver then .error .Blacklisted
      else let assets := previewRedeem s shareAmt
           if assets == 0 then .error (.Revert "ZeroAmount") else if s.totalShares - shareAmt > 0 && s.totalShares - shareAmt < MIN_SHARES then .error (.Revert "MinSharesViolation")
           else let s1 := debitShares s caller shareAmt; .ok { s1 with actualUsdfBal := s.actualUsdfBal - assets, totalShares := s.totalShares - shareAmt }
  | .cooldownShares caller shareAmt => -- `sUSDf.sol:157-162, 236-254`
      if s.cooldownDuration == 0 then .error (.Revert "ExpectedCooldownOn") else if shareAmt == 0 then .error (.Revert "ZeroAmount")
      else if shareAmt > s.shares caller then .error .InsufficientBalance else if s.restricted caller then .error .Blacklisted
      else let assets := previewRedeem s shareAmt
           if assets == 0 then .error (.Revert "ZeroAmount") else if s.totalShares - shareAmt > 0 && s.totalShares - shareAmt < MIN_SHARES then .error (.Revert "MinSharesViolation")
           else let s1 := debitShares s caller shareAmt
                .ok { s1 with actualUsdfBal := s.actualUsdfBal - assets, siloLocked := s.siloLocked + assets, totalShares := s.totalShares - shareAmt, cooldownEnd := fun x => if x == caller then s.blockTimestamp + s.cooldownDuration else s.cooldownEnd x, cooldownAmount := fun x => if x == caller then s.cooldownAmount x + assets else s.cooldownAmount x }
  | .unstake caller receiver => -- `sUSDf.sol:165-177` (no `cooldownDuration == 0` bypass)
      if receiver == ZERO_ADDR then .error (.Revert "ZeroAddress") else if !(s.blockTimestamp >= s.cooldownEnd caller) then .error (.Revert "CooldownNotEnded")
      else .ok { s with siloLocked := s.siloLocked - s.cooldownAmount caller, cooldownEnd := fun x => if x == caller then 0 else s.cooldownEnd x, cooldownAmount := fun x => if x == caller then 0 else s.cooldownAmount x }
  | .transfer sender to amount => -- `sUSDf.sol` has NO `_update` override -> no `isRestricted` check!
      if to == ZERO_ADDR then .error (.Revert "ERC20InvalidReceiver") else if amount > s.shares sender then .error .InsufficientBalance
      else if sender == to then .ok s else .ok (creditShares (debitShares s sender amount) to amount)
  | .advanceTime dt => .ok { s with blockTimestamp := s.blockTimestamp + dt }
def stepAdmin (s : FalconWorld) (act : AdminAction) : RuntimeResult FalconWorld := match act with
  | .transferInRewards caller amount => -- `sUSDf.sol:112-118, 212-217`
      if caller != s.rewarder then .error .Unauthorized else if s.totalShares == 0 then .error (.Revert "MinSharesViolation")
      else if amount == 0 then .error (.Revert "ZeroAmount") else if unvestedAmount s > 0 then .error (.Revert "RewardsStillVesting")
      else .ok { s with actualUsdfBal := s.actualUsdfBal + amount, vestingAmount := amount, lastDistributionTimestamp := s.blockTimestamp }
  | .setRestrictedStatus caller target status => -- `sUSDf.sol:83-89`
      if caller != s.admin then .error .Unauthorized else if target == ZERO_ADDR then .error (.Revert "ZeroAddress")
      else if s.restricted target == status then .error (.Revert "StatusNotChanged") else .ok { s with restricted := fun x => if x == target then status else s.restricted x }
  | .redistributeLockedAmount caller fromAddr burnShares => -- `sUSDf.sol:92-108`
      if caller != s.admin then .error .Unauthorized else if !s.restricted fromAddr then .error (.Revert "AddressNotRestricted")
      else let amt := s.shares fromAddr
           if amt == 0 then .error (.Revert "ZeroAmount")
           else if burnShares then
             let usdfToVest := previewRedeem s amt
             if usdfToVest == 0 then .error (.Revert "ZeroAmount") else if unvestedAmount s > 0 then .error (.Revert "RewardsStillVesting")
             else let sBurn := debitShares s fromAddr amt; .ok { sBurn with totalShares := s.totalShares - amt, vestingAmount := usdfToVest, lastDistributionTimestamp := s.blockTimestamp }
           else if fromAddr == s.treasury then .ok s else .ok (creditShares (debitShares s fromAddr amt) s.treasury amt)
  | .setCooldownDuration caller duration => -- `sUSDf.sol:180-182, 266-273`
      if caller != s.admin then .error .Unauthorized else if s.cooldownDuration == duration then .error (.Revert "DurationNotChanged")
      else if duration > MAX_COOLDOWN_DURATION then .error (.Revert "DurationExceedsMax") else .ok { s with cooldownDuration := duration }
/-- Verbatim `setVestingPeriod` (`sUSDf.sol:185-187, 256-264`): no `unvestedAmount`/`actualUsdfBal` check. -/
def rawSetVestingPeriod (s : FalconWorld) (caller : Address) (newPeriod : Nat) : RuntimeResult FalconWorld :=
  if caller != s.admin then .error .Unauthorized else if newPeriod > MAX_VESTING_PERIOD then .error (.Revert "DurationExceedsMax")
  else if s.vestingPeriod == newPeriod then .error (.Revert "DurationNotChanged")
  else if !(newPeriod > 0 || s.cooldownDuration > 0) then .error (.Revert "ExpectedCooldownOn") else .ok { s with vestingPeriod := newPeriod }

/-! ### Global Invariant & Inductive Solvency + Share Conservation Proof -/
def initFalcon (s : FalconWorld) : Prop :=
  s.actualUsdfBal = 0 ∧ s.vestingAmount = 0 ∧ s.totalShares = 0 ∧ s.siloLocked = 0 ∧
  s.vestingPeriod ≤ MAX_VESTING_PERIOD ∧ s.cooldownDuration ≤ MAX_COOLDOWN_DURATION ∧ s.trackedAccounts = [] ∧ (∀ a, s.shares a = 0)
def GlobalInv (s : FalconWorld) : Prop :=
  s.actualUsdfBal ≥ effectiveTotalAssets s + unvestedAmount s ∧ s.actualUsdfBal ≥ unvestedAmount s ∧
  s.vestingPeriod ≤ MAX_VESTING_PERIOD ∧ s.cooldownDuration ≤ MAX_COOLDOWN_DURATION ∧
  s.trackedAccounts.Nodup ∧ (∀ a, a ∉ s.trackedAccounts → s.shares a = 0) ∧ s.totalShares = sumShares s.trackedAccounts s.shares
theorem mkInv {s : FalconWorld} (hu : s.actualUsdfBal ≥ unvestedAmount s) (hvp : s.vestingPeriod ≤ MAX_VESTING_PERIOD)
    (hcd : s.cooldownDuration ≤ MAX_COOLDOWN_DURATION) (hnd : s.trackedAccounts.Nodup)
    (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0) (hsum : s.totalShares = sumShares s.trackedAccounts s.shares) : GlobalInv s :=
  ⟨by simp only [effectiveTotalAssets]; omega, hu, hvp, hcd, hnd, hsupp, hsum⟩
theorem unvestedAmount_le_vesting (s : FalconWorld) : unvestedAmount s ≤ s.vestingAmount := by
  unfold unvestedAmount; dsimp only; split; · omega
  · have h2 := Nat.div_le_div_right (c := s.vestingPeriod) (Nat.mul_le_mul_right s.vestingAmount (by omega : s.vestingPeriod - (s.blockTimestamp - s.lastDistributionTimestamp) ≤ s.vestingPeriod))
    rwa [Nat.mul_div_right _ (by omega : 0 < s.vestingPeriod)] at h2
theorem previewRedeem_le_effective (s : FalconWorld) (sh : Nat) (hpos : s.totalShares > 0) (hle : sh ≤ s.totalShares) : previewRedeem s sh ≤ effectiveTotalAssets s := by
  unfold previewRedeem; rw [beq_false_of_ne (Nat.ne_of_gt hpos)]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h2 := Nat.div_le_div_right (c := s.totalShares) (Nat.mul_le_mul_right (effectiveTotalAssets s) hle); rwa [Nat.mul_div_right _ hpos] at h2
theorem previewRedeem_self (s : FalconWorld) (hpos : s.totalShares > 0) : previewRedeem s s.totalShares = effectiveTotalAssets s := by
  unfold previewRedeem; rw [beq_false_of_ne (Nat.ne_of_gt hpos)]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.mul_div_cancel_left _ hpos
theorem creditShares_props (s : FalconWorld) (to : Address) (amt : Nat) (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0) :
    (creditShares s to amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (creditShares s to amt).trackedAccounts → (creditShares s to amt).shares a = 0) ∧
    sumShares (creditShares s to amt).trackedAccounts (creditShares s to amt).shares = sumShares s.trackedAccounts s.shares + amt := by
  unfold creditShares; by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]; have hupd := sumShares_upd_mem s.trackedAccounts hnd s.shares to (s.shares to + amt) hmem
    refine ⟨hnd, fun a ha => by have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ hmem)); simp [hne, hsupp a ha], ?_⟩
    rw [sumShares_congr s.trackedAccounts _ (fun x => if x == to then s.shares to + amt else s.shares x) (fun x _ => by by_cases h : x = to <;> simp [h])]; omega
  · simp only [hmem, ↓reduceIte]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => by have hne : (a == to) = false := beq_false_of_ne (fun (h : a = to) => ha (h ▸ List.Mem.head _)); simp [hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))], ?_⟩
    simp only [sumShares, beq_self_eq_true, ↓reduceIte, hsupp to hmem]
    rw [sumShares_congr s.trackedAccounts _ s.shares (fun x hx => by have hne : (x == to) = false := beq_false_of_ne (fun (h : x = to) => hmem (h ▸ hx)); simp [hne])]; omega
theorem debitShares_props (s : FalconWorld) (fromAddr : Address) (amt : Nat) (hnd : s.trackedAccounts.Nodup)
    (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0) (hle : amt ≤ s.shares fromAddr) :
    (debitShares s fromAddr amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (debitShares s fromAddr amt).trackedAccounts → (debitShares s fromAddr amt).shares a = 0) ∧
    sumShares (debitShares s fromAddr amt).trackedAccounts (debitShares s fromAddr amt).shares + amt = sumShares s.trackedAccounts s.shares := by
  unfold debitShares; refine ⟨hnd, fun a ha => by by_cases h : a = fromAddr; (subst h; simp [hsupp a ha]); simp [beq_false_of_ne h, hsupp a ha], ?_⟩
  by_cases hmem : fromAddr ∈ s.trackedAccounts
  · have hupd := sumShares_upd_mem s.trackedAccounts hnd s.shares fromAddr (s.shares fromAddr - amt) hmem
    dsimp only; rw [sumShares_congr s.trackedAccounts _ (fun x => if x == fromAddr then s.shares fromAddr - amt else s.shares x) (fun x _ => by by_cases h : x = fromAddr <;> simp [h])]; omega
  · have h0 := hsupp fromAddr hmem; have hamt0 : amt = 0 := by omega
    subst hamt0; dsimp only; rw [sumShares_congr s.trackedAccounts _ s.shares (fun x _ => by by_cases h : x = fromAddr <;> simp [h])]; omega
theorem debitRedeem_inv (s : FalconWorld) (caller : Address) (shareAmt : Nat) (hunv : s.actualUsdfBal ≥ unvestedAmount s)
    (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.shares a = 0) (hsum : s.totalShares = sumShares s.trackedAccounts s.shares)
    (hnz : ¬(shareAmt == 0) = true) (hle : shareAmt ≤ s.shares caller) :
    s.actualUsdfBal - previewRedeem s shareAmt ≥ unvestedAmount s ∧ (debitShares s caller shareAmt).trackedAccounts.Nodup ∧
    (∀ a, a ∉ (debitShares s caller shareAmt).trackedAccounts → (debitShares s caller shareAmt).shares a = 0) ∧
    s.totalShares - shareAmt = sumShares (debitShares s caller shareAmt).trackedAccounts (debitShares s caller shareAmt).shares := by
  have hshLe : s.shares caller ≤ s.totalShares := by rw [hsum]; exact share_le_sumShares _ _ hsupp caller
  have hnz' : shareAmt ≠ 0 := fun h => by simp [h] at hnz
  have hpr := previewRedeem_le_effective s shareAmt (by omega) (Nat.le_trans hle hshLe)
  rcases debitShares_props s caller shareAmt hnd hsupp hle with ⟨hnd', hsupp', hsum'⟩
  exact ⟨by simp only [effectiveTotalAssets] at hpr; omega, hnd', hsupp', by omega⟩
theorem stepUser_preserves_inv (s : FalconWorld) (act : UserAction) (s' : FalconWorld) (hInv : GlobalInv s) (hst : stepUser s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨_, hunv, hvp, hcd, hnd, hsupp, hsum⟩
  cases act with
  | deposit caller receiver assets =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases creditShares_props s receiver (previewDeposit s assets) hnd hsupp with ⟨hnd', hsupp', hsum'⟩
    exact mkInv (by change unvestedAmount s ≤ s.actualUsdfBal + assets; omega) hvp hcd hnd' hsupp' (by simp [hsum, hsum'])
  | redeem caller receiver shareAmt =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases debitRedeem_inv s caller shareAmt hunv hnd hsupp hsum hnz (by omega) with ⟨hu', hnd', hsupp', hsum'⟩
    exact mkInv hu' hvp hcd hnd' hsupp' hsum'
  | cooldownShares caller shareAmt =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    rcases debitRedeem_inv s caller shareAmt hunv hnd hsupp hsum hnz (by omega) with ⟨hu', hnd', hsupp', hsum'⟩
    exact mkInv hu' hvp hcd hnd' hsupp' hsum'
  | unstake caller receiver => unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact mkInv hunv hvp hcd hnd hsupp hsum
  | transfer sender to amount =>
    unfold stepUser at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst
    by_cases hsame : (sender == to) = true
    · simp [hsame] at hst; subst hst; exact mkInv hunv hvp hcd hnd hsupp hsum
    · simp [hsame] at hst; subst hst; rcases debitShares_props s sender amount hnd hsupp (by omega) with ⟨hnd1, hsupp1, hsum1⟩
      rcases creditShares_props (debitShares s sender amount) to amount hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
      exact mkInv hunv hvp hcd hnd2 hsupp2 (by change s.totalShares = _; omega)
  | advanceTime dt =>
    unfold stepUser at hst; injection hst with hs'; subst hs'
    have hmono : unvestedAmount { s with blockTimestamp := s.blockTimestamp + dt } ≤ unvestedAmount s := by
      unfold unvestedAmount; dsimp only; split <;> (try omega); split <;> (try omega); exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    exact mkInv (Nat.le_trans hmono hunv) hvp hcd hnd hsupp hsum
theorem stepAdmin_preserves_inv (s : FalconWorld) (act : AdminAction) (s' : FalconWorld) (hInv : GlobalInv s) (hst : stepAdmin s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨_, hunv, hvp, hcd, hnd, hsupp, hsum⟩
  cases act with
  | transferInRewards caller amount =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hle := unvestedAmount_le_vesting { s with actualUsdfBal := s.actualUsdfBal + amount, vestingAmount := amount, lastDistributionTimestamp := s.blockTimestamp }
    exact mkInv (by dsimp at hle ⊢; omega) hvp hcd hnd hsupp hsum
  | setRestrictedStatus caller target status =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact mkInv hunv hvp hcd hnd hsupp hsum
  | redistributeLockedAmount caller fromAddr burnShares =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst
    have hshLe : s.shares fromAddr ≤ s.totalShares := by rw [hsum]; exact share_le_sumShares _ _ hsupp fromAddr
    rcases debitShares_props s fromAddr (s.shares fromAddr) hnd hsupp (Nat.le_refl _) with ⟨hnd1, hsupp1, hsum1⟩
    cases burnShares with
    | true =>
      simp only [↓reduceIte] at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hu0, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
      have hunv0 : unvestedAmount s = 0 := by omega
      have hnz' : s.shares fromAddr ≠ 0 := fun h => by simp [h] at hnz
      have hpr := previewRedeem_le_effective s (s.shares fromAddr) (by omega) hshLe
      simp only [effectiveTotalAssets, hunv0, Nat.sub_zero] at hpr
      have huv := unvestedAmount_le_vesting { debitShares s fromAddr (s.shares fromAddr) with totalShares := s.totalShares - s.shares fromAddr, vestingAmount := previewRedeem s (s.shares fromAddr), lastDistributionTimestamp := s.blockTimestamp }
      exact mkInv (by dsimp [debitShares] at huv ⊢; omega) hvp hcd hnd1 hsupp1 (by dsimp; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hst
      by_cases hsame : (fromAddr == s.treasury) = true
      · simp [hsame] at hst; subst hst; exact mkInv hunv hvp hcd hnd hsupp hsum
      · simp [hsame] at hst; subst hst; rcases creditShares_props (debitShares s fromAddr (s.shares fromAddr)) s.treasury (s.shares fromAddr) hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
        exact mkInv hunv hvp hcd hnd2 hsupp2 (by change s.totalShares = _; omega)
  | setCooldownDuration caller duration =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hgt, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact mkInv hunv hvp (by dsimp; omega) hnd hsupp hsum
def falconSystem : EvmSystem FalconWorld (Action2 UserAction AdminAction) := compose2 initFalcon stepUser stepAdmin
/-- **Theorem (a) — Solvency & Share Conservation (`compose2_inductive_invariant`)**. -/
theorem falcon_solvency_inductive : ∀ s, Reachable falconSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initFalcon GlobalInv stepUser stepAdmin
  · intro s ⟨hb, hv, hts, _, hvp, hcd, hacc, hsh⟩
    have hu0 : unvestedAmount s = 0 := by unfold unvestedAmount; dsimp only; rw [hv]; split <;> simp
    exact mkInv (by omega) hvp hcd (by rw [hacc]; exact List.nodup_nil) (fun a _ => hsh a) (by rw [hts, hacc]; rfl)
  · exact stepUser_preserves_inv
  · exact stepAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real Audit Seams) -/
def sampleInit : FalconWorld :=
  { actualUsdfBal := 0, vestingAmount := 0, lastDistributionTimestamp := 0, vestingPeriod := 86400, blockTimestamp := 1000, totalShares := 0, siloLocked := 0, shares := fun _ => 0, cooldownEnd := fun _ => 0, cooldownAmount := fun _ => 0, restricted := fun _ => false, cooldownDuration := 7 * 86400, treasury := addr 1, admin := addr 2, rewarder := addr 3, trackedAccounts := [] }
theorem sampleInit_valid : initFalcon sampleInit := ⟨rfl, rfl, rfl, rfl, by decide, by decide, rfl, fun _ => rfl⟩
/-- **Theorem (b1) — Restriction Confiscation, Missing `_update` Transfer Bypass & Cooldown Seams (`sUSDf.sol:83-108, 135-177`)**. -/
theorem counterexample_falcon_restriction_or_cooldown_seam :
    (∃ s s' sEsc u, Reachable falconSystem s ∧ s.shares u > 0 ∧
      stepAdmin s (.redistributeLockedAmount s.admin u false) = .ok s' ∧ s'.shares u = 0 ∧ s'.shares s.treasury = s.shares u ∧
      stepUser s (.transfer u (addr 99) (s.shares u)) = .ok sEsc ∧ sEsc.shares (addr 99) = s.shares u) ∧
    (∃ s s' u, Reachable falconSystem s ∧ s.cooldownDuration > 0 ∧
      (∀ r a, stepUser s (.redeem u r a) = .error (.Revert "ExpectedCooldownOff")) ∧
      stepUser s (.cooldownShares u (s.shares u)) = .ok s' ∧ stepUser s' (.unstake u u) = .error (.Revert "CooldownNotEnded")) := by
  let u := addr 10; let amt := 10 * MIN_SHARES
  let s1 := { creditShares sampleInit u amt with actualUsdfBal := amt, totalShares := amt }
  have h1 : falconSystem.step sampleInit (.a (.deposit u u amt)) = .ok s1 := by simp [falconSystem, compose2, stepUser, previewDeposit, sampleInit, s1, amt, MIN_SHARES]
  let s2 := { s1 with restricted := fun x => if x == u then true else s1.restricted x }
  have h2 : falconSystem.step s1 (.b (.setRestrictedStatus (addr 2) u true)) = .ok s2 := rfl
  let s3 := creditShares (debitShares s2 u amt) (addr 1) amt; let sEsc := creditShares (debitShares s2 u amt) (addr 99) amt
  have ⟨hne0, hne1, hne2, hne3, hne4, hne5⟩ : u ≠ ZERO_ADDR ∧ u ≠ addr 1 ∧ addr 1 ≠ u ∧ u ≠ addr 99 ∧ addr 99 ≠ u ∧ addr 99 ≠ ZERO_ADDR := by decide
  have hred : stepAdmin s2 (.redistributeLockedAmount s2.admin u false) = .ok s3 := by simp [stepAdmin, s2, s1, s3, sampleInit, creditShares, amt, MIN_SHARES, hne1]
  have hesc : stepUser s2 (.transfer u (addr 99) (s2.shares u)) = .ok sEsc := by simp [stepUser, s2, s1, sEsc, sampleInit, creditShares, hne3, hne5]
  have hpr : previewRedeem s1 amt = amt := by simpa [s1, effectiveTotalAssets, unvestedAmount, sampleInit, creditShares] using previewRedeem_self s1 (by simp [s1, amt, MIN_SHARES])
  let s1' := { debitShares s1 u amt with actualUsdfBal := 0, siloLocked := amt, totalShares := 0, cooldownEnd := fun x => if x == u then 1000 + 7 * 86400 else 0, cooldownAmount := fun x => if x == u then amt else 0 }
  have hcd : stepUser s1 (.cooldownShares u (s1.shares u)) = .ok s1' := by
    have hsh : s1.shares u = amt := by simp [s1, creditShares, sampleInit]
    rw [hsh]; dsimp only [stepUser]; rw [hpr]; simp [s1, s1', sampleInit, creditShares, amt, MIN_SHARES]
  refine ⟨⟨s2, s3, sEsc, u, Reachable.step (Reachable.step (Reachable.init sampleInit_valid) h1) h2, by simp [s2, s1, creditShares, amt, MIN_SHARES], hred, by simp [s3, creditShares, debitShares, s2, s1, sampleInit, hne1], by simp [s3, creditShares, debitShares, s2, s1, sampleInit, hne2], hesc, by simp [sEsc, creditShares, debitShares, s2, s1, sampleInit, hne4]⟩,
    ⟨s1, s1', u, Reachable.step (Reachable.init sampleInit_valid) h1, by decide, fun r a => by simp [stepUser, s1, sampleInit, creditShares], hcd, by simp [stepUser, s1', debitShares, s1, creditShares, sampleInit, hne0]⟩⟩
/-- **Theorem (b2) — `setVestingPeriod` Retroactive Underflow DoS (`sUSDf.sol:185-192, 256-264`)**. -/
theorem counterexample_falcon_vesting_period_underflow :
    ∃ s s', Reachable falconSystem s ∧ rawSetVestingPeriod s s.admin (7 * 86400) = .ok s' ∧ s'.actualUsdfBal < unvestedAmount s' := by
  let u := addr 10; let amt := MIN_SHARES; have hpos : 0 < amt := by decide
  let s1 := { creditShares sampleInit u amt with actualUsdfBal := amt, totalShares := amt }
  have h1 : falconSystem.step sampleInit (.a (.deposit u u amt)) = .ok s1 := by simp [falconSystem, compose2, stepUser, previewDeposit, sampleInit, s1, amt, MIN_SHARES]
  let s2 := { s1 with actualUsdfBal := amt + amt, vestingAmount := amt, lastDistributionTimestamp := 1000 }
  have hu1 : unvestedAmount s1 = 0 := by simp [unvestedAmount, s1, creditShares, sampleInit]
  have h2 : falconSystem.step s1 (.b (.transferInRewards (addr 3) amt)) = .ok s2 := by dsimp only [falconSystem, compose2, stepAdmin]; rw [hu1]; simp [s1, s2, sampleInit, creditShares, amt, MIN_SHARES]
  let s3 := { s2 with blockTimestamp := 1000 + 2 * 86400 }
  have h3 : falconSystem.step s2 (.a (.advanceTime (2 * 86400))) = .ok s3 := rfl
  have hu3 : unvestedAmount s3 = 0 := by simp [unvestedAmount, s3, s2, s1, creditShares, sampleInit]
  have hpr : previewRedeem s3 amt = amt + amt := by simpa [s3, s2, s1, effectiveTotalAssets, hu3] using previewRedeem_self s3 (by dsimp [s3, s2, s1]; exact hpos)
  let s4 := { debitShares s3 u amt with actualUsdfBal := 0, siloLocked := amt + amt, totalShares := 0, cooldownEnd := fun x => if x == u then 1000 + 2 * 86400 + 7 * 86400 else 0, cooldownAmount := fun x => if x == u then amt + amt else 0 }
  have h4 : falconSystem.step s3 (.a (.cooldownShares u amt)) = .ok s4 := by dsimp only [falconSystem, compose2, stepUser]; rw [hpr]; simp [s3, s2, s1, s4, sampleInit, creditShares, amt, MIN_SHARES]
  have hvp : rawSetVestingPeriod s4 s4.admin (7 * 86400) = .ok { s4 with vestingPeriod := 7 * 86400 } := by simp [rawSetVestingPeriod, s4, s3, s2, s1, debitShares, creditShares, sampleInit, MAX_VESTING_PERIOD]
  refine ⟨s4, { s4 with vestingPeriod := 7 * 86400 }, Reachable.step (Reachable.step (Reachable.step (Reachable.step (Reachable.init sampleInit_valid) h1) h2) h3) h4, hvp, ?_⟩
  unfold unvestedAmount; dsimp only [s4, s3, s2, s1, debitShares, creditShares, sampleInit]; split; · omega
  · apply Nat.div_pos _ (by omega); simp only [amt, MIN_SHARES]; omega

end Evm.Protocols.FalconFinance
