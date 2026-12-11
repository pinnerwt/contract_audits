/-
  Evm/Protocols/Veda/Global.lean — Formal Model & Verification of Veda BoringVault
  Verbatim Solidity 0.8.21 (`/home/pgi/trading/audits/evm-next20/veda/src/`):
    - `base/BoringVault.sol`: `manage` (L43-65), `enter` (L74-85), `exit` (L94-105),
      `setBeforeTransferHook` / `_callBeforeTransfer` / `transfer` / `transferFrom` (L113-132).
    - `base/Roles/TellerWithMultiAssetSupport.sol`: `MAX_SHARE_LOCK_PERIOD` (L43), `shareLockPeriod` (L69),
      `shareUnlockTime` (L84), `setShareLockPeriod` (L227-230), `beforeTransfer` (L319-324),
      `deposit` (L374-401), `bulkWithdraw` (L445-459), `_erc20Deposit` (L466-479), `_afterPublicDeposit` (L493-510).
    - `base/Roles/AccountantWithRateProviders.sol`: `pause`/`unpause` (L157-170), `updateUpper`/`updateLower` (L189-205),
      `updateExchangeRate` (L281-302), `getRate`/`getRateSafe`/`getRateInQuoteSafe` (L346-390),
      `_beforeUpdateExchangeRate` (L452-471).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Veda
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BPS_SCALE             : Nat := 10000  -- `AccountantWithRateProviders.sol:190, 201, 469-470`
def MAX_SHARE_LOCK_PERIOD : Nat := 259200 -- `3 days` (`TellerWithMultiAssetSupport.sol:43`)
@[inline] def mulDivDown (x y d : Nat) : Nat := (x * y) / d

/-! ### 1. Finite-Support Multi-Account Share Ledger -/
def sumShares (accs : List Address) (sh : Address → Nat) : Nat := match accs with | [] => 0 | a :: r => sh a + sumShares r sh
def updAdd (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x + v else m x
def updSub (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x - v else m x
def updSet (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

private theorem sumShares_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) :
    sumShares accs f = sumShares accs g := by
  induction accs with | nil => rfl | cons a r ih =>
    simp only [sumShares]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem mem_le_sumShares (accs : List Address) (sh : Address → Nat) (k : Address) (hm : k ∈ accs) :
    sh k ≤ sumShares accs sh := by
  induction accs with | nil => cases hm | cons a r ih =>
    simp only [sumShares]; cases hm with | head => omega | tail _ hr => have := ih hr; omega

private theorem updAdd_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updAdd m k v x = m x := by simp [updAdd, beq_false_of_ne h]
private theorem updSub_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updSub m k v x = m x := by simp [updSub, beq_false_of_ne h]
private theorem sumShares_updAdd_mem (accs : List Address) (sh : Address → Nat) (k : Address) (v : Nat)
    (hnd : accs.Nodup) (hm : k ∈ accs) : sumShares accs (updAdd sh k v) = sumShares accs sh + v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumShares]
    cases hm with
    | head => have hc := sumShares_congr r (updAdd sh k v) sh (fun x hx => updAdd_ne (fun he : x = k => hnot (he ▸ hx))); simp [updAdd, hc]; omega
    | tail _ hr => rw [updAdd_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem sumShares_updSub_mem (accs : List Address) (sh : Address → Nat) (k : Address) (v : Nat)
    (hnd : accs.Nodup) (hm : k ∈ accs) (hle : v ≤ sh k) : sumShares accs (updSub sh k v) = sumShares accs sh - v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumShares]
    cases hm with
    | head => have hc := sumShares_congr r (updSub sh k v) sh (fun x hx => updSub_ne (fun he : x = k => hnot (he ▸ hx))); simp [updSub, hc]; omega
    | tail _ hr => have hsum := mem_le_sumShares r sh k hr; rw [updSub_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega

/-! ### 2. Protocol State (`VedaWorld`) & Raw Subsystems (`stepTeller` + `stepAccountantManager`) -/
structure VedaWorld where
  totalShares         : Nat            -- `BoringVault.totalSupply` (`BoringVault.sol:13, 82, 99`)
  exchangeRate        : Nat            -- `AccountantState.exchangeRate` (`AccountantWithRateProviders.sol:38`)
  allowedLowerBps     : Nat            -- `allowedExchangeRateChangeLower` (`AccountantWithRateProviders.sol:40`)
  allowedUpperBps     : Nat            -- `allowedExchangeRateChangeUpper` (`AccountantWithRateProviders.sol:39`)
  paused              : Bool           -- `AccountantState.isPaused` (`AccountantWithRateProviders.sol:42`)
  shareLockPeriod     : Nat            -- `TellerWithMultiAssetSupport.shareLockPeriod` (L69, ≤ 3 days)
  shareUnlockTime     : Address → Nat  -- `TellerWithMultiAssetSupport.shareUnlockTime` (L84, L504)
  vaultActualBal      : Nat            -- Liquid asset balance held directly in `BoringVault`
  managerAllocatedOut : Nat            -- Assets deployed off-vault via `BoringVault.manage` (L43-65)
  oneShare            : Nat            -- `10 ** vault.decimals()` (`TellerWithMultiAssetSupport.sol:168, 179`)
  lastUpdateTimestamp : Nat            -- `AccountantState.lastUpdateTimestamp` (L41)
  minUpdateDelay      : Nat            -- `AccountantState.minimumUpdateDelayInSeconds` (L43)
  asset               : TokenSpec      -- Base/deposit ERC-20 asset
  shares              : Address → Nat  -- Multi-account `BoringVault` ERC-20 share ledger
  trackedAccounts     : List Address   -- Finite support of `shares`

def creditShares (s : VedaWorld) (u : Address) (amt : Nat) : VedaWorld :=
  { s with totalShares := s.totalShares + amt, shares := updAdd s.shares u amt,
           trackedAccounts := if u ∈ s.trackedAccounts then s.trackedAccounts else u :: s.trackedAccounts }
def debitShares (s : VedaWorld) (u : Address) (amt : Nat) : VedaWorld :=
  { s with totalShares := s.totalShares - amt, shares := updSub s.shares u amt }
/-- Verbatim `AccountantWithRateProviders.getRate` (L346-348) & `getRateSafe` (L354-357). -/
def getRate (s : VedaWorld) : Nat := s.exchangeRate
def getRateSafe (s : VedaWorld) : RuntimeResult Nat :=
  if s.paused then .error (.Revert "AccountantWithRateProviders__Paused") else .ok s.exchangeRate
inductive TellerAction where
  | deposit (caller : Address) (depositAmount minimumMint nowTs : Nat)
  | bulkWithdraw (caller : Address) (shareAmount minimumAssets : Nat)
  | transfer (sender to : Address) (amount nowTs : Nat)
  deriving DecidableEq, Repr
inductive AccountantManagerAction where
  | updateExchangeRate (newRate nowTs : Nat) | setBounds (newLower newUpper : Nat)
  | setShareLockPeriod (newPeriod : Nat) | pause | unpause
  | manageAllocateOut (amount : Nat) | manageRecallIn (amount : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: `TellerWithMultiAssetSupport` (`deposit`, `bulkWithdraw`, `beforeTransfer` hook). -/
def stepTeller (s : VedaWorld) (act : TellerAction) : RuntimeResult VedaWorld := match act with
  | .deposit caller depositAmount minimumMint nowTs =>
    if s.paused then .error (.Revert "AccountantWithRateProviders__Paused")               -- Accountant L388
    else if depositAmount == 0 then .error (.Revert "TellerWithMultiAssetSupport__ZeroAssets") -- Teller L474
    else if s.exchangeRate == 0 then .error (.Revert "DivisionByZero")
    else
      let delivered := deliveredAmount s.asset depositAmount
      let sh := mulDivDown depositAmount s.oneShare s.exchangeRate                        -- Teller L475
      if sh < minimumMint then .error (.Revert "TellerWithMultiAssetSupport__MinimumMintNotMet") -- L477
      else
        let s1 := creditShares s caller sh                                                -- BoringVault.enter L74-85
        let unlock' := if s.shareLockPeriod > 0 then updSet s.shareUnlockTime caller (nowTs + s.shareLockPeriod)
                       else s.shareUnlockTime                                             -- Teller L503-504
        .ok { s1 with vaultActualBal := s.vaultActualBal + delivered, shareUnlockTime := unlock' }
  | .bulkWithdraw caller shareAmount minimumAssets =>
    if s.paused then .error (.Revert "AccountantWithRateProviders__Paused")               -- Accountant L388
    else if shareAmount == 0 then .error (.Revert "TellerWithMultiAssetSupport__ZeroShares") -- Teller L454
    else
      let assetsOut := mulDivDown shareAmount s.exchangeRate s.oneShare                   -- Teller L455
      if assetsOut < minimumAssets then .error (.Revert "TellerWithMultiAssetSupport__MinimumAssetsNotMet") -- L456
      else if shareAmount > s.shares caller then .error .InsufficientBalance              -- BoringVault._burn L99
      else if assetsOut > s.vaultActualBal then .error (.Revert "INSUFFICIENT_VAULT_BALANCE") -- BoringVault.exit L102
      else .ok { debitShares s caller shareAmount with vaultActualBal := s.vaultActualBal - assetsOut }
  | .transfer sender to amount nowTs =>
    if s.shareUnlockTime sender > nowTs then .error (.Revert "TellerWithMultiAssetSupport__SharesAreLocked") -- Teller L323
    else if amount > s.shares sender then .error .InsufficientBalance
    else if sender == to then .ok s
    else .ok (creditShares (debitShares s sender amount) to amount)

/-- Subsystem B: `AccountantWithRateProviders` + `BoringVault.manage` + Teller admin bounds. -/
def stepAccountantManager (s : VedaWorld) (act : AccountantManagerAction) : RuntimeResult VedaWorld := match act with
  | .updateExchangeRate newRate nowTs =>                                                  -- Accountant L281-302, L452-471
    if s.paused then .error (.Revert "AccountantWithRateProviders__Paused")               -- L464
    else
      let upperLim := mulDivDown s.exchangeRate s.allowedUpperBps BPS_SCALE               -- L469
      let lowerLim := mulDivDown s.exchangeRate s.allowedLowerBps BPS_SCALE               -- L470
      let shouldPause := nowTs < s.lastUpdateTimestamp + s.minUpdateDelay                 -- L468
                         || newRate > upperLim || newRate < lowerLim
      .ok { s with paused := if shouldPause then true else s.paused,                      -- L289-292
                   exchangeRate := newRate, lastUpdateTimestamp := nowTs }                -- L297-299
  | .setBounds newLower newUpper =>                                                       -- Accountant L189-205
    if newUpper < BPS_SCALE then .error (.Revert "AccountantWithRateProviders__UpperBoundTooSmall") -- L190
    else if newLower > BPS_SCALE then .error (.Revert "AccountantWithRateProviders__LowerBoundTooLarge") -- L201
    else .ok { s with allowedLowerBps := newLower, allowedUpperBps := newUpper }
  | .setShareLockPeriod newPeriod =>                                                      -- Teller L227-230
    if newPeriod > MAX_SHARE_LOCK_PERIOD then .error (.Revert "TellerWithMultiAssetSupport__ShareLockPeriodTooLong") -- L228
    else .ok { s with shareLockPeriod := newPeriod }
  | .pause => .ok { s with paused := true }                                               -- Accountant L157-160
  | .unpause => .ok { s with paused := false }                                            -- Accountant L167-170
  | .manageAllocateOut amount =>                                                          -- BoringVault.manage L43-49
    if amount > s.vaultActualBal then .error (.Revert "INSUFFICIENT_VAULT_BALANCE")
    else .ok { s with vaultActualBal := s.vaultActualBal - amount, managerAllocatedOut := s.managerAllocatedOut + amount }
  | .manageRecallIn amount =>                                                             -- BoringVault.manage L43-49
    if amount > s.managerAllocatedOut then .error (.Revert "EXCEEDS_ALLOCATED")
    else .ok { s with vaultActualBal := s.vaultActualBal + amount, managerAllocatedOut := s.managerAllocatedOut - amount }

/-! ### 3. Share Conservation & Rate Bounds Invariant (`compose2_inductive_invariant`) -/
def GlobalInv (s : VedaWorld) : Prop :=
  s.oneShare ≥ 1 ∧ s.allowedLowerBps ≤ BPS_SCALE ∧ BPS_SCALE ≤ s.allowedUpperBps ∧
  s.shareLockPeriod ≤ MAX_SHARE_LOCK_PERIOD ∧ s.trackedAccounts.Nodup ∧
  (∀ u, u ∉ s.trackedAccounts → s.shares u = 0) ∧ s.totalShares = sumShares s.trackedAccounts s.shares
def initVeda (s : VedaWorld) : Prop :=
  s.oneShare ≥ 1 ∧ s.allowedLowerBps ≤ BPS_SCALE ∧ BPS_SCALE ≤ s.allowedUpperBps ∧
  s.shareLockPeriod ≤ MAX_SHARE_LOCK_PERIOD ∧ s.totalShares = 0 ∧ s.vaultActualBal = 0 ∧
  s.managerAllocatedOut = 0 ∧ s.trackedAccounts = [] ∧ (∀ u, s.shares u = 0)
def vedaSystem : EvmSystem VedaWorld (Action2 TellerAction AccountantManagerAction) :=
  compose2 initVeda stepTeller stepAccountantManager

private theorem creditShares_preserves (s : VedaWorld) (u : Address) (amt : Nat) (h : GlobalInv s) :
    GlobalInv (creditShares s u amt) := by
  rcases h with ⟨hO, hLo, hUp, hLk, hNd, hSup, hSum⟩; refine ⟨hO, hLo, hUp, hLk, ?_, ?_, ?_⟩
  · dsimp only [creditShares]; split; exact hNd; exact List.nodup_cons.mpr ⟨‹_›, hNd⟩
  · intro x hx; dsimp only [creditShares] at hx ⊢; split at hx
    · rw [updAdd_ne (fun he : x = u => hx (he ▸ ‹u ∈ s.trackedAccounts›))]; exact hSup x hx
    · rw [updAdd_ne (fun he : x = u => hx (he ▸ List.Mem.head _))]; exact hSup x (fun hm => hx (List.Mem.tail _ hm))
  · dsimp only [creditShares]; split
    · rw [sumShares_updAdd_mem _ _ _ _ hNd ‹_›, hSum]
    · have hc := sumShares_congr s.trackedAccounts (updAdd s.shares u amt) s.shares
        (fun x hx => updAdd_ne (fun he : x = u => ‹u ∉ s.trackedAccounts› (he ▸ hx)))
      simp [sumShares, updAdd, hSup u ‹_›, hc, hSum]; omega

private theorem debitShares_preserves (s : VedaWorld) (u : Address) (amt : Nat) (h : GlobalInv s)
    (hle : amt ≤ s.shares u) : GlobalInv (debitShares s u amt) := by
  rcases h with ⟨hO, hLo, hUp, hLk, hNd, hSup, hSum⟩
  refine ⟨hO, hLo, hUp, hLk, hNd, fun x hx => by dsimp [debitShares, updSub]; split <;> simp [hSup x hx], ?_⟩
  dsimp only [debitShares]; by_cases hm : u ∈ s.trackedAccounts
  · rw [sumShares_updSub_mem _ _ _ _ hNd hm hle, hSum]
  · have ha0 : amt = 0 := by have := hSup u hm; omega
    subst ha0; have heq : updSub s.shares u 0 = s.shares := by funext x; simp [updSub]
    rw [heq, hSum]; omega

theorem stepTeller_preserves (s : VedaWorld) (a : TellerAction) (s' : VedaWorld)
    (hInv : GlobalInv s) (hStep : stepTeller s a = .ok s') : GlobalInv s' := by
  cases a with
  | deposit caller _ _ _ =>
    simp only [stepTeller] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact creditShares_preserves s caller _ hInv
  | bulkWithdraw caller shareAmount _ =>
    simp only [stepTeller] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact debitShares_preserves s caller shareAmount hInv (by omega)
  | transfer sender to amount _ =>
    simp only [stepTeller] at hStep; repeat (split at hStep; · contradiction)
    split at hStep
    · injection hStep with hEq; subst hEq; exact hInv
    · injection hStep with hEq; subst hEq
      exact creditShares_preserves _ to amount (debitShares_preserves s sender amount hInv (by omega))

theorem stepAccountantManager_preserves (s : VedaWorld) (a : AccountantManagerAction) (s' : VedaWorld)
    (hInv : GlobalInv s) (hStep : stepAccountantManager s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hO, hLo, hUp, hLk, hNd, hSup, hSum⟩
  have hFull : GlobalInv s := ⟨hO, hLo, hUp, hLk, hNd, hSup, hSum⟩
  cases a with
  | updateExchangeRate _ _ | manageAllocateOut _ | manageRecallIn _ =>
    simp only [stepAccountantManager] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact hFull
  | setBounds _ _ =>
    simp only [stepAccountantManager] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨hO, by dsimp; omega, by dsimp; omega, hLk, hNd, hSup, hSum⟩
  | setShareLockPeriod _ =>
    simp only [stepAccountantManager] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hO, hLo, hUp, by dsimp; omega, hNd, hSup, hSum⟩
  | pause | unpause =>
    simp only [stepAccountantManager] at hStep; injection hStep with hEq; subst hEq; exact hFull

/-- **Theorem (a) — Share Conservation & Rate Bounds (`compose2_inductive_invariant`)**. -/
theorem veda_share_conservation_inductive : ∀ s, Reachable vedaSystem s → GlobalInv s :=
  compose2_inductive_invariant initVeda GlobalInv stepTeller stepAccountantManager
    (fun s ⟨hO, hLo, hUp, hLk, hTS, _, _, hTr, hSh⟩ =>
      ⟨hO, hLo, hUp, hLk, hTr ▸ List.nodup_nil, fun u _ => hSh u, by rw [hTr, hTS]; rfl⟩)
    stepTeller_preserves stepAccountantManager_preserves

/-! ### 4. Machine-Checked Real Seam / Counterexample Theorem (Law III Liveness) -/
def sampleInit : VedaWorld :=
  { totalShares := 0, exchangeRate := 1000, allowedLowerBps := 9500, allowedUpperBps := 10500,
    paused := false, shareLockPeriod := 100, shareUnlockTime := fun _ => 0,
    vaultActualBal := 0, managerAllocatedOut := 0, oneShare := 1000,
    lastUpdateTimestamp := 0, minUpdateDelay := 10, asset := specUsdc,
    shares := fun _ => 0, trackedAccounts := [] }

theorem sampleInit_valid : initVeda sampleInit :=
  ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Counterexample (b) — Exchange-Rate Auto-Pause, Share-Lock & Off-Vault Allocation Liveness Seam (Law III)**:
    1. Immediately after `deposit`, `shareLockPeriod` blocks `transfer` (`SharesAreLocked`, Teller L323).
    2. Off-vault `manageAllocateOut` blocks `bulkWithdraw` (`INSUFFICIENT_VAULT_BALANCE`, BoringVault L102).
    3. Out-of-bounds `updateExchangeRate` (+20% > +5% upper bound) auto-pauses Accountant (`isPaused = true`,
       Accountant L289-292), reverting ALL `deposit` and `bulkWithdraw` calls (`Paused`, Accountant L388). -/
theorem counterexample_veda_rate_pause_and_lock_liveness :
    ∃ (s1 s2 s3 : VedaWorld) (alice bob : Address),
      Reachable vedaSystem s1 ∧ Reachable vedaSystem s2 ∧ Reachable vedaSystem s3 ∧
      stepTeller s1 (.transfer alice bob 1000 100) = .error (.Revert "TellerWithMultiAssetSupport__SharesAreLocked") ∧
      s2.vaultActualBal + s2.managerAllocatedOut = 1000 ∧
      stepTeller s2 (.bulkWithdraw alice 1000 0) = .error (.Revert "INSUFFICIENT_VAULT_BALANCE") ∧
      s3.paused = true ∧
      stepTeller s3 (.deposit bob 1000 0 200) = .error (.Revert "AccountantWithRateProviders__Paused") ∧
      stepTeller s3 (.bulkWithdraw alice 100 0) = .error (.Revert "AccountantWithRateProviders__Paused") := by
  let alice := addr 1; let bob := addr 2
  let s1 := { creditShares sampleInit alice 1000 with
    vaultActualBal := 1000, shareUnlockTime := updSet sampleInit.shareUnlockTime alice 200 }
  have h1 : vedaSystem.step sampleInit (.a (.deposit alice 1000 0 100)) = .ok s1 := by
    simp [vedaSystem, compose2, stepTeller, deliveredAmount, specUsdc, mulDivDown, sampleInit, s1]
  let s2 := { s1 with vaultActualBal := 200, managerAllocatedOut := 800 }
  have h2 : vedaSystem.step s1 (.b (.manageAllocateOut 800)) = .ok s2 := by
    simp [vedaSystem, compose2, stepAccountantManager, s1, s2, creditShares, sampleInit]
  let s3 := { s2 with paused := true, exchangeRate := 1200, lastUpdateTimestamp := 200 }
  have h3 : vedaSystem.step s2 (.b (.updateExchangeRate 1200 200)) = .ok s3 := by
    simp [vedaSystem, compose2, stepAccountantManager, mulDivDown, BPS_SCALE, s2, s3, s1, creditShares, sampleInit]
  have hr1 : Reachable vedaSystem s1 := .step (.init sampleInit_valid) h1
  have hr2 : Reachable vedaSystem s2 := .step hr1 h2
  have hr3 : Reachable vedaSystem s3 := .step hr2 h3
  refine ⟨s1, s2, s3, alice, bob, hr1, hr2, hr3, by simp [stepTeller, s1, updSet], rfl,
    by simp [stepTeller, mulDivDown, s2, s1, creditShares, updAdd, sampleInit], rfl,
    by simp [stepTeller, s3], by simp [stepTeller, s3]⟩
end Evm.Protocols.Veda
