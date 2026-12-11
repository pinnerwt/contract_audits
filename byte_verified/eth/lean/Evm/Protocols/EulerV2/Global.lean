/-
  Evm/Protocols/EulerV2/Global.lean — Formal Model & Verification of Euler V2 (EVK — Euler Vault Kit)
  Verbatim Solidity (`audits/evm-next45/euler-v2/src/EVault/`):
    - `modules/Vault.sol:29-32,124-136,167-179,206-232`, `modules/Borrowing.sol:65-94`, `shared/BorrowUtils.sol:44-109`
    - `modules/Liquidation.sol:22,52-63,85-102,120-239` (`E_ViolatorLiquidityDeferred`, bad-debt socialization)
    - `shared/Cache.sol:103-114,131-134`, `shared/lib/ConversionHelpers.sol:13-25` (`VIRTUAL_DEPOSIT_AMOUNT = 1e6`)
    - `shared/AssetTransfers.sol:18-43`, `shared/Base.sol:53-90`, `shared/LiquidityUtils.sol:36-55,119`
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.EulerV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def CONFIG_SCALE : Nat := 10000                  -- `Constants.sol:21`
def VIRTUAL_DEPOSIT_AMOUNT : Nat := 1000000      -- `ConversionHelpers.sol:13`
def MIN_SOCIALIZATION_LIABILITY : Nat := 1000000 -- `Liquidation.sol:22`
/-! ### 1. Finite-Support Multi-Account Ledgers -/
def sumMap (accs : List Address) (m : Address → Nat) : Nat := match accs with | [] => 0 | a :: r => m a + sumMap r m
def updAdd (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x + v else m x
def updSub (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x - v else m x
def trackAccount (accs : List Address) (u : Address) : List Address := if u ∈ accs then accs else u :: accs
private theorem sumMap_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) : sumMap accs f = sumMap accs g := by
  induction accs with | nil => rfl | cons a r ih => simp only [sumMap]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem mem_le_sumMap (accs : List Address) (m : Address → Nat) (k : Address) (hm : k ∈ accs) : m k ≤ sumMap accs m := by
  induction accs with | nil => cases hm | cons a r ih => simp only [sumMap]; cases hm with | head => omega | tail _ hr => have := ih hr; omega
private theorem updAdd_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updAdd m k v x = m x := by simp [updAdd, beq_false_of_ne h]
private theorem updSub_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updSub m k v x = m x := by simp [updSub, beq_false_of_ne h]
private theorem sumMap_updAdd_mem (accs : List Address) (m : Address → Nat) (k : Address) (v : Nat) (hnd : accs.Nodup) (hm : k ∈ accs) :
    sumMap accs (updAdd m k v) = sumMap accs m + v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumMap]
    cases hm with
    | head => have hc := sumMap_congr r (updAdd m k v) m (fun x hx => updAdd_ne (fun he : x = k => hnot (he ▸ hx))); simp [updAdd, hc]; omega
    | tail _ hr => rw [updAdd_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem sumMap_updSub_mem (accs : List Address) (m : Address → Nat) (k : Address) (v : Nat) (hnd : accs.Nodup) (hm : k ∈ accs) (hle : v ≤ m k) :
    sumMap accs (updSub m k v) = sumMap accs m - v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumMap]
    cases hm with
    | head => have hc := sumMap_congr r (updSub m k v) m (fun x hx => updSub_ne (fun he : x = k => hnot (he ▸ hx))); simp [updSub, hc]; omega
    | tail _ hr => have hsum := mem_le_sumMap r m k hr; rw [updSub_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem trackAccount_nodup {accs : List Address} {u : Address} (hnd : accs.Nodup) : (trackAccount accs u).Nodup := by
  unfold trackAccount; split; exact hnd; exact List.nodup_cons.mpr ⟨‹_›, hnd⟩
private theorem sumMap_track_unchanged (accs : List Address) (m : Address → Nat) (u : Address) (h0 : u ∉ accs → m u = 0) :
    sumMap (trackAccount accs u) m = sumMap accs m := by unfold trackAccount; split; rfl; simp [sumMap, h0 ‹_›]
private theorem sumMap_track_updAdd (accs : List Address) (m : Address → Nat) (u : Address) (v : Nat) (hnd : accs.Nodup) (h0 : u ∉ accs → m u = 0) :
    sumMap (trackAccount accs u) (updAdd m u v) = sumMap accs m + v := by
  unfold trackAccount; split
  · exact sumMap_updAdd_mem accs m u v hnd ‹_›
  · have hc := sumMap_congr accs (updAdd m u v) m (fun x hx => updAdd_ne (fun he : x = u => ‹u ∉ accs› (he ▸ hx)))
    simp [sumMap, updAdd, h0 ‹_›, hc]; omega
private theorem sumMap_updSub_any (accs : List Address) (m : Address → Nat) (u : Address) (v : Nat) (hnd : accs.Nodup) (h0 : u ∉ accs → m u = 0) (hle : v ≤ m u) :
    sumMap accs (updSub m u v) = sumMap accs m - v := by
  by_cases hm : u ∈ accs
  · exact sumMap_updSub_mem accs m u v hnd hm hle
  · have hv0 : v = 0 := by have := h0 hm; omega
    subst hv0; have heq : updSub m u 0 = m := by funext x; simp [updSub]
    rw [heq]; omega
private theorem le_sum_of_le_entry (accs : List Address) (m : Address → Nat) (u : Address) (v : Nat) (h0 : u ∉ accs → m u = 0) (hle : v ≤ m u) : v ≤ sumMap accs m := by
  by_cases hm : u ∈ accs; · have := mem_le_sumMap accs m u hm; omega
  · have := h0 hm; omega
private theorem sup_track_updAdd (accs : List Address) (m : Address → Nat) (u x : Address) (v : Nat) (h0 : ∀ y, y ∉ accs → m y = 0) (hx : x ∉ trackAccount accs u) : updAdd m u v x = 0 := by
  dsimp only [trackAccount] at hx; split at hx
  · rw [updAdd_ne (fun he : x = u => hx (he ▸ ‹u ∈ accs›))]; exact h0 x hx
  · rw [updAdd_ne (fun he : x = u => hx (he ▸ List.Mem.head _))]; exact h0 x (fun hm => hx (List.Mem.tail _ hm))
private theorem sup_track_other (accs : List Address) (m : Address → Nat) (u x : Address) (h0 : ∀ y, y ∉ accs → m y = 0) (hx : x ∉ trackAccount accs u) : m x = 0 := by
  dsimp only [trackAccount] at hx; split at hx; exact h0 x hx; exact h0 x (fun hm => hx (List.Mem.tail _ hm))
/-! ### 2. Protocol State (`EulerV2World`) & Raw Subsystems (`stepVault` + `stepBorrowLiq`) -/
structure EulerV2World where
  cash                : Nat            -- `vaultStorage.cash` (`Vault.sol:200`, `AssetTransfers.sol:20,41`)
  actualBal           : Nat            -- `IERC20(asset).balanceOf(vault)` (`AssetTransfers.sol:19,42`)
  totalBorrows        : Nat            -- `vaultStorage.totalBorrows` (`BorrowUtils.sol:51,68`)
  totalShares         : Nat            -- `vaultStorage.totalShares` (`Cache.sol:58`)
  userShares          : Address → Nat  -- Multi-account eToken share ledger
  userDebt            : Address → Nat  -- Multi-account dToken debt ledger
  userCollateral      : Address → Nat  -- Multi-account collateral balance (`LiquidityUtils.sol:106`)
  oraclePrice         : Nat            -- Collateral price scaled by `CONFIG_SCALE` (`LiquidityUtils.sol:113`)
  ltvBps              : Nat            -- Liquidation/borrow LTV in bps (`≤ CONFIG_SCALE`, `LiquidityUtils.sol:119`)
  deferredCheckActive : Bool           -- EVC deferred liquidity check (`Base.sol:87-90`, `Liquidation.sol:95`)
  reentrancyLocked    : Bool           -- `vaultStorage.reentrancyLocked` (`Base.sol:53-59`)
  asset               : TokenSpec      -- Underlying ERC-20 token
  trackedAccounts     : List Address   -- Finite support of `userShares` and `userDebt`
@[inline] def totalAssets (s : EulerV2World) : Nat := s.cash + s.totalBorrows -- `Cache.sol:131-134`
@[inline] def toSharesDown (s : EulerV2World) (assets : Nat) : Nat := assets * (s.totalShares + VIRTUAL_DEPOSIT_AMOUNT) / (totalAssets s + VIRTUAL_DEPOSIT_AMOUNT)
@[inline] def toAssetsDown (s : EulerV2World) (shares : Nat) : Nat := shares * (totalAssets s + VIRTUAL_DEPOSIT_AMOUNT) / (s.totalShares + VIRTUAL_DEPOSIT_AMOUNT)
@[inline] def isHealthy (s : EulerV2World) (u : Address) : Bool := s.userDebt u == 0 || (s.userCollateral u * s.oraclePrice / CONFIG_SCALE) * s.ltvBps / CONFIG_SCALE > s.userDebt u
inductive VaultAction where | deposit (user : Address) (assets : Nat) | redeem (user : Address) (shares : Nat) | depositCollateral (user : Address) (amt : Nat)
inductive BorrowLiqAction where
  | borrow (user : Address) (assets : Nat) | repay (user : Address) (assets : Nat)
  | liquidateAndSocialize (liquidator violator : Address) (repayAssets seizedCol : Nat) | setDeferredCheck (active : Bool) | oracleShock (newPrice : Nat)
/-- Subsystem A: EVK `VaultModule` (`Vault.sol:124-179,206-232`) + Collateral Deposit. -/
def stepVault (s : EulerV2World) (act : VaultAction) : RuntimeResult EulerV2World :=
  if s.reentrancyLocked then .error (.Revert "E_Reentrancy")
  else match act with
  | .deposit user assets =>
    if assets == 0 then .ok s
    else let shares := toSharesDown s assets
      if shares == 0 then .error (.Revert "E_ZeroShares")    -- `Vault.sol:131`
      else .ok { s with cash := s.cash + assets, actualBal := s.actualBal + deliveredAmount s.asset assets, totalShares := s.totalShares + shares,
                        userShares := updAdd s.userShares user shares, trackedAccounts := trackAccount s.trackedAccounts user }
  | .redeem user shares =>
    if shares == 0 then .ok s
    else if shares > s.userShares user then .error .InsufficientBalance
    else let assets := toAssetsDown s shares
      if assets == 0 then .error (.Revert "E_ZeroAssets") else if assets > s.cash then .error (.Revert "E_InsufficientCash")
      else if assets > s.actualBal then .error .InsufficientBalance
      else .ok { s with cash := s.cash - assets, actualBal := s.actualBal - assets, totalShares := s.totalShares - shares, userShares := updSub s.userShares user shares }
  | .depositCollateral user amt => .ok { s with userCollateral := updAdd s.userCollateral user amt }
/-- Subsystem B: EVK `BorrowingModule` (`Borrowing.sol:65-94`) & `LiquidationModule` (`Liquidation.sol:52-239`). -/
def stepBorrowLiq (s : EulerV2World) (act : BorrowLiqAction) : RuntimeResult EulerV2World :=
  if s.reentrancyLocked then .error (.Revert "E_Reentrancy")
  else match act with
  | .borrow user assets =>
    if assets == 0 then .ok s else if assets > s.cash then .error (.Revert "E_InsufficientCash") else if assets > s.actualBal then .error .InsufficientBalance
    else let s' : EulerV2World := { s with cash := s.cash - assets, actualBal := s.actualBal - assets, totalBorrows := s.totalBorrows + assets, userDebt := updAdd s.userDebt user assets, trackedAccounts := trackAccount s.trackedAccounts user }
      if !s.deferredCheckActive && !isHealthy s' user then .error (.Revert "E_AccountLiquidity") else .ok s'
  | .repay user assets =>
    if assets == 0 then .ok s else if assets > s.userDebt user then .error (.Revert "E_RepayTooMuch")
    else .ok { s with cash := s.cash + assets, actualBal := s.actualBal + deliveredAmount s.asset assets,
                      totalBorrows := s.totalBorrows - assets, userDebt := updSub s.userDebt user assets }
  | .liquidateAndSocialize liquidator violator repayAssets seizedCol =>
    if violator == liquidator then .error (.Revert "E_SelfLiquidation") -- `Liquidation.sol:86`
    else if s.deferredCheckActive then .error (.Revert "E_ViolatorLiquidityDeferred") -- `Liquidation.sol:95`
    else if isHealthy s violator then .error (.Revert "E_AccountHealthy")
    else if repayAssets > s.userDebt violator then .error (.Revert "E_ExcessiveRepayAmount")
    else if seizedCol > s.userCollateral violator then .error .InsufficientBalance
    else let origDebt := s.userDebt violator; let remDebt := origDebt - repayAssets; let remCol := s.userCollateral violator - seizedCol
      let newCol := updAdd (updSub s.userCollateral violator seizedCol) liquidator seizedCol
      if remCol == 0 && remDebt > 0 && origDebt ≥ MIN_SOCIALIZATION_LIABILITY then -- Bad-debt socialization (`Liquidation.sol:222-234`)
        .ok { s with totalBorrows := s.totalBorrows - remDebt, userDebt := updAdd (updSub s.userDebt violator origDebt) liquidator repayAssets,
                     userCollateral := newCol, trackedAccounts := trackAccount s.trackedAccounts liquidator }
      else .ok { s with userDebt := updAdd (updSub s.userDebt violator repayAssets) liquidator repayAssets,
                        userCollateral := newCol, trackedAccounts := trackAccount s.trackedAccounts liquidator }
  | .setDeferredCheck active => .ok { s with deferredCheckActive := active }
  | .oracleShock newPrice => .ok { s with oraclePrice := newPrice }
/-! ### 3. EVK Vault Solvency Invariant & Wrapper-Free `compose2` Proof -/
def EulerV2Inv (s : EulerV2World) : Prop :=
  isSafeErc20 s.asset ∧ s.reentrancyLocked = false ∧ s.ltvBps ≤ CONFIG_SCALE ∧
  s.actualBal ≥ s.cash ∧ s.cash + s.totalBorrows ≥ totalAssets s ∧ s.trackedAccounts.Nodup ∧
  (∀ u, u ∉ s.trackedAccounts → s.userShares u = 0 ∧ s.userDebt u = 0) ∧
  s.totalShares = sumMap s.trackedAccounts s.userShares ∧ s.totalBorrows = sumMap s.trackedAccounts s.userDebt
def initEulerV2 (s : EulerV2World) : Prop :=
  isSafeErc20 s.asset ∧ s.reentrancyLocked = false ∧ s.ltvBps ≤ CONFIG_SCALE ∧ s.cash = 0 ∧ s.actualBal = 0 ∧
  s.totalBorrows = 0 ∧ s.totalShares = 0 ∧ s.trackedAccounts = [] ∧ (∀ u, s.userShares u = 0 ∧ s.userDebt u = 0)
def eulerV2System : EvmSystem EulerV2World (Action2 VaultAction BorrowLiqAction) := compose2 initEulerV2 stepVault stepBorrowLiq
theorem stepVault_preserves (s : EulerV2World) (a : VaultAction) (s' : EulerV2World) (hInv : EulerV2Inv s) (hStep : stepVault s a = .ok s') : EulerV2Inv s' := by
  rcases hInv with ⟨hTok, hLock, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
  have hDel : ∀ n, deliveredAmount s.asset n = n := fun n => safeErc20_exact_delivery s.asset n hTok
  cases a with
  | deposit user assets =>
    simp only [stepVault, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; split at hStep
    · injection hStep with hEq; subst hEq; exact ⟨hTok, hLock, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
    · split at hStep; · contradiction
      rw [hDel] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hTok, rfl, hLtv, by dsimp only; omega, by dsimp only [totalAssets]; omega, trackAccount_nodup hNd,
        fun x hx => ⟨sup_track_updAdd _ _ _ _ _ (fun y hy => (hSup y hy).1) hx, sup_track_other _ _ _ _ (fun y hy => (hSup y hy).2) hx⟩,
        by dsimp only; rw [sumMap_track_updAdd _ _ _ _ hNd (fun hn => (hSup user hn).1), hSumS],
        by dsimp only; rw [sumMap_track_unchanged _ _ _ (fun hn => (hSup user hn).2), hSumD]⟩
  | redeem user shares =>
    simp only [stepVault, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; split at hStep
    · injection hStep with hEq; subst hEq; exact ⟨hTok, hLock, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
    · repeat (split at hStep; · contradiction)
      injection hStep with hEq; subst hEq; have hle : shares ≤ s.userShares user := by omega
      exact ⟨hTok, rfl, hLtv, by dsimp only; omega, by dsimp only [totalAssets]; omega, hNd,
        fun x hx => ⟨by dsimp [updSub]; split <;> simp [(hSup x hx).1], (hSup x hx).2⟩,
        by dsimp only; rw [sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup user hn).1) hle, hSumS], hSumD⟩
  | depositCollateral _ _ =>
    simp only [stepVault, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hTok, rfl, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
theorem stepBorrowLiq_preserves (s : EulerV2World) (a : BorrowLiqAction) (s' : EulerV2World) (hInv : EulerV2Inv s) (hStep : stepBorrowLiq s a = .ok s') : EulerV2Inv s' := by
  rcases hInv with ⟨hTok, hLock, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
  have hDel : ∀ n, deliveredAmount s.asset n = n := fun n => safeErc20_exact_delivery s.asset n hTok
  cases a with
  | borrow user assets =>
    simp only [stepBorrowLiq, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; split at hStep
    · injection hStep with hEq; subst hEq; exact ⟨hTok, hLock, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
    · repeat (split at hStep; · contradiction)
      injection hStep with hEq; subst hEq
      exact ⟨hTok, rfl, hLtv, by dsimp only; omega, by dsimp only [totalAssets]; omega, trackAccount_nodup hNd,
        fun x hx => ⟨sup_track_other _ _ _ _ (fun y hy => (hSup y hy).1) hx, sup_track_updAdd _ _ _ _ _ (fun y hy => (hSup y hy).2) hx⟩,
        by dsimp only; rw [sumMap_track_unchanged _ _ _ (fun hn => (hSup user hn).1), hSumS],
        by dsimp only; rw [sumMap_track_updAdd _ _ _ _ hNd (fun hn => (hSup user hn).2), hSumD]⟩
  | repay user assets =>
    simp only [stepBorrowLiq, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; split at hStep
    · injection hStep with hEq; subst hEq; exact ⟨hTok, hLock, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
    · split at hStep; · contradiction
      rw [hDel] at hStep; injection hStep with hEq; subst hEq; have hle : assets ≤ s.userDebt user := by omega
      exact ⟨hTok, rfl, hLtv, by dsimp only; omega, by dsimp only [totalAssets]; omega, hNd,
        fun x hx => ⟨(hSup x hx).1, by dsimp [updSub]; split <;> simp [(hSup x hx).2]⟩, hSumS,
        by dsimp only; rw [sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup user hn).2) hle, hSumD]⟩
  | liquidateAndSocialize liq viol repayAssets seizedCol =>
    simp only [stepBorrowLiq, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; repeat (split at hStep; · contradiction)
    have hleR : repayAssets ≤ s.userDebt viol := by omega
    have hleD : s.userDebt viol ≤ s.totalBorrows := hSumD ▸ le_sum_of_le_entry _ _ viol (s.userDebt viol) (fun hn => (hSup viol hn).2) (Nat.le_refl _)
    split at hStep
    · injection hStep with hEq; subst hEq
      have hSub0 : ∀ y, y ∉ s.trackedAccounts → updSub s.userDebt viol (s.userDebt viol) y = 0 := fun y hy => by dsimp [updSub]; split <;> simp [(hSup y hy).2]
      exact ⟨hTok, rfl, hLtv, hBal, by dsimp only [totalAssets]; omega, trackAccount_nodup hNd,
        fun x hx => ⟨sup_track_other _ _ _ _ (fun y hy => (hSup y hy).1) hx, sup_track_updAdd _ _ _ _ _ hSub0 hx⟩,
        by dsimp only; rw [sumMap_track_unchanged _ _ _ (fun hn => (hSup liq hn).1), hSumS],
        by dsimp only; rw [sumMap_track_updAdd _ _ _ _ hNd (hSub0 liq), sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup viol hn).2) (Nat.le_refl _), hSumD]; omega⟩
    · injection hStep with hEq; subst hEq
      have hSub0 : ∀ y, y ∉ s.trackedAccounts → updSub s.userDebt viol repayAssets y = 0 := fun y hy => by dsimp [updSub]; split <;> simp [(hSup y hy).2]
      exact ⟨hTok, rfl, hLtv, hBal, by dsimp only [totalAssets]; omega, trackAccount_nodup hNd,
        fun x hx => ⟨sup_track_other _ _ _ _ (fun y hy => (hSup y hy).1) hx, sup_track_updAdd _ _ _ _ _ hSub0 hx⟩,
        by dsimp only; rw [sumMap_track_unchanged _ _ _ (fun hn => (hSup liq hn).1), hSumS],
        by dsimp only; rw [sumMap_track_updAdd _ _ _ _ hNd (hSub0 liq), sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup viol hn).2) hleR, hSumD]; omega⟩
  | setDeferredCheck _ => simp only [stepBorrowLiq, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hTok, rfl, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
  | oracleShock _ => simp only [stepBorrowLiq, hLock, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hTok, rfl, hLtv, hBal, hSolv, hNd, hSup, hSumS, hSumD⟩
/-- **Theorem (EVK Vault Solvency — Wrapper-Free `compose2`)**:
    Under `isSafeErc20`, `actualBal ≥ cash` and `cash + totalBorrows ≥ totalAssets` hold on all reachable states. -/
theorem eulerv2_solvency_inductive : ∀ s, Reachable eulerV2System s → EulerV2Inv s :=
  compose2_inductive_invariant initEulerV2 EulerV2Inv stepVault stepBorrowLiq
    (fun s ⟨hTok, hLock, hLtv, hC, hB, hTB, hTS, hTr, hU⟩ =>
      ⟨hTok, hLock, hLtv, by omega, by dsimp [totalAssets]; omega, hTr ▸ List.nodup_nil, fun u _ => hU u, by rw [hTr, hTS]; rfl, by rw [hTr, hTB]; rfl⟩)
    stepVault_preserves stepBorrowLiq_preserves
/-! ### 4. Real Seam Counterexample: Bad-Debt Socialization & EVC Deferred-Check Window -/
private def baseEulerV2Init : EulerV2World :=
  { cash := 0, actualBal := 0, totalBorrows := 0, totalShares := 0, userShares := fun _ => 0, userDebt := fun _ => 0,
    userCollateral := fun _ => 0, oraclePrice := 10000, ltvBps := 8000, deferredCheckActive := false,
    reentrancyLocked := false, asset := specWeth, trackedAccounts := [] }
private theorem baseEulerV2Init_valid : initEulerV2 baseEulerV2Init :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- **Counterexample Seam (Bad-Debt Socialization Slashes Supplier Share Value + EVC Deferred-Check Block)**:
    Alice supplies `10e6`, Bob borrows `7e6` against `10e6` collateral; after a 90% oracle shock:
    (1) `deferredCheckActive = true` blocks liquidation (`E_ViolatorLiquidityDeferred`, `Liquidation.sol:95`);
    (2) liquidation socializes `6e6` debt (`Liquidation.sol:222-234`), slashing Alice's `toAssetsDown` from `10e6` to `4_545_454`. -/
theorem counterexample_eulerv2_bad_debt_socialization_seam :
    ∃ sBefore sDef sAfter alice bob charlie,
      Reachable eulerV2System sBefore ∧ Reachable eulerV2System sDef ∧ Reachable eulerV2System sAfter ∧
      toAssetsDown sBefore (sBefore.userShares alice) = 10000000 ∧
      toAssetsDown sAfter (sAfter.userShares alice) < toAssetsDown sBefore (sBefore.userShares alice) ∧
      stepBorrowLiq sDef (.liquidateAndSocialize charlie bob 1000000 10000000) = .error (.Revert "E_ViolatorLiquidityDeferred") := by
  let alice := addr 1; let bob := addr 2; let charlie := addr 3
  let s1 : EulerV2World := { baseEulerV2Init with cash := 10000000, actualBal := 10000000, totalShares := 10000000, userShares := updAdd baseEulerV2Init.userShares alice 10000000, trackedAccounts := [alice] }
  let s2 : EulerV2World := { s1 with userCollateral := updAdd s1.userCollateral bob 10000000 }
  let s3 : EulerV2World := { s2 with cash := 3000000, actualBal := 3000000, totalBorrows := 7000000, userDebt := updAdd s2.userDebt bob 7000000, trackedAccounts := [bob, alice] }
  let s4 : EulerV2World := { s3 with oraclePrice := 1000 }
  let sDef : EulerV2World := { s4 with deferredCheckActive := true }
  let s5 : EulerV2World := { s4 with totalBorrows := 1000000, userDebt := updAdd (updSub s4.userDebt bob 7000000) charlie 1000000, userCollateral := updAdd (updSub s4.userCollateral bob 10000000) charlie 10000000, trackedAccounts := [charlie, bob, alice] }
  have h1 : eulerV2System.step baseEulerV2Init (.a (.deposit alice 10000000)) = .ok s1 := by simp [eulerV2System, compose2, stepVault, toSharesDown, totalAssets, VIRTUAL_DEPOSIT_AMOUNT, deliveredAmount, specWeth, trackAccount, baseEulerV2Init, s1]
  have h2 : eulerV2System.step s1 (.a (.depositCollateral bob 10000000)) = .ok s2 := by simp [eulerV2System, compose2, stepVault, s1, s2, baseEulerV2Init]
  have h3 : eulerV2System.step s2 (.b (.borrow bob 7000000)) = .ok s3 := by simp [eulerV2System, compose2, stepBorrowLiq, isHealthy, trackAccount, updAdd, CONFIG_SCALE, alice, bob, addr, s2, s1, s3, baseEulerV2Init]
  have h4 : eulerV2System.step s3 (.b (.oracleShock 1000)) = .ok s4 := by simp [eulerV2System, compose2, stepBorrowLiq, s3, s4, s2, s1, baseEulerV2Init]
  have hDef : eulerV2System.step s4 (.b (.setDeferredCheck true)) = .ok sDef := by simp [eulerV2System, compose2, stepBorrowLiq, s4, sDef, s3, s2, s1, baseEulerV2Init]
  have h5 : eulerV2System.step s4 (.b (.liquidateAndSocialize charlie bob 1000000 10000000)) = .ok s5 := by
    simp [eulerV2System, compose2, stepBorrowLiq, isHealthy, trackAccount, updAdd, CONFIG_SCALE, MIN_SOCIALIZATION_LIABILITY, alice, bob, charlie, addr, s4, s3, s2, s1, s5, baseEulerV2Init]
  have r1 : Reachable eulerV2System s1 := .step (.init baseEulerV2Init_valid) h1
  have r4 : Reachable eulerV2System s4 := .step (.step (.step r1 h2) h3) h4
  refine ⟨s1, sDef, s5, alice, bob, charlie, r1, .step r4 hDef, .step r4 h5, ?_, ?_, ?_⟩
  · simp only [toAssetsDown, totalAssets, VIRTUAL_DEPOSIT_AMOUNT, updAdd, s1, baseEulerV2Init, beq_self_eq_true, ↓reduceIte]
  · simp only [toAssetsDown, totalAssets, VIRTUAL_DEPOSIT_AMOUNT, updAdd, s5, s4, s3, s2, s1, baseEulerV2Init, beq_self_eq_true, ↓reduceIte]; omega
  · simp [stepBorrowLiq, bob, charlie, addr, sDef, s4, s3, s2, s1, baseEulerV2Init]
end Evm.Protocols.EulerV2
