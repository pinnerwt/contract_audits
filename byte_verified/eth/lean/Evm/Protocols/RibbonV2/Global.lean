/-
  Evm/Protocols/RibbonV2/Global.lean — Formal Verification of Ribbon V2 Structured Option Vaults
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/ribbon-v2/contracts/`):
    - `libraries/ShareMath.sol` (`L10-75`), `libraries/Vault.sol` (`L10, 24-79`), `libraries/VaultLifecycle.sol` (`L158-231, 515-563`)
    - `vaults/BaseVaults/base/RibbonVault.sol` (`L315-398, 404-536, 568-635, 733-738`)
    - `vaults/BaseVaults/RibbonThetaVault.sol` (`L307-348, 371-471, 543-553`)
  Composes raw `stepUser` + `stepKeeper` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.RibbonV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20
inductive RibbonV2Account where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
def SHARE_SCALE : Nat := 10 ^ 18     -- `10**decimals` (`ShareMath.sol:68`)
def FEE_DENOM : Nat := 100 * 10 ^ 6  -- `100 * Vault.FEE_MULTIPLIER` (`Vault.sol:10`, `VaultLifecycle.sol:551`)
def PLACEHOLDER_UINT : Nat := 1      -- `ShareMath.PLACEHOLDER_UINT` (`ShareMath.sol:10`)
def assetToShares (amt pps : Nat) : Nat := (amt * SHARE_SCALE) / pps                  -- `ShareMath.sol:22`
def sharesToAsset (sh pps : Nat) : Nat := (sh * pps) / SHARE_SCALE                    -- `ShareMath.sol:35`
def calcPricePerShare (sup bal pending : Nat) : Nat := if sup > 0 then (SHARE_SCALE * (bal - pending)) / sup else SHARE_SCALE
def getVaultFees (bal lastLocked pending perfFee mgmtFee : Nat) : Nat × Nat :=        -- `VaultLifecycle.sol:515-563`
  let sp := bal - pending
  if sp > lastLocked then
    let pf := if perfFee > 0 then ((sp - lastLocked) * perfFee) / FEE_DENOM else 0
    (pf, pf + if mgmtFee > 0 then (sp * mgmtFee) / FEE_DENOM else 0)
  else (0, 0)

/-- Global Ribbon V2 round-based option vault state (`RibbonVault.sol:38-68`, `RibbonThetaVault.sol`). -/
structure RibbonV2World where
  round                       : Nat                   -- `vaultState.round` (`Vault.sol:51`)
  idleBalance                 : Nat                   -- `IERC20(asset).balanceOf(address(this))`
  lockedAmount                : Nat                   -- `vaultState.lockedAmount` (`Vault.sol:53`)
  lastLockedAmount            : Nat                   -- `vaultState.lastLockedAmount` (`Vault.sol:56`)
  totalPending                : Nat                   -- `vaultState.totalPending` (`Vault.sol:60`)
  queuedWithdrawShares        : Nat                   -- `vaultState.queuedWithdrawShares` (`Vault.sol:62`)
  currentQueuedWithdrawShares : Nat                   -- `RibbonThetaVault.currentQueuedWithdrawShares` (`L335`)
  lastQueuedWithdrawAmount    : Nat                   -- `RibbonThetaVault.lastQueuedWithdrawAmount` (`L345`)
  totalSupply                 : Nat                   -- `ERC20.totalSupply()`
  vaultHeldShares             : Nat                   -- `balanceOf(address(this))`
  userShares                  : RibbonV2Account → Nat -- `balanceOf(u)`
  pendingRound                : RibbonV2Account → Nat -- `depositReceipts[u].round` (`Vault.sol:67`)
  pendingAmount               : RibbonV2Account → Nat -- `depositReceipts[u].amount` (`Vault.sol:69`)
  unredeemedShares            : RibbonV2Account → Nat -- `depositReceipts[u].unredeemedShares` (`Vault.sol:71`)
  withdrawRound               : RibbonV2Account → Nat -- `withdrawals[u].round` (`Vault.sol:76`)
  withdrawShares              : RibbonV2Account → Nat -- `withdrawals[u].shares` (`Vault.sol:78`)
  roundPps                    : Nat → Nat             -- `roundPricePerShare[r]` (`RibbonVault.sol:43`)
  nextOptionReady             : Bool                  -- `optionState.nextOption != 0 && now >= nextOptionReadyAt`
  cap                         : Nat                   -- `vaultParams.cap` (`Vault.sol:36`)
  minimumSupply               : Nat                   -- `vaultParams.minimumSupply` (`Vault.sol:34`)
  performanceFee              : Nat                   -- `performanceFee` (`RibbonVault.sol:65`)
  managementFee               : Nat                   -- `managementFee` (`RibbonVault.sol:68`)
  asset                       : TokenSpec             -- `vaultParams.asset` (`Vault.sol:30`)
def sumAcc (f : RibbonV2Account → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : RibbonV2Account → Nat) (a : RibbonV2Account) (v : Nat) : RibbonV2Account → Nat := fun x => if x == a then v else f x
def updNat (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun x => if x == k then v else f x
def totalBalance (s : RibbonV2World) : Nat := s.lockedAmount + s.idleBalance
def pendingInRound (s : RibbonV2World) (u : RibbonV2Account) : Nat := if s.pendingRound u == s.round then s.pendingAmount u else 0
def sumPendingInRound (s : RibbonV2World) : Nat := sumAcc (pendingInRound s)
def owedShares (s : RibbonV2World) (u : RibbonV2Account) : Nat :=
  if s.pendingRound u > 0 && s.pendingRound u < s.round then s.unredeemedShares u + assetToShares (s.pendingAmount u) (s.roundPps (s.pendingRound u)) else s.unredeemedShares u
inductive UserAction where
  | depositFor (creditor : RibbonV2Account) (amount : Nat) | withdrawInstantly (caller : RibbonV2Account) (amount : Nat)
  | redeem (caller : RibbonV2Account) (numShares : Nat) | initiateWithdraw (caller : RibbonV2Account) (numShares : Nat)
  | completeWithdraw (caller : RibbonV2Account) | transfer (sender recipient : RibbonV2Account) (amount : Nat) deriving DecidableEq, Repr
inductive KeeperAction where | commitAndClose (returnedCollateral : Nat) | rollToNextOption | setFees (newPerfFee newMgmtFee : Nat) deriving DecidableEq, Repr

/-- Subsystem A: raw user actions (`RibbonVault.sol:315-536`, `RibbonThetaVault.sol:307-348`). -/
def stepUser (s : RibbonV2World) (act : UserAction) : RuntimeResult RibbonV2World :=
  match act with
  | .depositFor creditor amount =>
      if amount == 0 then .error (.Revert "!amount") else if totalBalance s + amount > s.cap then .error (.Revert "Exceed cap")
      else if totalBalance s + amount < s.minimumSupply then .error (.Revert "Insufficient balance")
      else if s.pendingRound creditor > 0 && s.pendingRound creditor < s.round && s.roundPps (s.pendingRound creditor) ≤ PLACEHOLDER_UINT then .error (.Revert "Invalid assetPerShare")
      else let newAmt := if s.pendingRound creditor == s.round then s.pendingAmount creditor + amount else amount
           .ok { s with idleBalance := s.idleBalance + deliveredAmount s.asset amount, totalPending := s.totalPending + amount, pendingRound := updAcc s.pendingRound creditor s.round, pendingAmount := updAcc s.pendingAmount creditor newAmt, unredeemedShares := updAcc s.unredeemedShares creditor (owedShares s creditor) }
  | .withdrawInstantly caller amount =>
      if amount == 0 then .error (.Revert "!amount") else if s.pendingRound caller != s.round then .error (.Revert "Invalid round")
      else if amount > s.pendingAmount caller then .error (.Revert "Exceed amount")
      else if amount > s.totalPending || amount > s.idleBalance then .error .InsufficientBalance
      else .ok { s with idleBalance := s.idleBalance - amount, totalPending := s.totalPending - amount, pendingAmount := updAcc s.pendingAmount caller (s.pendingAmount caller - amount) }
  | .redeem caller numShares =>
      if numShares == 0 then .error (.Revert "!numShares")
      else if s.pendingRound caller > 0 && s.pendingRound caller < s.round && s.roundPps (s.pendingRound caller) ≤ PLACEHOLDER_UINT then .error (.Revert "Invalid assetPerShare")
      else let avail := owedShares s caller
           if numShares > avail then .error (.Revert "Exceeds available") else if numShares > s.vaultHeldShares then .error .InsufficientBalance
           else .ok { s with vaultHeldShares := s.vaultHeldShares - numShares, userShares := updAcc s.userShares caller (s.userShares caller + numShares), pendingAmount := updAcc s.pendingAmount caller (if s.pendingRound caller < s.round then 0 else s.pendingAmount caller), unredeemedShares := updAcc s.unredeemedShares caller (avail - numShares) }
  | .initiateWithdraw caller numShares =>
      if numShares == 0 then .error (.Revert "!numShares") else if numShares > s.userShares caller then .error .InsufficientBalance
      else if s.withdrawRound caller != s.round && s.withdrawShares caller != 0 then .error (.Revert "Existing withdraw")
      else let wSh := if s.withdrawRound caller == s.round then s.withdrawShares caller + numShares else numShares
           .ok { s with vaultHeldShares := s.vaultHeldShares + numShares, currentQueuedWithdrawShares := s.currentQueuedWithdrawShares + numShares, userShares := updAcc s.userShares caller (s.userShares caller - numShares), withdrawRound := updAcc s.withdrawRound caller s.round, withdrawShares := updAcc s.withdrawShares caller wSh }
  | .completeWithdraw caller =>
      let ws := s.withdrawShares caller; let wr := s.withdrawRound caller
      if ws == 0 then .error (.Revert "Not initiated") else if wr ≥ s.round then .error (.Revert "Round not closed")
      else if s.roundPps wr ≤ PLACEHOLDER_UINT then .error (.Revert "Invalid assetPerShare")
      else let wAmt := sharesToAsset ws (s.roundPps wr)
           if wAmt == 0 then .error (.Revert "!withdrawAmount")
           else if ws > s.queuedWithdrawShares || ws > s.vaultHeldShares || wAmt > s.lastQueuedWithdrawAmount || wAmt > s.idleBalance then .error .InsufficientBalance
           else .ok { s with idleBalance := s.idleBalance - wAmt, totalSupply := s.totalSupply - ws, vaultHeldShares := s.vaultHeldShares - ws, queuedWithdrawShares := s.queuedWithdrawShares - ws, lastQueuedWithdrawAmount := s.lastQueuedWithdrawAmount - wAmt, withdrawShares := updAcc s.withdrawShares caller 0 }
  | .transfer sender recipient amount =>
      if amount > s.userShares sender then .error .InsufficientBalance else if sender == recipient then .ok s
      else .ok { s with userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount)) recipient (s.userShares recipient + amount) }

/-- Subsystem B: raw keeper & option lifecycle (`RibbonThetaVault.sol:371-471`, `VaultLifecycle.sol:158-231`). -/
def stepKeeper (s : RibbonV2World) (act : KeeperAction) : RuntimeResult RibbonV2World :=
  match act with
  | .commitAndClose ret => .ok { s with lastLockedAmount := s.lockedAmount, lockedAmount := 0, idleBalance := s.idleBalance + ret, nextOptionReady := true }
  | .rollToNextOption =>
      if !s.nextOptionReady then .error (.Revert "!nextOption") else if s.lockedAmount != 0 then .error (.Revert "Short not closed")
      else if s.lastQueuedWithdrawAmount > s.idleBalance then .error .InsufficientBalance
      else let totalFee := (getVaultFees (s.idleBalance - s.lastQueuedWithdrawAmount) s.lastLockedAmount s.totalPending s.performanceFee s.managementFee).2
           if totalFee + s.lastQueuedWithdrawAmount + s.totalPending > s.idleBalance then .error .InsufficientBalance
           else let curBal := s.idleBalance - totalFee
                let newPps := calcPricePerShare (s.totalSupply - s.queuedWithdrawShares) (curBal - s.lastQueuedWithdrawAmount) s.totalPending
                if newPps ≤ PLACEHOLDER_UINT then .error (.Revert "Invalid assetPerShare")
                else let qAmt := s.lastQueuedWithdrawAmount + sharesToAsset s.currentQueuedWithdrawShares newPps
                     if qAmt > curBal then .error .InsufficientBalance
                     else let mintSh := assetToShares s.totalPending newPps
                          .ok { s with round := s.round + 1, idleBalance := qAmt, lockedAmount := curBal - qAmt, totalPending := 0, queuedWithdrawShares := s.queuedWithdrawShares + s.currentQueuedWithdrawShares, currentQueuedWithdrawShares := 0, lastQueuedWithdrawAmount := qAmt, totalSupply := s.totalSupply + mintSh, vaultHeldShares := s.vaultHeldShares + mintSh, roundPps := updNat s.roundPps s.round newPps, nextOptionReady := false }
  | .setFees newPerf newMgmt => if newPerf ≥ FEE_DENOM || newMgmt ≥ FEE_DENOM then .error (.Revert "Invalid fee") else .ok { s with performanceFee := newPerf, managementFee := newMgmt }
def RibbonV2GlobalInv (s : RibbonV2World) : Prop :=
  s.round ≥ 1 ∧ s.totalSupply = sumAcc s.userShares + s.vaultHeldShares ∧ s.totalPending = sumPendingInRound s ∧
  sumAcc (owedShares s) + s.queuedWithdrawShares + s.currentQueuedWithdrawShares ≤ s.vaultHeldShares ∧
  s.totalPending + s.lastQueuedWithdrawAmount ≤ s.idleBalance ∧
  (∀ u, s.pendingAmount u > 0 → s.pendingRound u ≤ s.round) ∧ s.asset.flags.feeBps = 0 ∧ s.asset.flags.isRebasing = false
private theorem sumAcc_updAcc (f : RibbonV2Account → Nat) (a : RibbonV2Account) (v : Nat) : sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem sumAcc_sub_add (f : RibbonV2Account → Nat) (a b : RibbonV2Account) (amt : Nat) (hle : amt ≤ f a) (hne : a ≠ b) :
    sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α} (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
private theorem div_add_le (a b d : Nat) : a / d + b / d ≤ (a + b) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact (Nat.le_div_iff_mul_le hd).mpr (by have := Nat.div_mul_le_self a d; have := Nat.div_mul_le_self b d; rw [Nat.add_mul]; omega)
private theorem assetToShares_sum3 (a b c p : Nat) : assetToShares a p + assetToShares b p + assetToShares c p ≤ assetToShares (a + b + c) p := by
  unfold assetToShares; have := div_add_le (a * SHARE_SCALE) (b * SHARE_SCALE) p; have := div_add_le (a * SHARE_SCALE + b * SHARE_SCALE) (c * SHARE_SCALE) p; rw [Nat.add_mul, Nat.add_mul]; omega
theorem stepUser_preserves_inv (s : RibbonV2World) (act : UserAction) (s' : RibbonV2World) (hInv : RibbonV2GlobalInv s) (hStep : stepUser s act = .ok s') : RibbonV2GlobalInv s' := by
  rcases hInv with ⟨hRnd, hSup, hPend, hOwed, hIdle, hPRnd, hFee, hReb⟩
  cases act with
  | depositFor creditor amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hDel : deliveredAmount s.asset amount = amount := by simp [deliveredAmount, hFee, hReb]
      simp only [RibbonV2GlobalInv]; refine ⟨hRnd, hSup, ?_, ?_, by omega, ?_, hFee, hReb⟩
      · by_cases hR : s.pendingRound creditor = s.round <;> cases creditor <;> simp [sumPendingInRound, sumAcc, pendingInRound, updAcc, hR] at hPend ⊢ <;> omega
      · cases creditor <;> simp [sumAcc, owedShares, updAcc] at hOwed ⊢ <;> omega
      · intro u hu; by_cases hcu : u = creditor
        · subst hcu; simp [updAcc]
        · have hne : (u == creditor) = false := beq_false_of_ne hcu; simp only [updAcc, hne, Bool.false_eq_true, ↓reduceIte] at hu ⊢; exact hPRnd u hu
  | withdrawInstantly caller amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hEqR, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLeA, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLeB, hStep⟩; injection hStep with hEq; subst hEq
      have hR : s.pendingRound caller = s.round := by simpa using hEqR
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hLeB; simp only [RibbonV2GlobalInv]; refine ⟨hRnd, hSup, ?_, ?_, by omega, ?_, hFee, hReb⟩
      · cases caller <;> simp [sumPendingInRound, sumAcc, pendingInRound, updAcc, hR] at hPend ⊢ <;> omega
      · cases caller <;> simp [sumAcc, owedShares, updAcc, hR] at hOwed ⊢ <;> omega
      · intro u hu; by_cases hcu : u = caller
        · subst hcu; omega
        · have hne : (u == caller) = false := beq_false_of_ne hcu; simp only [updAcc, hne, Bool.false_eq_true, ↓reduceIte] at hu; exact hPRnd u hu
  | redeem caller numShares =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAv, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hVH, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller + numShares)
      simp only [RibbonV2GlobalInv]; refine ⟨hRnd, by omega, ?_, ?_, hIdle, ?_, hFee, hReb⟩
      · by_cases hLt : s.pendingRound caller < s.round
        · have hNe : s.pendingRound caller ≠ s.round := Nat.ne_of_lt hLt; cases caller <;> simp [sumPendingInRound, sumAcc, pendingInRound, updAcc, hNe] at hPend ⊢ <;> omega
        · cases caller <;> simp [sumPendingInRound, sumAcc, pendingInRound, updAcc, hLt] at hPend ⊢ <;> omega
      · by_cases hLt : s.pendingRound caller < s.round <;> cases caller <;> simp [sumAcc, owedShares, updAcc, assetToShares, hLt] at hOwed hAv ⊢ <;> omega
      · intro u hu; by_cases hcu : u = caller
        · subst hcu; simp only [updAcc, beq_self_eq_true, ↓reduceIte] at hu; split at hu <;> first | omega | exact hPRnd u hu
        · have hne : (u == caller) = false := beq_false_of_ne hcu; simp only [updAcc, hne, Bool.false_eq_true, ↓reduceIte] at hu; exact hPRnd u hu
  | initiateWithdraw caller numShares =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userShares caller (s.userShares caller - numShares)
      simp only [RibbonV2GlobalInv]; refine ⟨hRnd, by omega, hPend, ?_, hIdle, hPRnd, hFee, hReb⟩; simp only [sumAcc, owedShares] at hOwed ⊢; omega
  | completeWithdraw caller =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBnd, hStep⟩
      injection hStep with hEq; subst hEq; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
      simp only [RibbonV2GlobalInv]; refine ⟨hRnd, by omega, hPend, ?_, by omega, hPRnd, hFee, hReb⟩; simp only [sumAcc, owedShares] at hOwed ⊢; omega
  | transfer sender recipient amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hRnd, hSup, hPend, hOwed, hIdle, hPRnd, hFee, hReb⟩
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc; simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hS := sumAcc_sub_add s.userShares sender recipient amount (by omega) hEqAcc
        simp only [RibbonV2GlobalInv]; refine ⟨hRnd, by omega, hPend, ?_, hIdle, hPRnd, hFee, hReb⟩; simp only [sumAcc, owedShares] at hOwed ⊢; omega

theorem stepKeeper_preserves_inv (s : RibbonV2World) (act : KeeperAction) (s' : RibbonV2World)
    (hInv : RibbonV2GlobalInv s) (hStep : stepKeeper s act = .ok s') : RibbonV2GlobalInv s' := by
  rcases hInv with ⟨hRnd, hSup, hPend, hOwed, hIdle, hPRnd, hFee, hReb⟩
  cases act with
  | commitAndClose ret => simp only [stepKeeper] at hStep; injection hStep with hEq; subst hEq; simp only [RibbonV2GlobalInv]; exact ⟨hRnd, hSup, hPend, hOwed, by omega, hPRnd, hFee, hReb⟩
  | rollToNextOption =>
      simp only [stepKeeper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      simp only [RibbonV2GlobalInv]; generalize calcPricePerShare (s.totalSupply - s.queuedWithdrawShares)
        (s.idleBalance - (getVaultFees (s.idleBalance - s.lastQueuedWithdrawAmount) s.lastLockedAmount s.totalPending s.performanceFee s.managementFee).2 - s.lastQueuedWithdrawAmount)
        s.totalPending = newPps
      have hZeroPend : ∀ u, (if s.pendingRound u == s.round + 1 then s.pendingAmount u else 0) = 0 := by
        intro u; by_cases h0 : s.pendingAmount u = 0
        · simp [h0]
        · have := hPRnd u (by omega); have hne : (s.pendingRound u == s.round + 1) = false := beq_false_of_ne (by omega); simp [hne]
      have hOwStep : ∀ u, (if s.pendingRound u > 0 && s.pendingRound u < s.round + 1 then
          s.unredeemedShares u + assetToShares (s.pendingAmount u) (updNat s.roundPps s.round newPps (s.pendingRound u))
        else s.unredeemedShares u) = owedShares s u + assetToShares (pendingInRound s u) newPps := by
        intro u; unfold owedShares pendingInRound updNat
        by_cases h0 : s.pendingAmount u = 0
        · by_cases hlt : s.pendingRound u < s.round <;> by_cases heq : s.pendingRound u = s.round <;> simp [h0, assetToShares, hlt, heq] <;> omega
        · have hle := hPRnd u (by omega)
          by_cases heq : s.pendingRound u = s.round
          · simp [heq]; omega
          · have hlt : s.pendingRound u < s.round := Nat.lt_of_le_of_ne hle heq
            have hlt1 : s.pendingRound u < s.round + 1 := Nat.lt_succ_of_lt hlt
            have hneB : (s.pendingRound u == s.round) = false := beq_false_of_ne heq
            simp [hlt, hlt1, hneB, assetToShares]
      have hSum3 := assetToShares_sum3 (pendingInRound s .alice) (pendingInRound s .bob) (pendingInRound s .attacker) newPps
      have hM : assetToShares (pendingInRound s .alice + pendingInRound s .bob + pendingInRound s .attacker) newPps = assetToShares s.totalPending newPps := by
        simp only [sumPendingInRound, sumAcc] at hPend; rw [hPend]
      have hOwA := hOwStep .alice; have hOwB := hOwStep .bob; have hOwX := hOwStep .attacker
      have hZ1 := hZeroPend .alice; have hZ2 := hZeroPend .bob; have hZ3 := hZeroPend .attacker
      refine ⟨by omega, by omega, ?_, ?_, by omega, ?_, hFee, hReb⟩
      · simp only [sumPendingInRound, sumAcc, pendingInRound]; omega
      · simp only [sumAcc] at hOwed; simp only [sumAcc, owedShares]; omega
      · intro u hu; have := hPRnd u hu; omega
  | setFees _ _ => simp only [stepKeeper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hRnd, hSup, hPend, hOwed, hIdle, hPRnd, hFee, hReb⟩
def ribbonV2System (init : RibbonV2World → Prop) : EvmSystem RibbonV2World (Action2 UserAction KeeperAction) := compose2 init stepUser stepKeeper
/-- **Theorem 1 (Round-Based Share Conservation & Solvency — Wrapper-Free Inductive Composition)**: -/
theorem ribbon_v2_solvency_inductive (init : RibbonV2World → Prop) (hInit : ∀ s, init s → RibbonV2GlobalInv s) :
    ∀ s, Reachable (ribbonV2System init) s → RibbonV2GlobalInv s :=
  compose2_inductive_invariant init RibbonV2GlobalInv stepUser stepKeeper hInit stepUser_preserves_inv stepKeeper_preserves_inv
def witnessRibbonState : RibbonV2World :=
  { round := 1, idleBalance := 0, lockedAmount := 100 * SHARE_SCALE, lastLockedAmount := 100 * SHARE_SCALE, totalPending := 0,
    queuedWithdrawShares := 0, currentQueuedWithdrawShares := 0, lastQueuedWithdrawAmount := 0, totalSupply := 100 * SHARE_SCALE,
    vaultHeldShares := 0, userShares := fun u => if u == .alice then 100 * SHARE_SCALE else 0, pendingRound := fun _ => 0,
    pendingAmount := fun _ => 0, unredeemedShares := fun _ => 0, withdrawRound := fun _ => 0, withdrawShares := fun _ => 0,
    roundPps := fun _ => 0, nextOptionReady := false, cap := 1000 * SHARE_SCALE, minimumSupply := 10 ^ 10,
    performanceFee := 10 * 10 ^ 6, managementFee := 2 * 10 ^ 6, asset := Evm.Protocols.TokenRisk.specWeth }
def witnessInit : RibbonV2World := { witnessRibbonState with vaultHeldShares := 50 * SHARE_SCALE, currentQueuedWithdrawShares := 50 * SHARE_SCALE, userShares := updAcc witnessRibbonState.userShares .alice (50 * SHARE_SCALE), withdrawRound := updAcc witnessRibbonState.withdrawRound .alice 1, withdrawShares := updAcc witnessRibbonState.withdrawShares .alice (50 * SHARE_SCALE) }
def witnessClosed : RibbonV2World := { witnessInit with lockedAmount := 0, idleBalance := 60 * SHARE_SCALE, nextOptionReady := true }
def witnessRolled : RibbonV2World := { witnessClosed with round := 2, idleBalance := 30 * SHARE_SCALE, lockedAmount := 30 * SHARE_SCALE, queuedWithdrawShares := 50 * SHARE_SCALE, currentQueuedWithdrawShares := 0, lastQueuedWithdrawAmount := 30 * SHARE_SCALE, roundPps := updNat witnessClosed.roundPps 1 (6 * 10 ^ 17), nextOptionReady := false }
def witnessDone : RibbonV2World := { witnessRolled with idleBalance := 0, totalSupply := 50 * SHARE_SCALE, vaultHeldShares := 0, queuedWithdrawShares := 0, lastQueuedWithdrawAmount := 0, withdrawShares := updAcc witnessRolled.withdrawShares .alice 0 }
/-- **Theorem 2 (Counterexample — Locked-Round Illiquidity, ITM Expiry Drawdown & Zero-Share Rounding)**: -/
theorem counterexample_ribbon_v2_itm_drawdown_illiquidity_and_zero_share_seam :
    ∃ sInit sClosed sRolled sDone,
      RibbonV2GlobalInv witnessRibbonState ∧ stepUser witnessRibbonState (.initiateWithdraw .alice (50 * SHARE_SCALE)) = .ok sInit ∧
      stepUser sInit (.completeWithdraw .alice) = .error (.Revert "Round not closed") ∧
      stepKeeper sInit (.commitAndClose (60 * SHARE_SCALE)) = .ok sClosed ∧ stepKeeper sClosed .rollToNextOption = .ok sRolled ∧
      sRolled.round = 2 ∧ sRolled.roundPps 1 = 6 * 10 ^ 17 ∧ sRolled.roundPps 1 < SHARE_SCALE ∧
      stepUser sRolled (.completeWithdraw .alice) = .ok sDone ∧ sDone.idleBalance = 0 ∧ sDone.totalSupply = 50 * SHARE_SCALE ∧
      assetToShares 1 (2 * SHARE_SCALE) = 0 := by
  refine ⟨witnessInit, witnessClosed, witnessRolled, witnessDone, ?_, ?_, ?_, rfl, ?_, rfl, by decide, by decide, ?_, rfl, rfl, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩; intro u hu; cases u <;> simp [witnessRibbonState] at hu
  · simp [stepUser, witnessRibbonState, witnessInit, SHARE_SCALE]
  · simp [stepUser, witnessInit, witnessRibbonState, updAcc, SHARE_SCALE]
  · simp [stepKeeper, witnessClosed, witnessInit, witnessRibbonState, witnessRolled, getVaultFees, calcPricePerShare, sharesToAsset, assetToShares, PLACEHOLDER_UINT, SHARE_SCALE]
  · simp [stepUser, witnessRolled, witnessClosed, witnessInit, witnessRibbonState, witnessDone, updAcc, updNat, sharesToAsset, PLACEHOLDER_UINT, SHARE_SCALE]
end Evm.Protocols.RibbonV2
