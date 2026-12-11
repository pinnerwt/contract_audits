/-
  Evm/Protocols/FraxEth/Global.lean — Formal Verification of Frax Ether (`frxETHMinter` + `sfrxETH` + `xERC4626`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/frxeth/`):
    - `src/frxETHMinter.sol`: `DEPOSIT_SIZE` (`L38`), `RATIO_PRECISION` (`L39`), `submitAndDeposit` (`L70-82`),
      `_submit`/`submit`/`receive` (`L85-116`), `depositEther` (`L121-160`), `setWithholdRatio` (`L164-168`),
      `moveWithheldETH` (`L171-179`), `togglePauseSubmits` (`L182-186`), `togglePauseDepositEther` (`L189-193`)
    - `src/sfrxETH.sol`: `andSync` (`L42-45`), `deposit`/`mint`/`withdraw`/`redeem` (`L54-79`), `pricePerShare` (`L82-84`)
    - `src/frxETH.sol` + `src/ERC20/ERC20PermitPermissionedMint.sol`: `minter_mint` (`L59-62`), `minter_burn_from` (`L53-56`)
    - `ERC4626/xERC4626.sol` & Solmate `ERC4626.sol`: `syncRewards`, `totalAssets`, `convertToShares` (`L124-128`,
      zero virtual shares/assets), `convertToAssets` (`L130-134`), verified against `test/frxETH_sfrxETH_combo.t.sol:844-960`
  Composes raw `stepUser` + `stepKeeper` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.FraxEth
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20
inductive FraxAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
def DEPOSIT_SIZE : Nat := 32 * 10 ^ 18     -- `frxETHMinter.sol:38`
def RATIO_PRECISION : Nat := 10 ^ 6        -- `frxETHMinter.sol:39`
/-- Global Frax Ether state (`frxETH` + `sfrxETH`/`xERC4626` + `frxETHMinter`). -/
structure FraxEthWorld where
  frxEthSupply        : Nat                -- `frxETH.totalSupply()`
  userFrxEth          : FraxAccount → Nat  -- `frxETH.balanceOf(u)`
  vaultFrxEthBal      : Nat                -- `frxETH.balanceOf(address(sfrxETH))`
  sfrxEthSupply       : Nat                -- `sfrxETH.totalSupply()`
  userShares          : FraxAccount → Nat  -- `sfrxETH.balanceOf(u)`
  storedTotalAssets   : Nat                -- `xERC4626.storedTotalAssets`
  lastRewardAmount    : Nat                -- `xERC4626.lastRewardAmount` (`IsfrxETH.sol:16`)
  lastSync            : Nat                -- `xERC4626.lastSync` (`IsfrxETH.sol:17`)
  rewardsCycleEnd     : Nat                -- `xERC4626.rewardsCycleEnd` (`IsfrxETH.sol:31`)
  rewardsCycleLength  : Nat                -- `xERC4626.rewardsCycleLength` (`IsfrxETH.sol:32`)
  timestamp           : Nat                -- `block.timestamp`
  minterEthBal        : Nat                -- `address(frxETHMinter).balance`
  withholdRatio       : Nat                -- `frxETHMinter.withholdRatio` (`L41`)
  withheldAmt         : Nat                -- `frxETHMinter.currentWithheldETH` (`L42`)
  depositedValidators : Nat                -- cumulative 32-ETH validator deposits
  queuedValidators    : Nat                -- `OperatorRegistry.validators.length` (`OperatorRegistry.sol:36`)
  submitPaused        : Bool               -- `frxETHMinter.submitPaused` (`L49`)
  depositEtherPaused  : Bool               -- `frxETHMinter.depositEtherPaused` (`L50`)
  frxEthToken         : TokenSpec          -- `frxETH` ERC-20 metadata
def sumAcc (f : FraxAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : FraxAccount → Nat) (a : FraxAccount) (v : Nat) : FraxAccount → Nat := fun x => if x == a then v else f x
def totalAssets (s : FraxEthWorld) : Nat :=
  if s.timestamp ≥ s.rewardsCycleEnd then s.storedTotalAssets + s.lastRewardAmount
  else s.storedTotalAssets + (s.lastRewardAmount * (s.timestamp - s.lastSync)) / (s.rewardsCycleEnd - s.lastSync)
def convertToShares (s : FraxEthWorld) (assets : Nat) : Nat := if s.sfrxEthSupply == 0 then assets else (assets * s.sfrxEthSupply) / totalAssets s
def convertToAssets (s : FraxEthWorld) (shares : Nat) : Nat := if s.sfrxEthSupply == 0 then shares else (shares * totalAssets s) / s.sfrxEthSupply
def applySync (s : FraxEthWorld) : FraxEthWorld :=
  let newStored := s.storedTotalAssets + s.lastRewardAmount
  { s with storedTotalAssets := newStored, lastRewardAmount := s.vaultFrxEthBal - newStored,
           lastSync := s.timestamp, rewardsCycleEnd := ((s.timestamp / s.rewardsCycleLength) + 1) * s.rewardsCycleLength }
def maybeSync (s : FraxEthWorld) : FraxEthWorld := if s.timestamp ≥ s.rewardsCycleEnd then applySync s else s
inductive UserAction where
  | submit (caller : FraxAccount) (ethAmt : Nat) | submitAndDeposit (caller : FraxAccount) (ethAmt : Nat)
  | deposit (caller : FraxAccount) (assets : Nat) | redeem (caller : FraxAccount) (shares : Nat)
  | donateFrxEth (caller : FraxAccount) (amount : Nat) | syncRewards
  deriving DecidableEq, Repr
inductive KeeperAction where
  | advanceTime (dt : Nat) | mintStakingRewards (rewardAmt : Nat) | depositEther (maxDeposits : Nat)
  | setWithholdRatio (newRatio : Nat) | moveWithheldETH (amount : Nat) | togglePauseSubmits | togglePauseDepositEther
  deriving DecidableEq, Repr
/-- Subsystem A: raw user actions (`frxETHMinter.sol:70-116`, `sfrxETH.sol:42-79`, `ERC4626.sol:46-116`). -/
def stepUser (s : FraxEthWorld) (act : UserAction) : RuntimeResult FraxEthWorld :=
  match act with
  | .submit caller ethAmt =>
      if s.submitPaused then .error (.Revert "Submit is paused") else if ethAmt == 0 then .error (.Revert "Cannot submit 0")
      else let w := if s.withholdRatio != 0 then (ethAmt * s.withholdRatio) / RATIO_PRECISION else 0
        .ok { s with frxEthSupply := s.frxEthSupply + ethAmt, minterEthBal := s.minterEthBal + ethAmt,
                     userFrxEth := updAcc s.userFrxEth caller (s.userFrxEth caller + ethAmt), withheldAmt := s.withheldAmt + w }
  | .submitAndDeposit caller ethAmt =>
      if s.submitPaused then .error (.Revert "Submit is paused") else if ethAmt == 0 then .error (.Revert "Cannot submit 0")
      else let s1 := maybeSync s; let shares := convertToShares s1 ethAmt
        if shares == 0 then .error (.Revert "ZERO_SHARES")
        else let w := if s1.withholdRatio != 0 then (ethAmt * s1.withholdRatio) / RATIO_PRECISION else 0
          .ok { s1 with frxEthSupply := s1.frxEthSupply + ethAmt, vaultFrxEthBal := s1.vaultFrxEthBal + deliveredAmount s1.frxEthToken ethAmt,
                        storedTotalAssets := s1.storedTotalAssets + ethAmt, sfrxEthSupply := s1.sfrxEthSupply + shares,
                        userShares := updAcc s1.userShares caller (s1.userShares caller + shares),
                        minterEthBal := s1.minterEthBal + ethAmt, withheldAmt := s1.withheldAmt + w }
  | .deposit caller assets =>
      let s1 := maybeSync s; let shares := convertToShares s1 assets
      if shares == 0 then .error (.Revert "ZERO_SHARES") else if assets > s1.userFrxEth caller then .error .InsufficientBalance
      else .ok { s1 with userFrxEth := updAcc s1.userFrxEth caller (s1.userFrxEth caller - assets),
                         vaultFrxEthBal := s1.vaultFrxEthBal + deliveredAmount s1.frxEthToken assets,
                         storedTotalAssets := s1.storedTotalAssets + assets, sfrxEthSupply := s1.sfrxEthSupply + shares,
                         userShares := updAcc s1.userShares caller (s1.userShares caller + shares) }
  | .redeem caller shares =>
      let s1 := maybeSync s; let assets := convertToAssets s1 shares
      if assets == 0 then .error (.Revert "ZERO_ASSETS") else if shares > s1.userShares caller then .error .InsufficientBalance
      else if assets > s1.storedTotalAssets || assets > s1.vaultFrxEthBal then .error .InsufficientBalance
      else .ok { s1 with userShares := updAcc s1.userShares caller (s1.userShares caller - shares),
                         sfrxEthSupply := s1.sfrxEthSupply - shares, storedTotalAssets := s1.storedTotalAssets - assets,
                         vaultFrxEthBal := s1.vaultFrxEthBal - assets,
                         userFrxEth := updAcc s1.userFrxEth caller (s1.userFrxEth caller + assets) }
  | .donateFrxEth caller amount =>
      if amount > s.userFrxEth caller then .error .InsufficientBalance
      else .ok { s with userFrxEth := updAcc s.userFrxEth caller (s.userFrxEth caller - amount),
                        vaultFrxEthBal := s.vaultFrxEthBal + deliveredAmount s.frxEthToken amount }
  | .syncRewards => if s.timestamp < s.rewardsCycleEnd then .error (.Revert "SYNC_NOT_READY") else .ok (applySync s)
/-- Subsystem B: raw keeper / multisig / validator-queue actions (`frxETHMinter.sol:121-193`, `frxETH.sol`). -/
def stepKeeper (s : FraxEthWorld) (act : KeeperAction) : RuntimeResult FraxEthWorld :=
  match act with
  | .advanceTime dt => .ok { s with timestamp := s.timestamp + dt }
  | .mintStakingRewards r => .ok { s with frxEthSupply := s.frxEthSupply + r, vaultFrxEthBal := s.vaultFrxEthBal + r }
  | .depositEther maxDep =>
      if s.depositEtherPaused then .error (.Revert "Depositing ETH is paused")
      else let numDep := (s.minterEthBal - s.withheldAmt) / DEPOSIT_SIZE
        if numDep == 0 then .error (.Revert "Not enough ETH in contract")
        else let loops := if maxDep == 0 then numDep else min numDep maxDep
          if loops > s.queuedValidators then .error (.Revert "No validators available")
          else .ok { s with minterEthBal := s.minterEthBal - loops * DEPOSIT_SIZE,
                            depositedValidators := s.depositedValidators + loops, queuedValidators := s.queuedValidators - loops }
  | .setWithholdRatio newRatio =>
      if newRatio > RATIO_PRECISION then .error (.Revert "Ratio cannot surpass 100%") else .ok { s with withholdRatio := newRatio }
  | .moveWithheldETH amt =>
      if amt > s.withheldAmt then .error (.Revert "Not enough withheld ETH in contract")
      else .ok { s with withheldAmt := s.withheldAmt - amt, minterEthBal := s.minterEthBal - amt }
  | .togglePauseSubmits => .ok { s with submitPaused := !s.submitPaused }
  | .togglePauseDepositEther => .ok { s with depositEtherPaused := !s.depositEtherPaused }
def FraxEthGlobalInv (s : FraxEthWorld) : Prop :=
  s.frxEthSupply = sumAcc s.userFrxEth + s.vaultFrxEthBal ∧ s.sfrxEthSupply = sumAcc s.userShares ∧
  s.storedTotalAssets + s.lastRewardAmount ≤ s.vaultFrxEthBal ∧
  s.rewardsCycleLength > 0 ∧ s.lastSync ≤ s.timestamp ∧ s.lastSync < s.rewardsCycleEnd ∧
  s.withholdRatio ≤ RATIO_PRECISION ∧ s.withheldAmt ≤ s.minterEthBal ∧
  s.frxEthToken.flags.feeBps = 0 ∧ s.frxEthToken.flags.isRebasing = false
/-- **Lemma (`totalAssets ≤ actualFrxEthBal`)**: `xERC4626.totalAssets()` never exceeds actual `frxETH` balance. -/
theorem totalAssets_le_vaultFrxEthBal (s : FraxEthWorld) (hInv : FraxEthGlobalInv s) : totalAssets s ≤ s.vaultFrxEthBal := by
  rcases hInv with ⟨_, _, hBal, _, hSyncLe, hSyncLt, _, _, _, _⟩; unfold totalAssets; split
  · exact hBal
  · have hDenPos : s.rewardsCycleEnd - s.lastSync > 0 := by omega
    have hNumLe : s.lastRewardAmount * (s.timestamp - s.lastSync) ≤ (s.rewardsCycleEnd - s.lastSync) * s.lastRewardAmount := by
      rw [Nat.mul_comm (s.rewardsCycleEnd - s.lastSync)]; exact Nat.mul_le_mul_left _ (by omega)
    have hDivLe := (Nat.div_le_iff_le_mul_add_pred hDenPos).mpr (show s.lastRewardAmount * (s.timestamp - s.lastSync) ≤
      (s.rewardsCycleEnd - s.lastSync) * s.lastRewardAmount + (s.rewardsCycleEnd - s.lastSync - 1) by omega)
    omega
private theorem sumAcc_updAcc (f : FraxAccount → Nat) (a : FraxAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
private theorem applySync_preserves_inv (s : FraxEthWorld) (hInv : FraxEthGlobalInv s) : FraxEthGlobalInv (applySync s) := by
  rcases hInv with ⟨hFrx, hSfrx, hBal, hLen, _, _, hWR, hW, hFee, hReb⟩
  have hMod : s.timestamp % s.rewardsCycleLength < s.rewardsCycleLength := Nat.mod_lt _ hLen
  have hDivMod := Nat.div_add_mod s.timestamp s.rewardsCycleLength
  have hEnd : s.timestamp < (s.timestamp / s.rewardsCycleLength + 1) * s.rewardsCycleLength := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s.timestamp / s.rewardsCycleLength)]; omega
  simp only [FraxEthGlobalInv, applySync]; exact ⟨hFrx, hSfrx, by omega, hLen, Nat.le_refl _, hEnd, hWR, hW, hFee, hReb⟩
private theorem maybeSync_preserves_inv (s : FraxEthWorld) (hInv : FraxEthGlobalInv s) : FraxEthGlobalInv (maybeSync s) := by
  unfold maybeSync; split <;> first | exact applySync_preserves_inv s hInv | exact hInv
private theorem withheld_le_amt (amt ratio : Nat) (h : ratio ≤ RATIO_PRECISION) : (amt * ratio) / RATIO_PRECISION ≤ amt := by
  have hPos : RATIO_PRECISION > 0 := by decide
  have hMul : amt * ratio ≤ RATIO_PRECISION * amt := by rw [Nat.mul_comm RATIO_PRECISION]; exact Nat.mul_le_mul_left amt h
  exact (Nat.div_le_iff_le_mul_add_pred hPos).mpr (by omega)
theorem stepUser_preserves_inv (s : FraxEthWorld) (act : UserAction) (s' : FraxEthWorld)
    (hInv : FraxEthGlobalInv s) (hStep : stepUser s act = .ok s') : FraxEthGlobalInv s' := by
  cases act with
  | submit caller ethAmt =>
      rcases hInv with ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hU := sumAcc_updAcc s.userFrxEth caller (s.userFrxEth caller + ethAmt)
      have hWL : (if s.withholdRatio != 0 then (ethAmt * s.withholdRatio) / RATIO_PRECISION else 0) ≤ ethAmt := by
        split <;> first | exact withheld_le_amt ethAmt s.withholdRatio hWR | omega
      simp only [FraxEthGlobalInv]; exact ⟨by omega, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, by omega, hFee, hReb⟩
  | submitAndDeposit caller ethAmt =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      rcases maybeSync_preserves_inv s hInv with ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
      have hDel : deliveredAmount (maybeSync s).frxEthToken ethAmt = ethAmt := by simp [deliveredAmount, hFee, hReb]
      have hU := sumAcc_updAcc (maybeSync s).userShares caller ((maybeSync s).userShares caller + convertToShares (maybeSync s) ethAmt)
      have hWL : (if (maybeSync s).withholdRatio != 0 then (ethAmt * (maybeSync s).withholdRatio) / RATIO_PRECISION else 0) ≤ ethAmt := by
        split <;> first | exact withheld_le_amt ethAmt (maybeSync s).withholdRatio hWR | omega
      simp only [FraxEthGlobalInv, hDel]; exact ⟨by omega, by omega, by omega, hLen, hSyncLe, hSyncLt, hWR, by omega, hFee, hReb⟩
  | deposit caller assets =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBalU, hStep⟩
      injection hStep with hEq; subst hEq
      rcases maybeSync_preserves_inv s hInv with ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
      have hDel : deliveredAmount (maybeSync s).frxEthToken assets = assets := by simp [deliveredAmount, hFee, hReb]
      have hUF := sumAcc_updAcc (maybeSync s).userFrxEth caller ((maybeSync s).userFrxEth caller - assets)
      have hUS := sumAcc_updAcc (maybeSync s).userShares caller ((maybeSync s).userShares caller + convertToShares (maybeSync s) assets)
      simp only [FraxEthGlobalInv, hDel]; exact ⟨by omega, by omega, by omega, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
  | redeem caller shares =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hShU, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBnd, hStep⟩; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
      injection hStep with hEq; subst hEq
      rcases maybeSync_preserves_inv s hInv with ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
      have hUF := sumAcc_updAcc (maybeSync s).userFrxEth caller ((maybeSync s).userFrxEth caller + convertToAssets (maybeSync s) shares)
      have hUS := sumAcc_updAcc (maybeSync s).userShares caller ((maybeSync s).userShares caller - shares)
      simp only [FraxEthGlobalInv]; exact ⟨by omega, by omega, by omega, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
  | donateFrxEth caller amount =>
      rcases hInv with ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBalU, hStep⟩; injection hStep with hEq; subst hEq
      have hDel : deliveredAmount s.frxEthToken amount = amount := by simp [deliveredAmount, hFee, hReb]
      have hUF := sumAcc_updAcc s.userFrxEth caller (s.userFrxEth caller - amount)
      simp only [FraxEthGlobalInv, hDel]; exact ⟨by omega, hSfrx, by omega, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
  | syncRewards =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact applySync_preserves_inv s hInv

theorem stepKeeper_preserves_inv (s : FraxEthWorld) (act : KeeperAction) (s' : FraxEthWorld)
    (hInv : FraxEthGlobalInv s) (hStep : stepKeeper s act = .ok s') : FraxEthGlobalInv s' := by
  rcases hInv with ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
  cases act with
  | advanceTime dt => simp only [stepKeeper] at hStep; injection hStep with hEq; subst hEq; simp only [FraxEthGlobalInv]; exact ⟨hFrx, hSfrx, hBal, hLen, by omega, hSyncLt, hWR, hW, hFee, hReb⟩
  | mintStakingRewards r => simp only [stepKeeper] at hStep; injection hStep with hEq; subst hEq; simp only [FraxEthGlobalInv]; exact ⟨by omega, hSfrx, by omega, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
  | depositEther maxDep =>
      simp only [stepKeeper] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hLoopsLe : (if maxDep == 0 then (s.minterEthBal - s.withheldAmt) / DEPOSIT_SIZE
                       else min ((s.minterEthBal - s.withheldAmt) / DEPOSIT_SIZE) maxDep) ≤ (s.minterEthBal - s.withheldAmt) / DEPOSIT_SIZE := by
        split <;> first | exact Nat.le_refl _ | exact Nat.min_le_left _ _
      have hMulLe := Nat.le_trans (Nat.mul_le_mul_right DEPOSIT_SIZE hLoopsLe) (Nat.div_mul_le_self (s.minterEthBal - s.withheldAmt) DEPOSIT_SIZE)
      simp only [FraxEthGlobalInv]; exact ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, by omega, hFee, hReb⟩
  | setWithholdRatio newRatio => simp only [stepKeeper] at hStep; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; injection hStep with hEq; subst hEq; simp only [FraxEthGlobalInv]; exact ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, by omega, hW, hFee, hReb⟩
  | moveWithheldETH amt => simp only [stepKeeper] at hStep; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; injection hStep with hEq; subst hEq; simp only [FraxEthGlobalInv]; exact ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, by omega, hFee, hReb⟩
  | togglePauseSubmits => simp only [stepKeeper] at hStep; injection hStep with hEq; subst hEq; exact ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩
  | togglePauseDepositEther => simp only [stepKeeper] at hStep; injection hStep with hEq; subst hEq; exact ⟨hFrx, hSfrx, hBal, hLen, hSyncLe, hSyncLt, hWR, hW, hFee, hReb⟩

def fraxEthSystem (init : FraxEthWorld → Prop) : EvmSystem FraxEthWorld (Action2 UserAction KeeperAction) := compose2 init stepUser stepKeeper
/-- **Theorem 1 (Share Conservation, `totalAssets ≤ actualFrxEthBal` & Withholding Solvency — Inductive)**: -/
theorem frax_eth_solvency_inductive (init : FraxEthWorld → Prop) (hInit : ∀ s, init s → FraxEthGlobalInv s) :
    ∀ s, Reachable (fraxEthSystem init) s → FraxEthGlobalInv s ∧ totalAssets s ≤ s.vaultFrxEthBal := fun s hr =>
  let h := compose2_inductive_invariant init FraxEthGlobalInv stepUser stepKeeper hInit stepUser_preserves_inv stepKeeper_preserves_inv s hr
  ⟨h, totalAssets_le_vaultFrxEthBal s h⟩
def witnessEmptyVault : FraxEthWorld :=
  { frxEthSupply := 3 * 10 ^ 18 + 1, userFrxEth := fun u => match u with | .alice => 10 ^ 18 | .attacker => 2 * 10 ^ 18 + 1 | .bob => 0,
    vaultFrxEthBal := 0, sfrxEthSupply := 0, userShares := fun _ => 0, storedTotalAssets := 0, lastRewardAmount := 0,
    lastSync := 0, rewardsCycleEnd := 1000, rewardsCycleLength := 1000, timestamp := 0, minterEthBal := 0,
    withholdRatio := 0, withheldAmt := 0, depositedValidators := 0, queuedValidators := 4,
    submitPaused := false, depositEtherPaused := false, frxEthToken := Evm.Protocols.TokenRisk.specWeth }
/-- **Theorem 2 (Counterexample — Zero-Virtual-Shares Empty-Vault Donation Rounding & `submitPaused` Halt)**: -/
theorem counterexample_frax_eth_empty_vault_donation_zero_shares_and_pause_seam :
    ∃ s1 s2 s3 s4 s5 sPaused,
      FraxEthGlobalInv witnessEmptyVault ∧ stepUser witnessEmptyVault (.deposit .attacker 1) = .ok s1 ∧
      stepUser s1 (.donateFrxEth .attacker (2 * 10 ^ 18)) = .ok s2 ∧ stepKeeper s2 (.advanceTime 1000) = .ok s3 ∧
      stepUser s3 .syncRewards = .ok s4 ∧ stepKeeper s4 (.advanceTime 1000) = .ok s5 ∧
      s5.sfrxEthSupply = 1 ∧ totalAssets s5 = 2 * 10 ^ 18 + 1 ∧ convertToShares s5 (10 ^ 18) = 0 ∧
      stepUser s5 (.deposit .alice (10 ^ 18)) = .error (.Revert "ZERO_SHARES") ∧
      stepUser s5 (.submitAndDeposit .alice (10 ^ 18)) = .error (.Revert "ZERO_SHARES") ∧
      stepKeeper s5 .togglePauseSubmits = .ok sPaused ∧
      stepUser sPaused (.submit .alice (10 ^ 18)) = .error (.Revert "Submit is paused") := by
  let s1 : FraxEthWorld := { witnessEmptyVault with userFrxEth := updAcc witnessEmptyVault.userFrxEth .attacker (2 * 10 ^ 18), vaultFrxEthBal := 1, storedTotalAssets := 1, sfrxEthSupply := 1, userShares := updAcc witnessEmptyVault.userShares .attacker 1 }
  let s2 : FraxEthWorld := { s1 with userFrxEth := updAcc s1.userFrxEth .attacker 0, vaultFrxEthBal := 2 * 10 ^ 18 + 1 }
  let s3 : FraxEthWorld := { s2 with timestamp := 1000 }
  let s4 : FraxEthWorld := applySync s3
  let s5 : FraxEthWorld := { s4 with timestamp := 2000 }
  let sPaused : FraxEthWorld := { s5 with submitPaused := true }
  refine ⟨s1, s2, s3, s4, s5, sPaused, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl⟩,
    by simp [stepUser, maybeSync, convertToShares, deliveredAmount, witnessEmptyVault, s1, Evm.Protocols.TokenRisk.specWeth],
    by simp [stepUser, deliveredAmount, s1, s2, updAcc, witnessEmptyVault, Evm.Protocols.TokenRisk.specWeth], rfl,
    by simp [stepUser, s3, s4, s2, s1, witnessEmptyVault], rfl, rfl,
    by simp [totalAssets, s5, s4, applySync, s3, s2, s1, witnessEmptyVault],
    by simp [convertToShares, totalAssets, s5, s4, applySync, s3, s2, s1, witnessEmptyVault],
    by simp [stepUser, maybeSync, applySync, convertToShares, totalAssets, s5, s4, s3, s2, s1, witnessEmptyVault],
    by simp [stepUser, maybeSync, applySync, convertToShares, totalAssets, s5, s4, s3, s2, s1, witnessEmptyVault], rfl,
    by simp [stepUser, sPaused]⟩
end Evm.Protocols.FraxEth
