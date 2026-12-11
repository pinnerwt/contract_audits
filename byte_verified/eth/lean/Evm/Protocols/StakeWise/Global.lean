/-
  Evm/Protocols/StakeWise/Global.lean — Formal Verification of StakeWise V3 (EthVault + OsTokenVaultController + osETH)
  Audited sources (`/home/pgi/trading/audits/evm-next45/stakewise/contracts/`):
    - `tokens/OsTokenVaultController.sol` (79-153, 183-189, 231-318), `tokens/OsToken.sol` (15-65), `tokens/OsTokenConfig.sol` (40-91)
    - `vaults/ethereum/EthVault.sol` (26-117), `vaults/modules/VaultEnterExit.sol` (118-192)
    - `vaults/modules/VaultOsToken.sol` (59-90, 147-313), `vaults/modules/VaultState.sol` (78-86, 148-210, 277-313)
    - `libraries/OsTokenUtils.sol` (44-77)
  Composes raw subsystems (`stepVault` + `stepOsToken`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.StakeWise
open Evm.Vm Evm.Runtime

inductive StakeWiseAccount where | alice | bob | liquidator | treasury deriving DecidableEq, Repr, Inhabited
def StakeWiseAccount.toAddr : StakeWiseAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .liquidator => addr 0x110D | .treasury => addr 0x7BEA
def WAD      : Nat := 10 ^ 18  -- `OsTokenVaultController.sol:20`, `OsTokenUtils.sol:16`
def BPS_BASE : Nat := 10000    -- `OsTokenVaultController.sol:21`

/-- Global StakeWise V3 state (`EthVault` + `OsTokenVaultController` + `OsTokenConfig`). -/
structure StakeWiseWorld where
  vaultTotalAssets   : Nat                    -- `VaultState._totalAssets` (`VaultState.sol:24`)
  vaultTotalShares   : Nat                    -- `VaultState._totalShares` (`VaultState.sol:23`)
  queuedVaultShares  : Nat                    -- `VaultState._queuedShares` (`VaultState.sol:26`)
  osTokenTotalShares : Nat                    -- `OsTokenVaultController._totalShares` (`OsTokenVaultController.sol:44`)
  avgRewardPerSecond : Nat                    -- `OsTokenVaultController.avgRewardPerSecond` (`OsTokenVaultController.sol:33`)
  osTokenRate        : Nat                    -- osETH assets-per-share in WAD (`convertToAssets(1e18)`)
  ltvBps             : Nat                    -- `OsTokenConfig.ltvPercent` in bps (e.g. 9000 = 90%)
  liqThresholdBps    : Nat                    -- `OsTokenConfig.liqThresholdPercent` in bps (e.g. 9200 = 92%)
  liqBonusBps        : Nat                    -- `OsTokenConfig.liqBonusPercent` in bps (e.g. 10100 = 101%)
  userVaultShares    : StakeWiseAccount → Nat -- `VaultState._balances` (`VaultState.sol:31`)
  userOsTokenMinted  : StakeWiseAccount → Nat -- `VaultOsToken._positions[user].shares` (`VaultOsToken.sol:34`)
def sumAccounts (f : StakeWiseAccount → Nat) : Nat := f .alice + f .bob + f .liquidator + f .treasury
def updAcc (f : StakeWiseAccount → Nat) (a : StakeWiseAccount) (v : Nat) : StakeWiseAccount → Nat :=
  fun x => if x == a then v else f x
/-! ### Verbatim Vault & osETH Conversion Math -/
def vaultConvertToShares (s : StakeWiseWorld) (assets : Nat) : Nat := -- `VaultState.sol:78-80, 308-313`
  if assets == 0 || s.vaultTotalShares == 0 then assets else (assets * s.vaultTotalShares) / s.vaultTotalAssets
def vaultConvertToSharesCeil (s : StakeWiseWorld) (assets : Nat) : Nat := -- `VaultEnterExit.sol:131`
  if assets == 0 || s.vaultTotalShares == 0 then assets
  else (assets * s.vaultTotalShares + s.vaultTotalAssets - 1) / s.vaultTotalAssets
def vaultConvertToAssets (s : StakeWiseWorld) (shares : Nat) : Nat := -- `VaultState.sol:83-86`
  if s.vaultTotalShares == 0 then shares else (shares * s.vaultTotalAssets) / s.vaultTotalShares
def vaultShareRate (s : StakeWiseWorld) : Nat := vaultConvertToAssets s WAD
def osTokenConvertToAssets (s : StakeWiseWorld) (osShares : Nat) : Nat := (osShares * s.osTokenRate) / WAD
def osTokenConvertToShares (s : StakeWiseWorld) (assets : Nat) : Nat := (assets * WAD) / s.osTokenRate
def maxOsTokenSharesForAssets (s : StakeWiseWorld) (assets : Nat) : Nat :=
  osTokenConvertToShares s ((assets * s.ltvBps) / BPS_BASE)
/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive VaultAction where
  | deposit (caller : StakeWiseAccount) (assets : Nat) | enterExitQueue (caller : StakeWiseAccount) (shares : Nat)
  | harvestReward (profit : Nat) | harvestSlash (penalty : Nat) deriving DecidableEq, Repr
inductive OsTokenAction where
  | mintShares (caller : StakeWiseAccount) (osShares : Nat) | burnShares (caller : StakeWiseAccount) (osShares : Nat)
  | updateState (timeElapsed : Nat) | liquidateOsToken (owner : StakeWiseAccount) (osShares : Nat) deriving DecidableEq, Repr

def stepVault (s : StakeWiseWorld) (act : VaultAction) : RuntimeResult StakeWiseWorld :=
  match act with
  | .deposit caller assets => -- `VaultEnterExit.sol:118-138`
      if assets == 0 then .error (.Revert "InvalidAssets")
      else if s.vaultTotalShares > 0 && s.vaultTotalAssets == 0 then .error (.Revert "DivByZero")
      else let shares := vaultConvertToSharesCeil s assets
        .ok { s with vaultTotalAssets := s.vaultTotalAssets + assets, vaultTotalShares := s.vaultTotalShares + shares
                     userVaultShares := updAcc s.userVaultShares caller (s.userVaultShares caller + shares) }
  | .enterExitQueue caller shares => -- `VaultEnterExit.sol:147-192`, `VaultOsToken.sol:147-155, 288-303`
      if shares == 0 then .error (.Revert "InvalidShares")
      else if shares > s.userVaultShares caller then .error .InsufficientBalance
      else let remShares := s.userVaultShares caller - shares
        if s.userOsTokenMinted caller > 0 &&
           maxOsTokenSharesForAssets s (vaultConvertToAssets s remShares) < s.userOsTokenMinted caller then
          .error (.Revert "LowLtv")
        else .ok { s with queuedVaultShares := s.queuedVaultShares + shares
                          userVaultShares := updAcc s.userVaultShares caller remShares }
  | .harvestReward profit => .ok { s with vaultTotalAssets := s.vaultTotalAssets + profit } -- `VaultState.sol:182-186`
  | .harvestSlash penalty => -- `VaultState.sol:154-179`
      if penalty == 0 then .ok s
      else if s.vaultTotalShares > 0 && penalty ≥ s.vaultTotalAssets then .error (.Revert "TotalSlash")
      else if penalty > s.vaultTotalAssets then .error (.Revert "Underflow")
      else .ok { s with vaultTotalAssets := s.vaultTotalAssets - penalty }

def stepOsToken (s : StakeWiseWorld) (act : OsTokenAction) : RuntimeResult StakeWiseWorld :=
  match act with
  | .mintShares caller osShares => -- `VaultOsToken.sol:165-209`, `OsTokenVaultController.sol:103-129`
      if osShares == 0 then .error (.Revert "InvalidShares")
      else let newPos := s.userOsTokenMinted caller + osShares
        if maxOsTokenSharesForAssets s (vaultConvertToAssets s (s.userVaultShares caller)) < newPos then
          .error (.Revert "LowLtv")
        else .ok { s with osTokenTotalShares := s.osTokenTotalShares + osShares
                          userOsTokenMinted := updAcc s.userOsTokenMinted caller newPos }
  | .burnShares caller osShares => -- `VaultOsToken.sol:69-84`, `OsTokenVaultController.sol:132-153`
      if osShares == 0 then .error (.Revert "InvalidShares")
      else if osShares > s.userOsTokenMinted caller then .error (.Revert "InvalidPosition")
      else .ok { s with osTokenTotalShares := s.osTokenTotalShares - osShares
                        userOsTokenMinted := updAcc s.userOsTokenMinted caller (s.userOsTokenMinted caller - osShares) }
  | .updateState timeElapsed => -- `OsTokenVaultController.sol:231-280, 309-318`
      .ok { s with osTokenRate := s.osTokenRate + (s.avgRewardPerSecond * s.osTokenRate * timeElapsed) / (WAD * WAD) }
  | .liquidateOsToken owner osShares => -- `VaultOsToken.sol:87-90, 220-265`, `OsTokenUtils.sol:44-77`
      if osShares == 0 then .error (.Revert "InvalidShares")
      else if osShares > s.userOsTokenMinted owner then .error (.Revert "InvalidPosition")
      else let depositedAssets := vaultConvertToAssets s (s.userVaultShares owner)
        let mintedAssets := osTokenConvertToAssets s (s.userOsTokenMinted owner)
        if depositedAssets * s.liqThresholdBps ≥ mintedAssets * BPS_BASE then .error (.Revert "InvalidHealthFactor")
        else let receivedAssets := (osTokenConvertToAssets s osShares * s.liqBonusBps) / BPS_BASE
          if receivedAssets > depositedAssets then .error (.Revert "InvalidReceivedAssets")
          else let burnedShares := vaultConvertToShares s receivedAssets
            .ok { s with
              vaultTotalAssets := s.vaultTotalAssets - receivedAssets, vaultTotalShares := s.vaultTotalShares - burnedShares
              osTokenTotalShares := s.osTokenTotalShares - osShares
              userVaultShares := updAcc s.userVaultShares owner (s.userVaultShares owner - burnedShares)
              userOsTokenMinted := updAcc s.userOsTokenMinted owner (s.userOsTokenMinted owner - osShares) }

/-! ### Global Invariant & Wrapper-Free Composition -/
def StakeWiseGlobalInv (s : StakeWiseWorld) : Prop :=
  s.ltvBps > 0 ∧ s.ltvBps ≤ s.liqThresholdBps ∧ s.liqThresholdBps < BPS_BASE ∧
  s.liqBonusBps ≥ BPS_BASE ∧ s.osTokenRate > 0 ∧
  sumAccounts s.userVaultShares + s.queuedVaultShares = s.vaultTotalShares ∧
  sumAccounts s.userOsTokenMinted = s.osTokenTotalShares ∧ (s.vaultTotalShares > 0 → s.vaultTotalAssets > 0)

def stakeWiseSystem (init : StakeWiseWorld → Prop) :
    EvmSystem StakeWiseWorld (Action2 VaultAction OsTokenAction) := compose2 init stepVault stepOsToken

private theorem sum_upd_add (f : StakeWiseAccount → Nat) (a : StakeWiseAccount) (d : Nat) :
    sumAccounts (updAcc f a (f a + d)) = sumAccounts f + d := by cases a <;> simp [sumAccounts, updAcc] <;> omega
private theorem sum_upd_sub (f : StakeWiseAccount → Nat) (a : StakeWiseAccount) (d : Nat) (h : d ≤ f a) :
    sumAccounts (updAcc f a (f a - d)) + d = sumAccounts f := by cases a <;> simp [sumAccounts, updAcc] <;> omega
private theorem bal_le_sum (f : StakeWiseAccount → Nat) (a : StakeWiseAccount) :
    f a ≤ sumAccounts f := by cases a <;> simp [sumAccounts] <;> omega

private theorem liq_vault_bounds (s : StakeWiseWorld) (owner : StakeWiseAccount) (r : Nat)
    (huLeS : s.userVaultShares owner ≤ s.vaultTotalShares) (hPos : s.vaultTotalShares > 0 → s.vaultTotalAssets > 0)
    (hR : r ≤ vaultConvertToAssets s (s.userVaultShares owner)) :
    vaultConvertToShares s r ≤ s.userVaultShares owner ∧
    (s.vaultTotalShares - vaultConvertToShares s r > 0 → s.vaultTotalAssets - r > 0) := by
  by_cases hS0 : s.vaultTotalShares = 0
  · have hu0 : s.userVaultShares owner = 0 := by omega
    have hr0 : r = 0 := by simp [vaultConvertToAssets, hS0, hu0] at hR; omega
    simp [vaultConvertToShares, hr0, hS0]
  · have hA : s.vaultTotalAssets > 0 := hPos (by omega)
    by_cases hr0 : r = 0
    · simp [vaultConvertToShares, hr0]; intro _; omega
    · have hRle : r ≤ (s.userVaultShares owner * s.vaultTotalAssets) / s.vaultTotalShares := by
        simpa [vaultConvertToAssets, beq_false_of_ne hS0] using hR
      rw [show vaultConvertToShares s r = (r * s.vaultTotalShares) / s.vaultTotalAssets by
        simp [vaultConvertToShares, beq_false_of_ne hr0, beq_false_of_ne hS0]]
      have h1 := Nat.mul_le_mul_right s.vaultTotalShares hRle
      have h2 : ((s.userVaultShares owner * s.vaultTotalAssets) / s.vaultTotalShares) * s.vaultTotalShares ≤
          s.userVaultShares owner * s.vaultTotalAssets := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
      have h4 := Nat.div_le_div_right (c := s.vaultTotalAssets) (Nat.le_trans h1 h2)
      rw [Nat.mul_div_cancel _ hA] at h4; refine ⟨h4, fun hRem => ?_⟩
      have hleA : r ≤ s.vaultTotalAssets := by
        have h5 := Nat.div_le_div_right (c := s.vaultTotalShares) (Nat.mul_le_mul_right s.vaultTotalAssets huLeS)
        rw [Nat.mul_div_cancel_left _ (by omega : s.vaultTotalShares > 0)] at h5; omega
      by_cases hEq : r = s.vaultTotalAssets
      · subst hEq; rw [Nat.mul_div_cancel_left _ hA] at hRem; omega
      · omega

theorem stepVault_preserves_inv (s : StakeWiseWorld) (act : VaultAction) (s' : StakeWiseWorld)
    (hInv : StakeWiseGlobalInv s) (hStep : stepVault s act = .ok s') : StakeWiseGlobalInv s' := by
  rcases hInv with ⟨hLtv, hThr, hThrLt, hBon, hRate, hVSum, hOSum, hPos⟩
  cases act with
  | deposit caller assets =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userVaultShares caller (vaultConvertToSharesCeil s assets)
      have hAPos : assets > 0 := by cases assets with | zero => simp at hNz | succ _ => omega
      simp only [StakeWiseGlobalInv]; exact ⟨hLtv, hThr, hThrLt, hBon, hRate, by omega, hOSum, fun _ => by omega⟩
  | enterExitQueue caller shares =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hSub := sum_upd_sub s.userVaultShares caller shares (by omega)
      simp only [StakeWiseGlobalInv]; exact ⟨hLtv, hThr, hThrLt, hBon, hRate, by omega, hOSum, hPos⟩
  | harvestReward profit =>
      simp only [stepVault] at hStep; injection hStep with hEq; subst hEq; simp only [StakeWiseGlobalInv]
      exact ⟨hLtv, hThr, hThrLt, hBon, hRate, hVSum, hOSum, fun h => by have := hPos h; omega⟩
  | harvestSlash penalty =>
      simp only [stepVault] at hStep
      by_cases hZ : penalty = 0
      · simp [hZ] at hStep; subst hStep; exact ⟨hLtv, hThr, hThrLt, hBon, hRate, hVSum, hOSum, hPos⟩
      · simp only [beq_false_of_ne hZ] at hStep; rcases ite_err_eq_ok hStep with ⟨hNotTot, hStep⟩
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
        simp only [StakeWiseGlobalInv]; refine ⟨hLtv, hThr, hThrLt, hBon, hRate, hVSum, hOSum, fun hS => ?_⟩
        by_cases hGe : penalty ≥ s.vaultTotalAssets
        · simp [hS, hGe] at hNotTot
        · omega

theorem stepOsToken_preserves_inv (s : StakeWiseWorld) (act : OsTokenAction) (s' : StakeWiseWorld)
    (hInv : StakeWiseGlobalInv s) (hStep : stepOsToken s act = .ok s') : StakeWiseGlobalInv s' := by
  rcases hInv with ⟨hLtv, hThr, hThrLt, hBon, hRate, hVSum, hOSum, hPos⟩
  cases act with
  | mintShares caller osShares =>
      simp only [stepOsToken] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userOsTokenMinted caller osShares
      simp only [StakeWiseGlobalInv]; exact ⟨hLtv, hThr, hThrLt, hBon, hRate, hVSum, by omega, hPos⟩
  | burnShares caller osShares =>
      simp only [stepOsToken] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userOsTokenMinted caller osShares (by omega)
      simp only [StakeWiseGlobalInv]; exact ⟨hLtv, hThr, hThrLt, hBon, hRate, hVSum, by omega, hPos⟩
  | updateState timeElapsed =>
      simp only [stepOsToken] at hStep; injection hStep with hEq; subst hEq; simp only [StakeWiseGlobalInv]
      exact ⟨hLtv, hThr, hThrLt, hBon, Nat.lt_of_lt_of_le hRate (Nat.le_add_right _ _), hVSum, hOSum, hPos⟩
  | liquidateOsToken owner osShares =>
      simp only [stepOsToken] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hOBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRcv, hStep⟩; injection hStep with hEq; subst hEq
      have hOSub := sum_upd_sub s.userOsTokenMinted owner osShares (by omega)
      have huLeS : s.userVaultShares owner ≤ s.vaultTotalShares := by have := bal_le_sum s.userVaultShares owner; omega
      have ⟨hBLeU, hPos'⟩ := liq_vault_bounds s owner
        ((osTokenConvertToAssets s osShares * s.liqBonusBps) / BPS_BASE) huLeS hPos (by omega)
      have hVSub := sum_upd_sub s.userVaultShares owner _ hBLeU
      simp only [StakeWiseGlobalInv]; exact ⟨hLtv, hThr, hThrLt, hBon, hRate, by omega, by omega, hPos'⟩

/-- **Inductive Vault & osETH Share Conservation Theorem**. -/
theorem stakewise_solvency_inductive (init : StakeWiseWorld → Prop) (hInit : ∀ s, init s → StakeWiseGlobalInv s) :
    ∀ s, Reachable (stakeWiseSystem init) s → StakeWiseGlobalInv s :=
  compose2_inductive_invariant init StakeWiseGlobalInv stepVault stepOsToken hInit stepVault_preserves_inv stepOsToken_preserves_inv
/-! ### Machine-Checked Counterexample Theorem (Slashing → LTV Breach → Liquidation Seam) -/
def witnessStakeWiseState : StakeWiseWorld := {
  vaultTotalAssets := 200 * WAD, vaultTotalShares := 200 * WAD, queuedVaultShares := 0
  osTokenTotalShares := 88 * WAD, avgRewardPerSecond := 10 ^ 9, osTokenRate := WAD
  ltvBps := 9000, liqThresholdBps := 9200, liqBonusBps := 10100
  userVaultShares := fun a => if a == .alice || a == .bob then 100 * WAD else 0
  userOsTokenMinted := fun a => if a == .alice then 88 * WAD else 0 }
def witnessSlashedState : StakeWiseWorld := { witnessStakeWiseState with vaultTotalAssets := 180 * WAD }
theorem witnessStakeWiseState_valid : StakeWiseGlobalInv witnessStakeWiseState :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun _ => by decide⟩
/-- **Real Seam / Counterexample Theorem** (`VaultState.sol:154-179`, `VaultOsToken.sol:87-90, 220-265`,
    `OsTokenUtils.sol:58-74`): Validator slashing drops `vaultShareRate` (`0.9e18 < 1.0e18`), breaching
    Alice's 92% liquidation threshold so `liquidateOsToken` seizes her vault shares with a 1% bonus. -/
theorem counterexample_stakewise_slashing_liquidation_seam :
    StakeWiseGlobalInv witnessStakeWiseState ∧
    stepOsToken witnessStakeWiseState (.liquidateOsToken .alice (10 * WAD)) = .error (.Revert "InvalidHealthFactor") ∧
    ∃ s1 s2,
      stepVault witnessStakeWiseState (.harvestSlash (20 * WAD)) = .ok s1 ∧
      StakeWiseGlobalInv s1 ∧ vaultShareRate s1 < vaultShareRate witnessStakeWiseState ∧
      stepOsToken s1 (.liquidateOsToken .alice (10 * WAD)) = .ok s2 ∧ StakeWiseGlobalInv s2 ∧
      s2.userVaultShares .alice < s1.userVaultShares .alice ∧
      s2.userOsTokenMinted .alice < s1.userOsTokenMinted .alice := by
  have hHealthy : stepOsToken witnessStakeWiseState (.liquidateOsToken .alice (10 * WAD)) = .error (.Revert "InvalidHealthFactor") := by
    simp [stepOsToken, witnessStakeWiseState, vaultConvertToAssets, osTokenConvertToAssets, WAD, BPS_BASE]
  have hSlash : stepVault witnessStakeWiseState (.harvestSlash (20 * WAD)) = .ok witnessSlashedState := rfl
  have hInv1 := stepVault_preserves_inv _ _ _ witnessStakeWiseState_valid hSlash
  cases hLiq : stepOsToken witnessSlashedState (.liquidateOsToken .alice (10 * WAD)) with
  | error _ => exfalso; revert hLiq; simp [stepOsToken, witnessSlashedState, witnessStakeWiseState,
      vaultConvertToAssets, osTokenConvertToAssets, WAD, BPS_BASE]
  | ok s2 =>
      have hInv2 := stepOsToken_preserves_inv _ _ _ hInv1 hLiq
      have hDec := hLiq; simp [stepOsToken, witnessSlashedState, witnessStakeWiseState,
            vaultConvertToAssets, osTokenConvertToAssets, vaultConvertToShares, WAD, BPS_BASE] at hDec
      exact ⟨witnessStakeWiseState_valid, hHealthy, witnessSlashedState, s2, hSlash, hInv1, by decide, hLiq, hInv2,
        by rw [← hDec]; simp [updAcc, witnessSlashedState, witnessStakeWiseState, WAD],
        by rw [← hDec]; simp [updAcc, witnessSlashedState, witnessStakeWiseState, WAD]⟩
end Evm.Protocols.StakeWise
