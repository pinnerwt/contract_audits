/-
  Evm/Protocols/Puffer/Global.lean — Formal Verification of Puffer Finance (`PufferVaultV5` / `V2` — `pufETH`)
  Audited Ethereum Mainnet Solidity (`/home/pgi/trading/audits/evm-next85/puffer/mainnet-contracts/`):
    - `src/PufferVaultV5.sol:42-43` (`_BASIS_POINT_SCALE = 1e4`, `_MAX_EXIT_FEE_BASIS_POINTS = 250`)
    - `src/PufferVaultV5.sol:83-101` (`markDeposit` / `revertIfDeposited` via EIP-1153 `tstore`/`tload`)
    - `src/PufferVaultV5.sol:123-186` (`totalAssets`, `depositETH`, `depositStETH`)
    - `src/PufferVaultV5.sol:281-359` (`withdraw`, `redeem`), `437-475` (`transferETH`, `burn`, `setExitFeeBasisPoints`)
    - `src/PufferVaultV5.sol:507-559, 638-662` (`maxWithdraw`, `maxRedeem`, `previewRedeem`, `_feeOnRaw`, `_assetsWithFee`)
    - `src/PufferVaultStorage.sol:30-35` & `docs/PufferVaultV2.md:44-47, 267-280, 312-374` (`dailyAssetsWithdrawalLimit`)
  Composes raw `stepUser` + `stepValidatorAdmin` via `Evm.Runtime.compose2_inductive_invariant` (zero wrappers).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Puffer
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive PufferAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def PufferAccount.toAddr : PufferAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def WAD : Nat := 10 ^ 18          -- 18-decimal precision (`PufferVaultV5.sol:630-632`)
def BPS_SCALE : Nat := 10000      -- `_BASIS_POINT_SCALE = 1e4` (`PufferVaultV5.sol:42`)
def MAX_EXIT_FEE_BPS : Nat := 250 -- `_MAX_EXIT_FEE_BASIS_POINTS = 2_50` = 2.5% (`PufferVaultV5.sol:43`)

/-- Global Puffer Finance (`PufferVaultV2` / `PufferVaultV5`) state. -/
structure PufferWorld where
  totalAssetsEth     : Nat                  -- `PufferVaultV5.sol:123-132` (`totalAssets()`)
  liquidEthBal       : Nat                  -- `PufferVaultV5.sol:510, 528` (`WETH + ETH` vault balance)
  totalPufEthSupply  : Nat                  -- `ERC20Upgradeable._totalSupply` (`pufETH`)
  dailyWithdrawLimit : Nat                  -- `PufferVaultStorage.sol:30`, `PufferVaultV2.md:44`
  dailyWithdrawn     : Nat                  -- `PufferVaultStorage.sol:31`, `PufferVaultV2.md:45`
  exitFeeBps         : Nat                  -- `PufferVaultStorage.sol:34`, `PufferVaultV5.sol:556-559`
  userShares         : PufferAccount → Nat  -- `ERC20Upgradeable._balances` (`pufETH` shares)

def sumUserShares (s : PufferWorld) : Nat :=
  s.userShares .alice + s.userShares .bob + s.userShares .attacker + s.userShares .treasury

def updShares (f : PufferAccount → Nat) (a : PufferAccount) (v : Nat) : PufferAccount → Nat :=
  fun x => if x == a then v else f x

/-- Verbatim `_feeOnRaw(assets, feeBasisPoints)` with `Math.Rounding.Ceil` (`PufferVaultV5.sol:638-640`). -/
def feeOnRaw (assets feeBps : Nat) : Nat :=
  if assets * feeBps == 0 then 0 else (assets * feeBps + BPS_SCALE - 1) / BPS_SCALE

/-- Verbatim `previewDeposit(assets)` share minting (`PufferVaultV5.sol:147, 178`). -/
def previewDeposit (s : PufferWorld) (assets : Nat) : Nat :=
  if s.totalPufEthSupply == 0 || s.totalAssetsEth == 0 then assets
  else (assets * s.totalPufEthSupply) / s.totalAssetsEth

/-- Verbatim `previewWithdraw(assets)` shares burned (`PufferVaultV5.sol:297-301, 540-542, 646-648`). -/
def previewWithdrawShares (s : PufferWorld) (assets : Nat) : Nat :=
  let gross := (assets * BPS_SCALE) / (BPS_SCALE - s.exitFeeBps)
  if s.totalAssetsEth == 0 then gross
  else (gross * s.totalPufEthSupply + s.totalAssetsEth - 1) / s.totalAssetsEth

/-- Verbatim `previewRedeem(shares)` net ETH after `exitFeeBasisPoints` (`PufferVaultV5.sol:341-347, 547-551`). -/
def previewRedeemNet (s : PufferWorld) (shares : Nat) : Nat :=
  let gross := if s.totalPufEthSupply == 0 then shares else (shares * s.totalAssetsEth) / s.totalPufEthSupply
  gross - feeOnRaw gross s.exitFeeBps

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | depositETH     (caller : PufferAccount) (ethAmount : Nat)
  | depositStETH   (caller : PufferAccount) (stEthAssets : Nat)
  | redeem         (caller : PufferAccount) (shares : Nat)
  | withdraw       (caller : PufferAccount) (assets : Nat)
  | transferShares (fromAcc toAcc : PufferAccount) (shares : Nat)
  deriving DecidableEq, Repr

inductive ValidatorAdminAction where
  | transferETHToValidator (ethAmount : Nat)
  | accrueBeaconRewards    (rewardEth : Nat)
  | validatorSlashing      (slashEth : Nat)
  | burnValidatorBond      (fromAcc : PufferAccount) (shares : Nat)
  | setExitFeeBps          (newFeeBps : Nat)
  | setDailyWithdrawLimit  (newLimit : Nat)
  deriving DecidableEq, Repr

def stepUser (s : PufferWorld) (act : UserAction) : RuntimeResult PufferWorld :=
  match act with
  | .depositETH caller ethAmount => -- `PufferVaultV5.sol:141-152`
      if ethAmount == 0 then .error (.Revert "ZeroDeposit")
      else
        let shares := previewDeposit s ethAmount
        .ok { s with totalAssetsEth := s.totalAssetsEth + ethAmount,
                     liquidEthBal := s.liquidEthBal + ethAmount,
                     totalPufEthSupply := s.totalPufEthSupply + shares,
                     userShares := updShares s.userShares caller (s.userShares caller + shares) }
  | .depositStETH caller stEthAssets => -- `PufferVaultV5.sol:162-186`
      if stEthAssets == 0 then .error (.Revert "ZeroDeposit")
      else
        let shares := previewDeposit s stEthAssets
        .ok { s with totalAssetsEth := s.totalAssetsEth + stEthAssets,
                     totalPufEthSupply := s.totalPufEthSupply + shares,
                     userShares := updShares s.userShares caller (s.userShares caller + shares) }
  | .redeem caller shares => -- `PufferVaultV5.sol:326-359` + `PufferVaultV2.md:335-374`
      if shares == 0 then .error (.Revert "ZeroRedeem")
      else if shares > s.userShares caller then .error .InsufficientBalance
      else
        let netAssets := previewRedeemNet s shares
        if s.dailyWithdrawn + netAssets > s.dailyWithdrawLimit then .error (.Revert "DailyWithdrawalLimitExceeded")
        else if netAssets > s.liquidEthBal || netAssets > s.totalAssetsEth then .error (.Revert "ERC4626ExceededMaxRedeem")
        else .ok { s with totalAssetsEth := s.totalAssetsEth - netAssets,
                          liquidEthBal := s.liquidEthBal - netAssets,
                          totalPufEthSupply := s.totalPufEthSupply - shares,
                          dailyWithdrawn := s.dailyWithdrawn + netAssets,
                          userShares := updShares s.userShares caller (s.userShares caller - shares) }
  | .withdraw caller assets => -- `PufferVaultV5.sol:281-313` + `PufferVaultV2.md:312-334`
      if assets == 0 then .error (.Revert "ZeroWithdraw")
      else if s.dailyWithdrawn + assets > s.dailyWithdrawLimit then .error (.Revert "DailyWithdrawalLimitExceeded")
      else if assets > s.liquidEthBal || assets > s.totalAssetsEth then .error (.Revert "ERC4626ExceededMaxWithdraw")
      else if s.exitFeeBps ≥ BPS_SCALE then .error (.Revert "InvalidExitFeeBasisPoints")
      else
        let shares := previewWithdrawShares s assets
        if shares > s.userShares caller then .error .InsufficientBalance
        else .ok { s with totalAssetsEth := s.totalAssetsEth - assets,
                          liquidEthBal := s.liquidEthBal - assets,
                          totalPufEthSupply := s.totalPufEthSupply - shares,
                          dailyWithdrawn := s.dailyWithdrawn + assets,
                          userShares := updShares s.userShares caller (s.userShares caller - shares) }
  | .transferShares fromAcc toAcc shares =>
      if shares > s.userShares fromAcc then .error .InsufficientBalance
      else if fromAcc == toAcc then .ok s
      else
        let afterSub := updShares s.userShares fromAcc (s.userShares fromAcc - shares)
        .ok { s with userShares := updShares afterSub toAcc (afterSub toAcc + shares) }

def stepValidatorAdmin (s : PufferWorld) (act : ValidatorAdminAction) : RuntimeResult PufferWorld :=
  match act with
  | .transferETHToValidator ethAmount => -- `PufferVaultV5.sol:437-455` (`transferETH`)
      if ethAmount > s.liquidEthBal then .error (.Revert "ETHTransferFailed")
      else .ok { s with liquidEthBal := s.liquidEthBal - ethAmount }
  | .accrueBeaconRewards rewardEth => -- `PufferVaultV5.sol:130, 214-249`
      .ok { s with totalAssetsEth := s.totalAssetsEth + rewardEth }
  | .validatorSlashing slashEth => -- Beacon-chain slashing reduces `PUFFER_ORACLE.getLockedEthAmount()`
      if slashEth > s.totalAssetsEth then .error (.Revert "AssetsUnderflow")
      else .ok { s with totalAssetsEth := s.totalAssetsEth - slashEth }
  | .burnValidatorBond fromAcc shares => -- `PufferVaultV5.sol:464-466` (`burn`)
      if shares > s.userShares fromAcc then .error .InsufficientBalance
      else .ok { s with totalPufEthSupply := s.totalPufEthSupply - shares,
                        userShares := updShares s.userShares fromAcc (s.userShares fromAcc - shares) }
  | .setExitFeeBps newFeeBps => -- `PufferVaultV5.sol:473-475, 654-662` (`_setExitFeeBasisPoints`)
      if newFeeBps > MAX_EXIT_FEE_BPS then .error (.Revert "InvalidExitFeeBasisPoints")
      else .ok { s with exitFeeBps := newFeeBps }
  | .setDailyWithdrawLimit newLimit => -- `PufferVaultV2.md:267-280` (`setDailyWithdrawalLimit`)
      .ok { s with dailyWithdrawLimit := newLimit }

def PufferGlobalInv (s : PufferWorld) : Prop := sumUserShares s = s.totalPufEthSupply
def pufferSystem (init : PufferWorld → Prop) :
    EvmSystem PufferWorld (Action2 UserAction ValidatorAdminAction) :=
  compose2 init stepUser stepValidatorAdmin

private theorem sum_upd_add (f : PufferAccount → Nat) (a : PufferAccount) (d : Nat) :
    (updShares f a (f a + d) .alice + updShares f a (f a + d) .bob +
     updShares f a (f a + d) .attacker + updShares f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by
  cases a <;> simp [updShares] <;> omega

private theorem sum_upd_sub (f : PufferAccount → Nat) (a : PufferAccount) (d : Nat) (h : d ≤ f a) :
    (updShares f a (f a - d) .alice + updShares f a (f a - d) .bob +
     updShares f a (f a - d) .attacker + updShares f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by
  cases a <;> simp [updShares] <;> omega

theorem stepUser_preserves_inv (s : PufferWorld) (act : UserAction) (s' : PufferWorld)
    (hInv : PufferGlobalInv s) (hStep : stepUser s act = .ok s') : PufferGlobalInv s' := by
  cases act with
  | depositETH caller ethAmount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userShares caller (previewDeposit s ethAmount)
      simp only [PufferGlobalInv, sumUserShares] at *; omega
  | depositStETH caller stEthAssets =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userShares caller (previewDeposit s stEthAssets)
      simp only [PufferGlobalInv, sumUserShares] at *; omega
  | redeem caller shares =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userShares caller shares (by omega)
      simp only [PufferGlobalInv, sumUserShares] at *; omega
  | withdraw caller assets =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userShares caller (previewWithdrawShares s assets) (by omega)
      simp only [PufferGlobalInv, sumUserShares] at *; omega
  | transferShares fromAcc toAcc shares =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : fromAcc = toAcc
      · simp [hEqAcc] at hStep; subst hStep; exact hInv
      · simp only [beq_false_of_ne hEqAcc] at hStep; injection hStep with hEq; subst hEq
        have hSub := sum_upd_sub s.userShares fromAcc shares (by omega)
        have hAdd := sum_upd_add (updShares s.userShares fromAcc (s.userShares fromAcc - shares)) toAcc shares
        simp only [PufferGlobalInv, sumUserShares] at *; omega

theorem stepValidatorAdmin_preserves_inv (s : PufferWorld) (act : ValidatorAdminAction) (s' : PufferWorld)
    (hInv : PufferGlobalInv s) (hStep : stepValidatorAdmin s act = .ok s') : PufferGlobalInv s' := by
  cases act with
  | transferETHToValidator _ =>
      simp only [stepValidatorAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | accrueBeaconRewards _ => simp only [stepValidatorAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | validatorSlashing _ =>
      simp only [stepValidatorAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | burnValidatorBond fromAcc shares =>
      simp only [stepValidatorAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userShares fromAcc shares (by omega); simp only [PufferGlobalInv, sumUserShares] at *; omega
  | setExitFeeBps _ =>
      simp only [stepValidatorAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | setDailyWithdrawLimit _ => simp only [stepValidatorAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv

/-- **Inductive pufETH Share Conservation Theorem**: `sumUserShares s = s.totalPufEthSupply`
    across all reachable states of the composed raw User + ValidatorAdmin system (zero wrapper guards). -/
theorem puffer_share_conservation_inductive (init : PufferWorld → Prop)
    (hInit : ∀ s, init s → PufferGlobalInv s) :
    ∀ s, Reachable (pufferSystem init) s → PufferGlobalInv s :=
  compose2_inductive_invariant init PufferGlobalInv stepUser stepValidatorAdmin
    hInit stepUser_preserves_inv stepValidatorAdmin_preserves_inv

def witnessPufferState : PufferWorld := {
  totalAssetsEth := 200 * WAD, liquidEthBal := 120 * WAD, totalPufEthSupply := 200 * WAD,
  dailyWithdrawLimit := 50 * WAD, dailyWithdrawn := 0, exitFeeBps := 100,
  userShares := fun a => if a == .alice || a == .bob then 100 * WAD else 0 }
def witnessSlashed : PufferWorld := { witnessPufferState with totalAssetsEth := 160 * WAD }
def witnessFeeMax  : PufferWorld := { witnessSlashed with exitFeeBps := 250 }
theorem witnessPufferState_valid : PufferGlobalInv witnessPufferState := rfl

/-- **Real Seam / Counterexample Theorem** (`PufferVaultV5.sol:43, 80, 326-359, 638-662`, `PufferVaultStorage.sol:30-35`):
    Validator slashing (`40 ETH`) and raising `exitFeeBps` (`100 -> 250` bps) strictly reduce redeemable ETH
    (`99 -> 79.2 -> 78 ETH`), while `dailyWithdrawLimit` (`50 ETH`) blocks Alice's `redeem(100 pufETH)` during a bank-run. -/
theorem counterexample_puffer_daily_limit_and_slashing_seam :
    PufferGlobalInv witnessPufferState ∧
    (∃ sSlashed sFeeMax,
      stepValidatorAdmin witnessPufferState (.validatorSlashing (40 * WAD)) = .ok sSlashed ∧
      PufferGlobalInv sSlashed ∧
      previewRedeemNet sSlashed (100 * WAD) < previewRedeemNet witnessPufferState (100 * WAD) ∧
      stepValidatorAdmin sSlashed (.setExitFeeBps 250) = .ok sFeeMax ∧
      PufferGlobalInv sFeeMax ∧
      previewRedeemNet sFeeMax (100 * WAD) < previewRedeemNet sSlashed (100 * WAD) ∧
      stepUser sFeeMax (.redeem .alice (100 * WAD)) = .error (.Revert "DailyWithdrawalLimitExceeded")) :=
  ⟨witnessPufferState_valid, ⟨witnessSlashed, witnessFeeMax, rfl, rfl, by decide, rfl, rfl, by decide, rfl⟩⟩

end Evm.Protocols.Puffer
