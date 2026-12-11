/-
  Evm/Protocols/NotionalLeveraged/Global.lean — Formal Verification of Notional Leveraged Vaults
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/notional-leveraged/contracts/`):
    - `vaults/common/BaseStrategyVault.sol`: `onlyNotional` (`L46-49`), `onlyNotionalOwner` (`L51-54`),
      `depositFromNotional` (`L162-169`), `redeemFromNotional` (`L171-202`), `deleverageAccount` (`L213-225`).
    - `vaults/common/SingleSidedLPVaultBase.sol`: `FLAG_LOCKED` (`L46`), `isLocked` (`L139-142`),
      `_depositFromNotional` (`L208-245`), `_mintVaultShares` (`L250-274`), `_redeemFromNotional` (`L282-322`),
      `_redeemVaultShares` (`L325-340`), `convertStrategyToUnderlying` (`L347-356`),
      `_calculateLPTokenValue` / `oraclePriceDeviationLimitPercent` (`L371-405`),
      `reinvestReward` (`L418-449`), `emergencyExit` (`L512-528`), `restoreVault` (`L535-550`).
    - `vaults/common/VaultStorage.sol` (`L73-74`), `vaults/balancer/BalancerSpotPrice.sol` (`L14, 23-51`),
      `trading/TradingModule.sol` (`L131-166, 262-287`).
  Composes raw `stepNotional` + `stepVaultOps` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.NotionalLeveraged
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive NlvAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
inductive NlvCaller where | notional | owner | emergencyRole | rewardBot | external deriving DecidableEq, Repr, Inhabited

def INTERNAL_TOKEN_PRECISION : Nat := 10 ^ 8   -- `Constants.sol:10`
def POOL_PRECISION           : Nat := 10 ^ 18  -- `BalancerSpotPrice.sol:14`
def VAULT_PERCENT_BASIS      : Nat := 10_000   -- `Constants.sol:119` (1e4 = 100%)

/-- Global Notional Leveraged Vault (`SingleSidedLPVaultBase` + `TradingModule`) state. -/
structure NotionalLeveragedWorld where
  totalPoolClaim         : Nat                -- `StrategyVaultState.totalPoolClaim` (`SingleSidedLPVaultBase.sol:131`)
  totalVaultSharesGlobal : Nat                -- `StrategyVaultState.totalVaultSharesGlobal` (`L132`)
  userShares             : NlvAccount → Nat   -- Per-account vault shares held via Notional proxy
  vaultUnderlyingHeld    : Nat                -- Withdrawn underlying held during `emergencyExit` (`L521-527`)
  totalPoolSupply        : Nat                -- `_totalPoolSupply()` (`L106-108`)
  maxPoolShare           : Nat                -- `settings.maxPoolShare` (`VaultStorage.sol:73`, `L270`)
  oracleDevLimit         : Nat                -- `settings.oraclePriceDeviationLimitPercent` (`VaultStorage.sol:74`, `L379`)
  oraclePrice            : Nat                -- `_getOraclePairPrice` (`L360-365`, `TradingModule.sol:262-287`)
  spotPrice              : Nat                -- `BalancerSpotPrice.sol:23-51` (`L373`)
  isLocked               : Bool               -- `_hasFlag(state.flags, FLAG_LOCKED)` (`L46, 139-142`)
  underlyingAsset        : TokenSpec          -- `_UNDERLYING_TOKEN` (`BaseStrategyVault.sol:36`)

def sumAcc (f : NlvAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : NlvAccount → Nat) (a : NlvAccount) (v : Nat) : NlvAccount → Nat := fun x => if x == a then v else f x

/-- `_calculateLPTokenValue` oracle deviation check (`SingleSidedLPVaultBase.sol:393-397`). -/
def oraclePriceWithinDeviation (oraclePrice spotPrice devLimit : Nat) : Bool :=
  let lowerLimit := oraclePrice * (VAULT_PERCENT_BASIS - devLimit) / VAULT_PERCENT_BASIS
  let upperLimit := oraclePrice * (VAULT_PERCENT_BASIS + devLimit) / VAULT_PERCENT_BASIS
  decide (lowerLimit ≤ spotPrice ∧ spotPrice ≤ upperLimit)

/-- `_mintVaultShares` (`L255-260`) & `_redeemVaultShares` (`L331`) formulas. -/
def mintSharesCalc (lpTokens totalPoolClaim totalVaultShares : Nat) : Nat :=
  if totalPoolClaim == 0 then (lpTokens * INTERNAL_TOKEN_PRECISION) / POOL_PRECISION
  else (lpTokens * totalVaultShares) / totalPoolClaim
def redeemPoolClaimCalc (vaultShares totalPoolClaim totalVaultShares : Nat) : Nat :=
  (vaultShares * totalPoolClaim) / totalVaultShares

/-- `convertStrategyToUnderlying` (`SingleSidedLPVaultBase.sol:347-356, 393-397`). -/
def convertStrategyToUnderlying (s : NotionalLeveragedWorld) (vaultShares : Nat) : RuntimeResult Nat :=
  if s.isLocked then .error (.Revert "VaultLocked")
  else if s.totalVaultSharesGlobal == 0 then .error (.Revert "DivByZero")
  else if !oraclePriceWithinDeviation s.oraclePrice s.spotPrice s.oracleDevLimit then .error (.Revert "InvalidPrice")
  else .ok ((s.oraclePrice * ((vaultShares * s.totalPoolClaim) / s.totalVaultSharesGlobal)) / POOL_PRECISION)

inductive NotionalAction where
  | depositFromNotional (caller : NlvCaller) (account : NlvAccount) (lpTokens : Nat)
  | redeemFromNotional  (caller : NlvCaller) (account : NlvAccount) (vaultShares : Nat)
  deriving DecidableEq, Repr

inductive VaultOpsAction where
  | reinvestReward  (caller : NlvCaller) (poolClaimAdded : Nat)
  | emergencyExit   (caller : NlvCaller) (claimToExit : Nat)
  | restoreVault    (caller : NlvCaller) (restoredPoolTokens minPoolClaim : Nat)
  | updateSpotPrice (newSpot : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: raw `onlyNotional` deposit/redeem (`BaseStrategyVault.sol:162-202`, `SingleSidedLPVaultBase.sol:208-340`). -/
def stepNotional (s : NotionalLeveragedWorld) (act : NotionalAction) : RuntimeResult NotionalLeveragedWorld :=
  match act with
  | .depositFromNotional caller account lpTokens =>
      if caller != .notional then .error (.Revert "Unauthorized")
      else if s.isLocked then .error (.Revert "VaultLocked")
      else if lpTokens == 0 then .ok s
      else
        let shares := mintSharesCalc lpTokens s.totalPoolClaim s.totalVaultSharesGlobal
        let newPoolClaim := s.totalPoolClaim + lpTokens
        if (s.totalPoolSupply * s.maxPoolShare) / VAULT_PERCENT_BASIS < newPoolClaim then
          .error (.Revert "PoolShareTooHigh")
        else .ok { s with totalPoolClaim := newPoolClaim, totalVaultSharesGlobal := s.totalVaultSharesGlobal + shares
                          userShares := updAcc s.userShares account (s.userShares account + shares) }
  | .redeemFromNotional caller account vaultShares =>
      if caller != .notional then .error (.Revert "Unauthorized")
      else if s.isLocked then .error (.Revert "VaultLocked")
      else if vaultShares == 0 then .ok s
      else if s.totalVaultSharesGlobal == 0 then .error (.Revert "DivByZero")
      else if vaultShares > s.userShares account then .error (.Revert "InsufficientShares")
      else if !oraclePriceWithinDeviation s.oraclePrice s.spotPrice s.oracleDevLimit then .error (.Revert "InvalidPrice")
      else
        let poolClaim := redeemPoolClaimCalc vaultShares s.totalPoolClaim s.totalVaultSharesGlobal
        .ok { s with totalPoolClaim := s.totalPoolClaim - poolClaim
                     totalVaultSharesGlobal := s.totalVaultSharesGlobal - vaultShares
                     userShares := updAcc s.userShares account (s.userShares account - vaultShares) }

/-- Subsystem B: raw reward reinvestment, emergency exit, restore & DEX spot-price updates (`L418-449, 512-550`). -/
def stepVaultOps (s : NotionalLeveragedWorld) (act : VaultOpsAction) : RuntimeResult NotionalLeveragedWorld :=
  match act with
  | .reinvestReward caller poolClaimAdded =>
      if caller != .rewardBot then .error (.Revert "MissingRole")
      else if s.isLocked then .error (.Revert "VaultLocked")
      else if !oraclePriceWithinDeviation s.oraclePrice s.spotPrice s.oracleDevLimit then .error (.Revert "InvalidPrice")
      else if s.totalVaultSharesGlobal == 0 then .error (.Revert "NoVaultShares")
      else .ok { s with totalPoolClaim := s.totalPoolClaim + poolClaimAdded }
  | .emergencyExit caller claimToExit =>
      if caller != .emergencyRole then .error (.Revert "MissingRole")
      else
        let actualExit := if claimToExit == 0 || claimToExit > s.totalPoolClaim then s.totalPoolClaim else claimToExit
        .ok { s with totalPoolClaim := s.totalPoolClaim - actualExit
                     vaultUnderlyingHeld := s.vaultUnderlyingHeld + actualExit, isLocked := true }
  | .restoreVault caller restoredPoolTokens minPoolClaim =>
      if caller != .owner then .error (.Revert "Unauthorized")
      else if !s.isLocked then .error (.Revert "VaultNotLocked")
      else if restoredPoolTokens < minPoolClaim then .error (.Revert "SlippageExceeded")
      else .ok { s with totalPoolClaim := s.totalPoolClaim + restoredPoolTokens, vaultUnderlyingHeld := 0, isLocked := false }
  | .updateSpotPrice newSpot => .ok { s with spotPrice := newSpot }

/-- Global invariant: exact `onlyNotional` vault share conservation, clean unlocked custody,
    and bounded percentage settings (`VaultStorage.sol:73-74`). -/
def NotionalLeveragedGlobalInv (s : NotionalLeveragedWorld) : Prop :=
  s.totalVaultSharesGlobal = sumAcc s.userShares ∧
  (s.isLocked = false → s.vaultUnderlyingHeld = 0) ∧
  s.oracleDevLimit ≤ VAULT_PERCENT_BASIS ∧
  s.maxPoolShare ≤ VAULT_PERCENT_BASIS

private theorem sumAcc_updAcc (f : NlvAccount → Nat) (a : NlvAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepNotional_preserves_inv (s : NotionalLeveragedWorld) (act : NotionalAction) (s' : NotionalLeveragedWorld)
    (hInv : NotionalLeveragedGlobalInv s) (hStep : stepNotional s act = .ok s') : NotionalLeveragedGlobalInv s' := by
  rcases hInv with ⟨hShares, hLock, hDev, hMax⟩
  cases act with
  | depositFromNotional caller account lpTokens =>
      simp only [stepNotional] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hZero : lpTokens = 0
      · simp only [hZero, beq_self_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq; exact ⟨hShares, hLock, hDev, hMax⟩
      · have hNe : (lpTokens == 0) = false := beq_false_of_ne hZero
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
        have hU := sumAcc_updAcc s.userShares account
          (s.userShares account + mintSharesCalc lpTokens s.totalPoolClaim s.totalVaultSharesGlobal)
        simp only [NotionalLeveragedGlobalInv]; exact ⟨by omega, hLock, hDev, hMax⟩
  | redeemFromNotional caller account vaultShares =>
      simp only [stepNotional] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hZero : vaultShares = 0
      · simp only [hZero, beq_self_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq; exact ⟨hShares, hLock, hDev, hMax⟩
      · have hNe : (vaultShares == 0) = false := beq_false_of_ne hZero
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
        have hU := sumAcc_updAcc s.userShares account (s.userShares account - vaultShares)
        simp only [NotionalLeveragedGlobalInv]; exact ⟨by omega, hLock, hDev, hMax⟩

theorem stepVaultOps_preserves_inv (s : NotionalLeveragedWorld) (act : VaultOpsAction) (s' : NotionalLeveragedWorld)
    (hInv : NotionalLeveragedGlobalInv s) (hStep : stepVaultOps s act = .ok s') : NotionalLeveragedGlobalInv s' := by
  rcases hInv with ⟨hShares, hLock, hDev, hMax⟩
  cases act with
  | reinvestReward caller poolClaimAdded =>
      simp only [stepVaultOps] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hShares, hLock, hDev, hMax⟩
  | emergencyExit caller claimToExit =>
      simp only [stepVaultOps] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hShares, fun h => by contradiction, hDev, hMax⟩
  | restoreVault caller restoredPoolTokens minPoolClaim =>
      simp only [stepVaultOps] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hShares, fun _ => rfl, hDev, hMax⟩
  | updateSpotPrice newSpot =>
      simp only [stepVaultOps] at hStep; injection hStep with hEq; subst hEq; exact ⟨hShares, hLock, hDev, hMax⟩

def notionalLeveragedSystem (init : NotionalLeveragedWorld → Prop) :
    EvmSystem NotionalLeveragedWorld (Action2 NotionalAction VaultOpsAction) :=
  compose2 init stepNotional stepVaultOps

/-- **Theorem 1 (`onlyNotional` Share Conservation & Vault Custody — Wrapper-Free Composition)**:
    Under arbitrary interleaving of `stepNotional` and `stepVaultOps`, `totalVaultSharesGlobal`
    equals `sumAcc userShares`, unlocked states hold zero stranded emergency-exit balances, and
    percentage settings remain within `VAULT_PERCENT_BASIS`. -/
theorem notional_leveraged_inductive_inv (init : NotionalLeveragedWorld → Prop)
    (hInit : ∀ s, init s → NotionalLeveragedGlobalInv s) :
    ∀ s, Reachable (notionalLeveragedSystem init) s → NotionalLeveragedGlobalInv s :=
  compose2_inductive_invariant init NotionalLeveragedGlobalInv stepNotional stepVaultOps
    hInit stepNotional_preserves_inv stepVaultOps_preserves_inv

/-- Concrete witness: Alice holds `100 * 10^8` shares backed by `100 * 10^18` LP tokens;
    `oracleDevLimit = 200` (2%), `maxPoolShare = 2000` (20%). -/
def witnessNlvState : NotionalLeveragedWorld :=
  { totalPoolClaim := 100 * POOL_PRECISION, totalVaultSharesGlobal := 100 * INTERNAL_TOKEN_PRECISION
    userShares := fun u => if u == .alice then 100 * INTERNAL_TOKEN_PRECISION else 0
    vaultUnderlyingHeld := 0, totalPoolSupply := 1000 * POOL_PRECISION, maxPoolShare := 2000
    oracleDevLimit := 200, oraclePrice := POOL_PRECISION, spotPrice := POOL_PRECISION
    isLocked := false, underlyingAsset := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Counterexample — Oracle Deviation Valuation Revert & `emergencyExit` Lockout Seam)**:
    1. A 5% spot-price move (`105 * 10^16`) exceeds `oracleDevLimit = 200` (2%), causing
       `convertStrategyToUnderlying` and `redeemFromNotional` to revert `"InvalidPrice"` (`L353, 395-397`).
    2. `emergencyExit(.emergencyRole, 0)` drains `totalPoolClaim` to `0` and sets `isLocked = true` (`L516-527`),
       blocking both `redeemFromNotional` and `depositFromNotional` (`"VaultLocked"`, `L210, 284, 473`)
       until `onlyNotionalOwner` calls `restoreVault` (`L535-550`). -/
theorem counterexample_emergency_exit_lockout_and_oracle_deviation_seam :
    ∃ sDepeg sLocked,
      NotionalLeveragedGlobalInv witnessNlvState ∧
      stepVaultOps witnessNlvState (.updateSpotPrice (105 * 10 ^ 16)) = .ok sDepeg ∧
      convertStrategyToUnderlying sDepeg (50 * INTERNAL_TOKEN_PRECISION) = .error (.Revert "InvalidPrice") ∧
      stepNotional sDepeg (.redeemFromNotional .notional .alice (50 * INTERNAL_TOKEN_PRECISION)) =
        .error (.Revert "InvalidPrice") ∧
      stepVaultOps witnessNlvState (.emergencyExit .emergencyRole 0) = .ok sLocked ∧
      NotionalLeveragedGlobalInv sLocked ∧ sLocked.totalPoolClaim = 0 ∧ sLocked.isLocked = true ∧
      stepNotional sLocked (.redeemFromNotional .notional .alice (50 * INTERNAL_TOKEN_PRECISION)) =
        .error (.Revert "VaultLocked") ∧
      stepNotional sLocked (.depositFromNotional .notional .bob POOL_PRECISION) =
        .error (.Revert "VaultLocked") := by
  refine ⟨{ witnessNlvState with spotPrice := 105 * 10 ^ 16 },
    { witnessNlvState with totalPoolClaim := 0, vaultUnderlyingHeld := 100 * POOL_PRECISION, isLocked := true },
    ⟨by decide, fun _ => rfl, by decide, by decide⟩, rfl, rfl, rfl, rfl,
    ⟨by decide, fun h => by contradiction, by decide, by decide⟩, rfl, rfl, rfl, rfl⟩

end Evm.Protocols.NotionalLeveraged
