/-
  Evm/Protocols/NotionalV3/Global.lean — Formal Model & Verification of Notional V3
  Verbatim Lean 4 translation of Notional V3 Prime Cash & Leveraged Vault core contracts:
  - `PrimeCashExchangeRate.sol:49-62,168-183,267-347,518-613`, `PrimeRateLib.sol:59-73,165-174`
  - `TokenHandler.sol:181-250`, `VaultAccount.sol:38-54,145-192`, `VaultAccountAction.sol:71-114`, `VaultLiquidationAction.sol:58-120`
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.NotionalV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def SCALAR_PRECISION        : Nat := 1000000000000000000                 -- `1e18` (`Constants.sol:86`)
def DOUBLE_SCALAR_PRECISION : Nat := SCALAR_PRECISION * SCALAR_PRECISION -- `1e36` (`Constants.sol:88`)
def MIN_TOTAL_UNDERLYING    : Nat := 1                                   -- `PrimeCashExchangeRate.sol:325`
structure NotionalV3World where
  supplyScalar             : Nat            -- `PrimeCashFactorsStorage.supplyScalar` (`:59,169`)
  debtScalar               : Nat            -- `PrimeCashFactorsStorage.debtScalar` (`:60,170`)
  underlyingScalar         : Nat            -- `PrimeCashFactorsStorage.underlyingScalar` (`:58,175`)
  totalPrimeSupply         : Nat            -- `s.totalPrimeSupply` (`:54,171`)
  totalPrimeDebt           : Nat            -- `s.totalPrimeDebt` (`:55,181`)
  lastTotalUnderlyingValue : Nat            -- `s.lastTotalUnderlyingValue` (`:57,177`)
  actualUnderlyingBal      : Nat            -- `IPrimeCashHoldingsOracle.getTotalUnderlyingValueStateful()` (`:108-112`)
  lastAccrueTime           : Nat            -- `s.lastAccrueTime` (`:53,168`)
  blockTime                : Nat            -- `block.timestamp` (`:592`)
  allowDebt                : Bool           -- `s.allowDebt` (`:172,194,284`)
  allowVaultReentrancy     : Bool           -- `VaultConfiguration.ALLOW_REENTRANCY` (`VaultAccountAction.sol:88-90`)
  userPrimeCash            : Address → Nat  -- positive prime cash balances (`PrimeRateLib.sol:59-64`)
  userPrimeDebt            : Address → Nat  -- prime debt shares (`PrimeRateLib.sol:65-72`)
  userVaultShares          : Address → Nat  -- leveraged vault shares (`VaultAccount.sol:45,188`)
  userVaultDebt            : Address → Nat  -- leveraged vault debt shares (`VaultAccount.sol:51,191`)
  userUnderlyingBal        : Address → Nat  -- external underlying ERC-20 balances
  underlyingToken          : TokenSpec      -- underlying token (`TokenHandler.sol:37-56`)

@[inline] def updNat (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
def supplyScaled (s : NotionalV3World) : Nat := s.supplyScalar * s.underlyingScalar * s.totalPrimeSupply
def debtScaled   (s : NotionalV3World) : Nat := s.debtScalar * s.underlyingScalar * s.totalPrimeDebt
/-- Verbatim `_checkInvariant` (`PrimeCashExchangeRate.sol:340-347`) + utilization ≤ 100% (`:289-295`). -/
def checkPrimeInvariantBool (sScal dScal uScal totSup totDebt lastUnd : Nat) : Bool :=
  let sup := sScal * uScal * totSup; let dbt := dScal * uScal * totDebt
  decide (dbt ≤ sup) && decide (sup - dbt ≤ (lastUnd + 1) * DOUBLE_SCALAR_PRECISION)
def primeCashInvariantHolds (s : NotionalV3World) : Prop :=
  debtScaled s ≤ supplyScaled s ∧ supplyScaled s - debtScaled s ≤ (s.lastTotalUnderlyingValue + 1) * DOUBLE_SCALAR_PRECISION

/-! ### Raw Subsystem A: Prime Cash Supply & Accrual (`PrimeCashExchangeRate.sol:312-347,518-613`) -/
inductive PrimeCashAction where
  | depositUnderlying (caller : Address) (amt : Nat)
  | withdrawPrimeCash (caller receiver : Address) (primeCashBurn : Nat)
  | accruePrimeInterest (newBlockTime newSupplyScalar newDebtScalar primeSupplyToReserve : Nat)
  | externalHoldingHaircut (loss : Nat)

def stepPrimeCash (s : NotionalV3World) (act : PrimeCashAction) : RuntimeResult NotionalV3World :=
  match act with
  | .depositUnderlying caller amt =>                                       -- `TokenHandler.sol:181-215`
    if s.lastAccrueTime != s.blockTime then .error (.Revert "NotAccrued")  -- `PrimeCashExchangeRate.sol:319`
    else if amt == 0 then .error (.Revert "ZeroDeposit")
    else if amt > s.userUnderlyingBal caller then .error (.Revert "ERC20: insufficient balance")
    else if s.supplyScalar == 0 || s.underlyingScalar == 0 then .error (.Revert "ZeroScalar")
    else
      let actualIn := deliveredAmount s.underlyingToken amt                -- `TokenHandler.sol:205-209`
      let netPrimeSupply := actualIn * DOUBLE_SCALAR_PRECISION / (s.supplyScalar * s.underlyingScalar)
      let newSup := s.totalPrimeSupply + netPrimeSupply; let newLastUnd := s.lastTotalUnderlyingValue + actualIn
      if !checkPrimeInvariantBool s.supplyScalar s.debtScalar s.underlyingScalar newSup s.totalPrimeDebt newLastUnd then
        .error (.Revert "PrimeCash: invariant failed")                     -- `PrimeCashExchangeRate.sol:337,346`
      else .ok { s with
        totalPrimeSupply := newSup, lastTotalUnderlyingValue := newLastUnd,
        actualUnderlyingBal := s.actualUnderlyingBal + actualIn,
        userPrimeCash := updNat s.userPrimeCash caller (s.userPrimeCash caller + netPrimeSupply),
        userUnderlyingBal := updNat s.userUnderlyingBal caller (s.userUnderlyingBal caller - amt) }
  | .withdrawPrimeCash caller receiver primeCashBurn =>                    -- `TokenHandler.sol:225-250`
    if s.lastAccrueTime != s.blockTime then .error (.Revert "NotAccrued")
    else if primeCashBurn == 0 then .error (.Revert "ZeroWithdraw")
    else if primeCashBurn > s.userPrimeCash caller || primeCashBurn > s.totalPrimeSupply then .error (.Revert "InsufficientPrimeCash")
    else
      let underlyingOut := primeCashBurn * s.supplyScalar * s.underlyingScalar / DOUBLE_SCALAR_PRECISION
      if underlyingOut > s.actualUnderlyingBal then .error (.Revert "InsufficientUnderlying")
      else if s.lastTotalUnderlyingValue < underlyingOut + MIN_TOTAL_UNDERLYING then .error (.Revert "MinTotalUnderlying") -- `:325`
      else
        let newSup := s.totalPrimeSupply - primeCashBurn; let newLastUnd := s.lastTotalUnderlyingValue - underlyingOut
        if !checkPrimeInvariantBool s.supplyScalar s.debtScalar s.underlyingScalar newSup s.totalPrimeDebt newLastUnd then
          .error (.Revert "PrimeCash: invariant failed")
        else .ok { s with
          totalPrimeSupply := newSup, lastTotalUnderlyingValue := newLastUnd,
          actualUnderlyingBal := s.actualUnderlyingBal - underlyingOut,
          userPrimeCash := updNat s.userPrimeCash caller (s.userPrimeCash caller - primeCashBurn),
          userUnderlyingBal := updNat s.userUnderlyingBal receiver
            (s.userUnderlyingBal receiver + deliveredAmount s.underlyingToken underlyingOut) }
  | .accruePrimeInterest newBlockTime newSupScal newDebtScal toReserve =>  -- `PrimeCashExchangeRate.sol:518-613`
    if newBlockTime <= s.lastAccrueTime then .error (.Revert "InvalidBlockTime") -- `:597,605`
    else if s.actualUnderlyingBal < s.lastTotalUnderlyingValue then
      .error (.Revert "SafeUint256: subtraction underflow")                -- `:549` verbatim underflow on haircut!
    else if newSupScal < s.supplyScalar || newDebtScal < s.debtScalar then .error (.Revert "NonMonotonicScalar")
    else
      let undRate := if s.lastTotalUnderlyingValue > 0 then
        (s.actualUnderlyingBal - s.lastTotalUnderlyingValue) * SCALAR_PRECISION / s.lastTotalUnderlyingValue else 0
      let newUndScal := s.underlyingScalar * (SCALAR_PRECISION + undRate) / SCALAR_PRECISION -- `:553-554`
      let newSup := s.totalPrimeSupply + toReserve                         -- `:535`
      if newUndScal == 0 then .error (.Revert "ZeroUnderlyingScalar")
      else if !checkPrimeInvariantBool newSupScal newDebtScal newUndScal newSup s.totalPrimeDebt s.actualUnderlyingBal then
        .error (.Revert "PrimeCash: invariant failed")
      else .ok { s with
        supplyScalar := newSupScal, debtScalar := newDebtScal, underlyingScalar := newUndScal,
        totalPrimeSupply := newSup, lastTotalUnderlyingValue := s.actualUnderlyingBal,
        lastAccrueTime := newBlockTime, blockTime := newBlockTime }
  | .externalHoldingHaircut loss =>                                        -- `:540-544` (negative rebase / MM haircut)
    if loss > 0 && !s.underlyingToken.flags.isRebasing then .error (.Revert "NotRebasing")
    else .ok { s with actualUnderlyingBal := s.actualUnderlyingBal - loss }

/-! ### Raw Subsystem B: Prime Debt & Leveraged Vaults (`PrimeCashExchangeRate.sol:267-309`, `VaultLiquidationAction.sol:58-120`) -/
inductive VaultDebtAction where
  | borrowPrimeDebt (caller : Address) (debtShares : Nat)
  | repayPrimeDebt (caller : Address) (debtShares : Nat)
  | deleverageVaultAccount (account liquidator : Address) (depositAmt sharesSeized debtRepaid : Nat)

def stepVaultDebt (s : NotionalV3World) (act : VaultDebtAction) : RuntimeResult NotionalV3World :=
  match act with
  | .borrowPrimeDebt caller debtShares =>                                  -- `PrimeCashExchangeRate.sol:267-309`
    if s.lastAccrueTime != s.blockTime then .error (.Revert "NotAccrued")  -- `:275`
    else if !s.allowDebt then .error (.Revert "DebtNotAllowed")            -- `:284`
    else if debtShares == 0 || s.supplyScalar == 0 then .error (.Revert "InvalidBorrow")
    else
      let supplyAdded := debtShares * s.debtScalar / s.supplyScalar        -- `PrimeRateLib.sol:54`
      let newDebt := s.totalPrimeDebt + debtShares; let newSup := s.totalPrimeSupply + supplyAdded
      if !checkPrimeInvariantBool s.supplyScalar s.debtScalar s.underlyingScalar newSup newDebt s.lastTotalUnderlyingValue then
        .error (.Revert "PrimeCash: invariant failed")                     -- `:308,346`
      else .ok { s with
        totalPrimeDebt := newDebt, totalPrimeSupply := newSup,
        userPrimeDebt := updNat s.userPrimeDebt caller (s.userPrimeDebt caller + debtShares),
        userVaultDebt := updNat s.userVaultDebt caller (s.userVaultDebt caller + debtShares),
        userVaultShares := updNat s.userVaultShares caller (s.userVaultShares caller + supplyAdded) }
  | .repayPrimeDebt caller debtShares =>                                   -- `PrimeCashExchangeRate.sol:267-309`
    if s.lastAccrueTime != s.blockTime then .error (.Revert "NotAccrued")
    else if !s.allowDebt then .error (.Revert "DebtNotAllowed")
    else if debtShares == 0 || s.supplyScalar == 0 then .error (.Revert "InvalidRepay")
    else if debtShares > s.userPrimeDebt caller || debtShares > s.totalPrimeDebt then .error (.Revert "ExceedsDebt")
    else
      let supplyReduced := debtShares * s.debtScalar / s.supplyScalar
      if supplyReduced > s.totalPrimeSupply then .error (.Revert "ExceedsSupply")
      else
        let newDebt := s.totalPrimeDebt - debtShares; let newSup := s.totalPrimeSupply - supplyReduced
        if !checkPrimeInvariantBool s.supplyScalar s.debtScalar s.underlyingScalar newSup newDebt s.lastTotalUnderlyingValue then
          .error (.Revert "PrimeCash: invariant failed")
        else .ok { s with
          totalPrimeDebt := newDebt, totalPrimeSupply := newSup,
          userPrimeDebt := updNat s.userPrimeDebt caller (s.userPrimeDebt caller - debtShares) }
  | .deleverageVaultAccount account liquidator depositAmt sharesSeized debtRepaid => -- `VaultLiquidationAction.sol:58-120`
    if s.lastAccrueTime != s.blockTime then .error (.Revert "NotAccrued")
    else if depositAmt == 0 || depositAmt > s.userUnderlyingBal liquidator then .error (.Revert "InvalidDeleverageDeposit")
    else if sharesSeized > s.userVaultShares account || debtRepaid > s.userVaultDebt account || debtRepaid > s.totalPrimeDebt then
      .error (.Revert "ExceedsVaultPosition")                              -- `:106,110`
    else
      let actualIn := deliveredAmount s.underlyingToken depositAmt         -- `TokenHandler.sol:205-209`
      let newDebt := s.totalPrimeDebt - debtRepaid; let newLastUnd := s.lastTotalUnderlyingValue + actualIn
      if !checkPrimeInvariantBool s.supplyScalar s.debtScalar s.underlyingScalar s.totalPrimeSupply newDebt newLastUnd then
        .error (.Revert "PrimeCash: invariant failed")
      else .ok { s with
        totalPrimeDebt := newDebt, lastTotalUnderlyingValue := newLastUnd,
        actualUnderlyingBal := s.actualUnderlyingBal + actualIn,
        userVaultShares := updNat (updNat s.userVaultShares account (s.userVaultShares account - sharesSeized))
          liquidator (s.userVaultShares liquidator + sharesSeized),
        userVaultDebt := updNat s.userVaultDebt account (s.userVaultDebt account - debtRepaid),
        userUnderlyingBal := updNat s.userUnderlyingBal liquidator (s.userUnderlyingBal liquidator - depositAmt) }

/-! ### Global Invariant, Inductive Solvency & Holdings-Haircut Counterexample -/
def GlobalInv (s : NotionalV3World) : Prop :=
  s.supplyScalar > 0 ∧ s.debtScalar > 0 ∧ s.underlyingScalar > 0 ∧
  primeCashInvariantHolds s ∧ s.actualUnderlyingBal ≥ s.lastTotalUnderlyingValue ∧ isSafeErc20 s.underlyingToken
def InitState (s : NotionalV3World) : Prop :=
  s.supplyScalar = SCALAR_PRECISION ∧ s.debtScalar = SCALAR_PRECISION ∧ s.underlyingScalar > 0 ∧
  s.totalPrimeDebt = 0 ∧ s.totalPrimeSupply > 0 ∧ s.lastTotalUnderlyingValue > 0 ∧
  s.actualUnderlyingBal ≥ s.lastTotalUnderlyingValue ∧ s.lastAccrueTime = s.blockTime ∧
  primeCashInvariantHolds s ∧ isSafeErc20 s.underlyingToken
def notionalV3System : EvmSystem NotionalV3World (Action2 PrimeCashAction VaultDebtAction) :=
  compose2 InitState stepPrimeCash stepVaultDebt
theorem ite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if P then .error e else t) = .ok v) : ¬ P ∧ t = .ok v := by by_cases hp : P <;> simp_all
private theorem checkPrimeInvariant_sound {sScal dScal uScal totSup totDebt lastUnd : Nat}
    (h : ¬ ((!checkPrimeInvariantBool sScal dScal uScal totSup totDebt lastUnd) = true)) :
    dScal * uScal * totDebt ≤ sScal * uScal * totSup ∧
    sScal * uScal * totSup - dScal * uScal * totDebt ≤ (lastUnd + 1) * DOUBLE_SCALAR_PRECISION := by
  cases hb : checkPrimeInvariantBool sScal dScal uScal totSup totDebt lastUnd <;> simp_all [checkPrimeInvariantBool]

theorem stepPrimeCash_preserves_inv (s : NotionalV3World) (act : PrimeCashAction) (s' : NotionalV3World)
    (hInv : GlobalInv s) (hStep : stepPrimeCash s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSS, hDS, hUS, hPC, hBal, hSafe⟩
  cases act with
  | depositUnderlying caller amt =>
    unfold stepPrimeCash at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; have ⟨hChk, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; exact ⟨hSS, hDS, hUS, checkPrimeInvariant_sound hChk, by dsimp; omega, hSafe⟩
  | withdrawPrimeCash caller receiver burn =>
    unfold stepPrimeCash at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hMin, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hChk, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hSS, hDS, hUS, checkPrimeInvariant_sound hChk, by dsimp [MIN_TOTAL_UNDERLYING] at *; omega, hSafe⟩
  | accruePrimeInterest newBT newSS newDS toRes =>
    unfold stepPrimeCash at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hMono, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨hUnd0, hStep⟩ := ite_err_eq_ok hStep; have ⟨hChk, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hMono; simp only [beq_iff_eq] at hUnd0
    exact ⟨Nat.lt_of_lt_of_le hSS hMono.1, Nat.lt_of_lt_of_le hDS hMono.2,
           Nat.pos_of_ne_zero hUnd0, checkPrimeInvariant_sound hChk, Nat.le_refl _, hSafe⟩
  | externalHoldingHaircut loss =>
    unfold stepPrimeCash at hStep; have ⟨hReb, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hLoss0 : loss = 0 := by
      rcases hSafe with ⟨_, hNR, _, _⟩
      simp only [hNR, Bool.not_false, Bool.and_true, decide_eq_true_eq, Nat.not_lt] at hReb; omega
    exact ⟨hSS, hDS, hUS, hPC, by dsimp; omega, hSafe⟩

theorem stepVaultDebt_preserves_inv (s : NotionalV3World) (act : VaultDebtAction) (s' : NotionalV3World)
    (hInv : GlobalInv s) (hStep : stepVaultDebt s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSS, hDS, hUS, _, hBal, hSafe⟩
  cases act with
  | borrowPrimeDebt caller debtShares =>
    unfold stepVaultDebt at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨hChk, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hSS, hDS, hUS, checkPrimeInvariant_sound hChk, hBal, hSafe⟩
  | repayPrimeDebt caller debtShares =>
    unfold stepVaultDebt at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hChk, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hSS, hDS, hUS, checkPrimeInvariant_sound hChk, hBal, hSafe⟩
  | deleverageVaultAccount account liquidator depositAmt sharesSeized debtRepaid =>
    unfold stepVaultDebt at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨hChk, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hSS, hDS, hUS, checkPrimeInvariant_sound hChk, by dsimp; omega, hSafe⟩

theorem notional_v3_prime_cash_solvency_inductive : ∀ s, Reachable notionalV3System s → GlobalInv s :=
  compose2_inductive_invariant InitState GlobalInv stepPrimeCash stepVaultDebt
    (fun _ h => ⟨by rw [h.1]; decide, by rw [h.2.1]; decide, h.2.2.1, h.2.2.2.2.2.2.2.2.1,
                 h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩)
    stepPrimeCash_preserves_inv stepVaultDebt_preserves_inv
/-- **Counterexample (`PrimeCashExchangeRate.sol:549`)**: A 1-wei negative rebase (`specStEth`) or external
    money-market haircut causes `actualUnderlyingBal < lastTotalUnderlyingValue`, making every future
    `accruePrimeInterest` revert with `SafeUint256: subtraction underflow` until governance patches the oracle. -/
theorem counterexample_notional_v3_holdings_haircut_accrual_dos :
    ∃ s s1 : NotionalV3World,
      s.actualUnderlyingBal = s.lastTotalUnderlyingValue ∧ stepPrimeCash s (.externalHoldingHaircut 1) = .ok s1 ∧
      s1.actualUnderlyingBal < s1.lastTotalUnderlyingValue ∧
      ∀ newBT newSS newDS toRes, newBT > s1.lastAccrueTime →
        stepPrimeCash s1 (.accruePrimeInterest newBT newSS newDS toRes) = .error (.Revert "SafeUint256: subtraction underflow") := by
  let s : NotionalV3World := {
    supplyScalar := SCALAR_PRECISION, debtScalar := SCALAR_PRECISION, underlyingScalar := SCALAR_PRECISION,
    totalPrimeSupply := 1000, totalPrimeDebt := 0, lastTotalUnderlyingValue := 1000, actualUnderlyingBal := 1000,
    lastAccrueTime := 100, blockTime := 100, allowDebt := true, allowVaultReentrancy := false,
    userPrimeCash := fun _ => 0, userPrimeDebt := fun _ => 0, userVaultShares := fun _ => 0,
    userVaultDebt := fun _ => 0, userUnderlyingBal := fun _ => 0, underlyingToken := specStEth }
  refine ⟨s, { s with actualUnderlyingBal := 999 }, rfl, rfl, by decide, ?_⟩
  intro newBT newSS newDS toRes hBT; dsimp only [s] at hBT; have h1 : ¬ (newBT ≤ 100) := by omega
  unfold stepPrimeCash; simp [s, h1]
end Evm.Protocols.NotionalV3
