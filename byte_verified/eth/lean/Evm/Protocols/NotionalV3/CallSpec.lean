/-
  Evm/Protocols/NotionalV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Notional V3
  Exports `NotionalV3CallSpec` (pinned to `HardforkConfig.cancun`), `notional_v3_callspec_risk_profile`,
  and `notional_v3_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop125`.
  Source-verified (`PrimeCashExchangeRate.sol:267-347,518-613`, `ActionGuards.sol:22-34`,
  `VaultAccountAction.sol:71-114`, `VaultLiquidationAction.sol:58-120`):
    - `_checkInvariant` (`supplyScalar * underlyingScalar * totalPrimeSupply - debtScalar * underlyingScalar * totalPrimeDebt
      ≤ (lastTotalUnderlyingValue + 1) * 1e36`) + backing solvency hold inductively for `tier0Safe` tokens.
    - Guarded by `ActionGuards.nonReentrant` (`:22-34`), EXCEPT `VaultAccountAction.enterVault` (`:88-90`)
      explicitly resets `reentrancyStatus = _NOT_ENTERED` when `VaultConfiguration.ALLOW_REENTRANCY` is set.
    - Rebasing underlyings or external money-market haircuts trigger `SafeUint256: subtraction underflow`
      at `PrimeCashExchangeRate.sol:549`, freezing all stateful accruals until governance patches the oracle.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.NotionalV3.Global

namespace Evm.Protocols.NotionalV3
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Notional V3 Prime Cash & Vaults. -/
structure NotionalV3CallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  underlyingSpec             : TokenSpec      := specWeth          -- canonical standard ERC-20 (`tier0Safe`)
  riskTier                   : RiskTier       := classifyToken specWeth
  hasReentrancyLock          : Bool           := true              -- `ActionGuards.nonReentrant` (`ActionGuards.sol:22-34`)
  vaultOptInReentrancyUnlock : Bool           := true              -- `ALLOW_REENTRANCY` (`VaultAccountAction.sol:88-90`)
  holdingsHaircutFreezeRisk  : Bool           := true              -- `PrimeCashExchangeRate.sol:540-550` underflow DoS
  preservesPrimeCash         : ∀ s a s', GlobalInv s → stepPrimeCash s a = .ok s' → GlobalInv s'
  preservesVaultDebt         : ∀ s a s', GlobalInv s → stepVaultDebt s a = .ok s' → GlobalInv s'
  preservesSolvency          : ∀ s, Reachable notionalV3System s → GlobalInv s

def canonicalNotionalV3CallSpec : NotionalV3CallSpec where
  preservesPrimeCash := stepPrimeCash_preserves_inv
  preservesVaultDebt := stepVaultDebt_preserves_inv
  preservesSolvency  := notional_v3_prime_cash_solvency_inductive

/-- Canonical Notional V3 market is pinned to `HardforkConfig.cancun`, requires `tier0Safe` tokens,
    and flags opt-in vault reentrancy (`VaultAccountAction.sol:88-90`) & haircut freeze (`:549`). -/
theorem notional_v3_callspec_risk_profile :
    canonicalNotionalV3CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalNotionalV3CallSpec.hardfork ∧
    canonicalNotionalV3CallSpec.riskTier = .tier0Safe ∧
    isSafeErc20 canonicalNotionalV3CallSpec.underlyingSpec ∧
    canonicalNotionalV3CallSpec.hasReentrancyLock = true ∧
    canonicalNotionalV3CallSpec.vaultOptInReentrancyUnlock = true ∧
    canonicalNotionalV3CallSpec.holdingsHaircutFreezeRisk = true :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`depositUnderlying`, `TokenHandler.sol:181-215`)**:
    Preserves `GlobalInv`, never decreases `actualUnderlyingBal`, and leaves `supplyScalar`,
    `debtScalar`, `underlyingScalar`, `totalPrimeDebt`, `userVaultShares`, and `underlyingToken` unchanged. -/
theorem notional_v3_deposit_call_spec (s s' : NotionalV3World) (caller : Address) (amt : Nat)
    (hInv : GlobalInv s) (hStep : stepPrimeCash s (.depositUnderlying caller amt) = .ok s') :
    GlobalInv s' ∧ s'.actualUnderlyingBal ≥ s.actualUnderlyingBal ∧
    s'.supplyScalar = s.supplyScalar ∧ s'.debtScalar = s.debtScalar ∧
    s'.underlyingScalar = s.underlyingScalar ∧ s'.totalPrimeDebt = s.totalPrimeDebt ∧
    s'.userVaultShares = s.userVaultShares ∧ s'.underlyingToken = s.underlyingToken := by
  have hInv' := stepPrimeCash_preserves_inv s (.depositUnderlying caller amt) s' hInv hStep
  unfold stepPrimeCash at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  exact ⟨hInv', by dsimp; omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`accruePrimeInterest`, `PrimeCashExchangeRate.sol:518-613`)**:
    Preserves `GlobalInv`, monotonically advances `lastAccrueTime = newBT`, `supplyScalar`, and `debtScalar`,
    syncs `lastTotalUnderlyingValue = actualUnderlyingBal`, and leaves user vault/debt balances unchanged. -/
theorem notional_v3_accrue_call_spec (s s' : NotionalV3World) (newBT newSS newDS toRes : Nat)
    (hInv : GlobalInv s)
    (hStep : stepPrimeCash s (.accruePrimeInterest newBT newSS newDS toRes) = .ok s') :
    GlobalInv s' ∧ s'.lastAccrueTime = newBT ∧ s'.supplyScalar ≥ s.supplyScalar ∧
    s'.debtScalar ≥ s.debtScalar ∧ s'.lastTotalUnderlyingValue = s'.actualUnderlyingBal ∧
    s'.totalPrimeDebt = s.totalPrimeDebt ∧ s'.userVaultShares = s.userVaultShares := by
  have hInv' := stepPrimeCash_preserves_inv s (.accruePrimeInterest newBT newSS newDS toRes) s' hInv hStep
  unfold stepPrimeCash at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨hMono, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hMono
  exact ⟨hInv', rfl, hMono.1, hMono.2, rfl, rfl, rfl⟩

/-- **Cross-Protocol Seam (`notional_v3_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop125`. -/
abbrev notional_v3_cross_protocol_seam := counterexample_notional_v3_holdings_haircut_accrual_dos

end Evm.Protocols.NotionalV3
