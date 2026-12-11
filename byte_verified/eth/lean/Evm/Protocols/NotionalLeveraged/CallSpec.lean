/-
  Evm/Protocols/NotionalLeveraged/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for
  Notional Leveraged Vaults (`BaseStrategyVault.sol` + `SingleSidedLPVaultBase.sol` + `TradingModule.sol`)
  Exports `NotionalLeveragedCallSpec`, `notional_leveraged_callspec_risk_profile`, and
  `notional_leveraged_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop165`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Solidity `0.8.24`, Mainnet & Arbitrum).
    - Token Risk: UUPS-upgradeable (`SingleSidedLPVaultBase.sol:39, 167-169`) + `emergencyExit` lock
      (`L46, 472-475, 512-528`) => `tier4UpgradeableAdmin`.
    - Reentrancy / Access: `onlyNotional` (`BaseStrategyVault.sol:46-49, 162-202`),
      `_checkReentrancyContext()` (`L157, 221`), `TradingModule` `tokenWhitelist` (`TradingModule.sol:136, 294-303`).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.NotionalLeveraged.Global
namespace Evm.Protocols.NotionalLeveraged
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def specNotionalLeveragedVault : TokenSpec :=
  { tokenAddr := addr 0x9071
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false, hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Notional Leveraged Vaults. -/
structure NotionalLeveragedCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  vaultToken              : TokenSpec      := specNotionalLeveragedVault
  vaultRiskTier           : RiskTier       := classifyToken specNotionalLeveragedVault
  onlyNotionalGated       : Bool           := true  -- `BaseStrategyVault.sol:46-49`
  hasReentrancyContext    : Bool           := true  -- `BaseStrategyVault.sol:157, 221`
  emergencyExitLocksVault : Bool           := true  -- `SingleSidedLPVaultBase.sol:472-475, 512-528`
  oracleDeviationRevert   : Bool           := true  -- `SingleSidedLPVaultBase.sol:393-397`
  deriving DecidableEq, Repr

def canonicalNotionalLeveragedSpec : NotionalLeveragedCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; UUPS-upgradeable & lockable => `tier4UpgradeableAdmin`. -/
theorem notional_leveraged_callspec_risk_profile :
    canonicalNotionalLeveragedSpec.hardfork = HardforkConfig.cancun ∧
    canonicalNotionalLeveragedSpec.vaultToken.flags.isRebasing = false ∧
    canonicalNotionalLeveragedSpec.vaultToken.flags.isUpgradeable = true ∧
    canonicalNotionalLeveragedSpec.vaultToken.flags.hasBlacklist = true ∧
    canonicalNotionalLeveragedSpec.vaultRiskTier = .tier4UpgradeableAdmin ∧
    canonicalNotionalLeveragedSpec.onlyNotionalGated = true ∧
    canonicalNotionalLeveragedSpec.hasReentrancyContext = true ∧
    canonicalNotionalLeveragedSpec.emergencyExitLocksVault = true ∧
    canonicalNotionalLeveragedSpec.oracleDeviationRevert = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `depositFromNotional`)**:
    Requires `caller = .notional` and `isLocked = false`; preserves `NotionalLeveragedGlobalInv`,
    `isLocked`, `vaultUnderlyingHeld`, `oraclePrice`, `spotPrice`, `underlyingAsset`, and increases `totalPoolClaim`. -/
theorem notional_leveraged_deposit_hoare_spec (s s' : NotionalLeveragedWorld)
    (caller : NlvCaller) (account : NlvAccount) (lpTokens : Nat)
    (hInv : NotionalLeveragedGlobalInv s)
    (hStep : stepNotional s (.depositFromNotional caller account lpTokens) = .ok s') :
    NotionalLeveragedGlobalInv s' ∧ caller = .notional ∧ s.isLocked = false ∧
    s'.isLocked = s.isLocked ∧ s'.vaultUnderlyingHeld = s.vaultUnderlyingHeld ∧
    s'.oraclePrice = s.oraclePrice ∧ s'.spotPrice = s.spotPrice ∧
    s'.underlyingAsset = s.underlyingAsset ∧ s'.totalPoolClaim = s.totalPoolClaim + lpTokens := by
  have hInv' := stepNotional_preserves_inv s (.depositFromNotional caller account lpTokens) s' hInv hStep
  simp only [stepNotional] at hStep
  rcases ite_err_eq_ok hStep with ⟨hNotional, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hUnlocked, hStep⟩
  have hCaller : caller = .notional := by cases caller <;> simp at hNotional <;> rfl
  have hLockF : s.isLocked = false := by cases h : s.isLocked <;> simp [h] at hUnlocked <;> rfl
  by_cases hZero : lpTokens = 0
  · simp only [hZero, beq_self_eq_true, ↓reduceIte] at hStep
    injection hStep with hEq; subst hEq; exact ⟨hInv', hCaller, hLockF, rfl, rfl, rfl, rfl, rfl, by omega⟩
  · have hNe : (lpTokens == 0) = false := beq_false_of_ne hZero
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    exact ⟨hInv', hCaller, hLockF, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    Oracle spot-price deviation revert + `emergencyExit` full-vault lockout seam. -/
theorem notional_leveraged_cross_protocol_seam :
    ∃ sDepeg sLocked,
      NotionalLeveragedGlobalInv witnessNlvState ∧
      stepVaultOps witnessNlvState (.updateSpotPrice (105 * 10 ^ 16)) = .ok sDepeg ∧
      convertStrategyToUnderlying sDepeg (50 * INTERNAL_TOKEN_PRECISION) = .error (.Revert "InvalidPrice") ∧
      stepNotional sDepeg (.redeemFromNotional .notional .alice (50 * INTERNAL_TOKEN_PRECISION)) = .error (.Revert "InvalidPrice") ∧
      stepVaultOps witnessNlvState (.emergencyExit .emergencyRole 0) = .ok sLocked ∧
      NotionalLeveragedGlobalInv sLocked ∧ sLocked.totalPoolClaim = 0 ∧ sLocked.isLocked = true ∧
      stepNotional sLocked (.redeemFromNotional .notional .alice (50 * INTERNAL_TOKEN_PRECISION)) = .error (.Revert "VaultLocked") ∧
      stepNotional sLocked (.depositFromNotional .notional .bob POOL_PRECISION) = .error (.Revert "VaultLocked") :=
  counterexample_emergency_exit_lockout_and_oracle_deviation_seam

end Evm.Protocols.NotionalLeveraged
