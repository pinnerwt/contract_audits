/-
  Evm/Protocols/PerpV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Perpetual Protocol V2 Curie
  Exports `PerpV2CallSpec` (`HardforkConfig.cancun`), `perp_v2_callspec_risk_profile`, and
  `perp_v2_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop165`:
    - `Vault.sol:34` & `ClearingHouse.sol:35-44` are upgradeable (`ReentrancyGuardUpgradeable`, `OwnerPausable`)
      settled in `USDC` (`specUsdc`, `tier4UpgradeableAdmin`: upgradeable + blacklistable).
    - `_transferTokenIn` (`Vault.sol:601-611`, `V_IBA`) rejects fee-on-transfer/deflationary tokens.
    - `Vault.withdraw` (`Vault.sol:188-192`) is `whenNotPaused nonReentrant`; `OwnerPausable.pause()` halts exits.
    - Underwater liquidation (`ClearingHouse.sol:655-663`, `Vault.sol:585-588`) can create negative `balance[IF]`
      inside `Vault` while IF capacity sits outside in `ifWalletBalance` (`InsuranceFund.sol:170-172`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.PerpV2.Global

namespace Evm.Protocols.PerpV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Perpetual Protocol V2 Curie (`Vault` + `ClearingHouse`). -/
structure PerpV2CallSpec where
  hardfork                      : HardforkConfig := HardforkConfig.cancun
  settlementToken               : TokenSpec      := specUsdc
  settlementRiskTier            : RiskTier       := classifyToken specUsdc
  vaultClearingHouseUpgradeable : Bool           := true   -- `ReentrancyGuardUpgradeable`, `OwnerPausable` (`Vault.sol:34`)
  depositWithdrawNonReentrant   : Bool           := true   -- `nonReentrant` (`Vault.sol:137, 192`, `ClearingHouse.sol:309, 402`)
  rejectsDeflationaryTokens     : Bool           := true   -- `V_IBA` exact delta check (`Vault.sol:610`)
  pausableHaltsWithdrawals      : Bool           := true   -- `whenNotPaused` on `withdraw` (`Vault.sol:191`)
  ifCapacityIncludesExtWallet   : Bool           := true   -- `InsuranceFund.getInsuranceFundCapacity` (`InsuranceFund.sol:170-172`)
  deriving DecidableEq, Repr

def canonicalPerpV2Spec : PerpV2CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `USDC` settlement token is `tier4UpgradeableAdmin`
    (`isUpgradeable = true`, `hasBlacklist = true`, `isRebasing = false`). -/
theorem perp_v2_callspec_risk_profile :
    canonicalPerpV2Spec.hardfork = HardforkConfig.cancun ∧
    canonicalPerpV2Spec.settlementToken.flags.isRebasing = false ∧
    canonicalPerpV2Spec.settlementToken.flags.isUpgradeable = true ∧
    canonicalPerpV2Spec.settlementToken.flags.hasBlacklist = true ∧
    canonicalPerpV2Spec.settlementRiskTier = .tier4UpgradeableAdmin ∧
    canonicalPerpV2Spec.vaultClearingHouseUpgradeable = true ∧
    canonicalPerpV2Spec.depositWithdrawNonReentrant = true ∧
    canonicalPerpV2Spec.rejectsDeflationaryTokens = true ∧
    canonicalPerpV2Spec.pausableHaltsWithdrawals = true ∧
    canonicalPerpV2Spec.ifCapacityIncludesExtWallet = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Vault.deposit`)**:
    Requires `!paused`, `amount > 0`, exact delivery (`V_IBA`), and `vaultActualBalance + amount ≤ cap`;
    preserves `PerpV2GlobalInv`, `owedPnl`, `posSize`, `openNotional`, `ifWalletBalance`, `markPrice`,
    and `paused`, while increasing `vaultActualBalance` by `amount`. -/
theorem perp_v2_deposit_hoare_spec (s s' : PerpV2World) (caller : PerpAccount) (amount : Nat)
    (hInv : PerpV2GlobalInv s)
    (hStep : stepVault s (.deposit caller amount) = .ok s') :
    PerpV2GlobalInv s' ∧ s.paused = false ∧
    s'.vaultActualBalance = s.vaultActualBalance + amount ∧
    s'.owedPnl = s.owedPnl ∧ s'.posSize = s.posSize ∧
    s'.openNotional = s.openNotional ∧ s'.ifWalletBalance = s.ifWalletBalance ∧
    s'.markPrice = s.markPrice ∧ s'.paused = s.paused := by
  have hInv' := stepVault_preserves_inv s (.deposit caller amount) s' hInv hStep
  simp only [stepVault] at hStep
  rcases ite_err_eq_ok hStep with ⟨hNotPaused, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', Bool.eq_false_iff.mpr hNotPaused, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    Underwater liquidation creates unrepaid `-71` bad debt on `balance[insuranceFund]` in `Vault`
    (draining vault solvency so a solvent trader's `withdraw` of `freeCollateral = 221` reverts
    with `.InsufficientBalance`), and `OwnerPausable.pause()` halts even a `1`-unit withdrawal. -/
theorem perp_v2_cross_protocol_seam :
    ∃ sLiq sClose sWd sPaused,
      PerpV2GlobalInv witnessPerpV2State ∧
      stepClearingHouse witnessPerpV2State (.liquidate .alice .liquidator) = .ok sLiq ∧
      PerpV2GlobalInv sLiq ∧ sLiq.balance .insuranceFund = -71 ∧
      stepClearingHouse sLiq (.tradeMatch .bob .liquidator 10 850 0 0) = .ok sClose ∧
      stepVault sClose (.withdraw .bob 250) = .ok sWd ∧
      freeCollateral sWd .liquidator = 221 ∧ sWd.vaultActualBalance = 150 ∧
      stepVault sWd (.withdraw .liquidator 221) = .error .InsufficientBalance ∧
      stepClearingHouse sWd (.setPaused true) = .ok sPaused ∧
      stepVault sPaused (.withdraw .liquidator 1) = .error .Paused :=
  counterexample_perp_v2_bad_debt_and_pause_seam

end Evm.Protocols.PerpV2
