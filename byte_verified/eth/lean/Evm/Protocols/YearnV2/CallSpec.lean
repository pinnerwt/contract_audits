/-
  Evm/Protocols/YearnV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Yearn Finance V2 (`Vault.vy`)
  Exports `YearnV2CallSpec` (`HardforkConfig.cancun`), `yearn_v2_callspec_risk_profile`, and
  `yearn_v2_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`:
    - Vault shares (`Vault.vy`, `Registry.vy:164` `create_forwarder_to`) are immutable EIP-1167 clones
      classified `tier2BlacklistOrPausable` (`setEmergencyShutdown` `L538-563` halts `deposit` `L909`).
    - `@nonreentrant("withdraw")` protects `deposit` (`L876`) and `withdraw` (`L1029`), while
      `report` (`L1692`) and `transfer`/`transferFrom` (`L673, L692`) omit `@nonreentrant`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.YearnV2.Global

namespace Evm.Protocols.YearnV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Yearn V2 Vault share token (`Vault.vy`, `Registry.vy:164` EIP-1167 clone). -/
def specYearnV2Vault : TokenSpec :=
  { tokenAddr := addr 0x7A25
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Yearn Finance V2 (`Vault.vy`, API 0.4.6). -/
structure YearnV2CallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  vaultToken                  : TokenSpec      := specYearnV2Vault
  vaultRiskTier               : RiskTier       := classifyToken specYearnV2Vault
  depositWithdrawNonReentrant : Bool           := true   -- `@nonreentrant("withdraw")` (`Vault.vy:876, 1029`)
  reportNonReentrant          : Bool           := false  -- `report` omits `@nonreentrant` (`Vault.vy:1692`)
  immediateLossCut            : Bool           := true   -- `_reportLoss` cuts `totalDebt` immediately (`L1024-1025`)
  defaultMaxLossOneBps        : Bool           := true   -- `withdraw` default `maxLoss = 1` BPS (`L1033, L1155`)
  emergencyShutdownHaltsDep   : Bool           := true   -- `assert not self.emergencyShutdown` (`Vault.vy:909`)
  zeroVirtualShares           : Bool           := true   -- `_issueSharesForAmount` has no virtual offset (`L861`)
  deriving DecidableEq, Repr

def canonicalYearnV2Spec : YearnV2CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; Yearn V2 clone is immutable (`isUpgradeable = false`)
    and `tier2BlacklistOrPausable` (`setEmergencyShutdown` deposit halt). -/
theorem yearn_v2_callspec_risk_profile :
    canonicalYearnV2Spec.hardfork = HardforkConfig.cancun ∧
    canonicalYearnV2Spec.vaultToken.flags.isRebasing = false ∧
    canonicalYearnV2Spec.vaultToken.flags.isUpgradeable = false ∧
    canonicalYearnV2Spec.vaultToken.flags.hasBlacklist = true ∧
    canonicalYearnV2Spec.vaultRiskTier = .tier2BlacklistOrPausable ∧
    canonicalYearnV2Spec.depositWithdrawNonReentrant = true ∧
    canonicalYearnV2Spec.reportNonReentrant = false ∧
    canonicalYearnV2Spec.immediateLossCut = true ∧
    canonicalYearnV2Spec.defaultMaxLossOneBps = true ∧
    canonicalYearnV2Spec.emergencyShutdownHaltsDep = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Requires `emergencyShutdown = false`, preserves `YearnV2GlobalInv`, `totalDebt`, `lockedProfit`,
    `debtRatio`, `strat1Debt`, `strat2Debt`, and `asset`, while increasing `totalIdle` by `deliveredAmount`. -/
theorem yearn_v2_deposit_hoare_spec (s s' : YearnV2World) (caller : YearnV2Account) (amount : Nat)
    (hInv : YearnV2GlobalInv s)
    (hStep : stepUser s (.deposit caller amount) = .ok s') :
    YearnV2GlobalInv s' ∧ s.emergencyShutdown = false ∧
    s'.totalDebt = s.totalDebt ∧ s'.lockedProfit = s.lockedProfit ∧
    s'.debtRatio = s.debtRatio ∧ s'.strat1Debt = s.strat1Debt ∧
    s'.strat2Debt = s.strat2Debt ∧ s'.asset = s.asset ∧
    s'.totalIdle = s.totalIdle + deliveredAmount s.asset amount := by
  have hInv' := stepUser_preserves_inv s (.deposit caller amount) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨hNotShut, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', Bool.eq_false_iff.mpr hNotShut, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop145`)**:
    Strategy loss markdown (`report`), default `maxLoss = 1` BPS withdrawal revert (`withdraw`),
    and `emergencyShutdown` deposit halt (`setEmergencyShutdown`). -/
theorem yearn_v2_cross_protocol_seam :
    ∃ sLoss sShut,
      YearnV2GlobalInv witnessYearnV2State ∧ totalAssets witnessYearnV2State = 100 * WAD ∧
      stepStrategyGov witnessYearnV2State (.report .strat1 0 (20 * WAD) 0 0) = .ok sLoss ∧
      YearnV2GlobalInv sLoss ∧ totalAssets sLoss = 80 * WAD ∧
      pricePerShare sLoss < pricePerShare witnessYearnV2State ∧
      stepUser sLoss (.withdraw .alice (50 * WAD) 1) = .error (.Revert "maxLoss exceeded") ∧
      stepStrategyGov sLoss (.setEmergencyShutdown true) = .ok sShut ∧
      YearnV2GlobalInv sShut ∧
      stepUser sShut (.deposit .bob (10 * WAD)) = .error (.Revert "emergencyShutdown") :=
  counterexample_yearn_v2_loss_maxloss_and_shutdown_seam

end Evm.Protocols.YearnV2
