/-
  Evm/Protocols/YearnV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Yearn Finance V3 (`VaultV3.vy`)

  Exports `YearnV3CallSpec` (pinned to `HardforkConfig.cancun`) and `yearnv3_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet, Vyper 0.3.10 `API_VERSION = "3.1.1"`).
    - Token Risk (`TokenRiskProfile`): Yearn V3 Vault shares (`VaultV3.vy`, `VaultFactory.vy:12-13`) are
      immutable EIP-1167 clones (`isUpgradeable := false`, `isRebasing := false`, `feeBps := 0`),
      classified `tier2BlacklistOrPausable` due to `setPaused` (`L1824`) & transfer/withdraw hooks (`L259-263`).
    - Reentrancy Boundary: shared `@nonreentrant("lock")` protects `deposit`, `mint`, `withdraw`,
      `redeem`, `transfer`, `transferFrom`, `process_report`, `update_debt`, and `buy_debt` (`L1696-1966`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.YearnV3.Global

namespace Evm.Protocols.YearnV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Yearn V3 Vault ERC-4626 share token (`VaultV3.vy`, `VaultFactory.vy:12-13`). -/
def specYearnV3Vault : TokenSpec :=
  { tokenAddr := addr 0x7E48
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Yearn Finance V3 (`VaultV3.vy`). -/
structure YearnV3CallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  vaultToken            : TokenSpec      := specYearnV3Vault
  vaultRiskTier         : RiskTier       := classifyToken specYearnV3Vault
  hasReentrancyGuard    : Bool           := true  -- `@nonreentrant("lock")` (`VaultV3.vy:1696-1966`)
  immediateLossCut      : Bool           := true  -- `_process_report` loss cuts `total_debt` immediately (`L1300-1304`)
  illiquidQueueRevert   : Bool           := true  -- `_redeem` reverts `"insufficient assets in vault"` (`L922`)
  profitUnlockSmoothing : Bool           := true  -- `_unlocked_shares` linear unlock (`L423-441`)
  deriving DecidableEq, Repr

def canonicalYearnV3Spec : YearnV3CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; Yearn V3 Vault clone is immutable (`isUpgradeable = false`)
    and `tier2BlacklistOrPausable` (pausable + hook-gated). -/
theorem yearnv3_callspec_risk_profile :
    canonicalYearnV3Spec.hardfork = HardforkConfig.cancun ∧
    canonicalYearnV3Spec.vaultToken.flags.isRebasing = false ∧
    canonicalYearnV3Spec.vaultToken.flags.isUpgradeable = false ∧
    canonicalYearnV3Spec.vaultToken.flags.hasBlacklist = true ∧
    canonicalYearnV3Spec.vaultRiskTier = .tier2BlacklistOrPausable ∧
    canonicalYearnV3Spec.hasReentrancyGuard = true ∧
    canonicalYearnV3Spec.immediateLossCut = true ∧
    canonicalYearnV3Spec.illiquidQueueRevert = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Preserves `YearnV3GlobalInv`, `totalDebt`, `lockedProfitShares`, `strat1Debt`, `strat2Debt`,
    and `asset`, while increasing `totalIdle` by `deliveredAmount s.asset assets`. -/
theorem yearnv3_deposit_hoare_spec (s s' : YearnV3World) (caller : YearnAccount) (assets : Nat)
    (hInv : YearnV3GlobalInv s)
    (hStep : stepUser s (.deposit caller assets) = .ok s') :
    YearnV3GlobalInv s' ∧
    s'.totalDebt = s.totalDebt ∧
    s'.lockedProfitShares = s.lockedProfitShares ∧
    s'.strat1Debt = s.strat1Debt ∧
    s'.strat2Debt = s.strat2Debt ∧
    s'.asset = s.asset ∧
    s'.totalIdle = s.totalIdle + deliveredAmount s.asset assets := by
  have hInv' := stepUser_preserves_inv s (.deposit caller assets) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    Immediate strategy loss haircut (`process_report`) + illiquid debt withdrawal revert (`withdraw`). -/
theorem yearnv3_cross_protocol_seam :
    ∃ sLoss,
      YearnV3GlobalInv witnessYearnV3State ∧
      totalAssets witnessYearnV3State = 100 * WAD ∧
      stepStrategyReport witnessYearnV3State (.processReport .strat1 (50 * WAD)) = .ok sLoss ∧
      YearnV3GlobalInv sLoss ∧
      totalAssets sLoss = 70 * WAD ∧
      totalAssets sLoss < totalAssets witnessYearnV3State ∧
      sLoss.totalIdle < 50 * WAD ∧
      stepUser sLoss (.withdraw .alice (50 * WAD)) = .error (.Revert "insufficient assets in vault") :=
  counterexample_yearnv3_strategy_loss_and_illiquidity_seam

end Evm.Protocols.YearnV3
