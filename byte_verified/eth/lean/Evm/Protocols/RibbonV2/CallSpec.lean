/-
  Evm/Protocols/RibbonV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Ribbon V2 Option Vaults
  Exports `RibbonV2CallSpec` (`HardforkConfig.cancun`), `ribbon_v2_callspec_risk_profile`, and
  `ribbon_v2_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop165`:
    - `RibbonThetaVault` (`RibbonThetaVault.sol:22-27`) is an upgradeable proxy (`tier4UpgradeableAdmin`)
      with `nonReentrant` on `deposit`/`depositFor`/`initiateWithdraw`/`completeWithdraw`/`rollToNextOption`
      (`RibbonVault.sol:315, 336`, `RibbonThetaVault.sol:333, 343, 426`), while `pausePosition` (`L543`) omits `nonReentrant`.
    - Round-based withdrawal lock (`RibbonVault.sol:454`), keeper-controlled option selling (`L426`),
      ITM expiry `pricePerShare` drawdown, and `ShareMath.assetToShares` (`ShareMath.sol:22`) zero-share rounding.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.RibbonV2.Global

namespace Evm.Protocols.RibbonV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Ribbon V2 `rTHETA` vault share token (`RibbonThetaVault.sol:22-27` upgradeable proxy). -/
def specRibbonV2Vault : TokenSpec :=
  { tokenAddr := addr 0x2575
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Ribbon V2 (`RibbonVault.sol` + `RibbonThetaVault.sol`). -/
structure RibbonV2CallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  vaultToken                 : TokenSpec      := specRibbonV2Vault
  vaultRiskTier              : RiskTier       := classifyToken specRibbonV2Vault
  coreOpsNonReentrant        : Bool           := true   -- `nonReentrant` on deposit/withdraw/roll (`L315, 333, 426`)
  pausePositionNonReentrant  : Bool           := false  -- `pausePosition` omits `nonReentrant` (`RibbonThetaVault.sol:543`)
  roundLockedWithdrawals     : Bool           := true   -- `withdrawalRound < vaultState.round` (`RibbonVault.sol:454`)
  keeperControlledOptionRoll : Bool           := true   -- `rollToNextOption` is `onlyKeeper` (`RibbonThetaVault.sol:426`)
  itmExpiryDrawdownPossible  : Bool           := true   -- Opyn ITM short settlement reduces `roundPricePerShare`
  zeroShareDustRounding      : Bool           := true   -- `ShareMath.assetToShares` truncates down (`ShareMath.sol:22`)
  deriving DecidableEq, Repr

def canonicalRibbonV2Spec : RibbonV2CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `rTHETA` is an upgradeable proxy (`tier4UpgradeableAdmin`). -/
theorem ribbon_v2_callspec_risk_profile :
    canonicalRibbonV2Spec.hardfork = HardforkConfig.cancun ∧
    canonicalRibbonV2Spec.vaultToken.flags.isRebasing = false ∧
    canonicalRibbonV2Spec.vaultToken.flags.isUpgradeable = true ∧
    canonicalRibbonV2Spec.vaultRiskTier = .tier4UpgradeableAdmin ∧
    canonicalRibbonV2Spec.coreOpsNonReentrant = true ∧
    canonicalRibbonV2Spec.pausePositionNonReentrant = false ∧
    canonicalRibbonV2Spec.roundLockedWithdrawals = true ∧
    canonicalRibbonV2Spec.keeperControlledOptionRoll = true ∧
    canonicalRibbonV2Spec.itmExpiryDrawdownPossible = true ∧
    canonicalRibbonV2Spec.zeroShareDustRounding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `depositFor`)**:
    Preserves `RibbonV2GlobalInv`, `round`, `lockedAmount`, `totalSupply`, `queuedWithdrawShares`,
    `lastQueuedWithdrawAmount`, and `asset`, while increasing `totalPending` and `idleBalance` by `amount`. -/
theorem ribbon_v2_deposit_hoare_spec (s s' : RibbonV2World) (creditor : RibbonV2Account) (amount : Nat)
    (hInv : RibbonV2GlobalInv s) (hStep : stepUser s (.depositFor creditor amount) = .ok s') :
    RibbonV2GlobalInv s' ∧ amount > 0 ∧
    s'.round = s.round ∧ s'.lockedAmount = s.lockedAmount ∧
    s'.totalSupply = s.totalSupply ∧ s'.queuedWithdrawShares = s.queuedWithdrawShares ∧
    s'.lastQueuedWithdrawAmount = s.lastQueuedWithdrawAmount ∧ s'.asset = s.asset ∧
    s'.totalPending = s.totalPending + amount ∧ s'.idleBalance = s.idleBalance + amount := by
  have hInv' := stepUser_preserves_inv s (.depositFor creditor amount) s' hInv hStep
  have hFee : s.asset.flags.feeBps = 0 := hInv.2.2.2.2.2.2.1
  have hReb : s.asset.flags.isRebasing = false := hInv.2.2.2.2.2.2.2
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨hPos, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hPos' : amount > 0 := by simp at hPos; omega
  exact ⟨hInv', hPos', rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [deliveredAmount, hFee, hReb]⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    Locked-round withdrawal revert (`"Round not closed"`), ITM option expiry `pricePerShare` drawdown,
    and `ShareMath.assetToShares` zero-share dust rounding. -/
theorem ribbon_v2_cross_protocol_seam :
    ∃ sInit sClosed sRolled sDone,
      RibbonV2GlobalInv witnessRibbonState ∧
      stepUser witnessRibbonState (.initiateWithdraw .alice (50 * SHARE_SCALE)) = .ok sInit ∧
      stepUser sInit (.completeWithdraw .alice) = .error (.Revert "Round not closed") ∧
      stepKeeper sInit (.commitAndClose (60 * SHARE_SCALE)) = .ok sClosed ∧
      stepKeeper sClosed .rollToNextOption = .ok sRolled ∧
      sRolled.round = 2 ∧ sRolled.roundPps 1 = 6 * 10 ^ 17 ∧ sRolled.roundPps 1 < SHARE_SCALE ∧
      stepUser sRolled (.completeWithdraw .alice) = .ok sDone ∧
      sDone.idleBalance = 0 ∧ sDone.totalSupply = 50 * SHARE_SCALE ∧ assetToShares 1 (2 * SHARE_SCALE) = 0 :=
  counterexample_ribbon_v2_itm_drawdown_illiquidity_and_zero_share_seam

end Evm.Protocols.RibbonV2
