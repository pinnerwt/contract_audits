/-
  Evm/Protocols/Superfluid/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Superfluid

  Exports `SuperfluidCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop105`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `SuperToken` (`SuperToken.sol:39-43, 657-669`) is UUPS upgradeable with ERC-777/SuperApp
          callbacks and real-time streaming `balanceOf` (`tier4UpgradeableAdmin`).
    - Critical Solvency & Permissionless Liquidation Boundary:
        * `ConstantFlowAgreementV1._deleteFlow` (`:513-536, 1365-1435`) allows any caller to
          liquidate once `realtimeBalanceOf(sender, now) < 0`, seizing `depositBuffer`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Superfluid.Global

namespace Evm.Protocols.Superfluid

open Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Superfluid CFAv1 + SuperToken. -/
structure SuperfluidCallSpec where
  hardfork                        : HardforkConfig := HardforkConfig.cancun
  superToken                      : TokenSpec      := specSuperToken
  superTokenRiskTier              : RiskTier       := classifyToken specSuperToken
  hasRealtimeBalanceDecay         : Bool           := true
  permissionlessCriticalLiquidate : Bool           := true
  hasSuperAppCallbacks            : Bool           := true
  deriving DecidableEq, Repr

def canonicalSuperfluidSpec : SuperfluidCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Superfluid is pinned to `HardforkConfig.cancun`, `SuperToken` classifies as
    `tier4UpgradeableAdmin` (UUPS + ERC-777/SuperApp callbacks + streaming `balanceOf`),
    and real-time balance decay + permissionless critical liquidation boundaries are active. -/
theorem superfluid_callspec_risk_profile :
    canonicalSuperfluidSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSuperfluidSpec.superTokenRiskTier = .tier4UpgradeableAdmin ∧
    ¬isSafeErc20 canonicalSuperfluidSpec.superToken ∧
    canonicalSuperfluidSpec.hasRealtimeBalanceDecay = true ∧
    canonicalSuperfluidSpec.permissionlessCriticalLiquidate = true ∧
    canonicalSuperfluidSpec.hasSuperAppCallbacks = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro hSafe
  have hReb := hSafe.2.1
  simp [canonicalSuperfluidSpec, specSuperToken] at hReb

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `CFAv1.createFlow`)**:
    Under `SuperfluidGlobalInv s`, a successful `createFlow` preserves `SuperfluidGlobalInv`,
    activates the stream with `flowRate = rate`, and leaves settled balances unchanged. -/
theorem superfluid_create_flow_hoare_spec (s s' : SuperfluidWorld) (rate : Nat)
    (hInv : SuperfluidGlobalInv s)
    (hStep : stepFlow s (.createFlow rate) = .ok s') :
    SuperfluidGlobalInv s' ∧
    s'.activeFlow = true ∧
    s'.flowRate = rate ∧
    s'.senderBal = s.senderBal ∧
    s'.receiverBal = s.receiverBal ∧
    s'.liquidatorBal = s.liquidatorBal ∧
    s'.totalSupply = s.totalSupply := by
  have hInv' := stepFlow_preserves_inv s (.createFlow rate) s' hInv hStep
  simp only [stepFlow] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Critical Solvency & Liquidation Seam)**:
    Downstream protocols holding SuperTokens with outgoing CFAv1 streams MUST monitor
    `realtimeBalanceOf(account, now)`: mere passage of time pushes `availableBalance < 0`,
    exposing the stream to permissionless `deleteFlow` liquidation seizing `depositBuffer`. -/
theorem superfluid_cross_protocol_seam :
    ∃ s1 s2,
      senderRealtimeBalance witnessSuperfluidState ≥ 0 ∧
      stepFlow witnessSuperfluidState (.advanceTime 6000) = .ok s1 ∧
      senderRealtimeBalance s1 < 0 ∧
      stepLiquidate s1 .deleteFlowLiquidate = .ok s2 ∧
      SuperfluidGlobalInv s2 ∧
      s2.activeFlow = false ∧
      s2.depositBuffer = 0 ∧
      s2.senderBal = 0 ∧
      s2.liquidatorBal > witnessSuperfluidState.liquidatorBal :=
  counterexample_superfluid_critical_solvency_liquidation_seam

end Evm.Protocols.Superfluid
