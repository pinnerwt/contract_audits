/-
  Evm/Protocols/Obol/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Obol Network

  Exports `ObolCallSpec` (pinned to `HardforkConfig.cancun`), exact ETH conservation
  Hoare triples, and native-ETH (`specWeth`, `tier0Safe`) classification for cross-protocol
  composition in `Evm.Ecosystem.CrossProtocol`.
-/

import Evm.Hardforks
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Obol.Global

namespace Evm.Protocols.Obol

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Obol Network mainnet deployment hardfork (`pragma solidity 0.8.19`, Cancun). -/
def obolHardfork : HardforkConfig := HardforkConfig.cancun

/-- OWR / OVM distribute native ETH (modeled via `specWeth`: exact delivery, `tier0Safe`). -/
theorem obol_eth_is_tier0Safe : classifyToken specWeth = .tier0Safe := rfl

/-- **Reward Flow Precondition**: available funds exceed remaining unrecovered principal. -/
def rewardSurplusPre (w : ObolWorld) : Prop :=
  w.reentrancyLocked = false ∧
  w.actualEthBal ≥ w.fundsPendingWithdrawal ∧
  w.actualEthBal - w.fundsPendingWithdrawal ≤ MAX_UINT128 ∧
  w.actualEthBal - w.fundsPendingWithdrawal > w.principalThreshold - w.claimedPrincipalFunds

/-- Caller-facing specification bundle for `Evm.Ecosystem.CrossProtocol`. -/
structure ObolCallSpec where
  hardfork          : HardforkConfig   := obolHardfork
  tokenSpec         : TokenSpec        := specWeth
  tokenTier         : RiskTier         := classifyToken specWeth
  reentrancyGuarded : Bool             := true  -- `ObolValidatorManager.sol:16,189,194`
  solvencyInv       : ObolWorld → Prop := ObolInv
  rewardFlowPre     : ObolWorld → Prop := rewardSurplusPre

def canonicalObolCallSpec : ObolCallSpec := {}

/-- **ETH Receive Postcondition & Frame Condition** (`OWR:140-142`, `OVM:111`):
    Receiving `amount` ETH preserves `ObolInv`, increases `actualEthBal` and `totalReceived`,
    and leaves `principalThreshold`, `distributedPrincipal`, and `distributedReward` unchanged. -/
theorem receiveEth_hoare_spec (w w' : ObolWorld) (amount : Nat)
    (hInv : ObolInv w) (hStep : stepDeposit w (.receiveEth amount) = .ok w') :
    ObolInv w' ∧
    w'.actualEthBal = w.actualEthBal + amount ∧
    w'.totalReceived = w.totalReceived + amount ∧
    w'.principalThreshold = w.principalThreshold ∧
    w'.distributedPrincipal = w.distributedPrincipal ∧
    w'.distributedReward = w.distributedReward := by
  have hInv' := stepDeposit_preserves_inv w (.receiveEth amount) w' hInv hStep
  unfold stepDeposit at hStep
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Distribute Push Postcondition & Frame Condition** (`OWR:146-148, 235-302`):
    A successful `distributePush` preserves `ObolInv`, empties all non-pending ETH
    (`w'.actualEthBal = w.fundsPendingWithdrawal`), and leaves `totalReceived`,
    `principalThreshold`, and `validatorCount` unchanged. -/
theorem distributePush_hoare_spec (w w' : ObolWorld)
    (hInv : ObolInv w) (hStep : stepDistribute w .distributePush = .ok w') :
    ObolInv w' ∧
    w'.actualEthBal = w.fundsPendingWithdrawal ∧
    w'.totalReceived = w.totalReceived ∧
    w'.principalThreshold = w.principalThreshold ∧
    w'.validatorCount = w.validatorCount := by
  have hInv' := stepDistribute_preserves_inv w .distributePush w' hInv hStep
  unfold stepDistribute at hStep
  rcases ite_err_eq_ok hStep with ⟨_, h1⟩
  rcases ite_err_eq_ok h1 with ⟨hBalGe, h2⟩
  dsimp only at h2
  rcases ite_err_eq_ok h2 with ⟨_, hOk⟩
  have hProps := computeWaterfall_props w (w.actualEthBal - w.fundsPendingWithdrawal)
  generalize hWf : computeWaterfall w (w.actualEthBal - w.fundsPendingWithdrawal) = pr at hOk hProps
  rcases pr with ⟨pPay, rPay⟩
  dsimp only at hOk hProps
  injection hOk with hEq; subst hEq
  dsimp only
  exact ⟨hInv', by omega, rfl, rfl, rfl⟩

/-- **Composed CallSpec Soundness Theorem** for `Evm.Ecosystem.CrossProtocol`. -/
theorem obol_callSpec_sound :
    canonicalObolCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalObolCallSpec.tokenTier = .tier0Safe ∧
    (∀ w, Reachable obolSystem w → canonicalObolCallSpec.solvencyInv w) :=
  ⟨rfl, rfl, obol_waterfall_conservation_inductive⟩

end Evm.Protocols.Obol
