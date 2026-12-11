/-
  Evm/Protocols/SsvNetwork/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for SSV Network

  Exports `SsvCallSpec` (pinned to `HardforkConfig.cancun`), the SSV cluster liveness
  precondition (`balance ≥ max(burnRate * liquidationThresholdPeriod, minimumLiquidationCollateral)`),
  and `specSsv` (`tier0Safe`) classification for cross-protocol composition in
  `Evm.Ecosystem.CrossProtocol`.
-/

import Evm.Hardforks
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SsvNetwork.Global

namespace Evm.Protocols.SsvNetwork

open Evm.Vm
open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-! ### Pinned Hardfork, Token Risk Classification & Cluster Liveness Precondition -/

/-- SSV Network mainnet deployment hardfork configuration (`pragma solidity 0.8.24`, Cancun). -/
def ssvHardfork : HardforkConfig := HardforkConfig.cancun

/-- SSV token risk classification (`SSVToken.sol:11-24`: immutable standard ERC-20, 0 fee, non-rebasing). -/
theorem ssv_token_is_tier0Safe : classifyToken specSsv = .tier0Safe := rfl

/-- **Cluster Liveness Precondition**:
    A cluster is protected against permissionless liquidation (and thus validator duty halt)
    when it is active, its fee indexes are synced, and its balance covers the liquidation threshold
    `max((operatorFee + networkFee) * validatorCount * liquidationThresholdPeriod, minimumLiquidationCollateral)`. -/
def clusterLivenessPre (w : SsvWorld) : Prop :=
  w.cluster.active = true ∧
  w.currentOperatorIndex = w.cluster.index ∧
  w.currentNetworkFeeIndex = w.cluster.networkFeeIndex ∧
  w.cluster.balance ≥ liquidationThreshold w w.cluster

/-- Caller-facing specification bundle for `Evm.Ecosystem.CrossProtocol`. -/
structure SsvCallSpec where
  hardfork          : HardforkConfig := ssvHardfork
  tokenSpec         : TokenSpec      := specSsv
  tokenTier         : RiskTier       := classifyToken specSsv
  reentrancyGuarded : Bool           := true  -- `SSVReentrancyGuard.sol:15-19`
  solvencyInv       : SsvWorld → Prop := SsvInv
  livenessPre       : SsvWorld → Prop := clusterLivenessPre

def canonicalSsvCallSpec : SsvCallSpec := {}

/-! ### Caller-Facing Hoare Triples & Frame Conditions -/

/-- **Deposit Postcondition & Frame Condition** (`SSVClusters.sol:186-201`):
    Depositing `amount` preserves `SsvInv`, increases `cluster.balance` by `amount`,
    and leaves `active`, `validatorCount`, and `liquidatorSsvBalance` unchanged. -/
theorem deposit_hoare_spec (w w' : SsvWorld) (amount : Nat)
    (hInv : SsvInv w)
    (hStep : stepCluster w (.deposit amount) = .ok w') :
    SsvInv w' ∧
    w'.cluster.balance = w.cluster.balance + amount ∧
    w'.cluster.active = w.cluster.active ∧
    w'.cluster.validatorCount = w.cluster.validatorCount ∧
    w'.liquidatorSsvBalance = w.liquidatorSsvBalance := by
  have hInv' := stepCluster_preserves_inv w (.deposit amount) w' hInv hStep
  unfold stepCluster at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hOk⟩
  injection hOk with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Liveness / Anti-Liquidation Guarantee** (`ClusterLib.sol:40-55`, `SSVClusters.sol:95-105`):
    Whenever `clusterLivenessPre w` holds (synced indexes and balance ≥ liquidation threshold),
    any permissionless third-party liquidator (`caller ≠ w.clusterOwner`) MUST revert! -/
theorem liquidate_reverts_when_live (w : SsvWorld) (caller : Address)
    (hUnlocked : w.reentrancyLocked = false)
    (hLive : clusterLivenessPre w)
    (hNonOwner : caller ≠ w.clusterOwner) :
    stepProtocol w (.liquidate caller) = .error .UnhealthyPosition := by
  rcases hLive with ⟨hAct, hOpIdx, hNetIdx, hGe⟩
  have hUpd : updateBalance w.cluster w.currentOperatorIndex w.currentNetworkFeeIndex = w.cluster := by
    unfold updateBalance
    simp [hOpIdx, hNetIdx]
  have hNotLiq : isLiquidatable w w.cluster = false := by
    unfold isLiquidatable
    cases hv : (w.cluster.validatorCount == 0)
    · simp [Nat.not_lt.mpr hGe]
    · rfl
  unfold stepProtocol
  simp [hUnlocked, hAct, hUpd, hNotLiq, hNonOwner]

/-- **Composed CallSpec Soundness Theorem**:
    Bundles Cancun hardfork pinning, `tier0Safe` token classification, and inductive solvency
    for direct import into `Evm.Ecosystem.CrossProtocol`. -/
theorem ssv_callSpec_sound :
    canonicalSsvCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSsvCallSpec.tokenTier = .tier0Safe ∧
    (∀ w, Reachable ssvSystem w → canonicalSsvCallSpec.solvencyInv w) :=
  ⟨rfl, rfl, ssv_solvency_inductive⟩

end Evm.Protocols.SsvNetwork
