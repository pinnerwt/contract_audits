/-
  Evm/Protocols/SsvNetwork/Global.lean — Formal Verification of SSV Network Clusters
  Sources: `SSVClusters.sol`, `SSVValidators.sol`, `ClusterLib.sol`, `ProtocolLib.sol`, `OperatorLib.sol`.
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.SsvNetwork

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Mirrors `ISSVNetworkCore.Cluster` (`ClusterLib.sol:172-183`). -/
structure ClusterState where
  validatorCount  : Nat
  networkFeeIndex : Nat
  index           : Nat
  active          : Bool
  balance         : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Multi-account SSV Network world state (contract vault + owner + permissionless liquidator). -/
structure SsvWorld where
  cluster                      : ClusterState
  clusterOwner                 : Address
  networkFee                   : Nat   -- `sp.networkFee`
  operatorFee                  : Nat   -- aggregate operator fee (`burnRate`)
  currentNetworkFeeIndex       : Nat   -- `ProtocolLib.currentNetworkFeeIndexSSV` (`ProtocolLib.sol:31-33`)
  currentOperatorIndex         : Nat   -- `OperatorLib.updateSnapshotSSV` (`OperatorLib.sol:27-33`)
  liquidationThresholdPeriod   : Nat   -- `minimumBlocksBeforeLiquidation` (`ClusterLib.sol:44`)
  minimumLiquidationCollateral : Nat   -- `minimumLiquidationCollateral` (`ClusterLib.sol:45`)
  blockNumber                  : Nat
  actualSsvBalance             : Nat   -- actual SSV/ETH token balance held by SSVNetwork
  ownerSsvBalance              : Nat
  liquidatorSsvBalance         : Nat
  reentrancyLocked             : Bool := false  -- `SSVReentrancyGuardLib.sol:23-34`
  deriving DecidableEq, Repr, Inhabited

/-- Per-block cluster burn rate: `(operatorFee + networkFee) * validatorCount`. -/
@[inline] def clusterBurnRate (w : SsvWorld) (c : ClusterState) : Nat :=
  (w.operatorFee + w.networkFee) * c.validatorCount

/-- Liquidation threshold (`ClusterLib.sol:48-53`): `max(burnRate * period, minCollateral)`. -/
@[inline] def liquidationThreshold (w : SsvWorld) (c : ClusterState) : Nat :=
  max (clusterBurnRate w c * w.liquidationThresholdPeriod) w.minimumLiquidationCollateral

/-- Verbatim `ClusterLib.updateBalanceSSV` (`ClusterLib.sol:21-29`) & `updateClusterData` (`156-165`). -/
def updateBalance (c : ClusterState) (newIndex newNetFeeIndex : Nat) : ClusterState :=
  let usage := ((newIndex - c.index) + (newNetFeeIndex - c.networkFeeIndex)) * c.validatorCount
  let newBal := if usage > c.balance then 0 else c.balance - usage
  { c with balance := newBal, index := newIndex, networkFeeIndex := newNetFeeIndex }

theorem updateBalance_le (c : ClusterState) (newIndex newNetFeeIndex : Nat) :
    (updateBalance c newIndex newNetFeeIndex).balance ≤ c.balance := by
  unfold updateBalance; dsimp only; split <;> omega

/-- Verbatim `ClusterLib.isLiquidatable` (`ClusterLib.sol:40-55`). -/
def isLiquidatable (w : SsvWorld) (c : ClusterState) : Bool :=
  if c.validatorCount == 0 then false
  else decide (c.balance < liquidationThreshold w c)

theorem isLiquidatable_iff (w : SsvWorld) (c : ClusterState) :
    isLiquidatable w c = true ↔
      c.validatorCount ≠ 0 ∧ c.balance < liquidationThreshold w c := by
  unfold isLiquidatable
  cases hv : (c.validatorCount == 0)
  · have hne : c.validatorCount ≠ 0 := by simpa using hv
    simp [hne]
  · have heq : c.validatorCount = 0 := by simpa using hv
    simp [heq]

/-- Subsystem A: Cluster owner actions (`SSVClusters.sol:129-254`). -/
inductive ClusterAction where
  | deposit    (amount : Nat)
  | withdraw   (caller : Address) (amount : Nat)
  | reactivate (caller : Address) (amount : Nat)
  deriving DecidableEq, Repr

/-- Subsystem B: Block progression, operator fee updates, and permissionless liquidation. -/
inductive ProtocolAction where
  | advanceBlocks     (deltaBlocks : Nat)
  | updateOperatorFee (newFee : Nat)
  | liquidate         (caller : Address)
  deriving DecidableEq, Repr

/-- Raw transition for Subsystem A (`SSVClusters.sol:186-201`, `206-254`, `129-181`). -/
def stepCluster (w : SsvWorld) (act : ClusterAction) : RuntimeResult SsvWorld :=
  match act with
  | .deposit amount =>
      -- `SSVClusters.sol:186-201`: adds deposited funds to cluster and contract balance.
      if w.ownerSsvBalance < amount then .error .InsufficientBalance
      else .ok { w with
        cluster          := { w.cluster with balance := w.cluster.balance + amount }
        actualSsvBalance := w.actualSsvBalance + amount
        ownerSsvBalance  := w.ownerSsvBalance - amount }
  | .withdraw caller amount =>
      -- `SSVClusters.sol:206-254`: `nonReentrant`, owner-only, settles fees if active,
      -- enforces `balance ≥ amount` and `!isLiquidatable` post-withdrawal.
      if w.reentrancyLocked then .error .ReentrancyGuard
      else if caller != w.clusterOwner then .error .Unauthorized
      else
        let c1 := if w.cluster.active then
                    updateBalance w.cluster w.currentOperatorIndex w.currentNetworkFeeIndex
                  else w.cluster
        if c1.balance < amount then .error .InsufficientBalance
        else
          let c2 := { c1 with balance := c1.balance - amount }
          if c2.active && (c2.validatorCount != 0) && isLiquidatable w c2 then
            .error .InsufficientBalance
          else if w.actualSsvBalance < amount then
            .error .InsufficientBalance
          else .ok { w with
            cluster          := c2
            actualSsvBalance := w.actualSsvBalance - amount
            ownerSsvBalance  := w.ownerSsvBalance + amount }
  | .reactivate caller amount =>
      -- `SSVClusters.sol:129-181`: `nonReentrant`, owner-only, requires `!cluster.active`,
      -- adds `amount`, resets indexes, requires `!isLiquidatable`.
      if w.reentrancyLocked then .error .ReentrancyGuard
      else if caller != w.clusterOwner then .error .Unauthorized
      else if w.cluster.active then .error (.Revert "ClusterAlreadyEnabled")
      else if w.ownerSsvBalance < amount then .error .InsufficientBalance
      else
        let c1 : ClusterState := {
          w.cluster with
          balance         := w.cluster.balance + amount
          active          := true
          index           := w.currentOperatorIndex
          networkFeeIndex := w.currentNetworkFeeIndex
        }
        if isLiquidatable w c1 then .error .InsufficientBalance
        else .ok { w with
          cluster          := c1
          actualSsvBalance := w.actualSsvBalance + amount
          ownerSsvBalance  := w.ownerSsvBalance - amount }

/-- Raw transition for Subsystem B (`ProtocolLib.sol:31-33`, `OperatorLib.sol:27-33`, `SSVClusters.sol:70-124`). -/
def stepProtocol (w : SsvWorld) (act : ProtocolAction) : RuntimeResult SsvWorld :=
  match act with
  | .advanceBlocks deltaBlocks =>
      -- `ProtocolLib.sol:31-33` & `OperatorLib.sol:27-33`: indexes accrue linearly per block.
      .ok { w with
        blockNumber            := w.blockNumber + deltaBlocks
        currentNetworkFeeIndex := w.currentNetworkFeeIndex + deltaBlocks * w.networkFee
        currentOperatorIndex   := w.currentOperatorIndex + deltaBlocks * w.operatorFee }
  | .updateOperatorFee newFee =>
      -- Operator updates per-block fee rate (`SSVOperators.sol:executeOperatorFee`).
      .ok { w with operatorFee := newFee }
  | .liquidate caller =>
      -- `SSVClusters.sol:70-124` (`liquidateSSV`) & `SSVClusters.sol:31-65, 559-620` (`liquidate`):
      -- `nonReentrant`, `validateClusterIsNotLiquidated` (`ClusterLib.sol:118-120`),
      -- settles balance, checks `caller == owner || isLiquidatable`, zeros cluster and pays caller.
      if w.reentrancyLocked then .error .ReentrancyGuard
      else if !w.cluster.active then .error (.Revert "ClusterIsLiquidated")
      else
        let c1 := updateBalance w.cluster w.currentOperatorIndex w.currentNetworkFeeIndex
        if (caller != w.clusterOwner) && !isLiquidatable w c1 then
          .error .UnhealthyPosition
        else
          let seized := c1.balance
          if w.actualSsvBalance < seized then .error .InsufficientBalance
          else
            let c2 : ClusterState := {
              c1 with
              balance         := 0
              index           := 0
              networkFeeIndex := 0
              active          := false
            }
            .ok { w with
              cluster              := c2
              actualSsvBalance     := w.actualSsvBalance - seized
              liquidatorSsvBalance := w.liquidatorSsvBalance + seized }

/-! ### Global Solvency Invariant & Wrapper-Free Composition -/

/-- **Cluster Balance Solvency**: The SSVNetwork contract always holds at least enough
    actual tokens to cover the cluster's accounted balance (`actualSsvBalance ≥ cluster.balance`). -/
def SsvInv (w : SsvWorld) : Prop :=
  w.actualSsvBalance ≥ w.cluster.balance

def ssvInit (w : SsvWorld) : Prop :=
  w.actualSsvBalance ≥ w.cluster.balance ∧ w.reentrancyLocked = false

/-- Composed SSV Network transition system (zero wrapper guards). -/
abbrev SsvAction := Action2 ClusterAction ProtocolAction

def ssvSystem : EvmSystem SsvWorld SsvAction :=
  compose2 ssvInit stepCluster stepProtocol

theorem stepCluster_preserves_inv (w : SsvWorld) (a : ClusterAction) (w' : SsvWorld)
    (hInv : SsvInv w) (hStep : stepCluster w a = .ok w') : SsvInv w' := by
  unfold SsvInv at *
  cases a with
  | deposit amount =>
      unfold stepCluster at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; dsimp only; omega
  | withdraw caller amount =>
      unfold stepCluster at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩
      rcases ite_err_eq_ok h1 with ⟨_, h2⟩
      dsimp only at h2
      rcases ite_err_eq_ok h2 with ⟨hBalGe, h3⟩
      rcases ite_err_eq_ok h3 with ⟨_, h4⟩
      rcases ite_err_eq_ok h4 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; dsimp only
      have hUpd : (if w.cluster.active then
                     updateBalance w.cluster w.currentOperatorIndex w.currentNetworkFeeIndex
                   else w.cluster).balance ≤ w.cluster.balance := by
        split
        · exact updateBalance_le _ _ _
        · exact Nat.le_refl _
      omega
  | reactivate caller amount =>
      unfold stepCluster at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩
      rcases ite_err_eq_ok h1 with ⟨_, h2⟩
      rcases ite_err_eq_ok h2 with ⟨_, h3⟩
      rcases ite_err_eq_ok h3 with ⟨_, h4⟩
      dsimp only at h4
      rcases ite_err_eq_ok h4 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; dsimp only; omega

theorem stepProtocol_preserves_inv (w : SsvWorld) (a : ProtocolAction) (w' : SsvWorld)
    (hInv : SsvInv w) (hStep : stepProtocol w a = .ok w') : SsvInv w' := by
  unfold SsvInv at *
  cases a with
  | advanceBlocks deltaBlocks =>
      unfold stepProtocol at hStep
      injection hStep with hEq; subst hEq; exact hInv
  | updateOperatorFee newFee =>
      unfold stepProtocol at hStep
      injection hStep with hEq; subst hEq; exact hInv
  | liquidate caller =>
      unfold stepProtocol at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩
      rcases ite_err_eq_ok h1 with ⟨_, h2⟩
      dsimp only at h2
      rcases ite_err_eq_ok h2 with ⟨_, h3⟩
      rcases ite_err_eq_ok h3 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; dsimp only; omega

/-- **Theorem (SSV Cluster Balance Solvency)**:
    Across any finite sequence of interleaved cluster and protocol actions,
    `actualSsvBalance ≥ cluster.balance` is inductively preserved. -/
theorem ssv_solvency_inductive :
    ∀ w, Reachable ssvSystem w → SsvInv w :=
  compose2_inductive_invariant ssvInit SsvInv stepCluster stepProtocol
    (fun _ h => h.1) stepCluster_preserves_inv stepProtocol_preserves_inv

/-! ### Machine-Checked Counterexample: Liquidation Runway & Operator Fee Hike Seam -/

def ownerAddr      : Address := addr 0x1111
def liquidatorAddr : Address := addr 0xBEEF

def healthyClusterWorld : SsvWorld := {
  cluster                      := { validatorCount := 1, networkFeeIndex := 0, index := 0, active := true, balance := 1000 }
  clusterOwner                 := ownerAddr
  networkFee                   := 1
  operatorFee                  := 1
  currentNetworkFeeIndex       := 0
  currentOperatorIndex         := 0
  liquidationThresholdPeriod   := 500
  minimumLiquidationCollateral := 100
  blockNumber                  := 100
  actualSsvBalance             := 1000
  ownerSsvBalance              := 0
  liquidatorSsvBalance         := 0
  reentrancyLocked             := false
}

/-- **Counterexample Theorem (Liquidation Runway Threshold & Operator Fee Hike Seam)**:
    Starting from `healthyClusterWorld` (`isLiquidatable = false`, `ssvInit` holds):
      (1) **Block Progression Seam**: `advanceBlocks 1` drops effective balance to `998 < 1000`,
          letting a permissionless `liquidator ≠ owner` seize all `998` tokens (`active = false`).
      (2) **Operator Fee Hike Seam**: `updateOperatorFee 2` raises threshold to `1500 > 1000`
          at the same block, letting a permissionless `liquidator ≠ owner` seize all `1000`
          tokens immediately (`active = false`), halting validator duties. -/
theorem counterexample_ssv_liquidation_on_fee_or_time_runway :
    ssvInit healthyClusterWorld ∧
    isLiquidatable healthyClusterWorld healthyClusterWorld.cluster = false ∧
    liquidatorAddr ≠ healthyClusterWorld.clusterOwner ∧
    (∃ w1 w2,
      stepProtocol healthyClusterWorld (.advanceBlocks 1) = .ok w1 ∧
      stepProtocol w1 (.liquidate liquidatorAddr) = .ok w2 ∧
      w2.cluster.active = false ∧
      w2.cluster.balance = 0 ∧
      w2.liquidatorSsvBalance = 998) ∧
    (∃ w1' w2',
      stepProtocol healthyClusterWorld (.updateOperatorFee 2) = .ok w1' ∧
      stepProtocol w1' (.liquidate liquidatorAddr) = .ok w2' ∧
      w2'.cluster.active = false ∧
      w2'.cluster.balance = 0 ∧
      w2'.liquidatorSsvBalance = 1000) := by
  refine ⟨⟨by decide, rfl⟩, by decide, by decide, ?_, ?_⟩
  · let w1 : SsvWorld := { healthyClusterWorld with
      blockNumber := 101, currentNetworkFeeIndex := 1, currentOperatorIndex := 1 }
    let w2 : SsvWorld := { w1 with
      cluster := { w1.cluster with balance := 0, index := 0, networkFeeIndex := 0, active := false }
      actualSsvBalance := 2, liquidatorSsvBalance := 998 }
    refine ⟨w1, w2, rfl, ?_, rfl, rfl, rfl⟩
    simp [stepProtocol, updateBalance, isLiquidatable, liquidationThreshold,
          clusterBurnRate, healthyClusterWorld, ownerAddr, liquidatorAddr, w1, w2]
  · let w1' : SsvWorld := { healthyClusterWorld with operatorFee := 2 }
    let w2' : SsvWorld := { w1' with
      cluster := { w1'.cluster with balance := 0, index := 0, networkFeeIndex := 0, active := false }
      actualSsvBalance := 0, liquidatorSsvBalance := 1000 }
    refine ⟨w1', w2', rfl, ?_, rfl, rfl, rfl⟩
    simp [stepProtocol, updateBalance, isLiquidatable, liquidationThreshold,
          clusterBurnRate, healthyClusterWorld, ownerAddr, liquidatorAddr, w1', w2']

end Evm.Protocols.SsvNetwork
