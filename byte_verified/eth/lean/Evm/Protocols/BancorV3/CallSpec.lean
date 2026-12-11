/-
  Evm/Protocols/BancorV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Bancor V3
  Exports `BancorV3CallSpec` (pinned to `HardforkConfig.cancun`) and `bancorv3_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop125`.
  Source-verified (`BancorNetwork.sol:563-681`, `PendingWithdrawals.sol:146,230-310`,
  `PoolCollection.sol:638-777,1003-1230,1523-1608`, `PoolCollectionWithdrawal.sol:82-266`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.BancorV3.Global

namespace Evm.Protocols.BancorV3
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Bancor V3 (`BancorNetwork.sol` + `PoolCollection.sol`). -/
structure BancorV3CallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  baseTokenSpec         : TokenSpec      := specWeth
  riskTier              : RiskTier       := classifyToken specWeth
  nonReentrantGuard     : Bool           := true -- `nonReentrant` (`BancorNetwork.sol:554,573,590,606,669`)
  cooldownLockActive    : Bool           := true -- `lockDuration` (`PendingWithdrawals.sol:146,231`)
  ilDeficitHaircutRisk  : Bool           := true -- `defaultDeficit` pro-rata `vaultBal/stakedBalance` (`PoolCollectionWithdrawal.sol:107,245`)
  preservesStakeWithdraw : ∀ s a s', GlobalInv s → stepStakeWithdraw s a = .ok s' → GlobalInv s'
  preservesTradeDeficit  : ∀ s a s', GlobalInv s → stepTradeDeficit s a = .ok s' → GlobalInv s'
  preservesConservation  : ∀ s, Reachable bancorV3System s → GlobalInv s

def canonicalBancorV3CallSpec : BancorV3CallSpec where
  preservesStakeWithdraw := stepStakeWithdraw_preserves_inv
  preservesTradeDeficit  := stepTradeDeficit_preserves_inv
  preservesConservation  := bancorv3_share_conservation_inductive

/-- Canonical WETH pool: `HardforkConfig.cancun`, `tier0Safe` base asset, `nonReentrant` guard, & IL deficit flag. -/
theorem bancorv3_risk_classification :
    canonicalBancorV3CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalBancorV3CallSpec.hardfork ∧
    canonicalBancorV3CallSpec.riskTier = .tier0Safe ∧
    isSafeErc20 canonicalBancorV3CallSpec.baseTokenSpec ∧
    canonicalBancorV3CallSpec.nonReentrantGuard = true ∧
    canonicalBancorV3CallSpec.cooldownLockActive = true ∧
    canonicalBancorV3CallSpec.ilDeficitHaircutRisk = true :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`deposit`)**: preserves `GlobalInv`, increases `stakedBalance` by
    `amt` and `vaultBal` by `deliveredAmount`, and leaves `lockDuration`, `withdrawalFeeBps`,
    `tradingFeeBps`, `bntTradingLiq`, `baseTradingLiq`, `nowTs`, `locked`, `paused`, `token`,
    and `pendingShares` unchanged. -/
theorem bancorv3_deposit_call_spec (s s' : BancorV3World) (provider : Address) (amt : Nat)
    (hInv : GlobalInv s) (hStep : stepStakeWithdraw s (.deposit provider amt) = .ok s') :
    GlobalInv s' ∧
    s'.stakedBalance = s.stakedBalance + amt ∧
    s'.vaultBal = s.vaultBal + deliveredAmount s.token amt ∧
    s'.lockDuration = s.lockDuration ∧ s'.withdrawalFeeBps = s.withdrawalFeeBps ∧
    s'.tradingFeeBps = s.tradingFeeBps ∧ s'.bntTradingLiq = s.bntTradingLiq ∧
    s'.baseTradingLiq = s.baseTradingLiq ∧ s'.nowTs = s.nowTs ∧ s'.locked = s.locked ∧
    s'.paused = s.paused ∧ s'.token = s.token ∧ s'.pendingShares = s.pendingShares := by
  have hInv' := stepStakeWithdraw_preserves_inv s (.deposit provider amt) s' hInv hStep
  simp only [stepStakeWithdraw] at hStep; repeat (split at hStep; · contradiction)
  injection hStep with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy Boundary (`nonReentrant`, `BancorNetwork.sol:554,573,590,606,669`)**:
    While `locked = true`, all mutating entrypoints (`deposit`, `initWithdrawal`, `cancelWithdrawal`,
    `withdraw`, `tradeBySourceAmount`) revert with `ReentrancyGuardReentrantCall`. -/
theorem bancorv3_reentrancy_boundary (s : BancorV3World) (hLocked : s.locked = true) :
    (∀ act, stepStakeWithdraw s act = .error (.Revert "ReentrancyGuardReentrantCall")) ∧
    (∀ t b a m, stepTradeDeficit s (.tradeBySourceAmount t b a m) = .error (.Revert "ReentrancyGuardReentrantCall")) :=
  ⟨fun act => by cases act <;> simp [stepStakeWithdraw, hLocked],
   fun _ _ _ _ => by simp [stepTradeDeficit, hLocked]⟩

/-- **Cross-Protocol Seam (`bancorv3_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop125`:
    IL deficit (`vaultBal < stakedBalance`) haircuts withdrawing LPs pro-rata (`vaultBal / stakedBalance`). -/
theorem bancorv3_cross_protocol_seam :
    ∃ s0 s1 s2 s3 s4 s5 : BancorV3World,
      initBancorV3 s0 ∧
      stepStakeWithdraw s0 (.deposit (addr 1) 10000) = .ok s1 ∧
      stepTradeDeficit s1 (.tradeBySourceAmount (addr 2) true 10000 0) = .ok s2 ∧
      s2.vaultBal < s2.stakedBalance ∧
      stepStakeWithdraw s2 (.initWithdrawal (addr 1) 10000) = .ok s3 ∧
      stepTradeDeficit s3 (.advanceTime 604800) = .ok s4 ∧
      stepStakeWithdraw s4 (.withdraw (addr 1)) = .ok s5 ∧
      s5.userTokenBal (addr 1) = (10024 * s2.vaultBal) / s2.stakedBalance ∧
      s5.userTokenBal (addr 1) < 10000 :=
  counterexample_bancorv3_deficit_haircut_seam

end Evm.Protocols.BancorV3
