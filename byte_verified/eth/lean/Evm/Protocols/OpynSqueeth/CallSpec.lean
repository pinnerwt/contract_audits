/-
  Evm/Protocols/OpynSqueeth/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Opyn Squeeth
  Exports `OpynSqueethCallSpec`, `opyn_squeeth_callspec_risk_profile`, and
  `opyn_squeeth_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`.
  Source-verified (`Controller.sol:58-1348`, `VaultLib.sol:18-137`, `Oracle.sol:19-191`,
  `Power2Base.sol:11-182`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OpynSqueeth.Global

namespace Evm.Protocols.OpynSqueeth
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Opyn Squeeth (`Controller.sol`). -/
structure OpynSqueethCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  osqthTokenSpec             : TokenSpec      := specWeth   -- immutable ERC-20 `WPowerPerp` (`tier0Safe`)
  osqthRiskTier              : RiskTier       := classifyToken specWeth
  hasReentrancyLock          : Bool           := true       -- `ReentrancyGuard` (`Controller.sol:58`)
  convexityBadDebtRisk       : Bool           := true       -- underwater clamp (`Controller.sol:1296-1300`)
  shutdownInsolvencyRisk     : Bool           := true       -- `redeemLong` needs `donate()` (`Controller.sol:596-646`)
  pauseLivenessHaltRisk      : Bool           := true       -- owner `pause`/`shutDown` halts `notPaused` (`Controller.sol:149,544,562`)
  uniswapTwapOracleRisk      : Bool           := true       -- UniV3 TWAP `getTwap` (`Oracle.sol:34-48`)
  preservesVault             : ∀ s a s', GlobalInv s → stepVault s a = .ok s' → GlobalInv s'
  preservesSystem            : ∀ s a s', GlobalInv s → stepSystem s a = .ok s' → GlobalInv s'
  preservesConservation      : ∀ s, Reachable opynSqueethSystem s → GlobalInv s

def canonicalOpynSqueethCallSpec : OpynSqueethCallSpec where
  preservesVault        := stepVault_preserves_inv
  preservesSystem       := stepSystem_preserves_inv
  preservesConservation := opyn_squeeth_vault_conservation_inductive

/-- Canonical Opyn Squeeth risk profile: pinned to `HardforkConfig.cancun`, requires `tier0Safe`
    oSQTH ERC-20, and flags ETH² convexity bad debt, shutdown shortfall, pause halt, and UniV3 TWAP seams. -/
theorem opyn_squeeth_callspec_risk_profile :
    canonicalOpynSqueethCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalOpynSqueethCallSpec.hardfork ∧
    canonicalOpynSqueethCallSpec.osqthRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalOpynSqueethCallSpec.osqthTokenSpec ∧
    canonicalOpynSqueethCallSpec.hasReentrancyLock = true ∧
    canonicalOpynSqueethCallSpec.convexityBadDebtRisk = true ∧
    canonicalOpynSqueethCallSpec.shutdownInsolvencyRisk = true ∧
    canonicalOpynSqueethCallSpec.pauseLivenessHaltRisk = true ∧
    canonicalOpynSqueethCallSpec.uniswapTwapOracleRisk = true :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`depositCol`, `Controller.sol:337-345`)**:
    Preserves `GlobalInv`, increases `vaultCol user`, `totalVaultCol`, and `controllerEth` by `amount`,
    and leaves `totalVaultShort`, `totalShortSupply`, `normFactor`, `isPaused`, and `isShutDown` unchanged. -/
theorem opyn_squeeth_depositCol_call_spec (s s' : OpynSqueethWorld) (user : Address) (amount : Nat)
    (hInv : GlobalInv s) (hStep : stepVault s (.depositCol user amount) = .ok s') :
    GlobalInv s' ∧ s'.vaultCol user = s.vaultCol user + amount ∧
    s'.totalVaultCol = s.totalVaultCol + amount ∧ s'.controllerEth = s.controllerEth + amount ∧
    s'.totalVaultShort = s.totalVaultShort ∧ s'.totalShortSupply = s.totalShortSupply ∧
    s'.normFactor = s.normFactor ∧ s'.isPaused = s.isPaused ∧ s'.isShutDown = s.isShutDown := by
  have hInv' := stepVault_preserves_inv s (.depositCol user amount) s' hInv hStep
  unfold stepVault at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  exact ⟨hInv', by simp [updNat], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`shutDown`, `Controller.sol:544-556`)**:
    Preserves `GlobalInv`, irreversibly sets `isShutDown = true` and `isPaused = true`, snapshots
    `indexForSettlement = s.ethTwapPrice`, and leaves `totalVaultCol`, `totalVaultShort`,
    `totalShortSupply`, and `controllerEth` unchanged. -/
theorem opyn_squeeth_shutDown_call_spec (s s' : OpynSqueethWorld) (caller : Address)
    (hInv : GlobalInv s) (hStep : stepSystem s (.shutDown caller) = .ok s') :
    GlobalInv s' ∧ s'.isShutDown = true ∧ s'.isPaused = true ∧
    s'.indexForSettlement = s.ethTwapPrice ∧ s'.totalVaultCol = s.totalVaultCol ∧
    s'.totalVaultShort = s.totalVaultShort ∧ s'.totalShortSupply = s.totalShortSupply ∧
    s'.controllerEth = s.controllerEth := by
  have hInv' := stepSystem_preserves_inv s (.shutDown caller) s' hInv hStep
  unfold stepSystem at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Cross-Protocol Seam (`opyn_squeeth_cross_protocol_seam`)** exported for
    `Evm.Ecosystem.CrossProtocolTop145`. -/
abbrev opyn_squeeth_cross_protocol_seam := counterexample_squeeth_convexity_bad_debt_and_pause_seam

end Evm.Protocols.OpynSqueeth
