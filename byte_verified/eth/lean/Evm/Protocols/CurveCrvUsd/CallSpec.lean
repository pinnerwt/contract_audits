/-
  Evm/Protocols/CurveCrvUsd/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Curve crvUSD
  Exports `CrvUsdCallSpec` (pinned to `HardforkConfig.cancun`, required by Vyper 0.4.3
  `# pragma nonreentrancy on` transient storage lock in `controller.vy:2`, `AMM.vy:2`)
  and `crvusd_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop125`.
  Source-verified (`controller.vy:190-259, 639-776, 868-1415`, `AMM.vy:643-784, 1016-1098, 1281-1515`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CurveCrvUsd.Global

namespace Evm.Protocols.CurveCrvUsd
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Curve crvUSD (`controller.vy` + `AMM.vy`). -/
structure CrvUsdCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  collTokenSpec           : TokenSpec      := specWeth
  borrowedTokenSpec       : TokenSpec      := specUsdc
  collRiskTier            : RiskTier       := classifyToken specWeth
  transientGuard          : Bool           := true  -- Vyper 0.4.3 `# pragma nonreentrancy on` (`controller.vy:2`)
  softLiqBadDebtSeam      : Bool           := true  -- rapid oracle crash outpaces LLAMMA bands -> bad debt
  preservesLoan           : ∀ s a s', GlobalInv s → stepLoan s a = .ok s' → GlobalInv s'
  preservesLlammaLiq      : ∀ s a s', GlobalInv s → stepLlammaLiq s a = .ok s' → GlobalInv s'
  preservesSolvency       : ∀ s, Reachable crvUsdSystem s → GlobalInv s

def canonicalCrvUsdCallSpec : CrvUsdCallSpec where
  preservesLoan      := stepLoan_preserves_inv
  preservesLlammaLiq := stepLlammaLiq_preserves_inv
  preservesSolvency  := crvusd_solvency_inductive

/-- Canonical crvUSD WETH market: `HardforkConfig.cancun`, `tier0Safe` collateral,
    Vyper 0.4.3 transient reentrancy guard, and soft-liquidation bad-debt seam flag. -/
theorem crvusd_risk_classification :
    canonicalCrvUsdCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalCrvUsdCallSpec.hardfork ∧
    canonicalCrvUsdCallSpec.collRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalCrvUsdCallSpec.collTokenSpec ∧
    canonicalCrvUsdCallSpec.transientGuard = true ∧
    canonicalCrvUsdCallSpec.softLiqBadDebtSeam = true :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`createLoan`, `controller.vy:639-716`)**:
    Preserves `GlobalInv`, increases `minted`, `totalDebt`, and `ammColl` by exact amounts,
    and leaves `redeemed`, `ammStable`, `oraclePrice`, `liquidationDiscountBps`, and `locked` unchanged. -/
theorem crvusd_createLoan_call_spec (s s' : CrvUsdWorld) (user : Address) (coll debt : Nat)
    (hInv : GlobalInv s) (hStep : stepLoan s (.createLoan user coll debt) = .ok s') :
    GlobalInv s' ∧
    s'.minted = s.minted + debt ∧ s'.totalDebt = s.totalDebt + debt ∧
    s'.ammColl = s.ammColl + coll ∧ s'.redeemed = s.redeemed ∧
    s'.ammStable = s.ammStable ∧ s'.oraclePrice = s.oraclePrice ∧
    s'.liquidationDiscountBps = s.liquidationDiscountBps ∧ s'.locked = s.locked := by
  have hInv' := stepLoan_preserves_inv s (.createLoan user coll debt) s' hInv hStep
  unfold stepLoan at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy Boundary (`# pragma nonreentrancy on`, `controller.vy:2`, `AMM.vy:2`)**:
    While `locked = true` (during `CALLBACK_DEPOSIT`/`CALLBACK_REPAY`/`CALLBACK_LIQUIDATE`),
    all loan and LLAMMA/liquidation mutators revert with `"ReentrancyGuard"`. -/
theorem crvusd_reentrancy_boundary (s : CrvUsdWorld) (hLocked : s.locked = true) :
    (∀ act, stepLoan s act = .error (.Revert "ReentrancyGuard")) ∧
    (∀ act, stepLlammaLiq s act = .error (.Revert "ReentrancyGuard")) :=
  ⟨fun _ => by simp [stepLoan, hLocked], fun _ => by simp [stepLlammaLiq, hLocked]⟩

/-- **Cross-Protocol Seam (`crvusd_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop125`:
    Rapid oracle crash outpaces LLAMMA soft-liquidation bands (`health < 0`), triggering hard
    `liquidate` that leaves permanent unbacked bad debt (`userColl = 0 ∧ userStable = 0 ∧ userDebt > 0`). -/
abbrev crvusd_cross_protocol_seam := counterexample_crvusd_soft_liq_outpaced_bad_debt_seam

end Evm.Protocols.CurveCrvUsd
