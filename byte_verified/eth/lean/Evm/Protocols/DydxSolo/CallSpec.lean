/-
  Evm/Protocols/DydxSolo/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for dYdX Solo Margin
  Exports `DydxSoloCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop165`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet `SoloMargin.sol`, `OperationImpl.sol`).
    - Token Risk Classification (`TokenRiskProfile`):
        * Market 0 WETH (`specWeth`): `tier0Safe` (pure immutable ERC-20, zero transfer fee).
        * Market 2 USDC (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
    - Reentrancy & Integration Boundary:
        * `Operation.operate` carries `nonReentrant` (`Operation.sol:59`), blocking re-entry into `operate`.
        * `Getters.sol:42-44` has NO read-only reentrancy lock (`hasReadOnlyReentrancyLock = false`),
          exposing transiently uncollateralized mid-`operate()` state during `ICallee.callFunction`
          (`OperationImpl.sol:832-847`) before `_verifyFinalState` (`OperationImpl.sol:259-306`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.DydxSolo.Global

namespace Evm.Protocols.DydxSolo
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for dYdX Solo Margin (`SoloMargin.sol`, `OperationImpl.sol`). -/
structure DydxSoloCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  wethMarketToken           : TokenSpec      := specWeth
  usdcMarketToken           : TokenSpec      := specUsdc
  wethRiskTier              : RiskTier       := classifyToken specWeth
  usdcRiskTier              : RiskTier       := classifyToken specUsdc
  hasReentrancyGuard        : Bool           := true   -- `Operation.sol:59` (`nonReentrant`)
  hasReadOnlyReentrancyLock : Bool           := false  -- `Getters.sol:42-44` (unguarded views)
  zeroFeeFlashLoanCallSeam  : Bool           := true   -- `OperationImpl.sol:259-306, 832-847`
  vaporizeBadDebtSeam       : Bool           := true   -- `OperationImpl.sol:726-770, 895-931`
  deriving DecidableEq, Repr

def canonicalDydxSoloSpec : DydxSoloCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    dYdX Solo is pinned to `HardforkConfig.cancun`, guards `operate()` with `nonReentrant` while leaving
    `Getters.sol` without a read-only reentrancy lock, and classifies WETH as `tier0Safe` and USDC as
    `tier4UpgradeableAdmin`. -/
theorem dydx_solo_callspec_risk_profile :
    canonicalDydxSoloSpec.hardfork = HardforkConfig.cancun ∧
    canonicalDydxSoloSpec.wethRiskTier = .tier0Safe ∧
    canonicalDydxSoloSpec.usdcRiskTier = .tier4UpgradeableAdmin ∧
    canonicalDydxSoloSpec.hasReentrancyGuard = true ∧
    canonicalDydxSoloSpec.hasReadOnlyReentrancyLock = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `withdraw` inside `operate`)**:
    Under `DydxSoloGlobalInv s`, an in-flight `withdraw` preserves `DydxSoloGlobalInv`, `supplyIndex`,
    `borrowIndex`, `userStatus`, and `inOperate = true`, while decreasing `vaultBalance` by `parToSupplyWei`. -/
theorem dydx_solo_withdraw_hoare_spec (s s' : SoloWorld) (acc : SoloAccount) (parAmt : Nat)
    (hInv : DydxSoloGlobalInv s) (hStep : stepOperate s (.withdraw acc parAmt) = .ok s') :
    DydxSoloGlobalInv s' ∧
    s'.supplyIndex = s.supplyIndex ∧ s'.borrowIndex = s.borrowIndex ∧
    s'.userStatus = s.userStatus ∧ s'.inOperate = true ∧
    s'.vaultBalance + parToSupplyWei parAmt s.supplyIndex = s.vaultBalance := by
  have hInv' := stepOperate_preserves_inv s (.withdraw acc parAmt) s' hInv hStep
  simp only [stepOperate] at hStep
  rcases ite_err_eq_ok hStep with ⟨hInOp, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
  injection hStep with hEq; subst hEq
  have hOp : s.inOperate = true := by cases h : s.inOperate <;> simp [h] at hInOp ⊢
  refine ⟨hInv', rfl, rfl, rfl, hOp, by dsimp [setPar]; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Mid-`operate()` Zero-Fee Flash Loan & Read-Only Reentrancy)**:
    Downstream protocols reading `Getters.sol` or interacting with `ICallee.callFunction` during `operate()`
    MUST NOT assume accounts are collateralized or `vaultBalance > 0` mid-operation: Bob withdraws the entire
    `1_000` vault with zero collateral, executes `callExternal` in an uncollateralized state, and repays
    with zero fee before `_verifyFinalState` passes. -/
theorem dydx_solo_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5,
      stepOperate witnessSoloState .beginOperate = .ok s1 ∧
      stepOperate s1 (.withdraw .bob 1_000) = .ok s2 ∧
      stepOperate s2 (.callExternal .bob) = .ok s3 ∧
      s3.inOperate = true ∧ s3.vaultBalance = 0 ∧ borrowPart (s3.userPar .bob) = 1_000 ∧
      stepOperate s3 (.deposit .bob 1_000) = .ok s4 ∧
      stepOperate s4 .verifyFinalState = .ok s5 ∧
      s5.inOperate = false ∧ s5.vaultBalance = 1_000 ∧ s5.totalBorrowPar = 0 :=
  counterexample_dydx_solo_flash_loan_call_seam.2

end Evm.Protocols.DydxSolo
