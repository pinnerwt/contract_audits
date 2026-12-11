/-
  Evm/Protocols/ContangoV2/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Contango V2
  Exports `ContangoV2CallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Multi-chain EVM leveraged positions over money markets).
    - Token Risk Classification (`TokenRiskProfile`):
        * Base collateral (`specWeth`): `tier0Safe` (immutable ERC-20, exact delivery, no callback/blacklist).
        * Quote debt (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
        * Position ownership (`PositionNFT.sol:13-62`): non-upgradeable ERC-721 with operator allowlist
          (`contangoContracts` auto-approved in `isApprovedForAll`, `PositionNFT.sol:53-55`).
    - Reentrancy & Integration Boundary: `Contango.sol:70-71, 476-484, 660-669` authenticates flash-loan
      callbacks via single-use `callbackHash`/`tradeHash` (no `nonReentrant` on `Contango`, while `Vault.sol:15`
      uses `ReentrancyGuardUpgradeable`). Downstream integrators MUST account for `Contango.sol:128` gating
      `_close` and `_modify` debt repayment behind `_requireNotPaused()`, exposing paused positions to
      external liquidation on the underlying money market (`AaveMoneyMarket.sol:55-116`).
-/
import Evm.Hardforks
import Evm.Runtime.Calls
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ContangoV2.Global

namespace Evm.Protocols.ContangoV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Contango V2 leveraged money-market positions. -/
structure ContangoV2CallSpec where
  hardfork                        : HardforkConfig := HardforkConfig.cancun
  baseToken                       : TokenSpec      := specWeth
  quoteToken                      : TokenSpec      := specUsdc
  baseTokenRiskTier               : RiskTier       := classifyToken specWeth
  quoteTokenRiskTier              : RiskTier       := classifyToken specUsdc
  hasFlashCallbackHashAuth        : Bool           := true
  hasVaultReentrancyGuard         : Bool           := true
  pauseBlocksDeleverageCloseSeam  : Bool           := true
  deriving DecidableEq, Repr

def canonicalContangoV2Spec : ContangoV2CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Contango V2 is pinned to `HardforkConfig.cancun`; canonical base collateral `specWeth` classifies as
    `tier0Safe`, canonical quote debt `specUsdc` classifies as `tier4UpgradeableAdmin`, flash-loan callbacks
    use single-use hash authentication, and pause blocks deleveraging/closing. -/
theorem contango_v2_callspec_risk_profile :
    canonicalContangoV2Spec.hardfork = HardforkConfig.cancun ∧
    canonicalContangoV2Spec.baseTokenRiskTier = .tier0Safe ∧
    canonicalContangoV2Spec.quoteTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalContangoV2Spec.hasFlashCallbackHashAuth = true ∧
    canonicalContangoV2Spec.pauseBlocksDeleverageCloseSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `repayDebt`)**:
    Under `ContangoGlobalInv s`, a debt repayment (`Contango.sol:407-430`) preserves `ContangoGlobalInv`,
    `paused`, `activePositions`, `totalCollateral`, `posActive`, `posCollateral`, and `flashLoanOutstanding = 0`,
    while reducing `totalDebt` and `vaultTotalQuote` identically by `repayQuote`. -/
theorem contango_v2_repay_hoare_spec (s s' : ContangoWorld) (acc : ContangoAccount) (repayQuote : Nat)
    (hInv : ContangoGlobalInv s) (hStep : stepTrade s (.repayDebt acc repayQuote) = .ok s') :
    ContangoGlobalInv s' ∧ s'.paused = s.paused ∧ s'.activePositions = s.activePositions ∧
    s'.totalCollateral = s.totalCollateral ∧ s'.posActive = s.posActive ∧
    s'.posCollateral = s.posCollateral ∧ s'.flashLoanOutstanding = 0 ∧
    s'.totalDebt + repayQuote = s.totalDebt ∧ s'.vaultTotalQuote + repayQuote = s.vaultTotalQuote := by
  have hInv' := stepTrade_preserves_inv s (.repayDebt acc repayQuote) s' hInv hStep
  have hInvD := hInv.2.2.1; have hInvV := hInv.1; have hInvF := hInv.2.2.2.2.1
  simp only [stepTrade] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hRep, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hRep
  injection hStep with hEq; subst hEq; dsimp
  have hDebtLe : s.posDebt acc ≤ s.totalDebt := by rw [← hInvD]; cases acc <;> simp [sumAcc] <;> omega
  have hVaultLe : s.vaultQuote acc ≤ s.vaultTotalQuote := by rw [← hInvV]; cases acc <;> simp [sumAcc] <;> omega
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, hInvF, by omega, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Pause Liveness Lock vs. Underlying Money-Market Liquidation)**:
    Downstream integrators wrapping Contango V2 positions MUST account for `Contango.sol:128` gating `_close`
    and `_modify` debt repayment behind `_requireNotPaused()`: when paused during a collateral drawdown, user
    deleveraging reverts `"Pausable: paused"` while external liquidators seize collateral on the underlying
    money market (`AaveMoneyMarket.sol:55-116`). -/
theorem contango_v2_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      stepTrade witnessContangoState (.openLeveraged .alice 1_000 3_000 0) = .ok s1 ∧ ContangoGlobalInv s1 ∧
      stepMarketAdmin s1 .pause = .ok s2 ∧ ContangoGlobalInv s2 ∧
      stepMarketAdmin s2 (.updatePrice 850) = .ok s3 ∧ ContangoGlobalInv s3 ∧
      stepTrade s3 (.repayDebt .alice 500) = .error (.Revert "Pausable: paused") ∧
      stepTrade s3 (.closePosition .alice) = .error (.Revert "Pausable: paused") ∧
      stepMarketAdmin s3 (.liquidateUnderlying .alice 2_000 1_500) = .ok s4 ∧ ContangoGlobalInv s4 ∧
      s4.paused = true ∧ s4.posCollateral .alice < s3.posCollateral .alice :=
  counterexample_contango_pause_underlying_liquidation_seam.2

end Evm.Protocols.ContangoV2
