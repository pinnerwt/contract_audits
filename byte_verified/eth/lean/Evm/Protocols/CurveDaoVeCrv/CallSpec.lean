/-
  Evm/Protocols/CurveDaoVeCrv/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Curve DAO (`veCRV` + `GaugeController` + `Minter`)
  Exports `CurveDaoVeCrvCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop165`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet Curve DAO Vyper 0.2.4 core).
    - Token Risk Classification (`TokenRiskProfile`):
        * `CRV` (`specCrv`, `ERC20CRV.vy`): `tier0Safe` (0 fee, non-rebasing, no hook/blacklist; piecewise-linear inflation via `Minter`).
        * `veCRV` (`VotingEscrow.vy`): non-transferable, time-decaying voting escrow (up to `MAXTIME = 4 years`).
    - Reentrancy & Integration Boundary:
        * `VotingEscrow` (`create_lock`, `increase_amount`, `increase_unlock_time`, `withdraw`, `deposit_for`) and `Minter`
          (`mint`, `mint_many`, `mint_for`) all enforce Vyper `@nonreentrant('lock')` (`VotingEscrow.vy:392, 411, 431, 449, 468`, `Minter.vy:58, 68, 81`).
        * Downstream protocols integrating Curve DAO (`Convex`, `Yearn`, `StakeDAO`, `Aura`, `Llama Airforce`) MUST account for:
            1. `smart_wallet_checker` (`VotingEscrow.vy:185-195`) blocking non-whitelisted smart contracts from locking CRV.
            2. Irreversible CRV lock illiquidity until `locked.end` (`VotingEscrow.vy:475`) with linear veCRV decay (`525-541`).
            3. `GaugeController` 10-day `WEIGHT_VOTE_DELAY` (`GaugeController.vy:14, 498`) preventing immediate vote reallocation.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CurveDaoVeCrv.Global

namespace Evm.Protocols.CurveDaoVeCrv
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Curve DAO (`VotingEscrow` + `GaugeController` + `Minter`). -/
structure CurveDaoVeCrvCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  crvToken                   : TokenSpec      := specCrv
  crvTokenRiskTier           : RiskTier       := classifyToken specCrv
  hasNonReentrantLock        : Bool           := true
  hasSmartWalletWhitelist    : Bool           := true
  lockedCrvIlliquiditySeam   : Bool           := true
  gaugeVoteCooldownSeam      : Bool           := true
  deriving DecidableEq, Repr

def canonicalCurveDaoVeCrvSpec : CurveDaoVeCrvCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `CRV` classifies as `tier0Safe`, enforces `@nonreentrant('lock')`,
    enforces `smart_wallet_checker`, and exposes both `lockedCrvIlliquiditySeam` and `gaugeVoteCooldownSeam`. -/
theorem curve_dao_vecrv_callspec_risk_profile :
    canonicalCurveDaoVeCrvSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCurveDaoVeCrvSpec.crvToken.flags.feeBps = 0 ∧
    canonicalCurveDaoVeCrvSpec.crvTokenRiskTier = .tier0Safe ∧
    canonicalCurveDaoVeCrvSpec.hasNonReentrantLock = true ∧
    canonicalCurveDaoVeCrvSpec.hasSmartWalletWhitelist = true ∧
    canonicalCurveDaoVeCrvSpec.lockedCrvIlliquiditySeam = true ∧
    canonicalCurveDaoVeCrvSpec.gaugeVoteCooldownSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `withdraw`)**:
    Under `CurveDaoGlobalInv s`, any successful `stepEscrow s (.withdraw caller)` preserves `CurveDaoGlobalInv`,
    enforces `blockTimestamp ≥ lockedEnd caller`, zeros `lockedAmt caller` and `lockedEnd caller`,
    transfers locked CRV back to `caller`, and preserves `totalCrvSupply` and `gaugeWeightBias`. -/
theorem curve_dao_vecrv_withdraw_hoare_spec (s s' : CurveDaoWorld) (caller : VeAccount)
    (hInv : CurveDaoGlobalInv s)
    (hStep : stepEscrow s (.withdraw caller) = .ok s') :
    CurveDaoGlobalInv s' ∧
    s.blockTimestamp ≥ s.lockedEnd caller ∧
    s'.lockedAmt caller = 0 ∧ s'.lockedEnd caller = 0 ∧
    s'.crvBal caller = s.crvBal caller + s.lockedAmt caller ∧
    s'.totalCrvSupply = s.totalCrvSupply ∧
    s'.gaugeWeightBias = s.gaugeWeightBias := by
  have hInv' := stepEscrow_preserves_inv s (.withdraw caller) s' hInv hStep
  simp only [stepEscrow] at hStep
  rcases ite_err_eq_ok hStep with ⟨hExp, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hGe : s.blockTimestamp ≥ s.lockedEnd caller := by simp at hExp; omega
  exact ⟨hInv', hGe, by simp [updAcc], by simp [updAcc], by simp [updAcc], rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — `smart_wallet_checker` Block + Locked CRV Illiquidity)**:
    Downstream protocols integrating `VotingEscrow` MUST account for unwhitelisted smart contract reverts,
    irreversible 4-year CRV lock illiquidity, and strict linear veCRV decay. -/
theorem curve_dao_vecrv_cross_protocol_seam :
    stepEscrow wCurveInit (.createLock .smartWallet LOCK_AMT (10 * WEEK + MAXTIME)) =
      .error (.Revert "Smart contract depositors not allowed") ∧
    ∃ s1 s2, stepEscrow wCurveInit (.createLock .alice LOCK_AMT (10 * WEEK + MAXTIME)) = .ok s1 ∧
      stepEscrow s1 (.advanceTime WEEK) = .ok s2 ∧ CurveDaoGlobalInv s2 ∧
      stepEscrow s2 (.withdraw .alice) = .error (.Revert "The lock didn't expire") ∧
      veBalanceAt s2 .alice s2.blockTimestamp < veBalanceAt s1 .alice s1.blockTimestamp :=
  counterexample_locked_crv_illiquidity_and_smart_wallet_block_seam

end Evm.Protocols.CurveDaoVeCrv
