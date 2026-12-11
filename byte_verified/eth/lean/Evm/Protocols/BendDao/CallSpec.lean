/-
  Evm/Protocols/BendDao/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for BendDAO NFT Lending
  Exports `BendDaoCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop165`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet NFT-collateralized ETH lending pool).
    - Token Risk Classification (`TokenRiskProfile`):
        * `BToken` (bETH, `BToken.sol:22-186`): upgradeable (`Initializable`) + rebasing
          (`balanceOf = super.balanceOf.rayMul(getReserveNormalizedIncome)`, `BToken.sol:146-149`) → `tier4UpgradeableAdmin`.
        * Underlying settlement reserve (`specWeth`): `tier0Safe`.
    - Reentrancy & Integration Boundary: `LendPool` guards mutating entrypoints with `nonReentrant` +
      `whenNotPaused` (`LendPool.sol:72-98, 134, 162, 190, 238, 287, 316, 344`); views are unguarded.
      Integrators holding bETH MUST account for floor-crash bad debt & lender bank-run DoS.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.BendDao.Global

namespace Evm.Protocols.BendDao
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for BendDAO interest-bearing `BToken` (bETH, `BToken.sol:22-186`). -/
def specBendBToken : TokenSpec :=
  { tokenAddr := addr 0xBE1D
    flags := { feeBps := 0, isRebasing := true, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for BendDAO NFT Lending (`LendPool` + `LendPoolLoan`). -/
structure BendDaoCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  bToken                    : TokenSpec      := specBendBToken
  underlyingReserve         : TokenSpec      := specWeth
  bTokenRiskTier            : RiskTier       := classifyToken specBendBToken
  underlyingRiskTier        : RiskTier       := classifyToken specWeth
  hasReentrancyGuard        : Bool           := true
  hasReadOnlyReentrancyLock : Bool           := false
  hasEmergencyPause         : Bool           := true
  floorCrashBadDebtSeam     : Bool           := true
  deriving DecidableEq, Repr

def canonicalBendDaoSpec : BendDaoCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; rebasing + upgradeable `bETH` classifies as `tier4UpgradeableAdmin`,
    `specWeth` classifies as `tier0Safe`, with `hasReentrancyGuard` and `floorCrashBadDebtSeam`. -/
theorem bend_dao_callspec_risk_profile :
    canonicalBendDaoSpec.hardfork = HardforkConfig.cancun ∧
    canonicalBendDaoSpec.bToken.flags.isRebasing = true ∧
    canonicalBendDaoSpec.bToken.flags.isUpgradeable = true ∧
    canonicalBendDaoSpec.bTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalBendDaoSpec.underlyingRiskTier = .tier0Safe ∧
    canonicalBendDaoSpec.hasReentrancyGuard = true ∧
    canonicalBendDaoSpec.floorCrashBadDebtSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `borrow`)**:
    Under `BendGlobalInv s`, a successful NFT-backed `borrow` preserves `BendGlobalInv`, locks the NFT in
    `.loanVault`, conserves `poolEthLiquidity + loanDebt`, and preserves `bEthSupply`, `bEthBal`,
    `auctionEscrowEth`, `nftFloorPrice`, and `paused`. -/
theorem bend_dao_borrow_hoare_spec (s s' : BendWorld) (borrower : BendAccount) (amount : Nat)
    (hInv : BendGlobalInv s) (hStep : stepPool s (.borrow borrower amount) = .ok s') :
    BendGlobalInv s' ∧ s'.nftCustodian = .loanVault ∧ s'.loanState = .active ∧
    s'.bEthSupply = s.bEthSupply ∧ s'.bEthBal = s.bEthBal ∧ s'.auctionEscrowEth = s.auctionEscrowEth ∧
    s'.nftFloorPrice = s.nftFloorPrice ∧ s'.paused = s.paused ∧
    s'.poolEthLiquidity + s'.loanDebt = s.poolEthLiquidity + s.loanDebt := by
  have hInv' := stepPool_preserves_inv s (.borrow borrower amount) s' hInv hStep
  have hZero := hInv.2.2.2.2.2.1
  simp only [stepPool] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hSt, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  have hNone : s.loanState = .none := by cases hs : s.loanState <;> simp_all
  have hDebt0 : s.loanDebt = 0 := hZero (Or.inl hNone)
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Floor-Price Crash Bad Debt & Lender Bank-Run DoS)**:
    When NFT floor price drops below `loanDebt`, every rational bid `≤ nftFloorPrice` reverts,
    direct `liquidate` reverts, and lender `withdraw` reverts due to drained pool liquidity. -/
theorem bend_dao_cross_protocol_seam :
    ∃ s1 s2,
      stepPool witnessBendInit (.borrow .bob 40) = .ok s1 ∧ BendGlobalInv s1 ∧
      stepLiquidation s1 (.oracleUpdateAndTick 30 1) = .ok s2 ∧ BendGlobalInv s2 ∧
      s2.nftFloorPrice < s2.loanDebt ∧
      (∀ bidPrice, 0 < bidPrice → bidPrice ≤ s2.nftFloorPrice →
        stepLiquidation s2 (.auction .liquidator bidPrice) = .error (.Revert "LPL_BID_PRICE_LESS_THAN_BORROW")) ∧
      stepLiquidation s2 (.liquidate 0) = .error (.Revert "LPL_INVALID_LOAN_STATE") ∧
      stepPool s2 (.withdraw .alice 50) = .error (.Revert "ERC20: transfer amount exceeds balance") :=
  counterexample_benddao_bad_debt_bank_run_seam.2

end Evm.Protocols.BendDao
