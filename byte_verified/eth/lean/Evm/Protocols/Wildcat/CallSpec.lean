/-
  Evm/Protocols/Wildcat/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Wildcat Protocol
  Exports `WildcatCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop85`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet uncollateralized borrower credit markets).
    - Token Risk Classification (`TokenRiskProfile`):
        * Wildcat Market Token (`WildcatMarketToken.sol:6-90`, `WildcatMarketBase.sol:15-181`):
          non-upgradeable per-market ERC-20 with 0 transfer fee and no ERC-777 callback, YET rebasing via
          `scaleFactor` (`balanceOf = normalizeAmount(scaledBalance)`, `WildcatMarketToken.sol:16-21`) AND
          blacklistable via `WildcatSanctionsSentinel` (`_blockAccount` escrows balances, `WildcatMarketBase.sol:157-181`)
          → `tier3RebasingOrCallback`.
        * Underlying settlement token (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
    - Reentrancy & Integration Boundary: All external mutations AND views carry `nonReentrant` / `nonReentrantView`
      (`WildcatMarket.sol:26, 44, 121, 144`, `WildcatMarketToken.sol:16, 24, 35, 43, 52`,
       `WildcatMarketWithdrawals.sol:21, 27, 42, 53, 82, 150`), eliminating read-only reentrancy.
      Downstream integrators MUST account for uncollateralized borrower delinquency blocking `executeWithdrawal`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Wildcat.Global

namespace Evm.Protocols.Wildcat
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Wildcat Market Token (`WildcatMarketToken.sol:6-90`). -/
def specWildcatMarketToken : TokenSpec :=
  { tokenAddr := addr 0xB11D
    flags := { feeBps := 0, isRebasing := true, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Wildcat uncollateralized credit markets. -/
structure WildcatCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  marketToken               : TokenSpec      := specWildcatMarketToken
  underlyingToken           : TokenSpec      := specUsdc
  marketTokenRiskTier       : RiskTier       := classifyToken specWildcatMarketToken
  underlyingRiskTier        : RiskTier       := classifyToken specUsdc
  hasReentrancyGuard        : Bool           := true
  hasReadOnlyReentrancyLock : Bool           := true
  borrowerDelinquencySeam   : Bool           := true
  deriving DecidableEq, Repr

def canonicalWildcatSpec : WildcatCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Wildcat is pinned to `HardforkConfig.cancun`; its rebasing + sanction-escrow market token classifies
    as `tier3RebasingOrCallback` (not `isSafeErc20`), and underlying `specUsdc` classifies as `tier4UpgradeableAdmin`. -/
theorem wildcat_callspec_risk_profile :
    canonicalWildcatSpec.hardfork = HardforkConfig.cancun ∧
    canonicalWildcatSpec.marketToken.flags.isRebasing = true ∧
    canonicalWildcatSpec.marketToken.flags.hasBlacklist = true ∧
    canonicalWildcatSpec.marketTokenRiskTier = .tier3RebasingOrCallback ∧
    canonicalWildcatSpec.underlyingRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `borrow`)**:
    Under `WildcatGlobalInv s`, a borrower drawdown preserves `WildcatGlobalInv`, `totalSupply`,
    `scaleFactor`, `reserveRatioBps`, `queuedWithdrawals`, and `userShares`, while conserving
    `marketAssets + borrowerBorrowed`. -/
theorem wildcat_borrow_hoare_spec (s s' : WildcatWorld) (amt : Nat)
    (hInv : WildcatGlobalInv s) (hStep : stepBorrower s (.borrow amt) = .ok s') :
    WildcatGlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧ s'.scaleFactor = s.scaleFactor ∧
    s'.reserveRatioBps = s.reserveRatioBps ∧ s'.queuedWithdrawals = s.queuedWithdrawals ∧
    s'.userShares = s.userShares ∧
    s'.marketAssets + s'.borrowerBorrowed = s.marketAssets + s.borrowerBorrowed := by
  have hInv' := stepBorrower_preserves_inv s (.borrow amt) s' hInv hStep
  simp only [stepBorrower] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩
  have hLe : amt ≤ s.marketAssets := by simp only [borrowableAssets] at hAmt; omega
  injection hStep with hEq; subst hEq; dsimp; exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Uncollateralized Borrower Delinquency Liveness Lock)**:
    Downstream protocols holding Wildcat market tokens or integrating `queueWithdrawal`/`executeWithdrawal`
    MUST account for uncollateralized borrower delinquency (`marketAssets < queuedWithdrawals`):
    once a borrower draws down liquidity and fails to repay, `executeWithdrawal` reverts with
    `"NullWithdrawalAmount"` even as `delinquencyFeeBips` inflates `scaleFactor` on paper. -/
theorem wildcat_cross_protocol_seam :
    ∃ s1 s2 s3,
      stepBorrower witnessWildcatState (.borrow 800) = .ok s1 ∧ WildcatGlobalInv s1 ∧
      stepLender s1 (.queueWithdrawal .alice 600) = .ok s2 ∧ WildcatGlobalInv s2 ∧
      s2.isDelinquent = true ∧ s2.marketAssets < s2.queuedWithdrawals ∧
      stepLender s2 (.executeWithdrawal 600) = .error (.Revert "NullWithdrawalAmount") ∧
      stepBorrower s2 (.accrueDelinquency SECONDS_IN_365_DAYS 1_000) = .ok s3 ∧ WildcatGlobalInv s3 ∧
      s3.isDelinquent = true ∧ s2.scaleFactor < s3.scaleFactor ∧
      s3.marketAssets < s3.queuedWithdrawals ∧
      stepLender s3 (.executeWithdrawal 600) = .error (.Revert "NullWithdrawalAmount") :=
  counterexample_wildcat_borrower_delinquency_seam.2

end Evm.Protocols.Wildcat
