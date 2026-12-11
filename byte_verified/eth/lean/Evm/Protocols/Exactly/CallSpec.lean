/-
  Evm/Protocols/Exactly/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Exactly Protocol
  Exports `ExactlyCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop85`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet fixed & variable rate lending markets).
    - Token Risk Classification (`TokenRiskProfile`):
        * Exactly eToken (`Market.sol:14-37`, `MarketBase.sol:14`): upgradeable ERC-4626 floating deposit
          vault with `delegateToExtension()` (`Market.sol:949-960`) and `PausableUpgradeable`
          → `tier4UpgradeableAdmin`.
        * Underlying settlement token (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
    - Reentrancy & Integration Boundary: `Market.sol` has no `nonReentrant` or read-only reentrancy lock
      (`totalAssets()` at `MarketBase.sol:179-203` and `accountSnapshot()` at `Market.sol:773-775` are
      unprotected views). Downstream integrators holding floating eTokens MUST account for fixed-maturity
      backup utilization (`floatingBackupBorrowed`) and uncollateralized bad-debt shortfalls blocking
      floating withdrawals with `InsufficientProtocolLiquidity` (`Market.sol:703`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Exactly.Global

namespace Evm.Protocols.Exactly
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Exactly Market ERC-4626 floating share token (`MarketBase.sol:14`). -/
def specExactlyEToken : TokenSpec :=
  { tokenAddr := addr 0xE8AC
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Exactly fixed & variable rate lending markets. -/
structure ExactlyCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  eToken                       : TokenSpec      := specExactlyEToken
  underlyingToken              : TokenSpec      := specUsdc
  eTokenRiskTier               : RiskTier       := classifyToken specExactlyEToken
  underlyingRiskTier           : RiskTier       := classifyToken specUsdc
  hasReentrancyGuard           : Bool           := false
  hasReadOnlyReentrancyLock    : Bool           := false
  maturityIlliquidityBadDebt   : Bool           := true
  deriving DecidableEq, Repr

def canonicalExactlySpec : ExactlyCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Exactly is pinned to `HardforkConfig.cancun`; both its upgradeable ERC-4626 eToken and underlying
    `specUsdc` classify as `tier4UpgradeableAdmin`, and `Market.sol` lacks a read-only reentrancy lock. -/
theorem exactly_callspec_risk_profile :
    canonicalExactlySpec.hardfork = HardforkConfig.cancun ∧
    canonicalExactlySpec.eToken.flags.isUpgradeable = true ∧
    canonicalExactlySpec.eTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalExactlySpec.underlyingRiskTier = .tier4UpgradeableAdmin ∧
    canonicalExactlySpec.hasReadOnlyReentrancyLock = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `borrowAtMaturity`)**:
    Under `ExactlyGlobalInv s`, a fixed-maturity borrow preserves `ExactlyGlobalInv`, `floatingAssets`,
    `floatingBorrows`, `fixedPoolSupplied`, `totalFloatingShares`, and `userShares`, while conserving
    `actualBal + fixedPoolBorrowed`. -/
theorem exactly_borrowAtMaturity_hoare_spec (s s' : ExactlyWorld) (amt : Nat)
    (hInv : ExactlyGlobalInv s) (hStep : stepFloatingFixed s (.borrowAtMaturity amt) = .ok s') :
    ExactlyGlobalInv s' ∧ s'.floatingAssets = s.floatingAssets ∧ s'.floatingBorrows = s.floatingBorrows ∧
    s'.fixedPoolSupplied = s.fixedPoolSupplied ∧ s'.totalFloatingShares = s.totalFloatingShares ∧
    s'.userShares = s.userShares ∧
    s'.actualBal + s'.fixedPoolBorrowed = s.actualBal + s.fixedPoolBorrowed := by
  have hInv' := stepFloatingFixed_preserves_inv s (.borrowAtMaturity amt) s' hInv hStep
  rcases hInv with ⟨hCons, _, _, _, _, _⟩
  simp only [stepFloatingFixed] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; dsimp
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Fixed-Maturity Backup Utilization & Bad-Debt Illiquidity)**:
    Downstream protocols holding Exactly floating eTokens MUST account for fixed-maturity backup utilization
    (`floatingBackupBorrowed`) combined with collateral-exhausted bad-debt liquidation shortfalls:
    floating `withdraw` reverts with `"InsufficientProtocolLiquidity"` whenever
    `floatingBackupBorrowed + floatingBorrows > floatingAssets - assets` (`Market.sol:703`). -/
theorem exactly_cross_protocol_seam :
    ∃ s1 s2 s3,
      stepFloatingFixed witnessExactlyState (.borrowAtMaturity 700) = .ok s1 ∧ ExactlyGlobalInv s1 ∧
      stepLiquidate s1 (.setCollPrice 100) = .ok s2 ∧ ExactlyGlobalInv s2 ∧
      stepLiquidate s2 (.liquidateFixed 700) = .ok s3 ∧ ExactlyGlobalInv s3 ∧
      s3.borrowerColl = 0 ∧ s3.fixedPoolBorrowed = 600 ∧
      s3.actualBal < s3.floatingAssets ∧
      stepFloatingFixed s3 (.withdraw .alice 500) = .error (.Revert "InsufficientProtocolLiquidity") :=
  counterexample_exactly_maturity_illiquidity_and_bad_debt_seam.2

end Evm.Protocols.Exactly
