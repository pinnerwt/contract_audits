/-
  Evm/Protocols/Huma/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Huma Finance (RWA Credit Pool)
  Exports `HumaCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop65`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet / Polygon / Base RWA credit pools).
    - Token Risk Classification (`TokenRiskProfile`):
        * `HDT` (`HDT/HDT.sol:15-144`): upgradeable ERC-20 (`ERC20Upgradeable`, `OwnableUpgradeable`),
          0 transfer fee, non-rebasing, no ERC-777 callback, no blacklist, YET upgradeable proxy +
          pool-controlled mint/burn & loss write-down (`BasePool.sol:158-162`) → `tier4UpgradeableAdmin`.
        * Underlying settlement token (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
    - Reentrancy & Integration Boundary: `BasePool.withdraw` burns `HDT` and decrements `_totalPoolValue`
      BEFORE `_underlyingToken.safeTransfer` (`BasePool.sol:111-113`, CEI), though `BasePool` lacks
      `nonReentrant` (`BasePool.sol:20`) and enforces LP lockout (`BasePool.sol:101-104`, `BasePoolConfig.sol:66`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Huma.Global

namespace Evm.Protocols.Huma
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Huma Distribution Token (`HDT`, `HDT/HDT.sol:15-144`). -/
def specHdt : TokenSpec :=
  { tokenAddr := addr 0x4D70
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Huma Finance RWA credit pools. -/
structure HumaCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  hdtToken              : TokenSpec      := specHdt
  underlyingToken       : TokenSpec      := specUsdc
  hdtRiskTier           : RiskTier       := classifyToken specHdt
  underlyingRiskTier    : RiskTier       := classifyToken specUsdc
  withdrawFollowsCEI    : Bool           := true
  hasExplicitReentrancy : Bool           := false
  withdrawalLockoutSeam : Bool           := true
  defaultHaircutSeam    : Bool           := true
  deriving DecidableEq, Repr

def canonicalHumaSpec : HumaCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Huma Finance is pinned to `HardforkConfig.cancun`; `HDT` satisfies `isSafeErc20` on transfers
    while its upgradeable proxy + pool-admin loss write-down places it in `tier4UpgradeableAdmin`. -/
theorem huma_callspec_risk_profile :
    canonicalHumaSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalHumaSpec.hdtToken ∧
    canonicalHumaSpec.hdtToken.flags.isUpgradeable = true ∧
    canonicalHumaSpec.hdtRiskTier = .tier4UpgradeableAdmin ∧
    canonicalHumaSpec.underlyingRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `drawdown`)**:
    Under `HumaGlobalInv s`, a borrower credit drawdown preserves `HumaGlobalInv`, `totalPoolValue`,
    `totalShares`, `userShares`, `defaultedPrincipal`, and `lockoutEnd`, while conserving
    `poolLiquidBal + principalDeployed`. -/
theorem huma_drawdown_hoare_spec (s s' : HumaWorld) (amt : Nat)
    (hInv : HumaGlobalInv s) (hStep : stepCredit s (.drawdown amt) = .ok s') :
    HumaGlobalInv s' ∧ s'.totalPoolValue = s.totalPoolValue ∧ s'.totalShares = s.totalShares ∧
    s'.userShares = s.userShares ∧ s'.defaultedPrincipal = s.defaultedPrincipal ∧
    s'.lockoutEnd = s.lockoutEnd ∧
    s'.poolLiquidBal + s'.principalDeployed = s.poolLiquidBal + s.principalDeployed := by
  have hInv' := stepCredit_preserves_inv s (.drawdown amt) s' hInv hStep
  simp only [stepCredit] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩
  injection hStep with hEq; subst hEq; dsimp; exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Withdrawal Lockout, Illiquidity & Default Haircut)**:
    Downstream protocols holding `HDT` or integrating `BasePool.withdraw` MUST account for:
    (1) per-LP `withdrawalLockoutPeriodInSeconds` (`BasePool.sol:101-104`) blocking immediate exit,
    (2) credit-drawdown illiquidity blocking `withdraw` even after lockout expires, and
    (3) borrower receivable defaults (`BaseCreditPool.sol:307-336`) permanently reducing net pool equity. -/
theorem huma_cross_protocol_seam :
    stepLender witnessHumaState (.withdraw .alice 500) = .error (.Revert "withdrawTooSoon") ∧
    (∃ s1 s2 s3,
      stepCredit witnessHumaState (.drawdown 800) = .ok s1 ∧ HumaGlobalInv s1 ∧
      stepLender s1 (.advanceTime 86_400) = .ok s2 ∧ HumaGlobalInv s2 ∧
      s2.poolLiquidBal < 500 ∧
      stepLender s2 (.withdraw .alice 500) = .error (.Revert "InsufficientPoolLiquidity") ∧
      stepCredit s2 (.triggerDefault 300) = .ok s3 ∧ HumaGlobalInv s3 ∧
      s3.defaultedPrincipal = 300 ∧
      s3.totalPoolValue < s2.totalPoolValue ∧
      convertToAssets (s3.userShares .alice) s3.totalShares s3.totalPoolValue <
        convertToAssets (s2.userShares .alice) s2.totalShares s2.totalPoolValue) :=
  counterexample_huma_default_and_lockout_seam.2

end Evm.Protocols.Huma
