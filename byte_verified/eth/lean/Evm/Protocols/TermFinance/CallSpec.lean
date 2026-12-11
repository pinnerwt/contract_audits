/-
  Evm/Protocols/TermFinance/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Term Finance
  Exports `TermFinanceCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet fixed-rate repo auctions).
    - Token Risk Classification (`TokenRiskProfile`):
        * `TermRepoToken` (`TermRepoToken.sol:25-36, 312-338`): UUPS-upgradeable ERC-20 (`DEVOPS_ROLE`) with
          0 transfer fee, non-rebasing, no callback hook, admin mint/burn pause → `tier4UpgradeableAdmin`.
        * Purchase settlement token (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
    - Reentrancy & Integration Boundary: `TermAuction.sol:33, 794, 825, 847, 880, 1222` carries
      `ReentrancyGuardUpgradeable`; `TermRepoServicer.sol`, `TermRepoCollateralManager.sol`, and
      `TermRepoLocker.sol` omit `ReentrancyGuard` and read-only reentrancy locks.
      Downstream integrators holding `TermRepoToken` MUST account for `EncumberedCollateralRemaining`
      redemption blocks and underwater default pro-rata shortfall haircuts (`_proRataRedemption`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.TermFinance.Global

namespace Evm.Protocols.TermFinance
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for `TermRepoToken` (`TermRepoToken.sol:25-36, 312-338`). -/
def specTermRepoToken : TokenSpec :=
  { tokenAddr := addr 0x7E20
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Term Finance fixed-rate repo auctions. -/
structure TermFinanceCallSpec where
  hardfork                       : HardforkConfig := HardforkConfig.cancun
  repoToken                      : TokenSpec      := specTermRepoToken
  purchaseToken                  : TokenSpec      := specUsdc
  repoTokenRiskTier              : RiskTier       := classifyToken specTermRepoToken
  purchaseTokenRiskTier          : RiskTier       := classifyToken specUsdc
  hasReentrancyGuard             : Bool           := false
  hasReadOnlyReentrancyLock      : Bool           := false
  underwaterDefaultShortfallSeam : Bool           := true
  deriving DecidableEq, Repr

def canonicalTermFinanceSpec : TermFinanceCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Term Finance is pinned to `HardforkConfig.cancun`; UUPS-upgradeable `TermRepoToken` and
    underlying `specUsdc` both classify as `tier4UpgradeableAdmin`. -/
theorem term_finance_callspec_risk_profile :
    canonicalTermFinanceSpec.hardfork = HardforkConfig.cancun ∧
    canonicalTermFinanceSpec.repoToken.flags.isUpgradeable = true ∧
    canonicalTermFinanceSpec.repoToken.flags.feeBps = 0 ∧
    canonicalTermFinanceSpec.repoTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalTermFinanceSpec.purchaseTokenRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `submitRepurchase`)**:
    Under `TermGlobalInv s`, borrower repurchase preserves `TermGlobalInv`, `totalRepoSupply`, `repoBalances`,
    and `shortfallHaircutMantissa`, while conserving `totalOutstandingExposure + totalRepurchaseCollected`. -/
theorem term_finance_repurchase_hoare_spec (s s' : TermWorld) (b : TermAccount) (amt : Nat)
    (hInv : TermGlobalInv s) (hStep : stepRepoLifecycle s (.submitRepurchase b amt) = .ok s') :
    TermGlobalInv s' ∧ s'.totalRepoSupply = s.totalRepoSupply ∧ s'.repoBalances = s.repoBalances ∧
    s'.shortfallHaircutMantissa = s.shortfallHaircutMantissa ∧
    s'.totalOutstandingExposure + s'.totalRepurchaseCollected =
      s.totalOutstandingExposure + s.totalRepurchaseCollected := by
  have hInv' := stepRepoLifecycle_preserves_inv s (.submitRepurchase b amt) s' hInv hStep
  have hDebt := hInv.2.1
  have hLeB : s.repurchaseDebt b ≤ s.totalOutstandingExposure := by
    have : s.repurchaseDebt b ≤ sumAcc s.repurchaseDebt := by cases b <;> simp [sumAcc] <;> omega
    omega
  simp only [stepRepoLifecycle] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩
  injection hStep with hEq; subst hEq; dsimp; exact ⟨hInv', rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Underwater Default Pro-Rata Shortfall & Redemption Lock)**:
    Downstream protocols integrating `TermRepoToken` / `redeemTermRepoTokens` MUST account for
    `EncumberedCollateralRemaining` redemption locks and pro-rata shortfall haircuts (`0.6e18`). -/
theorem term_finance_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      stepRepoLifecycle witnessTermInit (.clearAuction .alice .bob 1_050_000 500_000) = .ok s1 ∧ TermGlobalInv s1 ∧
      stepDefaultAdmin s1 .advanceToMaturity = .ok s2 ∧ TermGlobalInv s2 ∧
      stepRepoLifecycle s2 (.redeemTermRepoTokens .alice 1_050_000) = .error (.Revert "EncumberedCollateralRemaining") ∧
      stepDefaultAdmin s2 (.batchDefault .bob .liquidator 630_000 500_000) = .ok s3 ∧ TermGlobalInv s3 ∧
      s3.encumberedCollateral = 0 ∧ s3.totalOutstandingExposure = 420_000 ∧ s3.totalRepurchaseCollected = 630_000 ∧
      stepRepoLifecycle s3 (.redeemTermRepoTokens .alice 1_050_000) = .ok s4 ∧ TermGlobalInv s4 ∧
      s4.totalRepoSupply = 0 ∧ s4.shortfallHaircutMantissa = 600_000_000_000_000_000 ∧
      s3.totalRepurchaseCollected - s4.totalRepurchaseCollected < 1_050_000 :=
  counterexample_term_finance_underwater_default_shortfall_seam.2

end Evm.Protocols.TermFinance
