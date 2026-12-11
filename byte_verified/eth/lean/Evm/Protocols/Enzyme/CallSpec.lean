/-
  Evm/Protocols/Enzyme/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Enzyme Finance
  (`ComptrollerLib.sol` + `VaultLib.sol`)

  Exports `EnzymeCallSpec` (pinned to `HardforkConfig.cancun`) and `enzyme_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Solidity `0.6.12`).
    - Token Risk (`TokenRiskProfile`): Enzyme `VaultProxy` shares are upgradeable via `Dispatcher` /
      `FundDeployer` (`VaultLib.sol:234-238`, `ComptrollerLib.sol:253-260`) and enforce `sharesActionTimelock`
      in `transfer`/`transferFrom` (`VaultLib.sol:574-599`), classified `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `buyShares` (`L617`), `redeemSharesInKind` (`L788`), and `callOnExtension`
      (`L221`) all share the `locksReentrance` mutex (`L118-123`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Enzyme.Global

namespace Evm.Protocols.Enzyme
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Enzyme `VaultProxy` shares (`VaultLib.sol:37, 234-238, 574-599`). -/
def specEnzymeVaultShares : TokenSpec :=
  { tokenAddr := addr 0xE112
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Enzyme Finance (`ComptrollerLib.sol` + `VaultLib.sol`). -/
structure EnzymeCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  vaultSharesToken        : TokenSpec      := specEnzymeVaultShares
  vaultSharesRiskTier     : RiskTier       := classifyToken specEnzymeVaultShares
  buySharesNonReentrant   : Bool           := true  -- `locksReentrance` (`ComptrollerLib.sol:617`)
  redeemNonReentrant      : Bool           := true  -- `locksReentrance` (`ComptrollerLib.sol:788`)
  transferChecksTimelock  : Bool           := true  -- `VaultLib.sol:575, 593-599` -> `ComptrollerLib.sol:1002, 1014`
  usesReceivedAmountDelta : Bool           := true  -- `__transferFromWithReceivedAmount` (`ComptrollerLib.sol:645, 705-716`)
  managerCanReduceGav     : Bool           := true  -- `callOnExtension` (`ComptrollerLib.sol:218-231`)
  deriving DecidableEq, Repr

def canonicalEnzymeSpec : EnzymeCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `VaultProxy` shares are `tier4UpgradeableAdmin` with
    `locksReentrance` on buy/redeem, transfer-time timelock enforcement, and balance-delta deposits. -/
theorem enzyme_callspec_risk_profile :
    canonicalEnzymeSpec.hardfork = HardforkConfig.cancun ∧
    canonicalEnzymeSpec.vaultSharesToken.flags.isRebasing = false ∧
    canonicalEnzymeSpec.vaultSharesToken.flags.isUpgradeable = true ∧
    canonicalEnzymeSpec.vaultSharesRiskTier = .tier4UpgradeableAdmin ∧
    canonicalEnzymeSpec.buySharesNonReentrant = true ∧
    canonicalEnzymeSpec.redeemNonReentrant = true ∧
    canonicalEnzymeSpec.transferChecksTimelock = true ∧
    canonicalEnzymeSpec.usesReceivedAmountDelta = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `buyShares`)**:
    Preserves `EnzymeGlobalInv`, `sharesActionTimelock`, `blockTimestamp`, and `asset`,
    and increases `gavAssets` by `deliveredAmount s.asset investmentAmount`. -/
theorem enzyme_buyShares_hoare_spec (s s' : EnzymeWorld) (buyer : EnzymeAccount)
    (investmentAmount minSharesQuantity : Nat) (hInv : EnzymeGlobalInv s)
    (hStep : stepInvestor s (.buyShares buyer investmentAmount minSharesQuantity) = .ok s') :
    EnzymeGlobalInv s' ∧ s'.sharesActionTimelock = s.sharesActionTimelock ∧
    s'.blockTimestamp = s.blockTimestamp ∧ s'.asset = s.asset ∧
    s'.gavAssets = s.gavAssets + deliveredAmount s.asset investmentAmount := by
  have hInv' := stepInvestor_preserves_inv s (.buyShares buyer investmentAmount minSharesQuantity) s' hInv hStep
  simp only [stepInvestor] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    `sharesActionTimelock` blocks immediate redeem & transfer after `buyShares` while a manager
    losing trade drops GAV by 40%, reducing redeemable payout from `100e18` to `60e18`. -/
theorem enzyme_cross_protocol_seam :
    ∃ s1 s2 s3 s4,
      EnzymeGlobalInv initEnzymeVault ∧
      stepInvestor initEnzymeVault (.buyShares .alice (100 * SHARES_UNIT) 1) = .ok s1 ∧
      stepInvestor s1 (.redeemSharesInKind .alice (100 * SHARES_UNIT)) = .error (.Revert "Shares action timelocked") ∧
      stepInvestor s1 (.transferShares .alice .bob (100 * SHARES_UNIT)) = .error (.Revert "Shares action timelocked") ∧
      stepManager s1 (.executeTrade true (40 * SHARES_UNIT)) = .ok s2 ∧
      stepManager s2 (.advanceTime 86400) = .ok s3 ∧
      calcRedeemPayout s3 (100 * SHARES_UNIT) = 60 * SHARES_UNIT ∧
      calcRedeemPayout s3 (100 * SHARES_UNIT) < 100 * SHARES_UNIT ∧
      stepInvestor s3 (.redeemSharesInKind .alice (100 * SHARES_UNIT)) = .ok s4 ∧
      EnzymeGlobalInv s4 ∧ s4.totalShares = 0 ∧ s4.gavAssets = 0 :=
  counterexample_enzyme_timelock_and_gav_drop_seam

end Evm.Protocols.Enzyme
