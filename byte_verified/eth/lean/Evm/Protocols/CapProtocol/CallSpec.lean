/-
  Evm/Protocols/CapProtocol/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Cap Protocol (`cUSD`)

  Exports `CapCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop65`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `CapToken` (`cUSD`, `CapToken.sol:10, 38`): `UUPSUpgradeable` + `PausableUpgradeable` (`Vault.sol:26, 153-160`),
          0 transfer fee, non-rebasing, no ERC-777 callback hook, no per-address blacklist, YET UUPS upgradeable
          proxy with access-controlled mint/pause/asset-basket parameters → `tier4UpgradeableAdmin`.
        * Backing collateral (`specUsdc`): `tier4UpgradeableAdmin` (upgradeable + blacklistable).
    - Reentrancy Boundary: `Vault.burn`/`redeem` execute `_burn(msg.sender, _amountIn)` BEFORE `divest` and
      `VaultLogic.burn`/`redeem` decrement `totalSupplies` BEFORE `safeTransfer` (`Vault.sol:69-84`,
      `VaultLogic.sol:150-153`, CEI). `VaultLogic.borrow` increments `totalBorrows` BEFORE `safeTransfer`
      (`VaultLogic.sol:193-194`, CEI).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CapProtocol.Global

namespace Evm.Protocols.CapProtocol

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Cap Protocol `cUSD` (`CapToken.sol:10` — UUPS upgradeable, 0 fee, non-rebasing). -/
def specCUsd : TokenSpec :=
  { tokenAddr := addr 0xC05D
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Cap Protocol (`CapToken`/`Vault` + `Lender` + `Delegation`). -/
structure CapCallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun
  cUsdToken            : TokenSpec      := specCUsd
  collateralToken      : TokenSpec      := specUsdc
  cUsdRiskTier         : RiskTier       := classifyToken specCUsd
  collateralRiskTier   : RiskTier       := classifyToken specUsdc
  hasTransferCallback  : Bool           := false
  vaultBurnBorrowCEI   : Bool           := true
  utilizationBurnSeam  : Bool           := true
  restakerSlashingSeam : Bool           := true
  deriving DecidableEq, Repr

def canonicalCapSpec : CapCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Cap Protocol is pinned to `HardforkConfig.cancun`; `cUSD` satisfies `isSafeErc20` on ERC-20 transfers
    (0 fee, non-rebasing, no callback hook, no blacklist) while UUPS upgradeability places it in
    `tier4UpgradeableAdmin`. -/
theorem cap_callspec_risk_profile :
    canonicalCapSpec.hardfork = HardforkConfig.cancun ∧
    isSafeErc20 canonicalCapSpec.cUsdToken ∧
    canonicalCapSpec.cUsdToken.flags.isUpgradeable = true ∧
    canonicalCapSpec.cUsdRiskTier = .tier4UpgradeableAdmin ∧
    canonicalCapSpec.collateralRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Vault.borrow`)**:
    Under `CapGlobalInv s`, a covered agent borrow preserves `CapGlobalInv`, `cUsdTotalSupply`,
    `userCUsd`, and `restakedCoverage`, while conserving `vaultCollateralBal + agentBorrowed`. -/
theorem cap_borrow_hoare_spec (s s' : CapWorld) (amt : Nat)
    (hInv : CapGlobalInv s) (hStep : stepAgentSlash s (.borrow amt) = .ok s') :
    CapGlobalInv s' ∧ s'.cUsdTotalSupply = s.cUsdTotalSupply ∧ s'.userCUsd = s.userCUsd ∧
    s'.restakedCoverage = s.restakedCoverage ∧
    s'.vaultCollateralBal + s'.agentBorrowed = s.vaultCollateralBal + s.agentBorrowed := by
  have hInv' := stepAgentSlash_preserves_inv s (.borrow amt) s' hInv hStep
  simp only [stepAgentSlash] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hRes, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; dsimp; exact ⟨hInv', rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Utilization Burn DoS & Restaker Slashing Dependency)**:
    Downstream protocols relying on instant `cUSD` redemption (`Vault.burn`/`redeem`) MUST account for
    covered-agent borrow utilization blocking instant redemption (`InsufficientReserves`) and agent
    default recovery depending on live `Delegation` restaker slashing coverage (`NoSlashableCollateral`). -/
theorem cap_cross_protocol_seam :
    ∃ s1, stepAgentSlash witnessCapState (.borrow 800) = .ok s1 ∧ CapGlobalInv s1 ∧
      s1.vaultCollateralBal < 500 ∧
      stepMintRedeem s1 (.burn .alice 500 0) = .error (.Revert "InsufficientReserves") ∧
      (∃ s2 s3, stepAgentSlash s1 (.liquidateAndSlash 800) = .ok s2 ∧ CapGlobalInv s2 ∧
        s2.restakedCoverage < s1.restakedCoverage ∧
        stepMintRedeem s2 (.burn .alice 500 0) = .ok s3 ∧ CapGlobalInv s3) ∧
      (∃ sBad, stepAgentSlash s1 (.updateCoverage 0) = .ok sBad ∧ CapGlobalInv sBad ∧
        stepAgentSlash sBad (.liquidateAndSlash 800) = .error (.Revert "NoSlashableCollateral")) :=
  counterexample_cap_utilization_and_default_seam.2

end Evm.Protocols.CapProtocol
