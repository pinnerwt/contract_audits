/-
  Evm/Protocols/Tokemak/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Tokemak AUTOfinance
  (`AutopoolETH.sol` — ERC-4626 Automated Liquidity Vault, #82, $21.0M TVL)

  Exports `TokemakCallSpec` (pinned to `HardforkConfig.cancun`) and `tokemak_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - Pinned hardfork: `HardforkConfig.cancun` (Ethereum mainnet; Solidity `0.8.17`).
    - Token Risk: base asset WETH (`AutopoolETH.sol:84, 521-523`) is standard ERC-20 (`tier0Safe`);
      AutopoolETH itself is an ERC-4626 vault behind an `Initializable` clone (`L46, 236`) with
      role-gated `flashRebalance` (`Roles.SOLVER`, `L906`) and `recover` (`Autopool4626.sol:145-176`,
      where tracked-asset checks at `L161-167` are commented out).
    - Reentrancy / Read-Only Boundary: `deposit`, `mint`, `withdraw`, `redeem`, `updateDebtReporting`,
      and `flashRebalance` carry `nonReentrant` (`AutopoolETH.sol:279, 309, 334, 365, 805, 906`),
      and `trackNavOps` / `ensureNoNavOps` (`L195-207`) prevent cross-vault NAV manipulation during
      rebalances; however `flashRebalance` omits `noNavPerShareDecrease`.
    - Cross-Protocol Seam: solver rebalance slippage reduces `totalDebt` and `navPerShare`, while
      illiquid destination pools block `redeem` (`IlliquidDestinationPool` / `TooFewAssets`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Tokemak.Global

namespace Evm.Protocols.Tokemak
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Tokemak `AutopoolETH` base asset (WETH, `AutopoolETH.sol:84`). -/
def specWeth : TokenSpec :=
  { tokenAddr := addr 0xC02a
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Tokemak AUTOfinance (`AutopoolETH.sol`). -/
structure TokemakCallSpec where
  hardfork                      : HardforkConfig := HardforkConfig.cancun
  baseAsset                     : TokenSpec      := specWeth
  baseAssetRiskTier             : RiskTier       := classifyToken specWeth
  deadShareInitBurn             : Bool           := true  -- `AutopoolETH.sol:63, 259` (`WETH_INIT_DEPOSIT`)
  navDecreaseGuardOnUserOps     : Bool           := true  -- `AutopoolETH.sol:187-191, 280, 336, 367`
  navDecreaseGuardOnRebalance   : Bool           := false -- `AutopoolETH.sol:902-906` (`flashRebalance` omits it)
  trackNavOpsCrossVaultLock     : Bool           := true  -- `AutopoolETH.sol:195-207, 807, 906`
  recoverMissingAssetCheck      : Bool           := true  -- `Autopool4626.sol:161-167` (commented out)
  deriving DecidableEq, Repr

def canonicalTokemakSpec : TokemakCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**. -/
theorem tokemak_callspec_risk_profile :
    canonicalTokemakSpec.hardfork = HardforkConfig.cancun ∧
    canonicalTokemakSpec.baseAssetRiskTier = .tier0Safe ∧
    canonicalTokemakSpec.deadShareInitBurn = true ∧
    canonicalTokemakSpec.navDecreaseGuardOnUserOps = true ∧
    canonicalTokemakSpec.navDecreaseGuardOnRebalance = false ∧
    canonicalTokemakSpec.trackNavOpsCrossVaultLock = true ∧
    canonicalTokemakSpec.recoverMissingAssetCheck = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `AutopoolETH.flashRebalance`)**:
    Under `TokemakGlobalInv s`, `rebalance` preserves `TokemakGlobalInv`, `totalIdle`, `totalSupply`,
    `paused`, `userShares`, and `asset`, while updating `totalDebt := s.totalDebt - debtOut + debtIn`. -/
theorem tokemak_rebalance_hoare_spec (s s' : TokemakWorld) (debtOut debtIn newLiq : Nat)
    (hInv : TokemakGlobalInv s)
    (hStep : stepRebalance s (.rebalance debtOut debtIn newLiq) = .ok s') :
    TokemakGlobalInv s' ∧ s'.totalIdle = s.totalIdle ∧ s'.totalSupply = s.totalSupply ∧
    s'.paused = s.paused ∧ s'.userShares = s.userShares ∧ s'.asset = s.asset ∧
    s'.totalDebt = s.totalDebt - debtOut + debtIn := by
  have hInv' := stepRebalance_preserves_inv s (.rebalance debtOut debtIn newLiq) s' hInv hStep
  simp only [stepRebalance] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    Solver `flashRebalance` slippage reduces `totalDebt` and `navPerShare`, while illiquid
    destination pools block `redeem` (`IlliquidDestinationPool`), creating redemption-DoS and
    NAV-haircut risk for downstream lending / LRT integrators holding AutopoolETH shares. -/
theorem tokemak_cross_protocol_seam :
    ∃ s1 s2 s3,
      TokemakGlobalInv initTokemakWorld ∧
      stepUser initTokemakWorld (.deposit .alice 900000) = .ok s1 ∧
      stepRebalance s1 (.deployIdle 900000 0) = .ok s2 ∧
      stepRebalance s2 (.rebalance 900000 810000 0) = .ok s3 ∧
      TokemakGlobalInv s3 ∧
      s3.totalDebt < s2.totalDebt ∧
      s3.navPerShare < s2.navPerShare ∧
      stepUser s3 (.redeem .alice 900000) = .error (.Revert "IlliquidDestinationPool") :=
  counterexample_tokemak_rebalance_loss_and_illiquidity_seam

end Evm.Protocols.Tokemak
