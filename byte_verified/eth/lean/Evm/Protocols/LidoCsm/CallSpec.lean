/-
  Evm/Protocols/LidoCsm/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Lido CSM v3

  Exports `LidoCsmCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop125`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet Lido Staking Module).
    - Token Risk Classification (`TokenRiskProfile`):
        * Bond storage asset (`specStEth`): `tier4UpgradeableAdmin` (upgradeable + rebasing stETH).
        * Wrapped deposit/claim asset (`specWstEth`): `tier0Safe` (immutable ERC-20 wrapper).
    - Reentrancy & Integration Boundary:
        * `Accounting` stores operator bonds in stETH shares (`BondCore.sol:31`) while bond curves,
          locks, and `bondDebt` are ETH-denominated (`Accounting.sol:527-535`).
        * `CSModule.obtainDepositData` (`CSModule.sol:95-98`) does not refresh depositable counts
          prior to queue processing, so negative stETH rebases can expose unbonded keys and cause
          `settleLockedBond`/`penalize` to create unbacked `bondDebt > 0` absorbed by Lido stETH holders.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.LidoCsm.Global

namespace Evm.Protocols.LidoCsm

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Lido Community Staking Module (CSM v3). -/
structure LidoCsmCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  bondAsset                    : TokenSpec      := specStEth
  wrappedDepositAsset          : TokenSpec      := specWstEth
  bondAssetRiskTier            : RiskTier       := classifyToken specStEth
  wrappedDepositRiskTier       : RiskTier       := classifyToken specWstEth
  pausableAccounting           : Bool           := true
  ethDenominatedDebtAndLock    : Bool           := true
  negativeRebaseUnbackedSeam   : Bool           := true
  deriving DecidableEq, Repr

def canonicalLidoCsmSpec : LidoCsmCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Lido CSM v3 is pinned to `HardforkConfig.cancun`; its rebasing/upgradeable `stETH` bond asset
    classifies as `tier4UpgradeableAdmin`, while `wstETH` classifies as `tier0Safe` (`isSafeErc20`). -/
theorem lido_csm_callspec_risk_profile :
    canonicalLidoCsmSpec.hardfork = HardforkConfig.cancun ∧
    canonicalLidoCsmSpec.bondAssetRiskTier = .tier4UpgradeableAdmin ∧
    canonicalLidoCsmSpec.wrappedDepositRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalLidoCsmSpec.wrappedDepositAsset ∧
    canonicalLidoCsmSpec.pausableAccounting = true ∧
    canonicalLidoCsmSpec.ethDenominatedDebtAndLock = true ∧
    canonicalLidoCsmSpec.negativeRebaseUnbackedSeam = true := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  exact (tier0_implies_safe_and_immutable specWstEth rfl).1

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Accounting.recoverStETHShares`)**:
    Under `LidoCsmGlobalInv s`, `recoverStEthShares` (`Accounting.sol:367-371`) preserves
    `LidoCsmGlobalInv`, leaves `totalBondShares`, `bondShares`, `bondDebt`, `lockedBond`, and
    `FeeDistributor` state unchanged, and sets `actualAccountingShares = totalBondShares`. -/
theorem lido_csm_recover_hoare_spec (s s' : LidoCsmWorld)
    (hInv : LidoCsmGlobalInv s)
    (hStep : stepBond s .recoverStEthShares = .ok s') :
    LidoCsmGlobalInv s' ∧
    s'.totalBondShares = s.totalBondShares ∧
    s'.actualAccountingShares = s.totalBondShares ∧
    s'.bondShares = s.bondShares ∧
    s'.bondDebt = s.bondDebt ∧
    s'.totalClaimableShares = s.totalClaimableShares := by
  have hInv' := stepBond_preserves_inv s .recoverStEthShares s' hInv hStep
  simp only [stepBond] at hStep; injection hStep with hEq; subst hEq
  have hSolv := hInv.2.2.2.1
  exact ⟨hInv', rfl, by dsimp; omega, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Negative-Rebase + Unbacked Penalty Debt Seam)**:
    Downstream stETH/wstETH integrators MUST account for Lido CSM's share-vs-ETH denomination
    mismatch: a negative stETH rebase (`1000 → 800 ETH`) pushes operator bond below `requiredBond`
    (`CSModule.sol:95-98`), and `settleLockedBond` (`Accounting.sol:311-326`, `BondCore.sol:184-187`)
    burns all operator shares while leaving unbacked `bondDebt = 0.4 ETH > 0` socialized across
    Lido stETH holders despite `LidoCsmGlobalInv` holding. -/
theorem lido_csm_cross_protocol_seam :
    ∃ s1 s2 s3,
      stepPenalty witnessCsmState (.stEthRebase (800 * WAD)) = .ok s1 ∧
      ethByShares s1 (s1.bondShares 1) < requiredBond s1 1 ∧
      stepPenalty s1 (.lockBond 1 (2 * WAD)) = .ok s2 ∧
      stepPenalty s2 (.settleLockedBond 1) = .ok s3 ∧
      LidoCsmGlobalInv s3 ∧
      s3.bondShares 1 = 0 ∧
      s3.bondDebt 1 = 4 * 10 ^ 17 :=
  counterexample_lido_csm_negative_rebase_unbacked_penalty_debt

end Evm.Protocols.LidoCsm
