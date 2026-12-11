/-
  Evm/Protocols/Prisma/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Prisma Finance (`mkUSD` LST CDP)

  Exports `PrismaCallSpec` (pinned to `HardforkConfig.cancun`) and `prisma_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop125`.
  Source-verified (`BorrowerOperations.sol`, `TroveManager.sol`, `DelegatedOps.sol`, Solidity `0.8.19`):
  - `mkUSD` (`DebtToken.sol`) is a standard 18-decimal ERC-20 (`tier0Safe` transfer mechanics).
  - Core CDP preserves multi-account collateral & debt conservation (`prisma_solvency_inductive`).
  - Critical authorization seam: `DelegatedOps.callerOrDelegated(account)` (`DelegatedOps.sol:24-27`)
    transfers collateral/debt to `msg.sender` while mutating `account`'s trove; granting persistent
    `setDelegateApproval` (`DelegatedOps.sol:29-32`) to any flashloan/migrator zap that omits
    `account == msg.sender` validation exposes the delegator's trove to arbitrary third-party hijack
    (`counterexample_prisma_delegate_approval_hijack_seam`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Prisma.Global

namespace Evm.Protocols.Prisma
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for Prisma `mkUSD` (`core/DebtToken.sol`). -/
def mkUsdVerifiedTokenSpec : TokenSpec := {
  tokenAddr := addr 0x4591
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := false, isUpgradeable := false }
}

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Prisma Finance CDP. -/
structure PrismaCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  debtTokenSpec              : TokenSpec      := mkUsdVerifiedTokenSpec
  debtRiskTier               : RiskTier       := classifyToken mkUsdVerifiedTokenSpec
  hasDelegatedOps            : Bool           := true  -- `DelegatedOps.sol:22-32`
  transfersToCallerOnDelegate: Bool           := true  -- `BorrowerOperations.sol:388-399, 419`
  unvalidatedZapCallbackSeam : Bool           := true  -- historical `MigrateTroveZap` callback seam
  reentrancyGuard            : Bool           := false -- no ReentrancyGuard on `BorrowerOperations`

def canonicalPrismaCallSpec : PrismaCallSpec := {}

/-- `PrismaCallSpec` is pinned to `HardforkConfig.cancun`, `mkUSD` is `tier0Safe` at the ERC-20
    layer, and the `DelegatedOps` / `MigrateTroveZap` authorization seam is explicitly flagged. -/
theorem prisma_risk_classification :
    canonicalPrismaCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalPrismaCallSpec.debtRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalPrismaCallSpec.debtTokenSpec ∧
    canonicalPrismaCallSpec.hasDelegatedOps = true ∧
    canonicalPrismaCallSpec.unvalidatedZapCallbackSeam = true := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`openTrove`)**: preserves `GlobalInv`, increases `activeColl`
    by `coll` and `totalDebt` by `debt`, and leaves `delegateApproved`, `mcrBps`, `collPrice` unchanged. -/
theorem prisma_openTrove_call_spec (s s' : PrismaWorld) (caller account : Address) (coll debt : Nat)
    (hInv : GlobalInv s) (hCall : stepTrove s (.openTrove caller account coll debt) = .ok s') :
    GlobalInv s' ∧ s'.activeColl = s.activeColl + coll ∧ s'.totalDebt = s.totalDebt + debt ∧
    s'.delegateApproved = s.delegateApproved ∧ s'.mcrBps = s.mcrBps ∧ s'.collPrice = s.collPrice := by
  have hInv' := stepTrove_preserves_inv s (.openTrove caller account coll debt) s' hInv hCall
  unfold stepTrove at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`setDelegateApproval`)**: preserves `GlobalInv` and leaves
    all collateral, debt, and oracle parameters unchanged (`DelegatedOps.sol:29-32`). -/
theorem prisma_setDelegateApproval_call_spec (s s' : PrismaWorld) (owner : Address) (approved : Bool)
    (hInv : GlobalInv s) (hCall : stepDelegateLiq s (.setDelegateApproval owner approved) = .ok s') :
    GlobalInv s' ∧ s'.activeColl = s.activeColl ∧ s'.totalDebt = s.totalDebt ∧
    s'.delegateApproved owner = approved := by
  have hInv' := stepDelegateLiq_preserves_inv s (.setDelegateApproval owner approved) s' hInv hCall
  unfold stepDelegateLiq at hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, by simp⟩

/-- **Cross-Protocol Seam Boundary (`Evm.Ecosystem.CrossProtocolTop125`)**:
    Integrators & vaults delegating to Prisma periphery zaps cannot rely on `BorrowerOperations`
    alone to enforce caller-owner binding; any approved delegate with an unvalidated flashloan
    callback permits arbitrary third-party trove collateral extraction while preserving CDP solvency. -/
theorem prisma_cross_protocol_seam :
    ∃ s2 s3 victim attacker,
      attacker ≠ victim ∧
      Reachable prismaSystem s2 ∧ Reachable prismaSystem s3 ∧
      s2.troveColl victim = 1000 ∧ s3.troveColl victim = 600 ∧
      s3.troveDebt victim = 1000 ∧ GlobalInv s3 :=
  counterexample_prisma_delegate_approval_hijack_seam

end Evm.Protocols.Prisma
