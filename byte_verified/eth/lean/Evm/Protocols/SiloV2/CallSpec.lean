/-
  Evm/Protocols/SiloV2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Silo V2 (`Silo.sol`)
  Exports `SiloV2CallSpec` (pinned to `HardforkConfig.cancun`) and `silov2_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - `CrossReentrancyGuard.sol:10`: EIP-1153 `transient _crossReentrantStatus` (Cancun hardfork required).
    - `SiloERC4626Lib.sol:74-76, 133-136`: `ProtectedProtection` isolates non-borrowable deposits;
      `fee-on-transfer is ignored` → solvency requires `tier0Safe` (`feeBps = 0`) underlying assets.
    - `Silo.sol:36-79`: ERC-4626 collateral share token (`ShareCollateralToken`), immutable pair with hooks.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SiloV2.Global

namespace Evm.Protocols.SiloV2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Silo V2 `ShareCollateralToken` (`Silo.sol:36`, ERC-4626 share token). -/
def specSiloCollShare : TokenSpec :=
  { tokenAddr := addr 0x5110
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Silo V2 (`Silo.sol`). -/
structure SiloV2CallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  shareTokenSpec               : TokenSpec      := specSiloCollShare
  shareTokenRiskTier           : RiskTier       := classifyToken specSiloCollShare
  requiredUnderlyingTier       : RiskTier       := .tier0Safe -- `SiloLendingLib.sol:87`: fee-on-transfer ignored
  usesTransientReentrancyGuard : Bool           := true       -- EIP-1153 `CrossReentrancyGuard.sol:10`
  hasReadOnlyReentrancySurface : Bool           := true       -- `SiloERC4626Lib.sol:74`: view reentrancy noted
  isolatesProtectedCollateral  : Bool           := true       -- `SiloERC4626Lib.sol:133-136`: `ProtectedProtection`
  badDebtDilutesCollateralLps  : Bool           := true       -- Isolated pair bad debt socialized on collateral LPs
  preservesSolvency            : ∀ (init : SiloV2World → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepUser stepLiquidate) s → GlobalInv s
  frameUserPreservesConfig     : ∀ s a s', stepUser s a = .ok s' →
    s'.maxLtvBps = s.maxLtvBps ∧ s'.ltBps = s.ltBps ∧ s'.collPrice = s.collPrice ∧ s'.asset = s.asset
  frameLiqPreservesProtected   : ∀ s a s', stepLiquidate s a = .ok s' →
    s'.protectedAssets = s.protectedAssets ∧ s'.totalProtShares = s.totalProtShares ∧
    s'.maxLtvBps = s.maxLtvBps ∧ s'.ltBps = s.ltBps ∧ s'.asset = s.asset

private theorem silov2_frame_user_config (s : SiloV2World) (a : UserAction) (s' : SiloV2World)
    (hStep : stepUser s a = .ok s') :
    s'.maxLtvBps = s.maxLtvBps ∧ s'.ltBps = s.ltBps ∧ s'.collPrice = s.collPrice ∧ s'.asset = s.asset := by
  cases a <;> (simp only [stepUser] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem silov2_frame_liq_protected (s : SiloV2World) (a : LiquidateAction) (s' : SiloV2World)
    (hStep : stepLiquidate s a = .ok s') :
    s'.protectedAssets = s.protectedAssets ∧ s'.totalProtShares = s.totalProtShares ∧
    s'.maxLtvBps = s.maxLtvBps ∧ s'.ltBps = s.ltBps ∧ s'.asset = s.asset := by
  cases a <;> (simp only [stepLiquidate] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Canonical verified `SiloV2CallSpec` instance for `Evm.Ecosystem.CrossProtocolTop85`. -/
def canonicalSiloV2CallSpec : SiloV2CallSpec where
  preservesSolvency          := silov2_solvency_inductive
  frameUserPreservesConfig   := silov2_frame_user_config
  frameLiqPreservesProtected := silov2_frame_liq_protected

/-- Hardfork (`Cancun` / EIP-1153) & security-boundary classification for Silo V2 (`Silo.sol`). -/
theorem silov2_risk_classification :
    canonicalSiloV2CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalSiloV2CallSpec.hardfork ∧
    canonicalSiloV2CallSpec.shareTokenRiskTier = .tier0Safe ∧
    canonicalSiloV2CallSpec.requiredUnderlyingTier = .tier0Safe ∧
    canonicalSiloV2CallSpec.usesTransientReentrancyGuard = true ∧
    canonicalSiloV2CallSpec.isolatesProtectedCollateral = true ∧
    canonicalSiloV2CallSpec.badDebtDilutesCollateralLps = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop85`:
    bad debt in an isolated Silo pair dilutes borrowable collateral lenders (`1_000` → `500`),
    while non-borrowable `protectedAssets = 500` stays 100% isolated and withdraws cleanly. -/
theorem silov2_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5,
      GlobalInv witnessSiloState ∧ stepUser witnessSiloState (.borrow charlieAddr 800) = .ok s1 ∧
      stepLiquidate s1 (.oracleUpdate 3_000) = .ok s2 ∧ isSolventBorrower s2 charlieAddr = false ∧
      stepLiquidate s2 (.liquidate charlieAddr 300 1_000) = .ok s3 ∧
      stepLiquidate s3 (.realizeBadDebt charlieAddr 500) = .ok s4 ∧
      Reachable (silov2System (· = witnessSiloState)) s4 ∧ GlobalInv s4 ∧
      convertToAssetsColl (witnessSiloState.userCollShares aliceAddr)
        witnessSiloState.collateralAssets witnessSiloState.totalCollShares = 1_000 ∧
      convertToAssetsColl (s4.userCollShares aliceAddr) s4.collateralAssets s4.totalCollShares = 500 ∧
      stepUser s4 (.withdrawCollateral aliceAddr 1_000) = .error (.Revert "NotEnoughLiquidity") ∧
      s4.protectedAssets = 500 ∧ stepUser s4 (.withdrawProtected bobAddr 500) = .ok s5 ∧ s5.protectedAssets = 0 :=
  counterexample_silov2_isolated_bad_debt_seam

end Evm.Protocols.SiloV2
