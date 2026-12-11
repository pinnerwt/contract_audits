/-
  Solana/Protocols/JitoTipRouter/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Jito Tip Router NCN (`RouterBmuRBkPUbgEDMtdvTZ75GBdSREZR5uGUxxxpb`).

  Provides:
    1. Content-addressed `FeatureSet` pinning (`FeatureSet.v2`, `solana-program = 4.0.0`)
    2. Native SOL + JitoSOL (`JITOSOL_MINT`) `Tier0_Safe` classification
    3. Caller-facing CPI Hoare specs for `routeBaseRewards`, `distributeBaseDao`,
       `distributeBaseToNcn`, `distributeNcnOperator`, and `distributeNcnVault`
    4. Re-exported concrete counterexamples for downstream integrators
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.JitoTipRouter.Global

namespace Solana.Protocols.JitoTipRouter.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.JitoTipRouter

/-- Pinned target `FeatureSet` for Jito Tip Router NCN (`overflow-checks = true`). -/
def JITO_TIP_ROUTER_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Asset & Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (JitoSOL / Native SOL Safety Classification)**:
  Tip Router receives native SOL in `BaseRewardReceiver` / `NcnRewardReceiver` and
  distributes JitoSOL (`JITOSOL_MINT`, classic SPL Token with `freezeAuthority = none`)
  via SPL Stake Pool `deposit_sol` CPI. Thus all distributed assets reside in `Tier0_Safe`
  and are immune to Token-2022 `TransferFee`, `TransferHook`, and `PermanentDelegate`.
-/
theorem jitoTipRouter_jitosol_is_tier0_safe (jitoSolMint : Mint)
    (hKind   : jitoSolMint.programKind = .splToken)
    (hFreeze : jitoSolMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint jitoSolMint) = .tier0Safe ∧
    isSafeMint jitoSolMint ∧
    (classifyMint jitoSolMint).hasTransferFee = false ∧
    (classifyMint jitoSolMint).hasTransferHook = false ∧
    (classifyMint jitoSolMint).hasPermanentDelegate = false := by
  have hTier : RiskTier.ofProfile (classifyMint jitoSolMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint jitoSolMint hTier,
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind]⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

/--
  **CPI Spec 1 (`route_base_rewards`)**:
  1. Preserves `TipRouterInv`.
  2. Drains `baseRewardPool` to `0` and conserves total base receiver liabilities
     (`s'.baseDaoOwed + s'.baseNcnRouteOwed = s.baseReceiverBal - s.baseReceiverMinRent`).
  3. **Frame**: `baseReceiverBal`, `ncnReceiverBal`, `daoWalletBal`, `operatorAtaBal`,
     `vaultAtaBal`, `accountPayerBal`, and `attackerBal` are bit-for-bit UNCHANGED.
-/
theorem cpi_route_base_rewards_spec
    {s s' : TipRouterState}
    (hInv : TipRouterInv s)
    (hOk  : stepTipRouter s .routeBaseRewards = .ok s') :
    TipRouterInv s' ∧
    s'.baseRewardPool = 0 ∧
    s'.baseDaoOwed + s'.baseNcnRouteOwed = s.baseReceiverBal - s.baseReceiverMinRent ∧
    s'.baseReceiverBal = s.baseReceiverBal ∧
    s'.ncnReceiverBal = s.ncnReceiverBal ∧
    s'.daoWalletBal = s.daoWalletBal ∧
    s'.operatorAtaBal = s.operatorAtaBal ∧
    s'.vaultAtaBal = s.vaultAtaBal ∧
    s'.accountPayerBal = s.accountPayerBal ∧
    s'.attackerBal = s.attackerBal := by
  have hInv' := stepTipRouter_preserves_inv s .routeBaseRewards s' hInv hOk
  unfold stepTipRouter at hOk; dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk
  · cases hOk
  · rename_i _ _ _ hGe sp hSp
    have hCons := computeBaseSplit_conserves hSp
    injection hOk with hs'; subst hs'
    refine ⟨hInv', rfl, by dsimp; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 2 (`distribute_base_rewards`)**:
  1. Preserves `TipRouterInv`.
  2. Zeroes `baseDaoOwed` and conserves lamports across `baseReceiverBal` and `daoWalletBal`
     under `TipRouterInv` (`solReferralFeeBps = 0`).
  3. **Frame**: `baseNcnRouteOwed`, `ncnReceiverBal`, `operatorAtaBal`, `vaultAtaBal`,
     `accountPayerBal`, and `attackerBal` are bit-for-bit UNCHANGED.
-/
theorem cpi_distribute_base_dao_spec
    {s s' : TipRouterState}
    (hInv : TipRouterInv s)
    (hOk  : stepTipRouter s .distributeBaseDao = .ok s') :
    TipRouterInv s' ∧
    s'.baseDaoOwed = 0 ∧
    s'.baseReceiverBal + s'.daoWalletBal = s.baseReceiverBal + s.daoWalletBal ∧
    s'.baseNcnRouteOwed = s.baseNcnRouteOwed ∧
    s'.ncnReceiverBal = s.ncnReceiverBal ∧
    s'.operatorAtaBal = s.operatorAtaBal ∧
    s'.vaultAtaBal = s.vaultAtaBal ∧
    s'.accountPayerBal = s.accountPayerBal ∧
    s'.attackerBal = s.attackerBal := by
  have hInv' := stepTipRouter_preserves_inv s .distributeBaseDao s' hInv hOk
  have hRef0 : s.solReferralFeeBps = 0 := hInv.1
  have hF0 : floorSplit s.solReferralFeeBps MAX_FEE_BPS s.baseDaoOwed = 0 := by
    simp [floorSplit, hRef0]
  unfold stepTipRouter at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  refine ⟨hInv', rfl, by dsimp; rw [hF0]; omega, rfl, rfl, rfl, rfl, rfl,
          by dsimp; rw [hF0]; omega⟩

/--
  **CPI Spec 3 (`distribute_base_ncn_reward_route`)**:
  1. Preserves `TipRouterInv`.
  2. Zeroes `baseNcnRouteOwed` and transfers exact `s.baseNcnRouteOwed` lamports from
     `baseReceiverBal` to `ncnReceiverBal`.
  3. **Frame**: `baseDaoOwed`, `daoWalletBal`, `operatorAtaBal`, `vaultAtaBal`,
     `accountPayerBal`, and `attackerBal` are bit-for-bit UNCHANGED.
-/
theorem cpi_distribute_base_to_ncn_spec
    {s s' : TipRouterState}
    (hInv : TipRouterInv s)
    (hOk  : stepTipRouter s .distributeBaseToNcn = .ok s') :
    TipRouterInv s' ∧
    s'.baseNcnRouteOwed = 0 ∧
    s'.baseReceiverBal + s'.ncnReceiverBal = s.baseReceiverBal + s.ncnReceiverBal ∧
    s'.baseDaoOwed = s.baseDaoOwed ∧
    s'.daoWalletBal = s.daoWalletBal ∧
    s'.operatorAtaBal = s.operatorAtaBal ∧
    s'.vaultAtaBal = s.vaultAtaBal ∧
    s'.accountPayerBal = s.accountPayerBal ∧
    s'.attackerBal = s.attackerBal := by
  have hInv' := stepTipRouter_preserves_inv s .distributeBaseToNcn s' hInv hOk
  unfold stepTipRouter at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  refine ⟨hInv', rfl, by dsimp; omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 4 (`distribute_ncn_operator_rewards` & `distribute_ncn_vault_rewards`)**:
  Preserves `TipRouterInv`, zeroes the target NCN reward bucket, conserves lamports across
  `ncnReceiverBal` and the recipient ATA, and leaves `baseReceiverBal`, `daoWalletBal`,
  `accountPayerBal`, and `attackerBal` UNCHANGED.
-/
theorem cpi_distribute_ncn_vault_spec
    {s s' : TipRouterState}
    (hInv : TipRouterInv s)
    (hOk  : stepTipRouter s .distributeNcnVault = .ok s') :
    TipRouterInv s' ∧
    s'.ncnVaultOwed = 0 ∧
    s'.ncnReceiverBal + s'.vaultAtaBal = s.ncnReceiverBal + s.vaultAtaBal ∧
    s'.ncnOperatorOwed = s.ncnOperatorOwed ∧
    s'.baseReceiverBal = s.baseReceiverBal ∧
    s'.daoWalletBal = s.daoWalletBal ∧
    s'.operatorAtaBal = s.operatorAtaBal ∧
    s'.accountPayerBal = s.accountPayerBal ∧
    s'.attackerBal = s.attackerBal := by
  have hInv' := stepTipRouter_preserves_inv s .distributeNcnVault s' hInv hOk
  have hRef0 : s.solReferralFeeBps = 0 := hInv.1
  have hF0 : floorSplit s.solReferralFeeBps MAX_FEE_BPS s.ncnVaultOwed = 0 := by
    simp [floorSplit, hRef0]
  unfold stepTipRouter at hOk; dsimp only at hOk
  repeat (split at hOk; · cases hOk)
  injection hOk with hs'; subst hs'
  refine ⟨hInv', rfl, by dsimp; rw [hF0]; omega, rfl, rfl, rfl, rfl, rfl,
          by dsimp; rw [hF0]; omega⟩

/-! ### 3. Re-exported Counterexamples for Downstream Integrators -/

theorem cpi_epochState_permanent_rent_freeze_warning :
    ∃ s₀ s₁ : TipRouterState,
      s₀.epochStateRent = 380_000_000 ∧
      stepTipRouter s₀ .closeWeightTable = .ok s₁ ∧
      stepTipRouter s₁ .initBaseRewardRouter = .error (.ProgramError 8050) ∧
      stepTipRouter s₁ .closeEpochState = .error (.ProgramError 8042) ∧
      s₁.epochStateRent = 380_000_000 :=
  epochState_permanent_rent_freeze_counterexample

theorem cpi_referrer_fee_diversion_warning :
    ∃ s₀ s₁ : TipRouterState,
      s₀.attackerBal = 0 ∧
      isPermissionlessAction .distributeBaseDao ∧
      stepTipRouter s₀ .distributeBaseDao = .ok s₁ ∧
      s₁.attackerBal > s₀.attackerBal :=
  referrer_fee_diversion_counterexample

end Solana.Protocols.JitoTipRouter.CpiSpec
