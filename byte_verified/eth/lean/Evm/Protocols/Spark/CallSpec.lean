/-
  Evm/Protocols/Spark/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Spark Savings Vaults
  Exports `SparkCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`SparkVault.sol:34, 109, 142-146`): UUPS proxy (`tier4UpgradeableAdmin`),
  underlying `asset` requires `isSafeErc20`, and `TAKER_ROLE` creates a Law III liveness seam.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Spark.Global

namespace Evm.Protocols.Spark
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def sparkShareTokenSpec : TokenSpec :=
  { tokenAddr := VAULT_ADDR, decimals := 18, flags := { isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Spark Savings Vaults V2. -/
structure SparkCallSpec where
  hardfork           : HardforkConfig   := HardforkConfig.cancun
  shareTokenSpec     : TokenSpec        := sparkShareTokenSpec
  shareRiskTier      : RiskTier         := classifyToken sparkShareTokenSpec
  underlyingSafeReq  : TokenSpec → Prop := fun t => isSafeErc20 t
  isUpgradeable      : Bool             := true  -- UUPS proxy (`SparkVault.sol:34, 109`)
  hasLiquidityTaker  : Bool             := true  -- `TAKER_ROLE` off-vault allocation (`L142-146`)
  reentrancySafe     : Bool             := true  -- CEI on `_burn` (`L432-436`) under `isSafeErc20`
  preservesGlobalInv : ∀ s a s', GlobalInv s → sparkSystem.step s a = .ok s' → GlobalInv s'
  frameAssetSpec     : ∀ s a s', sparkSystem.step s a = .ok s' → s'.asset = s.asset

private theorem spark_frame_asset (s : SparkWorld) (a : Action2 UserAction AdminAction) (s' : SparkWorld)
    (hStep : sparkSystem.step s a = .ok s') : s'.asset = s.asset := by
  cases a with
  | a x => cases x with
    | deposit _ _ _ | mint _ _ _ =>
      unfold sparkSystem compose2 stepUser at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; rfl
    | redeem _ _ _ _ | withdraw _ _ _ _ =>
      unfold sparkSystem compose2 stepUser at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; rfl
    | transfer sender to _ =>
      unfold sparkSystem compose2 stepUser at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      by_cases hsame : (sender == to) = true <;> (simp [hsame] at hStep; subst hStep; rfl)
    | drip nowTs _ =>
      unfold sparkSystem compose2 stepUser at hStep
      by_cases hts : nowTs ≤ s.rho
      · simp [hts] at hStep; subst hStep; rfl
      · simp only [hts, ↓reduceIte] at hStep
        have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; rfl
  | b x => cases x with
    | take _ _ =>
      unfold sparkSystem compose2 stepAdmin at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; rfl
    | returnLiquidity _ _ =>
      unfold sparkSystem compose2 stepAdmin at hStep; injection hStep with hEq; subst hEq; rfl
    | setVsrBounds _ _ _ =>
      unfold sparkSystem compose2 stepAdmin at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; rfl
    | setVsr _ _ =>
      unfold sparkSystem compose2 stepAdmin at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; rfl
    | setDepositCap _ _ =>
      unfold sparkSystem compose2 stepAdmin at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `SparkCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def canonicalSparkCallSpec : SparkCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepUser_preserves_inv s x s' hInv hStep
    | b x => exact stepAdmin_preserves_inv s x s' hInv hStep
  frameAssetSpec := spark_frame_asset

/-- Risk & hardfork classification (`Cancun`, UUPS `tier4UpgradeableAdmin`, `isSafeErc20` share). -/
theorem spark_risk_classification :
    canonicalSparkCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSparkCallSpec.shareRiskTier = .tier4UpgradeableAdmin ∧
    canonicalSparkCallSpec.shareTokenSpec.flags.isUpgradeable = true ∧
    isSafeErc20 canonicalSparkCallSpec.shareTokenSpec :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Cross-protocol liveness & rounding seam boundary for downstream integrators. -/
theorem spark_cross_protocol_seams :
    (∃ s u, Reachable sparkSystem s ∧ s.balances u > 0 ∧ s.actualUnderlying < totalAssets s ∧
      stepUser s (.redeem u u u (s.balances u)) = .error (.Revert "SparkVault/insufficient-liquidity")) ∧
    (∃ s s' u, Reachable sparkSystem s ∧ stepUser s (.deposit u u 1) = .ok s' ∧
      s'.actualUnderlying = s.actualUnderlying + 1 ∧ s'.balances u = s.balances u) := by
  constructor
  · rcases counterexample_spark_take_breaks_withdrawal_liveness with ⟨s, u, hr, hb, _, hlt, hrev⟩
    exact ⟨s, u, hr, hb, hlt, hrev⟩
  · exact counterexample_spark_chi_zero_share_deposit

end Evm.Protocols.Spark
