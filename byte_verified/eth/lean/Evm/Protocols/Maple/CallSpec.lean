/-
  Evm/Protocols/Maple/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Maple Finance
  Exports `MapleCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`/home/pgi/trading/audits/evm-next20/maple/`): upgradeable proxy (`ProtocolActions.sol:16-18`),
  permissioned pool (`PoolPermissionManagerHealthChecker.sol:23`), withdrawal queue
  (`WithdrawalManagerHealthChecker.sol:30-78`), and impairment haircut (`PartialImpairment.t.sol:91-95`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Maple.Global

namespace Evm.Protocols.Maple
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for Maple Finance Pool shares (`syrupUSDC` / Maple Pool proxy). -/
def mapleShareTokenSpec : TokenSpec :=
  { tokenAddr := addr 0x80ac, decimals := 6,
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Maple Finance. -/
structure MapleCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  shareTokenSpec        : TokenSpec      := mapleShareTokenSpec
  shareRiskTier         : RiskTier       := classifyToken mapleShareTokenSpec
  underlyingAsset       : TokenSpec      := specUsdc
  hasPermissionedPool   : Bool           := true  -- `PoolPermissionManagerHealthChecker.sol:23`
  hasWithdrawalQueue    : Bool           := true  -- `WithdrawalManagerHealthChecker.sol:30-78`
  hasCreditImpairment   : Bool           := true  -- `PoolManagerHealthChecker.sol:53`
  isUpgradeable         : Bool           := true  -- `MapleProxyFactory` / `INonTransparentProxy`
  preservesGlobalInv    : ∀ s a s', GlobalInv s → mapleSystem.step s a = .ok s' → GlobalInv s'
  frameAssetAndDelegate : ∀ s a s', mapleSystem.step s a = .ok s' → s'.asset = s.asset ∧ s'.poolDelegate = s.poolDelegate

private theorem maple_frame_asset_and_delegate (s : MapleWorld) (a : Action2 LenderAction LoanAction) (s' : MapleWorld)
    (hStep : mapleSystem.step s a = .ok s') : s'.asset = s.asset ∧ s'.poolDelegate = s.poolDelegate := by
  cases a with
  | a x => cases x with
    | deposit _ _ _ | requestRedeem _ _ =>
      unfold mapleSystem compose2 stepLender at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | redeem _ _ _ =>
      unfold mapleSystem compose2 stepLender at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | transfer sender to _ =>
      unfold mapleSystem compose2 stepLender at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      by_cases hsame : (sender == to) = true <;> (simp [hsame] at hStep; subst hStep; exact ⟨rfl, rfl⟩)
  | b x => cases x with
    | fundLoan _ _ | impairLoan _ _ | triggerDefault _ _ =>
      unfold mapleSystem compose2 stepLoanLifecycle at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | repayLoan _ _ =>
      unfold mapleSystem compose2 stepLoanLifecycle at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | processRedemptions _ _ _ =>
      unfold mapleSystem compose2 stepLoanLifecycle at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩

/-- Canonical verified `MapleCallSpec` instance for `Evm.Ecosystem.CrossProtocol`. -/
def canonicalMapleCallSpec : MapleCallSpec where
  preservesGlobalInv := fun s a s' hInv hStep => by
    cases a with
    | a x => exact stepLender_preserves_inv s x s' hInv hStep
    | b x => exact stepLoanLifecycle_preserves_inv s x s' hInv hStep
  frameAssetAndDelegate := maple_frame_asset_and_delegate

/-- Risk & hardfork classification (`Cancun`, `tier4UpgradeableAdmin`, `¬ isSafeErc20`). -/
theorem maple_risk_classification :
    canonicalMapleCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalMapleCallSpec.shareRiskTier = .tier4UpgradeableAdmin ∧
    canonicalMapleCallSpec.shareTokenSpec.flags.isUpgradeable = true ∧
    ¬ isSafeErc20 canonicalMapleCallSpec.shareTokenSpec :=
  ⟨rfl, rfl, rfl, fun ⟨_, _, _, hbl⟩ => Bool.noConfusion hbl⟩

/-- Cross-protocol Law II impairment haircut & Law III withdrawal-queue liveness boundary. -/
theorem maple_cross_protocol_seams :
    ∃ (s sQueued : MapleWorld) (user : Address), Reachable mapleSystem s ∧
      s.unrealizedLosses > 0 ∧ convertToExitAssets s (s.shares user) < convertToAssets s (s.shares user) ∧
      stepLender s (.redeem user user (s.shares user)) = .error (.Revert "P:R:INSUFFICIENT_LIQUIDITY") ∧
      stepLender s (.requestRedeem user (s.shares user)) = .ok sQueued ∧
      stepLoanLifecycle sQueued (.processRedemptions sQueued.poolDelegate user (sQueued.escrowedShares user)) =
        .error (.Revert "WM:PR:INSUFFICIENT_LIQUIDITY") := by
  rcases counterexample_maple_impairment_haircut_and_queue_block with ⟨s, sQ, u, hr, hul, _, hlt, _, hrev, hreq, hproc⟩
  exact ⟨s, sQ, u, hr, hul, hlt, hrev, hreq, hproc⟩

end Evm.Protocols.Maple
