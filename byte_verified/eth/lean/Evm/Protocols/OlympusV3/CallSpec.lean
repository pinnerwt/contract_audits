/-
  Evm/Protocols/OlympusV3/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Olympus V3 Bophades
  Exports `OlympusV3CallSpec` (`HardforkConfig.cancun`), `olympus_v3_callspec_risk_profile`, and
  `olympus_v3_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop165`:
    - `Kernel.sol` (`L114-120`, `L247-350`) enforces `Module.permissioned()` via `modulePermissions`,
      blocking `msg.sender == address(kernel)` and revoking permissions on `_deactivatePolicy`.
    - `OlympusTreasury.sol` (`L70-80`, `L107-144`, `L163-165`) has `nonReentrant` on `repayDebt` (`L127`)
      but omits `nonReentrant` on `withdrawReserves` (`L70`) and `incurDebt` (`L107`), with emergency `deactivate()` (`L163`).
    - `OlympusMinter.sol` (`L34-59`, `L84-86`) gates `mintOhm`/`burnOhm` by `permissioned onlyWhileActive`
      and `mintApproval`. `Operator.sol` (`L195-214`, `L326-404`) guards `swap` with `nonReentrant`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OlympusV3.Global

namespace Evm.Protocols.OlympusV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Olympus V3 `OHM` (`OlympusERC20.sol`, non-rebasing; `Kernel` modules upgradeable). -/
def specOlympusV3Ohm : TokenSpec :=
  { tokenAddr := addr 0x64aa
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee spec for Olympus V3 Bophades (`Kernel` + `TRSRY` + `MINTR` + `Operator`). -/
structure OlympusV3CallSpec where
  hardfork                      : HardforkConfig := HardforkConfig.cancun
  ohmToken                      : TokenSpec      := specOlympusV3Ohm
  ohmRiskTier                   : RiskTier       := classifyToken specOlympusV3Ohm
  kernelPermissionIsolation     : Bool           := true   -- `Module.permissioned()` (`Kernel.sol:114-120`)
  operatorSwapNonReentrant      : Bool           := true   -- `Operator.swap` is `nonReentrant` (`Operator.sol:330`)
  trsryWithdrawNonReentrant     : Bool           := false  -- `TRSRY.withdrawReserves` omits `nonReentrant` (`L70-74`)
  trsryMintrEmergencyDeactivate : Bool           := true   -- `TRSRY.deactivate()` (`L163`), `MINTR.deactivate()` (`L84`)
  policySelfApprovalBlastRadius : Bool           := true   -- `Operator.sol:207-213` holds both approval & spend perms
  deriving DecidableEq, Repr

def canonicalOlympusV3Spec : OlympusV3CallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**: -/
theorem olympus_v3_callspec_risk_profile :
    canonicalOlympusV3Spec.hardfork = HardforkConfig.cancun ∧
    canonicalOlympusV3Spec.ohmToken.flags.isRebasing = false ∧
    canonicalOlympusV3Spec.ohmToken.flags.isUpgradeable = true ∧
    canonicalOlympusV3Spec.ohmRiskTier = .tier4UpgradeableAdmin ∧
    canonicalOlympusV3Spec.kernelPermissionIsolation = true ∧
    canonicalOlympusV3Spec.operatorSwapNonReentrant = true ∧
    canonicalOlympusV3Spec.trsryWithdrawNonReentrant = false ∧
    canonicalOlympusV3Spec.trsryMintrEmergencyDeactivate = true ∧
    canonicalOlympusV3Spec.policySelfApprovalBlastRadius = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `TRSRY.withdrawReserves`)**: -/
theorem olympus_v3_trsry_withdraw_hoare_spec (s s' : OlympusV3World) (p : PolicyId) (to : UserId) (amt : Nat)
    (hInv : OlympusV3GlobalInv s) (hStep : stepMarket s (.trsryWithdraw p to amt) = .ok s') :
    OlympusV3GlobalInv s' ∧ s.modulePerms p .trsryWithdraw = true ∧ s.trsryActive = true ∧
    amt ≤ s.withdrawApproval p ∧ s'.trsryReserves = s.trsryReserves - amt ∧
    s'.kernelActivePolicy = s.kernelActivePolicy ∧ s'.modulePerms = s.modulePerms ∧
    s'.ohmTotalSupply = s.ohmTotalSupply ∧ s'.totalDebt = s.totalDebt ∧ s'.reserveToken = s.reserveToken := by
  have hInv' := stepMarket_preserves_inv s (.trsryWithdraw p to amt) s' hInv hStep
  simp only [stepMarket] at hStep
  rcases ite_err_eq_ok hStep with ⟨hPerm, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hApp, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', by simpa using hPerm, by simpa using hAct, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**: -/
theorem olympus_v3_cross_protocol_seam :
    ∃ sAct sAppW sDrained sAppM sMinted sHalted,
      OlympusV3GlobalInv witnessOlympusState ∧
      stepMarket witnessOlympusState (.trsryWithdraw .unpermissioned .attacker 1) = .error (.Revert "Module_PolicyNotPermitted") ∧
      stepKernelGov witnessOlympusState (.activatePolicy .roguePolicy operatorPerms) = .ok sAct ∧
      stepKernelGov sAct (.increaseWithdrawApproval .roguePolicy .roguePolicy 1000) = .ok sAppW ∧
      stepMarket sAppW (.trsryWithdraw .roguePolicy .attacker 1000) = .ok sDrained ∧
      sDrained.trsryReserves = 0 ∧ sDrained.userReserves .attacker = 1000 ∧
      stepKernelGov sDrained (.increaseMintApproval .roguePolicy .roguePolicy 1000000) = .ok sAppM ∧
      stepMarket sAppM (.mintrMint .roguePolicy .attacker 1000000) = .ok sMinted ∧
      sMinted.ohmTotalSupply = 1000100 ∧
      stepKernelGov witnessOlympusState (.deactivateTrsry .custodian) = .ok sHalted ∧
      stepMarket sHalted (.operatorSwapLow .alice 10 10) = .error (.Revert "TRSRY_NotActive") :=
  counterexample_olympus_v3_policy_drain_mint_and_halt_seam

end Evm.Protocols.OlympusV3
