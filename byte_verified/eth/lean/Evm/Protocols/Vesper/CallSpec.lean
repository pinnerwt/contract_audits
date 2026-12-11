/-
  Evm/Protocols/Vesper/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Vesper Finance (`VPool.sol`)

  Exports `VesperCallSpec` (pinned to `HardforkConfig.cancun`) and `vesper_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Solidity `0.8.9`).
    - Token Risk (`TokenRiskProfile`): `VPool` share token (`vToken`) is a non-rebasing ERC-20 behind
      an upgradeable proxy (`Initializable`, `VPoolUpgrader.sol`) with governor-controlled strategy
      migration (`migrateStrategy` `VPool.sol:500-507`), classified `tier4UpgradeableAdmin`.
    - Reentrancy & Pause Boundary: `deposit` (`L84`) is `nonReentrant whenNotPaused`; `withdraw` (`L133`)
      is `nonReentrant whenNotShutdown`; `reportEarning` (`L168`) and `reportLoss` (`L206`) omit both
      `nonReentrant` and `whenNotPaused`.
    - Loss & Illiquidity Seam: `reportLoss` immediately lowers `pricePerShare`, and `withdraw` reverts
      when `tokensHere < requestedWithdraw` and strategy debt is illiquid (`VPool.sol:448-457`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Vesper.Global

namespace Evm.Protocols.Vesper
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Vesper `VPool` share token (`VPool.sol:19`, proxy-upgradeable + `Governable`). -/
def specVesperVToken : TokenSpec :=
  { tokenAddr := addr 0x5E59
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Vesper Finance (`VPool.sol`). -/
structure VesperCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  poolShareToken             : TokenSpec      := specVesperVToken
  poolRiskTier               : RiskTier       := classifyToken specVesperVToken
  depositNonReentrant        : Bool           := true   -- `deposit` has `nonReentrant whenNotPaused` (`VPool.sol:84`)
  withdrawNonReentrant       : Bool           := true   -- `withdraw` has `nonReentrant whenNotShutdown` (`VPool.sol:133`)
  strategyReportNonReentrant : Bool           := false  -- `reportEarning`/`reportLoss` omit `nonReentrant` (`L168, L206`)
  immediateLossMarkdown      : Bool           := true   -- `reportLoss` immediately reduces `totalDebt` & `pricePerShare`
  illiquidWithdrawReverts    : Bool           := true   -- `withdraw` reverts if `tokensHere == 0` & debt illiquid (`L457`)
  deriving DecidableEq, Repr

def canonicalVesperSpec : VesperCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `vToken` is classified `tier4UpgradeableAdmin`, with
    `deposit`/`withdraw` `nonReentrant`, strategy report hooks unguarded, and immediate loss markdown. -/
theorem vesper_callspec_risk_profile :
    canonicalVesperSpec.hardfork = HardforkConfig.cancun ∧
    canonicalVesperSpec.poolShareToken.flags.isRebasing = false ∧
    canonicalVesperSpec.poolShareToken.flags.isUpgradeable = true ∧
    canonicalVesperSpec.poolRiskTier = .tier4UpgradeableAdmin ∧
    canonicalVesperSpec.depositNonReentrant = true ∧
    canonicalVesperSpec.withdrawNonReentrant = true ∧
    canonicalVesperSpec.strategyReportNonReentrant = false ∧
    canonicalVesperSpec.immediateLossMarkdown = true ∧
    canonicalVesperSpec.illiquidWithdrawReverts = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Requires `!s.paused` and `amount > 0`; preserves `VesperGlobalInv`, `totalDebt`, `paused`, and `asset`,
    and increases `tokensHere` and `totalValue` by `deliveredAmount s.asset amount`. -/
theorem vesper_deposit_hoare_spec (s s' : VesperWorld) (caller : VesperAccount) (amount : Nat)
    (hInv : VesperGlobalInv s)
    (hStep : stepUser s (.deposit caller amount) = .ok s') :
    VesperGlobalInv s' ∧
    s.paused = false ∧
    s'.totalDebt = s.totalDebt ∧
    s'.paused = s.paused ∧
    s'.asset = s.asset ∧
    s'.tokensHere = s.tokensHere + deliveredAmount s.asset amount ∧
    totalValue s' = totalValue s + deliveredAmount s.asset amount := by
  have hInv' := stepUser_preserves_inv s (.deposit caller amount) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨hNotPaused, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hP : s.paused = false := Bool.eq_false_iff.mpr hNotPaused
  exact ⟨hInv', hP, rfl, rfl, rfl, rfl, by simp [totalValue]; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    `reportLoss` immediately reduces `pricePerShare`, and `withdraw` reverts when `tokensHere < requestedWithdraw`. -/
theorem vesper_cross_protocol_seam :
    ∃ s1,
      VesperGlobalInv deployedVesperPool ∧ stepStrategy deployedVesperPool (.reportLoss (200 * WAD)) = .ok s1 ∧
      VesperGlobalInv s1 ∧ pricePerShare s1 < pricePerShare deployedVesperPool ∧
      s1.tokensHere < (500 * WAD * pricePerShare s1) / WAD ∧
      stepUser s1 (.withdraw .alice (500 * WAD)) = .error (.Revert "illiquid-pool-debt") :=
  counterexample_vesper_loss_and_illiquidity_seam

end Evm.Protocols.Vesper
