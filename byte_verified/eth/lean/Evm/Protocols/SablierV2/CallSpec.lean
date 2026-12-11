/-
  Evm/Protocols/SablierV2/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Sablier V2 Lockup Linear
  Exports `SablierCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop85`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet ERC-721 linear token streaming).
    - Token Risk Classification (`TokenRiskProfile`):
        * Safe ERC-20 streams (`specWeth` / `specWstEth`): `tier0Safe` — `sablier_solvency_inductive` holds.
        * Fee-on-transfer (`specFotToken` → `tier1FeeOnTransfer`) and rebasing (`specStEth` → `tier4UpgradeableAdmin`)
          tokens break `actualPoolBal ≥ remainingStream` (`SablierLockup.sol:549` has no balance-before/after check).
    - Reentrancy & Integration Boundary: `SablierLockup` uses strict CEI (no `nonReentrant` modifier) before
      `safeTransfer` and allowlisted `ISablierLockupRecipient` hooks (`SablierLockup.sol:372-380, 658-671`).
      Downstream integrators using Sablier NFTs as collateral MUST verify `!isCancelable` (or `block.timestamp ≥ cliffTime`)
      because `cancel` before `cliffTime` strips 100% of unstreamed balance back to `sender`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SablierV2.Global

namespace Evm.Protocols.SablierV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Sablier V2 Lockup Linear streams. -/
structure SablierCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  safeStreamToken         : TokenSpec      := specWeth
  fotStreamToken          : TokenSpec      := specFotToken
  safeTokenRiskTier       : RiskTier       := classifyToken specWeth
  fotTokenRiskTier        : RiskTier       := classifyToken specFotToken
  usesStrictCEI           : Bool           := true
  hasAllowlistedHooks     : Bool           := true
  fotInsolvencySeam       : Bool           := true
  cliffCancelStripSeam    : Bool           := true
  deriving DecidableEq, Repr

def canonicalSablierSpec : SablierCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Sablier V2 is pinned to `HardforkConfig.cancun`; `specWeth` classifies as `tier0Safe`
    while fee-on-transfer `specFotToken` classifies as `tier1FeeOnTransfer` (breaking solvency). -/
theorem sablier_callspec_risk_profile :
    canonicalSablierSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSablierSpec.safeTokenRiskTier = .tier0Safe ∧
    canonicalSablierSpec.fotTokenRiskTier = .tier1FeeOnTransfer ∧
    canonicalSablierSpec.fotInsolvencySeam = true ∧
    canonicalSablierSpec.cliffCancelStripSeam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `withdraw`)**:
    Under `SablierGlobalInv s`, a valid `withdraw amt` preserves `SablierGlobalInv`,
    conserves `depositedAmount`, `refundedAmount`, timestamps, and `canceled`,
    and strictly conserves `actualPoolBal + withdrawnAmount`. -/
theorem sablier_withdraw_hoare_spec (s s' : SablierWorld) (amt : Nat)
    (hInv : SablierGlobalInv s) (hStep : stepStream s (.withdraw amt) = .ok s') :
    SablierGlobalInv s' ∧
    s'.depositedAmount = s.depositedAmount ∧
    s'.refundedAmount = s.refundedAmount ∧
    s'.canceled = s.canceled ∧
    s'.withdrawnAmount = s.withdrawnAmount + amt ∧
    s'.actualPoolBal + s'.withdrawnAmount = s.actualPoolBal + s.withdrawnAmount := by
  have hInv' := stepStream_preserves_inv s (.withdraw amt) s' hInv hStep
  simp only [stepStream] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩
  injection hStep with hEq; subst hEq
  dsimp; exact ⟨hInv', rfl, rfl, rfl, rfl, by omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — FoT Insolvency & Pre-Cliff Cancel Strip)**:
    Downstream protocols accepting Sablier V2 Lockup Linear NFTs MUST reject FoT/rebasing underlyings
    (which brick final withdrawals via `.InsufficientBalance`) and MUST account for cancelable pre-cliff
    streams where `cancel` strips 100% of principal back to `sender` (`withdrawableAmountOf = 0`). -/
theorem sablier_cross_protocol_seam :
    (∃ s1 s2,
      stepStream witnessFotInit (.createWithDurations 1000 0 100 false) = .ok s1 ∧
      s1.actualPoolBal < remainingStream s1 ∧
      stepCancelTime s1 (.advanceTime 100) = .ok s2 ∧
      withdrawableAmountOf s2 = 1000 ∧
      stepStream s2 (.withdraw 1000) = .error .InsufficientBalance) ∧
    (∃ c1 c2 c3,
      SablierGlobalInv witnessCliffInit ∧
      stepStream witnessCliffInit (.createWithDurations 1000 100 200 true) = .ok c1 ∧
      stepCancelTime c1 (.advanceTime 99) = .ok c2 ∧
      c2.blockTimestamp < c2.cliffTime ∧
      streamedAmountOf c2 = 0 ∧
      stepCancelTime c2 .cancel = .ok c3 ∧
      c3.canceled = true ∧ c3.refundedAmount = 1000 ∧ withdrawableAmountOf c3 = 0) :=
  counterexample_sablier_fot_and_cliff_cancel_seam

end Evm.Protocols.SablierV2
