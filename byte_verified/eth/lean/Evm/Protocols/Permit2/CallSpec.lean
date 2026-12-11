/-
  Evm/Protocols/Permit2/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Uniswap Permit2 (#74)
  Exports `Permit2CallSpec` (pinned to `HardforkConfig.cancun`) and `permit2_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - `Permit2.sol:9`: immutable singleton unifying `SignatureTransfer` and `AllowanceTransfer`.
    - `SignatureTransfer.sol:51-68,150-156`: unordered 256-bit nonce bitmap (`^=` replay check) + `deadline`.
    - `AllowanceTransfer.sol:76-94`, `Allowance.sol:34-42`: `PackedAllowance` (`uint160` max sentinel, `uint48` expiry).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Permit2.Global

namespace Evm.Protocols.Permit2
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Uniswap Permit2 (`Permit2.sol`). -/
structure Permit2CallSpec where
  hardfork                      : HardforkConfig := HardforkConfig.cancun
  requiredTokenTier             : RiskTier       := .tier0Safe -- Exact balance conservation requires `isSafeErc20`
  isUpgradeable                 : Bool           := false      -- Immutable canonical singleton (`Permit2.sol:9`)
  pausable                      : Bool           := false      -- Permissionless, no admin pause; user `lockdown` only
  hasReentrancyGuard            : Bool           := false      -- CEI pattern (`_useUnorderedNonce` / decrement before transfer)
  infiniteAllowanceSentinelRisk : Bool           := true       -- `type(uint160).max` does not decrement (`AllowanceTransfer.sol:82`)
  preservesGlobalInv            : ∀ (init : Permit2World → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepSignatureTransfer stepAllowanceTransfer) s → GlobalInv s
  spentNonceReverts             : ∀ s permitted req nonce deadline,
    s.unorderedNonceUsed nonce = true → s.blockTimestamp ≤ deadline → req ≤ permitted →
    stepSignatureTransfer s (.permitTransferFrom permitted req nonce deadline) = .error (.Revert "InvalidNonce")
  allowanceTransferBounded      : ∀ s s' amt, GlobalInv s →
    stepAllowanceTransfer s (.transferFrom amt) = .ok s' →
    amt ≤ s.packedAmount ∧ s.blockTimestamp ≤ s.packedExpiration ∧
    (s.packedAmount < UINT160_MAX → s'.packedAmount = s.packedAmount - amt)
  frameSigPreservesAllowance    : ∀ s a s', stepSignatureTransfer s a = .ok s' →
    s'.packedAmount = s.packedAmount ∧ s'.packedExpiration = s.packedExpiration ∧
    s'.packedNonce = s.packedNonce ∧ s'.token = s.token
  frameAllowPreservesBitmap     : ∀ s a s', stepAllowanceTransfer s a = .ok s' →
    s'.unorderedNonceUsed = s.unorderedNonceUsed ∧ s'.token = s.token

private theorem permit2_frame_sig_allowance (s : Permit2World) (a : SignatureTransferAction) (s' : Permit2World)
    (hStep : stepSignatureTransfer s a = .ok s') :
    s'.packedAmount = s.packedAmount ∧ s'.packedExpiration = s.packedExpiration ∧
    s'.packedNonce = s.packedNonce ∧ s'.token = s.token := by
  cases a <;> (simp only [stepSignatureTransfer] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem permit2_frame_allow_bitmap (s : Permit2World) (a : AllowanceTransferAction) (s' : Permit2World)
    (hStep : stepAllowanceTransfer s a = .ok s') :
    s'.unorderedNonceUsed = s.unorderedNonceUsed ∧ s'.token = s.token := by
  cases a <;> (simp only [stepAllowanceTransfer] at hStep; repeat (split at hStep; · contradiction)) <;>
    (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

/-- Canonical verified `Permit2CallSpec` instance for `Evm.Ecosystem.CrossProtocolTop85`. -/
def canonicalPermit2CallSpec : Permit2CallSpec where
  preservesGlobalInv         := permit2_replay_and_allowance_inductive
  spentNonceReverts          := permit2_spent_nonce_reverts
  allowanceTransferBounded   := permit2_allowance_transfer_bounded
  frameSigPreservesAllowance := permit2_frame_sig_allowance
  frameAllowPreservesBitmap  := permit2_frame_allow_bitmap

/-- Hardfork (`Cancun`) & security-boundary classification for Uniswap Permit2 (`Permit2.sol`). -/
theorem permit2_risk_classification :
    canonicalPermit2CallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalPermit2CallSpec.hardfork ∧
    canonicalPermit2CallSpec.requiredTokenTier = .tier0Safe ∧
    canonicalPermit2CallSpec.isUpgradeable = false ∧
    canonicalPermit2CallSpec.pausable = false ∧
    canonicalPermit2CallSpec.hasReentrancyGuard = false ∧
    canonicalPermit2CallSpec.infiniteAllowanceSentinelRisk = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop85`:
    `type(uint160).max` infinite allowance sentinel does NOT decrement on `transferFrom`,
    enabling repeated drains by a compromised router/spender up to and including
    `blockTimestamp == packedExpiration` (even when `approve(..., 0)` sets single-block expiry). -/
theorem permit2_cross_protocol_seam :
    ∃ (s₀ s1 s2 s3 s4 : Permit2World),
      GlobalInv s₀ ∧ GlobalInv s3 ∧
      stepAllowanceTransfer s₀ (.approve UINT160_MAX 0) = .ok s1 ∧
      s1.packedExpiration = s1.blockTimestamp ∧
      stepAllowanceTransfer s1 (.transferFrom 600) = .ok s2 ∧
      s2.packedAmount = UINT160_MAX ∧
      stepAllowanceTransfer s2 (.transferFrom 400) = .ok s3 ∧
      s3.ownerBal = 0 ∧ s3.spenderBal = 1000 ∧ s3.packedAmount = UINT160_MAX ∧
      Reachable (compose2 (· = s₀) stepSignatureTransfer stepAllowanceTransfer) s3 ∧
      stepAllowanceTransfer s3 (.advanceTime 1) = .ok s4 ∧
      stepAllowanceTransfer s4 (.transferFrom 1) = .error (.Revert "AllowanceExpired") :=
  counterexample_permit2_max_allowance_drain_seam

end Evm.Protocols.Permit2
