/-
  Evm/Protocols/Ens/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for ENS

  Exports `EnsCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop105`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `NameWrapper` (ERC-1155) / `BaseRegistrarImplementation` (ERC-721) invoke
          `onERC1155Received` / `onERC721Received` callbacks (`NameWrapper.sol:391, 778`),
          classifying as `tier3RebasingOrCallback`.
    - Expiry & Fuse Reset Seam:
        * Burned fuses (`CANNOT_UNWRAP`, `PARENT_CANNOT_CONTROL`) are monotonic before
          `expiry + GRACE_PERIOD`, but `_clearOwnerAndFuses` (`NameWrapper.sol:843-856`)
          resets fuses to `0` after grace period, allowing permissionless re-registration.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Ens.Global

namespace Evm.Protocols.Ens

open Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for ENS (`BaseRegistrarImplementation` + `NameWrapper`). -/
structure EnsCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  nameToken               : TokenSpec      := specEnsNameToken
  nameTokenRiskTier       : RiskTier       := classifyToken specEnsNameToken
  gracePeriodSeconds      : Nat            := GRACE_PERIOD
  fusesMonotonicPreExpiry : Bool           := true
  expiryResetsBurnedFuses : Bool           := true
  deriving DecidableEq, Repr

def canonicalEnsSpec : EnsCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    ENS is pinned to `HardforkConfig.cancun`, its ERC-721/ERC-1155 name token classifies as
    `tier3RebasingOrCallback`, `GRACE_PERIOD = 7776000` (90 days), fuses are monotonic pre-expiry,
    and expiry resets burned fuses. -/
theorem ens_callspec_risk_profile :
    canonicalEnsSpec.hardfork = HardforkConfig.cancun ∧
    canonicalEnsSpec.nameTokenRiskTier = .tier3RebasingOrCallback ∧
    canonicalEnsSpec.gracePeriodSeconds = 7776000 ∧
    canonicalEnsSpec.fusesMonotonicPreExpiry = true ∧
    canonicalEnsSpec.expiryResetsBurnedFuses = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `BaseRegistrarImplementation.renew`)**:
    Under `EnsGlobalInv s`, a successful `renew` preserves `EnsGlobalInv`, extends `expiry`,
    and leaves `nameOwner`, `fuses`, `wrapped`, and `blockTimestamp` unchanged. -/
theorem ens_renew_hoare_spec (s s' : EnsWorld) (caller : EnsAccount) (duration : Nat)
    (hInv : EnsGlobalInv s)
    (hStep : stepRegistrar s (.renew caller duration) = .ok s') :
    EnsGlobalInv s' ∧
    s'.expiry = s.expiry + duration ∧
    s'.nameOwner = s.nameOwner ∧
    s'.fuses = s.fuses ∧
    s'.wrapped = s.wrapped ∧
    s'.blockTimestamp = s.blockTimestamp := by
  have hInv' := stepRegistrar_preserves_inv s (.renew caller duration) s' hInv hStep
  simp only [stepRegistrar] at hStep
  by_cases h1 : !s.controllerApproved caller
  · simp [h1] at hStep
  · simp only [h1] at hStep
    by_cases h2 : s.expiry + s.gracePeriod < s.blockTimestamp
    · simp [h2] at hStep
    · simp only [h2, ↓reduceIte] at hStep
      by_cases h3 : (s.expiry == 0 || duration == 0) = true
      · simp [h3] at hStep
      · simp only [h3] at hStep
        injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Expiry Fuse-Reset & Hijack Seam)**:
    Downstream protocols relying on ENS names MUST account for `NameWrapper._clearOwnerAndFuses`
    (`NameWrapper.sol:843-856`) resetting burned fuses after `expiry + GRACE_PERIOD`, enabling
    permissionless re-registration hijacking (`BaseRegistrarImplementation.sol:136`). -/
theorem ens_cross_protocol_seam :
    ∃ s1 s2,
      stepWrapper witnessEnsState (.unwrapETH2LD .alice .alice) = .error (.Revert "OperationProhibited") ∧
      stepRegistrar witnessEnsState (.register .controller .bob 31536000) = .error (.Revert "NameNotAvailable") ∧
      stepRegistrar witnessEnsState (.advanceTime (1000 + GRACE_PERIOD + 1)) = .ok s1 ∧
      effectiveFuses s1 = 0 ∧ effectiveOwner s1 = .zero ∧
      stepRegistrar s1 (.register .controller .bob 31536000) = .ok s2 ∧
      s2.nameOwner = .bob ∧ s2.wrapped = false ∧ s2.fuses = 0 ∧ EnsGlobalInv s2 :=
  counterexample_ens_expiry_resets_fuses_seam

end Evm.Protocols.Ens
