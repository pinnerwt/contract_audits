/-
  Evm/Protocols/NexusMutual/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Nexus Mutual
  (`Pool.sol` + `Ramm.sol` + `Cover.sol`)

  Exports `NexusCallSpec` (pinned to `HardforkConfig.cancun`) and `nexus_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet, Solidity `^0.8.28`).
    - Token Risk (`TokenRiskProfile`): NXM (`NXMToken.sol` + `TokenController.sol`) is membership-gated
      (`hasBlacklist := true`: KYC allowlist + `isLockedForMV` voting lock, `Ramm.sol:230`) under
      an upgradeable `RegistryAware` module architecture (`isUpgradeable := true`), classified
      `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `Pool.sendPayout` (`Pool.sol:260`), `Pool.sendEth` (`Pool.sol:287`), and
      `Ramm.swap` (`Ramm.sol:110`) are `nonReentrant`; `Ramm.swapNxmForEth` enforces `NoSwapsInBufferZone`
      (`Ramm.sol:256-258`) while `Pool.sendPayout` does not.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.NexusMutual.Global

namespace Evm.Protocols.NexusMutual
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Nexus Mutual NXM (`NXMToken.sol`, membership-gated + upgradeable registry). -/
def specNxm : TokenSpec :=
  { tokenAddr := addr 0xd7c4
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Nexus Mutual (`Pool.sol` + `Ramm.sol` + `Cover.sol`). -/
structure NexusCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  nxmToken              : TokenSpec      := specNxm
  nxmRiskTier           : RiskTier       := classifyToken specNxm
  hasReentrancyGuard    : Bool           := true  -- `nonReentrant` (`Pool.sol:260,287`, `Ramm.sol:110`)
  mcrRedemptionFloor    : Bool           := true  -- `NoSwapsInBufferZone` (`Ramm.sol:256-258`)
  rammBookValueDiscount : Bool           := true  -- `PRICE_BUFFER = 100/10000` below BV (`Ramm.sol:382-408`)
  payoutBypassesMcr     : Bool           := true  -- `Pool.sendPayout` has no MCR check (`Pool.sol:255-279`)
  deriving DecidableEq, Repr

def canonicalNexusSpec : NexusCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; NXM is non-rebasing, membership/lock-gated, and
    `tier4UpgradeableAdmin` under `RegistryAware` governance. -/
theorem nexus_callspec_risk_profile :
    canonicalNexusSpec.hardfork = HardforkConfig.cancun ∧
    canonicalNexusSpec.nxmToken.flags.isRebasing = false ∧
    canonicalNexusSpec.nxmToken.flags.hasBlacklist = true ∧
    canonicalNexusSpec.nxmToken.flags.isUpgradeable = true ∧
    canonicalNexusSpec.nxmRiskTier = .tier4UpgradeableAdmin ∧
    canonicalNexusSpec.hasReentrancyGuard = true ∧
    canonicalNexusSpec.mcrRedemptionFloor = true ∧
    canonicalNexusSpec.payoutBypassesMcr = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Pool.sendPayout`)**:
    Preserves `NexusGlobalInv`, `nxmSupply`, `mcrEth`, and RAMM reserves while reducing
    `poolEth` and `claimPendingPayout` by `payout` (`Pool.sol:255-279`). -/
theorem nexus_send_payout_hoare_spec (s s' : NexusWorld) (payout : Nat)
    (hInv : NexusGlobalInv s) (hStep : stepClaims s (.sendPayout payout) = .ok s') :
    NexusGlobalInv s' ∧ s'.poolEth = s.poolEth - payout ∧
    s'.claimPendingPayout = s.claimPendingPayout - payout ∧ s'.mcrEth = s.mcrEth ∧
    s'.nxmSupply = s.nxmSupply ∧ s'.rammEthReserve = s.rammEthReserve ∧
    s'.rammNxmReserve = s.rammNxmReserve := by
  have hInv' := stepClaims_preserves_inv s (.sendPayout payout) s' hInv hStep
  simp only [stepClaims] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    RAMM book-value discount + major claim payout driving `poolEth < mcrEth` blocks all
    subsequent NXM redemptions (`NoSwapsInBufferZone`, `Ramm.sol:256-258`). -/
theorem nexus_cross_protocol_seam :
    ∃ sPostClaim,
      NexusGlobalInv witnessNexusState ∧
      rammSpotPriceB witnessNexusState < bookValue witnessNexusState ∧
      stepClaims witnessNexusState (.sendPayout (2_500 * WAD)) = .ok sPostClaim ∧
      NexusGlobalInv sPostClaim ∧ sPostClaim.poolEth = 9_500 * WAD ∧
      sPostClaim.poolEth < sPostClaim.mcrEth ∧
      stepRamm sPostClaim (.swapNxmForEth .alice (1_000 * WAD) 0) =
        .error (.Revert "NoSwapsInBufferZone") :=
  counterexample_nexus_mcr_claim_redemption_seam

end Evm.Protocols.NexusMutual
