/-
  Evm/Protocols/MethProtocol/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for mETH Protocol

  Exports `MethCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop45`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`): `mETH` (`0xd5F7...`) is non-rebasing,
      0 transfer fee, no ERC-777 hook, YET has admin blocklist (`METH.sol:107-126`) and
      upgradeable proxy (`METH.sol:21`), placing it in `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `UnstakeRequestsManager.claim` deletes request, increments
      `totalClaimed`, and burns `mETH` BEFORE `Address.sendValue` (`UnstakeRequestsManager.sol:203-220`, CEI).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.MethProtocol.Global

namespace Evm.Protocols.MethProtocol

open Evm.Vm
open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Mantle `mETH` (`METH.sol:21, 107-126`). -/
def specMeth : TokenSpec :=
  { tokenAddr := addr 0xd5F7
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for mETH Protocol. -/
structure MethCallSpec where
  hardfork             : HardforkConfig := HardforkConfig.cancun
  methToken            : TokenSpec      := specMeth
  methRiskTier         : RiskTier       := classifyToken specMeth
  hasTransferCallback  : Bool           := false
  claimReentrancyCEI   : Bool           := true
  unstakeQueueDelayed  : Bool           := true
  slashingRateExposed  : Bool           := true
  deriving DecidableEq, Repr

def canonicalMethSpec : MethCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `mETH` has `hasBlacklist = true` (`METH.sol:107-126`)
    and `isUpgradeable = true` (`METH.sol:21`), classifying as `tier4UpgradeableAdmin`. -/
theorem meth_callspec_risk_profile :
    canonicalMethSpec.hardfork = HardforkConfig.cancun ∧
    canonicalMethSpec.methToken.flags.isRebasing = false ∧
    canonicalMethSpec.methToken.flags.hasCallbackHook = false ∧
    canonicalMethSpec.methToken.flags.hasBlacklist = true ∧
    canonicalMethSpec.methToken.flags.isUpgradeable = true ∧
    canonicalMethSpec.methRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `METH.transfer`)**:
    Preserves `MethGlobalInv`, `totalControlledEth`, `totalMethSupply`, and `mETHToETH`. -/
theorem meth_transfer_hoare_spec (s s' : MethWorld) (sender recipient : MethAccount) (amt : Nat)
    (hInv : MethGlobalInv s)
    (hStep : stepUser s (.transfer sender recipient amt) = .ok s') :
    MethGlobalInv s' ∧
    s'.totalControlledEth = s.totalControlledEth ∧
    s'.totalMethSupply = s.totalMethSupply ∧
    s'.lockedUnstakeMeth = s.lockedUnstakeMeth ∧
    mETHToETH s' ONE_ETH = mETHToETH s ONE_ETH := by
  have hInv' := stepUser_preserves_inv s (.transfer sender recipient amt) s' hInv hStep
  simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Slashing Rate Drop + Unstake Queue Delay)**:
    Downstream lending/liquidation protocols integrating `mETH` MUST handle both
    non-monotonic `mETHToETH` under slashing and `"NotFinalized"` unstake queue delay. -/
theorem meth_cross_protocol_seam :
    ∃ sSlash sReq,
      stepOracle witnessMethState (.oracleReportSlash (10 * ONE_ETH) 1001) = .ok sSlash ∧
      MethGlobalInv sSlash ∧
      sSlash.userMeth .alice = witnessMethState.userMeth .alice ∧
      mETHToETH sSlash ONE_ETH < mETHToETH witnessMethState ONE_ETH ∧
      stepUser sSlash (.unstakeRequest .alice (10 * ONE_ETH) 0) = .ok sReq ∧
      MethGlobalInv sReq ∧
      stepUser sReq (.claimUnstake (10 * ONE_ETH) (10 * ONE_ETH)) = .error (.Revert "NotFinalized") :=
  counterexample_meth_slashing_and_queue_seam

end Evm.Protocols.MethProtocol
