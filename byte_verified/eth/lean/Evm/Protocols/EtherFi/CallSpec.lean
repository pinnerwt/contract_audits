/-
  Evm/Protocols/EtherFi/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for ether.fi

  Exports `EtherFiCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocol`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (required for EIP-1153 `ReentrancyGuardTransient`
      used in `LiquidityPool.sol:18, 23` and `WithdrawRequestNFT.sol:13, 41`).
    - Token Risk Classification (`TokenRiskProfile`):
        * `eETH`  (`0x35fA...`): `tier4UpgradeableAdmin` (UUPSUpgradeable + IBlacklister +
          PausableUntil + rebasing shares with 1-wei rounding on transfer, `EETH.sol:20, 343-352`).
        * `weETH` (`0xCd5f...`): `tier4UpgradeableAdmin` (non-rebasing ERC-20 wrapper, exact
          balance conservation + `_afterTokenTransfer` backing check `WeETH.sol:229-234`,
          BUT UUPSUpgradeable + IBlacklister + PausableUntil, `WeETH.sol:18, 194-202, 241`,
          and its `getRate()` is exposed to negative rebases / EigenLayer slashing).
    - Reentrancy & Read-Only Reentrancy Boundary:
        * `LiquidityPool` and `WithdrawRequestNFT` guard state-mutating calls with
          `ReentrancyGuardTransient` (EIP-1153 `TLOAD`/`TSTORE`) and CEI on ETH payouts
          (`WithdrawRequestNFT.sol:335-355`). `EETH`/`WeETH` have no ERC-777 callbacks.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.EtherFi.Global

namespace Evm.Protocols.EtherFi

open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

def specEEth : TokenSpec :=
  { tokenAddr := Evm.Vm.addr 0x35fA
    flags     := { isRebasing := true, hasBlacklist := true, isUpgradeable := true } }

def specWeEth : TokenSpec :=
  { tokenAddr := Evm.Vm.addr 0xCd5f
    flags     := { hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for ether.fi (`LiquidityPool`/`EETH`/`WeETH`). -/
structure EtherFiCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  eEthToken             : TokenSpec      := specEEth
  weEthToken            : TokenSpec      := specWeEth
  eEthRiskTier          : RiskTier       := classifyToken specEEth
  weEthRiskTier         : RiskTier       := classifyToken specWeEth
  hasTransferCallback   : Bool           := false
  transientReentrancy   : Bool           := true
  slashingRateExposed   : Bool           := true
  deriving DecidableEq, Repr

def canonicalEtherFiSpec : EtherFiCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    ether.fi is pinned to `HardforkConfig.cancun` (EIP-1153 `ReentrancyGuardTransient`),
    and both `eETH` and `weETH` are `tier4UpgradeableAdmin` (UUPSUpgradeable + IBlacklister),
    with `eETH` rebasing and `weETH` non-rebasing. -/
theorem etherfi_callspec_risk_profile :
    canonicalEtherFiSpec.hardfork = HardforkConfig.cancun ∧
    canonicalEtherFiSpec.eEthRiskTier = .tier4UpgradeableAdmin ∧
    canonicalEtherFiSpec.weEthRiskTier = .tier4UpgradeableAdmin ∧
    canonicalEtherFiSpec.eEthToken.flags.isRebasing = true ∧
    canonicalEtherFiSpec.weEthToken.flags.isRebasing = false ∧
    canonicalEtherFiSpec.weEthToken.flags.hasBlacklist = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `WeETH.wrap`)**:
    Under `EtherFiGlobalInv s`, a successful `wrap` preserves `EtherFiGlobalInv`, preserves
    `getTotalPooledEther`, `totalShares`, and `weEthGetRate` (zero share-rate mutation),
    and maintains `weEthLockedShares ≥ totalWeEthSupply`. -/
theorem etherfi_wrap_hoare_spec (s s' : EtherFiWorld) (caller : EtherFiAccount) (eEthAmt : Nat)
    (hInv : EtherFiGlobalInv s)
    (hStep : stepUser s (.wrap caller eEthAmt) = .ok s') :
    EtherFiGlobalInv s' ∧
    getTotalPooledEther s' = getTotalPooledEther s ∧
    s'.totalShares = s.totalShares ∧
    weEthGetRate s' = weEthGetRate s ∧
    s'.weEthLockedShares ≥ s'.totalWeEthSupply := by
  have hInv' := stepUser_preserves_inv s (.wrap caller eEthAmt) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, hInv'.2.2.2.1⟩

/-- **Spec Theorem 3 (Cross-Protocol Oracle Seam — Non-Monotonic `weEthGetRate`)**:
    Downstream lending protocols (Aave V3 / Morpho Blue) integrating `weETH` as collateral
    MUST NOT assume `weETH.getRate()` is monotonically non-decreasing: `rebaseNegative`
    strictly reduces `weEthGetRate` while leaving all `weETH` balances unchanged. -/
theorem etherfi_cross_protocol_slashing_warning :
    ∃ s s', EtherFiGlobalInv s ∧
      stepRebase s (.rebaseNegative SHARE_UNIT) = .ok s' ∧
      EtherFiGlobalInv s' ∧
      s'.weEthBal .alice = s.weEthBal .alice ∧
      weEthGetRate s' < weEthGetRate s := by
  rcases counterexample_etherfi_negative_rebase_rate_drop with ⟨s', hStep, hInv', hBal, hDrop⟩
  exact ⟨witnessEtherFiState, s', witnessEtherFiState_valid, hStep, hInv', hBal, hDrop⟩

end Evm.Protocols.EtherFi
