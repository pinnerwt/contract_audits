/-
  Evm/Protocols/Lido/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Lido

  Exports `LidoCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocol`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `stETH`  (`0xae7a...`): `tier4UpgradeableAdmin` + rebasing (1–2 wei transfer rounding,
          spontaneous positive/negative balance rebases, Aragon proxy upgradeable, Pausable).
        * `wstETH` (`0x7f39...`): `tier0Safe` for ERC-20 balance conservation (immutable wrapper,
          exact ERC-20 transfer delivery, 1:1 backed by `stETH` shares), BUT its underlying
          exchange rate `stEthPerToken()` is exposed to Beacon Chain slashing (`oracleReportSlash`).
    - Reentrancy & Read-Only Reentrancy Boundary:
        * `WstETH.wrap`/`unwrap` execute CEI (mint/burn before `stETH.transferFrom`/`transfer`);
          `stETH` has no ERC-777 callback hooks (`hasCallbackHook = false`).
        * `WithdrawalQueueBase._claim` sends native ETH via `_sendValue` AFTER marking
          `request.claimed = true` and decrementing `lockedEtherAmount` (`WithdrawalQueueBase.sol:469-477`).
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Lido.Global

namespace Evm.Protocols.Lido

open Evm.Runtime
open Evm.Protocols.Erc20
open Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Lido Liquid Staking. -/
structure LidoCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  stEthToken            : TokenSpec      := specStEth
  wstEthToken           : TokenSpec      := specWstEth
  stEthRiskTier         : RiskTier       := classifyToken specStEth
  wstEthRiskTier        : RiskTier       := classifyToken specWstEth
  hasTransferCallback   : Bool           := false
  ethClaimReentrancyCEI : Bool           := true
  slashingRateExposed   : Bool           := true
  deriving DecidableEq, Repr

def canonicalLidoSpec : LidoCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Lido is pinned to `HardforkConfig.cancun`, `stETH` is `tier4UpgradeableAdmin` (rebasing +
    upgradeable), while `wstETH` is `tier0Safe` (exact ERC-20 delivery + immutable wrapper). -/
theorem lido_callspec_risk_profile :
    canonicalLidoSpec.hardfork = HardforkConfig.cancun ∧
    canonicalLidoSpec.stEthRiskTier = .tier4UpgradeableAdmin ∧
    canonicalLidoSpec.wstEthRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalLidoSpec.wstEthToken ∧
    canonicalLidoSpec.stEthToken.flags.isRebasing = true := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  exact (tier0_implies_safe_and_immutable specWstEth rfl).1

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `WstETH.wrap`)**:
    Under `LidoGlobalInv s`, a successful `wrap` preserves `LidoGlobalInv`, preserves
    `totalPooledEther` and `totalShares` (frame condition: zero share-rate mutation!),
    and maintains `wstEthContractShares ≥ totalWstEthSupply`. -/
theorem lido_wrap_hoare_spec (s s' : LidoWorld) (caller : LidoAccount) (stEthAmt : Nat)
    (hInv : LidoGlobalInv s)
    (hStep : stepCore s (.wrap caller stEthAmt) = .ok s') :
    LidoGlobalInv s' ∧
    s'.totalPooledEther = s.totalPooledEther ∧
    s'.totalShares = s.totalShares ∧
    stEthPerToken s' = stEthPerToken s ∧
    s'.wstEthContractShares ≥ s'.totalWstEthSupply := by
  have hInv' := stepCore_preserves_inv s (.wrap caller stEthAmt) s' hInv hStep
  simp only [stepCore] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, hInv'.2.2.2.1⟩

/-- **Spec Theorem 3 (Hoare Triple & Frame Condition for `WstETH.unwrap`)**:
    Under `LidoGlobalInv s`, a successful `unwrap` preserves `LidoGlobalInv`, preserves
    `stEthPerToken`, and strictly maintains `wstEthContractShares ≥ totalWstEthSupply`
    even with 0–1 share rounding dust retained in the `WstETH` contract. -/
theorem lido_unwrap_hoare_spec (s s' : LidoWorld) (caller : LidoAccount) (wstEthAmt : Nat)
    (hInv : LidoGlobalInv s)
    (hStep : stepCore s (.unwrap caller wstEthAmt) = .ok s') :
    LidoGlobalInv s' ∧
    s'.totalPooledEther = s.totalPooledEther ∧
    s'.totalShares = s.totalShares ∧
    stEthPerToken s' = stEthPerToken s ∧
    s'.wstEthContractShares ≥ s'.totalWstEthSupply := by
  have hInv' := stepCore_preserves_inv s (.unwrap caller wstEthAmt) s' hInv hStep
  simp only [stepCore] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, hInv'.2.2.2.1⟩

/-- **Spec Theorem 4 (Cross-Protocol Oracle Seam — Non-Monotonic `stEthPerToken`)**:
    Downstream lending protocols (Aave V3 / Morpho Blue) integrating `wstETH` as collateral
    MUST NOT assume `stEthPerToken` is monotonically non-decreasing: `oracleReportSlash`
    strictly reduces `stEthPerToken` while leaving all `wstETH` balances unchanged. -/
theorem lido_cross_protocol_slashing_warning :
    ∃ s s', LidoGlobalInv s ∧
      stepOracle s (.oracleReportSlash ONE_ETH) = .ok s' ∧
      LidoGlobalInv s' ∧
      s'.wstEthBal .alice = s.wstEthBal .alice ∧
      stEthPerToken s' < stEthPerToken s := by
  rcases counterexample_lido_slashing_wsteth_rate_drop with ⟨s', hStep, hInv', hBal, hDrop⟩
  exact ⟨witnessLidoState, s', witnessLidoState_valid, hStep, hInv', hBal, hDrop⟩

end Evm.Protocols.Lido
