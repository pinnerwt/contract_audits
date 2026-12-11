/-
  Evm/Protocols/ThresholdTbtc/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Threshold `tBTC` v2

  Exports `TbtcCallSpec` and `tbtc_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop45`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - `tBTC` (`0x1808...`, `TBTC.sol:8-10` owned by `TBTCVault.sol:33`): 18 decimals, non-rebasing,
      0 transfer fee, no ERC-777 hook, no transfer blacklist, upgradeable vault ownership
      (`TBTCVault.sol:214-240`) & `Bridge` proxy (`Bridge.sol:639`) -> `tier4UpgradeableAdmin`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ThresholdTbtc.Global

namespace Evm.Protocols.ThresholdTbtc
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Threshold Network `tBTC` v2 (`isUpgradeable = true`). -/
def specTbtc : TokenSpec :=
  { tokenAddr := addr 0x1808
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Threshold Network (`tBTC` v2). -/
structure TbtcCallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  tbtcToken              : TokenSpec      := specTbtc
  tbtcRiskTier           : RiskTier       := classifyToken specTbtc
  hasTransferCallback    : Bool           := false
  optimisticMintPausable : Bool           := true
  optimisticMintDelayed  : Bool           := true
  satoshiTruncation      : Bool           := true
  deriving DecidableEq, Repr

def canonicalTbtcSpec : TbtcCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `tBTC` is non-rebasing with 0 transfer fee and no
    transfer blacklist, yet has upgradeable vault/bridge governance (`tier4UpgradeableAdmin`). -/
theorem tbtc_callspec_risk_profile :
    canonicalTbtcSpec.hardfork = HardforkConfig.cancun ∧
    canonicalTbtcSpec.tbtcToken.flags.isRebasing = false ∧
    canonicalTbtcSpec.tbtcToken.flags.feeBps = 0 ∧
    canonicalTbtcSpec.tbtcToken.flags.hasBlacklist = false ∧
    canonicalTbtcSpec.tbtcToken.flags.isUpgradeable = true ∧
    canonicalTbtcSpec.tbtcRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `TBTC.transfer`)**:
    Under `TbtcGlobalInv s`, a successful `transfer` preserves `TbtcGlobalInv`,
    `bankVaultBalance`, `tbtcTotalSupply`, `optimisticMintDelay`, and `optimisticMintPaused`. -/
theorem tbtc_transfer_hoare_spec (s s' : TbtcWorld)
    (sender recipient : TbtcAccount) (amt : Nat)
    (hInv : TbtcGlobalInv s)
    (hStep : stepMintUnmint s (.transfer sender recipient amt) = .ok s') :
    TbtcGlobalInv s' ∧ s'.bankVaultBalance = s.bankVaultBalance ∧
    s'.tbtcTotalSupply = s.tbtcTotalSupply ∧
    s'.optimisticMintDelay = s.optimisticMintDelay ∧
    s'.optimisticMintPaused = s.optimisticMintPaused := by
  have hInv' := stepMintUnmint_preserves_inv s (.transfer sender recipient amt) s' hInv hStep
  simp only [stepMintUnmint] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq; exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    Downstream DeFi protocols integrating `tBTC` MUST handle:
    (1) Optimistic minting delay gate (`block.timestamp > requestedAt + optimisticMintingDelay`);
    (2) Guardian/governance pause blocking optimistic minting (`Optimistic minting paused`);
    (3) Sub-satoshi truncation (`amount % 10^10`) and redemption fee rounding down to `0`. -/
theorem tbtc_cross_protocol_seam :
    stepMintUnmint witnessTbtcState
      (.optimisticMintFinalize .alice 1000 (1000 + DEFAULT_OPT_MINT_DELAY) ONE_BTC_WEI) =
      .error (.Revert "Optimistic minting delay has not passed yet") ∧
    (∃ sPaused, stepGuardian witnessTbtcState .pauseOptimisticMinting = .ok sPaused ∧
      TbtcGlobalInv sPaused ∧
      stepMintUnmint sPaused
        (.optimisticMintFinalize .alice 1000 (1000 + DEFAULT_OPT_MINT_DELAY + 1) ONE_BTC_WEI) =
        .error (.Revert "Optimistic minting paused")) ∧
    (∃ sDust, stepMintUnmint witnessTbtcState (.unmint .attacker (SATOSHI_MULTIPLIER - 1)) = .ok sDust ∧
      TbtcGlobalInv sDust ∧ sDust.tbtcTotalSupply = witnessTbtcState.tbtcTotalSupply ∧
      sDust.userBankBal .attacker = witnessTbtcState.userBankBal .attacker) ∧
    (∃ sRound, stepMintUnmint witnessTbtcState (.unmint .attacker (1999 * SATOSHI_MULTIPLIER)) = .ok sRound ∧
      TbtcGlobalInv sRound ∧
      sRound.userBankBal .treasury = witnessTbtcState.userBankBal .treasury ∧
      sRound.userBankBal .attacker = witnessTbtcState.userBankBal .attacker + 1999 * SATOSHI_MULTIPLIER) :=
  counterexample_tbtc_guardian_pause_and_delay_seam.2

end Evm.Protocols.ThresholdTbtc
