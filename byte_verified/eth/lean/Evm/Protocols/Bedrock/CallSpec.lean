/-
  Evm/Protocols/Bedrock/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Bedrock (`uniBTC`)
  Exports `BedrockCallSpec` and `bedrock_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - `uniBTC` (`uniBTC.sol:10-85`): 8 decimals, non-rebasing, 0 fee, no ERC-777 hook,
      `FREEZER_ROLE` blacklist (`frozenUsers`), upgradeable proxy -> `tier4UpgradeableAdmin`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Bedrock.Global

namespace Evm.Protocols.Bedrock

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Bedrock `uniBTC` (`0x004E9C3E...`):
    non-rebasing, 0 transfer fee, no callback hook, `FREEZER_ROLE` blacklist (`hasBlacklist = true`),
    upgradeable proxy (`isUpgradeable = true`). -/
def specUniBtc : TokenSpec :=
  { tokenAddr := addr 0x004E
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Bedrock (`Vault` + `uniBTC`). -/
structure BedrockCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  uniBtcToken           : TokenSpec      := specUniBtc
  uniBtcRiskTier        : RiskTier       := classifyToken specUniBtc
  hasTransferCallback   : Bool           := false
  pausableVaultMint     : Bool           := true
  custodialExecuteDrain : Bool           := true
  freezerBlacklist      : Bool           := true
  fixed1to1MintTrunc18  : Bool           := true
  deriving DecidableEq, Repr

def canonicalBedrockSpec : BedrockCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `uniBTC` is non-rebasing with 0 transfer fee, yet has
    `FREEZER_ROLE` transfer blacklist (`hasBlacklist = true`) and upgradeable proxy
    (`isUpgradeable = true`, `tier4UpgradeableAdmin`). -/
theorem bedrock_callspec_risk_profile :
    canonicalBedrockSpec.hardfork = HardforkConfig.cancun ∧
    canonicalBedrockSpec.uniBtcToken.flags.isRebasing = false ∧
    canonicalBedrockSpec.uniBtcToken.flags.feeBps = 0 ∧
    canonicalBedrockSpec.uniBtcToken.flags.hasBlacklist = true ∧
    canonicalBedrockSpec.uniBtcToken.flags.isUpgradeable = true ∧
    canonicalBedrockSpec.uniBtcRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `uniBTC.transfer`)**:
    Under `BedrockGlobalInv s`, a successful `transfer` preserves `BedrockGlobalInv`,
    `totalUniBtcSupply`, `wbtcBacking`, `cap`, and `paused`. -/
theorem bedrock_transfer_hoare_spec (s s' : BedrockWorld)
    (sender recipient : BedrockAccount) (amt : Nat)
    (hInv : BedrockGlobalInv s)
    (hStep : stepUser s (.transfer sender recipient amt) = .ok s') :
    BedrockGlobalInv s' ∧ s'.totalUniBtcSupply = s.totalUniBtcSupply ∧
    s'.wbtcBacking = s.wbtcBacking ∧ s'.cap = s.cap ∧ s'.paused = s.paused := by
  have hInv' := stepUser_preserves_inv s (.transfer sender recipient amt) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    Downstream lending/DEX protocols integrating `uniBTC` as collateral MUST handle:
    (1) 18-dec BTC -> 8-dec `uniBTC` fixed-rate truncation silently losing `< 10^10` wei dust;
    (2) `PAUSER_ROLE` freezing `Vault.mint` (`SYS002`);
    (3) `OPERATOR_ROLE` custodial `Vault.execute` draining `wbtcBacking` below `totalUniBtcSupply`;
    (4) `FREEZER_ROLE` blacklisting `uniBTC` transfers (`USR016`), blocking liquidations. -/
theorem bedrock_cross_protocol_seam :
    (calcMint18 (EXCHANGE_RATE_BASE + 9999999999) = (1, 9999999999) ∧
     stepUser witnessBedrockState (.mintWithBtc18 .attacker (EXCHANGE_RATE_BASE - 1)) =
       .error (.Revert "USR010")) ∧
    (∃ sPaused, stepAdmin witnessBedrockState (.setPaused true) = .ok sPaused ∧
      BedrockGlobalInv sPaused ∧
      stepUser sPaused (.mintWithWbtc .alice ONE_UNIBTC) = .error (.Revert "SYS002")) ∧
    (∃ sDrained, stepAdmin witnessBedrockState (.executeCustodialWithdraw (50 * ONE_UNIBTC)) = .ok sDrained ∧
      BedrockGlobalInv sDrained ∧
      sDrained.totalUniBtcSupply > sDrained.wbtcBacking) ∧
    (∃ sFrozen, stepAdmin witnessBedrockState (.freezeUser .alice true) = .ok sFrozen ∧
      BedrockGlobalInv sFrozen ∧
      stepUser sFrozen (.transfer .alice .bob ONE_UNIBTC) = .error (.Revert "USR016")) :=
  counterexample_bedrock_pause_or_custody_seam.2

end Evm.Protocols.Bedrock
