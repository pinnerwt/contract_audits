/-
  Evm/Protocols/Lombard/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Lombard Finance (`LBTC`)

  Exports `LombardCallSpec` and `lombard_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop45`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - Token Risk Classification (`TokenRiskProfile`):
        * `LBTC` (`0x8236...`, `StakedLBTC` behind `TransparentUpgradeableProxy`):
          8 decimals, non-rebasing, 0 transfer fee, no ERC-777 hook, global `ERC20Pausable` +
          `MINTER_ROLE` arbitrary `burn(from, amount)` (`LBTC.sol:110, 443-448`), upgradeable proxy
          -> `tier4UpgradeableAdmin`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Lombard.Global

namespace Evm.Protocols.Lombard

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Lombard `StakedLBTC` (`LBTC`):
    non-rebasing, 0 transfer fee, no callback hook, pausable/seizable (`hasBlacklist = true`),
    upgradeable proxy (`isUpgradeable = true`). -/
def specLbtc : TokenSpec :=
  { tokenAddr := addr 0x8236
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Lombard Finance (`StakedLBTC` / `LBTC`). -/
structure LombardCallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  lbtcToken              : TokenSpec      := specLbtc
  lbtcRiskTier           : RiskTier       := classifyToken specLbtc
  hasTransferCallback    : Bool           := false
  pausableTransfers      : Bool           := true
  consortiumCustodyTrust : Bool           := true
  burnCommissionDustGate : Bool           := true
  deriving DecidableEq, Repr

def canonicalLombardSpec : LombardCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `LBTC` is non-rebasing with 0 transfer fee, yet has
    `ERC20Pausable` + arbitrary minter burn (`hasBlacklist = true`) and `TransparentUpgradeableProxy`
    upgradeability (`tier4UpgradeableAdmin`). -/
theorem lombard_callspec_risk_profile :
    canonicalLombardSpec.hardfork = HardforkConfig.cancun ∧
    canonicalLombardSpec.lbtcToken.flags.isRebasing = false ∧
    canonicalLombardSpec.lbtcToken.flags.feeBps = 0 ∧
    canonicalLombardSpec.lbtcToken.flags.hasBlacklist = true ∧
    canonicalLombardSpec.lbtcToken.flags.isUpgradeable = true ∧
    canonicalLombardSpec.lbtcRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `StakedLBTC.transfer`)**:
    Under `LombardGlobalInv s`, a successful `transfer` preserves `LombardGlobalInv`,
    `totalSupply`, `btcCustodyBacking`, `burnCommission`, and `paused`. -/
theorem lombard_transfer_hoare_spec (s s' : LombardWorld)
    (sender recipient : LombardAccount) (amt : Nat)
    (hInv : LombardGlobalInv s)
    (hStep : stepUser s (.transfer sender recipient amt) = .ok s') :
    LombardGlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧
    s'.btcCustodyBacking = s.btcCustodyBacking ∧
    s'.burnCommission = s.burnCommission ∧ s'.paused = s.paused := by
  have hInv' := stepUser_preserves_inv s (.transfer sender recipient amt) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop45`)**:
    Downstream lending/DEX protocols integrating `LBTC` as collateral MUST handle:
    (1) Burn-commission dust limit blocking small BTC redemptions;
    (2) `PAUSER_ROLE` freezing both ERC-20 transfers and BTC redemptions (`EnforcedPause`);
    (3) Consortium `MINTER_ROLE` custodial trust allowing `totalSupply > btcCustodyBacking`. -/
theorem lombard_cross_protocol_seam :
    stepUser witnessLombardState (.redeemForBtc .attacker 10500) = .error (.Revert "BelowDustLimit") ∧
    (∃ sPaused, stepConsortiumAdmin witnessLombardState (.setPaused true) = .ok sPaused ∧
      LombardGlobalInv sPaused ∧
      stepUser sPaused (.transfer .alice .bob ONE_BTC) = .error (.Revert "EnforcedPause") ∧
      stepUser sPaused (.redeemForBtc .alice ONE_BTC) = .error (.Revert "EnforcedPause")) ∧
    (∃ sUnbacked, stepConsortiumAdmin witnessLombardState
        (.mintByMinter consortiumMinterAddr .treasury (50 * ONE_BTC) 0) = .ok sUnbacked ∧
      LombardGlobalInv sUnbacked ∧
      sUnbacked.totalSupply > sUnbacked.btcCustodyBacking) :=
  counterexample_lombard_pause_or_custody_seam.2

end Evm.Protocols.Lombard
