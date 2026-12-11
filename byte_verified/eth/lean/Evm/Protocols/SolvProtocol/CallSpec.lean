/-
  Evm/Protocols/SolvProtocol/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Solv Protocol (`SolvBTC`)

  Exports `SolvCallSpec` and `solv_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet)
    - `SolvBTC` (`SolvBTCV3_1.sol:13`, `SolvBTCV3.sol:13`, `SolvBTCV2_1.sol:16`): 18 decimals,
      non-rebasing, 0 transfer fee, no ERC-777 hook, blacklist + `destroyBlackFunds` + global
      `pause` + upgradeable proxy (`ERC20Upgradeable`) + unbacked `SOLVBTC_MINTER_ROLE`
      -> `tier4UpgradeableAdmin`.
-/

import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SolvProtocol.Global

namespace Evm.Protocols.SolvProtocol
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Solv Protocol `SolvBTC` (`hasBlacklist = true`, `isUpgradeable = true`). -/
def specSolvBtc : TokenSpec :=
  { tokenAddr := addr 0x7A56
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := true, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Solv Protocol (`SolvBTC`). -/
structure SolvCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  solvBtcToken          : TokenSpec      := specSolvBtc
  solvBtcRiskTier       : RiskTier       := classifyToken specSolvBtc
  hasTransferCallback   : Bool           := false
  hasBlacklistAndSeize  : Bool           := true
  isGloballyPausable    : Bool           := true
  unbackedMinterRole    : Bool           := true
  deriving DecidableEq, Repr

def canonicalSolvSpec : SolvCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `SolvBTC` is non-rebasing with 0 transfer fee and no
    callback hook, yet has blacklist/seize, global pause, and upgradeable admin (`tier4UpgradeableAdmin`). -/
theorem solv_callspec_risk_profile :
    canonicalSolvSpec.hardfork = HardforkConfig.cancun ∧
    canonicalSolvSpec.solvBtcToken.flags.isRebasing = false ∧
    canonicalSolvSpec.solvBtcToken.flags.feeBps = 0 ∧
    canonicalSolvSpec.solvBtcToken.flags.hasBlacklist = true ∧
    canonicalSolvSpec.solvBtcToken.flags.isUpgradeable = true ∧
    canonicalSolvSpec.solvBtcRiskTier = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `SolvBTC.transfer`)**:
    Under `SolvGlobalInv s`, a successful `transfer` preserves `SolvGlobalInv`,
    `totalSupply`, `btcReserveBacking`, `paused`, and `minter`. -/
theorem solv_transfer_hoare_spec (s s' : SolvWorld)
    (sender recipient : SolvAccount) (amt : Nat)
    (hInv : SolvGlobalInv s)
    (hStep : stepUser s (.transfer sender recipient amt) = .ok s') :
    SolvGlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧
    s'.btcReserveBacking = s.btcReserveBacking ∧
    s'.paused = s.paused ∧ s'.minter = s.minter := by
  have hInv' := stepUser_preserves_inv s (.transfer sender recipient amt) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    Downstream DeFi protocols integrating `SolvBTC` MUST handle:
    (1) Unbacked minting by `SOLVBTC_MINTER_ROLE` (`btcReserveBacking < totalSupply`);
    (2) Blacklist transfer/redemption DoS (`BlacklistableBlacklistedAccount`) + `destroyBlackFunds`;
    (3) Global `pause()` freezing all transfers and redemptions (`EnforcedPause`). -/
theorem solv_cross_protocol_seam :
    (∃ sUnbacked,
      stepAdmin witnessSolvState (.minterDirectMint .poolMinter .attacker (50 * ONE_BTC_WEI)) = .ok sUnbacked ∧
      SolvGlobalInv sUnbacked ∧ sUnbacked.btcReserveBacking < sUnbacked.totalSupply) ∧
    (∃ sBlk,
      stepAdmin witnessSolvState (.addBlacklist .alice) = .ok sBlk ∧
      SolvGlobalInv sBlk ∧
      stepUser sBlk (.transfer .alice .bob ONE_BTC_WEI) = .error (.Revert "BlacklistableBlacklistedAccount") ∧
      stepUser sBlk (.redeemAndBurn .alice ONE_BTC_WEI) = .error (.Revert "BlacklistableBlacklistedAccount") ∧
      (∃ sSeized, stepAdmin sBlk (.destroyBlackFunds .alice (60 * ONE_BTC_WEI)) = .ok sSeized ∧
        SolvGlobalInv sSeized ∧ sSeized.userBal .alice = 0)) ∧
    (∃ sPaused,
      stepAdmin witnessSolvState .pause = .ok sPaused ∧
      SolvGlobalInv sPaused ∧
      stepUser sPaused (.transfer .alice .bob ONE_BTC_WEI) = .error (.Revert "EnforcedPause") ∧
      stepUser sPaused (.redeemAndBurn .alice ONE_BTC_WEI) = .error (.Revert "EnforcedPause")) :=
  counterexample_solv_minter_and_freeze_seam.2

end Evm.Protocols.SolvProtocol
