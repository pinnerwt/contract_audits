/-
  Evm/Protocols/FraxEth/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Frax Ether (`frxETH` / `sfrxETH`)
  Exports `FraxEthCallSpec` (`HardforkConfig.cancun`), `frax_eth_callspec_risk_profile`, and
  `frax_eth_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop165`:
    - `frxETH` (`src/frxETH.sol:33`) and `sfrxETH` (`src/sfrxETH.sol:40`) are immutable, non-rebasing ERC-20s
      (`tier0Safe`), with permissioned `frxETH` minting (`ERC20PermitPermissionedMint.sol:59-62`) and no ETH redeem.
    - `frxETHMinter._submit` (`L85`) & `depositEther` (`L121`) are `nonReentrant`; `sfrxETH.deposit`/`redeem`
      (`L54-79`) omit `nonReentrant` (safe under hookless `frxETH`), while `depositWithSignature` (`L87-99`) is guarded.
    - Zero-virtual-shares Solmate `ERC4626.convertToShares` (`L124-128`) and `submitPaused` (`L87, 182`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.FraxEth.Global

namespace Evm.Protocols.FraxEth
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for `sfrxETH` (`0xac3E...`, immutable ERC-4626) & `frxETH` (`0x5E84...`). -/
def specSfrxEth : TokenSpec :=
  { tokenAddr := addr 0xac3E
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false, hasBlacklist := false, isUpgradeable := false } }
def specFrxEth : TokenSpec :=
  { tokenAddr := addr 0x5E84
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false, hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Frax Ether (`frxETHMinter.sol` + `sfrxETH.sol` + `xERC4626`). -/
structure FraxEthCallSpec where
  hardfork                    : HardforkConfig := HardforkConfig.cancun
  sfrxEthToken                : TokenSpec      := specSfrxEth
  frxEthToken                 : TokenSpec      := specFrxEth
  sfrxEthRiskTier             : RiskTier       := classifyToken specSfrxEth
  frxEthRiskTier              : RiskTier       := classifyToken specFrxEth
  minterSubmitNonReentrant    : Bool           := true   -- `_submit` / `depositEther` `nonReentrant` (`L85, 121`)
  vaultOpsNonReentrant        : Bool           := false  -- `sfrxETH.deposit`/`redeem` omit `nonReentrant` (`L54-79`)
  zeroVirtualSharesVault      : Bool           := true   -- Solmate `ERC4626.convertToShares` (`ERC4626.sol:124-128`)
  rewardCycleLinearVesting    : Bool           := true   -- `xERC4626` `syncRewards` / `rewardsCycleEnd` (`sfrxETH.sol:33-45`)
  pausableSubmitAndDepositEth : Bool           := true   -- `submitPaused` / `depositEtherPaused` (`frxETHMinter.sol:49-50`)
  deriving DecidableEq, Repr

def canonicalFraxEthSpec : FraxEthCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**: -/
theorem frax_eth_callspec_risk_profile :
    canonicalFraxEthSpec.hardfork = HardforkConfig.cancun ∧
    canonicalFraxEthSpec.sfrxEthToken.flags.isRebasing = false ∧
    canonicalFraxEthSpec.sfrxEthToken.flags.isUpgradeable = false ∧
    canonicalFraxEthSpec.sfrxEthRiskTier = .tier0Safe ∧
    canonicalFraxEthSpec.frxEthRiskTier = .tier0Safe ∧
    canonicalFraxEthSpec.minterSubmitNonReentrant = true ∧
    canonicalFraxEthSpec.vaultOpsNonReentrant = false ∧
    canonicalFraxEthSpec.zeroVirtualSharesVault = true ∧
    canonicalFraxEthSpec.rewardCycleLinearVesting = true ∧
    canonicalFraxEthSpec.pausableSubmitAndDepositEth = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `frxETHMinter.submit`)**: -/
theorem frax_eth_submit_hoare_spec (s s' : FraxEthWorld) (caller : FraxAccount) (ethAmt : Nat)
    (hInv : FraxEthGlobalInv s) (hStep : stepUser s (.submit caller ethAmt) = .ok s') :
    FraxEthGlobalInv s' ∧ totalAssets s' ≤ s'.vaultFrxEthBal ∧ ethAmt > 0 ∧ s.submitPaused = false ∧
    s'.frxEthSupply = s.frxEthSupply + ethAmt ∧ s'.minterEthBal = s.minterEthBal + ethAmt ∧
    s'.sfrxEthSupply = s.sfrxEthSupply ∧ s'.vaultFrxEthBal = s.vaultFrxEthBal ∧
    s'.storedTotalAssets = s.storedTotalAssets ∧ s'.lastRewardAmount = s.lastRewardAmount := by
  have hInv' := stepUser_preserves_inv s (.submit caller ethAmt) s' hInv hStep
  have hTA' := totalAssets_le_vaultFrxEthBal s' hInv'
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨hNotPaused, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPos, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', hTA', by simp at hPos; omega, by simpa using hNotPaused, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**: -/
theorem frax_eth_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5 sPaused,
      FraxEthGlobalInv witnessEmptyVault ∧
      stepUser witnessEmptyVault (.deposit .attacker 1) = .ok s1 ∧
      stepUser s1 (.donateFrxEth .attacker (2 * 10 ^ 18)) = .ok s2 ∧
      stepKeeper s2 (.advanceTime 1000) = .ok s3 ∧
      stepUser s3 .syncRewards = .ok s4 ∧
      stepKeeper s4 (.advanceTime 1000) = .ok s5 ∧
      s5.sfrxEthSupply = 1 ∧ totalAssets s5 = 2 * 10 ^ 18 + 1 ∧ convertToShares s5 (10 ^ 18) = 0 ∧
      stepUser s5 (.deposit .alice (10 ^ 18)) = .error (.Revert "ZERO_SHARES") ∧
      stepUser s5 (.submitAndDeposit .alice (10 ^ 18)) = .error (.Revert "ZERO_SHARES") ∧
      stepKeeper s5 .togglePauseSubmits = .ok sPaused ∧
      stepUser sPaused (.submit .alice (10 ^ 18)) = .error (.Revert "Submit is paused") :=
  counterexample_frax_eth_empty_vault_donation_zero_shares_and_pause_seam

end Evm.Protocols.FraxEth
