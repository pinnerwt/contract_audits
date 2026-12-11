/-
  Evm/Protocols/Beefy/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Beefy Finance (`BeefyVaultV7.sol`)

  Exports `BeefyCallSpec` (pinned to `HardforkConfig.cancun`) and `beefy_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65`:
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Solidity `^0.8.0`).
    - Token Risk (`TokenRiskProfile`): `BeefyVaultV7` shares (`mooToken`) are deployed as EIP-1167
      minimal proxy clones (`BeefyVaultV7Factory.sol:29-37`), but `owner` can swap the underlying
      strategy after `approvalDelay` via `proposeStrat`/`upgradeStrat` (`BeefyVaultV7.sol:161-190`),
      classified `tier4UpgradeableAdmin` (`isUpgradeable := true`).
    - Reentrancy Boundary: `deposit` is `nonReentrant` (`L100`); `withdraw` (`L139`) omits
      `nonReentrant` but applies CEI (`_burn` at `L141` before `strategy.withdraw`/`safeTransfer`).
    - Zero Virtual-Shares Offset: `deposit` (`L109-114`) lacks virtual shares and `shares > 0` check.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Beefy.Global

namespace Evm.Protocols.Beefy
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Beefy Vault V7 `mooToken` (`BeefyVaultV7.sol:17`, owner-upgradeable strategy `L178-190`). -/
def specBeefyMooToken : TokenSpec :=
  { tokenAddr := addr 0xB1F1
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Beefy Finance (`BeefyVaultV7.sol`). -/
structure BeefyCallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  vaultToken             : TokenSpec      := specBeefyMooToken
  vaultRiskTier          : RiskTier       := classifyToken specBeefyMooToken
  depositNonReentrant    : Bool           := true   -- `deposit` has `nonReentrant` (`BeefyVaultV7.sol:100`)
  withdrawNonReentrant   : Bool           := false  -- `withdraw` omits `nonReentrant` (`L139`, relies on CEI `L141`)
  hasVirtualSharesOffset : Bool           := false  -- ZERO virtual-shares offset (`L109-113`)
  hasZeroShareGuard      : Bool           := false  -- NO `require(shares > 0)` check (`L114`)
  strategyTimelocked     : Bool           := true   -- `approvalDelay` timelock in `upgradeStrat` (`L180`)
  deriving DecidableEq, Repr

def canonicalBeefySpec : BeefyCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `mooToken` is classified `tier4UpgradeableAdmin` due to
    owner-upgradeable strategy (`upgradeStrat`), with `hasVirtualSharesOffset = false` and `hasZeroShareGuard = false`. -/
theorem beefy_callspec_risk_profile :
    canonicalBeefySpec.hardfork = HardforkConfig.cancun ∧
    canonicalBeefySpec.vaultToken.flags.isRebasing = false ∧
    canonicalBeefySpec.vaultToken.flags.isUpgradeable = true ∧
    canonicalBeefySpec.vaultRiskTier = .tier4UpgradeableAdmin ∧
    canonicalBeefySpec.depositNonReentrant = true ∧
    canonicalBeefySpec.withdrawNonReentrant = false ∧
    canonicalBeefySpec.hasVirtualSharesOffset = false ∧
    canonicalBeefySpec.hasZeroShareGuard = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Preserves `BeefyGlobalInv`, `withdrawalFeeBps`, `approvalDelay`, and `wantToken`,
    sweeps `vaultBal` to `0` via `earn()`, and increases `vaultBalance` by `deliveredAmount`. -/
theorem beefy_deposit_hoare_spec (s s' : BeefyWorld) (caller : BeefyAccount) (amount : Nat)
    (hInv : BeefyGlobalInv s)
    (hStep : stepUser s (.deposit caller amount) = .ok s') :
    BeefyGlobalInv s' ∧
    s'.withdrawalFeeBps = s.withdrawalFeeBps ∧
    s'.approvalDelay = s.approvalDelay ∧
    s'.wantToken = s.wantToken ∧
    s'.vaultBal = 0 ∧
    vaultBalance s' = vaultBalance s + deliveredAmount s.wantToken amount := by
  have hInv' := stepUser_preserves_inv s (.deposit caller amount) s' hInv hStep
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, by simp [vaultBalance]; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop65`)**:
    Empty-vault 1-wei deposit + direct donation inflates `getPricePerFullShare` and rounds
    Bob's `10_000 WAD` deposit to `0` shares (capturing 100% of Bob's assets). -/
theorem beefy_cross_protocol_seam :
    ∃ s1 s2 s3,
      BeefyGlobalInv emptyBeefyVault ∧ stepUser emptyBeefyVault (.deposit .attacker 1) = .ok s1 ∧
      stepUser s1 (.donate (10_000 * WAD)) = .ok s2 ∧ getPricePerFullShare s2 > WAD ∧
      stepUser s2 (.deposit .bob (10_000 * WAD)) = .ok s3 ∧ BeefyGlobalInv s3 ∧
      s3.userShares .bob = 0 ∧ s3.userShares .attacker = 1 ∧
      s3.totalSupply = 1 ∧ vaultBalance s3 = 1 + 20_000 * WAD :=
  counterexample_beefy_first_depositor_inflation_seam

end Evm.Protocols.Beefy
