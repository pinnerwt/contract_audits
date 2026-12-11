/-
  Evm/Protocols/OriginProtocol/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Origin Protocol
  (`OETH` / `OUSD` — `token/OUSD.sol` + `token/OETH.sol` + `vault/VaultCore.sol`)

  Exports `OriginCallSpec` (pinned to `HardforkConfig.cancun`) and `origin_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - Pinned hardfork: `HardforkConfig.cancun` (Ethereum mainnet; Solidity `^0.8.0`).
    - Token Risk: `OETH` / `OUSD` (`OUSD.sol:14, 79-80`, `OETH.sol:10`) is an upgradeable
      rebasing ERC-20 (`isRebasing = true`, `isUpgradeable = true`) -> `tier4UpgradeableAdmin`.
    - Reentrancy Boundary: `VaultCore.mint`, `requestWithdrawal`, `claimWithdrawal`, and `rebase`
      use `nonReentrant` (`VaultCore.sol:57, 65, 188, 242, 421`), while `mintForStrategy` /
      `burnForStrategy` intentionally omit `nonReentrant` (`VaultCore.sol:117, 149`).
    - Rebasing Credit Rounding Seam: `OUSD.changeSupply` (`L615-617`) rounds `rebasingCreditsPerToken_`
      up and `balanceOf` (`L189-190`) truncates `credits * 1e18 / cpt`, short-delivering 1 wei
      on transfer to rebasing integrators / naive lending pools.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.OriginProtocol.Global

namespace Evm.Protocols.OriginProtocol
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Origin Ether `OETH` (`OETH.sol:10`, `OUSD.sol:79-80`). -/
def specOeth : TokenSpec :=
  { tokenAddr := addr 0x856c
    flags     := { feeBps := 0, isRebasing := true, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := true } }

/-- Caller-facing Assume-Guarantee specification for Origin Protocol (`OETH` / `OUSD`). -/
structure OriginCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  oToken                    : TokenSpec      := specOeth
  oTokenRiskTier            : RiskTier       := classifyToken specOeth
  rebasingCreditsModel      : Bool           := true  -- `OUSD.sol:79-80, 189-190`
  autoOptOutContracts       : Bool           := true  -- `OUSD.sol:477-491` (`_autoMigrate`)
  vaultUnderBackedMintGuard : Bool           := true  -- `VaultCore.sol:81`
  strategyMintOmitsNonReent : Bool           := true  -- `VaultCore.sol:108-121, 140-153`
  deriving DecidableEq, Repr

def canonicalOriginSpec : OriginCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**. -/
theorem origin_callspec_risk_profile :
    canonicalOriginSpec.hardfork = HardforkConfig.cancun ∧
    canonicalOriginSpec.oToken.flags.isRebasing = true ∧
    canonicalOriginSpec.oToken.flags.isUpgradeable = true ∧
    canonicalOriginSpec.oTokenRiskTier = .tier4UpgradeableAdmin ∧
    canonicalOriginSpec.rebasingCreditsModel = true ∧
    canonicalOriginSpec.autoOptOutContracts = true ∧
    canonicalOriginSpec.vaultUnderBackedMintGuard = true ∧
    canonicalOriginSpec.strategyMintOmitsNonReent = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `VaultCore.rebase` / `OUSD.changeSupply`)**. -/
theorem origin_rebase_hoare_spec (s s' : OriginWorld) (yield : Nat)
    (hInv : OriginGlobalInv s) (hStep : stepRebase s (.rebase yield) = .ok s') :
    OriginGlobalInv s' ∧ s'.vaultAssets = s.vaultAssets ∧
    s'.rebasingCredits = s.rebasingCredits ∧ s'.nonRebasingSupply = s.nonRebasingSupply ∧
    s'.userCredits = s.userCredits ∧ s'.optedOut = s.optedOut ∧
    s'.oToken = s.oToken ∧ s'.totalSupply = s.totalSupply + yield := by
  have hInv' := stepRebase_preserves_inv s (.rebase yield) s' hInv hStep
  simp only [stepRebase] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    `OETH`/`OUSD` rebasing credit rounding (`credits / rebasingCreditsPerToken`) short-delivers
    1 wei on transfer (`balanceOf s3 .pool = 99 < 100`) and 1 wei on `balanceOf` post-rebase
    (`1002 < 1003`), breaking naive ERC-20 balance-accounting lending pools. -/
theorem origin_cross_protocol_seam :
    ∃ s1 s2 s3,
      OriginGlobalInv initOriginWorld ∧
      stepRebase initOriginWorld (.accrueYield 3) = .ok s1 ∧
      stepRebase s1 (.rebase 3) = .ok s2 ∧
      balanceOf s2 .alice = 1002 ∧ s2.totalSupply = 1003 ∧
      stepUser s2 (.transfer .alice .pool 100) = .ok s3 ∧
      OriginGlobalInv s3 ∧
      balanceOf s3 .pool = 99 ∧ balanceOf s3 .pool < 100 :=
  counterexample_origin_rebasing_rounding_seam

end Evm.Protocols.OriginProtocol
