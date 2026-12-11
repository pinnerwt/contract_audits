/-
  Evm/Protocols/Frankencoin/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Frankencoin (`ZCHF`)
  (`Frankencoin.sol` + `Position.sol` + `MintingHub.sol` / `MintingHubV2.sol`)

  Exports `FrankenCallSpec` (pinned to `HardforkConfig.cancun`) and `frankencoin_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop85`:
    - Pinned hardfork: `HardforkConfig.cancun` (Ethereum mainnet; Solidity `^0.8.0`).
    - Token Risk: `ZCHF` (`Frankencoin.sol:13, 16, 67`) is non-upgradeable, non-rebasing, 0 fee,
      no callback hook, no blacklist -> `tier0Safe` at the ERC-20 transfer layer, yet governed by
      open veto-based minter plugins (`suggestMinter` `L100-112`) with implicit infinite minter
      allowance (`_allowance` `L119-128`) and deficit minting in `coverLoss` (`L321-330`).
    - Challenge Shortfall Seam: oracle-free Dutch auction shortfall (`MintingHub.sol:222-252` /
      `MintingHubV2.sol:200-230`) calls `coverLoss`, wiping out FPS `equity` and depleting `minterReserve`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Frankencoin.Global

namespace Evm.Protocols.Frankencoin
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for Frankencoin `ZCHF` (`Frankencoin.sol:13, 16, 67`). -/
def specZchf : TokenSpec :=
  { tokenAddr := addr 0xB58E
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Frankencoin (`ZCHF`). -/
structure FrankenCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  zchfToken                : TokenSpec      := specZchf
  zchfRiskTier             : RiskTier       := classifyToken specZchf
  oracleFreeChallengeCdp   : Bool           := true  -- `MintingHub.sol:178-252` / `V2:156-230`
  implicitMinterAllowance  : Bool           := true  -- `Frankencoin.sol:119-128`
  coverLossCanMintDeficit  : Bool           := true  -- `Frankencoin.sol:321-330`
  postponesBlacklistedColl : Bool           := true  -- `MintingHub.sol:199-200, 331-339`
  deriving DecidableEq, Repr

def canonicalFrankenSpec : FrankenCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**. -/
theorem frankencoin_callspec_risk_profile :
    canonicalFrankenSpec.hardfork = HardforkConfig.cancun ∧
    canonicalFrankenSpec.zchfToken.flags.isRebasing = false ∧
    canonicalFrankenSpec.zchfToken.flags.isUpgradeable = false ∧
    canonicalFrankenSpec.zchfRiskTier = .tier0Safe ∧
    canonicalFrankenSpec.oracleFreeChallengeCdp = true ∧
    canonicalFrankenSpec.implicitMinterAllowance = true ∧
    canonicalFrankenSpec.coverLossCanMintDeficit = true ∧
    canonicalFrankenSpec.postponesBlacklistedColl = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Position.mint`)**:
    Under `FrankenGlobalInv s`, a successful `mint` preserves `FrankenGlobalInv`,
    `positionColl`, `liqPrice`, `challengeActive`, and `collToken`, while increasing
    `zchfSupply` and `positionDebt` by `amount`. -/
theorem frankencoin_mint_hoare_spec (s s' : FrankenWorld) (amount : Nat)
    (hInv : FrankenGlobalInv s)
    (hStep : stepPosition s (.mint amount) = .ok s') :
    FrankenGlobalInv s' ∧ s'.positionColl = s.positionColl ∧ s'.liqPrice = s.liqPrice ∧
    s'.challengeActive = s.challengeActive ∧ s'.collToken = s.collToken ∧
    s'.zchfSupply = s.zchfSupply + amount ∧ s'.positionDebt = s.positionDebt + amount := by
  have hInv' := stepPosition_preserves_inv s (.mint amount) s' hInv hStep
  simp only [stepPosition] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop85`)**:
    Oracle-free Dutch auction challenge shortfall drains `reserveBalance` via `coverLoss`,
    wiping out FPS `equity` to `0` and leaving remaining `minterReserve` underbacked. -/
theorem frankencoin_cross_protocol_seam :
    ∃ s1 s2,
      FrankenGlobalInv initFrankenWorld ∧
      initFrankenWorld.equity = 20000 * ONE_DEC18 ∧
      initFrankenWorld.reserveBalance ≥ initFrankenWorld.minterReserve ∧
      stepChallenge initFrankenWorld (.launchChallenge (100 * ONE_DEC18) (1000 * ONE_DEC18)) = .ok s1 ∧
      stepChallenge s1 (.bid (100 * ONE_DEC18) (500 * ONE_DEC18)) = .ok s2 ∧
      FrankenGlobalInv s2 ∧
      s2.equity = 0 ∧ s2.reserveBalance = 0 ∧ s2.reserveBalance < s2.minterReserve :=
  counterexample_frankencoin_challenge_loss_wipes_equity_seam

end Evm.Protocols.Frankencoin
