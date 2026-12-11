/-
  Evm/Protocols/Usdd/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for USDD (`USDD.sol`)

  Exports `UsddCallSpec` (pinned to `HardforkConfig.cancun`) for `Evm.Ecosystem.CrossProtocol`.
  Source-verified (`USDD.sol:20-143`, MakerDAO `Dai`-style ERC-20, Solidity `^0.6.12`):
  non-upgradeable, non-rebasing, 0% fee, no callback hook, and NO `paused`/`blacklisted`
  mechanism (`tier0Safe` at the ERC-20 transfer-mechanics layer). However, carries critical
  governance/backing seams: uncapped `auth`-gated `mint` (`USDD.sol:87-91`), timelock-free
  `rely`/`deny` ward control (`USDD.sol:24-30`), and boolean unlimited `permit` (`USDD.sol:120-142`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Usdd.Global

namespace Evm.Protocols.Usdd
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for Ethereum mainnet `USDD` (`USDD.sol:22-143`). -/
def usddVerifiedTokenSpec : TokenSpec := {
  tokenAddr := addr 0x0C10
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := false, isUpgradeable := false }
}

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for `USDD`. -/
structure UsddCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  tokenSpec             : TokenSpec      := usddVerifiedTokenSpec
  riskTier              : RiskTier       := classifyToken usddVerifiedTokenSpec
  hasBlacklist          : Bool           := false -- no blacklist mapping in `USDD.sol`
  hasPause              : Bool           := false -- no pause flag in `USDD.sol`
  hasUncappedWardMint   : Bool           := true  -- `mint` (`USDD.sol:87-91`) has no cap or collateral check
  hasUnguardedWardAuth  : Bool           := true  -- `rely`/`deny` (`USDD.sol:25-26`) have no timelock
  hasBooleanPermit      : Bool           := true  -- `permit` (`USDD.sol:120-142`) grants `uint(-1)` or `0`
  reentrancyGuard       : Bool           := false -- pure ERC-20 (no external calls during state transitions)

def canonicalUsddCallSpec : UsddCallSpec := {}

/-- `USDD` is `tier0Safe` (`isSafeErc20` + non-upgradeable) at the ERC-20 transfer-mechanics layer,
    pinned to `HardforkConfig.cancun`, while explicitly flagging uncapped ward minting & auth. -/
theorem usdd_risk_classification :
    canonicalUsddCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalUsddCallSpec.riskTier = .tier0Safe ∧
    isSafeErc20 canonicalUsddCallSpec.tokenSpec ∧
    canonicalUsddCallSpec.tokenSpec.flags.isUpgradeable = false ∧
    canonicalUsddCallSpec.hasUncappedWardMint = true ∧
    canonicalUsddCallSpec.hasUnguardedWardAuth = true := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`transfer`)**: preserves `GlobalInv`, strictly conserves
    `totalSupply`, and leaves `wards` and `nonces` unchanged (`USDD.sol:71-86`). -/
theorem usdd_transfer_call_spec (s s' : UsddWorld) (caller dst : Address) (wad : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.transfer caller dst wad) = .ok s') :
    GlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧ s'.wards = s.wards ∧ s'.nonces = s.nonces := by
  rcases execTransferFrom_preserves_inv s s' caller caller dst wad hInv hCall with ⟨hInv', hts⟩
  rcases spendAllow_frame s caller caller wad with ⟨_, _, _, hw, hn⟩
  unfold stepUser execTransferFrom at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  by_cases hsame : (caller == dst) = true
  · simp [hsame] at hCall; subst hCall; exact ⟨hInv', hts, hw, hn⟩
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hCall
    have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
    exact ⟨hInv', hts, hw, hn⟩

/-- **Postcondition + Frame Condition (`burn`)**: preserves `GlobalInv`, reduces `totalSupply`
    by `wad`, and leaves `wards` and `nonces` unchanged (`USDD.sol:92-101`). -/
theorem usdd_burn_call_spec (s s' : UsddWorld) (caller usr : Address) (wad : Nat)
    (hInv : GlobalInv s) (hCall : stepUser s (.burn caller usr wad) = .ok s') :
    GlobalInv s' ∧ s'.totalSupply = s.totalSupply - wad ∧ s'.wards = s.wards ∧ s'.nonces = s.nonces := by
  have hInv' := stepUser_preserves_inv s (.burn caller usr wad) s' hInv hCall
  rcases spendAllow_frame s usr caller wad with ⟨_, _, _, hw, hn⟩
  unfold stepUser at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, hw, hn⟩

/-- **Cross-Protocol Seams Boundary**: downstream lending/vault integrators CANNOT assume
    capped supply or on-chain collateralization of `USDD` — any `ward` can mint arbitrarily
    and instantaneously transfer/revoke ward authority (`USDD.sol:24-30, 87-91`). -/
theorem usdd_cross_protocol_seams :
    ∃ s1 s3 attacker recipient,
      Reachable usddSystem s1 ∧ Reachable usddSystem s3 ∧
      s1.totalSupply = 10 ^ 30 ∧ s1.balances recipient = 10 ^ 30 ∧
      s3.wards attacker = 1 ∧ s3.wards sampleDeployer = 0 ∧
      stepWard s3 (.mint sampleDeployer sampleDeployer 1) = .error (.Revert "Usdd/not-authorized") :=
  counterexample_usdd_ward_unbacked_mint_or_freeze

end Evm.Protocols.Usdd
