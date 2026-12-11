/-
  Evm/Protocols/Grove/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Grove Finance (`SDAO`)

  Exports `GroveCallSpec` (pinned to `HardforkConfig.cancun`), exact `SDAO` supply/transfer
  Hoare triples, and `TokenRiskProfile` classification for `Evm.Ecosystem.CrossProtocol`.
-/

import Evm.Hardforks
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Grove.Global

namespace Evm.Protocols.Grove

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Grove `SDAO` mainnet deployment hardfork (`pragma solidity ^0.8.16`, Cancun). -/
def groveHardfork : HardforkConfig := HardforkConfig.cancun

/-- Grove `SDAO` token spec (`Grove.sol:30-418`): non-rebasing, 0 fee, no transfer callback,
    no blacklist, non-upgradeable (`tier0Safe` ERC-20 transfer semantics; unbounded ward `mint`
    and stale `_DOMAIN_SEPARATOR` after `file("name", ...)` are tracked at the governance layer). -/
def specSdao : TokenSpec := { tokenAddr := addr 0x5DA0, decimals := 18, flags := {} }

theorem grove_sdao_is_tier0Safe : classifyToken specSdao = .tier0Safe := rfl

/-- **Permit Domain Consistency Precondition**: EIP-712 `permit` matches live `name()` iff
    either `name` was never mutated via `file("name", ...)` or chainId forked. -/
def domainFreshPre (w : GroveWorld) : Prop :=
  effectiveDomainNameTag w = w.nameTag

/-- Caller-facing specification bundle for `Evm.Ecosystem.CrossProtocol`. -/
structure GroveCallSpec where
  hardfork          : HardforkConfig    := groveHardfork
  tokenSpec         : TokenSpec         := specSdao
  tokenTier         : RiskTier          := classifyToken specSdao
  reentrancyGuarded : Bool              := true  -- pure storage ERC-20; only `staticcall` in EIP-1271 (`L349`)
  solvencyInv       : GroveWorld → Prop := GroveInv
  domainFresh       : GroveWorld → Prop := domainFreshPre

def canonicalGroveCallSpec : GroveCallSpec := {}

/-- **`mint` Postcondition & Frame Condition** (`Grove.sol:278-288`):
    Authorized `mint` preserves `GroveInv`, increases `totalSupply` and `totalMinted` by `value`,
    and leaves `totalBurned` and `nameTag` unchanged. -/
theorem mint_hoare_spec (w w' : GroveWorld) (caller to : Acct) (value : Nat)
    (hInv : GroveInv w) (hStep : stepAllocate w (.mint caller to value) = .ok w') :
    GroveInv w' ∧
    w'.totalSupply = w.totalSupply + value ∧
    w'.totalMinted = w.totalMinted + value ∧
    w'.totalBurned = w.totalBurned ∧
    w'.nameTag = w.nameTag := by
  have hInv' := stepAllocate_preserves_inv w (.mint caller to value) w' hInv hStep
  unfold stepAllocate at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hOk⟩
  injection hOk with hEq; subst hEq
  cases to <;> exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **`transfer` Postcondition & Frame Condition** (`Grove.sol:195-210`):
    A successful `transfer` preserves `GroveInv` and leaves `totalSupply`, `totalMinted`,
    `totalBurned`, and `nameTag` unchanged (including self-transfers). -/
theorem transfer_hoare_spec (w w' : GroveWorld) (caller to : Acct) (value : Nat)
    (hInv : GroveInv w) (hStep : stepAllocate w (.transfer caller to value) = .ok w') :
    GroveInv w' ∧
    w'.totalSupply = w.totalSupply ∧
    w'.totalMinted = w.totalMinted ∧
    w'.totalBurned = w.totalBurned ∧
    w'.nameTag = w.nameTag := by
  have hInv' := stepAllocate_preserves_inv w (.transfer caller to value) w' hInv hStep
  unfold stepAllocate at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hOk⟩
  injection hOk with hEq; subst hEq
  cases caller <;> cases to <;> exact ⟨hInv', rfl, rfl, rfl, rfl⟩

/-- **Composed CallSpec Soundness Theorem** for `Evm.Ecosystem.CrossProtocol`. -/
theorem grove_callSpec_sound :
    canonicalGroveCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalGroveCallSpec.tokenTier = .tier0Safe ∧
    (∀ w, Reachable groveSystem w → canonicalGroveCallSpec.solvencyInv w) :=
  ⟨rfl, rfl, grove_solvency_inductive⟩

end Evm.Protocols.Grove
