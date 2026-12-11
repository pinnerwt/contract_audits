/-
  Evm/Protocols/SkyMaker/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Sky / MakerDAO (`dss`)

  Exports `SkyMakerCallSpec` pinned to `HardforkConfig.cancun` for `Evm.Ecosystem.CrossProtocol`:
    - Fundamental Accounting Equation preservation across `stepVault` & `stepRate`
    - Reentrancy / external-call boundary (`Vat` makes zero external calls; `GemJoin` isolates ERC-20s)
    - Frame conditions on `collToken`, `live`, `Line`, `ilk.rate`, and `ilk.Art`
    - `TokenRiskProfile` classification (`WETH`/`wstETH` vs `USDC`/`stETH`)
-/
import Evm.Hardforks
import Evm.Runtime.Calls
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SkyMaker.Global

namespace Evm.Protocols.SkyMaker
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee Call Specification for Sky / MakerDAO (`vat.sol`, `dog.sol`, `pot.sol`). -/
structure SkyMakerCallSpec where
  /-- Deployed Ethereum hardfork configuration (`cancun` on Ethereum Mainnet). -/
  hardfork             : HardforkConfig := HardforkConfig.cancun
  /-- `Vat` (`vat.sol`) performs ZERO external calls (pure internal accounting ledger). -/
  vatMakesExternalCall : Bool := false
  /-- Standard `GemJoin` (`join.sol`) requires exact-delivery `tier0Safe` collateral;
      blacklistable/upgradeable assets (`USDC`) require dedicated PSM/adapter isolation. -/
  requiredCollTier     : RiskTier := .tier0Safe
  /-- Governance/Jug `fold` (`vat.sol:238-245`) accrues `ilk.rate` asynchronously and can drive
      borderline vaults below `ilk.spot` into `Dog.bark` (`dog.sol:181`) → `Vat.grab` (`vat.sol:207`). -/
  asyncRateAccrual     : Bool := true

def skyMakerMainnetSpec : SkyMakerCallSpec := {}

/-- Caller precondition for standard `GemJoin` collateral integration with `Vat`. -/
def skyMakerCallerAssumes (s : MakerWorld) : Prop :=
  classifyToken s.collToken = .tier0Safe ∧ s.live = 1 ∧ s.ilk.rate > 0

theorem skyMaker_tier0_implies_safe_coll (s : MakerWorld) (h : skyMakerCallerAssumes s) :
    isSafeErc20 s.collToken :=
  (tier0_implies_safe_and_immutable s.collToken h.1).1

/-- Call-level postcondition & frame condition for Vault Subsystem (`frob`/`fork`/`grab`). -/
theorem skyMaker_vault_call_spec (s s' : MakerWorld) (a : VaultAction)
    (hInv : MakerInv s) (hStep : stepVault s a = .ok s') :
    MakerInv s' ∧
    s'.collToken = s.collToken ∧ s'.live = s.live ∧
    s'.Line = s.Line ∧ s'.ilk.rate = s.ilk.rate := by
  have hInv' := stepVault_preserves s a s' hInv hStep
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals
    cases a <;> simp only [stepVault] at hStep
    all_goals
      repeat (first | split at hStep; contradiction | split at hStep)
      all_goals (try contradiction)
      all_goals (injection hStep with hEq; subst hEq; rfl)

/-- Call-level postcondition & frame condition for Rate/Settlement Subsystem (`fold`/`heal`/`suck`/`move`). -/
theorem skyMaker_rate_call_spec (s s' : MakerWorld) (a : RateAction)
    (hInv : MakerInv s) (hStep : stepRate s a = .ok s') :
    MakerInv s' ∧
    s'.collToken = s.collToken ∧ s'.live = s.live ∧
    s'.Line = s.Line ∧ s'.ilk.Art = s.ilk.Art := by
  have hInv' := stepRate_preserves s a s' hInv hStep
  refine ⟨hInv', ?_, ?_, ?_, ?_⟩
  all_goals
    cases a <;> simp only [stepRate] at hStep
    all_goals
      repeat (first | split at hStep; contradiction | split at hStep)
      all_goals (try contradiction)
      all_goals (injection hStep with hEq; subst hEq; rfl)

/-- Hardfork pinning theorem: `skyMakerMainnetSpec` is canonically pinned to Cancun. -/
theorem skyMaker_spec_cancun_canonical :
    skyMakerMainnetSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical skyMakerMainnetSpec.hardfork :=
  ⟨rfl, rfl⟩

/-- Token risk boundary theorem: `WETH`/`wstETH` are `tier0Safe`, `USDC`/`stETH` are `tier4UpgradeableAdmin`. -/
theorem skyMaker_token_risk_boundaries :
    classifyToken specWeth   = .tier0Safe ∧
    classifyToken specWstEth = .tier0Safe ∧
    classifyToken specUsdc   = .tier4UpgradeableAdmin ∧
    classifyToken specStEth  = .tier4UpgradeableAdmin :=
  ⟨rfl, rfl, rfl, rfl⟩

end Evm.Protocols.SkyMaker
