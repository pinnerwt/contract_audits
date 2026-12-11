/-
  Evm/Protocols/ListaDao/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Lista DAO (`Moolah`)
  Exports `ListaCallSpec` (pinned to `HardforkConfig.cancun`) and `lista_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`moolah/Moolah.sol:34-39, 306-658, 901-912`):
    - `UUPSUpgradeable` + `AccessControlEnumerableUpgradeable` + `PausableUpgradeable` (`Moolah.sol:35-38`)
    - `nonReentrant` on all core entrypoints EXCEPT `flashLoan` (`Moolah.sol:647`)
    - `whenNotPaused` freezes withdrawals and liquidations when `PAUSER` pauses (`Moolah.sol:347, 529, 901`)
    - Bad-debt socialization (`Moolah.sol:570-581`) reduces supplier share value during collateral shortfalls
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ListaDao.Global

namespace Evm.Protocols.ListaDao
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Lista DAO (`moolah/Moolah.sol`). -/
structure ListaCallSpec where
  hardfork                 : HardforkConfig   := HardforkConfig.cancun
  isUpgradeable            : Bool             := true  -- `UUPSUpgradeable` (`Moolah.sol:35, 912`)
  pausable                 : Bool             := true  -- `PausableUpgradeable` (`Moolah.sol:38, 901-910`)
  hasWhitelist             : Bool             := true  -- `whiteList` + `liquidationWhitelist` (`Moolah.sol:68, 75`)
  hasCoreReentrancyGuard   : Bool             := true  -- `nonReentrant` on core fns (`Moolah.sol:312-618`)
  flashLoanReentrancyGuard : Bool             := false -- `flashLoan` omits `nonReentrant` (`Moolah.sol:647`)
  requiredTokenTier        : RiskTier         := .tier0Safe
  preservesCore            : ∀ s a s', GlobalInv s → stepCore s a = .ok s' → GlobalInv s'
  preservesLiqAdmin        : ∀ s a s', GlobalInv s → stepLiqAdmin s a = .ok s' → GlobalInv s'
  preservesSolvency        : ∀ (init : ListaWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepCore stepLiqAdmin) s → GlobalInv s
  frameTokensCore          : ∀ s a s', stepCore s a = .ok s' →
    s'.loanToken = s.loanToken ∧ s'.collToken = s.collToken
  frameTokensLiqAdmin      : ∀ s a s', stepLiqAdmin s a = .ok s' →
    s'.loanToken = s.loanToken ∧ s'.collToken = s.collToken

private theorem lista_frame_tokens_core (s : ListaWorld) (a : CoreAction) (s' : ListaWorld)
    (hStep : stepCore s a = .ok s') : s'.loanToken = s.loanToken ∧ s'.collToken = s.collToken := by
  cases a <;> simp only [stepCore] at hStep
  all_goals repeat (split at hStep <;> first | contradiction | skip)
  all_goals (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

private theorem lista_frame_tokens_liq_admin (s : ListaWorld) (a : LiqAdminAction) (s' : ListaWorld)
    (hStep : stepLiqAdmin s a = .ok s') : s'.loanToken = s.loanToken ∧ s'.collToken = s.collToken := by
  cases a <;> simp only [stepLiqAdmin] at hStep
  all_goals repeat (split at hStep <;> first | contradiction | skip)
  all_goals (injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩)

/-- Canonical verified `ListaCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop45`. -/
def canonicalListaCallSpec : ListaCallSpec where
  preservesCore       := stepCore_preserves
  preservesLiqAdmin   := stepLiqAdmin_preserves
  preservesSolvency   := lista_solvency_inductive
  frameTokensCore     := lista_frame_tokens_core
  frameTokensLiqAdmin := lista_frame_tokens_liq_admin

/-- Assumption-guarantee bridge: `tier0Safe` loan & collateral tokens satisfy `isSafeErc20`. -/
theorem lista_tier0_implies_safe_tokens (s : ListaWorld)
    (hLoan : classifyToken s.loanToken = .tier0Safe)
    (hColl : classifyToken s.collToken = .tier0Safe) :
    isSafeErc20 s.loanToken ∧ isSafeErc20 s.collToken :=
  ⟨(tier0_implies_safe_and_immutable s.loanToken hLoan).1,
   (tier0_implies_safe_and_immutable s.collToken hColl).1⟩

/-- Hardfork & security-boundary classification (`Cancun`, upgradeable, pausable, `flashLoan` unguarded). -/
theorem lista_risk_classification :
    canonicalListaCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalListaCallSpec.hardfork ∧
    canonicalListaCallSpec.isUpgradeable = true ∧
    canonicalListaCallSpec.pausable = true ∧
    canonicalListaCallSpec.flashLoanReentrancyGuard = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop45`. -/
theorem lista_cross_protocol_seam :
    ∃ (s₀ s₁ s₂ : ListaWorld) (liq bob : Address), GlobalInv s₀ ∧
      stepLiqAdmin s₀ (.liquidate liq (addr 1) 1000) = .ok s₁ ∧
      toAssetsDown (s₁.supplyShares bob) s₁.totalSupplyAssets s₁.totalSupplyShares <
      toAssetsDown (s₀.supplyShares bob) s₀.totalSupplyAssets s₀.totalSupplyShares ∧
      stepLiqAdmin s₁ (.setPause true) = .ok s₂ ∧
      stepCore s₂ (.withdraw bob 100) = .error (.Revert "PAUSED") :=
  counterexample_lista_bad_debt_or_pause_seam

end Evm.Protocols.ListaDao
