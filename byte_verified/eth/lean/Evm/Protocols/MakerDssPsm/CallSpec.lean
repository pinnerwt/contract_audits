/-
  Evm/Protocols/MakerDssPsm/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for MakerDAO DSS PSM
  Exports `MakerDssPsmCallSpec` (`HardforkConfig.cancun`), `maker_dss_psm_callspec_risk_profile`, and
  `maker_dss_psm_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop165`.
  USDC (`specUsdc`) is `tier4UpgradeableAdmin` (`hasBlacklist = true`, `isUpgradeable = true`);
  DAI (`specDai`) is `tier0Safe`; `sellGem`/`buyGem` (`src/psm.sol:109-132`) omit `nonReentrant`;
  `file("tin"|"tout")` (`L91-97`) is unbounded; `AuthGemJoin5.cage()` (`join-5-auth.sol:72-96`) halts `join` only.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.MakerDssPsm.Global

namespace Evm.Protocols.MakerDssPsm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for MakerDAO `DAI` (`0x6B175474E89094C44Da98b954EedeAC495271d0F`, immutable ERC-20). -/
def specDai : TokenSpec :=
  { tokenAddr := addr 0x6B17
    flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                   hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for MakerDAO DSS PSM (`DssPsm.sol` + `AuthGemJoin5`). -/
structure MakerDssPsmCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  gemToken                : TokenSpec      := specUsdc
  daiToken                : TokenSpec      := specDai
  gemRiskTier             : RiskTier       := classifyToken specUsdc
  daiRiskTier             : RiskTier       := classifyToken specDai
  psmNonReentrant         : Bool           := false -- `sellGem`/`buyGem` omit `nonReentrant` (`src/psm.sol:109-132`)
  unboundedTollParams     : Bool           := true  -- `file("tin"|"tout")` has no cap (`src/psm.sol:91-97`)
  cageHaltsJoinOnly       : Bool           := true  -- `cage()` checks `live == 1` only in `join` (`join-5-auth.sol:82, 90`)
  usdcBlacklistEscrowRisk : Bool           := true  -- `gem.transfer` reverts if escrow blacklisted (`join-5-auth.sol:94`)
  deriving DecidableEq, Repr

def canonicalMakerDssPsmSpec : MakerDssPsmCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)** -/
theorem maker_dss_psm_callspec_risk_profile :
    canonicalMakerDssPsmSpec.hardfork = HardforkConfig.cancun ∧
    canonicalMakerDssPsmSpec.gemToken.flags.hasBlacklist = true ∧
    canonicalMakerDssPsmSpec.gemToken.flags.isUpgradeable = true ∧
    canonicalMakerDssPsmSpec.gemRiskTier = .tier4UpgradeableAdmin ∧
    canonicalMakerDssPsmSpec.daiRiskTier = .tier0Safe ∧
    canonicalMakerDssPsmSpec.psmNonReentrant = false ∧
    canonicalMakerDssPsmSpec.unboundedTollParams = true ∧
    canonicalMakerDssPsmSpec.cageHaltsJoinOnly = true ∧
    canonicalMakerDssPsmSpec.usdcBlacklistEscrowRisk = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `DssPsm.sellGem`)**:
    Preserves `MakerDssPsmGlobalInv`, enforces `psmDebt ≤ debtCeiling`, increases `gemEscrow` by `gemAmt`,
    `psmDebt` by `gemAmt * to18ConversionFactor`, and leaves `tin`, `tout`, `debtCeiling`, `live` unchanged. -/
theorem maker_dss_psm_sellGem_hoare_spec (s s' : PsmWorld) (caller usr : PsmAccount) (gemAmt : Nat)
    (hInv : MakerDssPsmGlobalInv s) (hStep : stepUser s (.sellGem caller usr gemAmt) = .ok s') :
    MakerDssPsmGlobalInv s' ∧ s'.psmDebt ≤ s'.debtCeiling ∧ s.live = true ∧
    s'.gemEscrow = s.gemEscrow + gemAmt ∧
    s'.psmDebt = s.psmDebt + gemAmt * s.to18ConversionFactor ∧
    s'.tin = s.tin ∧ s'.tout = s.tout ∧ s'.debtCeiling = s.debtCeiling ∧ s'.live = s.live := by
  have hInv' := stepUser_preserves_inv s (.sellGem caller usr gemAmt) s' hInv hStep
  have hCeil := sellGem_enforces_debt_ceiling s s' caller usr gemAmt hStep
  rcases hInv with ⟨_, _, _, _, _, hFee, hReb⟩
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hLive, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  injection hStep with hEq; subst hEq
  have hDel : deliveredAmount s.gemToken gemAmt = gemAmt := by simp [deliveredAmount, hFee, hReb]
  exact ⟨hInv', hCeil, by simpa using hLive, by simp [hDel], rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam for `Evm.Ecosystem.CrossProtocolTop165`)**:
    USDC blacklist freezing `AuthGemJoin5` escrow on `buyGem`, `Vat/ceiling-exceeded` line saturation,
    unbounded `tin` underflow on `sellGem`, and `cage()` halting `sellGem`. -/
theorem maker_dss_psm_cross_protocol_seam :
    ∃ s1 sBlk sTin sCaged,
      MakerDssPsmGlobalInv witnessUsdcPsm ∧
      stepUser witnessUsdcPsm (.sellGem .alice .alice (1000 * 10 ^ 6)) = .ok s1 ∧
      s1.psmDebt = 1000 * 10 ^ 18 ∧ s1.gemEscrow = 1000 * 10 ^ 6 ∧
      stepUser s1 (.sellGem .bob .bob (10 ^ 6)) = .error (.Revert "Vat/ceiling-exceeded") ∧
      stepGov s1 (.blacklistEscrow true) = .ok sBlk ∧
      stepUser sBlk (.buyGem .alice .alice (1000 * 10 ^ 6)) = .error (.Revert "AuthGemJoin5/failed-transfer") ∧
      stepGov s1 (.fileTin (2 * WAD)) = .ok sTin ∧
      stepUser sTin (.sellGem .bob .bob (10 ^ 6)) = .error (.Revert "DssPsm/sub-underflow") ∧
      stepGov s1 .cage = .ok sCaged ∧
      stepUser sCaged (.sellGem .bob .bob (10 ^ 6)) = .error (.Revert "AuthGemJoin5/not-live") :=
  counterexample_dss_psm_usdc_blacklist_and_fee_ceiling_seam

end Evm.Protocols.MakerDssPsm
