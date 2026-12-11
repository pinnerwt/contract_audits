/-
  Evm/Protocols/AaveGho/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Aave GHO
  Exports `AaveGhoCallSpec` for `Evm.Ecosystem.CrossProtocolTop125` (pinned to `HardforkConfig.cancun`):
    - Token Risk (`TokenRiskProfile`): `ghoTokenSpec` (`GhoToken.sol:13-130`) → `tier0Safe`
      (non-rebasing, 0% fee, no callback/blacklist, non-upgradeable); GSM underlying `specUsdc` → `tier4UpgradeableAdmin`.
    - Reentrancy / Call Boundary: `GhoFlashMinter.flashLoan` (`GhoFlashMinter.sol:68-90`) calls
      untrusted `receiver.onFlashLoan` during mint→burn window; `getFacilitatorBucket` & `canSwap` are `STATICCALL`-safe.
    - Cross-Protocol Seams: (1) `setFacilitatorBucketCapacity` (`GhoToken.sol:104-114`) can invert
      `bucketCapacity < bucketLevel`; (2) `Gsm.seize` (`Gsm.sol:220-233`) permanently halts swaps & drains underlying.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.AaveGho.Global

namespace Evm.Protocols.AaveGho
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Source-verified `TokenSpec` for Ethereum mainnet `GhoToken` (`GhoToken.sol:13-130`). -/
def ghoTokenSpec : TokenSpec := {
  tokenAddr := addr 0x40D1
  decimals  := 18
  flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                 hasBlacklist := false, isUpgradeable := false }
}

/-- Caller-facing Assume-Guarantee specification for Aave GHO (`GhoToken`, `GhoFlashMinter`, `Gsm`). -/
structure AaveGhoCallSpec where
  hardfork                   : HardforkConfig := HardforkConfig.cancun
  ghoSpec                    : TokenSpec      := ghoTokenSpec
  gsmUnderlyingSpec          : TokenSpec      := specUsdc
  ghoRiskTier                : RiskTier       := classifyToken ghoTokenSpec
  gsmUnderlyingRiskTier      : RiskTier       := classifyToken specUsdc
  flashLoanCallbackWindow    : Bool           := true  -- `GhoFlashMinter.sol:77-85` mint→callback→burn
  staticCallSafeBucketRead   : Bool           := true  -- `GhoToken.sol:122-124`, `Gsm.sol:367-369`
  bucketCapInversionSeam     : Bool           := true  -- `GhoToken.sol:104-114`
  gsmIrreversibleSeizeSeam   : Bool           := true  -- `Gsm.sol:220-233`
  deriving DecidableEq, Repr

def canonicalAaveGhoSpec : AaveGhoCallSpec := {}

/-- **Spec Theorem 1 (Hardfork, Reentrancy Boundary & Token Risk Classification)**:
    Pinned to `HardforkConfig.cancun`; `ghoTokenSpec` is `tier0Safe` at ERC-20 transfer layer,
    `specUsdc` GSM collateral is `tier4UpgradeableAdmin`, and both protocol seams are flagged. -/
theorem aave_gho_callspec_risk_profile :
    canonicalAaveGhoSpec.hardfork = HardforkConfig.cancun ∧
    canonicalAaveGhoSpec.ghoRiskTier = .tier0Safe ∧
    canonicalAaveGhoSpec.gsmUnderlyingRiskTier = .tier4UpgradeableAdmin ∧
    isSafeErc20 canonicalAaveGhoSpec.ghoSpec ∧
    canonicalAaveGhoSpec.flashLoanCallbackWindow = true ∧
    canonicalAaveGhoSpec.staticCallSafeBucketRead = true ∧
    canonicalAaveGhoSpec.bucketCapInversionSeam = true ∧
    canonicalAaveGhoSpec.gsmIrreversibleSeizeSeam = true :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `GhoFlashMinter.flashLoan`)**:
    Preserves `GlobalInv`, leaves `totalSupply`, `bucketLevel`, `bucketCapacity`, `gsmFrozen`,
    `gsmSeized`, and `gsmUnderlyingBal` unchanged across the completed flash-mint (`GhoFlashMinter.sol:68-90`). -/
theorem aave_gho_flashloan_hoare_spec (s s' : GhoWorld) (receiver : AccountId) (amount : Nat)
    (isApp cbOk : Bool) (hInv : GlobalInv s)
    (hCall : stepFacilitator s (.flashLoan receiver amount isApp cbOk) = .ok s') :
    GlobalInv s' ∧ s'.totalSupply = s.totalSupply ∧ s'.bucketLevel = s.bucketLevel ∧
    s'.bucketCapacity = s.bucketCapacity ∧ s'.gsmFrozen = s.gsmFrozen ∧
    s'.gsmSeized = s.gsmSeized ∧ s'.gsmUnderlyingBal = s.gsmUnderlyingBal := by
  have hInv' := stepFacilitator_preserves_inv s (.flashLoan receiver amount isApp cbOk) s' hInv hCall
  unfold stepFacilitator at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; have ⟨_, hCall⟩ := ite_err_eq_ok hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; dsimp only at hCall
  have ⟨_, hCall⟩ := ite_err_eq_ok hCall; injection hCall with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Bucket Cap Inversion & Irreversible GSM Seize)**:
    Integrators MUST NOT assume `bucketLevel ≤ bucketCapacity` or permanent GSM redemption liveness. -/
theorem aave_gho_cross_protocol_seam :
    ∃ s1 s2 s3,
      Reachable ghoSystem s1 ∧ Reachable ghoSystem s2 ∧ Reachable ghoSystem s3 ∧
      s2.bucketLevel GSM_ID = 1000 ∧ s2.bucketCapacity GSM_ID = 200 ∧
      s2.bucketCapacity GSM_ID < s2.bucketLevel GSM_ID ∧
      stepFacilitator s2 (.mint GSM_ID 9 1) = .error (.Revert "FACILITATOR_BUCKET_CAPACITY_EXCEEDED") ∧
      s3.gsmSeized = true ∧ s3.gsmUnderlyingBal = 0 ∧ s3.bucketLevel GSM_ID = 1000 ∧
      s3.totalSupply = 1000 ∧
      stepFacilitator s3 (.gsmBuyAsset 9 100 0) = .error (.Revert "GSM_SEIZED") :=
  counterexample_gho_bucket_cap_inversion_and_gsm_seize_seam

end Evm.Protocols.AaveGho
