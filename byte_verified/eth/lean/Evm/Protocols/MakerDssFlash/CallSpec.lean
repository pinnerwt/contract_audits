/-
  Evm/Protocols/MakerDssFlash/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for MakerDAO DSS Flash
  Exports `MakerDssFlashCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop165`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet ERC-3156 DAI Flash Mint Module).
    - Token Risk Classification (`TokenRiskProfile`): DAI (`specDai`) classifies as `tier0Safe` (`isSafeErc20`).
    - Reentrancy & Integration Boundary: `modifier lock` (`src/flash.sol:74-79`) guards `flashLoan` (`:137`) &
      `vatDaiFlashLoan` (`:166`), and `maxFlashLoan` (`:115`) returns `0` when `locked != 0`.
      Downstream integrators MUST account for zero-fee flash-mint amplification (`flashFee = 0`, up to `max`)
      and instant governance ceiling halts (`file("max", 0)`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.MakerDssFlash.Global

namespace Evm.Protocols.MakerDssFlash
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for MakerDAO `DssFlash` (`src/flash.sol:45-183`). -/
structure MakerDssFlashCallSpec where
  hardfork                  : HardforkConfig := HardforkConfig.cancun
  flashToken                : TokenSpec      := specDai
  flashTokenRiskTier        : RiskTier       := classifyToken specDai
  hasReentrancyGuard        : Bool           := true  -- `modifier lock` (`src/flash.sol:74-79`)
  hasReadOnlyReentrancyLock : Bool           := true  -- `maxFlashLoan` returns `0` when `locked != 0` (`:115`)
  zeroFeeAmplificationSeam  : Bool           := true  -- `flashFee` returns `0` unconditionally (`:129`)
  governanceHaltSeam        : Bool           := true  -- `file("max", 0)` or `vat.live() == 0` halts loans
  deriving DecidableEq, Repr

def canonicalMakerDssFlashSpec : MakerDssFlashCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    `DssFlash` is pinned to `HardforkConfig.cancun`; DAI classifies as `tier0Safe` (`isSafeErc20`),
    while flagging zero-fee flash-mint amplification and governance ceiling halt seams. -/
theorem maker_dss_flash_callspec_risk_profile :
    canonicalMakerDssFlashSpec.hardfork = HardforkConfig.cancun ∧
    canonicalMakerDssFlashSpec.flashTokenRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalMakerDssFlashSpec.flashToken ∧
    canonicalMakerDssFlashSpec.hasReentrancyGuard = true ∧
    canonicalMakerDssFlashSpec.hasReadOnlyReentrancyLock = true ∧
    canonicalMakerDssFlashSpec.zeroFeeAmplificationSeam = true ∧
    canonicalMakerDssFlashSpec.governanceHaltSeam = true :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `flashLoan` Round-Trip)**:
    Entering and settling an ERC-3156 `flashLoan` preserves `MakerDssFlashGlobalInv` and restores
    `locked = 0`, `vatSinFlash = 0`, `daiSupply`, `vatVice`, `maxCeiling`, `vowBal`, and `wards`. -/
theorem maker_dss_flash_roundtrip_hoare_spec (s s1 s2 : MakerDssFlashWorld)
    (receiver : FlashAccount) (token : Address) (amount : Nat) (cbRet : Nat)
    (hInv : MakerDssFlashGlobalInv s)
    (hEnter : stepFlash s (.enterFlashLoan receiver token amount) = .ok s1)
    (hResume : stepFlash s1 (.resumeFlashLoan cbRet) = .ok s2) :
    MakerDssFlashGlobalInv s2 ∧ s2.locked = 0 ∧ s2.vatSinFlash = 0 ∧
    s2.daiSupply = s.daiSupply ∧ s2.vatVice = s.vatVice ∧
    s2.maxCeiling = s.maxCeiling ∧ s2.vowBal = s.vowBal ∧ s2.wards = s.wards := by
  have hInv1 := stepFlash_preserves_inv s _ s1 hInv hEnter
  have hInv2 := stepFlash_preserves_inv s1 _ s2 hInv1 hResume
  simp only [stepFlash, pushCallFrame] at hEnter
  rcases ite_err_eq_ok hEnter with ⟨hL0, hEnter⟩; rcases ite_err_eq_ok hEnter with ⟨_, hEnter⟩
  rcases ite_err_eq_ok hEnter with ⟨_, hEnter⟩; rcases ite_err_eq_ok hEnter with ⟨_, hEnter⟩
  split at hEnter
  · cases hEnter
  · injection hEnter with hEq1; subst hEq1
    simp only [stepFlash] at hResume
    rcases ite_err_eq_ok hResume with ⟨_, hResume⟩; rcases ite_err_eq_ok hResume with ⟨_, hResume⟩
    rcases ite_err_eq_ok hResume with ⟨_, hResume⟩; injection hResume with hEq2; subst hEq2
    have hL : s.locked = 0 := by revert hL0; cases s.locked <;> simp
    have hSin0 : s.vatSinFlash = 0 := (hInv.2.2.2.2.2.2.1 hL).1
    exact ⟨hInv2, rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, rfl, rfl, rfl⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Zero-Fee 500M DAI Flash Amplification & Governance Halt)**. -/
theorem maker_dss_flash_cross_protocol_seam :
    flashFee witnessFlashState DAI_TOKEN 500_000_000 = .ok 0 ∧
    (∃ s1 s2 s3,
      stepFlash witnessFlashState (.enterFlashLoan .borrower DAI_TOKEN 500_000_000) = .ok s1 ∧
      MakerDssFlashGlobalInv s1 ∧ s1.locked = 1 ∧ s1.daiBal .borrower = 500_000_000 ∧
      s1.daiSupply = 500_001_000 ∧ maxFlashLoan s1 DAI_TOKEN = 0 ∧
      stepFlash s1 (.enterFlashLoan .borrower DAI_TOKEN 1) = .error (.Revert "DssFlash/reentrancy-guard") ∧
      stepFlash s1 (.resumeFlashLoan CALLBACK_SUCCESS) = .ok s2 ∧
      MakerDssFlashGlobalInv s2 ∧ s2.locked = 0 ∧ s2.vatSinFlash = 0 ∧ s2.vowBal = 0 ∧
      stepGovernance s2 (.fileMax .governance 0) = .ok s3 ∧
      MakerDssFlashGlobalInv s3 ∧ maxFlashLoan s3 DAI_TOKEN = 0 ∧
      stepFlash s3 (.enterFlashLoan .borrower DAI_TOKEN 1) = .error (.Revert "DssFlash/ceiling-exceeded")) :=
  counterexample_dss_flash_zero_fee_amplification_and_halt.2

end Evm.Protocols.MakerDssFlash
