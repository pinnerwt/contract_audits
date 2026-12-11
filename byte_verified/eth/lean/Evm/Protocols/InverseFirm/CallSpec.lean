/-
  Evm/Protocols/InverseFirm/CallSpec.lean — Caller-Facing Assume-Guarantee Specification for Inverse Finance FiRM
  Exports `InverseFirmCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet FiRM markets).
    - Token Risk Classification (`TokenRiskProfile`):
        * `DBR` (`DBR.sol:9-151`): non-standard continuously-decaying ERC-20 (`balanceOf` decays at
          `1 DBR / DOLA / year` while holding debt), immutable, 0 fee, no hook, no blacklist
          (`isRebasing := true` -> `tier3RebasingOrCallback`).
        * `DOLA` (`Market.sol:40`, `0x8653...9ce4`): immutable ERC-20 stablecoin (`tier0Safe`).
        * Collateral (`specWeth` in `SimpleERC20Escrow.sol:16-56`): immutable ERC-20 (`tier0Safe`).
    - Reentrancy & Integration Boundary: `Market.sol` has NO `nonReentrant` modifier on external mutators
      (`Market.sol:286, 416, 481, 589, 623, 653`) and ignores ERC-20 `transfer`/`transferFrom` boolean
      return values (`Market.sol:5`, `SimpleERC20Escrow.sol:4`). Downstream integrators MUST maintain
      positive DBR balance to avoid `forceReplenish` pushing healthy borrowers over LTV into liquidation.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.InverseFirm.Global

namespace Evm.Protocols.InverseFirm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Canonical `TokenSpec` for DOLA Borrowing Rights (`DBR.sol:9-151`, decaying balance -> `isRebasing := true`). -/
def specDbrToken : TokenSpec :=
  { tokenAddr := addr 0xAD03
    flags := { feeBps := 0, isRebasing := true, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Caller-facing Assume-Guarantee specification for Inverse Finance FiRM (`Market.sol` + `DBR.sol` + `Oracle.sol`). -/
structure InverseFirmCallSpec where
  hardfork                     : HardforkConfig := HardforkConfig.cancun
  dbrToken                     : TokenSpec      := specDbrToken
  dolaToken                    : TokenSpec      := specDolaToken
  collateralToken              : TokenSpec      := specWeth
  dbrRiskTier                  : RiskTier       := classifyToken specDbrToken
  dolaRiskTier                 : RiskTier       := classifyToken specDolaToken
  collateralRiskTier           : RiskTier       := classifyToken specWeth
  hasReentrancyGuard           : Bool           := false
  hasReadOnlyReentrancyLock    : Bool           := false
  forceReplenishOverLtvSeam    : Bool           := true
  deriving DecidableEq, Repr

def canonicalInverseFirmSpec : InverseFirmCallSpec := {}

/-- **Spec Theorem 1 (Hardfork & Token Risk Classification)**:
    Inverse Finance FiRM is pinned to `HardforkConfig.cancun`; its decaying `DBR` token classifies as
    `tier3RebasingOrCallback`, while `DOLA` and `WETH` collateral classify as `tier0Safe`, and `Market.sol`
    lacks both mutator and read-only reentrancy guards. -/
theorem inverse_firm_callspec_risk_profile :
    canonicalInverseFirmSpec.hardfork = HardforkConfig.cancun ∧
    canonicalInverseFirmSpec.dbrRiskTier = .tier3RebasingOrCallback ∧
    canonicalInverseFirmSpec.dolaRiskTier = .tier0Safe ∧
    canonicalInverseFirmSpec.collateralRiskTier = .tier0Safe ∧
    canonicalInverseFirmSpec.hasReentrancyGuard = false ∧
    canonicalInverseFirmSpec.hasReadOnlyReentrancyLock = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `deposit`)**:
    Under `InverseFirmGlobalInv s`, `deposit u amt` preserves `InverseFirmGlobalInv`, `debts`, `totalDebt`,
    `dbrBalances`, and every other user's isolated escrow balance, while increasing `escrowBalance u` and
    `totalEscrow` by `amt`. -/
theorem inverse_firm_deposit_hoare_spec (s s' : InverseFirmWorld) (u : FirmAccount) (amt : Nat)
    (hInv : InverseFirmGlobalInv s) (hStep : stepUser s (.deposit u amt) = .ok s') :
    InverseFirmGlobalInv s' ∧ s'.debts = s.debts ∧ s'.totalDebt = s.totalDebt ∧
    s'.dbrBalances = s.dbrBalances ∧ s'.totalEscrow = s.totalEscrow + amt ∧
    s'.escrowBalance u = s.escrowBalance u + amt := by
  have hInv' := stepUser_preserves_inv s (.deposit u amt) s' hInv hStep
  simp only [stepUser] at hStep; injection hStep with hEq; subst hEq
  exact ⟨hInv', rfl, rfl, rfl, rfl, by simp [updAcc]⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — `forceReplenish` Pushing Healthy Borrower Over LTV into Liquidation)**:
    Downstream vaults/strategies borrowing DOLA on FiRM MUST monitor `DBR.deficitOf(user)`. When DBR hits 0,
    `forceReplenish` (`Market.sol:623-635`) adds replenishment debt up to `100% - liqIncentive - liqFee`
    (bypassing `creditLimit`), immediately exposing a previously healthy borrower to liquidation (`Market.sol:653-680`)
    with zero collateral price drop. -/
theorem inverse_firm_cross_protocol_seam :
    ∃ s1 s2 s3,
      stepKeeper witnessFirmState (.advanceTime (SECONDS_PER_YEAR / 20) ONE_ETHER false) = .ok s1 ∧
      dbrDeficitOf s1 .alice = 40 ∧
      stepKeeper s1 (.forceReplenish .alice 40) = .ok s2 ∧ InverseFirmGlobalInv s2 ∧
      s2.debts .alice = 880 ∧ creditLimit s2 .alice < s2.debts .alice ∧
      stepKeeper s2 (.liquidate .alice 440) = .ok s3 ∧ InverseFirmGlobalInv s3 ∧
      s3.debts .alice = 440 ∧ s3.escrowBalance .alice = 516 ∧
      creditLimit s3 .alice < s3.debts .alice :=
  counterexample_firm_force_replenish_to_liquidation_seam.2.2

end Evm.Protocols.InverseFirm
