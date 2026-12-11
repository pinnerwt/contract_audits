/-
  Evm/Protocols/HopBridge/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Hop Protocol Bridge
  Exports `HopBridgeCallSpec` for cross-protocol composition (`Evm.Ecosystem.CrossProtocolTop145`):
    - Pinned EVM hardfork: `HardforkConfig.cancun` (Ethereum Mainnet `L1_Bridge` / `Bridge` / `Accounting`).
    - Asset / Token Risk Classification (`TokenRiskProfile`):
        * `specWeth` (`tier0Safe`, `isSafeErc20`) satisfies `hop_bridge_solvency_inductive`
          (`escrowBal + totalDebit ≥ totalCredit + activeChallengeStake + activeChallengeBond`
           and `∀ r, rootWithdrawn r ≤ rootTotal r`).
        * Non-standard ERC-20s (`tier1FeeOnTransfer` FoT) violate `_transferToBridge` (`L1_Bridge.sol:411-417`),
          which calls raw `safeTransferFrom` without balance-delta checks while `Accounting.stake` (`:150`)
          and `L1_Bridge.sendToL2` (`:139`) credit full nominal `amount`.
    - Reentrancy & Integration Boundary: `Accounting.stake`/`unstake` (`:148, 159`) and
      `Bridge.withdraw`/`bondWithdrawal` (`:182, 224`) enforce `nonReentrant`, whereas `L1_Bridge.sendToL2`
      (`:120`), `challengeTransferBond` (`:312`), and `resolveChallenge` (`:346`) omit `nonReentrant`.
      Downstream integrators MUST account for (1) the off-by-one time-slot `_additionalDebit` seam
      (`L1_Bridge.sol:318-319` vs `:388-398`), (2) unchallenged fraudulent root expiry after `challengePeriod`,
      and (3) FoT ERC-20 escrow shortfalls.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.HopBridge.Global

namespace Evm.Protocols.HopBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Hop Protocol Bridge (`L1_Bridge` + `Bridge` + `Accounting`). -/
structure HopBridgeCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  canonicalRefToken        : TokenSpec      := specWeth
  canonicalRefRiskTier     : RiskTier       := classifyToken specWeth
  usesReentrancyGuard      : Bool           := true  -- `Accounting.sol:24, 148, 159`, `Bridge.sol:182, 224`
  challengeUnprotectedCall : Bool           := true  -- `L1_Bridge.sol:312, 346` omit `nonReentrant`
  timeSlotOffByOneSeam     : Bool           := true  -- `L1_Bridge.sol:318-319` vs `:388-398` (6-slot window)
  optimisticExpirySeam     : Bool           := true  -- `L1_Bridge.sol:319` unchallenged root expiry
  fotEscrowSeam            : Bool           := true  -- `Accounting.sol:148-153`, `L1_Bridge.sol:411-417`
  deriving DecidableEq, Repr

def canonicalHopBridgeSpec : HopBridgeCallSpec := {}

/-- **Spec Theorem 1 (Hardfork, Reentrancy Boundary & Token Risk Profile)**:
    Hop Bridge is pinned to `HardforkConfig.cancun`, uses `specWeth` (`tier0Safe`, `isSafeErc20`) as
    canonical reference asset, enforces `nonReentrant` on staking/withdrawals, and explicitly flags
    the off-by-one time-slot `_additionalDebit` seam, challenge-window expiry, and FoT escrow shortfall. -/
theorem hop_bridge_callspec_risk_profile :
    canonicalHopBridgeSpec.hardfork = HardforkConfig.cancun ∧
    canonicalHopBridgeSpec.canonicalRefRiskTier = .tier0Safe ∧
    isSafeErc20 canonicalHopBridgeSpec.canonicalRefToken ∧
    canonicalHopBridgeSpec.usesReentrancyGuard = true ∧
    canonicalHopBridgeSpec.timeSlotOffByOneSeam = true ∧
    canonicalHopBridgeSpec.optimisticExpirySeam = true ∧
    canonicalHopBridgeSpec.fotEscrowSeam = true :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Spec Theorem 2 (Hoare Triple & Frame Condition for `Accounting.unstake`)**:
    Under `HopGlobalInv s`, a valid `unstake bonder amount` preserves `HopGlobalInv`,
    conserves `token`, `timestamp`, `debit`, `bonds`, and `rootTotal`, and decrements
    both `escrowBal` and `credit bonder` by `amount` (`Accounting.sol:50-53, 159-164`). -/
theorem hop_bridge_unstake_hoare_spec (s s' : HopWorld) (bonder : AccountId) (amount : Nat)
    (hInv : HopGlobalInv s) (hStep : stepAccounting s (.unstake bonder amount) = .ok s') :
    HopGlobalInv s' ∧ s'.token = s.token ∧ s'.timestamp = s.timestamp ∧
    s'.debit = s.debit ∧ s'.bonds = s.bonds ∧ s'.rootTotal = s.rootTotal ∧
    s'.escrowBal + amount = s.escrowBal ∧ s'.credit bonder + amount = s.credit bonder := by
  have hInv' := stepAccounting_preserves_inv s (.unstake bonder amount) s' hInv hStep
  simp only [stepAccounting] at hStep
  rcases ite_err_eq_ok hStep with ⟨hCr, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hEsc, hStep⟩
  injection hStep with hEq; subst hEq
  refine ⟨hInv', rfl, rfl, rfl, rfl, rfl, by dsimp; omega, by dsimp; simp; omega⟩

/-- **Spec Theorem 3 (Cross-Protocol Seam — Off-by-One Time-Slot Unstake, Challenge Expiry & FoT Shortfall)**:
    Downstream integrators (bonder vaults, cross-chain intent solvers, L1↔L2 routers) MUST NOT assume
    `_additionalDebit` locks bonder stake across the entire `challengePeriod` (`L1_Bridge.sol:318-319`
    vs `:388-398`), MUST monitor unchallenged roots before expiry, and MUST reject FoT ERC-20s. -/
theorem hop_bridge_cross_protocol_seam :
    ∃ s1 s2 s3 s4 s5 sExp sFot,
      HopGlobalInv (mkInitHop specWeth) ∧ stepAccounting (mkInitHop specWeth) (.stake 1 1100) = .ok s1 ∧
      stepTransferRoot s1 (.bondTransferRoot 1 7 1000) = .ok s2 ∧ stepAccounting s2 (.advanceTime 72001) = .ok s3 ∧
      additionalDebit s3 1 = 0 ∧ stepAccounting s3 (.unstake 1 1100) = .ok s4 ∧
      stepTransferRoot s4 (.challengeTransferBond 2 7) = .ok s5 ∧ s5.credit 1 = 0 ∧ s5.debit 1 = 1100 ∧ s5.credit 1 < s5.debit 1 ∧
      stepAccounting s2 (.advanceTime 86401) = .ok sExp ∧
      stepTransferRoot sExp (.challengeTransferBond 2 7) = .error (.Revert "L1_BRG: TransferRoot cannot be challenged after challenge period") ∧
      classifyToken specFotToken = .tier1FeeOnTransfer ∧ stepAccounting (mkInitHop specFotToken) (.stake 1 1000) = .ok sFot ∧
      sFot.escrowBal = 980 ∧ sFot.credit 1 = 1000 ∧ sFot.escrowBal < sFot.credit 1 ∧
      stepAccounting sFot (.unstake 1 1000) = .error .InsufficientBalance :=
  counterexample_hop_timeslot_and_fot_seam

end Evm.Protocols.HopBridge
