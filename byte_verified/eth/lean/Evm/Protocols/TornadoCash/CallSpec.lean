/-
  Evm/Protocols/TornadoCash/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Tornado Cash
  Exports `TornadoCallSpec` (pinned to `HardforkConfig.cancun`) and `tornado_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop45`.
  Source-verified (`Tornado.sol:22-99`, `MerkleTreeWithHistory.sol:33, 89-115`, `ETHTornado.sol:17-45`):
    - Immutable non-proxy pool with fixed `denomination`, immutable `verifier` & `hasher`, zero admin pause
    - `nonReentrant` (`ReentrancyGuard`) on both `deposit` (`Tornado.sol:55`) and `withdraw` (`Tornado.sol:84`)
    - Nullifier marked spent before ETH payout (`Tornado.sol:96-97`); exact backing `(commitmentCount - nullifierCount) * denomination`
    - `ROOT_HISTORY_SIZE = 30` ring buffer (`MerkleTreeWithHistory.sol:33`) evicts older roots after 30 deposits
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.TornadoCash.Global

namespace Evm.Protocols.TornadoCash
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Tornado Cash (`Tornado.sol` / `ETHTornado.sol`). -/
structure TornadoCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun
  isUpgradeable         : Bool           := false -- Immutable pool (`Tornado.sol:22-24`)
  pausable              : Bool           := false -- Zero admin pause / governance override (`Tornado.sol:22-123`)
  hasReentrancyGuard    : Bool           := true  -- `nonReentrant` on `deposit`/`withdraw` (`Tornado.sol:55, 84`)
  rootHistorySize       : Nat            := ROOT_HISTORY_SIZE -- `MerkleTreeWithHistory.sol:33` (`30`)
  requiredTokenTier     : RiskTier       := .tier0Safe -- Native ETH (`ETHTornado`) or standard ERC-20 (`ERC20Tornado`)
  preservesSolvency     : ∀ (init : TornadoWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepDeposit stepWithdraw) s → GlobalInv s
  nullifierNoDoubleSpend : ∀ s (recipient relayer : Address) root nh fee refund msgVal proofValid s',
    s.nullifierUsed nh = true →
    stepWithdraw s (.withdraw recipient relayer root nh fee refund msgVal proofValid) ≠ .ok s'
  nullifierMonotonic    : ∀ s s' nh act, s.nullifierUsed nh = true →
    (compose2 (fun _ => True) stepDeposit stepWithdraw).step s act = .ok s' → s'.nullifierUsed nh = true
  frameDenomDeposit     : ∀ s a s', stepDeposit s a = .ok s' → s'.denomination = s.denomination
  frameDenomWithdraw    : ∀ s a s', stepWithdraw s a = .ok s' → s'.denomination = s.denomination

private theorem tornado_frame_denom_deposit (s : TornadoWorld) (a : DepositAction) (s' : TornadoWorld)
    (hStep : stepDeposit s a = .ok s') : s'.denomination = s.denomination := by
  cases a; simp only [stepDeposit] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; rfl

private theorem tornado_frame_denom_withdraw (s : TornadoWorld) (a : WithdrawAction) (s' : TornadoWorld)
    (hStep : stepWithdraw s a = .ok s') : s'.denomination = s.denomination := by
  cases a; simp only [stepWithdraw] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; rfl

/-- Canonical verified `TornadoCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop45`. -/
def canonicalTornadoCallSpec : TornadoCallSpec where
  preservesSolvency      := fun init hInit => (tornado_solvency_and_no_double_spend_inductive init hInit).1
  nullifierNoDoubleSpend := (tornado_solvency_and_no_double_spend_inductive (fun _ => False) (fun _ h => False.elim h)).2
  nullifierMonotonic     := tornado_nullifier_monotonic
  frameDenomDeposit      := tornado_frame_denom_deposit
  frameDenomWithdraw     := tornado_frame_denom_withdraw

/-- Hardfork & security-boundary classification (`Cancun`, immutable, non-pausable, `nonReentrant`, 30-root history). -/
theorem tornado_risk_classification :
    canonicalTornadoCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalTornadoCallSpec.hardfork ∧
    canonicalTornadoCallSpec.isUpgradeable = false ∧
    canonicalTornadoCallSpec.pausable = false ∧
    canonicalTornadoCallSpec.hasReentrancyGuard = true ∧
    canonicalTornadoCallSpec.rootHistorySize = 30 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop45`. -/
theorem tornado_cross_protocol_seam :
    ∃ (s₀ sW s₃₀ : TornadoWorld) (depositor recipient relayer : Address) (r0 nh : Nat),
      GlobalInv s₀ ∧
      isKnownRoot s₀.knownRoots r0 = true ∧
      stepWithdraw s₀ (.withdraw recipient relayer r0 nh 0 0 0 true) = .ok sW ∧
      applyDeposits s₀ depositor 1 30 = .ok s₃₀ ∧
      Reachable (compose2 (· = s₀) stepDeposit stepWithdraw) s₃₀ ∧
      s₃₀.knownRoots.length = ROOT_HISTORY_SIZE ∧
      isKnownRoot s₃₀.knownRoots r0 = false ∧
      stepWithdraw s₃₀ (.withdraw recipient relayer r0 nh 0 0 0 true) =
        .error (.Revert "Cannot find your merkle root") :=
  counterexample_tornado_root_history_eviction_seam

end Evm.Protocols.TornadoCash
