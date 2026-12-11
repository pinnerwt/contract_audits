/-
  Evm/Protocols/Railgun/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Railgun
  Exports `RailgunCallSpec` (pinned to `HardforkConfig.cancun`) and `railgun_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop65` (`RailgunSmartWallet.sol:16-209`, `RailgunLogic.sol:27-539`,
  `Commitments.sol:20-259`, `TokenBlocklist.sol:19-71`): proxy-upgradeable, CEI nullifier-first
  (no `ReentrancyGuard`), `shieldFee`/`unshieldFee ≤ 5000` bps, solvency requires `isSafeErc20`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.Railgun.Global

namespace Evm.Protocols.Railgun
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Railgun (`RailgunSmartWallet.sol`). -/
structure RailgunCallSpec where
  hardfork               : HardforkConfig := HardforkConfig.cancun
  isUpgradeable          : Bool           := true        -- `Initializable` / `OwnableUpgradeable` (`RailgunLogic.sol:27`)
  pausable               : Bool           := false       -- Only `TokenBlocklist` blocks shields; unshields stay open (`TokenBlocklist.sol:12-15`)
  hasReentrancyGuard     : Bool           := false       -- Relies on CEI nullifier-first ordering (`RailgunLogic.sol:316-318`)
  maxFeeBps              : Nat            := MAX_FEE_BPS -- `BASIS_POINTS / 2 = 5000` (`RailgunLogic.sol:143-144`)
  requiredTokenTier      : RiskTier       := .tier0Safe  -- Solvency requires `isSafeErc20` (exact delivery, non-rebasing)
  preservesSolvency      : ∀ (init : RailgunWorld → Prop), (∀ s, init s → GlobalInv s) →
    ∀ s, Reachable (compose2 init stepShield stepTransactUnshield) s → GlobalInv s
  nullifierNoDoubleSpend : ∀ s (recipient : Address) root nf unshieldAmt newRoot proofValid s',
    s.nullifierUsed nf = true →
    stepTransactUnshield s (.transact recipient root nf unshieldAmt newRoot proofValid) ≠ .ok s'
  nullifierMonotonic     : ∀ s s' nf act, s.nullifierUsed nf = true →
    (compose2 (fun _ => True) stepShield stepTransactUnshield).step s act = .ok s' → s'.nullifierUsed nf = true
  frameFeeBpsShield      : ∀ s a s', stepShield s a = .ok s' →
    s'.shieldFeeBps = s.shieldFeeBps ∧ s'.unshieldFeeBps = s.unshieldFeeBps
  frameFeeBpsTransact    : ∀ s a s', stepTransactUnshield s a = .ok s' →
    s'.shieldFeeBps = s.shieldFeeBps ∧ s'.unshieldFeeBps = s.unshieldFeeBps

private theorem railgun_frame_fee_shield (s : RailgunWorld) (a : ShieldAction) (s' : RailgunWorld)
    (hStep : stepShield s a = .ok s') :
    s'.shieldFeeBps = s.shieldFeeBps ∧ s'.unshieldFeeBps = s.unshieldFeeBps := by
  cases a; simp only [stepShield] at hStep
  repeat (split at hStep; · contradiction)
  injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩

private theorem railgun_frame_fee_transact (s : RailgunWorld) (a : TransactAction) (s' : RailgunWorld)
    (hStep : stepTransactUnshield s a = .ok s') :
    s'.shieldFeeBps = s.shieldFeeBps ∧ s'.unshieldFeeBps = s.unshieldFeeBps := by
  cases a; simp only [stepTransactUnshield] at hStep
  split at hStep; · contradiction
  split at hStep; · contradiction
  split at hStep; · contradiction
  split at hStep
  · injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩
  · repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨rfl, rfl⟩

/-- Canonical verified `RailgunCallSpec` instance for `Evm.Ecosystem.CrossProtocolTop65`. -/
def canonicalRailgunCallSpec : RailgunCallSpec where
  preservesSolvency      := fun init hInit => (railgun_solvency_and_no_double_spend_inductive init hInit).1
  nullifierNoDoubleSpend := (railgun_solvency_and_no_double_spend_inductive (fun _ => False) (fun _ h => False.elim h)).2
  nullifierMonotonic     := railgun_nullifier_monotonic
  frameFeeBpsShield      := railgun_frame_fee_shield
  frameFeeBpsTransact    := railgun_frame_fee_transact

/-- Hardfork & security-boundary classification (`Cancun`, upgradeable, CEI no `ReentrancyGuard`, 50% fee cap). -/
theorem railgun_risk_classification :
    canonicalRailgunCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalRailgunCallSpec.hardfork ∧
    canonicalRailgunCallSpec.isUpgradeable = true ∧
    canonicalRailgunCallSpec.pausable = false ∧
    canonicalRailgunCallSpec.hasReentrancyGuard = false ∧
    canonicalRailgunCallSpec.maxFeeBps = 5000 ∧
    canonicalRailgunCallSpec.requiredTokenTier = .tier0Safe :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-protocol seam boundary exported for `Evm.Ecosystem.CrossProtocolTop65`. -/
theorem railgun_cross_protocol_seam :
    ∃ (s₀ s1 s2 : RailgunWorld) (alice bob : Address) (r1 r2 nf1 : Nat),
      ¬ isSafeErc20 s₀.token ∧
      s₀.poolBal ≥ s₀.shieldedLiabilities ∧
      stepShield s₀ (.shield alice 200 r1) = .ok s1 ∧
      s1.poolBal < s1.shieldedLiabilities ∧
      stepTransactUnshield s1 (.transact bob r1 nf1 s1.shieldedLiabilities r2 true) =
        .error .InsufficientBalance ∧
      stepTransactUnshield s1 (.transact bob r1 nf1 s1.poolBal r2 true) = .ok s2 ∧
      Reachable (compose2 (· = s₀) stepShield stepTransactUnshield) s2 ∧
      s2.userBal bob < feeBase s1.poolBal s1.unshieldFeeBps ∧
      s2.treasuryFees - s1.treasuryFees < feeAmount s1.poolBal s1.unshieldFeeBps ∧
      s2.poolBal < s2.shieldedLiabilities :=
  counterexample_railgun_rebasing_shortfall_seam

end Evm.Protocols.Railgun
