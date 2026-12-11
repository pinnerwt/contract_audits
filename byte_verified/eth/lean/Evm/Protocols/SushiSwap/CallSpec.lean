/-
  Evm/Protocols/SushiSwap/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for SushiSwap MasterChefV2
  Exports `SushiCallSpec` (pinned to `HardforkConfig.cancun`) and `sushiswap_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop105`.
  Source-verified (`MasterChefV2.sol:33-69, 191-327`):
    - Staked LP conservation (`actualLpBal ≥ lpSupply`) holds inductively for `tier0Safe` SLP tokens.
    - No `nonReentrant` lock; relies on CEI before `_rewarder.onSushiReward` (:221,244,271,296,321).
    - FoT / rebasing LP tokens short-deliver in `deposit` (:215,224), breaking `actualLpBal ≥ lpSupply`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.SushiSwap.Global

namespace Evm.Protocols.SushiSwap
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for SushiSwap (`MasterChefV2.sol`). -/
structure SushiCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  lpTokenSpec              : TokenSpec      := specWeth -- canonical standard ERC-20 SLP (`tier0Safe`)
  riskTierLp               : RiskTier       := classifyToken specWeth
  hasReentrancyLock        : Bool           := false    -- relies on CEI before `IRewarder.onSushiReward`
  rewarderCallbackBoundary : Bool           := true     -- external `_rewarder.onSushiReward` (:221,244,271,296,321)
  fotLpShortfallRisk       : Bool           := true     -- no balance-before/after check in `deposit` (:215,224)
  rebasingLpShortfallRisk  : Bool           := true     -- rebasing LP breaks `actualLpBal ≥ lpSupply` (:224,247)
  preservesStake           : ∀ s a s', GlobalInv s → stepStake s a = .ok s' → GlobalInv s'
  preservesReward          : ∀ s a s', GlobalInv s → stepReward s a = .ok s' → GlobalInv s'
  preservesSolvency        : ∀ s, Reachable sushiSystem s → GlobalInv s

def canonicalSushiCallSpec : SushiCallSpec where
  preservesStake    := stepStake_preserves_inv
  preservesReward   := stepReward_preserves_inv
  preservesSolvency := sushiswap_lp_solvency_inductive

/-- Canonical MasterChefV2 pool is pinned to `HardforkConfig.cancun`, requires `tier0Safe`
    (`isSafeErc20`) LP tokens for solvency, and flags `IRewarder` callback & FoT/rebasing LP seams. -/
theorem sushiswap_risk_classification :
    canonicalSushiCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalSushiCallSpec.hardfork ∧
    canonicalSushiCallSpec.riskTierLp = .tier0Safe ∧
    isSafeErc20 canonicalSushiCallSpec.lpTokenSpec ∧
    canonicalSushiCallSpec.hasReentrancyLock = false ∧
    canonicalSushiCallSpec.rewarderCallbackBoundary = true ∧
    canonicalSushiCallSpec.fotLpShortfallRisk = true ∧
    canonicalSushiCallSpec.rebasingLpShortfallRisk = true :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`deposit`, `MasterChefV2.sol:210-227`)**:
    Preserves `GlobalInv`, credits exact `amount` to `lpSupply` & `actualLpBal` under `isSafeErc20`,
    and leaves `accSushiPerShare`, `rewardPoolBal`, `lpToken`, and `userSushiBal` unchanged. -/
theorem sushiswap_deposit_call_spec (s s' : SushiWorld) (caller to : Address) (amount : Nat)
    (hInv : GlobalInv s) (hStep : stepStake s (.deposit caller to amount) = .ok s') :
    GlobalInv s' ∧ s'.lpSupply = s.lpSupply + amount ∧ s'.actualLpBal = s.actualLpBal + amount ∧
    s'.accSushiPerShare = s.accSushiPerShare ∧ s'.rewardPoolBal = s.rewardPoolBal ∧
    s'.lpToken = s.lpToken ∧ s'.userSushiBal = s.userSushiBal := by
  have hInv' := stepStake_preserves_inv s (.deposit caller to amount) s' hInv hStep
  unfold stepStake at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
  injection hStep with hs'; subst hs'
  have hDel := safeErc20_exact_delivery s.lpToken amount hInv.1
  exact ⟨hInv', rfl, by simp [hDel], rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`updatePool`, `MasterChefV2.sol:191-204`)**:
    Preserves `GlobalInv`, monotonically advances `accSushiPerShare` & `lastRewardBlock`,
    and leaves `lpSupply`, `actualLpBal`, `rewardPoolBal`, and `userAmount` unchanged. -/
theorem sushiswap_updatePool_call_spec (s s' : SushiWorld) (blk spb : Nat)
    (hInv : GlobalInv s) (hStep : stepReward s (.updatePool blk spb) = .ok s') :
    GlobalInv s' ∧ s'.accSushiPerShare ≥ s.accSushiPerShare ∧ s'.lastRewardBlock ≥ s.lastRewardBlock ∧
    s'.lpSupply = s.lpSupply ∧ s'.actualLpBal = s.actualLpBal ∧
    s'.rewardPoolBal = s.rewardPoolBal ∧ s'.userAmount = s.userAmount := by
  have hInv' := stepReward_preserves_inv s (.updatePool blk spb) s' hInv hStep
  unfold stepReward at hStep; dsimp only at hStep
  split at hStep
  · injection hStep with hs'; subst hs'
    exact ⟨hInv', Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  · split at hStep
    · have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs'; subst hs'
      exact ⟨hInv', Nat.le_add_right _ _, by dsimp only; omega, rfl, rfl, rfl, rfl⟩
    · injection hStep with hs'; subst hs'
      exact ⟨hInv', Nat.le_refl _, by dsimp only; omega, rfl, rfl, rfl, rfl⟩

/-- **Cross-Protocol Seam (`sushiswap_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop105`:
    Fee-on-transfer and rebasing LP token short-delivery in `deposit` breaks `actualLpBal ≥ lpSupply`. -/
abbrev sushiswap_cross_protocol_seam := counterexample_sushiswap_fot_lp_shortfall_seam

end Evm.Protocols.SushiSwap
