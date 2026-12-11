/-
  Evm/Protocols/TraderJoeLB/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Trader Joe LB V2.1
  Exports `JoeLBCallSpec` (pinned to `HardforkConfig.cancun`) and `traderjoe_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop125`.
  Source-verified (`LBPair.sol:63-73, 493-786`, `BinHelper.sol:40-279`):
    - Bin reserve + protocol-fee solvency (`actualBalX ≥ binReserveX + protocolFeeX`) holds inductively
      for `tier0Safe` token pairs, and constant-sum liquidity `P * x + y` is non-decreasing on swaps.
    - Guarded by `ReentrancyGuardUpgradeable`; `Hooks.after*` execute post-unlock (:578,632,688,757).
    - FoT / rebasing tokens break bin reserve accounting (`actualBalX < binReserveX + protocolFeeX`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.TraderJoeLB.Global

namespace Evm.Protocols.TraderJoeLB
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Hoare-triple / Assume-Guarantee specification for Trader Joe LB V2.1 (`LBPair.sol`). -/
structure JoeLBCallSpec where
  hardfork                : HardforkConfig := HardforkConfig.cancun
  tokenXSpec              : TokenSpec      := specWeth -- canonical standard ERC-20 (`tier0Safe`)
  tokenYSpec              : TokenSpec      := specWstEth
  riskTierX               : RiskTier       := classifyToken specWeth
  riskTierY               : RiskTier       := classifyToken specWstEth
  hasReentrancyLock       : Bool           := true     -- `ReentrancyGuardUpgradeable` (`LBPair.sol:33,494`)
  postUnlockHooksBoundary : Bool           := true     -- `Hooks.after*` after `_nonReentrantAfter`
  fotReserveShortfallRisk : Bool           := true     -- FoT / rebasing breaks bin reserve accounting
  preservesSwapFlash      : ∀ s a s', GlobalInv s → stepSwapFlash s a = .ok s' → GlobalInv s'
  preservesMintBurnFee    : ∀ s a s', GlobalInv s → stepMintBurnFee s a = .ok s' → GlobalInv s'
  preservesSolvency       : ∀ s, Reachable joeLBSystem s → GlobalInv s

def canonicalJoeLBCallSpec : JoeLBCallSpec where
  preservesSwapFlash   := stepSwapFlash_preserves_inv
  preservesMintBurnFee := stepMintBurnFee_preserves_inv
  preservesSolvency    := traderjoe_bin_solvency_inductive

/-- Canonical LB V2.1 pair is pinned to `HardforkConfig.cancun`, requires `tier0Safe`
    (`isSafeErc20`) tokens for solvency, and flags post-unlock hooks & FoT/rebasing seams. -/
theorem traderjoe_risk_classification :
    canonicalJoeLBCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalJoeLBCallSpec.hardfork ∧
    canonicalJoeLBCallSpec.riskTierX = .tier0Safe ∧
    canonicalJoeLBCallSpec.riskTierY = .tier0Safe ∧
    isSafeErc20 canonicalJoeLBCallSpec.tokenXSpec ∧
    isSafeErc20 canonicalJoeLBCallSpec.tokenYSpec ∧
    canonicalJoeLBCallSpec.hasReentrancyLock = true ∧
    canonicalJoeLBCallSpec.postUnlockHooksBoundary = true ∧
    canonicalJoeLBCallSpec.fotReserveShortfallRisk = true :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`swapForY`, `LBPair.sol:493-579`)**:
    Preserves `GlobalInv`, ensures `binLiquidity s' ≥ binLiquidity s`, and leaves `binPrice`,
    `binSupply`, `protocolFeeY`, `tokenX`, `tokenY`, and `userShares` unchanged. -/
theorem traderjoe_swapForY_call_spec (s s' : JoeLBWorld) (caller to : Address) (a f pf : Nat)
    (hInv : GlobalInv s) (hStep : stepSwapFlash s (.swapForY caller to a f pf) = .ok s') :
    GlobalInv s' ∧ binLiquidity s' ≥ binLiquidity s ∧
    s'.binPrice = s.binPrice ∧ s'.binSupply = s.binSupply ∧
    s'.protocolFeeY = s.protocolFeeY ∧ s'.tokenX = s.tokenX ∧
    s'.tokenY = s.tokenY ∧ s'.userShares = s.userShares := by
  have hInv' := stepSwapFlash_preserves_inv s (.swapForY caller to a f pf) s' hInv hStep
  have hLiq  := (traderjoe_swap_preserves_bin_liquidity s s').1 caller to a f pf hStep
  unfold stepSwapFlash at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  exact ⟨hInv', hLiq, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`collectProtocolFees`, `LBPair.sol:764-786`)**:
    Preserves `GlobalInv`, leaves `binReserveX`, `binReserveY`, `binPrice`, `binSupply` unchanged,
    and reduces `protocolFeeX` & `protocolFeeY` to at most `1` wei. -/
theorem traderjoe_collectProtocolFees_call_spec (s s' : JoeLBWorld) (recipient : Address)
    (hInv : GlobalInv s) (hStep : stepMintBurnFee s (.collectProtocolFees recipient) = .ok s') :
    GlobalInv s' ∧ s'.binReserveX = s.binReserveX ∧ s'.binReserveY = s.binReserveY ∧
    s'.binPrice = s.binPrice ∧ s'.binSupply = s.binSupply ∧
    s'.protocolFeeX ≤ 1 ∧ s'.protocolFeeY ≤ 1 := by
  have hInv' := stepMintBurnFee_preserves_inv s (.collectProtocolFees recipient) s' hInv hStep
  unfold stepMintBurnFee at hStep; dsimp only at hStep
  split at hStep
  · rename_i hZero; injection hStep with hs'; subst hs'; simp only [Bool.and_eq_true, beq_iff_eq, feeOne] at hZero
    rcases hZero with ⟨hx, hy⟩; exact ⟨hInv', rfl, rfl, rfl, rfl, by split at hx <;> omega, by split at hy <;> omega⟩
  · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hInv', rfl, rfl, rfl, rfl, by dsimp only; unfold feeOne; split <;> omega, by dsimp only; unfold feeOne; split <;> omega⟩

/-- **Cross-Protocol Seam (`traderjoe_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop125`. -/
abbrev traderjoe_cross_protocol_seam := counterexample_traderjoe_fot_shortfall_seam

end Evm.Protocols.TraderJoeLB
