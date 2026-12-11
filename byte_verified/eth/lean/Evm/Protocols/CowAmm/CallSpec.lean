/-
  Evm/Protocols/CowAmm/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for CoW AMM
  Exports `CowAmmCallSpec` (pinned to `HardforkConfig.cancun` for EIP-1153 `tstore`/`tload` on
  `COMMITMENT_SLOT` in `src/ConstantProduct.sol:68, 214, 375`), `cow_amm_callspec_risk_profile`,
  and `cow_amm_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`.
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CowAmm.Global

namespace Evm.Protocols.CowAmm
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee spec for CoW AMM (`ConstantProduct.sol` + `ConstantProductFactory.sol`). -/
structure CowAmmCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun -- EIP-1153 `tstore`/`tload` (`ConstantProduct.sol:214, 375`)
  token0Spec            : TokenSpec      := specWeth
  token1Spec            : TokenSpec      := specWstEth
  riskTier0             : RiskTier       := classifyToken specWeth
  riskTier1             : RiskTier       := classifyToken specWstEth
  transientCommitment   : Bool           := true  -- EIP-1153 commitment (`ConstantProduct.sol:209-216`)
  settlerOnlyCommit     : Bool           := true  -- `msg.sender != address(solutionSettler)` reverts (`ConstantProduct.sol:210-212`)
  fotRebasingKBreakRisk : Bool           := true  -- `verify` checks nominal `buyAmount`, not delta (`ConstantProduct.sol:364-366`)
  preservesSettlement   : ∀ s a s', GlobalInv s → stepSettlement s a = .ok s' → GlobalInv s'
  preservesFactory      : ∀ s a s', GlobalInv s → stepFactory s a = .ok s' → GlobalInv s'
  preservesGlobal       : ∀ s, Reachable cowAmmSystem s → GlobalInv s

def canonicalCowAmmCallSpec : CowAmmCallSpec where
  preservesSettlement := stepSettlement_preserves_inv
  preservesFactory    := stepFactory_preserves_inv
  preservesGlobal     := cow_amm_k_monotonicity_inductive.1

/-- Canonical CoW AMM risk profile: `HardforkConfig.cancun` (`enableTransientStore = true`),
    `tier0Safe` WETH/wstETH pair, EIP-1153 transient commitment, and FoT/rebasing seam flag. -/
theorem cow_amm_callspec_risk_profile :
    canonicalCowAmmCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalCowAmmCallSpec.hardfork.enableTransientStore = true ∧
    HardforkConfig.isCanonical canonicalCowAmmCallSpec.hardfork ∧
    canonicalCowAmmCallSpec.riskTier0 = .tier0Safe ∧
    canonicalCowAmmCallSpec.riskTier1 = .tier0Safe ∧
    isSafeErc20 canonicalCowAmmCallSpec.token0Spec ∧
    isSafeErc20 canonicalCowAmmCallSpec.token1Spec ∧
    canonicalCowAmmCallSpec.transientCommitment = true ∧
    canonicalCowAmmCallSpec.settlerOnlyCommit = true ∧
    canonicalCowAmmCallSpec.fotRebasingKBreakRisk = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`settleOrder`)**: preserves `GlobalInv`, guarantees `k' ≥ k`,
    clears `committedOrderHash = 0`, conserves pool + solver balances, and preserves `settler`/`owner`/`minK`. -/
theorem cow_amm_settle_call_spec (s s' : CowAmmWorld)
    (caller solver : Address) (sell0 : Bool) (sa ba oh ph vt nt fa : Nat) (hInv : GlobalInv s)
    (hStep : stepSettlement s (.settleOrder caller solver sell0 sa ba oh ph vt nt fa) = .ok s') :
    GlobalInv s' ∧ s'.poolReserve0 * s'.poolReserve1 ≥ s.poolReserve0 * s.poolReserve1 ∧
    s'.committedOrderHash = 0 ∧
    s'.poolReserve0 + s'.userBal0 solver = s.poolReserve0 + s.userBal0 solver ∧
    s'.poolReserve1 + s'.userBal1 solver = s.poolReserve1 + s.userBal1 solver ∧
    s'.settler = s.settler ∧ s'.owner = s.owner ∧ s'.minK = s.minK := by
  have hInv' := stepSettlement_preserves_inv s _ s' hInv hStep
  have ⟨hK, hC, hB0, hB1⟩ :=
    cow_amm_settle_k_monotonic_and_conservation s s' caller solver sell0 sa ba oh ph vt nt fa hInv.1 hInv.2.1 hStep
  unfold stepSettlement at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  cases sell0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hStep
  all_goals
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hInv', hK, hC, hB0, hB1, rfl, rfl, rfl⟩

/-- **Access-Control & Transient Commitment Boundary (`ConstantProduct.sol:210-212`, `ConstantProductFactory.sol:55-57`)**. -/
theorem cow_amm_commitment_and_owner_boundary (s : CowAmmWorld) :
    (∀ c h, c ≠ s.settler → stepSettlement s (.commit c h) = .error (.Revert "CommitOutsideOfSettlement")) ∧
    (∀ c a0 a1, c ≠ s.owner → stepFactory s (.withdraw c a0 a1) = .error (.Revert "OnlyOwnerCanCall")) ∧
    (∀ c, c ≠ s.owner → stepFactory s (.disableTrading c) = .error (.Revert "OnlyOwnerCanCall")) :=
  ⟨fun _ _ h => by simp [stepSettlement, h], fun _ _ _ h => by simp [stepFactory, h], fun _ h => by simp [stepFactory, h]⟩

/-- **Cross-Protocol Seam (`cow_amm_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop145`. -/
theorem cow_amm_cross_protocol_seam :
    (∃ s0 s1 : CowAmmWorld, s0.poolReserve0 = 100 ∧ s0.poolReserve1 = 100 ∧ s0.token1.flags.feeBps = 100 ∧
      stepSettlement s0 (.settleOrder (addr 1) (addr 2) true 50 100 42 7 100 0 0) = .ok s1 ∧
      s1.poolReserve0 * s1.poolReserve1 < s0.poolReserve0 * s0.poolReserve1) ∧
    (∃ r0 r1 : CowAmmWorld, r0.poolReserve0 = 100 ∧ r0.poolReserve1 = 100 ∧ r0.token1 = specStEth ∧
      stepSettlement r0 (.settleOrder (addr 1) (addr 2) true 50 100 42 7 100 0 0) = .ok r1 ∧
      r1.poolReserve0 * r1.poolReserve1 < r0.poolReserve0 * r0.poolReserve1) :=
  counterexample_cow_amm_fot_and_rebasing_k_break

end Evm.Protocols.CowAmm
