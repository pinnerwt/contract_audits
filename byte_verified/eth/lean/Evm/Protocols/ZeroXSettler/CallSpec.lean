/-
  Evm/Protocols/ZeroXSettler/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for 0x Settler
  Exports `ZeroXCallSpec` (pinned to `HardforkConfig.cancun` for EIP-1153 `tload`/`tstore` in
  `TransientStorage.sol:7-17`) and `zerox_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop125`.
  Source-verified (`Settler.sol:36-191`, `SettlerBase.sol:87-134`, `AllowanceHolder.sol:14-25`,
  `AllowanceHolderBase.sol:18-111`, `TransientStorage.sol:6-17`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.ZeroXSettler.Global

namespace Evm.Protocols.ZeroXSettler
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for 0x Protocol (`Settler.sol` + `AllowanceHolder.sol`). -/
structure ZeroXCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun -- EIP-1153 `tload`/`tstore` (`TransientStorage.sol:9,15`)
  tokenSpec             : TokenSpec      := specWeth
  riskTier              : RiskTier       := classifyToken specWeth
  transientAllowance    : Bool           := true  -- EIP-1153 ephemeral allowance cleared on exit (`AllowanceHolder.sol:21-23`)
  confusedDeputyGuard   : Bool           := true  -- `_rejectIfERC20` blocks ERC-20 `target` (`AllowanceHolderBase.sol:18-35,72`)
  zeroSlippageMevRisk   : Bool           := true  -- `_mandatorySlippageCheck() = false` (`SettlerBase.sol:87-89,113-121`)
  preservesExec         : ∀ s a s', GlobalInv s → stepExec s a = .ok s' → GlobalInv s'
  preservesSlippage     : ∀ s a s', GlobalInv s → stepSlippage s a = .ok s' → GlobalInv s'
  preservesGlobal       : ∀ s, Reachable zeroxSystem s → GlobalInv s

def canonicalZeroXCallSpec : ZeroXCallSpec where
  preservesExec     := stepExec_preserves_inv
  preservesSlippage := stepSlippage_preserves_inv
  preservesGlobal   := zerox_transient_and_slippage_inductive.1

/-- Canonical 0x Settler spec: `HardforkConfig.cancun` (`enableTransientStore = true`), `tier0Safe` WETH,
    EIP-1153 transient allowance, confused-deputy guard, and zero-slippage MEV flag. -/
theorem zerox_risk_classification :
    canonicalZeroXCallSpec.hardfork = HardforkConfig.cancun ∧
    canonicalZeroXCallSpec.hardfork.enableTransientStore = true ∧
    HardforkConfig.isCanonical canonicalZeroXCallSpec.hardfork ∧
    canonicalZeroXCallSpec.riskTier = .tier0Safe ∧
    isSafeErc20 canonicalZeroXCallSpec.tokenSpec ∧
    canonicalZeroXCallSpec.transientAllowance = true ∧
    canonicalZeroXCallSpec.confusedDeputyGuard = true ∧
    canonicalZeroXCallSpec.zeroSlippageMevRisk = true :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`execSwap`)**: preserves `GlobalInv`, clears EIP-1153
    `transientAllowed = false` & `transientAllowance = 0`, delivers `≥ minBuyAmount` to `recipient`,
    and leaves `minBuyAmount` and `token` unchanged. -/
theorem zerox_exec_call_spec (s s' : ZeroXWorld) (sender recipient : Address)
    (sellAmt allowAmt buyOut : Nat) (isErc20 : Bool)
    (hInv : GlobalInv s)
    (hStep : stepExec s (.execSwap sender recipient sellAmt allowAmt buyOut isErc20) = .ok s') :
    GlobalInv s' ∧ s'.transientAllowed = false ∧ s'.transientAllowance = 0 ∧
    s'.lastOutAmount ≥ s.minBuyAmount ∧ s'.userBuyBal recipient ≥ s.userBuyBal recipient + s.minBuyAmount ∧
    s'.minBuyAmount = s.minBuyAmount ∧ s'.token = s.token := by
  have hInv' := stepExec_preserves_inv s (.execSwap sender recipient sellAmt allowAmt buyOut isErc20) s' hInv hStep
  have ⟨hTA, hTV, hOut, hDeliv⟩ :=
    zerox_exec_slippage_and_cleanup s s' sender recipient sellAmt allowAmt buyOut isErc20 hInv.2.2.1 hStep
  unfold stepExec at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  exact ⟨hInv', hTA, hTV, hOut, hDeliv, rfl, rfl⟩

/-- **Reentrancy & Confused-Deputy Boundary (`AllowanceHolderBase.sol:18-35, 72, 106`)**:
    ERC-20 targets revert with `ConfusedDeputy`; nested `execSwap` reverts with `ReentrantExec`;
    non-zero `transferFromDirect` with `transientAllowance = 0` reverts with `ArithmeticUnderflow`. -/
theorem zerox_transient_boundary (s : ZeroXWorld) :
    (∀ u r a al b, stepExec s (.execSwap u r a al b true) = .error (.Revert "ConfusedDeputy")) ∧
    (s.transientAllowed = true →
      ∀ u r a al b, stepExec s (.execSwap u r a al b false) = .error (.Revert "ReentrantExec")) ∧
    (s.transientAllowance = 0 →
      ∀ o r amt, amt > 0 → stepExec s (.transferFromDirect o r amt) = .error (.Revert "ArithmeticUnderflow")) :=
  ⟨fun _ _ _ _ _ => rfl, fun hTA _ _ _ _ _ => by simp [stepExec, hTA],
   fun hTV _ _ amt hPos => by simp [stepExec, hTV, hPos]⟩

/-- **Cross-Protocol Seam (`zerox_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop125`. -/
theorem zerox_cross_protocol_seam :
    (∃ s0 s1 : ZeroXWorld,
      initZeroX s0 ∧ s0.minBuyAmount = 0 ∧
      s0.userSellBal (addr 1) = 1000 ∧ s0.userBuyBal (addr 1) = 0 ∧
      stepExec s0 (.execSwap (addr 1) (addr 1) 1000 1000 1 false) = .ok s1 ∧
      s1.userSellBal (addr 1) = 0 ∧ s1.userBuyBal (addr 1) = 1 ∧ s1.transientAllowed = false) ∧
    (∃ p0 : ZeroXWorld,
      initZeroX p0 ∧ p0.minBuyAmount = 950 ∧ p0.userSellBal (addr 1) = 1000 ∧
      stepExec p0 (.execSwap (addr 1) (addr 1) 1000 1000 1 false) = .error (.Revert "TooMuchSlippage")) :=
  counterexample_zerox_zero_slippage_mev_seam

end Evm.Protocols.ZeroXSettler
