/-
  Evm/Protocols/CurveTricryptoNg/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Curve Tricrypto-NG
  Exports `CurveTricryptoNgCallSpec` (`HardforkConfig.cancun`), `curve_tricrypto_ng_callspec_risk_profile`,
  and `curve_tricrypto_ng_cross_protocol_seam` for `Evm.Ecosystem.CrossProtocolTop145`.
  Source-verified (`CurveTricryptoOptimizedWETH.vy:1-3,141-220,344-402,407-791,860-1242,1700-1766`,
  `CurveCryptoMathOptimized3.vy:19-58,337-621`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.CurveTricryptoNg.Global

namespace Evm.Protocols.CurveTricryptoNg
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Curve Tricrypto-NG (`CurveTricryptoOptimizedWETH.vy`). -/
structure CurveTricryptoNgCallSpec where
  hardfork                 : HardforkConfig := HardforkConfig.cancun
  coin0Spec                : TokenSpec      := specWeth
  coin1Spec                : TokenSpec      := specWstEth
  coin2Spec                : TokenSpec      := specSsv
  riskTier0                : RiskTier       := classifyToken specWeth
  riskTier1                : RiskTier       := classifyToken specWstEth
  riskTier2                : RiskTier       := classifyToken specSsv
  nonreentrantOracleViews  : Bool           := true -- `lp_price` (`:1702`), `get_virtual_price` (`:1720`), `price_oracle` (`:1733`)
  unprotectedStorageRoRisk : Bool           := true -- `D()` (`:170`) & `totalSupply()` (`:219`) stale during ETH callback (`:770-774`)
  fotBalanceTrackingRisk   : Bool           := true -- `_transfer_in` (`:351-353`) has no `balanceOf` delta check
  preservesSwap            : ∀ s a s', GlobalInv s → stepSwap s a = .ok s' → GlobalInv s'
  preservesLiquidity       : ∀ s a s', GlobalInv s → stepLiquidity s a = .ok s' → GlobalInv s'
  preservesSolvency        : ∀ s, Reachable tricryptoSystem s → GlobalInv s

def canonicalCurveTricryptoNgCallSpec : CurveTricryptoNgCallSpec where
  preservesSwap      := stepSwap_preserves_inv
  preservesLiquidity := stepLiquidity_preserves_inv
  preservesSolvency  := tricrypto_solvency_inductive

/-- Canonical 3-coin pool risk profile (`HardforkConfig.cancun`, `tier0Safe` coins, guarded views, & seam flags). -/
theorem curve_tricrypto_ng_callspec_risk_profile :
    canonicalCurveTricryptoNgCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalCurveTricryptoNgCallSpec.hardfork ∧
    canonicalCurveTricryptoNgCallSpec.riskTier0 = .tier0Safe ∧
    canonicalCurveTricryptoNgCallSpec.riskTier1 = .tier0Safe ∧
    canonicalCurveTricryptoNgCallSpec.riskTier2 = .tier0Safe ∧
    isSafeErc20 canonicalCurveTricryptoNgCallSpec.coin0Spec ∧
    isSafeErc20 canonicalCurveTricryptoNgCallSpec.coin1Spec ∧
    isSafeErc20 canonicalCurveTricryptoNgCallSpec.coin2Spec ∧
    canonicalCurveTricryptoNgCallSpec.nonreentrantOracleViews = true ∧
    canonicalCurveTricryptoNgCallSpec.unprotectedStorageRoRisk = true ∧
    canonicalCurveTricryptoNgCallSpec.fotBalanceTrackingRisk = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`exchange`)**: preserves `GlobalInv`, monotonically preserves
    `virtual_price` (`tweak_price :1079`), and leaves coins, LP supply/shares, `price_scale`, and lock unchanged. -/
theorem tricrypto_exchange_call_spec (s s' : TricryptoWorld) (r : Address)
    (i j dx dy minDy newD newVp : Nat) (useCb : Bool)
    (hInv : GlobalInv s) (hStep : stepSwap s (.exchange r i j dx dy minDy newD newVp useCb) = .ok s') :
    GlobalInv s' ∧ s'.virtualPrice ≥ s.virtualPrice ∧
    s'.coin0 = s.coin0 ∧ s'.coin1 = s.coin1 ∧ s'.coin2 = s.coin2 ∧
    s'.totalSupply = s.totalSupply ∧ s'.userShares = s.userShares ∧
    s'.priceScale1 = s.priceScale1 ∧ s'.priceScale2 = s.priceScale2 ∧ s'.locked = s.locked := by
  have hInv' := stepSwap_preserves_inv s _ s' hInv hStep; unfold stepSwap at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hVp, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  exact ⟨hInv', Nat.le_of_not_lt hVp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Reentrancy & Read-Only Reentrancy Boundary (`@nonreentrant("lock")`, `:409..785,1702,1720,1733`)**:
    While `locked = true`, all mutators AND `get_virtual_price`, `lp_price`, `price_oracle` revert. -/
theorem tricrypto_reentrancy_boundary (s : TricryptoWorld) (hLocked : s.locked = true) :
    (∀ act, stepSwap s act = .error (.Revert "ReentrancyGuard")) ∧
    viewGetVirtualPrice s = .error (.Revert "ReentrancyGuard") ∧
    viewLpPrice s = .error (.Revert "ReentrancyGuard") ∧
    (∀ k, viewPriceOracle s k = .error (.Revert "ReentrancyGuard")) :=
  ⟨fun act => by cases act <;> simp [stepSwap, hLocked],
   by simp [viewGetVirtualPrice, hLocked], by simp [viewLpPrice, hLocked],
   fun _ => by simp [viewPriceOracle, hLocked]⟩

/-- **Cross-Protocol Seam (`curve_tricrypto_ng_cross_protocol_seam`)** for `Evm.Ecosystem.CrossProtocolTop145`. -/
theorem curve_tricrypto_ng_cross_protocol_seam :
    (∃ s0 sMid : TricryptoWorld, initTricrypto s0 ∧ sMid = removeOneCoinMidCallback s0 (addr 1) (addr 1) 2700 0 900 ∧
      sMid.locked = true ∧ viewGetVirtualPrice sMid = .error (.Revert "ReentrancyGuard") ∧
      viewLpPrice sMid = .error (.Revert "ReentrancyGuard") ∧ unsafeRawDPerShare s0 = PRECISION ∧ unsafeRawDPerShare sMid = 10 * PRECISION) ∧
    (∃ f0 f1 : TricryptoWorld, classifyToken f0.coin0 = .tier1FeeOnTransfer ∧
      stepLiquidity f0 (.addLiquidity (addr 1) 1000 1000 1000 1 3000 3000) = .ok f1 ∧ f1.actual0 < f1.bal0 ∧
      stepLiquidity f1 (.removeLiquidity (addr 1) (addr 1) 3000 0 0 0) = .error (.Revert "SafeERC20FailedOperation")) :=
  counterexample_tricrypto_ro_reentrancy_and_fot_seam

end Evm.Protocols.CurveTricryptoNg
