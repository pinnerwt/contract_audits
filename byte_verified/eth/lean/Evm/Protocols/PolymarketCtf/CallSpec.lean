/-
  Evm/Protocols/PolymarketCtf/CallSpec.lean — Caller-Facing Assume-Guarantee Spec for Polymarket CTF Exchange (#126)
  Exports `PolymarketCtfCallSpec`, `polymarket_ctf_callspec_risk_profile`, and `polymarket_ctf_cross_protocol_seam`
  for `Evm.Ecosystem.CrossProtocolTop145`.
  Source-verified (`CTFExchange.sol:22-114`, `Trading.sol:19-376`, `CalculatorHelper.sol:6-85`,
  `Fees.sol:6-14`, `AssetOperations.sol:15-56`, `NonceManager.sol:6-20`, `Auth.sol:8-83`, `Pausable.sol:6-23`).
-/
import Evm.Hardforks
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Protocols.PolymarketCtf.Global

namespace Evm.Protocols.PolymarketCtf
open Evm Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Caller-facing Assume-Guarantee specification for Polymarket CTF Exchange (`CTFExchange.sol`). -/
structure PolymarketCtfCallSpec where
  hardfork              : HardforkConfig := HardforkConfig.cancun -- Cancun EVM (`CTFExchange.sol:2`)
  collateralSpec        : TokenSpec      := specUsdc              -- USDC collateral (`Assets.sol`)
  riskTier              : RiskTier       := classifyToken specUsdc
  reentrancyGuard       : Bool           := true  -- `nonReentrant` on `fillOrder`/`matchOrders` (`CTFExchange.sol:61-87`)
  operatorGatedMatching : Bool           := true  -- `onlyOperator` on all fill/match entrypoints (`Auth.sol:20-23`)
  adminPausableTrading  : Bool           := true  -- `onlyAdmin` `pauseTrading()` halts matching (`Pausable.sol:9-17`)
  permissionlessCancel  : Bool           := true  -- `cancelOrder`/`incrementNonce` bypass pause (`Trading.sol:37`)
  maxFeeRateBps         : Nat            := MAX_FEE_RATE_BIPS     -- 1000 bps (10%) cap (`Fees.sol:8`)
  preservesTrade        : ∀ s a s', GlobalInv s → stepTrade s a = .ok s' → GlobalInv s'
  preservesControl      : ∀ s a s', GlobalInv s → stepControl s a = .ok s' → GlobalInv s'
  preservesGlobal       : ∀ s, Reachable polymarketSystem s → GlobalInv s

def canonicalPolymarketCtfCallSpec : PolymarketCtfCallSpec where
  preservesTrade   := stepTrade_preserves_inv
  preservesControl := stepControl_preserves_inv
  preservesGlobal  := polymarket_ctf_conservation_and_no_overfill_inductive

/-- Canonical Polymarket CTF Exchange risk profile: `HardforkConfig.cancun`, `tier4UpgradeableAdmin` USDC collateral,
    `nonReentrant`, operator-gated matching, admin pause, and permissionless cancel. -/
theorem polymarket_ctf_callspec_risk_profile :
    canonicalPolymarketCtfCallSpec.hardfork = HardforkConfig.cancun ∧
    HardforkConfig.isCanonical canonicalPolymarketCtfCallSpec.hardfork ∧
    canonicalPolymarketCtfCallSpec.riskTier = .tier4UpgradeableAdmin ∧
    canonicalPolymarketCtfCallSpec.collateralSpec.flags.hasBlacklist = true ∧
    canonicalPolymarketCtfCallSpec.reentrancyGuard = true ∧
    canonicalPolymarketCtfCallSpec.operatorGatedMatching = true ∧
    canonicalPolymarketCtfCallSpec.adminPausableTrading = true ∧
    canonicalPolymarketCtfCallSpec.permissionlessCancel = true ∧
    canonicalPolymarketCtfCallSpec.maxFeeRateBps = 1000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Postcondition + Frame Condition (`matchMint`)**: preserves `GlobalInv`, locks `mintAmt` collateral into `ctfVault`,
    mints `mintAmt` YES + `mintAmt` NO, and leaves `initialBacking`, `admins`, `operators`, `paused` unchanged. -/
theorem polymarket_ctf_mint_call_spec (s s' : PolymarketWorld) (caller taker maker : Address)
    (tId mId tNonce mNonce tMaking mMaking mintAmt tFee mFee : Nat) (hInv : GlobalInv s)
    (hStep : stepTrade s (.matchMint caller taker maker tId mId tNonce mNonce tMaking mMaking mintAmt tFee mFee) = .ok s') :
    GlobalInv s' ∧ s'.ctfVault = s.ctfVault + mintAmt ∧ s'.totalYesSupply = s.totalYesSupply + mintAmt ∧
    s'.totalNoSupply = s.totalNoSupply + mintAmt ∧ s'.initialBacking = s.initialBacking ∧
    s'.admins = s.admins ∧ s'.operators = s.operators ∧ s'.paused = s.paused := by
  have hInv' := stepTrade_preserves_inv s _ s' hInv hStep
  unfold stepTrade at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  exact ⟨hInv', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Operator & Pause Security Boundary (`Auth.sol:15-23`, `Pausable.sol:9-12`)**. -/
theorem polymarket_ctf_access_and_pause_boundary (s : PolymarketWorld) :
    (∀ c t m ti mi tn mn tm mm a tf mf, s.operators c = false →
      stepTrade s (.matchMint c t m ti mi tn mn tm mm a tf mf) = .error (.Revert "NotOperator")) ∧
    (∀ c t m ti mi tn mn tm mm a tf mf, s.operators c = true → s.paused = true →
      stepTrade s (.matchMint c t m ti mi tn mn tm mm a tf mf) = .error (.Revert "Paused")) ∧
    (∀ c, s.admins c = false → stepControl s (.pauseTrading c) = .error (.Revert "NotAdmin")) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ hOp => by simp [stepTrade, hOp],
   fun _ _ _ _ _ _ _ _ _ _ _ _ hOp hP => by simp [stepTrade, hOp, hP],
   fun _ hAdm => by simp [stepControl, hAdm]⟩

/-- **Cross-Protocol Seam (`polymarket_ctf_cross_protocol_seam`)** exported for `Evm.Ecosystem.CrossProtocolTop145`. -/
theorem polymarket_ctf_cross_protocol_seam :
    (∃ s0 s1 s2 : PolymarketWorld,
      initPolymarket s0 ∧
      stepTrade s0 (.matchMint (addr 9) (addr 3) (addr 4) 1 2 0 0 600 500 1000 0 0) = .error (.Revert "NotOperator") ∧
      stepControl s0 (.pauseTrading (addr 1)) = .ok s1 ∧
      stepTrade s1 (.matchMint (addr 2) (addr 3) (addr 4) 1 2 0 0 600 500 1000 0 0) = .error (.Revert "Paused") ∧
      stepControl s1 (.cancelOrder (addr 3) 1) = .ok s2 ∧ s2.orderCancelled 1 = true) ∧
    calcFee 100 99 (5 * 10 ^ 17) (10 ^ 18) .buy = 0 :=
  counterexample_polymarket_operator_pause_and_fee_dust_seam

end Evm.Protocols.PolymarketCtf
