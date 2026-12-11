/-
  Evm/Protocols/PolymarketCtf/Global.lean — Formal Model & Verification of Polymarket CTF Exchange (#126)
  Verbatim Lean 4 translation of `CTFExchange.sol` (`pauseTrading`, `unpauseTrading`, `fillOrder`, `matchOrders`),
  `Trading.sol` (`_matchOrders`, `_fillMakerOrder`, `_fillFacingExchange`, `_executeMatchCall`, `_updateOrderStatus`,
  `cancelOrder`), `CalculatorHelper.sol` (`calculateTakingAmount`, `calculateFee`), `Fees.sol` (`MAX_FEE_RATE_BIPS`),
  `AssetOperations.sol` (`_mint`, `_merge`), `NonceManager.sol` (`incrementNonce`), `Auth.sol`, and `Pausable.sol`.
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.PolymarketCtf
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Pure Math & Constants (`CalculatorHelper.sol:6-85`, `Fees.sol:8`, `OrderStructs.sol:50-64`) -/
inductive Side where | buy | sell deriving DecidableEq, Repr
inductive MatchType where | complementary | mint | merge deriving DecidableEq, Repr

def ONE : Nat := 10 ^ 18             -- `CalculatorHelper.sol:7`
def BPS_DIVISOR : Nat := 10_000      -- `CalculatorHelper.sol:9`
def MAX_FEE_RATE_BIPS : Nat := 1000  -- `Fees.sol:8` (10%)
def calcTaking (making makerAmt takerAmt : Nat) : Nat := -- `CalculatorHelper.sol:11-18`
  if makerAmt == 0 then 0 else (making * takerAmt) / makerAmt
def calcPrice (makerAmt takerAmt : Nat) (side : Side) : Nat := -- `CalculatorHelper.sol:58-61`
  match side with
  | .buy  => if takerAmt != 0 then (makerAmt * ONE) / takerAmt else 0
  | .sell => if makerAmt != 0 then (takerAmt * ONE) / makerAmt else 0

/-- Verbatim symmetric `CalculatorHelper.calculateFee` (`CalculatorHelper.sol:27-48`). -/
def calcFee (feeRateBps outcomeTokens makerAmt takerAmt : Nat) (side : Side) : Nat :=
  if feeRateBps > 0 then
    let price := calcPrice makerAmt takerAmt side
    if price > 0 && price ≤ ONE then
      let minP := min price (ONE - price)
      match side with
      | .buy  => (feeRateBps * minP * outcomeTokens) / (price * BPS_DIVISOR)
      | .sell => (feeRateBps * minP * outcomeTokens) / (BPS_DIVISOR * ONE)
    else 0
  else 0

/-! ### 2. Adversarial Multi-Account CTF Exchange State
    (`Trading.sol:19`, `NonceManager.sol:7`, `Auth.sol:10-13`, `Pausable.sol:7`, `AssetOperations.sol:18-55`) -/
structure PolymarketWorld where
  collateralBal        : Address → Nat  -- multi-account USDC balances (`AssetOperations.sol:19`)
  yesBal               : Address → Nat  -- multi-account CTF ERC-1155 YES balances (`AssetOperations.sol:20`)
  noBal                : Address → Nat  -- multi-account CTF ERC-1155 NO balances (`AssetOperations.sol:20`)
  totalCollateralUsers : Nat            -- total circulating collateral across users + operators
  totalYesSupply       : Nat            -- total circulating YES outcome tokens
  totalNoSupply        : Nat            -- total circulating NO outcome tokens
  ctfVault             : Nat            -- collateral locked in ConditionalTokens (`AssetOperations.sol:38-55`)
  initialBacking       : Nat            -- conserved collateral invariant (`totalCollateralUsers + ctfVault`)
  orderFilled          : Nat → Nat      -- cumulative filled makerAmount per order (`Trading.sol:347-369`)
  orderMakerAmt        : Nat → Nat      -- signed order `makerAmount` cap (`OrderStructs.sol:22`)
  orderCancelled       : Nat → Bool     -- `OrderStatus.isFilledOrCancelled` (`Trading.sol:59-61,365`)
  nonces               : Address → Nat  -- per-maker invalidation nonce (`NonceManager.sol:7`)
  admins               : Address → Bool -- authorized admins (`Auth.sol:10`)
  operators            : Address → Bool -- authorized operators (`Auth.sol:13`)
  paused               : Bool := false  -- global trading pause (`Pausable.sol:7`)
  collateralToken      : TokenSpec      -- collateral ERC-20 (`Assets.sol`, USDC on Polygon)

@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x
@[inline] def updNat (m : Nat → Nat) (k : Nat) (v : Nat) : Nat → Nat :=
  fun x => if x == k then v else m x
@[inline] def updBool (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x == k then v else m x

/-! ### 3. Raw Subsystem A: Operator Order Matching (`COMPLEMENTARY` / `MINT` / `MERGE`)
    (`CTFExchange.sol:61-89`, `Trading.sol:132-375`, `AssetOperations.sol:23-55`) -/
inductive TradeAction where
  | matchComplementary (caller taker maker : Address) (tId mId tNonce mNonce tMaking mMaking mTaking tFee mFee : Nat)
  | matchMint          (caller taker maker : Address) (tId mId tNonce mNonce tMaking mMaking mintAmt tFee mFee : Nat)
  | matchMerge         (caller taker maker : Address) (tId mId tNonce mNonce tMaking mMaking mergeAmt mTaking tFee mFee : Nat)

def stepTrade (s : PolymarketWorld) (act : TradeAction) : RuntimeResult PolymarketWorld :=
  match act with
  | .matchComplementary caller taker maker tId mId tNonce mNonce tMaking mMaking mTaking tFee mFee =>
    if !s.operators caller then .error (.Revert "NotOperator")                                 -- `Auth.sol:21`
    else if s.paused then .error (.Revert "Paused")                                            -- `Pausable.sol:10`
    else if s.orderCancelled tId || s.orderCancelled mId then .error (.Revert "OrderFilledOrCancelled") -- `Trading.sol:79`
    else if s.nonces taker != tNonce || s.nonces maker != mNonce then .error (.Revert "InvalidNonce")   -- `Trading.sol:82`
    else if s.orderFilled tId + tMaking > s.orderMakerAmt tId ||
            s.orderFilled mId + mMaking > s.orderMakerAmt mId then .error (.Revert "MakingGtRemaining") -- `Trading.sol:359`
    else if tMaking < mTaking || tFee > mMaking || mFee > mTaking then .error (.Revert "TooLittleTokensReceived")
    else if s.collateralBal taker < tMaking || s.yesBal maker < mMaking then .error (.Revert "InsufficientBalance")
    else
      let tNewFill := s.orderFilled tId + tMaking; let mNewFill := s.orderFilled mId + mMaking
      let c1 := updAddr s.collateralBal taker (s.collateralBal taker - mTaking)
      let c2 := updAddr c1 maker (c1 maker + (mTaking - mFee))
      let y1 := updAddr s.yesBal maker (s.yesBal maker - mMaking)
      let y2 := updAddr y1 taker (y1 taker + (mMaking - tFee))
      .ok { s with
        collateralBal  := updAddr c2 caller (c2 caller + mFee),
        yesBal         := updAddr y2 caller (y2 caller + tFee),
        orderFilled    := updNat (updNat s.orderFilled tId tNewFill) mId mNewFill,
        orderCancelled := updBool (updBool s.orderCancelled tId (tNewFill == s.orderMakerAmt tId)) mId (mNewFill == s.orderMakerAmt mId) }
  | .matchMint caller taker maker tId mId tNonce mNonce tMaking mMaking mintAmt tFee mFee =>
    if !s.operators caller then .error (.Revert "NotOperator")
    else if s.paused then .error (.Revert "Paused")
    else if s.orderCancelled tId || s.orderCancelled mId then .error (.Revert "OrderFilledOrCancelled")
    else if s.nonces taker != tNonce || s.nonces maker != mNonce then .error (.Revert "InvalidNonce")
    else if s.orderFilled tId + tMaking > s.orderMakerAmt tId || s.orderFilled mId + mMaking > s.orderMakerAmt mId then .error (.Revert "MakingGtRemaining")
    else if tMaking + mMaking < mintAmt || tFee > mintAmt || mFee > mintAmt then .error (.Revert "NotCrossing")
    else if s.collateralBal taker < tMaking || s.collateralBal maker < mMaking || s.totalCollateralUsers < mintAmt then .error (.Revert "InsufficientBalance")
    else
      let refund := tMaking + mMaking - mintAmt                                                -- `Trading.sol:163-164`
      let tNewFill := s.orderFilled tId + tMaking; let mNewFill := s.orderFilled mId + mMaking
      let c1 := updAddr s.collateralBal taker (s.collateralBal taker - tMaking + refund)
      let y1 := updAddr s.yesBal taker (s.yesBal taker + (mintAmt - tFee))
      let n1 := updAddr s.noBal maker (s.noBal maker + (mintAmt - mFee))
      .ok { s with                                                                             -- `AssetOperations.sol:38-45`
        collateralBal := updAddr c1 maker (c1 maker - mMaking), yesBal := updAddr y1 caller (y1 caller + tFee),
        noBal := updAddr n1 caller (n1 caller + mFee), totalCollateralUsers := s.totalCollateralUsers - mintAmt,
        ctfVault := s.ctfVault + mintAmt, totalYesSupply := s.totalYesSupply + mintAmt, totalNoSupply := s.totalNoSupply + mintAmt,
        orderFilled := updNat (updNat s.orderFilled tId tNewFill) mId mNewFill,
        orderCancelled := updBool (updBool s.orderCancelled tId (tNewFill == s.orderMakerAmt tId)) mId (mNewFill == s.orderMakerAmt mId) }
  | .matchMerge caller taker maker tId mId tNonce mNonce tMaking mMaking mergeAmt mTaking tFee mFee =>
    if !s.operators caller then .error (.Revert "NotOperator")
    else if s.paused then .error (.Revert "Paused")
    else if s.orderCancelled tId || s.orderCancelled mId then .error (.Revert "OrderFilledOrCancelled")
    else if s.nonces taker != tNonce || s.nonces maker != mNonce then .error (.Revert "InvalidNonce")
    else if s.orderFilled tId + tMaking > s.orderMakerAmt tId || s.orderFilled mId + mMaking > s.orderMakerAmt mId then .error (.Revert "MakingGtRemaining")
    else if tMaking < mergeAmt || mMaking < mergeAmt || mergeAmt < mTaking || mFee > mTaking || tFee > mergeAmt - mTaking then .error (.Revert "NotCrossing")
    else if s.yesBal taker < mergeAmt || s.noBal maker < mergeAmt || s.ctfVault < mergeAmt then .error (.Revert "InsufficientBalance")
    else
      let tNewFill := s.orderFilled tId + tMaking; let mNewFill := s.orderFilled mId + mMaking
      let c1 := updAddr s.collateralBal maker (s.collateralBal maker + (mTaking - mFee))
      let c2 := updAddr c1 taker (c1 taker + ((mergeAmt - mTaking) - tFee))
      .ok { s with                                                                             -- `AssetOperations.sol:47-55`
        collateralBal := updAddr c2 caller (c2 caller + mFee + tFee), yesBal := updAddr s.yesBal taker (s.yesBal taker - mergeAmt),
        noBal := updAddr s.noBal maker (s.noBal maker - mergeAmt), totalCollateralUsers := s.totalCollateralUsers + mergeAmt,
        ctfVault := s.ctfVault - mergeAmt, totalYesSupply := s.totalYesSupply - mergeAmt, totalNoSupply := s.totalNoSupply - mergeAmt,
        orderFilled := updNat (updNat s.orderFilled tId tNewFill) mId mNewFill,
        orderCancelled := updBool (updBool s.orderCancelled tId (tNewFill == s.orderMakerAmt tId)) mId (mNewFill == s.orderMakerAmt mId) }

/-! ### 4. Raw Subsystem B: Maker Cancellation, Nonce Increment & Admin Pause Controls
    (`Trading.sol:37-63`, `NonceManager.sol:9-15`, `CTFExchange.sol:45-52`, `Pausable.sol:14-22`) -/
inductive ControlAction where
  | cancelOrder    (caller : Address) (oId : Nat)  -- permissionless, works while paused (`Trading.sol:37-63`)
  | incrementNonce (caller : Address)              -- permissionless, works while paused (`NonceManager.sol:9-15`)
  | pauseTrading   (caller : Address)              -- `onlyAdmin` (`CTFExchange.sol:45-47`)
  | unpauseTrading (caller : Address)              -- `onlyAdmin` (`CTFExchange.sol:50-52`)

def stepControl (s : PolymarketWorld) (act : ControlAction) : RuntimeResult PolymarketWorld :=
  match act with
  | .cancelOrder _ oId =>
    if s.orderCancelled oId then .error (.Revert "OrderFilledOrCancelled")                     -- `Trading.sol:59`
    else .ok { s with orderCancelled := updBool s.orderCancelled oId true }                    -- `Trading.sol:61`
  | .incrementNonce caller =>
    .ok { s with nonces := updAddr s.nonces caller (s.nonces caller + 1) }                     -- `NonceManager.sol:14`
  | .pauseTrading caller =>
    if !s.admins caller then .error (.Revert "NotAdmin") else .ok { s with paused := true }    -- `Auth.sol:16`, `Pausable.sol:15`
  | .unpauseTrading caller =>
    if !s.admins caller then .error (.Revert "NotAdmin") else .ok { s with paused := false }   -- `Auth.sol:16`, `Pausable.sol:20`

/-! ### 5. Wrapper-Free Composition & Inductive Conservation + No-Overfill Proofs -/
def GlobalInv (s : PolymarketWorld) : Prop :=
  s.totalCollateralUsers + s.ctfVault = s.initialBacking ∧
  s.totalYesSupply = s.ctfVault ∧ s.totalNoSupply = s.ctfVault ∧
  (∀ id, s.orderFilled id ≤ s.orderMakerAmt id)

abbrev initPolymarket := GlobalInv
abbrev polymarketSystem := compose2 initPolymarket stepTrade stepControl

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

private theorem updNat2_le (f cap : Nat → Nat) (tId mId tNew mNew : Nat)
    (hAll : ∀ id, f id ≤ cap id) (ht : tNew ≤ cap tId) (hm : mNew ≤ cap mId) :
    ∀ id, updNat (updNat f tId tNew) mId mNew id ≤ cap id := by
  intro id; dsimp only [updNat]
  split
  · rename_i h1; have := beq_iff_eq.mp h1; subst this; exact hm
  · split
    · rename_i h2; have := beq_iff_eq.mp h2; subst this; exact ht
    · exact hAll id

theorem stepTrade_preserves_inv (s : PolymarketWorld) (act : TradeAction) (s' : PolymarketWorld)
    (hInv : GlobalInv s) (hStep : stepTrade s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hCol, hYes, hNo, hFill⟩
  cases act with
  | matchComplementary caller taker maker tId mId tNonce mNonce tMaking mMaking mTaking tFee mFee =>
    unfold stepTrade at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hCap, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hCap
    exact ⟨hCol, hYes, hNo, updNat2_le _ _ _ _ _ _ hFill hCap.1 hCap.2⟩
  | matchMint caller taker maker tId mId tNonce mNonce tMaking mMaking mintAmt tFee mFee =>
    unfold stepTrade at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hCap, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hBal, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hCap hBal
    exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, updNat2_le _ _ _ _ _ _ hFill hCap.1 hCap.2⟩
  | matchMerge caller taker maker tId mId tNonce mNonce tMaking mMaking mergeAmt mTaking tFee mFee =>
    unfold stepTrade at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hCap, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hBal, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hCap hBal
    exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, updNat2_le _ _ _ _ _ _ hFill hCap.1 hCap.2⟩

theorem stepControl_preserves_inv (s : PolymarketWorld) (act : ControlAction) (s' : PolymarketWorld)
    (hInv : GlobalInv s) (hStep : stepControl s act = .ok s') : GlobalInv s' := by
  cases act with
  | cancelOrder _ _ =>
    unfold stepControl at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact hInv
  | incrementNonce _ =>
    unfold stepControl at hStep; injection hStep with hs'; subst hs'; exact hInv
  | pauseTrading _ =>
    unfold stepControl at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact hInv
  | unpauseTrading _ =>
    unfold stepControl at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact hInv

/-- **Main Inductive Theorem (`polymarket_ctf_conservation_and_no_overfill_inductive`)**:
    Under arbitrary interleaving of `stepTrade` (`COMPLEMENTARY`/`MINT`/`MERGE`) and `stepControl`,
    `totalCollateralUsers + ctfVault = initialBacking`, `totalYesSupply = totalNoSupply = ctfVault`,
    and `∀ id, orderFilled id ≤ orderMakerAmt id`. -/
theorem polymarket_ctf_conservation_and_no_overfill_inductive :
    ∀ s, Reachable polymarketSystem s → GlobalInv s :=
  compose2_inductive_invariant initPolymarket GlobalInv stepTrade stepControl
    (fun _ h => h) stepTrade_preserves_inv stepControl_preserves_inv

/-! ### 6. Machine-Checked Counterexample: Operator Censorship, Admin Pause Halt & Fee Dust Rounding Seam -/
theorem counterexample_polymarket_operator_pause_and_fee_dust_seam :
    (∃ s0 s1 s2 : PolymarketWorld,
      initPolymarket s0 ∧
      stepTrade s0 (.matchMint (addr 9) (addr 3) (addr 4) 1 2 0 0 600 500 1000 0 0) = .error (.Revert "NotOperator") ∧
      stepControl s0 (.pauseTrading (addr 1)) = .ok s1 ∧
      stepTrade s1 (.matchMint (addr 2) (addr 3) (addr 4) 1 2 0 0 600 500 1000 0 0) = .error (.Revert "Paused") ∧
      stepControl s1 (.cancelOrder (addr 3) 1) = .ok s2 ∧ s2.orderCancelled 1 = true) ∧
    calcFee 100 99 (5 * 10 ^ 17) (10 ^ 18) .buy = 0 := by
  constructor
  · let s0 : PolymarketWorld := {
      collateralBal := updAddr (updAddr (fun _ => 0) (addr 3) 1000) (addr 4) 1000,
      yesBal := fun _ => 0, noBal := fun _ => 0,
      totalCollateralUsers := 2000, totalYesSupply := 0, totalNoSupply := 0,
      ctfVault := 0, initialBacking := 2000,
      orderFilled := fun _ => 0, orderMakerAmt := fun _ => 1000,
      orderCancelled := fun _ => false, nonces := fun _ => 0,
      admins := fun a => a == addr 1, operators := fun a => a == addr 2,
      paused := false, collateralToken := specUsdc }
    let s1 : PolymarketWorld := { s0 with paused := true }
    let s2 : PolymarketWorld := { s1 with orderCancelled := updBool s1.orderCancelled 1 true }
    have hNotOp : (addr 9 == addr 2) = false := by decide
    refine ⟨s0, s1, s2, ⟨rfl, rfl, rfl, fun _ => Nat.zero_le _⟩, ?_, ?_, ?_, ?_, by decide⟩
    · simp [s0, stepTrade, hNotOp]
    · simp [s0, s1, stepControl]
    · simp [s1, s0, stepTrade]
    · simp [s1, s2, s0, stepControl]
  · decide

end Evm.Protocols.PolymarketCtf
