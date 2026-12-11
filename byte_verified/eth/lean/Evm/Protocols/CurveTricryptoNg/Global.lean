/-
  Evm/Protocols/CurveTricryptoNg/Global.lean — Formal Model & Verification of Curve Tricrypto-NG
  Verbatim Lean 4 translation of `CurveTricryptoOptimizedWETH.vy` (Vyper 0.3.10, `# pragma evm-version paris`)
  and `CurveCryptoMathOptimized3.vy`: 3-coin CryptoSwap AMM reserves (`balances[0..2]`, `:169`), invariant `D`
  (`:170`), `virtual_price` (`:174`), `xcp_profit` / `xcp_profit_a` (`:171-172`), `price_scale` / `price_oracle`
  (`:152-153`), LP ERC-20 (`:14,217-219`), `@nonreentrant("lock")`, and `compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CurveTricryptoNg
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def N_COINS      : Nat := 3                     -- `CurveTricryptoOptimizedWETH.vy:143`
def PRECISION    : Nat := 1000000000000000000   -- `10**18` (`:144`)
def FEE_DENOM    : Nat := 10000000000           -- `10**10` (`:189,623,929,1214`)
def ADMIN_FEE    : Nat := 5000000000            -- `5 * 10**9`, 50% of earned fees (`:189`)
def A_MULTIPLIER : Nat := 10000                 -- `:145`, `CurveCryptoMathOptimized3.vy:19`

/-! ### 1. Adversarial Multi-Account Pool State (`CurveTricryptoOptimizedWETH.vy:141-220`) -/
structure TricryptoWorld where
  bal0 : Nat
  bal1 : Nat
  bal2 : Nat
  actual0 : Nat
  actual1 : Nat
  actual2 : Nat
  coin0 : TokenSpec
  coin1 : TokenSpec
  coin2 : TokenSpec
  D : Nat
  virtualPrice : Nat
  xcpProfit : Nat
  xcpProfitA : Nat
  priceScale1 : Nat
  priceScale2 : Nat
  priceOracle1 : Nat
  priceOracle2 : Nat
  totalSupply : Nat
  userShares : Address → Nat
  adminShares : Nat
  feeReceiver : Address
  locked : Bool := false
  userBal : Nat → Address → Nat
@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def addCoinBal (m : Nat → Address → Nat) (i : Nat) (k : Address) (d : Nat) : Nat → Address → Nat := fun c a => if c == i && a == k then m c a + d else m c a
@[inline] def getCoin (s : TricryptoWorld) (i : Nat) : TokenSpec := if i == 0 then s.coin0 else if i == 1 then s.coin1 else s.coin2
@[inline] def getBal (s : TricryptoWorld) (i : Nat) : Nat := if i == 0 then s.bal0 else if i == 1 then s.bal1 else s.bal2
@[inline] def getActual (s : TricryptoWorld) (i : Nat) : Nat := if i == 0 then s.actual0 else if i == 1 then s.actual1 else s.actual2
/-- Guarded `get_virtual_price()` (`:1718-1728`), `lp_price()` (`:1700-1715`), `price_oracle(k)` (`:1731-1766`), & unprotected `D/totalSupply` (`:170,219`). -/
def viewGetVirtualPrice (s : TricryptoWorld) : RuntimeResult Nat := if s.locked then .error (.Revert "ReentrancyGuard") else if s.totalSupply == 0 then .error (.Revert "DivisionByZero") else .ok ((PRECISION * s.D) / s.totalSupply)
def viewLpPrice (s : TricryptoWorld) : RuntimeResult Nat := if s.locked then .error (.Revert "ReentrancyGuard") else .ok ((3 * s.virtualPrice * Nat.sqrt (s.priceOracle1 * s.priceOracle2)) / PRECISION)
def viewPriceOracle (s : TricryptoWorld) (k : Nat) : RuntimeResult Nat := if s.locked then .error (.Revert "ReentrancyGuard") else if k == 0 then .ok s.priceOracle1 else if k == 1 then .ok s.priceOracle2 else .error (.Revert "IndexOutOfBounds")
def unsafeRawDPerShare (s : TricryptoWorld) : Nat := if s.totalSupply == 0 then 0 else (PRECISION * s.D) / s.totalSupply

/-! ### 2. Raw Subsystem A: Exchange & Admin Fee Claim (`:407-509, 784-791, 860-960, 1170-1242`) -/
inductive SwapAction where
  | exchange (receiver : Address) (i j dx dyOut minDy newD newVp : Nat) (useCallback : Bool)
  | claimAdminFees (newD : Nat)

def stepSwap (s : TricryptoWorld) (act : SwapAction) : RuntimeResult TricryptoWorld :=
  match act with
  | .exchange receiver i j dx dyOut minDy newD newVp useCallback => -- `:861-960`
    if s.locked then .error (.Revert "ReentrancyGuard")             -- `:409,444,476`
    else if i ≥ N_COINS || j ≥ N_COINS || i == j then .error (.Revert "InvalidCoinIndex") -- `:874,882-883`
    else if dx == 0 then .error (.Revert "ZeroInput")               -- `:875`
    else if dyOut < minDy then .error (.Revert "Slippage")          -- `:932`
    else if dyOut > getBal s j || dyOut > getActual s j then .error (.Revert "InsufficientLiquidity") -- `:934,399`
    else if newVp < s.virtualPrice then .error (.Revert "Loss")     -- `tweak_price :1079`
    else if s.totalSupply > 0 && newD == 0 then .error (.Revert "InvalidD")
    else
      let deliv := deliveredAmount (getCoin s i) dx                 -- `_transfer_in :351-353`
      if useCallback && deliv != dx then .error (.Revert "CallbackShortfall") -- `:370`
      else .ok { s with
        bal0 := if i == 0 then s.bal0 + dx else if j == 0 then s.bal0 - dyOut else s.bal0,
        bal1 := if i == 1 then s.bal1 + dx else if j == 1 then s.bal1 - dyOut else s.bal1,
        bal2 := if i == 2 then s.bal2 + dx else if j == 2 then s.bal2 - dyOut else s.bal2,
        actual0 := if i == 0 then s.actual0 + deliv else if j == 0 then s.actual0 - dyOut else s.actual0,
        actual1 := if i == 1 then s.actual1 + deliv else if j == 1 then s.actual1 - dyOut else s.actual1,
        actual2 := if i == 2 then s.actual2 + deliv else if j == 2 then s.actual2 - dyOut else s.actual2,
        D := if s.totalSupply == 0 then 0 else newD, virtualPrice := newVp, userBal := addCoinBal s.userBal j receiver dyOut }
  | .claimAdminFees newD =>                                         -- `:1171-1242`
    if s.locked then .error (.Revert "ReentrancyGuard")             -- `:785`
    else if s.xcpProfit ≤ s.xcpProfitA || s.totalSupply < PRECISION then .ok s -- `:1185-1186`
    else
      let fees := ((s.xcpProfit - s.xcpProfitA) * ADMIN_FEE) / (2 * FEE_DENOM) -- `:1213-1215`
      if s.virtualPrice ≤ fees || fees == 0 then .ok s
      else
        let frac := (s.virtualPrice * PRECISION) / (s.virtualPrice - fees) - PRECISION -- `:1222`
        let claimed := (s.totalSupply * frac) / PRECISION; let newProfit := s.xcpProfit - min s.xcpProfit (fees * 2) -- `:1615,1225`
        .ok { s with bal0 := s.actual0, bal1 := s.actual1, bal2 := s.actual2, D := newD, xcpProfit := newProfit, xcpProfitA := newProfit,
                     totalSupply := s.totalSupply + claimed, adminShares := s.adminShares + claimed,
                     userShares := updMap s.userShares s.feeReceiver (s.userShares s.feeReceiver + claimed) }

/-! ### 3. Raw Subsystem B: Liquidity & LP ERC-20 (`:511-781, 1423-1636`) -/
inductive LiquidityAction where
  | addLiquidity (receiver : Address) (a0 a1 a2 minMint dToken newD : Nat)
  | removeLiquidity (caller receiver : Address) (amount m0 m1 m2 : Nat)
  | removeLiquidityOneCoin (caller receiver : Address) (tokenAmount i dy minAmt newD newVp : Nat)
  | lpTransfer (src dst : Address) (val : Nat) | donate (a0 a1 a2 : Nat)

def stepLiquidity (s : TricryptoWorld) (act : LiquidityAction) : RuntimeResult TricryptoWorld :=
  match act with
  | .addLiquidity receiver a0 a1 a2 minMint dToken newD =>          -- `:514-648`
    if s.locked then .error (.Revert "ReentrancyGuard")             -- `:513`
    else if a0 + a1 + a2 == 0 then .error (.Revert "NoCoinsToAdd")  -- `:537`
    else if dToken == 0 then .error (.Revert "NothingMinted")       -- `:618`
    else if dToken < minMint then .error (.Revert "Slippage")       -- `:640`
    else .ok { s with bal0 := s.bal0 + a0, bal1 := s.bal1 + a1, bal2 := s.bal2 + a2, -- `:547-550`
                      actual0 := s.actual0 + deliveredAmount s.coin0 a0, actual1 := s.actual1 + deliveredAmount s.coin1 a1,
                      actual2 := s.actual2 + deliveredAmount s.coin2 a2, D := newD,
                      virtualPrice := if s.D == 0 then PRECISION else s.virtualPrice,
                      xcpProfit := if s.D == 0 then PRECISION else s.xcpProfit, xcpProfitA := if s.D == 0 then PRECISION else s.xcpProfitA,
                      totalSupply := s.totalSupply + dToken, userShares := updMap s.userShares receiver (s.userShares receiver + dToken) }
  | .removeLiquidity caller receiver amount m0 m1 m2 =>             -- `:653-722`
    if s.locked then .error (.Revert "ReentrancyGuard")             -- `:652`
    else if amount == 0 || amount > s.totalSupply || amount > s.userShares caller then .error (.Revert "InsufficientLP") -- `:681`
    else if amount == s.totalSupply then                            -- Case 2: empty pool (`:692-698`)
      if s.bal0 > s.actual0 || s.bal1 > s.actual1 || s.bal2 > s.actual2 then .error (.Revert "SafeERC20FailedOperation")
      else .ok { s with bal0 := 0, bal1 := 0, bal2 := 0, actual0 := s.actual0 - s.bal0, actual1 := s.actual1 - s.bal1, actual2 := s.actual2 - s.bal2,
                        D := 0, totalSupply := 0, userShares := updMap s.userShares caller (s.userShares caller - amount),
                        userBal := addCoinBal (addCoinBal (addCoinBal s.userBal 0 receiver s.bal0) 1 receiver s.bal1) 2 receiver s.bal2 }
    else                                                            -- Case 1: partial proportional (`:699-713`)
      let amtAdj := amount - 1; let d0 := (s.bal0 * amtAdj) / s.totalSupply; let d1 := (s.bal1 * amtAdj) / s.totalSupply; let d2 := (s.bal2 * amtAdj) / s.totalSupply
      if d0 < m0 || d1 < m1 || d2 < m2 then .error (.Revert "Slippage") -- `:705`
      else if d0 > s.actual0 || d1 > s.actual1 || d2 > s.actual2 then .error (.Revert "SafeERC20FailedOperation")
      else .ok { s with bal0 := s.bal0 - d0, bal1 := s.bal1 - d1, bal2 := s.bal2 - d2,
                        actual0 := s.actual0 - d0, actual1 := s.actual1 - d1, actual2 := s.actual2 - d2,
                        D := s.D - (s.D * amtAdj) / s.totalSupply, totalSupply := s.totalSupply - amount, -- `:710`
                        userShares := updMap s.userShares caller (s.userShares caller - amount),
                        userBal := addCoinBal (addCoinBal (addCoinBal s.userBal 0 receiver d0) 1 receiver d1) 2 receiver d2 }
  | .removeLiquidityOneCoin caller receiver tokenAmount i dy minAmt newD newVp => -- `:727-781`
    if s.locked then .error (.Revert "ReentrancyGuard")             -- `:726`
    else if i ≥ N_COINS then .error (.Revert "InvalidCoinIndex")    -- `:1350`
    else if tokenAmount == 0 || tokenAmount > s.totalSupply || tokenAmount > s.userShares caller then .error (.Revert "InsufficientLP")
    else if dy < minAmt then .error (.Revert "Slippage")            -- `:766`
    else if dy > getBal s i || dy > getActual s i then .error (.Revert "SafeERC20FailedOperation") -- `:770,772`
    else let sup' := s.totalSupply - tokenAmount
      .ok { s with bal0 := if i == 0 then s.bal0 - dy else s.bal0, bal1 := if i == 1 then s.bal1 - dy else s.bal1, bal2 := if i == 2 then s.bal2 - dy else s.bal2,
                   actual0 := if i == 0 then s.actual0 - dy else s.actual0, actual1 := if i == 1 then s.actual1 - dy else s.actual1, actual2 := if i == 2 then s.actual2 - dy else s.actual2,
                   D := if sup' == 0 then 0 else newD, virtualPrice := newVp, totalSupply := sup',
                   userShares := updMap s.userShares caller (s.userShares caller - tokenAmount), userBal := addCoinBal s.userBal i receiver dy }
  | .lpTransfer src dst val =>                                      -- `:1424-1430`
    if val > s.userShares src then .error (.Revert "InsufficientLP")
    else if src == dst then .ok s
    else let m1 := updMap s.userShares src (s.userShares src - val); .ok { s with userShares := updMap m1 dst (m1 dst + val) }
  | .donate a0 a1 a2 =>
    .ok { s with actual0 := s.actual0 + deliveredAmount s.coin0 a0, actual1 := s.actual1 + deliveredAmount s.coin1 a1, actual2 := s.actual2 + deliveredAmount s.coin2 a2 }

/-- Mid-callback state during `remove_liquidity_one_coin` (`:770-774,394`): `balances[i]` & `totalSupply` reduced
    (`:770-771`), `locked = true`, native ETH sent (`:772,394`), while `D` & `virtual_price` NOT yet updated (`:774`). -/
def removeOneCoinMidCallback (s : TricryptoWorld) (caller receiver : Address) (tokenAmount i dy : Nat) : TricryptoWorld :=
  { s with locked := true, bal0 := if i == 0 then s.bal0 - dy else s.bal0, bal1 := if i == 1 then s.bal1 - dy else s.bal1, bal2 := if i == 2 then s.bal2 - dy else s.bal2,
           actual0 := if i == 0 then s.actual0 - dy else s.actual0, actual1 := if i == 1 then s.actual1 - dy else s.actual1, actual2 := if i == 2 then s.actual2 - dy else s.actual2,
           totalSupply := s.totalSupply - tokenAmount, userShares := updMap s.userShares caller (s.userShares caller - tokenAmount), userBal := addCoinBal s.userBal i receiver dy }

/-! ### 4. Wrapper-Free Composed System & Global Invariant -/
def GlobalInv (s : TricryptoWorld) : Prop :=
  s.locked = false ∧ isSafeErc20 s.coin0 ∧ isSafeErc20 s.coin1 ∧ isSafeErc20 s.coin2 ∧
  s.actual0 ≥ s.bal0 ∧ s.actual1 ≥ s.bal1 ∧ s.actual2 ≥ s.bal2 ∧
  s.priceScale1 > 0 ∧ s.priceScale2 > 0 ∧ (s.totalSupply = 0 → s.D = 0)
abbrev initTricrypto := GlobalInv
abbrev tricryptoSystem := compose2 initTricrypto stepSwap stepLiquidity
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h
theorem delivered_safe (t : TokenSpec) (h : isSafeErc20 t) (x : Nat) : deliveredAmount t x = x := by simp [deliveredAmount, h.1, h.2.1]
theorem stepSwap_preserves_inv (s : TricryptoWorld) (act : SwapAction) (s' : TricryptoWorld)
    (hInv : GlobalInv s) (hStep : stepSwap s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hL, hc0, hc1, hc2, hb0, hb1, hb2, hp1, hp2, hD0⟩; cases act with
  | exchange r i j dx dy minDy newD newVp useCb =>
    unfold stepSwap at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'
    have hDel : deliveredAmount (getCoin s i) dx = dx := delivered_safe _ (by unfold getCoin; split; exact hc0; split; exact hc1; exact hc2) dx
    refine ⟨hL, hc0, hc1, hc2, ?_, ?_, ?_, hp1, hp2, fun hSup => by dsimp at hSup ⊢; simp [hSup]⟩
    · dsimp only; rw [hDel]; split; omega; split <;> omega
    · dsimp only; rw [hDel]; split; omega; split <;> omega
    · dsimp only; rw [hDel]; split; omega; split <;> omega
  | claimAdminFees newD =>
    unfold stepSwap at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; split at hStep
    · injection hStep with hs'; subst hs'; exact ⟨hL, hc0, hc1, hc2, hb0, hb1, hb2, hp1, hp2, hD0⟩
    · rename_i hProf; dsimp only at hStep; split at hStep
      · injection hStep with hs'; subst hs'; exact ⟨hL, hc0, hc1, hc2, hb0, hb1, hb2, hp1, hp2, hD0⟩
      · injection hStep with hs'; subst hs'; have hSupPos : s.totalSupply ≥ PRECISION := by simp at hProf; omega
        exact ⟨hL, hc0, hc1, hc2, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hp1, hp2,
          fun h0 => by have hZ := Nat.eq_zero_of_add_eq_zero_right h0; unfold PRECISION at hSupPos; omega⟩
theorem stepLiquidity_preserves_inv (s : TricryptoWorld) (act : LiquidityAction) (s' : TricryptoWorld)
    (hInv : GlobalInv s) (hStep : stepLiquidity s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hL, hc0, hc1, hc2, hb0, hb1, hb2, hp1, hp2, hD0⟩; cases act with
  | addLiquidity r a0 a1 a2 minMint dToken newD =>
    unfold stepLiquidity at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hdPos, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    rw [delivered_safe _ hc0, delivered_safe _ hc1, delivered_safe _ hc2]
    exact ⟨hL, hc0, hc1, hc2, by dsimp; omega, by dsimp; omega, by dsimp; omega, hp1, hp2, fun h0 => by dsimp at h0; simp at hdPos; omega⟩
  | removeLiquidity caller r amt m0 m1 m2 =>
    unfold stepLiquidity at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep; split at hStep
    · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      exact ⟨hL, hc0, hc1, hc2, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hp1, hp2, fun _ => rfl⟩
    · rename_i hNe; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      exact ⟨hL, hc0, hc1, hc2, by dsimp; omega, by dsimp; omega, by dsimp; omega, hp1, hp2, fun h0 => by dsimp at h0; simp at hAmt hNe; omega⟩
  | removeLiquidityOneCoin caller r tokAmt i dy minAmt newD newVp =>
    unfold stepLiquidity at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'
    refine ⟨hL, hc0, hc1, hc2, ?_, ?_, ?_, hp1, hp2, fun h0 => by dsimp at h0 ⊢; simp [h0]⟩
    all_goals dsimp only; split <;> omega
  | lpTransfer src dst val =>
    unfold stepLiquidity at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; split at hStep
    · injection hStep with hs'; subst hs'; exact ⟨hL, hc0, hc1, hc2, hb0, hb1, hb2, hp1, hp2, hD0⟩
    · injection hStep with hs'; subst hs'; exact ⟨hL, hc0, hc1, hc2, hb0, hb1, hb2, hp1, hp2, hD0⟩
  | donate a0 a1 a2 =>
    unfold stepLiquidity at hStep; injection hStep with hs'; subst hs'
    exact ⟨hL, hc0, hc1, hc2, by dsimp; omega, by dsimp; omega, by dsimp; omega, hp1, hp2, hD0⟩
/-- **(a) 3-Coin Reserve Solvency & Empty-Pool Invariant (Wrapper-Free Composition)**. -/
theorem tricrypto_solvency_inductive : ∀ s, Reachable tricryptoSystem s → GlobalInv s :=
  compose2_inductive_invariant initTricrypto GlobalInv stepSwap stepLiquidity (fun _ h => h) stepSwap_preserves_inv stepLiquidity_preserves_inv
/-- **LP Share Conservation (`add_liquidity` & `remove_liquidity`)**. -/
theorem tricrypto_lp_share_conservation :
    (∀ s r a0 a1 a2 mm dT nD s', stepLiquidity s (.addLiquidity r a0 a1 a2 mm dT nD) = .ok s' →
      s'.totalSupply = s.totalSupply + dT ∧ s'.userShares r = s.userShares r + dT) ∧
    (∀ s c r amt m0 m1 m2 s', stepLiquidity s (.removeLiquidity c r amt m0 m1 m2) = .ok s' →
      s'.totalSupply + amt = s.totalSupply ∧ s'.userShares c + amt = s.userShares c) := by
  constructor
  · intro s r a0 a1 a2 mm dT nD s' h; unfold stepLiquidity at h
    have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h
    injection h with hs'; subst hs'; simp [updMap]
  · intro s c r amt m0 m1 m2 s' h; unfold stepLiquidity at h
    have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨hAmt, h⟩ := ite_err_eq_ok h; have hLe : amt ≤ s.totalSupply ∧ amt ≤ s.userShares c := by simp at hAmt; omega
    split at h
    · rename_i hEq; have ⟨_, h⟩ := ite_err_eq_ok h; injection h with hs'; subst hs'; simp [updMap] at hEq ⊢; omega
    · have ⟨_, h⟩ := ite_err_eq_ok h; have ⟨_, h⟩ := ite_err_eq_ok h; injection h with hs'; subst hs'; simp [updMap]; omega
/-! ### 5. Real Seam Counterexample: Mid-Callback Read-Only Reentrancy & FoT Solvency Break -/
def specFoT10 : TokenSpec := { tokenAddr := addr 0xF07, flags := { feeBps := 1000 } }
/-- **(b) Machine-Checked Counterexample (`CurveTricryptoOptimizedWETH.vy:170,219,351-353,394,547-595,692-718,770-774`)**. -/
theorem counterexample_tricrypto_ro_reentrancy_and_fot_seam :
    (∃ s0 sMid : TricryptoWorld, initTricrypto s0 ∧ sMid = removeOneCoinMidCallback s0 (addr 1) (addr 1) 2700 0 900 ∧
      sMid.locked = true ∧ viewGetVirtualPrice sMid = .error (.Revert "ReentrancyGuard") ∧
      viewLpPrice sMid = .error (.Revert "ReentrancyGuard") ∧ unsafeRawDPerShare s0 = PRECISION ∧ unsafeRawDPerShare sMid = 10 * PRECISION) ∧
    (∃ f0 f1 : TricryptoWorld, classifyToken f0.coin0 = .tier1FeeOnTransfer ∧
      stepLiquidity f0 (.addLiquidity (addr 1) 1000 1000 1000 1 3000 3000) = .ok f1 ∧ f1.actual0 < f1.bal0 ∧
      stepLiquidity f1 (.removeLiquidity (addr 1) (addr 1) 3000 0 0 0) = .error (.Revert "SafeERC20FailedOperation")) := by
  constructor
  · let s0 : TricryptoWorld := ⟨1000, 1000, 1000, 1000, 1000, 1000, specWeth, specWstEth, specSsv, 3000, PRECISION,
      PRECISION, PRECISION, PRECISION, PRECISION, PRECISION, PRECISION, 3000, updMap (fun _ => 0) (addr 1) 3000, 0, addr 0xFEE, false, fun _ _ => 0⟩
    refine ⟨s0, removeOneCoinMidCallback s0 (addr 1) (addr 1) 2700 0 900,
      ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by decide, by decide, by decide⟩,
      rfl, rfl, rfl, rfl, by decide, by decide⟩
  · let f0 : TricryptoWorld := ⟨0, 0, 0, 0, 0, 0, specFoT10, specWeth, specWstEth, 0, PRECISION,
      PRECISION, PRECISION, PRECISION, PRECISION, PRECISION, PRECISION, 0, fun _ => 0, 0, addr 0xFEE, false, fun _ _ => 0⟩
    let f1 : TricryptoWorld := ⟨1000, 1000, 1000, 900, 1000, 1000, specFoT10, specWeth, specWstEth, 3000, PRECISION,
      PRECISION, PRECISION, PRECISION, PRECISION, PRECISION, PRECISION, 3000, updMap (fun _ => 0) (addr 1) 3000, 0, addr 0xFEE, false, fun _ _ => 0⟩
    refine ⟨f0, f1, rfl, by unfold stepLiquidity; dsimp only [f0, f1, deliveredAmount, specFoT10, specWeth, specWstEth, PRECISION]; rfl,
      by decide, by unfold stepLiquidity; simp [f1, updMap]⟩

end Evm.Protocols.CurveTricryptoNg
