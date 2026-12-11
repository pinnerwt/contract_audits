/-
  Solana/Protocols/GooseFxGamma/Global.lean — GooseFX Gamma (`programs/gamma/src/`, Anchor 0.30.1)
  Verified (SPO-1..SPO-8): curve/fee conservation, LP rounding, 5 counterexamples (CRITICAL #1/#2
  `rebalance.rs:55-85,202-214`, MEDIUM #3 `initialize.rs:165,307`, MEDIUM #4 `utils/token.rs:22-27`),
  and all 3 Universal First-Principles Laws for core AMM pools (`max_shared = 0`).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.GooseFxGamma
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples
def FEE_RATE_DENOMINATOR : Nat := 1_000_000
def MAX_SHARED_KAMINO_RATE : Nat := 500_000
def LOCK_LP_AMOUNT : Nat := 100
def POOL_VAULT_0 : Pubkey := 10
def POOL_VAULT_1 : Pubkey := 11
def OFFICIAL_KAMINO_MARKET : Pubkey := 99
inductive GammaError where
  | notApproved | mathOverflow | zeroTradingTokens | exceededSlippage
  | invalidVault | invalidFee | invalidOwner | notSupportMint | insufficientFunds
  deriving DecidableEq, Repr
theorem ite_err_eq_ok {α β : Type} {c : Bool} {e : α} {body : Except α β} {x : β}
    (h : (if c then Except.error e else body) = Except.ok x) : c = false ∧ body = Except.ok x := by cases c <;> simp_all
theorem beq_zero_false {n : Nat} (h : n > 0) : (n == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h)
/-! ## 1. Fee & Constant-Product Math (`fees/`, `curve/`) -/
def ceilDiv (amount num den : Nat) : Nat := if den == 0 then 0 else (amount * num + den - 1) / den
def floorDiv (amount num den : Nat) : Nat := if den == 0 then 0 else (amount * num) / den
def calcProtocolFee (dynFee protoRate : Nat) : Nat := floorDiv dynFee protoRate FEE_RATE_DENOMINATOR
def calcFundFee (dynFee fundRate : Nat) : Nat := floorDiv dynFee fundRate FEE_RATE_DENOMINATOR
def swapBaseInputNoFees (dx x y : Nat) : Nat := if x + dx == 0 then 0 else (dx * y) / (x + dx)
def lpToTokenFloor (lp supply reserve : Nat) : Nat := if supply == 0 then 0 else (lp * reserve) / supply
def lpToTokenCeil (lp supply reserve : Nat) : Nat :=
  if supply == 0 then 0 else
    let q := (lp * reserve) / supply; let r := (lp * reserve) % supply
    if r > 0 && q > 0 then q + 1 else q
def calcPreFeeAmount (postFee dynRate : Nat) : Except GammaError Nat :=
  if dynRate == 0 then .ok postFee else if dynRate ≥ FEE_RATE_DENOMINATOR then .error .mathOverflow
  else .ok ((postFee * FEE_RATE_DENOMINATOR + (FEE_RATE_DENOMINATOR - dynRate) - 1) / (FEE_RATE_DENOMINATOR - dynRate))
/-- **SPO-5 Fee Split Bound** (`states/config.rs:44-54`): `protocol_fee + fund_fee ≤ dynamic_fee`. -/
theorem fee_split_le_dynamic_fee (dynFee protoRate fundRate : Nat) (hSum : protoRate + fundRate ≤ FEE_RATE_DENOMINATOR) :
    calcProtocolFee dynFee protoRate + calcFundFee dynFee fundRate ≤ dynFee := by
  unfold calcProtocolFee calcFundFee floorDiv
  have hPos : FEE_RATE_DENOMINATOR > 0 := by unfold FEE_RATE_DENOMINATOR; omega
  rw [beq_zero_false hPos]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hAdd : (dynFee * protoRate / FEE_RATE_DENOMINATOR + dynFee * fundRate / FEE_RATE_DENOMINATOR) * FEE_RATE_DENOMINATOR
      ≤ dynFee * FEE_RATE_DENOMINATOR := by
    rw [Nat.add_mul]
    have h3 : dynFee * protoRate + dynFee * fundRate ≤ dynFee * FEE_RATE_DENOMINATOR := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left dynFee hSum
    exact Nat.le_trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) h3
  exact Nat.le_of_mul_le_mul_right hAdd hPos
/-- **SPO-5 Constant-Product Preservation (`swap_base_input`)**: `(x + dx) * (y - dy) ≥ x * y`. -/
theorem swapBaseInputNoFees_k_ge (dx x y : Nat) (hx : x > 0) :
    let dy := swapBaseInputNoFees dx x y
    dy ≤ y ∧ (x + dx) * (y - dy) ≥ x * y := by
  dsimp only [swapBaseInputNoFees]; have hPos : x + dx > 0 := by omega
  rw [beq_zero_false hPos]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hMulLe : (x + dx) * (dx * y / (x + dx)) ≤ dx * y := Nat.mul_div_le (dx * y) (x + dx)
  have hDyLe : dx * y / (x + dx) ≤ y := by
    have h2 := Nat.div_le_div_right (c := x + dx) (Nat.mul_le_mul_right y (by omega : dx ≤ x + dx))
    rwa [Nat.mul_div_cancel_left y hPos] at h2
  refine ⟨hDyLe, ?_⟩; rw [Nat.mul_sub_left_distrib]
  have hExp : (x + dx) * y = x * y + dx * y := Nat.add_mul x dx y; omega
theorem lpToTokenFloor_le_ceil (lp supply reserve : Nat) :
    lpToTokenFloor lp supply reserve ≤ lpToTokenCeil lp supply reserve := by
  unfold lpToTokenFloor lpToTokenCeil; split
  · exact Nat.le_refl 0
  · dsimp only; split <;> omega
private theorem lpToTokenFloor_mul_le (lp S V : Nat) (hS : S > 0) : lpToTokenFloor lp S V * S ≤ lp * V := by
  unfold lpToTokenFloor; rw [beq_zero_false hS]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.div_mul_le_self _ _
private theorem lpToTokenFloor_le_res (lp S V : Nat) (hS : S > 0) (hLe : lp ≤ S) : lpToTokenFloor lp S V ≤ V := by
  unfold lpToTokenFloor; rw [beq_zero_false hS]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h2 := Nat.div_le_div_right (c := S) (Nat.mul_le_mul_right V hLe); rwa [Nat.mul_div_cancel_left V hS] at h2
/-! ## 2. Protocol State & Verbatim `rebalance_kamino` Counterexamples (`rebalance.rs:55-217`) -/
structure GammaPool where
  lpSupply : Nat
  token0VaultAmount : Nat
  token1VaultAmount : Nat
  protocolFees0 : Nat
  protocolFees1 : Nat
  fundFees0 : Nat
  fundFees1 : Nat
  actualVault0 : Nat
  actualVault1 : Nat
  maxShared0 : Nat
  token0InKamino : Nat
  kaminoActual0 : Nat
  kaminoMarket0 : Option Pubkey
  paused : Bool
  deriving DecidableEq, Repr
structure GammaState where
  pool : GammaPool
  actor : Pubkey
  actorLp : Nat
  otherLp : Nat
  userBal0 : Pubkey → Nat
  userBal1 : Pubkey → Nat
  kaminoPool : Pubkey → Nat
  protoRate : Nat
  fundRate : Nat
  tradeRate : Nat
def poolLiabilities0 (p : GammaPool) : Nat := p.token0VaultAmount + p.protocolFees0 + p.fundFees0
def poolActual0 (p : GammaPool) : Nat := p.actualVault0 + p.kaminoActual0
def userLpOf (s : GammaState) (u : Pubkey) : Nat := if u == s.actor then s.actorLp else s.otherLp
/-- 1:1 verbatim `rebalance_kamino` (`instructions/rebalance.rs:104-217`). -/
def stepRebalanceKamino0 (s : GammaState) (marketPk : Pubkey) : Except GammaError GammaState :=
  let p := s.pool
  let boundMarket := match p.kaminoMarket0 with | some m => m | none => marketPk
  if boundMarket != marketPk then .error .invalidVault else
  let maxDeposit := (p.token0VaultAmount * p.maxShared0) / FEE_RATE_DENOMINATOR
  if maxDeposit > p.token0InKamino then
    let amt := maxDeposit - p.token0InKamino
    if amt > p.actualVault0 then .error .insufficientFunds else
    let v0' := p.actualVault0 - amt; let k0' := p.kaminoActual0 + amt
    -- VERBATIM `rebalance.rs:205-207`: omits `- protocol_fees_token_0 - fund_fees_token_0`!
    .ok { s with
      pool := { p with actualVault0 := v0', kaminoActual0 := k0', token0InKamino := p.token0InKamino + amt,
                       token0VaultAmount := v0' + k0', kaminoMarket0 := some boundMarket },
      kaminoPool := fun m => if m == marketPk then s.kaminoPool m + amt else s.kaminoPool m }
  else .ok s
private theorem stepRebalanceKamino0_deposit (s : GammaState) (marketPk : Pubkey) (amt : Nat)
    (hM : s.pool.kaminoMarket0 = none ∨ s.pool.kaminoMarket0 = some marketPk)
    (hMax : (s.pool.token0VaultAmount * s.pool.maxShared0) / FEE_RATE_DENOMINATOR = s.pool.token0InKamino + amt)
    (hPos : amt > 0) (hLe : amt ≤ s.pool.actualVault0) :
    stepRebalanceKamino0 s marketPk = .ok { s with
      pool := { s.pool with
        actualVault0 := s.pool.actualVault0 - amt, kaminoActual0 := s.pool.kaminoActual0 + amt,
        token0InKamino := s.pool.token0InKamino + amt, token0VaultAmount := (s.pool.actualVault0 - amt) + (s.pool.kaminoActual0 + amt), kaminoMarket0 := some marketPk },
      kaminoPool := fun m => if m == marketPk then s.kaminoPool m + amt else s.kaminoPool m } := by
  unfold stepRebalanceKamino0
  have hBm : (match s.pool.kaminoMarket0 with | some m => m | none => marketPk) = marketPk := by rcases hM with h | h <;> simp [h]
  simp only [hBm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hMax,
    show s.pool.token0InKamino + amt > s.pool.token0InKamino by omega,
    show s.pool.token0InKamino + amt - s.pool.token0InKamino = amt by omega, show ¬(amt > s.pool.actualVault0) by omega]
private theorem maxDeposit_1000_50pct : (1000 * MAX_SHARED_KAMINO_RATE) / FEE_RATE_DENOMINATOR = 500 := by
  rw [show 1000 * MAX_SHARED_KAMINO_RATE = 500 * FEE_RATE_DENOMINATOR by unfold MAX_SHARED_KAMINO_RATE FEE_RATE_DENOMINATOR; omega]
  exact Nat.mul_div_cancel 500 (by unfold FEE_RATE_DENOMINATOR; omega)
private def feeRebalPool : GammaPool :=
  { lpSupply := 1000, token0VaultAmount := 1000, token1VaultAmount := 1000, protocolFees0 := 100, protocolFees1 := 0,
    fundFees0 := 50, fundFees1 := 0, actualVault0 := 1150, actualVault1 := 1000, maxShared0 := MAX_SHARED_KAMINO_RATE,
    token0InKamino := 0, kaminoActual0 := 0, kaminoMarket0 := some OFFICIAL_KAMINO_MARKET, paused := false }
private def feeRebalState : GammaState :=
  { pool := feeRebalPool, actor := 1, actorLp := 500, otherLp := 400, userBal0 := fun _ => 0, userBal1 := fun _ => 0,
    kaminoPool := fun _ => 0, protoRate := 200_000, fundRate := 100_000, tradeRate := 2_500 }
/-- **COUNTEREXAMPLE #1 (CRITICAL — `rebalance.rs:202-214`, Law II Violated)**. -/
theorem counterexample_rebalance_kamino_violates_solvency :
    ∃ s s' : GammaState, poolActual0 s.pool = poolLiabilities0 s.pool ∧
      stepRebalanceKamino0 s OFFICIAL_KAMINO_MARKET = .ok s' ∧ poolActual0 s'.pool < poolLiabilities0 s'.pool :=
  ⟨feeRebalState, _, rfl, stepRebalanceKamino0_deposit feeRebalState OFFICIAL_KAMINO_MARKET 500 (Or.inr rfl)
    (by dsimp only [feeRebalState, feeRebalPool]; rw [maxDeposit_1000_50pct]) (by omega) (by dsimp only [feeRebalState, feeRebalPool]; omega),
    by dsimp only [poolActual0, poolLiabilities0, feeRebalState, feeRebalPool]; omega⟩
/-- **COUNTEREXAMPLE #2 (CRITICAL — `rebalance.rs:202-214`, Law I Violated)**: 50% LP claim jumps `500 → 575`. -/
theorem counterexample_rebalance_kamino_fee_theft :
    ∃ s s' : GammaState, poolActual0 s.pool = poolLiabilities0 s.pool ∧ stepRebalanceKamino0 s OFFICIAL_KAMINO_MARKET = .ok s' ∧
      lpToTokenFloor 500 s'.pool.lpSupply s'.pool.token0VaultAmount > lpToTokenFloor 500 s.pool.lpSupply s.pool.token0VaultAmount := by
  refine ⟨feeRebalState, _, rfl, stepRebalanceKamino0_deposit feeRebalState OFFICIAL_KAMINO_MARKET 500 (Or.inr rfl)
    (by dsimp only [feeRebalState, feeRebalPool]; rw [maxDeposit_1000_50pct]) (by omega) (by dsimp only [feeRebalState, feeRebalPool]; omega), ?_⟩
  dsimp only [lpToTokenFloor, feeRebalState, feeRebalPool]; simp only [show (1000 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [show 500 * (1150 - 500 + (0 + 500)) / 1000 = 575 by rw [show 500 * (1150 - 500 + (0 + 500)) = 575 * 1000 by omega],
      Nat.mul_div_cancel 500 (by omega)]; decide
/-- **COUNTEREXAMPLE #3 (CRITICAL — `rebalance.rs:55-85`, Arbitrary Kamino Market Hijack)**. -/
theorem counterexample_rebalance_arbitrary_kamino_market_hijack (attackerMarket : Pubkey) (hNe : attackerMarket ≠ OFFICIAL_KAMINO_MARKET) :
    ∃ s s' : GammaState, s.pool.kaminoMarket0 = none ∧ stepRebalanceKamino0 s attackerMarket = .ok s' ∧
      s'.pool.kaminoMarket0 = some attackerMarket ∧ s'.kaminoPool attackerMarket = 500 ∧ s'.pool.kaminoMarket0 ≠ some OFFICIAL_KAMINO_MARKET := by
  let p0 : GammaPool := {
    lpSupply := 1000, token0VaultAmount := 1000, token1VaultAmount := 1000, protocolFees0 := 0, protocolFees1 := 0,
    fundFees0 := 0, fundFees1 := 0, actualVault0 := 1000, actualVault1 := 1000, maxShared0 := MAX_SHARED_KAMINO_RATE,
    token0InKamino := 0, kaminoActual0 := 0, kaminoMarket0 := none, paused := false }
  let s0 : GammaState := {
    pool := p0, actor := 1, actorLp := 0, otherLp := 900, userBal0 := fun _ => 0,
    userBal1 := fun _ => 0, kaminoPool := fun _ => 0, protoRate := 0, fundRate := 0, tradeRate := 2_500 }
  exact ⟨s0, _, rfl, stepRebalanceKamino0_deposit s0 attackerMarket 500 (Or.inl rfl)
    (by dsimp only [s0, p0]; rw [maxDeposit_1000_50pct]) (by omega) (by dsimp only [s0, p0]; omega), rfl, by simp [s0], fun h => hNe (Option.some.inj h)⟩
/-- **COUNTEREXAMPLE #4 (MEDIUM — `initialize.rs:165,307` vs `fees/dynamic_fee.rs:379-381`)**. -/
theorem counterexample_unvalidated_max_trade_fee_bricks_swap_out : calcPreFeeAmount 1_000 FEE_RATE_DENOMINATOR = .error .mathOverflow := by
  unfold calcPreFeeAmount
  have hNe : (FEE_RATE_DENOMINATOR == 0) = false := beq_zero_false (by unfold FEE_RATE_DENOMINATOR; omega)
  simp only [hNe, Nat.le_refl, Bool.false_eq_true, ↓reduceIte]
/-! ## 3. Token-2022 `is_supported_mint` & `MINT_WHITELIST` (`utils/token.rs:22-27,176-197`) -/
def isSupportedMint (m : Mint) (inWhitelist : Bool) : Bool :=
  match m.programKind with
  | .splToken => true
  | .token2022 => if inWhitelist then true else
      m.extensions.transferHook.isNone && m.extensions.permanentDelegate.isNone && !m.extensions.nonTransferable
/-- **COUNTEREXAMPLE #5 (MEDIUM — `utils/token.rs:181-184`)**: `MINT_WHITELIST` admits `PermanentDelegate`. -/
theorem counterexample_whitelist_admits_permanent_delegate (delegate : Pubkey) :
    let m : Mint := { mintAuthority := none, supply := 1_000_000, decimals := 6, isInitialized := true,
                      freezeAuthority := none, programKind := .token2022, extensions := { permanentDelegate := some delegate } }
    isSupportedMint m true = true ∧ ¬ isSafeMint m := by
  dsimp only; refine ⟨rfl, fun hSafe => ?_⟩
  rcases hSafe with hSpl | ⟨_, _, hPD, _⟩
  · cases hSpl
  · cases hPD
/-! ## 4. Universal First-Principles Laws for Core AMM (`maxShared = 0`) -/
inductive GammaAction where
  | deposit (user : Pubkey) (lpAmt : Nat) | withdraw (user : Pubkey) (lpAmt : Nat)
  | swap0To1 (user : Pubkey) (amtIn dynFeeRate : Nat) | collectFees (amt0 amt1 : Nat)
  deriving DecidableEq, Repr
/-- Factored swap body prevents nested-`let` exponential expansion during kernel type-checking. -/
def stepSwap0To1Aux (s : GammaState) (user amtIn dynFee pFee fFee amtOut : Nat) : RuntimeResult GammaState :=
  if dynFee > amtIn || pFee + fFee > dynFee || amtOut == 0 || amtOut > s.pool.token1VaultAmount
     || amtOut > s.pool.actualVault1 || amtOut > amtIn then .error (.ProgramError 6) else
  .ok { s with
    pool := { s.pool with
      protocolFees0 := s.pool.protocolFees0 + pFee, fundFees0 := s.pool.fundFees0 + fFee,
      token0VaultAmount := s.pool.token0VaultAmount + amtIn - pFee - fFee, token1VaultAmount := s.pool.token1VaultAmount - amtOut,
      actualVault0 := s.pool.actualVault0 + amtIn, actualVault1 := s.pool.actualVault1 - amtOut },
    userBal0 := fun u => if u == user then s.userBal0 u - amtIn else s.userBal0 u,
    userBal1 := fun u => if u == user then s.userBal1 u + amtOut else s.userBal1 u }
def gammaCoreStep (s : GammaState) (act : GammaAction) : RuntimeResult GammaState :=
  match act with
  | .deposit user lpAmt =>
      if s.pool.paused || lpAmt == 0 || s.pool.lpSupply == 0 then .error (.ProgramError 1) else
      let a0 := lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token0VaultAmount
      let a1 := lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token1VaultAmount
      if a0 == 0 || a1 == 0 || s.userBal0 user < a0 || s.userBal1 user < a1 then .error (.ProgramError 2) else
      .ok { s with
        pool := { s.pool with
          lpSupply := s.pool.lpSupply + lpAmt, token0VaultAmount := s.pool.token0VaultAmount + a0,
          token1VaultAmount := s.pool.token1VaultAmount + a1, actualVault0 := s.pool.actualVault0 + a0, actualVault1 := s.pool.actualVault1 + a1 },
        actorLp := if user == s.actor then s.actorLp + lpAmt else s.actorLp, otherLp := if user == s.actor then s.otherLp else s.otherLp + lpAmt,
        userBal0 := fun u => if u == user then s.userBal0 u - a0 else s.userBal0 u, userBal1 := fun u => if u == user then s.userBal1 u - a1 else s.userBal1 u }
  | .withdraw user lpAmt =>
      if s.pool.paused || lpAmt == 0 || s.pool.lpSupply == 0 || userLpOf s user < lpAmt then .error (.ProgramError 3) else
      let a0 := lpToTokenFloor lpAmt s.pool.lpSupply s.pool.token0VaultAmount
      let a1 := lpToTokenFloor lpAmt s.pool.lpSupply s.pool.token1VaultAmount
      if a0 == 0 || a1 == 0 || a0 > s.pool.token0VaultAmount || a1 > s.pool.token1VaultAmount || a0 > s.pool.actualVault0 || a1 > s.pool.actualVault1 then .error (.ProgramError 4) else
      .ok { s with
        pool := { s.pool with
          lpSupply := s.pool.lpSupply - lpAmt, token0VaultAmount := s.pool.token0VaultAmount - a0,
          token1VaultAmount := s.pool.token1VaultAmount - a1, actualVault0 := s.pool.actualVault0 - a0, actualVault1 := s.pool.actualVault1 - a1 },
        actorLp := if user == s.actor then s.actorLp - lpAmt else s.actorLp, otherLp := if user == s.actor then s.otherLp else s.otherLp - lpAmt,
        userBal0 := fun u => if u == user then s.userBal0 u + a0 else s.userBal0 u, userBal1 := fun u => if u == user then s.userBal1 u + a1 else s.userBal1 u }
  | .swap0To1 user amtIn dynFeeRate =>
      if s.pool.paused || amtIn == 0 || s.pool.token0VaultAmount == 0 || s.pool.token1VaultAmount == 0 || dynFeeRate ≥ FEE_RATE_DENOMINATOR || s.userBal0 user < amtIn then .error (.ProgramError 5) else
      let dynFee := ceilDiv amtIn dynFeeRate FEE_RATE_DENOMINATOR
      stepSwap0To1Aux s user amtIn dynFee (calcProtocolFee dynFee s.protoRate) (calcFundFee dynFee s.fundRate)
        (swapBaseInputNoFees (amtIn - dynFee) s.pool.token0VaultAmount s.pool.token1VaultAmount)
  | .collectFees amt0 amt1 =>
      let c0 := min amt0 s.pool.protocolFees0; let c1 := min amt1 s.pool.protocolFees1
      if c0 > s.pool.actualVault0 || c1 > s.pool.actualVault1 then .error (.ProgramError 8) else
      .ok { s with
        pool := { s.pool with
          protocolFees0 := s.pool.protocolFees0 - c0, protocolFees1 := s.pool.protocolFees1 - c1,
          actualVault0 := s.pool.actualVault0 - c0, actualVault1 := s.pool.actualVault1 - c1 } }
def GammaCoreInv (s : GammaState) : Prop :=
  s.pool.actualVault0 ≥ poolLiabilities0 s.pool ∧
  s.pool.actualVault1 ≥ s.pool.token1VaultAmount + s.pool.protocolFees1 + s.pool.fundFees1 ∧
  s.actorLp + s.otherLp + LOCK_LP_AMOUNT ≤ s.pool.lpSupply ∧ s.protoRate + s.fundRate ≤ FEE_RATE_DENOMINATOR
def gammaCoreEco (init : GammaState → Prop) (actor : Pubkey) : DeFiEcosystem GammaState GammaAction := {
  sys := { init := init, step := gammaCoreStep }
  isPermissionless := fun act => match act with
    | .deposit u _ => u = actor | .withdraw u _ => u = actor | .swap0To1 u _ _ => u = actor | .collectFees _ _ => False
  netValue := fun u s => s.userBal0 u + s.userBal1 u +
    lpToTokenFloor (userLpOf s u) s.pool.lpSupply (s.pool.token0VaultAmount + s.pool.token1VaultAmount)
  vaultBal := fun s v => if v = POOL_VAULT_0 then s.pool.actualVault0 else if v = POOL_VAULT_1 then s.pool.actualVault1 else 0
  vaultLiabilities := fun s v => if v = POOL_VAULT_0 then poolLiabilities0 s.pool
    else if v = POOL_VAULT_1 then s.pool.token1VaultAmount + s.pool.protocolFees1 + s.pool.fundFees1 else 0
  maturedClaim := fun u v s =>
    if u = actor ∧ v = POOL_VAULT_0 ∧ userLpOf s u > 0 ∧
       lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token0VaultAmount > 0 ∧
       lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token1VaultAmount > 0
    then lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token0VaultAmount else 0
  receivedValue := fun u s s' => s'.userBal0 u - s.userBal0 u
}
private theorem floor_deposit_le (L lp S V a : Nat) (hS : S > 0) (hLS : L ≤ S) (hCeil : lp * V ≤ a * S) :
    (L + lp) * (V + a) / (S + lp) ≤ L * V / S + a := by
  have hSp : S + lp > 0 := by omega
  have hKey : (L + lp) * (V + a) * S ≤ (L * V + a * S) * (S + lp) := by
    have hDiff := Nat.mul_le_mul_left (S - L) hCeil
    have hD1 : (S - L) * (lp * V) + L * (lp * V) = S * (lp * V) := by rw [← Nat.add_mul, Nat.sub_add_cancel hLS]
    have hD2 : (S - L) * (a * S) + L * (a * S) = S * (a * S) := by rw [← Nat.add_mul, Nat.sub_add_cancel hLS]
    have hL1 : (L + lp) * (V + a) * S = L * V * S + L * (a * S) + S * (lp * V) + lp * a * S := by
      rw [show (L + lp) * (V + a) = L * V + L * a + lp * V + lp * a by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc],
          Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc L a S, Nat.mul_comm (lp * V) S]
    have hR1 : (L * V + a * S) * (S + lp) = L * V * S + L * (lp * V) + S * (a * S) + lp * a * S := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, show L * V * lp = L * (lp * V) by rw [Nat.mul_assoc, Nat.mul_comm V lp],
          show a * S * S = S * (a * S) by rw [Nat.mul_comm], show a * S * lp = lp * a * S by rw [Nat.mul_comm (a * S) lp, ← Nat.mul_assoc]]; omega
    omega
  rw [← Nat.add_mul_div_right _ _ hS]
  have h2 : (L + lp) * (V + a) / (S + lp) * S * (S + lp) ≤ (L * V + a * S) * (S + lp) := by
    rw [Nat.mul_assoc, Nat.mul_comm S (S + lp), ← Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_right S (Nat.div_mul_le_self _ _)) hKey
  exact (Nat.le_div_iff_mul_le hS).mpr (Nat.le_of_mul_le_mul_right h2 hSp)
private theorem floor_withdraw_le (L lp S V a : Nat) (hS : S > 0) (hLpL : lp ≤ L) (hLS : L < S) (hAV : a ≤ V) (hFloor : a * S ≤ lp * V) :
    (L - lp) * (V - a) / (S - lp) + a ≤ L * V / S := by
  have hSp : S - lp > 0 := by omega
  have hKey : ((L - lp) * (V - a) + a * (S - lp)) * S ≤ L * V * (S - lp) := by
    have hDiff := Nat.mul_le_mul_left (S - L) hFloor
    have hE1 : (L - lp) * (V - a) + (L - lp) * a = (L - lp) * V := by rw [← Nat.mul_add, Nat.sub_add_cancel hAV]
    have hE2 : (L - lp) * V + lp * V = L * V := by rw [← Nat.add_mul, Nat.sub_add_cancel hLpL]
    have hE3 : (L - lp) * a + (S - L) * a = a * (S - lp) := by rw [← Nat.add_mul, show L - lp + (S - L) = S - lp by omega, Nat.mul_comm]
    have hE4 : (S - L) * (lp * V) + L * (lp * V) = lp * V * S := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : L ≤ S), Nat.mul_comm]
    have hE5 : ((L - lp) * (V - a) + a * (S - lp)) * S + lp * V * S = L * V * S + (S - L) * (a * S) := by
      rw [← Nat.add_mul, show (L - lp) * (V - a) + a * (S - lp) + lp * V = L * V + (S - L) * a by omega, Nat.add_mul, Nat.mul_assoc (S - L) a S]
    have hE6 : L * V * (S - lp) + L * (lp * V) = L * V * S := by
      rw [show L * (lp * V) = L * V * lp by rw [Nat.mul_left_comm, Nat.mul_comm], ← Nat.mul_add, Nat.sub_add_cancel (by omega : lp ≤ S)]
    omega
  rw [← Nat.add_mul_div_right _ _ hSp]
  have h2 : ((L - lp) * (V - a) + a * (S - lp)) / (S - lp) * S * (S - lp) ≤ L * V * (S - lp) := by
    rw [Nat.mul_assoc, Nat.mul_comm S (S - lp), ← Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_right S (Nat.div_mul_le_self _ _)) hKey
  exact (Nat.le_div_iff_mul_le hS).mpr (Nat.le_of_mul_le_mul_right h2 hSp)
private theorem lpToTokenCeil_mul_ge (lp S V : Nat) (hS : S > 0) (hPos : lpToTokenCeil lp S V > 0) :
    lp * V ≤ lpToTokenCeil lp S V * S := by
  unfold lpToTokenCeil at hPos ⊢; rw [beq_zero_false hS] at hPos ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hPos ⊢
  have hDM := Nat.div_add_mod (lp * V) S; have hML := Nat.mod_lt (lp * V) hS
  by_cases hr : lp * V % S > 0
  · by_cases hq : lp * V / S > 0
    · simp only [hr, hq, decide_true, Bool.and_self, ↓reduceIte]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (lp * V / S) S]; omega
    · simp only [hq, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hPos
  · simp only [hr, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [Nat.mul_comm (lp * V / S) S]; omega
private theorem stepSwap0To1Aux_preserves_inv (s s' : GammaState) (user amtIn dynFee pFee fFee amtOut : Nat)
    (hInv : GammaCoreInv s) (hStep : stepSwap0To1Aux s user amtIn dynFee pFee fFee amtOut = .ok s') : GammaCoreInv s' := by
  rcases hInv with ⟨hSolv0, hSolv1, hLpSum, hRates⟩
  unfold stepSwap0To1Aux at hStep; rcases ite_err_eq_ok hStep with ⟨hC, hOk⟩; injection hOk with hEq; subst hEq
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hC
  exact ⟨by simp only [poolLiabilities0] at hSolv0 ⊢; omega, by dsimp only; omega, hLpSum, hRates⟩
theorem gammaCoreStep_preserves_inv (s : GammaState) (act : GammaAction) (s' : GammaState)
    (hInv : GammaCoreInv s) (hStep : gammaCoreStep s act = .ok s') : GammaCoreInv s' := by
  rcases hInv with ⟨hSolv0, hSolv1, hLpSum, hRates⟩
  cases act with
  | deposit user lpAmt =>
      unfold gammaCoreStep at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hOk⟩; injection hOk with hEq; subst hEq
      refine ⟨by simp only [poolLiabilities0] at hSolv0 ⊢; omega, by dsimp only; omega, ?_, hRates⟩
      dsimp only; by_cases hu : (user == s.actor) = true <;> simp [hu] <;> omega
  | withdraw user lpAmt =>
      unfold gammaCoreStep at hStep; rcases ite_err_eq_ok hStep with ⟨hC1, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hC2, hOk⟩; injection hOk with hEq; subst hEq
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hC1 hC2
      refine ⟨by simp only [poolLiabilities0] at hSolv0 ⊢; omega, by dsimp only; omega, ?_, hRates⟩
      dsimp only; unfold userLpOf at hC1; by_cases hu : (user == s.actor) = true <;> simp [hu] at hC1 ⊢ <;> omega
  | swap0To1 user amtIn dynFeeRate =>
      unfold gammaCoreStep at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      exact stepSwap0To1Aux_preserves_inv s s' user amtIn _ _ _ _ ⟨hSolv0, hSolv1, hLpSum, hRates⟩ hStep
  | collectFees amt0 amt1 =>
      unfold gammaCoreStep at hStep; rcases ite_err_eq_ok hStep with ⟨hC1, hOk⟩; injection hOk with hEq; subst hEq
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hC1
      exact ⟨by simp only [poolLiabilities0] at hSolv0 ⊢; omega, by dsimp only; omega, hLpSum, hRates⟩
private theorem stepSwap0To1Aux_netVal_le (s s' : GammaState) (u amtIn dynFee pFee fFee amtOut : Nat)
    (hS : s.pool.lpSupply > 0) (hUL : userLpOf s u ≤ s.pool.lpSupply) (hBal : amtIn ≤ s.userBal0 u)
    (hStep : stepSwap0To1Aux s u amtIn dynFee pFee fFee amtOut = .ok s') :
    s'.userBal0 u + s'.userBal1 u + lpToTokenFloor (userLpOf s' u) s'.pool.lpSupply (s'.pool.token0VaultAmount + s'.pool.token1VaultAmount) ≤
    s.userBal0 u + s.userBal1 u + lpToTokenFloor (userLpOf s u) s.pool.lpSupply (s.pool.token0VaultAmount + s.pool.token1VaultAmount) := by
  unfold stepSwap0To1Aux at hStep; rcases ite_err_eq_ok hStep with ⟨hC, hOk⟩; injection hOk with hEq; subst hEq
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hC
  have hSNe := beq_zero_false hS
  simp only [lpToTokenFloor, userLpOf, beq_self_eq_true, ↓reduceIte, hSNe, Bool.false_eq_true]
  have hVLe : s.pool.token0VaultAmount + amtIn - pFee - fFee + (s.pool.token1VaultAmount - amtOut) ≤
      s.pool.token0VaultAmount + s.pool.token1VaultAmount + (amtIn - amtOut) := by omega
  have h2 := Nat.mul_le_mul_right (amtIn - amtOut) hUL; rw [Nat.mul_comm s.pool.lpSupply (amtIn - amtOut)] at h2
  have hDiv := Nat.div_le_div_right (c := s.pool.lpSupply)
    (Nat.le_trans (Nat.mul_le_mul_left (userLpOf s u) hVLe) (by rw [Nat.mul_add]; exact Nat.add_le_add_left h2 _))
  rw [Nat.add_mul_div_right _ _ hS] at hDiv; unfold userLpOf at hDiv; omega
/-- **Law I (`NoRiskFreeExtraction`)** for core Gamma AMM pools (`maxShared = 0`). -/
theorem gamma_core_law1_no_risk_free_extraction (init : GammaState → Prop) (attacker : Pubkey)
    (hInit : ∀ s, init s → GammaCoreInv s) : NoRiskFreeExtraction (gammaCoreEco init attacker) attacker := by
  let eco := gammaCoreEco init attacker
  have hReach := inductive_invariant eco.sys GammaCoreInv hInit gammaCoreStep_preserves_inv
  apply noRiskFreeExtraction_of_step eco GammaCoreInv attacker hReach gammaCoreStep_preserves_inv
  intro s act s' hInv hPerm hStep; rcases hInv with ⟨_, _, hLpSum, _⟩
  have hS : s.pool.lpSupply > 0 := by unfold LOCK_LP_AMOUNT at hLpSum; omega
  have hLS : userLpOf s attacker < s.pool.lpSupply := by unfold userLpOf; unfold LOCK_LP_AMOUNT at hLpSum; split <;> omega
  have hSNe := beq_zero_false hS; change gammaCoreStep s act = .ok s' at hStep
  cases act with
  | collectFees _ _ => exact absurd hPerm id
  | deposit u lpAmt =>
      have hu : u = attacker := hPerm; subst hu; unfold gammaCoreStep at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hC2, hOk⟩; injection hOk with hEq; subst hEq
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hC2
      have hCeil : lpAmt * (s.pool.token0VaultAmount + s.pool.token1VaultAmount) ≤ (lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token0VaultAmount + lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token1VaultAmount) * s.pool.lpSupply := by
        have ha0 := lpToTokenCeil_mul_ge lpAmt s.pool.lpSupply s.pool.token0VaultAmount hS (by omega); have ha1 := lpToTokenCeil_mul_ge lpAmt s.pool.lpSupply s.pool.token1VaultAmount hS (by omega); rw [Nat.mul_add, Nat.add_mul]; omega
      have hDep := floor_deposit_le (userLpOf s u) lpAmt s.pool.lpSupply (s.pool.token0VaultAmount + s.pool.token1VaultAmount)
        (lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token0VaultAmount + lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token1VaultAmount) hS (by omega) hCeil
      have hS'Ne := beq_zero_false (by omega : s.pool.lpSupply + lpAmt > 0)
      have hULp : (if (u == s.actor) = true then if (u == s.actor) = true then s.actorLp + lpAmt else s.actorLp else if (u == s.actor) = true then s.otherLp else s.otherLp + lpAmt) = userLpOf s u + lpAmt := by
        unfold userLpOf; by_cases hc : (u == s.actor) = true <;> simp [hc]
      simp only [eco, gammaCoreEco, lpToTokenFloor, userLpOf, beq_self_eq_true, ↓reduceIte, hSNe, hS'Ne, Bool.false_eq_true]
      rw [hULp, show s.pool.token0VaultAmount + lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token0VaultAmount + (s.pool.token1VaultAmount + lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token1VaultAmount) =
          s.pool.token0VaultAmount + s.pool.token1VaultAmount + (lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token0VaultAmount + lpToTokenCeil lpAmt s.pool.lpSupply s.pool.token1VaultAmount) by omega]
      unfold userLpOf at hDep ⊢; omega
  | withdraw u lpAmt =>
      have hu : u = attacker := hPerm; subst hu; unfold gammaCoreStep at hStep
      rcases ite_err_eq_ok hStep with ⟨hC1, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hC2, hOk⟩; injection hOk with hEq; subst hEq
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hC1 hC2
      have hFl : (lpToTokenFloor lpAmt s.pool.lpSupply s.pool.token0VaultAmount + lpToTokenFloor lpAmt s.pool.lpSupply s.pool.token1VaultAmount) * s.pool.lpSupply ≤ lpAmt * (s.pool.token0VaultAmount + s.pool.token1VaultAmount) := by
        have hA0 := lpToTokenFloor_mul_le lpAmt s.pool.lpSupply s.pool.token0VaultAmount hS; have hA1 := lpToTokenFloor_mul_le lpAmt s.pool.lpSupply s.pool.token1VaultAmount hS; rw [Nat.add_mul, Nat.mul_add]; omega
      have hW := floor_withdraw_le (userLpOf s u) lpAmt s.pool.lpSupply (s.pool.token0VaultAmount + s.pool.token1VaultAmount)
        (lpToTokenFloor lpAmt s.pool.lpSupply s.pool.token0VaultAmount + lpToTokenFloor lpAmt s.pool.lpSupply s.pool.token1VaultAmount) hS (by omega) hLS (by omega) hFl
      have hS'Ne := beq_zero_false (by omega : s.pool.lpSupply - lpAmt > 0)
      have hULp : (if (u == s.actor) = true then if (u == s.actor) = true then s.actorLp - lpAmt else s.actorLp else if (u == s.actor) = true then s.otherLp else s.otherLp - lpAmt) = userLpOf s u - lpAmt := by
        unfold userLpOf; by_cases hc : (u == s.actor) = true <;> simp [hc]
      simp only [lpToTokenFloor, hSNe, Bool.false_eq_true, ↓reduceIte] at hW hC2
      simp only [eco, gammaCoreEco, lpToTokenFloor, userLpOf, beq_self_eq_true, ↓reduceIte, hSNe, hS'Ne, Bool.false_eq_true]
      rw [hULp, show s.pool.token0VaultAmount - lpAmt * s.pool.token0VaultAmount / s.pool.lpSupply + (s.pool.token1VaultAmount - lpAmt * s.pool.token1VaultAmount / s.pool.lpSupply) =
          s.pool.token0VaultAmount + s.pool.token1VaultAmount - (lpAmt * s.pool.token0VaultAmount / s.pool.lpSupply + lpAmt * s.pool.token1VaultAmount / s.pool.lpSupply) by omega]
      unfold userLpOf at hW ⊢; omega
  | swap0To1 u amtIn dynFeeRate =>
      have hu : u = attacker := hPerm; subst hu; unfold gammaCoreStep at hStep
      rcases ite_err_eq_ok hStep with ⟨hC1, hStep⟩
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hC1
      exact stepSwap0To1Aux_netVal_le s s' u amtIn _ _ _ _ hS (by omega) (Nat.le_of_not_lt hC1.2) hStep
/-- **Law II (`GlobalVaultSolvency`)** for core Gamma AMM pools (`maxShared = 0`). -/
theorem gamma_core_law2_global_vault_solvency (init : GammaState → Prop) (actor : Pubkey)
    (hInit : ∀ s, init s → GammaCoreInv s) : GlobalVaultSolvency (gammaCoreEco init actor) := by
  apply globalVaultSolvency_of_inv (gammaCoreEco init actor) GammaCoreInv hInit gammaCoreStep_preserves_inv
  intro s v hInv; rcases hInv with ⟨hSolv0, hSolv1, _, _⟩; simp only [gammaCoreEco]
  by_cases h0 : v = POOL_VAULT_0
  · simp [h0]; exact hSolv0
  · by_cases h1 : v = POOL_VAULT_1
    · simp [h1]; exact hSolv1
    · simp [h0, h1]
/-- **Law III (`VaultLiveness`)** for core Gamma AMM pools (`maxShared = 0`). -/
theorem gamma_core_law3_vault_liveness (init : GammaState → Prop) (actor : Pubkey)
    (hInit : ∀ s, init s → GammaCoreInv s) : VaultLiveness (gammaCoreEco init actor) (fun s => s.pool.paused = false) := by
  apply vaultLiveness_of_inv (gammaCoreEco init actor) GammaCoreInv (fun s => s.pool.paused = false) hInit gammaCoreStep_preserves_inv
  intro s u v hInv hUnp hPos; simp only [gammaCoreEco] at hPos
  by_cases hCond : u = actor ∧ v = POOL_VAULT_0 ∧ userLpOf s u > 0 ∧
      lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token0VaultAmount > 0 ∧
      lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token1VaultAmount > 0
  · rcases hCond with ⟨hu, hv, hLpPos, hA0Pos, hA1Pos⟩; rcases hInv with ⟨hSolv0, hSolv1, hLpSum, _⟩
    have hS : s.pool.lpSupply > 0 := by unfold LOCK_LP_AMOUNT at hLpSum; omega
    have hSNe := beq_zero_false hS
    have hUL : userLpOf s u ≤ s.pool.lpSupply := by unfold userLpOf; unfold LOCK_LP_AMOUNT at hLpSum; split <;> omega
    have hA0Le := lpToTokenFloor_le_res (userLpOf s u) s.pool.lpSupply s.pool.token0VaultAmount hS hUL
    have hA1Le := lpToTokenFloor_le_res (userLpOf s u) s.pool.lpSupply s.pool.token1VaultAmount hS hUL
    let a0 := lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token0VaultAmount
    let a1 := lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token1VaultAmount
    let s' : GammaState := { s with
      pool := { s.pool with
        lpSupply := s.pool.lpSupply - userLpOf s u, token0VaultAmount := s.pool.token0VaultAmount - a0,
        token1VaultAmount := s.pool.token1VaultAmount - a1, actualVault0 := s.pool.actualVault0 - a0, actualVault1 := s.pool.actualVault1 - a1 },
      actorLp := if u == s.actor then s.actorLp - userLpOf s u else s.actorLp, otherLp := if u == s.actor then s.otherLp else s.otherLp - userLpOf s u,
      userBal0 := fun w => if w == u then s.userBal0 w + a0 else s.userBal0 w, userBal1 := fun w => if w == u then s.userBal1 w + a1 else s.userBal1 w }
    refine ⟨.withdraw u (userLpOf s u), s', hu, ?_, ?_⟩
    · show gammaCoreStep s (.withdraw u (userLpOf s u)) = .ok s'; unfold gammaCoreStep; dsimp only
      rw [show (s.pool.paused || (userLpOf s u == 0) || (s.pool.lpSupply == 0) || decide (userLpOf s u < userLpOf s u)) = false by simp [hUnp, hSNe, beq_zero_false hLpPos]]
      have hG2 : ((a0 == 0) || (a1 == 0) || decide (a0 > s.pool.token0VaultAmount) || decide (a1 > s.pool.token1VaultAmount) || decide (a0 > s.pool.actualVault0) || decide (a1 > s.pool.actualVault1)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; simp only [poolLiabilities0] at hSolv0
        exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      change (if ((a0 == 0) || (a1 == 0) || decide (a0 > s.pool.token0VaultAmount) || decide (a1 > s.pool.token1VaultAmount) || decide (a0 > s.pool.actualVault0) || decide (a1 > s.pool.actualVault1)) = true
          then Except.error (RuntimeError.ProgramError 4) else Except.ok s') = Except.ok s'; rw [hG2]; rfl
    · show s'.userBal0 u - s.userBal0 u ≥ (if u = actor ∧ v = POOL_VAULT_0 ∧ userLpOf s u > 0 ∧
        lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token0VaultAmount > 0 ∧ lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token1VaultAmount > 0
        then lpToTokenFloor (userLpOf s u) s.pool.lpSupply s.pool.token0VaultAmount else 0)
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hu, hv, hLpPos, hA0Pos, hA1Pos⟩ h)]; simp only [s', beq_self_eq_true, ↓reduceIte]; omega
  · simp [hCond] at hPos
end Solana.Protocols.GooseFxGamma
