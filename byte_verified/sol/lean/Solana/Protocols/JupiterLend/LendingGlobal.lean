/-
  Solana/Protocols/JupiterLend/LendingGlobal.lean — Formal Verification of Jupiter Lend
  Programs:
    - `lending`: `jup3YeL8QhtSx1e253b2FDvsMNC87fDrgQZivbrndc9` (Anchor)
    - `lendingRewardRateModel`: `jup7TthsMgcR9Y3L277b8Eo9uboVSmu1utkuXHNUKar` (Anchor)
  Profile: Root `Cargo.toml:15-16` `[profile.release]` has `overflow-checks = true`.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.JupiterLend.Lending
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def EXCHANGE_PRICES_PRECISION : Nat := 1000000000000   -- 1e12 (`constant.rs:4`)
def RETURN_PERCENT_PRECISION  : Nat := 100000000000000 -- 1e14 (`constant.rs:6`)
def SECONDS_PER_YEAR          : Nat := 31536000        -- 365*86400 (`constant.rs:9`)
def MAX_REWARDS_RATE          : Nat := 50000000000000  -- 50e12 = 50% (`constant.rs:12`)
def U64_MAX                   : Nat := 18446744073709551615
def ERR_MATH           : RuntimeError := .ProgramError 100
def ERR_INSUFFICIENT   : RuntimeError := .ProgramError 101
def ERR_INVALID_PARAMS : RuntimeError := .ProgramError 102
def ERR_REWARD_STATE   : RuntimeError := .ProgramError 103
def ERR_ONLY_REBAL     : RuntimeError := .ProgramError 109
theorem ite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError} {k : RuntimeResult α} {v : α}
    (h : (if P then Except.error e else k) = Except.ok v) : ¬P ∧ k = Except.ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩
def divCeil (a b : Nat) : Nat := if b = 0 then 0 else (a + b - 1) / b
theorem divCeil_mul_ge {a b : Nat} (hb : b > 0) : divCeil a b * b ≥ a := by
  simp only [divCeil, Nat.ne_of_gt hb, ↓reduceIte]
  have h1 := Nat.div_add_mod (a + b - 1) b; have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1; omega

/-! ### 1. Share / Asset Exchange-Price Rounding (`utils/deposit.rs`, `utils/withdraw.rs`, `utils/helpers.rs`) -/
def depositShares (regAmt price : Nat) : Nat :=
  if price = 0 then 0 else (regAmt * EXCHANGE_PRICES_PRECISION) / price
def previewMint (shares price : Nat) : Nat := divCeil (shares * price) EXCHANGE_PRICES_PRECISION
def previewRedeem (shares price : Nat) : Nat := (shares * price) / EXCHANGE_PRICES_PRECISION
def withdrawSharesBurn (assets price : Nat) : Nat := divCeil (assets * EXCHANGE_PRICES_PRECISION) price

/-- **Rounding Theorem 1 (`deposit` → `redeem`)**: Zero round-trip profit at any price `p > 0`. -/
theorem deposit_redeem_no_roundtrip_profit {regAmt price : Nat} (hp : price > 0) :
    previewRedeem (depositShares regAmt price) price ≤ regAmt := by
  have hne : price ≠ 0 := Nat.ne_of_gt hp
  simp only [previewRedeem, depositShares, hne, ↓reduceIte]
  have h1 : (regAmt * EXCHANGE_PRICES_PRECISION) / price * price ≤
      regAmt * EXCHANGE_PRICES_PRECISION := Nat.div_mul_le_self _ price
  have h2 := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION) h1
  rw [Nat.mul_div_cancel regAmt (by decide)] at h2; exact h2

/-- **Rounding Theorem 2 (`deposit` → `withdraw`)**: `withdrawSharesBurn aOut p ≤ depositShares aIn p → aOut ≤ aIn`. -/
theorem deposit_withdraw_no_roundtrip_profit {aIn aOut price : Nat} (hp : price > 0)
    (hBurn : withdrawSharesBurn aOut price ≤ depositShares aIn price) : aOut ≤ aIn := by
  have hne : price ≠ 0 := Nat.ne_of_gt hp
  simp only [withdrawSharesBurn, depositShares, hne, ↓reduceIte] at hBurn
  have h1 := divCeil_mul_ge (a := aOut * EXCHANGE_PRICES_PRECISION) hp
  have h2 := Nat.mul_le_mul_right price hBurn
  have h3 := Nat.div_mul_le_self (aIn * EXCHANGE_PRICES_PRECISION) price
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 (Nat.le_trans h2 h3)) (by decide)

/-- **Rounding Theorem 3 (`redeem` Exact Share Burn)**: When `price ≥ 1e12`,
    `redeem(shares)` burns **exact** `shares` (zero dust stuck, zero over-burn). -/
theorem redeem_exact_burn_when_price_ge_prec {shares price : Nat}
    (hp : price ≥ EXCHANGE_PRICES_PRECISION) :
    withdrawSharesBurn (previewRedeem shares price) price = shares := by
  have hE : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hpPos : price > 0 := Nat.lt_of_lt_of_le hE hp
  simp only [withdrawSharesBurn, previewRedeem, divCeil, Nat.ne_of_gt hpPos, ↓reduceIte]
  have hDiv := Nat.div_add_mod (shares * price) EXCHANGE_PRICES_PRECISION
  have hMod := Nat.mod_lt (shares * price) hE
  have hEq : ((shares * price) / EXCHANGE_PRICES_PRECISION) * EXCHANGE_PRICES_PRECISION +
      (shares * price) % EXCHANGE_PRICES_PRECISION = shares * price := by
    rw [Nat.mul_comm]; exact hDiv
  have hLo : shares ≤
      (((shares * price) / EXCHANGE_PRICES_PRECISION) * EXCHANGE_PRICES_PRECISION + price - 1) / price := by
    rw [Nat.le_div_iff_mul_le hpPos]; omega
  have hHi : (((shares * price) / EXCHANGE_PRICES_PRECISION) * EXCHANGE_PRICES_PRECISION + price - 1) / price <
      shares + 1 := by
    rw [Nat.div_lt_iff_lt_mul hpPos, Nat.add_mul, Nat.one_mul]; omega
  omega

/-! ### 2. `LendingRewardsRateModel` Verbatim Model (`lendingRewardRateModel/src/state/`) -/
structure RewardRateModel where
  startTvl         : Nat
  duration         : Nat
  startTime        : Nat
  yearlyReward     : Nat
  nextDuration     : Nat
  nextRewardAmount : Nat
deriving Repr, DecidableEq

/-- Verbatim `LendingRewardsRateModel::get_rate` (`lendingRewardRateModel/src/state/state.rs:55-123`). -/
def getRate (m : RewardRateModel) (totalAssets now : Nat) :
    RuntimeResult (Nat × Nat × Nat × Nat × Nat × Nat) :=
  if m.startTime + m.duration > U64_MAX then .error ERR_MATH
  else
    let endTime := m.startTime + m.duration
    if m.startTime = 0 ∨ now < m.startTime then .ok (0, m.startTime, endTime, 0, 0, 0)
    else if totalAssets ≥ m.startTvl ∧ totalAssets = 0 then .error ERR_MATH -- `state.rs:74` div-by-0!
    else
      let curRate := if totalAssets < m.startTvl then 0
        else min MAX_REWARDS_RATE ((m.yearlyReward * RETURN_PERCENT_PRECISION) / totalAssets)
      if m.nextRewardAmount > 0 then
        if endTime + m.nextDuration > U64_MAX ∨ m.nextDuration = 0 then .error ERR_MATH
        else
          let nextRate := if totalAssets < m.startTvl then 0
            else min MAX_REWARDS_RATE (((m.nextRewardAmount * SECONDS_PER_YEAR) / m.nextDuration *
              RETURN_PERCENT_PRECISION) / totalAssets)
          .ok (curRate, m.startTime, endTime, endTime, endTime + m.nextDuration, nextRate)
      else .ok (curRate, m.startTime, endTime, 0, 0, 0)

/-- **COUNTEREXAMPLE 1 (Medium / Law III Liveness Violation — `start_tvl == 0` Vault Brick)**:
    `start()` (`lendingRewardRateModel/src/state/context.rs:101-162`) never checks `start_tvl > 0`.
    If `start_tvl = 0` and vault supply reaches 0 (`total_assets = 0`), `0 < 0` is `false` and
    `state.rs:74` executes `safe_div(0)` (`LibraryMathError`) on EVERY `deposit`, `mint`,
    `update_rate`, `stop_rewards`, `start_rewards`, and `transition_to_next_rewards`! -/
theorem counterexample_start_tvl_zero_div_by_zero_brick :
    getRate { startTvl := 0, duration := 86400, startTime := 1000,
              yearlyReward := 1000000, nextDuration := 0, nextRewardAmount := 0 } 0 1000 =
      .error ERR_MATH := rfl
def stepStartRewards (m : RewardRateModel) (rewardAmt dur startT startTvl now : Nat) :
    RuntimeResult RewardRateModel :=
  if dur = 0 ∨ rewardAmt = 0 ∨ (startT ≠ 0 ∧ startT < now) then .error ERR_INVALID_PARAMS
  else if m.startTime + m.duration > U64_MAX then .error ERR_MATH
  else if now ≤ m.startTime + m.duration ∨ m.nextRewardAmount > 0 then .error ERR_REWARD_STATE
  else
    let yr := (rewardAmt * SECONDS_PER_YEAR) / dur
    if yr > U64_MAX then .error ERR_MATH
    else .ok { m with startTime := if startT = 0 then now else startT, duration := dur,
                      yearlyReward := yr, startTvl := startTvl }
def stepQueueNextRewards (m : RewardRateModel) (rewardAmt dur now : Nat) :
    RuntimeResult RewardRateModel :=
  if dur = 0 ∨ rewardAmt = 0 then .error ERR_INVALID_PARAMS
  else if m.startTime = 0 ∨ m.nextRewardAmount > 0 then .error ERR_REWARD_STATE
  else if m.startTime + m.duration > U64_MAX then .error ERR_MATH
  else if now > m.startTime + m.duration then stepStartRewards m rewardAmt dur now m.startTvl now
  else .ok { m with nextRewardAmount := rewardAmt, nextDuration := dur }
def stepCancelQueued (m : RewardRateModel) (now : Nat) : RuntimeResult RewardRateModel :=
  if m.nextRewardAmount = 0 ∨ now > m.startTime + m.duration then .error ERR_REWARD_STATE
  else .ok { m with nextDuration := 0, nextRewardAmount := 0 }
def stepStopRewards (m : RewardRateModel) (now : Nat) : RuntimeResult RewardRateModel :=
  if m.startTime = 0 ∨ now > m.startTime + m.duration ∨ m.nextRewardAmount > 0 then .error ERR_REWARD_STATE
  else .ok { m with duration := (now - m.startTime) - 1 }
def stepTransitionToNext (m : RewardRateModel) (now : Nat) : RuntimeResult RewardRateModel :=
  let endTime := m.startTime + m.duration
  if now ≤ endTime ∨ m.nextRewardAmount = 0 then .error ERR_REWARD_STATE
  else if m.nextDuration = 0 then .error ERR_MATH
  else
    let yr := (m.nextRewardAmount * SECONDS_PER_YEAR) / m.nextDuration
    if yr > U64_MAX ∨ endTime + m.nextDuration > U64_MAX then .error ERR_MATH
    else .ok { m with startTime := endTime, duration := m.nextDuration,
                      yearlyReward := yr, nextDuration := 0, nextRewardAmount := 0 }

/-- **COUNTEREXAMPLE 2 (Low / State-Machine Deadlock in `lendingRewardRateModel`)**:
    `queue_next_rewards` (`context.rs:239-278`) omits the `yearly_reward ≤ u64::MAX` check.
    Once `now > end_time`, ALL 5 reward lifecycle instructions (`transition`, `cancel`,
    `start`, `stop`, `queue`) permanently fail, and `set_rewards_rate_model` cannot replace it. -/
theorem counterexample_queue_u64_cast_deadlock :
    let m0 : RewardRateModel := { startTvl := 1000, duration := 100, startTime := 1000,
                                  yearlyReward := 1000, nextDuration := 0, nextRewardAmount := 0 }
    ∃ m1, stepQueueNextRewards m0 10000000000000 10 1050 = .ok m1 ∧
      (stepTransitionToNext m1 1200).isOk = false ∧
      (stepCancelQueued m1 1200).isOk = false ∧
      (stepStartRewards m1 1000 100 0 1000 1200).isOk = false ∧
      (stepStopRewards m1 1200).isOk = false ∧
      (stepQueueNextRewards m1 1000 100 1200).isOk = false :=
  ⟨{ startTvl := 1000, duration := 100, startTime := 1000,
     yearlyReward := 1000, nextDuration := 10, nextRewardAmount := 10000000000000 },
   rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Full Lending State Machine & Cross-Layer Rounding Seam (`lending/src/utils/`) -/
structure LendingWorld where
  tokenExchangePrice     : Nat   -- `lending.token_exchange_price` (≥ 1e12)
  liquidityExchangePrice : Nat   -- `lending.liquidity_exchange_price` (≥ 1e12)
  lastUpdateTimestamp    : Nat
  fTokenSupply           : Nat   -- `f_token_mint.supply`
  userShares             : Nat   -- user's jlToken balance
  userAssets             : Nat   -- user's underlying token balance
  liquidityRawPosition   : Nat   -- `UserSupplyPosition.amount` (raw)
  rewards                : RewardRateModel
  now                    : Nat
deriving Repr, DecidableEq
def totalAssets (w : LendingWorld) : Nat := (w.fTokenSupply * w.tokenExchangePrice) / EXCHANGE_PRICES_PRECISION
def liquidityBalance (w : LendingWorld) : Nat := (w.liquidityRawPosition * w.liquidityExchangePrice) / EXCHANGE_PRICES_PRECISION
def calcNewPriceNoRewards (oldTokPrice oldLiqPrice newLiqPrice : Nat) : Nat :=
  let liqRet := ((newLiqPrice - oldLiqPrice) * RETURN_PERCENT_PRECISION) / oldLiqPrice
  oldTokPrice + (oldTokPrice * liqRet) / RETURN_PERCENT_PRECISION
inductive LendingAction where
  | deposit (amount : Nat) | mint (shares : Nat) | withdraw (assets : Nat)
  | redeem (shares : Nat) | updateRate (newLiqPrice : Nat) | rebalance (isRebalancer : Bool)
deriving Repr, DecidableEq
def isZeroTvlDivBrick (w : LendingWorld) : Bool :=
  decide (w.rewards.startTvl = 0 ∧ totalAssets w = 0 ∧ w.rewards.startTime > 0 ∧ w.now ≥ w.rewards.startTime)
def stepDeposit (w : LendingWorld) (amount : Nat) : RuntimeResult LendingWorld :=
  if isZeroTvlDivBrick w then .error ERR_MATH
  else if amount = 0 ∨ amount > w.userAssets then .error ERR_INSUFFICIENT
  else
    let rawDelta := (amount * EXCHANGE_PRICES_PRECISION) / w.liquidityExchangePrice
    let regAmt   := (rawDelta * w.liquidityExchangePrice) / EXCHANGE_PRICES_PRECISION
    let shares   := depositShares regAmt w.tokenExchangePrice
    if shares = 0 then .error ERR_INSUFFICIENT
    else .ok { w with fTokenSupply := w.fTokenSupply + shares, userShares := w.userShares + shares,
                      userAssets := w.userAssets - amount, liquidityRawPosition := w.liquidityRawPosition + rawDelta }
def stepMint (w : LendingWorld) (shares : Nat) : RuntimeResult LendingWorld :=
  stepDeposit w (previewMint shares w.tokenExchangePrice)
def stepWithdraw (w : LendingWorld) (assets : Nat) : RuntimeResult LendingWorld :=
  if isZeroTvlDivBrick w then .error ERR_MATH
  else if assets = 0 then .error ERR_INVALID_PARAMS
  else
    let burnShares := withdrawSharesBurn assets w.tokenExchangePrice
    let rawDelta   := divCeil (assets * EXCHANGE_PRICES_PRECISION) w.liquidityExchangePrice
    if burnShares > w.userShares ∨ burnShares > w.fTokenSupply then .error ERR_INSUFFICIENT
    else if rawDelta > w.liquidityRawPosition then .error ERR_INSUFFICIENT
    else .ok { w with fTokenSupply := w.fTokenSupply - burnShares, userShares := w.userShares - burnShares,
                      userAssets := w.userAssets + assets, liquidityRawPosition := w.liquidityRawPosition - rawDelta }
def stepRedeem (w : LendingWorld) (shares : Nat) : RuntimeResult LendingWorld :=
  stepWithdraw w (previewRedeem shares w.tokenExchangePrice)
def stepUpdateRate (w : LendingWorld) (newLiqPrice : Nat) : RuntimeResult LendingWorld :=
  if isZeroTvlDivBrick w then .error ERR_MATH
  else if newLiqPrice < w.liquidityExchangePrice then .error ERR_INVALID_PARAMS
  else .ok { w with tokenExchangePrice := calcNewPriceNoRewards w.tokenExchangePrice w.liquidityExchangePrice newLiqPrice,
                    liquidityExchangePrice := newLiqPrice, lastUpdateTimestamp := w.now }
def stepRebalance (w : LendingWorld) (isRebalancer : Bool) : RuntimeResult LendingWorld :=
  if !isRebalancer then .error ERR_ONLY_REBAL
  else if totalAssets w < liquidityBalance w then .error ERR_MATH
  else
    let rawDelta := divCeil ((totalAssets w - liquidityBalance w) * EXCHANGE_PRICES_PRECISION) w.liquidityExchangePrice
    .ok { w with liquidityRawPosition := w.liquidityRawPosition + rawDelta }
def stepLending (w : LendingWorld) (act : LendingAction) : RuntimeResult LendingWorld :=
  match act with
  | .deposit a => stepDeposit w a | .mint s => stepMint w s | .withdraw a => stepWithdraw w a
  | .redeem s => stepRedeem w s | .updateRate p => stepUpdateRate w p | .rebalance r => stepRebalance w r

/-- **COUNTEREXAMPLE 3 (Informational / Cross-Layer Rounding Drift Discovered by Lean 4)**:
    When `liquidityExchangePrice > tokenExchangePrice` (e.g., `1.5e12` vs `1.0e12`),
    `withdraw(10)` burns `10` jlTokens while `liquidity::supply_or_withdraw`
    (`user_supply_position.rs:202-207`) deducts `ceil(10 * 1e12 / 1.5e12) = 7` raw units
    (worth 10.5 assets), causing `totalAssets w' > liquidityBalance w'` (dust stays in liquidity,
    attacker gets 0 profit). -/
theorem counterexample_withdraw_cross_layer_rounding_drift :
    let w : LendingWorld := {
      tokenExchangePrice := EXCHANGE_PRICES_PRECISION, liquidityExchangePrice := 1500000000000,
      lastUpdateTimestamp := 1000, fTokenSupply := 150, userShares := 150, userAssets := 0,
      liquidityRawPosition := 100, now := 1000,
      rewards := { startTvl := 10, duration := 0, startTime := 0, yearlyReward := 0, nextDuration := 0, nextRewardAmount := 0 }
    }
    ∃ w', totalAssets w = liquidityBalance w ∧ stepWithdraw w 10 = .ok w' ∧
          totalAssets w' > liquidityBalance w' :=
  ⟨{ tokenExchangePrice := EXCHANGE_PRICES_PRECISION, liquidityExchangePrice := 1500000000000,
     lastUpdateTimestamp := 1000, fTokenSupply := 140, userShares := 140, userAssets := 10, liquidityRawPosition := 93, now := 1000,
     rewards := { startTvl := 10, duration := 0, startTime := 0, yearlyReward := 0, nextDuration := 0, nextRewardAmount := 0 } },
   rfl, rfl, by decide⟩

/-! ### 4. Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`) -/
def BaseInv (w : LendingWorld) : Prop :=
  w.tokenExchangePrice ≥ EXCHANGE_PRICES_PRECISION ∧
  w.liquidityExchangePrice ≥ EXCHANGE_PRICES_PRECISION ∧
  w.userShares ≤ w.fTokenSupply
def AlignedSolvencyInv (w : LendingWorld) : Prop :=
  BaseInv w ∧ w.tokenExchangePrice = w.liquidityExchangePrice ∧ w.fTokenSupply ≤ w.liquidityRawPosition
def attackerNetValue (w : LendingWorld) : Nat :=
  w.userAssets + previewRedeem w.userShares w.tokenExchangePrice
theorem stepDeposit_preserves_base {w w' : LendingWorld} {a : Nat}
    (hInv : BaseInv w) (hOk : stepDeposit w a = .ok w') :
    BaseInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  unfold stepDeposit at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hAmt, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨hTP, hLP, hUS⟩
  have hE : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hTPPos : w.tokenExchangePrice > 0 := Nat.lt_of_lt_of_le hE hTP
  let rawDelta := (a * EXCHANGE_PRICES_PRECISION) / w.liquidityExchangePrice
  let regAmt := (rawDelta * w.liquidityExchangePrice) / EXCHANGE_PRICES_PRECISION
  let shares := depositShares regAmt w.tokenExchangePrice
  have hRegLeRaw := Nat.div_mul_le_self (rawDelta * w.liquidityExchangePrice) EXCHANGE_PRICES_PRECISION
  have hRawLeA := Nat.div_mul_le_self (a * EXCHANGE_PRICES_PRECISION) w.liquidityExchangePrice
  have hRegLeA : regAmt ≤ a := Nat.le_of_mul_le_mul_right (Nat.le_trans hRegLeRaw hRawLeA) hE
  have hShPriceLeReg : shares * w.tokenExchangePrice ≤ regAmt * EXCHANGE_PRICES_PRECISION := by
    simp only [shares, depositShares, Nat.ne_of_gt hTPPos, ↓reduceIte]; exact Nat.div_mul_le_self _ w.tokenExchangePrice
  refine ⟨⟨hTP, hLP, by dsimp only; omega⟩, ?_⟩
  simp only [attackerNetValue, previewRedeem]
  have h1 : (w.userShares + shares) * w.tokenExchangePrice ≤
      w.userShares * w.tokenExchangePrice + a * EXCHANGE_PRICES_PRECISION := by
    rw [Nat.add_mul]; have := Nat.le_trans hShPriceLeReg (Nat.mul_le_mul_right EXCHANGE_PRICES_PRECISION hRegLeA); omega
  have h2 := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION) h1
  rw [Nat.add_mul_div_right _ _ hE] at h2
  change w.userAssets - a + ((w.userShares + shares) * w.tokenExchangePrice) / EXCHANGE_PRICES_PRECISION ≤
      w.userAssets + (w.userShares * w.tokenExchangePrice) / EXCHANGE_PRICES_PRECISION; omega
theorem stepWithdraw_preserves_base {w w' : LendingWorld} {a : Nat}
    (hInv : BaseInv w) (hOk : stepWithdraw w a = .ok w') :
    BaseInv w' ∧ attackerNetValue w' ≤ attackerNetValue w := by
  unfold stepWithdraw at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hB, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨hTP, hLP, hUS⟩
  have hE : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hTPPos : w.tokenExchangePrice > 0 := Nat.lt_of_lt_of_le hE hTP
  let burnShares := withdrawSharesBurn a w.tokenExchangePrice
  have hBurnGe : burnShares * w.tokenExchangePrice ≥ a * EXCHANGE_PRICES_PRECISION :=
    divCeil_mul_ge hTPPos
  refine ⟨⟨hTP, hLP, by dsimp only; omega⟩, ?_⟩
  simp only [attackerNetValue, previewRedeem]
  have hBLe : burnShares ≤ w.userShares := by omega
  have hMulLe := Nat.mul_le_mul_right w.tokenExchangePrice hBLe
  have h1 : (w.userShares - burnShares) * w.tokenExchangePrice + a * EXCHANGE_PRICES_PRECISION ≤
      w.userShares * w.tokenExchangePrice := by rw [Nat.sub_mul]; omega
  have h2 := Nat.div_le_div_right (c := EXCHANGE_PRICES_PRECISION) h1
  rw [Nat.add_mul_div_right _ _ hE] at h2
  change w.userAssets + a + ((w.userShares - burnShares) * w.tokenExchangePrice) / EXCHANGE_PRICES_PRECISION ≤
      w.userAssets + (w.userShares * w.tokenExchangePrice) / EXCHANGE_PRICES_PRECISION; omega
theorem stepDeposit_preserves_aligned {w w' : LendingWorld} {a : Nat}
    (hInv : AlignedSolvencyInv w) (hOk : stepDeposit w a = .ok w') : AlignedSolvencyInv w' := by
  have ⟨hBase', _⟩ := stepDeposit_preserves_base hInv.1 hOk
  unfold stepDeposit at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨⟨_, hLP, _⟩, hEq, hSol⟩
  have hE : EXCHANGE_PRICES_PRECISION > 0 := by decide
  have hLPPos : w.liquidityExchangePrice > 0 := Nat.lt_of_lt_of_le hE hLP
  let rawDelta := (a * EXCHANGE_PRICES_PRECISION) / w.liquidityExchangePrice
  let regAmt := (rawDelta * w.liquidityExchangePrice) / EXCHANGE_PRICES_PRECISION
  have hRegLe := Nat.div_mul_le_self (rawDelta * w.liquidityExchangePrice) EXCHANGE_PRICES_PRECISION
  have hShLe : depositShares regAmt w.tokenExchangePrice ≤ rawDelta := by
    simp only [depositShares, hEq, Nat.ne_of_gt hLPPos, ↓reduceIte]
    have h1 := Nat.div_le_div_right (c := w.liquidityExchangePrice) hRegLe
    rw [Nat.mul_div_cancel rawDelta hLPPos] at h1; exact h1
  exact ⟨hBase', hEq, Nat.add_le_add hSol hShLe⟩
theorem stepWithdraw_preserves_aligned {w w' : LendingWorld} {a : Nat}
    (hInv : AlignedSolvencyInv w) (hOk : stepWithdraw w a = .ok w') : AlignedSolvencyInv w' := by
  have ⟨hBase', _⟩ := stepWithdraw_preserves_base hInv.1 hOk
  unfold stepWithdraw at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨_, hEq, hSol⟩
  refine ⟨hBase', hEq, ?_⟩
  dsimp only; rw [withdrawSharesBurn, hEq]; omega
def isPermFixedPrice (a : LendingAction) : Bool :=
  match a with
  | .deposit _ | .mint _ | .withdraw _ | .redeem _ => true
  | .updateRate _ | .rebalance _ => false
def lendingEco (initP : LendingWorld → Prop) : DeFiEcosystem LendingWorld LendingAction := {
  sys := { init := initP, step := stepLending }, isPermissionless := fun a => isPermFixedPrice a = true
  netValue := fun _ w => attackerNetValue w, vaultBal := fun w _ => liquidityBalance w
  vaultLiabilities := fun w _ => totalAssets w
  maturedClaim := fun _ _ w => previewRedeem w.userShares w.tokenExchangePrice
  receivedValue := fun _ w w' => w'.userAssets - w.userAssets
}
def fixedPriceEco (initP : LendingWorld → Prop) : DeFiEcosystem LendingWorld LendingAction := {
  sys := { init := initP, step := fun w a => if isPermFixedPrice a then stepLending w a else .error ERR_INVALID_PARAMS }
  isPermissionless := fun a => isPermFixedPrice a = true
  netValue := fun _ w => attackerNetValue w, vaultBal := fun w _ => liquidityBalance w
  vaultLiabilities := fun w _ => totalAssets w
  maturedClaim := fun _ _ w => previewRedeem w.userShares w.tokenExchangePrice
  receivedValue := fun _ w w' => w'.userAssets - w.userAssets
}

/-- **LAW I (`NoRiskFreeExtraction`)**: Under fixed exchange prices, NO finite sequence of
    permissionless `deposit` / `mint` / `withdraw` / `redeem` calls can strictly increase
    the attacker's net value (`userAssets + previewRedeem userShares price`). -/
theorem lending_law1_no_risk_free_extraction (initP : LendingWorld → Prop)
    (hInit : ∀ w, initP w → BaseInv w) (attacker : Pubkey) :
    NoRiskFreeExtraction (lendingEco initP) attacker := by
  have hStepBase : ∀ w a w', BaseInv w → stepLending w a = .ok w' → BaseInv w' := by
    intro w a w' hI hS
    cases a with
    | deposit x    => exact (stepDeposit_preserves_base hI hS).1
    | mint s       => exact (stepDeposit_preserves_base hI hS).1
    | withdraw x   => exact (stepWithdraw_preserves_base hI hS).1
    | redeem s     => exact (stepWithdraw_preserves_base hI hS).1
    | updateRate p =>
        unfold stepLending stepUpdateRate at hS
        obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨hGe, hS⟩ := ite_err_eq_ok hS
        injection hS with hw'; subst hw'
        rcases hI with ⟨hTP, hLP, hUS⟩
        refine ⟨?_, ?_, hUS⟩
        · exact Nat.le_trans hTP (Nat.le_add_right _ _)
        · exact Nat.le_trans hLP (Nat.le_of_not_lt hGe)
    | rebalance r  =>
        unfold stepLending stepRebalance at hS
        obtain ⟨_, hS⟩ := ite_err_eq_ok hS; obtain ⟨_, hS⟩ := ite_err_eq_ok hS
        injection hS with hw'; subst hw'; exact hI
  apply noRiskFreeExtraction_of_step (lendingEco initP) BaseInv attacker
    (inductive_invariant _ BaseInv hInit hStepBase) hStepBase
  intro w a w' hI hPerm hS
  cases a with
  | deposit x    => exact (stepDeposit_preserves_base hI hS).2
  | mint s       => exact (stepDeposit_preserves_base hI hS).2
  | withdraw x   => exact (stepWithdraw_preserves_base hI hS).2
  | redeem s     => exact (stepWithdraw_preserves_base hI hS).2
  | updateRate _ => simp [lendingEco, isPermFixedPrice] at hPerm
  | rebalance _  => simp [lendingEco, isPermFixedPrice] at hPerm
theorem fixedPriceStep_preserves_aligned (initP : LendingWorld → Prop) {w w' : LendingWorld} {a : LendingAction}
    (hI : AlignedSolvencyInv w) (hS : (fixedPriceEco initP).sys.step w a = .ok w') :
    AlignedSolvencyInv w' := by
  cases a with
  | deposit _    => simp [fixedPriceEco, isPermFixedPrice, stepLending] at hS; exact stepDeposit_preserves_aligned hI hS
  | mint _       => simp [fixedPriceEco, isPermFixedPrice, stepLending] at hS; exact stepDeposit_preserves_aligned hI hS
  | withdraw _   => simp [fixedPriceEco, isPermFixedPrice, stepLending] at hS; exact stepWithdraw_preserves_aligned hI hS
  | redeem _     => simp [fixedPriceEco, isPermFixedPrice, stepLending] at hS; exact stepWithdraw_preserves_aligned hI hS
  | updateRate _ => simp [fixedPriceEco, isPermFixedPrice] at hS
  | rebalance _  => simp [fixedPriceEco, isPermFixedPrice] at hS

/-- **LAW II (`GlobalVaultSolvency`)**: In the aligned-price permissionless lending ecosystem,
    `liquidityBalance w ≥ totalAssets w` holds in every reachable state. -/
theorem lending_law2_global_vault_solvency (initP : LendingWorld → Prop)
    (hInit : ∀ w, initP w → AlignedSolvencyInv w) :
    GlobalVaultSolvency (fixedPriceEco initP) := by
  apply globalVaultSolvency_of_inv (fixedPriceEco initP) AlignedSolvencyInv hInit
    (fun _ _ _ => fixedPriceStep_preserves_aligned initP)
  intro w _ hI; rcases hI with ⟨_, hEq, hSol⟩
  simp only [fixedPriceEco, liquidityBalance, totalAssets, hEq]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hSol)

/-- **LAW III (`VaultLiveness`)**: Under `AlignedSolvencyInv` and `startTvl > 0` (avoiding
    Counterexample 1), every user with `maturedClaim > 0` has a succeeding permissionless
    `redeem(userShares)` delivering exact `maturedClaim`. -/
theorem lending_law3_vault_liveness (initP : LendingWorld → Prop)
    (hInit : ∀ w, initP w → AlignedSolvencyInv w) :
    VaultLiveness (fixedPriceEco initP) (fun w => w.rewards.startTvl > 0) := by
  apply vaultLiveness_of_inv (fixedPriceEco initP) AlignedSolvencyInv (fun w => w.rewards.startTvl > 0) hInit
    (fun _ _ _ => fixedPriceStep_preserves_aligned initP)
  intro w _ _ hI hUnp hPos
  rcases hI with ⟨⟨hTP, _, hUS⟩, hEq, hSol⟩
  simp only [fixedPriceEco] at hPos ⊢
  have hExact := redeem_exact_burn_when_price_ge_prec (shares := w.userShares) hTP
  have hAOutNe : previewRedeem w.userShares w.tokenExchangePrice ≠ 0 := Nat.ne_of_gt hPos
  have hStartNe : w.rewards.startTvl ≠ 0 := Nat.ne_of_gt hUnp
  refine ⟨.redeem w.userShares,
    { w with fTokenSupply := w.fTokenSupply - w.userShares, userShares := 0,
             userAssets := w.userAssets + previewRedeem w.userShares w.tokenExchangePrice,
             liquidityRawPosition := w.liquidityRawPosition - w.userShares },
    rfl, ?_, by dsimp only; omega⟩
  simp only [isPermFixedPrice, ↓reduceIte, stepLending, stepRedeem, stepWithdraw]
  have hG1 : isZeroTvlDivBrick w = false := by
    simp only [isZeroTvlDivBrick, decide_eq_false_iff_not]; exact fun h => hStartNe h.1
  have hRawEq : divCeil (previewRedeem w.userShares w.tokenExchangePrice * EXCHANGE_PRICES_PRECISION)
      w.liquidityExchangePrice = w.userShares := by rw [← hEq]; exact hExact
  have hG2 : ¬(w.userShares > w.userShares ∨ w.userShares > w.fTokenSupply) := by omega
  have hG3 : ¬(w.userShares > w.liquidityRawPosition) := by omega
  simp only [hG1, Bool.false_eq_true, hAOutNe, hExact, hRawEq, hG2, hG3, ↓reduceIte, Nat.sub_self]

end Solana.Protocols.JupiterLend.Lending
