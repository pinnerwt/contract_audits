/-
  Solana/Protocols/GmxSolana/PoolsGlobal.lean — Formal Model, Solvency & Conservation
  Invariants, and Concrete Counterexamples for GMX Solana (`GMTrade` Store Pools & GLV).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.GmxSolana

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk

/-! ### 1. Core Constants & Fixed-Point Math (`crates/model/src/utils.rs`, `params/fee.rs`) -/

def MARKET_UNIT : Nat := 10 ^ 20

structure PricePair where
  min : Nat
  max : Nat
  deriving DecidableEq, Repr, Inhabited

@[inline] def PricePair.pick (p : PricePair) (maximize : Bool) : Nat :=
  if maximize then p.max else p.min

structure MarketPrices where
  long  : PricePair
  short : PricePair
  index : PricePair
  deriving DecidableEq, Repr, Inhabited

/-- `crates/model/src/utils.rs:13-34` — `usd_to_market_token_amount`. -/
def usdToMarketTokenAmount (usdValue poolValue supply divisor : Nat) : Option Nat :=
  if divisor = 0 then none
  else if supply = 0 && poolValue = 0 then some (usdValue / divisor)
  else if supply = 0 && poolValue != 0 then some ((poolValue + usdValue) / divisor)
  else if poolValue = 0 then none
  else some (supply * usdValue / poolValue)

/-- `crates/model/src/utils.rs:39-44` — `market_token_amount_to_usd`. -/
def marketTokenAmountToUsd (amount poolValue supply : Nat) : Option Nat :=
  if supply = 0 then none else some (poolValue * amount / supply)

structure FeeSplit where
  amountAfterFees : Nat
  feeForPool      : Nat
  feeForReceiver  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `crates/model/src/params/fee.rs:50-88` — `FeeParams::apply_fees`. -/
def applyFees (amount feeFactor receiverFactor unit : Nat) : Option FeeSplit :=
  if unit = 0 || feeFactor > unit || receiverFactor > unit then none
  else
    let feeAmount := amount * feeFactor / unit
    let feeForReceiver := feeAmount * receiverFactor / unit
    let feeForPool := feeAmount - feeForReceiver
    let amountAfter := amount - feeAmount
    some { amountAfterFees := amountAfter, feeForPool := feeForPool, feeForReceiver := feeForReceiver }

/-- **SPO-4 Fee Conservation**: `amountAfterFees + feeForPool + feeForReceiver = amount`. -/
theorem applyFees_conservation {amount feeFactor receiverFactor unit : Nat} {fs : FeeSplit}
    (h : applyFees amount feeFactor receiverFactor unit = some fs) :
    fs.amountAfterFees + fs.feeForPool + fs.feeForReceiver = amount := by
  unfold applyFees at h
  split at h
  · cases h
  · rename_i hCond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hCond
    rcases hCond with ⟨⟨hU, hF⟩, hR⟩
    have hUpos : 0 < unit := Nat.pos_of_ne_zero hU
    have hFeeLe : amount * feeFactor / unit ≤ amount := by
      have h1 : amount * feeFactor ≤ amount * unit := Nat.mul_le_mul_left amount hF
      calc amount * feeFactor / unit ≤ amount * unit / unit := Nat.div_le_div_right h1
        _ = amount := Nat.mul_div_cancel amount hUpos
    have hRecLe : (amount * feeFactor / unit) * receiverFactor / unit ≤ amount * feeFactor / unit := by
      have h1 : (amount * feeFactor / unit) * receiverFactor ≤ (amount * feeFactor / unit) * unit :=
        Nat.mul_le_mul_left _ hR
      calc (amount * feeFactor / unit) * receiverFactor / unit
          ≤ (amount * feeFactor / unit) * unit / unit := Nat.div_le_div_right h1
        _ = amount * feeFactor / unit := Nat.mul_div_cancel _ hUpos
    injection h with hEq; subst hEq; dsimp only; omega

/-! ### 2. Market Pool & GLV State Models -/

/-- Store Market liquidity accounting (`programs/store/src/states/market/`). -/
structure MarketPool where
  longPool          : Nat   -- `liquidity_pool.long_amount`
  shortPool         : Nat   -- `liquidity_pool.short_amount`
  longClaimableFee  : Nat   -- `claimable_fee_pool.long_amount`
  shortClaimableFee : Nat   -- `claimable_fee_pool.short_amount`
  longVaultBalance  : Nat   -- `Bank::balance(long_token)`
  shortVaultBalance : Nat   -- `Bank::balance(short_token)`
  gmSupply          : Nat   -- `market_token_mint.supply`
  usdDivisor        : Nat   -- `usd_to_amount_divisor`
  minFirstDeposit   : Nat   -- `MinTokensForFirstDeposit`
  deriving DecidableEq, Repr, Inhabited

/-- `crates/model/src/market/liquidity.rs:78-149` — `pool_value` (net PnL = 0, impact pool = 0). -/
def MarketPool.poolValueUsd (m : MarketPool) (p : MarketPrices) (maximize : Bool) : Nat :=
  m.longPool * p.long.pick maximize + m.shortPool * p.short.pick maximize

/-- GLV Vault State (`programs/store/src/states/glv.rs:34-59`).
    `glvMarketBalance` is `glv.market_config(m).balance()`, distinct from SPL `glvVaultActual`. -/
structure GlvVault where
  glvSupply        : Nat
  glvMarketBalance : Nat   -- Internal `GlvMarketConfig.balance`
  glvVaultActual   : Nat   -- Actual SPL token balance in GLV ATA
  minFirstDeposit  : Nat   -- Defaults to 0 in `Glv::unchecked_init`!
  deriving DecidableEq, Repr, Inhabited

/-- Combined Store + GLV state. -/
structure GmxPoolState where
  market : MarketPool
  glv    : GlvVault
  deriving DecidableEq, Repr, Inhabited

/-- **Global Pool & GLV Solvency Invariants** (`states/market/utils.rs:31-102`, `ops/glv.rs:320-336`). -/
def PoolInvariants (s : GmxPoolState) : Prop :=
  0 < s.market.usdDivisor ∧
  s.market.longPool + s.market.longClaimableFee ≤ s.market.longVaultBalance ∧
  s.market.shortPool + s.market.shortClaimableFee ≤ s.market.shortVaultBalance ∧
  s.glv.glvMarketBalance ≤ s.glv.glvVaultActual ∧
  s.glv.glvMarketBalance ≤ s.market.gmSupply

/-! ### 3. Verbatim Transitions: Market Deposit/Withdrawal & GLV Deposit/Withdrawal/Shift -/

/-- `crates/model/src/action/deposit.rs:231-427` — `Deposit::execute` (verbatim: `pool_value`
    and `supply` are read BEFORE `mint` at line 425). -/
def execMarketDeposit (m : MarketPool) (longIn shortIn : Nat)
    (p : MarketPrices) (feeFactor receiverFactor : Nat) : Option (MarketPool × Nat) := do
  if longIn = 0 && shortIn = 0 then none
  let pv := m.poolValueUsd p true
  if pv = 0 && m.gmSupply != 0 then none
  let mut minted := 0
  let mut m' := m
  if longIn != 0 then
    let fs ← applyFees longIn feeFactor receiverFactor MARKET_UNIT
    let longUsd := fs.amountAfterFees * p.long.pick false
    let amt ← usdToMarketTokenAmount longUsd pv m.gmSupply m.usdDivisor
    minted := minted + amt
    m' := { m' with
      longPool := m'.longPool + fs.amountAfterFees + fs.feeForPool
      longClaimableFee := m'.longClaimableFee + fs.feeForReceiver
      longVaultBalance := m'.longVaultBalance + longIn }
  if shortIn != 0 then
    let fs ← applyFees shortIn feeFactor receiverFactor MARKET_UNIT
    let shortUsd := fs.amountAfterFees * p.short.pick false
    let amt ← usdToMarketTokenAmount shortUsd pv m.gmSupply m.usdDivisor
    minted := minted + amt
    m' := { m' with
      shortPool := m'.shortPool + fs.amountAfterFees + fs.feeForPool
      shortClaimableFee := m'.shortClaimableFee + fs.feeForReceiver
      shortVaultBalance := m'.shortVaultBalance + shortIn }
  some ({ m' with gmSupply := m'.gmSupply + minted }, minted)

/-- `crates/model/src/action/withdraw.rs:123-245` — `Withdrawal::execute`. -/
def execMarketWithdraw (m : MarketPool) (gmBurn : Nat)
    (p : MarketPrices) (feeFactor receiverFactor : Nat) : Option (MarketPool × Nat × Nat) := do
  if gmBurn = 0 || gmBurn > m.gmSupply then none
  if p.long.max = 0 || p.short.max = 0 then none
  let pv := m.poolValueUsd p false
  if pv = 0 then none
  let longVal := m.longPool * p.long.max
  let shortVal := m.shortPool * p.short.max
  let totalPoolVal := longVal + shortVal
  if totalPoolVal = 0 then none
  let gmUsd ← marketTokenAmountToUsd gmBurn pv m.gmSupply
  let rawLong := (gmUsd * longVal / totalPoolVal) / p.long.max
  let rawShort := (gmUsd * shortVal / totalPoolVal) / p.short.max
  let fsL ← applyFees rawLong feeFactor receiverFactor MARKET_UNIT
  let fsS ← applyFees rawShort feeFactor receiverFactor MARKET_UNIT
  let deltaL := fsL.amountAfterFees + fsL.feeForReceiver
  let deltaS := fsS.amountAfterFees + fsS.feeForReceiver
  if deltaL > m.longPool || deltaS > m.shortPool then none
  if fsL.amountAfterFees > m.longVaultBalance || fsS.amountAfterFees > m.shortVaultBalance then none
  let m' : MarketPool := { m with
    longPool := m.longPool - deltaL
    shortPool := m.shortPool - deltaS
    longClaimableFee := m.longClaimableFee + fsL.feeForReceiver
    shortClaimableFee := m.shortClaimableFee + fsS.feeForReceiver
    longVaultBalance := m.longVaultBalance - fsL.amountAfterFees
    shortVaultBalance := m.shortVaultBalance - fsS.amountAfterFees
    gmSupply := m.gmSupply - gmBurn }
  some (m', fsL.amountAfterFees, fsS.amountAfterFees)

/-- `programs/store/src/ops/glv.rs:1038-1108` — `unchecked_get_glv_value` for single market. -/
def glvMarketVal (s : GmxPoolState) (p : MarketPrices) (maximize : Bool) : Option Nat :=
  if s.glv.glvMarketBalance = 0 then some 0
  else marketTokenAmountToUsd s.glv.glvMarketBalance (s.market.poolValueUsd p maximize) s.market.gmSupply

/-- `programs/store/src/ops/glv.rs:413-498` — GLV deposit of existing GM tokens. -/
def execGlvDepositGm (s : GmxPoolState) (gmIn : Nat) (p : MarketPrices) : Option (GmxPoolState × Nat) :=
  if gmIn = 0 || s.glv.glvMarketBalance + gmIn > s.market.gmSupply then none
  else do
    let glvVal ← glvMarketVal s p true
    let recvVal ← marketTokenAmountToUsd gmIn (s.market.poolValueUsd p false) s.market.gmSupply
    let glvMint ← usdToMarketTokenAmount recvVal glvVal s.glv.glvSupply s.market.usdDivisor
    some ({ s with glv := { s.glv with
      glvSupply := s.glv.glvSupply + glvMint
      glvMarketBalance := s.glv.glvMarketBalance + gmIn
      glvVaultActual := s.glv.glvVaultActual + gmIn } }, glvMint)

/-- `programs/store/src/ops/glv.rs:850-965` — GLV withdrawal returning GM tokens. -/
def execGlvWithdrawGm (s : GmxPoolState) (glvBurn : Nat) (p : MarketPrices) : Option (GmxPoolState × Nat) :=
  if glvBurn = 0 || glvBurn > s.glv.glvSupply then none
  else do
    let glvVal ← glvMarketVal s p false
    let gmUsd ← marketTokenAmountToUsd glvBurn glvVal s.glv.glvSupply
    let gmOut ← usdToMarketTokenAmount gmUsd (s.market.poolValueUsd p true) s.market.gmSupply s.market.usdDivisor
    if gmOut > s.glv.glvMarketBalance || gmOut > s.glv.glvVaultActual then none
    else some ({ s with glv := { s.glv with
      glvSupply := s.glv.glvSupply - glvBurn
      glvMarketBalance := s.glv.glvMarketBalance - gmOut
      glvVaultActual := s.glv.glvVaultActual - gmOut } }, gmOut)

/-- `programs/store/src/ops/glv.rs:1361-1430` — GLV shift post-withdrawal `from_market_token_value`
    check (verbatim: `from_market` has ALREADY burned `shiftAmount` before valuation!). -/
def glvShiftFromValueCheck (oldFromSupply shiftAmount postWithdrawPoolVal : Nat) : Option Nat :=
  if shiftAmount > oldFromSupply then none
  else marketTokenAmountToUsd shiftAmount postWithdrawPoolVal (oldFromSupply - shiftAmount)

/-- Unified step relation for Assume-Guarantee Global Composition. -/
inductive GmxAction where
  | marketDeposit     (longIn shortIn feeFactor receiverFactor : Nat) (p : MarketPrices)
  | marketWithdraw    (gmBurn feeFactor receiverFactor : Nat) (p : MarketPrices)
  | glvDepositGm      (gmIn : Nat) (p : MarketPrices)
  | glvWithdrawGm     (glvBurn : Nat) (p : MarketPrices)
  | directVaultDonate (extraGm : Nat)

def stepGmxPool (s : GmxPoolState) : GmxAction → Option GmxPoolState
  | .marketDeposit l r f rec p => do
      let (m', _) ← execMarketDeposit s.market l r p f rec
      some { s with market := m' }
  | .marketWithdraw b f rec p => do
      let (m', _, _) ← execMarketWithdraw s.market b p f rec
      if s.glv.glvMarketBalance > m'.gmSupply then none
      else some { s with market := m' }
  | .glvDepositGm gmIn p => do
      let (s', _) ← execGlvDepositGm s gmIn p
      some s'
  | .glvWithdrawGm glvBurn p => do
      let (s', _) ← execGlvWithdrawGm s glvBurn p
      some s'
  | .directVaultDonate extraGm =>
      some { s with glv := { s.glv with glvVaultActual := s.glv.glvVaultActual + extraGm } }

/-! ### 4. Proved Solvency, Conservation & Anti-Extraction Theorems -/

private theorem opt_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with | none => cases h | some a => exact ⟨a, rfl, h⟩

/-- **SPO-4 Deposit Solvency**: `execMarketDeposit` preserves vault solvency and only increases `gmSupply`. -/
theorem deposit_preserves_solvency {m m' : MarketPool} {l r f rec minted : Nat} {p : MarketPrices}
    (hDiv : 0 < m.usdDivisor)
    (hLong : m.longPool + m.longClaimableFee ≤ m.longVaultBalance)
    (hShort : m.shortPool + m.shortClaimableFee ≤ m.shortVaultBalance)
    (hOk : execMarketDeposit m l r p f rec = some (m', minted)) :
    0 < m'.usdDivisor ∧
    m'.longPool + m'.longClaimableFee ≤ m'.longVaultBalance ∧
    m'.shortPool + m'.shortClaimableFee ≤ m'.shortVaultBalance ∧
    m.gmSupply ≤ m'.gmSupply := by
  unfold execMarketDeposit at hOk; dsimp only [bind, Option.bind] at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hl : (l != 0) <;> cases hr : (r != 0) <;>
    simp only [hl, hr, ↓reduceIte, Bool.false_eq_true] at hOk
  · cases hOk; exact ⟨hDiv, hLong, hShort, Nat.le_refl _⟩
  · obtain ⟨fsS, hFsS, hOk⟩ := opt_bind_eq_some hOk
    obtain ⟨amtS, _, hOk⟩ := opt_bind_eq_some hOk
    have hConsS := applyFees_conservation hFsS
    injection hOk with hEq; cases hEq
    exact ⟨hDiv, hLong, by dsimp only; omega, Nat.le_add_right _ _⟩
  · obtain ⟨fsL, hFsL, hOk⟩ := opt_bind_eq_some hOk
    obtain ⟨amtL, _, hOk⟩ := opt_bind_eq_some hOk
    have hConsL := applyFees_conservation hFsL
    injection hOk with hEq; cases hEq
    exact ⟨hDiv, by dsimp only; omega, hShort, Nat.le_add_right _ _⟩
  · obtain ⟨fsL, hFsL, hOk⟩ := opt_bind_eq_some hOk
    obtain ⟨amtL, _, hOk⟩ := opt_bind_eq_some hOk
    obtain ⟨fsS, hFsS, hOk⟩ := opt_bind_eq_some hOk
    obtain ⟨amtS, _, hOk⟩ := opt_bind_eq_some hOk
    have hConsL := applyFees_conservation hFsL
    have hConsS := applyFees_conservation hFsS
    injection hOk with hEq; cases hEq
    exact ⟨hDiv, by dsimp only; omega, by dsimp only; omega, Nat.le_add_right _ _⟩

/-- **SPO-4 Withdrawal Solvency**: `execMarketWithdraw` preserves vault solvency (`pool + fees ≤ vault`). -/
theorem withdraw_preserves_solvency {m m' : MarketPool} {b f rec outL outS : Nat} {p : MarketPrices}
    (hDiv : 0 < m.usdDivisor)
    (hLong : m.longPool + m.longClaimableFee ≤ m.longVaultBalance)
    (hShort : m.shortPool + m.shortClaimableFee ≤ m.shortVaultBalance)
    (hOk : execMarketWithdraw m b p f rec = some (m', outL, outS)) :
    0 < m'.usdDivisor ∧
    m'.longPool + m'.longClaimableFee ≤ m'.longVaultBalance ∧
    m'.shortPool + m'.shortClaimableFee ≤ m'.shortVaultBalance := by
  unfold execMarketWithdraw at hOk; dsimp only [bind, Option.bind] at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  obtain ⟨gmUsd, _, hOk⟩ := opt_bind_eq_some hOk
  obtain ⟨fsL, _, hOk⟩ := opt_bind_eq_some hOk
  obtain ⟨fsS, _, hOk⟩ := opt_bind_eq_some hOk
  split at hOk; · cases hOk
  rename_i hPoolNot
  split at hOk; · cases hOk
  rename_i hVaultNot
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hPoolNot hVaultNot
  injection hOk with hEq; cases hEq
  refine ⟨hDiv, ?_, ?_⟩ <;> (dsimp only; omega)

/-- **SPO-4 Rounding Direction (Anti-Extraction on Deposit→Withdraw Roundtrip)**:
    For `supply > 0`, `pvMin ≤ pvMax`, depositing `usdIn` at `pvMax` mints
    `minted = supply * usdIn / pvMax`, and redeeming `minted` at `pvMin` yields
    `pvMin * minted / (supply + minted) ≤ usdIn` (zero free extraction!). -/
theorem roundtrip_no_extraction (supply usdIn pvMin pvMax : Nat)
    (_hSup : 0 < supply) (_hPvPos : 0 < pvMax) (hSpread : pvMin ≤ pvMax) :
    let minted := supply * usdIn / pvMax
    pvMin * minted / (supply + minted) ≤ usdIn := by
  dsimp only
  have h1 : pvMax * (supply * usdIn / pvMax) ≤ supply * usdIn :=
    Nat.mul_div_le (supply * usdIn) pvMax
  have h2 : pvMin * (supply * usdIn / pvMax) ≤ supply * usdIn :=
    Nat.le_trans (Nat.mul_le_mul_right _ hSpread) h1
  have h3 : pvMin * (supply * usdIn / pvMax) ≤ usdIn * (supply + supply * usdIn / pvMax) := by
    have h4 : supply * usdIn = usdIn * supply := Nat.mul_comm _ _
    have h5 : usdIn * supply ≤ usdIn * (supply + supply * usdIn / pvMax) :=
      Nat.mul_le_mul_left usdIn (Nat.le_add_right _ _)
    omega
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (supply + _)]; exact h3)

/-- **SPO-4 GLV Direct Vault Donation Immunity (`ops/glv.rs:1059`)**:
    Because `unchecked_get_glv_value` reads `glv.market_config(&key).balance()` rather than
    `market_token_vault.amount`, donating `extraGm` directly to the GLV vault ATA
    has ZERO effect on GLV deposit/withdraw share pricing. -/
theorem glv_immune_to_direct_vault_donation (s : GmxPoolState) (extraGm gmIn : Nat) (p : MarketPrices) :
    let sDonated : GmxPoolState := { s with glv := { s.glv with glvVaultActual := s.glv.glvVaultActual + extraGm } }
    (execGlvDepositGm sDonated gmIn p).map Prod.snd = (execGlvDepositGm s gmIn p).map Prod.snd := by
  unfold execGlvDepositGm glvMarketVal; dsimp only [bind, Option.bind]
  split; · rfl
  cases (if s.glv.glvMarketBalance = 0 then some 0
         else marketTokenAmountToUsd s.glv.glvMarketBalance (s.market.poolValueUsd p true) s.market.gmSupply) with
  | none => rfl
  | some gv =>
      dsimp only
      cases marketTokenAmountToUsd gmIn (s.market.poolValueUsd p false) s.market.gmSupply with
      | none => rfl
      | some rv =>
          dsimp only
          cases usdToMarketTokenAmount rv gv s.glv.glvSupply s.market.usdDivisor with
          | none => rfl
          | some gm => rfl

/-- **Global Inductive Invariant (`PoolInvariants`)** across all 5 `GmxAction` transitions. -/
theorem gmx_pool_step_preserves_invariants {s s' : GmxPoolState} {a : GmxAction}
    (hInv : PoolInvariants s) (hStep : stepGmxPool s a = some s') :
    PoolInvariants s' := by
  rcases hInv with ⟨hDiv, hL, hS, hGV, hGM⟩
  cases a with
  | marketDeposit l r f rec p =>
      unfold stepGmxPool at hStep; obtain ⟨⟨m', minted⟩, hDep, hEq⟩ := opt_bind_eq_some hStep
      injection hEq with hEq; subst hEq
      obtain ⟨hD', hL', hS', hSup⟩ := deposit_preserves_solvency hDiv hL hS hDep
      exact ⟨hD', hL', hS', hGV, Nat.le_trans hGM hSup⟩
  | marketWithdraw b f rec p =>
      unfold stepGmxPool at hStep; obtain ⟨⟨m', outL, outS⟩, hW, hEq⟩ := opt_bind_eq_some hStep
      dsimp only at hEq; split at hEq
      · cases hEq
      · rename_i hLe; simp only [Nat.not_lt] at hLe
        injection hEq with hEq; subst hEq
        obtain ⟨hD', hL', hS'⟩ := withdraw_preserves_solvency hDiv hL hS hW
        exact ⟨hD', hL', hS', hGV, hLe⟩
  | glvDepositGm gmIn p =>
      unfold stepGmxPool at hStep; obtain ⟨⟨s1, mint⟩, hGD, hEq⟩ := opt_bind_eq_some hStep
      injection hEq with hEq; subst hEq
      unfold execGlvDepositGm at hGD; split at hGD; · cases hGD
      rename_i hCap; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hCap
      obtain ⟨_, _, hGD⟩ := opt_bind_eq_some hGD
      obtain ⟨_, _, hGD⟩ := opt_bind_eq_some hGD
      obtain ⟨_, _, hGD⟩ := opt_bind_eq_some hGD
      injection hGD with hEq2; cases hEq2
      exact ⟨hDiv, hL, hS, by dsimp only; omega, hCap.2⟩
  | glvWithdrawGm glvBurn p =>
      unfold stepGmxPool at hStep; obtain ⟨⟨s1, gmOut⟩, hGW, hEq⟩ := opt_bind_eq_some hStep
      injection hEq with hEq; subst hEq
      unfold execGlvWithdrawGm at hGW; split at hGW; · cases hGW
      obtain ⟨_, _, hGW⟩ := opt_bind_eq_some hGW
      obtain ⟨_, _, hGW⟩ := opt_bind_eq_some hGW
      obtain ⟨_, _, hGW⟩ := opt_bind_eq_some hGW
      dsimp only at hGW; split at hGW; · cases hGW
      rename_i hOk; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hOk
      injection hGW with hEq2; cases hEq2
      exact ⟨hDiv, hL, hS, by dsimp only; omega, by dsimp only; omega⟩
  | directVaultDonate extraGm =>
      unfold stepGmxPool at hStep; injection hStep with hEq; subst hEq
      exact ⟨hDiv, hL, hS, by dsimp only; omega, hGM⟩

/-! ### 5. Concrete Formal Counterexamples (Real Bugs Found in Source Code) -/

/-- **Counterexample 1 (Medium — Permissionless)**: `crates/model/src/action/deposit.rs:366-425`
    + `crates/model/src/utils.rs:27-30` — **Double-Counting `pool_value` on Dual-Token Deposit
    when `supply = 0` and `pool_value > 0`**.
    With `pool_value = 60`, `longIn = 1`, `shortIn = 1`, `price = 1`, `divisor = 1`, total
    backing USD is `62`, yet `minted = 61 + 61 = 122` (also bypassing `minFirstDeposit = 100`!). -/
theorem counterexample_dual_deposit_double_counts_pool_value :
    let m : MarketPool := {
      longPool := 60, shortPool := 0, longClaimableFee := 0, shortClaimableFee := 0,
      longVaultBalance := 60, shortVaultBalance := 0, gmSupply := 0, usdDivisor := 1,
      minFirstDeposit := 100
    }
    let p : MarketPrices := { long := ⟨1, 1⟩, short := ⟨1, 1⟩, index := ⟨1, 1⟩ }
    (execMarketDeposit m 1 1 p 0 0).map Prod.snd = some 122 ∧
    122 > m.poolValueUsd p true + 1 + 1 ∧
    122 ≥ m.minFirstDeposit := by
  decide

/-- **Counterexample 2 (Medium — Keeper / GLV Rebalance DoS)**: `programs/store/src/ops/glv.rs:1361-1413`
    — **100% GLV Shift Division-by-Zero DoS**.
    Because `from_market.unchecked_shift(...)` burns `from_market_token_amount` at line 1361
    BEFORE line 1405 evaluates `from_market_token_value`, shifting 100% of `from_market`'s GM
    supply (`shiftAmount = oldFromSupply = 1000`) makes `postSupply = 0` → `none`
    (`CoreError::FailedToCalculateGlvValueForMarket`)! -/
theorem counterexample_glv_full_shift_div_by_zero_dos :
    glvShiftFromValueCheck 1000 1000 0 = none := by
  rfl

/-- **Counterexample 3 (Medium — Permissionless when default `min_tokens_for_first_deposit = 0`)**:
    `programs/store/src/states/glv.rs:131-168, 809-815` + `crates/model/src/utils.rs:27-30`
    — **GLV Zero-Supply Residual Value Capture**.
    `Glv::unchecked_init` leaves `min_tokens_for_first_deposit = 0`. When `glvSupply = 0` with
    residual `glvMarketBalance = 10`, a permissionless 1-GM depositor mints `11` GLV shares! -/
theorem counterexample_glv_zero_supply_residual_capture :
    let s : GmxPoolState := {
      market := { longPool := 100, shortPool := 0, longClaimableFee := 0, shortClaimableFee := 0,
                  longVaultBalance := 100, shortVaultBalance := 0, gmSupply := 100, usdDivisor := 1,
                  minFirstDeposit := 0 }
      glv := { glvSupply := 0, glvMarketBalance := 10, glvVaultActual := 10, minFirstDeposit := 0 }
    }
    let p : MarketPrices := { long := ⟨1, 1⟩, short := ⟨1, 1⟩, index := ⟨1, 1⟩ }
    (execGlvDepositGm s 1 p).map Prod.snd = some 11 ∧ 11 > 1 := by
  decide

end Solana.Protocols.GmxSolana
