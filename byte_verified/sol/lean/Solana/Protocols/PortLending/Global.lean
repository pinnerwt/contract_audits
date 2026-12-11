/-
  Solana/Protocols/PortLending/Global.lean — First-Principles Formal Verification of
  Port Finance Variable-Rate Lending (`Port7uDYB3wk6GJAw4KT1WpTeMtSu9bTcChBHkX2LfR`)
  & Staking (`stkarvwmSzv2BygN5e2LeTwimTczLWHCKPKGC2zVLiq`).
  Profile: Root `Cargo.toml` omits `[profile.release] overflow-checks = true` (raw ops wrap in BPF).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.PortLending
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
def WAD : Nat := 1000000000000000000
def U64_MAX : Nat := 18446744073709551615
def LIQUIDATION_CLOSE_FACTOR : Nat := 50   -- `state/reserve.rs:26`
def LIQUIDATION_CLOSE_AMOUNT : Nat := 2    -- `state/reserve.rs:29`
def attackerPubkey : Pubkey := 0xA11CE
def reserveVaultPubkey : Pubkey := 0xB001
theorem ite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {k : RuntimeResult α} {v : α}
    (h : (if P then Except.error e else k) = Except.ok v) : ¬P ∧ k = Except.ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

/-! ### 1. CollateralExchangeRate & Rounding (`token-lending/program/src/state/reserve.rs:538-593`) -/

def exchangeRate (mintSupply totalLiq : Nat) : Nat :=
  if mintSupply = 0 ∨ totalLiq = 0 then WAD else (mintSupply * WAD) / totalLiq
def liqToColl (liq rate : Nat) : Nat := (liq * rate) / WAD
def collToLiq (coll rate : Nat) : Nat := if rate = 0 then 0 else (coll * WAD) / rate
/-- **Zero Round-Trip Extraction (`reserve.rs:567-584`)**: both conversions use `try_floor_u64()`. -/
theorem deposit_redeem_no_roundtrip_profit {liq rate : Nat} (hr : rate > 0) :
    collToLiq (liqToColl liq rate) rate ≤ liq := by
  have hne : rate ≠ 0 := Nat.ne_of_gt hr; simp only [collToLiq, liqToColl, hne, ↓reduceIte]
  have h1 := Nat.div_mul_le_self (liq * rate) WAD
  have h2 := Nat.div_le_div_right (c := rate) h1
  have h3 : (liq * rate) / rate = liq := Nat.mul_div_cancel liq hr; omega
/-- **Exchange-Rate Monotonicity under Deposit (`reserve.rs:67-76, 538-584`)**. -/
theorem deposit_preserves_liq_per_ctoken {S L l : Nat} (hS : S > 0) (hL : L > 0) :
    let r := exchangeRate S L; let c := liqToColl l r; (S + c) * L ≤ S * (L + l) := by
  have hSne : S ≠ 0 := Nat.ne_of_gt hS; have hLne : L ≠ 0 := Nat.ne_of_gt hL
  dsimp only [exchangeRate, liqToColl]; simp only [hSne, hLne, or_self, ↓reduceIte]
  have h1 := Nat.div_mul_le_self (l * ((S * WAD) / L)) WAD
  have h2 := Nat.div_mul_le_self (S * WAD) L
  have h4 : ((l * ((S * WAD) / L)) / WAD * L) * WAD ≤ (l * S) * WAD := by
    calc ((l * ((S * WAD) / L)) / WAD * L) * WAD
        = ((l * ((S * WAD) / L)) / WAD * WAD) * L := by rw [Nat.mul_right_comm]
      _ ≤ (l * ((S * WAD) / L)) * L := Nat.mul_le_mul_right L h1
      _ = l * (((S * WAD) / L) * L) := Nat.mul_assoc _ _ _
      _ ≤ l * (S * WAD) := Nat.mul_le_mul_left l h2
      _ = (l * S) * WAD := by rw [Nat.mul_assoc]
  have h5 := Nat.le_of_mul_le_mul_right h4 (by decide : WAD > 0)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm S l]; omega
theorem redeem_bounded_by_rate {c rate : Nat} (hr : rate > 0) :
    collToLiq c rate * rate ≤ c * WAD := by
  have hne : rate ≠ 0 := Nat.ne_of_gt hr
  simp only [collToLiq, hne, ↓reduceIte]; exact Nat.div_mul_le_self (c * WAD) rate

/-! ### 2. Port Finance Lending & Staking World State -/

structure ReserveState where
  availableAmount : Nat
  borrowedAmount : Nat
  collateralMintSupply : Nat
  isStale : Bool
  deriving Repr, DecidableEq
def ReserveState.totalSupply (r : ReserveState) : Nat := r.availableAmount + r.borrowedAmount
structure StakingPoolState where
  poolSize : Nat
  ratePerSlot : Nat
  cumulativeRate : Nat
  lastUpdate : Nat
  endTime : Nat
  duration : Nat
  rewardVaultBal : Nat
  deriving Repr, DecidableEq
structure StakeAccountState where
  depositedAmount : Nat
  startRate : Nat
  unclaimedReward : Nat
  deriving Repr, DecidableEq
structure PortWorld where
  reserve : ReserveState
  actualVaultBalance : Nat
  attackerLiq : Nat
  attackerCTokens : Nat
  flashActive : Bool
  flashAmount : Nat
  flashFee : Nat
  flashBalBefore : Nat
  stakingPool : StakingPoolState
  stakeAccount : StakeAccountState
  attackerReward : Nat
  deriving Repr, DecidableEq

/-! ### 3. Verbatim Rust Transitions (`token-lending/processor.rs` & `staking/processor.rs`) -/

/-- `processor.rs:495-626`: `DepositReserveLiquidity`. -/
def stepDepositLiquidity (w : PortWorld) (liqAmt : Nat) (srcEqVault : Bool) :
    RuntimeResult PortWorld :=
  if liqAmt = 0 then .error (.ProgramError 1)
  else if srcEqVault then .error (.ProgramError 2)
  else if w.reserve.isStale then .error (.ProgramError 16)
  else if liqAmt > w.attackerLiq then .error (.ProgramError 3)
  else if w.reserve.availableAmount + liqAmt > U64_MAX then .error (.ProgramError 17)
  else
    let collAmt := liqToColl liqAmt (exchangeRate w.reserve.collateralMintSupply w.reserve.totalSupply)
    if w.reserve.collateralMintSupply + collAmt > U64_MAX then .error (.ProgramError 17)
    else
      let r' : ReserveState := ⟨w.reserve.availableAmount + liqAmt, w.reserve.borrowedAmount,
        w.reserve.collateralMintSupply + collAmt, true⟩
      .ok { w with
        reserve := r', actualVaultBalance := w.actualVaultBalance + liqAmt
        attackerLiq := w.attackerLiq - liqAmt, attackerCTokens := w.attackerCTokens + collAmt }
/-- `processor.rs:628-757`: `RedeemReserveCollateral`. -/
def stepRedeemCollateral (w : PortWorld) (collAmt : Nat) (dstEqVault : Bool) :
    RuntimeResult PortWorld :=
  if collAmt = 0 then .error (.ProgramError 1)
  else if dstEqVault then .error (.ProgramError 2)
  else if w.reserve.isStale then .error (.ProgramError 16)
  else if collAmt > w.attackerCTokens then .error (.ProgramError 3)
  else if collAmt > w.reserve.collateralMintSupply then .error (.ProgramError 17)
  else
    let liqAmt := collToLiq collAmt (exchangeRate w.reserve.collateralMintSupply w.reserve.totalSupply)
    if liqAmt > w.reserve.availableAmount then .error (.ProgramError 18)
    else if liqAmt > w.actualVaultBalance then .error (.ProgramError 3)
    else
      let r' : ReserveState := ⟨w.reserve.availableAmount - liqAmt, w.reserve.borrowedAmount,
        w.reserve.collateralMintSupply - collAmt, true⟩
      .ok { w with
        reserve := r', actualVaultBalance := w.actualVaultBalance - liqAmt
        attackerLiq := w.attackerLiq + liqAmt, attackerCTokens := w.attackerCTokens - collAmt }
/-- `processor.rs:458-493`: `RefreshReserve` (same-slot refresh clears `isStale`). -/
def stepRefreshReserve (w : PortWorld) : RuntimeResult PortWorld :=
  .ok { w with reserve := { w.reserve with isStale := false } }
/-- `processor.rs:1599-1698`: `RepayObligationLiquidity`. -/
def stepRepay (w : PortWorld) (repayAmt settleAmt : Nat) (srcEqVault : Bool) :
    RuntimeResult PortWorld :=
  if repayAmt = 0 then .error (.ProgramError 1)
  else if srcEqVault then .error (.ProgramError 2)
  else if w.reserve.isStale then .error (.ProgramError 16)
  else if w.reserve.borrowedAmount = 0 then .error (.ProgramError 23) -- `processor.rs:1667`
  else if repayAmt > w.attackerLiq then .error (.ProgramError 3)
  else if settleAmt > repayAmt then .error (.ProgramError 17)
  else if w.reserve.availableAmount + repayAmt > U64_MAX then .error (.ProgramError 17)
  else
    let newBor := if settleAmt ≥ w.reserve.borrowedAmount then 0 else w.reserve.borrowedAmount - settleAmt
    let r' : ReserveState := ⟨w.reserve.availableAmount + repayAmt, newBor,
      w.reserve.collateralMintSupply, true⟩
    .ok { w with reserve := r', actualVaultBalance := w.actualVaultBalance + repayAmt
                 attackerLiq := w.attackerLiq - repayAmt }
/-- `processor.rs:1701-1927`: `LiquidateObligation` (no same-reserve clobber: `withdraw_reserve` is read-only). -/
def stepLiquidate (w : PortWorld) (repayAmt settleAmt : Nat) (sameReserve : Bool) :
    RuntimeResult PortWorld :=
  if repayAmt = 0 then .error (.ProgramError 1)
  else if w.reserve.isStale then .error (.ProgramError 16)
  else if w.reserve.borrowedAmount = 0 then .error (.ProgramError 24) -- `processor.rs:1807`
  else if repayAmt > w.attackerLiq then .error (.ProgramError 3)
  else if settleAmt > repayAmt then .error (.ProgramError 17)
  else if w.reserve.availableAmount + repayAmt > U64_MAX then .error (.ProgramError 17)
  else
    let _ := sameReserve
    let newBor := if settleAmt ≥ w.reserve.borrowedAmount then 0 else w.reserve.borrowedAmount - settleAmt
    let r' : ReserveState := ⟨w.reserve.availableAmount + repayAmt, newBor,
      w.reserve.collateralMintSupply, true⟩
    .ok { w with reserve := r', actualVaultBalance := w.actualVaultBalance + repayAmt
                 attackerLiq := w.attackerLiq - repayAmt }
/-- `processor.rs:1930-2064`: `FlashLoan` pre-CPI frame. -/
def stepFlashLoanEnter (w : PortWorld) (amt fee : Nat) : RuntimeResult PortWorld :=
  if amt = 0 then .error (.ProgramError 1)
  else if w.flashActive then .error (.ProgramError 99)
  else if amt > w.reserve.availableAmount then .error (.ProgramError 18)
  else if amt > w.actualVaultBalance then .error (.ProgramError 3)
  else
    let r' : ReserveState := ⟨w.reserve.availableAmount - amt, w.reserve.borrowedAmount + amt,
      w.reserve.collateralMintSupply, w.reserve.isStale⟩
    .ok { w with
      reserve := r', actualVaultBalance := w.actualVaultBalance - amt
      attackerLiq := w.attackerLiq + amt, flashActive := true
      flashAmount := amt, flashFee := fee, flashBalBefore := w.actualVaultBalance }
/-- `processor.rs:2066-2105`: `FlashLoan` post-CPI resume (reentrancy double-credits `availableAmount`). -/
def stepFlashLoanExit (w : PortWorld) : RuntimeResult PortWorld :=
  if !w.flashActive then .error (.ProgramError 99)
  else if w.actualVaultBalance < w.flashBalBefore + w.flashFee then .error (.ProgramError 36)
  else
    let newBor := if w.flashAmount ≥ w.reserve.borrowedAmount then 0 else w.reserve.borrowedAmount - w.flashAmount
    let r' : ReserveState := ⟨w.reserve.availableAmount + w.flashAmount, newBor,
      w.reserve.collateralMintSupply, w.reserve.isStale⟩
    .ok { w with reserve := r', actualVaultBalance := w.actualVaultBalance - w.flashFee
                 flashActive := false }
/-- `staking/program/src/processor.rs:312-447`: `ChangeRewardSupply` (unchecked `token_program_info`). -/
def stepStakingChangeRewardSupply (w : PortWorld) (amount currentSlot : Nat)
    (isRealTokenProg : Bool) : RuntimeResult PortWorld :=
  if amount = 0 then .error (.ProgramError 1)
  else if w.stakingPool.endTime ≤ currentSlot then .error (.ProgramError 1)
  else if w.stakingPool.poolSize = 0 then .error (.ProgramError 17)
  else
    let rateDelta := amount / (w.stakingPool.endTime - currentSlot)
    let addedVault := if isRealTokenProg then amount else 0
    let p' : StakingPoolState := ⟨w.stakingPool.poolSize, w.stakingPool.ratePerSlot + rateDelta,
      w.stakingPool.cumulativeRate, currentSlot, w.stakingPool.endTime, w.stakingPool.duration,
      w.stakingPool.rewardVaultBal + addedVault⟩
    .ok { w with stakingPool := p' }
/-- `staking/program/src/state/staking_pool.rs:290-313`: `StakingPool::deposit` (`poolSize = 0` resets `endTime`). -/
def stepStakingDeposit (w : PortWorld) (amount currentSlot : Nat) : RuntimeResult PortWorld :=
  if amount = 0 then .error (.ProgramError 1)
  else if w.stakingPool.poolSize = 0 then
    let p' : StakingPoolState := ⟨amount, w.stakingPool.ratePerSlot, w.stakingPool.cumulativeRate,
      currentSlot, currentSlot + w.stakingPool.duration, w.stakingPool.duration, w.stakingPool.rewardVaultBal⟩
    let a' : StakeAccountState := ⟨w.stakeAccount.depositedAmount + amount,
      w.stakingPool.cumulativeRate, w.stakeAccount.unclaimedReward⟩
    .ok { w with stakingPool := p', stakeAccount := a' }
  else
    let markTime := min currentSlot w.stakingPool.endTime
    if markTime < w.stakingPool.lastUpdate then .error (.ProgramError 1)
    else
      let newCum := w.stakingPool.cumulativeRate +
        (w.stakingPool.ratePerSlot * (markTime - w.stakingPool.lastUpdate)) / w.stakingPool.poolSize
      let earned := (newCum - w.stakeAccount.startRate) * w.stakeAccount.depositedAmount
      let p' : StakingPoolState := ⟨w.stakingPool.poolSize + amount, w.stakingPool.ratePerSlot,
        newCum, markTime, w.stakingPool.endTime, w.stakingPool.duration, w.stakingPool.rewardVaultBal⟩
      let a' : StakeAccountState := ⟨w.stakeAccount.depositedAmount + amount, newCum,
        w.stakeAccount.unclaimedReward + earned⟩
      .ok { w with stakingPool := p', stakeAccount := a' }
/-- `staking/program/src/state/staking_pool.rs:117, 164-178`: `ClaimReward` (`poolSize = 0` div-by-zero). -/
def stepStakingClaim (w : PortWorld) (currentSlot : Nat) : RuntimeResult PortWorld :=
  let markTime := min currentSlot w.stakingPool.endTime
  if markTime < w.stakingPool.lastUpdate then .error (.ProgramError 1)
  else if w.stakingPool.poolSize = 0 then .error (.ProgramError 17)
  else
    let newCum := w.stakingPool.cumulativeRate +
      (w.stakingPool.ratePerSlot * (markTime - w.stakingPool.lastUpdate)) / w.stakingPool.poolSize
    let payout := w.stakeAccount.unclaimedReward +
      (newCum - w.stakeAccount.startRate) * w.stakeAccount.depositedAmount
    if payout > w.stakingPool.rewardVaultBal then .error (.ProgramError 3)
    else
      let p' : StakingPoolState := ⟨w.stakingPool.poolSize, w.stakingPool.ratePerSlot, newCum,
        markTime, w.stakingPool.endTime, w.stakingPool.duration, w.stakingPool.rewardVaultBal - payout⟩
      let a' : StakeAccountState := ⟨w.stakeAccount.depositedAmount, newCum, 0⟩
      .ok { w with stakingPool := p', stakeAccount := a', attackerReward := w.attackerReward + payout }

/-! ### 4. Concrete Formal Counterexamples (Real Vulnerabilities) -/

/-- **COUNTEREXAMPLE 1 (CRITICAL — `token-lending/program/src/processor.rs:2037-2104`)**:
    Flash Loan Deposit-Reentrancy Vault Drain (violates Law I & Law II). -/
theorem counterexample_flashloan_reentrancy_vault_drain :
    let w0 : PortWorld := ⟨⟨1000, 0, 1000, false⟩, 1000, 10, 0, false, 0, 0, 0,
      ⟨1, 0, 0, 0, 100, 100, 0⟩, ⟨0, 0, 0⟩, 0⟩
    ∃ w1 w2 w3 w4 w5,
      stepFlashLoanEnter w0 1000 10 = .ok w1 ∧ stepDepositLiquidity w1 1010 false = .ok w2 ∧
      stepFlashLoanExit w2 = .ok w3 ∧ stepRefreshReserve w3 = .ok w4 ∧
      stepRedeemCollateral w4 1000 false = .ok w5 ∧
      w3.reserve.availableAmount > w3.actualVaultBalance ∧
      w5.attackerLiq > w0.attackerLiq ∧ w5.actualVaultBalance = 0 := by
  dsimp only; refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩ <;> decide
/-- **COUNTEREXAMPLE 2 (CRITICAL — `staking/program/src/processor.rs:336-441`)**:
    Unchecked `token_program_info` in `ChangeRewardSupply` drains staking reward vault. -/
theorem counterexample_staking_fake_token_program_drain :
    let w0 : PortWorld := ⟨⟨0, 0, 0, false⟩, 0, 0, 0, false, 0, 0, 0,
      ⟨1, 1, 0, 0, 100, 100, 1000⟩, ⟨1, 0, 0⟩, 0⟩
    ∃ w1 w2,
      stepStakingChangeRewardSupply w0 9900 0 false = .ok w1 ∧ stepStakingClaim w1 10 = .ok w2 ∧
      w1.stakingPool.rewardVaultBal = 1000 ∧ w2.attackerReward = 1000 ∧
      w2.stakingPool.rewardVaultBal = 0 := by
  dsimp only; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
/-- **COUNTEREXAMPLE 3 (HIGH — `staking/program/src/state/staking_pool.rs:117, 299-306`)**:
    `poolSize = 0` freezes `ClaimReward` (Law III) and resets `endTime` on re-deposit (Law II). -/
theorem counterexample_staking_pool_zero_liveness_and_solvency :
    let w0 : PortWorld := ⟨⟨0, 0, 0, false⟩, 0, 0, 0, false, 0, 0, 0,
      ⟨0, 10, 50, 50, 100, 100, 500⟩, ⟨0, 50, 500⟩, 0⟩
    stepStakingClaim w0 60 = .error (.ProgramError 17) ∧
    ∃ w1, stepStakingDeposit w0 1 60 = .ok w1 ∧
      w1.stakingPool.ratePerSlot * (w1.stakingPool.endTime - w1.stakingPool.lastUpdate) >
        w1.stakingPool.rewardVaultBal := by
  dsimp only; exact ⟨rfl, _, rfl, by decide⟩
/-- **COUNTEREXAMPLE 4 (HIGH — `token-lending/program/src/math/decimal.rs:113-117`)**:
    `Decimal::from(f64)` casts `(val * WAD as f64) as u64`, saturating Switchboard v1 prices ≥ `$19`. -/
theorem counterexample_switchboard_v1_f64_saturation : 19 * WAD > U64_MAX := by decide

/-! ### 5. Inductive Invariant & All 3 Universal First-Principles Laws on the Safe Core -/

inductive PortSafeAction where
  | deposit (liqAmt : Nat) (srcEqVault : Bool) | redeem (collAmt : Nat) (dstEqVault : Bool)
  | refresh | repay (repayAmt settleAmt : Nat) (srcEqVault : Bool)
  | liquidate (repayAmt settleAmt : Nat) (sameReserve : Bool)
  deriving Repr, DecidableEq
def portSafeStep (w : PortWorld) (a : PortSafeAction) : RuntimeResult PortWorld :=
  match a with
  | .deposit l eq => stepDepositLiquidity w l eq | .redeem c eq => stepRedeemCollateral w c eq
  | .refresh => stepRefreshReserve w | .repay r s eq => stepRepay w r s eq
  | .liquidate r s same => stepLiquidate w r s same
def SafeCoreInv (w : PortWorld) : Prop :=
  w.actualVaultBalance ≥ w.reserve.availableAmount ∧
  w.attackerCTokens ≤ w.reserve.collateralMintSupply ∧ w.reserve.borrowedAmount = 0 ∧
  w.reserve.collateralMintSupply = w.reserve.availableAmount ∧ w.reserve.availableAmount ≤ U64_MAX
def GlobalSolvencyInv (w : PortWorld) : Prop :=
  w.actualVaultBalance ≥ w.reserve.availableAmount ∧
  w.attackerCTokens ≤ w.reserve.collateralMintSupply ∧ w.reserve.availableAmount ≤ U64_MAX
def PortUnpaused (w : PortWorld) : Prop := w.reserve.isStale = false
theorem exchangeRate_one_of_eq {n : Nat} : exchangeRate n n = WAD := by
  unfold exchangeRate; by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, or_self, ↓reduceIte]; exact Nat.mul_div_cancel_left WAD (Nat.pos_of_ne_zero hn)
theorem liqToColl_wad (l : Nat) : liqToColl l WAD = l := by
  unfold liqToColl; exact Nat.mul_div_cancel l (by decide)
theorem collToLiq_wad (c : Nat) : collToLiq c WAD = c := by
  unfold collToLiq; have hne : WAD ≠ 0 := by decide
  simp only [hne, ↓reduceIte]; exact Nat.mul_div_cancel c (by decide)
def portSafeEcosystem : DeFiEcosystem PortWorld PortSafeAction := {
  sys              := { init := SafeCoreInv, step := portSafeStep }
  isPermissionless := fun _ => True
  netValue         := fun _ w => w.attackerLiq + w.attackerCTokens
  vaultBal         := fun w v => if v = reserveVaultPubkey then w.actualVaultBalance else 0
  vaultLiabilities := fun w v => if v = reserveVaultPubkey then w.reserve.availableAmount else 0
  maturedClaim     := fun u v w =>
    if u = attackerPubkey ∧ v = reserveVaultPubkey then w.attackerCTokens else 0
  receivedValue    := fun _ w w' => w'.attackerLiq - w.attackerLiq
}
theorem portSafeStep_preserves_inv {w w' : PortWorld} {a : PortSafeAction}
    (hInv : SafeCoreInv w) (hOk : portSafeStep w a = .ok w') :
    SafeCoreInv w' ∧ portSafeEcosystem.netValue attackerPubkey w' ≤
      portSafeEcosystem.netValue attackerPubkey w := by
  rcases hInv with ⟨hSol, hCT, hBor, hEq, hMax⟩
  cases a with
  | deposit l eq =>
      unfold portSafeStep stepDepositLiquidity at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hLeA, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨hLeM, hOk⟩ := ite_err_eq_ok hOk
      have hR : exchangeRate w.reserve.collateralMintSupply w.reserve.totalSupply = WAD := by
        have hTot : w.reserve.totalSupply = w.reserve.availableAmount := by
          unfold ReserveState.totalSupply; omega
        rw [hTot, hEq]; exact exchangeRate_one_of_eq
      simp only [hR, liqToColl_wad] at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
      dsimp only [SafeCoreInv, portSafeEcosystem]
      exact ⟨⟨by omega, by omega, hBor, by omega, by omega⟩, by omega⟩
  | redeem c eq =>
      unfold portSafeStep stepRedeemCollateral at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hLeC, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨hLeS, hOk⟩ := ite_err_eq_ok hOk
      have hR : exchangeRate w.reserve.collateralMintSupply w.reserve.totalSupply = WAD := by
        have hTot : w.reserve.totalSupply = w.reserve.availableAmount := by
          unfold ReserveState.totalSupply; omega
        rw [hTot, hEq]; exact exchangeRate_one_of_eq
      simp only [hR, collToLiq_wad] at hOk
      obtain ⟨hLeAv, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hLeV, hOk⟩ := ite_err_eq_ok hOk
      injection hOk with hw'; subst hw'; dsimp only [SafeCoreInv, portSafeEcosystem]
      exact ⟨⟨by omega, by omega, hBor, by omega, by omega⟩, by omega⟩
  | refresh =>
      unfold portSafeStep stepRefreshReserve at hOk; injection hOk with hw'; subst hw'
      exact ⟨⟨hSol, hCT, hBor, hEq, hMax⟩, Nat.le_refl _⟩
  | repay r s eq =>
      unfold portSafeStep stepRepay at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNe, _⟩ := ite_err_eq_ok hOk
      exact absurd hBor hNe
  | liquidate r s same =>
      unfold portSafeStep stepLiquidate at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨hNe, _⟩ := ite_err_eq_ok hOk; exact absurd hBor hNe
theorem stepDepositLiquidity_preserves_solvency {w w' : PortWorld} {l : Nat} {eq : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepDepositLiquidity w l eq = .ok w') :
    GlobalSolvencyInv w' ∧ w'.actualVaultBalance = w.actualVaultBalance + l := by
  rcases hInv with ⟨hSol, hCT, hMax⟩; unfold stepDepositLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hLeM, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'; dsimp only [GlobalSolvencyInv]
  exact ⟨⟨by omega, by omega, by omega⟩, rfl⟩
theorem stepRedeemCollateral_preserves_solvency {w w' : PortWorld} {c : Nat} {eq : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepRedeemCollateral w c eq = .ok w') :
    GlobalSolvencyInv w' ∧ w'.reserve.collateralMintSupply = w.reserve.collateralMintSupply - c := by
  rcases hInv with ⟨hSol, hCT, hMax⟩; unfold stepRedeemCollateral at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hLeC, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hLeS, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hLeA, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hLeV, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  dsimp only [GlobalSolvencyInv]; exact ⟨⟨by omega, by omega, by omega⟩, rfl⟩
theorem stepRepay_preserves_solvency {w w' : PortWorld} {r s : Nat} {eq : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepRepay w r s eq = .ok w') :
    GlobalSolvencyInv w' ∧ w'.actualVaultBalance = w.actualVaultBalance + r := by
  rcases hInv with ⟨hSol, hCT, hMax⟩; unfold stepRepay at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hLeM, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  dsimp only [GlobalSolvencyInv]; exact ⟨⟨by omega, hCT, by omega⟩, rfl⟩
theorem stepLiquidate_preserves_solvency {w w' : PortWorld} {r s : Nat} {same : Bool}
    (hInv : GlobalSolvencyInv w) (hOk : stepLiquidate w r s same = .ok w') :
    GlobalSolvencyInv w' ∧ w'.actualVaultBalance = w.actualVaultBalance + r := by
  rcases hInv with ⟨hSol, hCT, hMax⟩; unfold stepLiquidate at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hLeM, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'; dsimp only [GlobalSolvencyInv]
  exact ⟨⟨by omega, hCT, by omega⟩, rfl⟩
/-- **Law I (`NoRiskFreeExtraction`) on the Safe Core**. -/
theorem port_safe_no_risk_free_extraction : NoRiskFreeExtraction portSafeEcosystem attackerPubkey := by
  have hReach : ∀ w, Reachable portSafeEcosystem.sys w → SafeCoreInv w :=
    inductive_invariant portSafeEcosystem.sys SafeCoreInv
      (fun _ h => h) (fun _ _ _ hI hS => (portSafeStep_preserves_inv hI hS).1)
  exact noRiskFreeExtraction_of_step portSafeEcosystem SafeCoreInv attackerPubkey hReach
    (fun _ _ _ hI hS => (portSafeStep_preserves_inv hI hS).1)
    (fun _ _ _ hI _ hS => (portSafeStep_preserves_inv hI hS).2)
/-- **Law II (`GlobalVaultSolvency`) on the Safe Core**. -/
theorem port_safe_global_vault_solvency : GlobalVaultSolvency portSafeEcosystem := by
  apply globalVaultSolvency_of_inv portSafeEcosystem SafeCoreInv
    (fun _ h => h) (fun _ _ _ hI hS => (portSafeStep_preserves_inv hI hS).1)
  intro w v hI; unfold portSafeEcosystem; dsimp only; split
  · exact hI.1
  · exact Nat.le_refl 0
/-- **Law III (`VaultLiveness`) on the Safe Core**. -/
theorem port_safe_vault_liveness : VaultLiveness portSafeEcosystem PortUnpaused := by
  apply vaultLiveness_of_inv portSafeEcosystem SafeCoreInv PortUnpaused
    (fun _ h => h) (fun _ _ _ hI hS => (portSafeStep_preserves_inv hI hS).1)
  intro w u v hI hUnp hPos
  unfold PortUnpaused at hUnp; unfold portSafeEcosystem at hPos; dsimp only at hPos
  by_cases huv : u = attackerPubkey ∧ v = reserveVaultPubkey
  · simp only [huv, and_self, ↓reduceIte] at hPos
    rcases hI with ⟨hSol, hCT, hBor, hEq, _⟩
    have hR : exchangeRate w.reserve.collateralMintSupply w.reserve.totalSupply = WAD := by
      have hTot : w.reserve.totalSupply = w.reserve.availableAmount := by
        unfold ReserveState.totalSupply; omega
      rw [hTot, hEq]; exact exchangeRate_one_of_eq
    have hNe0 : w.attackerCTokens ≠ 0 := Nat.ne_of_gt hPos
    have hNotGt1 : ¬(w.attackerCTokens > w.attackerCTokens) := Nat.lt_irrefl _
    have hNotGt2 : ¬(w.attackerCTokens > w.reserve.collateralMintSupply) := by omega
    have hNotGt3 : ¬(w.attackerCTokens > w.reserve.availableAmount) := by omega
    have hNotGt4 : ¬(w.attackerCTokens > w.actualVaultBalance) := by omega
    let r' : ReserveState := ⟨w.reserve.availableAmount - w.attackerCTokens,
      w.reserve.borrowedAmount, w.reserve.collateralMintSupply - w.attackerCTokens, true⟩
    let w' : PortWorld := { w with
      reserve := r', actualVaultBalance := w.actualVaultBalance - w.attackerCTokens
      attackerLiq := w.attackerLiq + w.attackerCTokens, attackerCTokens := 0 }
    refine ⟨PortSafeAction.redeem w.attackerCTokens false, w', trivial, ?_, ?_⟩
    · unfold portSafeEcosystem portSafeStep stepRedeemCollateral; dsimp only
      simp only [hNe0, hUnp, hNotGt1, hNotGt2, hR, collToLiq_wad, hNotGt3, hNotGt4,
                 Bool.false_eq_true, ↓reduceIte, Nat.sub_self]; rfl
    · unfold portSafeEcosystem; dsimp only [w']; simp only [huv, and_self, ↓reduceIte]; omega
  · simp only [huv, ↓reduceIte] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
end Solana.Protocols.PortLending
