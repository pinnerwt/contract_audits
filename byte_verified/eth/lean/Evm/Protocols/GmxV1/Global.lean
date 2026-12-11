/-
  Evm/Protocols/GmxV1/Global.lean — Formal Verification of GMX V1 (`Vault.sol` + `GlpManager.sol` + `VaultPriceFeed.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/gmx-v1/contracts/core/`):
    - `Vault.sol`: storage (`L19-136`), `buyUSDG` (`L452-482`), `sellUSDG` (`L484-518`), `swap` (`L520-561`),
      `increasePosition`/`decreasePosition`/`liquidatePosition` (`L563-754`), `_increasePoolAmount`/`_decreasePoolAmount` (`L1134-1145`),
      `_validateBufferAmount` (`L1147-1151`), `_increaseReservedAmount`/`_decreaseReservedAmount` (`L1176-1185`).
    - `GlpManager.sol`: `cooldownDuration`/`lastAddedAt` (`L24, 32-33, 88-91`), `getAum` (`L136-179`), `_addLiquidity`/`_removeLiquidity` (`L209-255`).
    - `VaultPriceFeed.sol`: `getPrice`/`getPriceV1`/`getPriceV2` (`L148-248`), `spreadBasisPoints` (`L19, 47, 202-209`).
  Composes raw `stepGlpSwap` + `stepPerpGov` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.GmxV1
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20
inductive GmxAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
def BPS : Nat := 10_000           -- `BASIS_POINTS_DIVISOR` (`Vault.sol:29`)
def PRICE_PREC : Nat := 1_000     -- normalized USD precision (Solidity `10 ** 30`, `Vault.sol:31`)
def MAX_COOLDOWN : Nat := 172_800 -- `MAX_COOLDOWN_DURATION = 48 hours` (`GlpManager.sol:24`)
def MARGIN_FEE_BPS : Nat := 10    -- `marginFeeBasisPoints = 10` (`Vault.sol:63`)
/-- Global GMX V1 Vault + GlpManager + VaultPriceFeed state (`Vault.sol:19-136`, `GlpManager.sol:27-40`). -/
structure GmxV1World where
  ethPoolAmount     : Nat              -- `poolAmounts[eth]` (`Vault.sol:107`)
  usdcPoolAmount    : Nat              -- `poolAmounts[usdc]` (`Vault.sol:107`)
  ethReserved       : Nat              -- `reservedAmounts[eth]` (`Vault.sol:110`)
  ethBuffer         : Nat              -- `bufferAmounts[eth]` (`Vault.sol:114`)
  ethUsdgAmount     : Nat              -- `usdgAmounts[eth]` (`Vault.sol:100`)
  usdcUsdgAmount    : Nat              -- `usdgAmounts[usdc]` (`Vault.sol:100`)
  ethMaxUsdg        : Nat              -- `maxUsdgAmounts[eth]` (`Vault.sol:103`)
  ethGuaranteedUsd  : Nat              -- `guaranteedUsd[eth]` (`Vault.sol:121`)
  ethFeeReserve     : Nat              -- `feeReserves[eth]` (`Vault.sol:132`)
  usdcFeeReserve    : Nat              -- `feeReserves[usdc]` (`Vault.sol:132`)
  ethVaultBal       : Nat              -- `IERC20(eth).balanceOf(vault)` (`Vault.sol:1136`)
  usdcVaultBal      : Nat              -- `IERC20(usdc).balanceOf(vault)` (`Vault.sol:1136`)
  glpTotalSupply    : Nat              -- `IERC20(glp).totalSupply()` (`GlpManager.sol:214`)
  glpBalances       : GmxAccount → Nat -- GLP holder balances
  lastAddedAt       : GmxAccount → Nat -- `lastAddedAt[account]` (`GlpManager.sol:33`)
  cooldownDuration  : Nat              -- `cooldownDuration` (`GlpManager.sol:32`)
  posSize           : GmxAccount → Nat -- `positions[key].size` (`Vault.sol:20`)
  posCollateral     : GmxAccount → Nat -- `positions[key].collateral` (`Vault.sol:21`)
  posReserve        : GmxAccount → Nat -- `positions[key].reserveAmount` (`Vault.sol:24`)
  ethOracleMinPrice : Nat              -- `getMinPrice(eth)` (`Vault.sol:766`)
  ethOracleMaxPrice : Nat              -- `getMaxPrice(eth)` (`Vault.sol:762`)
  swapFeeBps        : Nat              -- `swapFeeBasisPoints` (`Vault.sol:61`)
  mintBurnFeeBps    : Nat              -- `mintBurnFeeBasisPoints` (`Vault.sol:60`)
  isSwapEnabled     : Bool             -- `isSwapEnabled` (`Vault.sol:40`)
  isLeverageEnabled : Bool             -- `isLeverageEnabled` (`Vault.sol:41`)
  now               : Nat              -- `block.timestamp`
  ethToken          : TokenSpec
  usdcToken         : TokenSpec
def sumAcc (f : GmxAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : GmxAccount → Nat) (a : GmxAccount) (v : Nat) : GmxAccount → Nat := fun x => if x == a then v else f x
def getAumUsdg (s : GmxV1World) (maximise : Bool) : Nat := -- `GlpManager.sol:136-179`
  s.usdcPoolAmount + s.ethGuaranteedUsd + ((s.ethPoolAmount - s.ethReserved) * (if maximise then s.ethOracleMaxPrice else s.ethOracleMinPrice)) / PRICE_PREC
def mintGlpCalc (s : GmxV1World) (mintUsdg : Nat) : Nat := -- `GlpManager.sol:220`
  let aum := getAumUsdg s true; if aum == 0 || s.glpTotalSupply == 0 then mintUsdg else (mintUsdg * s.glpTotalSupply) / aum
inductive GlpSwapAction where
  | addLiquidityEth (caller : GmxAccount) (amount : Nat) | removeLiquidityEth (caller : GmxAccount) (glpAmount : Nat)
  | swapUsdcToEth (amountIn : Nat) deriving DecidableEq, Repr
inductive PerpGovAction where
  | increaseLongEth (caller : GmxAccount) (collateralTokens sizeDelta : Nat)
  | decreaseLongEth (caller : GmxAccount) (sizeDelta : Nat) | liquidateLongEth (caller : GmxAccount) (liqFeeTokens : Nat)
  | setOraclePrice (minPrice maxPrice : Nat) | setCooldownDuration (dur : Nat) | advanceTime (dt : Nat) deriving DecidableEq, Repr
/-- Subsystem A: raw GLP liquidity (`GlpManager.sol:209-255`, `Vault.sol:452-518`) & zero-price-impact `swap` (`Vault.sol:520-561`). -/
def stepGlpSwap (s : GmxV1World) (act : GlpSwapAction) : RuntimeResult GmxV1World :=
  match act with
  | .addLiquidityEth caller amount =>
      let delivered := deliveredAmount s.ethToken amount
      if amount == 0 || delivered == 0 then .error (.Revert "GlpManager: invalid _amount")
      else if s.mintBurnFeeBps > BPS then .error (.Revert "Vault: invalid fee")
      else
        let afterFee := (delivered * (BPS - s.mintBurnFeeBps)) / BPS; let fee := delivered - afterFee
        let mintUsdg := (afterFee * s.ethOracleMinPrice) / PRICE_PREC; let mintGlp := mintGlpCalc s mintUsdg
        if mintUsdg == 0 then .error (.Revert "Vault: zero usdg")
        else if s.ethMaxUsdg > 0 && s.ethUsdgAmount + mintUsdg > s.ethMaxUsdg then .error (.Revert "Vault: max USDG exceeded")
        else if mintGlp == 0 then .error (.Revert "GlpManager: insufficient GLP output")
        else .ok { s with ethVaultBal := s.ethVaultBal + delivered, ethPoolAmount := s.ethPoolAmount + afterFee,
                          ethFeeReserve := s.ethFeeReserve + fee, ethUsdgAmount := s.ethUsdgAmount + mintUsdg,
                          glpTotalSupply := s.glpTotalSupply + mintGlp, lastAddedAt := updAcc s.lastAddedAt caller s.now,
                          glpBalances := updAcc s.glpBalances caller (s.glpBalances caller + mintGlp) }
  | .removeLiquidityEth caller glpAmount =>
      if glpAmount == 0 || glpAmount > s.glpBalances caller || s.glpTotalSupply == 0 then .error (.Revert "GlpManager: invalid _glpAmount")
      else if s.lastAddedAt caller + s.cooldownDuration > s.now then .error (.Revert "GlpManager: cooldown duration not yet passed")
      else if s.swapFeeBps > BPS then .error (.Revert "Vault: invalid fee")
      else
        let usdgAmt := (glpAmount * getAumUsdg s false) / s.glpTotalSupply; let redemption := (usdgAmt * PRICE_PREC) / s.ethOracleMaxPrice
        let afterFee := (redemption * (BPS - s.swapFeeBps)) / BPS; let fee := redemption - afterFee
        if usdgAmt == 0 || redemption == 0 then .error (.Revert "Vault: zero redemption")
        else if redemption > s.ethPoolAmount then .error (.Revert "Vault: poolAmount exceeded")
        else if s.ethReserved > s.ethPoolAmount - redemption then .error (.Revert "Vault: reservedAmounts exceeded")
        else if afterFee == 0 then .error (.Revert "Vault: zero amountOut")
        else .ok { s with ethPoolAmount := s.ethPoolAmount - redemption, ethFeeReserve := s.ethFeeReserve + fee,
                          ethVaultBal := s.ethVaultBal - afterFee, ethUsdgAmount := s.ethUsdgAmount - usdgAmt,
                          glpTotalSupply := s.glpTotalSupply - glpAmount, glpBalances := updAcc s.glpBalances caller (s.glpBalances caller - glpAmount) }
  | .swapUsdcToEth amountIn =>
      let delivered := deliveredAmount s.usdcToken amountIn
      if !s.isSwapEnabled then .error (.Revert "Vault: swaps not enabled")
      else if amountIn == 0 || delivered == 0 then .error (.Revert "Vault: invalid amountIn")
      else if s.swapFeeBps > BPS then .error (.Revert "Vault: invalid fee")
      else
        let amountOut := (delivered * PRICE_PREC) / s.ethOracleMaxPrice
        let afterFee := (amountOut * (BPS - s.swapFeeBps)) / BPS; let fee := amountOut - afterFee
        if amountOut > s.ethPoolAmount then .error (.Revert "Vault: poolAmount exceeded")
        else if s.ethReserved > s.ethPoolAmount - amountOut then .error (.Revert "Vault: reservedAmounts exceeded")
        else if s.ethPoolAmount - amountOut < s.ethBuffer then .error (.Revert "Vault: poolAmount < buffer")
        else .ok { s with usdcVaultBal := s.usdcVaultBal + delivered, usdcPoolAmount := s.usdcPoolAmount + delivered,
                          ethPoolAmount := s.ethPoolAmount - amountOut, ethFeeReserve := s.ethFeeReserve + fee,
                          ethVaultBal := s.ethVaultBal - afterFee, usdcUsdgAmount := s.usdcUsdgAmount + delivered, ethUsdgAmount := s.ethUsdgAmount - delivered }

/-- Subsystem B: raw leverage positions (`Vault.sol:563-754`) + oracle/cooldown governance (`VaultPriceFeed.sol`, `GlpManager.sol`). -/
def stepPerpGov (s : GmxV1World) (act : PerpGovAction) : RuntimeResult GmxV1World :=
  match act with
  | .increaseLongEth caller collateralTokens sizeDelta =>
      if !s.isLeverageEnabled then .error (.Revert "Vault: leverage not enabled")
      else if sizeDelta == 0 then .error (.Revert "Vault: zero sizeDelta")
      else
        let delivered := deliveredAmount s.ethToken collateralTokens; let collUsd := (delivered * s.ethOracleMinPrice) / PRICE_PREC
        let feeUsd := (sizeDelta * MARGIN_FEE_BPS) / BPS; let feeTokens := (feeUsd * PRICE_PREC) / s.ethOracleMaxPrice
        let newColl := s.posCollateral caller + collUsd - feeUsd; let newSize := s.posSize caller + sizeDelta
        let reserveDelta := (sizeDelta * PRICE_PREC) / s.ethOracleMinPrice
        if s.posCollateral caller + collUsd < feeUsd then .error (.Revert "Vault: insufficient collateral")
        else if newSize < newColl then .error (.Revert "Vault: collateral > size")
        else if s.ethReserved + reserveDelta > s.ethPoolAmount then .error (.Revert "Vault: reserve exceeds pool")
        else if feeTokens > s.ethPoolAmount + delivered then .error (.Revert "Vault: poolAmount exceeded")
        else if s.ethReserved + reserveDelta > s.ethPoolAmount + delivered - feeTokens then .error (.Revert "Vault: reservedAmounts exceeded")
        else .ok { s with ethVaultBal := s.ethVaultBal + delivered, ethPoolAmount := s.ethPoolAmount + delivered - feeTokens,
                          ethFeeReserve := s.ethFeeReserve + feeTokens, ethReserved := s.ethReserved + reserveDelta,
                          ethGuaranteedUsd := s.ethGuaranteedUsd + sizeDelta + feeUsd - collUsd,
                          posSize := updAcc s.posSize caller newSize, posCollateral := updAcc s.posCollateral caller newColl,
                          posReserve := updAcc s.posReserve caller (s.posReserve caller + reserveDelta) }
  | .decreaseLongEth caller sizeDelta =>
      let curSize := s.posSize caller; let curRes := s.posReserve caller
      if curSize == 0 || sizeDelta == 0 || sizeDelta > curSize then .error (.Revert "Vault: invalid decrease")
      else
        let reserveDelta := (curRes * sizeDelta) / curSize; let usdOut := if sizeDelta == curSize then s.posCollateral caller else 0
        let outTokens := (usdOut * PRICE_PREC) / s.ethOracleMaxPrice
        if outTokens > s.ethPoolAmount then .error (.Revert "Vault: poolAmount exceeded")
        else if s.ethReserved - reserveDelta > s.ethPoolAmount - outTokens then .error (.Revert "Vault: reservedAmounts exceeded")
        else .ok { s with ethReserved := s.ethReserved - reserveDelta, ethPoolAmount := s.ethPoolAmount - outTokens,
                          ethVaultBal := s.ethVaultBal - outTokens, posSize := updAcc s.posSize caller (curSize - sizeDelta),
                          posCollateral := updAcc s.posCollateral caller (if sizeDelta == curSize then 0 else s.posCollateral caller),
                          posReserve := updAcc s.posReserve caller (curRes - reserveDelta) }
  | .liquidateLongEth caller liqFeeTokens =>
      if s.posSize caller == 0 then .error (.Revert "Vault: empty position")
      else if liqFeeTokens > s.ethPoolAmount then .error (.Revert "Vault: poolAmount exceeded")
      else if s.ethReserved - s.posReserve caller > s.ethPoolAmount - liqFeeTokens then .error (.Revert "Vault: reservedAmounts exceeded")
      else .ok { s with ethReserved := s.ethReserved - s.posReserve caller, ethPoolAmount := s.ethPoolAmount - liqFeeTokens,
                        ethVaultBal := s.ethVaultBal - liqFeeTokens, posSize := updAcc s.posSize caller 0,
                        posCollateral := updAcc s.posCollateral caller 0, posReserve := updAcc s.posReserve caller 0 }
  | .setOraclePrice minP maxP =>
      if minP == 0 || minP > maxP then .error (.Revert "VaultPriceFeed: invalid price") else .ok { s with ethOracleMinPrice := minP, ethOracleMaxPrice := maxP }
  | .setCooldownDuration dur =>
      if dur > MAX_COOLDOWN then .error (.Revert "GlpManager: invalid _cooldownDuration") else .ok { s with cooldownDuration := dur }
  | .advanceTime dt => .ok { s with now := s.now + dt }
def GmxV1GlobalInv (s : GmxV1World) : Prop :=
  s.ethReserved ≤ s.ethPoolAmount ∧ s.ethReserved = sumAcc s.posReserve ∧
  s.ethPoolAmount + s.ethFeeReserve ≤ s.ethVaultBal ∧ s.usdcPoolAmount + s.usdcFeeReserve ≤ s.usdcVaultBal ∧
  s.glpTotalSupply = sumAcc s.glpBalances ∧ s.cooldownDuration ≤ MAX_COOLDOWN ∧
  0 < s.ethOracleMinPrice ∧ s.ethOracleMinPrice ≤ s.ethOracleMaxPrice
private theorem sumAcc_updAcc (f : GmxAccount → Nat) (a : GmxAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem acc_le_sumAcc (f : GmxAccount → Nat) (a : GmxAccount) : f a ≤ sumAcc f := by cases a <;> simp [sumAcc] <;> omega
private theorem div_mul_le_self (x y z : Nat) (hy : y ≤ z) (hz : 0 < z) : (x * y) / z ≤ x :=
  Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left x hy)) (by rw [Nat.mul_div_cancel x hz]; exact Nat.le_refl _)
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem stepGlpSwap_preserves_inv (s : GmxV1World) (act : GlpSwapAction) (s' : GmxV1World)
    (hInv : GmxV1GlobalInv s) (hStep : stepGlpSwap s act = .ok s') : GmxV1GlobalInv s' := by
  rcases hInv with ⟨hResLe, hResEq, hEthBal, hUsdcBal, hGlp, hCool, hMinPos, hOrd⟩
  cases act with
  | addLiquidityEth caller amount =>
      simp only [stepGlpSwap] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.glpBalances caller (s.glpBalances caller + mintGlpCalc s ((deliveredAmount s.ethToken amount * (BPS - s.mintBurnFeeBps) / BPS) * s.ethOracleMinPrice / PRICE_PREC))
      have hAf := div_mul_le_self (deliveredAmount s.ethToken amount) (BPS - s.mintBurnFeeBps) BPS (by omega) (by decide)
      simp only [GmxV1GlobalInv]; exact ⟨Nat.le_trans hResLe (Nat.le_add_right _ _), hResEq, by omega, hUsdcBal, by omega, hCool, hMinPos, hOrd⟩
  | removeLiquidityEth caller glpAmount =>
      simp only [stepGlpSwap] at hStep; rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRes, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.glpBalances caller (s.glpBalances caller - glpAmount)
      have hGlpLe : glpAmount ≤ s.glpBalances caller := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hAmt; omega
      have hAf := div_mul_le_self (((glpAmount * getAumUsdg s false) / s.glpTotalSupply * PRICE_PREC) / s.ethOracleMaxPrice) (BPS - s.swapFeeBps) BPS (by omega) (by decide)
      simp only [GmxV1GlobalInv]; exact ⟨by omega, hResEq, by omega, hUsdcBal, by omega, hCool, hMinPos, hOrd⟩
  | swapUsdcToEth amountIn =>
      simp only [stepGlpSwap] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hRes, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAf := div_mul_le_self ((deliveredAmount s.usdcToken amountIn * PRICE_PREC) / s.ethOracleMaxPrice) (BPS - s.swapFeeBps) BPS (by omega) (by decide)
      simp only [GmxV1GlobalInv]; exact ⟨by omega, hResEq, by omega, by omega, hGlp, hCool, hMinPos, hOrd⟩

theorem stepPerpGov_preserves_inv (s : GmxV1World) (act : PerpGovAction) (s' : GmxV1World)
    (hInv : GmxV1GlobalInv s) (hStep : stepPerpGov s act = .ok s') : GmxV1GlobalInv s' := by
  rcases hInv with ⟨hResLe, hResEq, hEthBal, hUsdcBal, hGlp, hCool, hMinPos, hOrd⟩
  cases act with
  | increaseLongEth caller collateralTokens sizeDelta =>
      simp only [stepPerpGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFeeLe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hResOk, hStep⟩; injection hStep with hEq; subst hEq
      have hP := sumAcc_updAcc s.posReserve caller (s.posReserve caller + sizeDelta * PRICE_PREC / s.ethOracleMinPrice)
      simp only [GmxV1GlobalInv]; exact ⟨by omega, by omega, by omega, hUsdcBal, hGlp, hCool, hMinPos, hOrd⟩
  | decreaseLongEth caller sizeDelta =>
      simp only [stepPerpGov] at hStep; rcases ite_err_eq_ok hStep with ⟨hValid, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hOut, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hResOk, hStep⟩; injection hStep with hEq; subst hEq
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hValid
      have hPosLe := acc_le_sumAcc s.posReserve caller; have hRdLe := div_mul_le_self (s.posReserve caller) sizeDelta (s.posSize caller) (by omega) (by omega)
      have hP := sumAcc_updAcc s.posReserve caller (s.posReserve caller - s.posReserve caller * sizeDelta / s.posSize caller)
      simp only [GmxV1GlobalInv]; exact ⟨by omega, by omega, by omega, hUsdcBal, hGlp, hCool, hMinPos, hOrd⟩
  | liquidateLongEth caller liqFeeTokens =>
      simp only [stepPerpGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hResOk, hStep⟩; injection hStep with hEq; subst hEq
      have hPosLe := acc_le_sumAcc s.posReserve caller; have hP := sumAcc_updAcc s.posReserve caller 0
      simp only [GmxV1GlobalInv]; exact ⟨by omega, by omega, by omega, hUsdcBal, hGlp, hCool, hMinPos, hOrd⟩
  | setOraclePrice minP maxP => simp only [stepPerpGov] at hStep; rcases ite_err_eq_ok hStep with ⟨hP, hStep⟩; injection hStep with hEq; subst hEq; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hP; simp only [GmxV1GlobalInv]; exact ⟨hResLe, hResEq, hEthBal, hUsdcBal, hGlp, hCool, by omega, by omega⟩
  | setCooldownDuration dur => simp only [stepPerpGov] at hStep; rcases ite_err_eq_ok hStep with ⟨hD, hStep⟩; injection hStep with hEq; subst hEq; simp only [GmxV1GlobalInv]; exact ⟨hResLe, hResEq, hEthBal, hUsdcBal, hGlp, by omega, hMinPos, hOrd⟩
  | advanceTime dt => simp only [stepPerpGov] at hStep; injection hStep with hEq; subst hEq; exact ⟨hResLe, hResEq, hEthBal, hUsdcBal, hGlp, hCool, hMinPos, hOrd⟩
def gmxV1System (init : GmxV1World → Prop) : EvmSystem GmxV1World (Action2 GlpSwapAction PerpGovAction) := compose2 init stepGlpSwap stepPerpGov
/-- **Theorem 1 (Vault Solvency & Reserve Conservation — Wrapper-Free Inductive Composition)** -/
theorem gmx_v1_solvency_inductive (init : GmxV1World → Prop) (hInit : ∀ s, init s → GmxV1GlobalInv s) :
    ∀ s, Reachable (gmxV1System init) s → GmxV1GlobalInv s :=
  compose2_inductive_invariant init GmxV1GlobalInv stepGlpSwap stepPerpGov hInit stepGlpSwap_preserves_inv stepPerpGov_preserves_inv
def witnessGmxV1State : GmxV1World :=
  { ethPoolAmount := 100_000, usdcPoolAmount := 100_000_000, ethReserved := 0, ethBuffer := 0, ethUsdgAmount := 200_000_000,
    usdcUsdgAmount := 100_000_000, ethMaxUsdg := 500_000_000, ethGuaranteedUsd := 0, ethFeeReserve := 0, usdcFeeReserve := 0,
    ethVaultBal := 100_000, usdcVaultBal := 100_000_000, glpTotalSupply := 300_000_000,
    glpBalances := fun u => if u == .alice then 300_000_000 else 0, lastAddedAt := fun u => if u == .alice then 1000 else 0,
    cooldownDuration := 900, posSize := fun _ => 0, posCollateral := fun _ => 0, posReserve := fun _ => 0,
    ethOracleMinPrice := 2_000_000, ethOracleMaxPrice := 2_000_000, swapFeeBps := 30, mintBurnFeeBps := 30,
    isSwapEnabled := true, isLeverageEnabled := true, now := 1000, ethToken := Evm.Protocols.TokenRisk.specWeth, usdcToken := Evm.Protocols.TokenRisk.specUsdc }
def witnessAfterTime : GmxV1World := { witnessGmxV1State with now := 2000 }
def witnessAfterPos : GmxV1World :=
  { witnessAfterTime with
    ethVaultBal := 110_000, ethPoolAmount := 109_910, ethFeeReserve := 90, ethReserved := 90_000, ethGuaranteedUsd := 160_180_000,
    posSize := updAcc (fun _ => 0) .attacker 180_000_000, posCollateral := updAcc (fun _ => 0) .attacker 19_820_000, posReserve := updAcc (fun _ => 0) .attacker 90_000 }
def witnessAfterSwap : GmxV1World :=
  { witnessAfterPos with
    ethVaultBal := 100_030, ethPoolAmount := 99_910, ethFeeReserve := 120, usdcVaultBal := 120_000_000, usdcPoolAmount := 120_000_000,
    ethUsdgAmount := 180_000_000, usdcUsdgAmount := 120_000_000 }
/-- **Theorem 2 (Counterexample — Cooldown Lock, Utilization `reservedAmounts` GLP Redemption DoS, & Zero-Price-Impact Oracle Arb)** -/
theorem counterexample_gmx_v1_utilization_dos_and_oracle_arb_seam :
    ∃ sT sPos sSwap, GmxV1GlobalInv witnessGmxV1State ∧
      stepGlpSwap witnessGmxV1State (.removeLiquidityEth .alice 150_000_000) = .error (.Revert "GlpManager: cooldown duration not yet passed") ∧
      stepPerpGov witnessGmxV1State (.advanceTime 1000) = .ok sT ∧
      stepPerpGov sT (.increaseLongEth .attacker 10_000 180_000_000) = .ok sPos ∧ GmxV1GlobalInv sPos ∧
      stepGlpSwap sPos (.removeLiquidityEth .alice 150_000_000) = .error (.Revert "Vault: reservedAmounts exceeded") ∧
      stepGlpSwap sPos (.swapUsdcToEth 20_000_000) = .ok sSwap ∧ GmxV1GlobalInv sSwap ∧
      (sPos.ethVaultBal - sSwap.ethVaultBal) * 2_100_000 / PRICE_PREC > 20_000_000 := by
  refine ⟨witnessAfterTime, witnessAfterPos, witnessAfterSwap,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, rfl, ?_,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩
  · simp [stepGlpSwap, witnessGmxV1State]
  · simp [stepPerpGov, witnessAfterTime, witnessGmxV1State, witnessAfterPos, deliveredAmount, Evm.Protocols.TokenRisk.specWeth, BPS, PRICE_PREC, MARGIN_FEE_BPS]
  · simp [stepGlpSwap, witnessAfterPos, witnessAfterTime, witnessGmxV1State, getAumUsdg, PRICE_PREC, BPS]
  · simp [stepGlpSwap, witnessAfterPos, witnessAfterTime, witnessGmxV1State, witnessAfterSwap, deliveredAmount, Evm.Protocols.TokenRisk.specUsdc, PRICE_PREC, BPS]
end Evm.Protocols.GmxV1
