/-
  Evm/Protocols/ContangoV2/Global.lean — Formal Verification of Contango V2 (Leveraged Positions over Money Markets)
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/contango/src/`):
    `core/Contango.sol` (24-732), `core/PositionNFT.sol` (13-62), `core/Vault.sol` (15-146),
    `core/Maestro.sol` (22-341), `utils/SpotExecutor.sol` (11-35),
    `moneymarkets/BaseMoneyMarket.sol` (10-137), `moneymarkets/aave/AaveMoneyMarket.sol` (20-150).
  Composes raw subsystems (`stepTrade` + `stepMarketAdmin`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ContangoV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BPS : Nat := 10_000
def PRICE_UNIT : Nat := 1_000 -- Normalized `baseUnit` (`Contango.sol:50`, `SpotExecutor.sol:31`)
inductive ContangoAccount where | alice | bob | treasury deriving DecidableEq, Repr, Inhabited
def ContangoAccount.toAddr : ContangoAccount → Address | .alice => addr 0xA11CE | .bob => addr 0xB0B | .treasury => addr 0x7BEA

/-- Global Contango V2 state (`Contango` + `PositionNFT` + `Vault` + underlying `IMoneyMarket`). -/
structure ContangoWorld where
  paused               : Bool                    -- `PausableUpgradeable` (`Contango.sol:24, 128, 709-715`)
  activePositions      : Nat                     -- Live `PositionNFT` count (`PositionNFT.sol:29-38`)
  totalCollateral      : Nat                     -- Aggregate `base` collateral (`BaseMoneyMarket.sol:28-46`)
  totalDebt            : Nat                     -- Aggregate `quote` debt (`BaseMoneyMarket.sol:48-66`)
  vaultTotalQuote      : Nat                     -- `Vault.tokens[quote].totalBalance` (`Vault.sol:22`)
  vaultQuote           : ContangoAccount → Nat   -- `Vault.tokens[quote].accountBalances` (`Vault.sol:23`)
  posActive            : ContangoAccount → Bool  -- `PositionNFT.exists` (`PositionNFT.sol:44-46`)
  posCollateral        : ContangoAccount → Nat   -- `moneyMarket.collateralBalance` (`BaseMoneyMarket.sol:90-92`)
  posDebt              : ContangoAccount → Nat   -- `moneyMarket.debtBalance` (`BaseMoneyMarket.sol:94-96`)
  flashLoanOutstanding : Nat                     -- Flash-loan balance owed (`Contango.sol:184-193, 253, 382`)
  maxLtvBps            : Nat                     -- Underlying money-market max borrow LTV in bps
  liqThresholdBps      : Nat                     -- Underlying money-market liquidation threshold in bps
  spotPrice            : Nat                     -- Base/quote spot price scaled by `PRICE_UNIT` (`SpotExecutor.sol:31`)
  baseAsset            : TokenSpec               -- Collateral asset (`Contango.sol:49`)
  quoteAsset           : TokenSpec               -- Debt asset (`Contango.sol:51`)

def updAcc {α : Type} (f : ContangoAccount → α) (a : ContangoAccount) (v : α) : ContangoAccount → α := fun x => if x == a then v else f x
def sumAcc (f : ContangoAccount → Nat) : Nat := f .alice + f .bob + f .treasury
def countActive (f : ContangoAccount → Bool) : Nat := (if f .alice then 1 else 0) + (if f .bob then 1 else 0) + (if f .treasury then 1 else 0)
inductive TradeAction where
  | depositVault (acc : ContangoAccount) (amount : Nat) | openLeveraged (acc : ContangoAccount) (marginQuote flashQuote feeQuote : Nat)
  | repayDebt (acc : ContangoAccount) (repayQuote : Nat) | closePosition (acc : ContangoAccount) deriving DecidableEq, Repr
inductive MarketAdminAction where
  | pause | unpause | accrueInterest (acc : ContangoAccount) (interestQuote : Nat)
  | updatePrice (newPrice : Nat) | liquidateUnderlying (acc : ContangoAccount) (seizeCollateral repayDebt : Nat) deriving DecidableEq, Repr

/-- Raw trade & vault subsystem (`Contango.sol:113-438`, `Vault.sol:74-129`, `Maestro.sol:194-209`). -/
def stepTrade (s : ContangoWorld) (act : TradeAction) : RuntimeResult ContangoWorld :=
  match act with
  | .depositVault acc amount => -- `Vault.sol:74-92`
      if amount == 0 then .error (.Revert "ZeroAmount")
      else .ok { s with vaultTotalQuote := s.vaultTotalQuote + amount
                        vaultQuote := updAcc s.vaultQuote acc (s.vaultQuote acc + amount) }
  | .openLeveraged acc marginQuote flashQuote feeQuote => -- `Contango.sol:128-195, 224-264`, `Maestro.sol:194-209`
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.posActive acc then .error (.Revert "PositionAlreadyActive")
      else if marginQuote == 0 then .error (.Revert "ZeroMargin")
      else if s.vaultQuote acc < marginQuote + feeQuote then .error .InsufficientBalance
      else
        let baseBought := ((marginQuote + flashQuote) * PRICE_UNIT) / s.spotPrice
        if baseBought == 0 then .error (.Revert "ZeroQuantity")
        else if flashQuote * BPS > ((baseBought * s.spotPrice) / PRICE_UNIT) * s.maxLtvBps then .error (.Revert "LtvExceeded")
        else
          let v1 := updAcc s.vaultQuote acc (s.vaultQuote acc - (marginQuote + feeQuote))
          .ok { s with activePositions := s.activePositions + 1, totalCollateral := s.totalCollateral + baseBought
                       totalDebt := s.totalDebt + flashQuote, vaultTotalQuote := s.vaultTotalQuote - marginQuote
                       vaultQuote := updAcc v1 .treasury (v1 .treasury + feeQuote)
                       posActive := updAcc s.posActive acc true, posCollateral := updAcc s.posCollateral acc baseBought
                       posDebt := updAcc s.posDebt acc flashQuote, flashLoanOutstanding := 0 }
  | .repayDebt acc repayQuote => -- `Contango.sol:128, 407-430` (`_modify` with `cashflow > 0`)
      if s.paused then .error (.Revert "Pausable: paused")
      else if !s.posActive acc then .error (.Revert "NoPosition")
      else if repayQuote == 0 || repayQuote > s.posDebt acc then .error (.Revert "InvalidRepay")
      else if s.vaultQuote acc < repayQuote then .error .InsufficientBalance
      else .ok { s with totalDebt := s.totalDebt - repayQuote, vaultTotalQuote := s.vaultTotalQuote - repayQuote
                        vaultQuote := updAcc s.vaultQuote acc (s.vaultQuote acc - repayQuote)
                        posDebt := updAcc s.posDebt acc (s.posDebt acc - repayQuote) }
  | .closePosition acc => -- `Contango.sol:128, 266-319, 347-397`, `PositionNFT.sol:36-38`
      if s.paused then .error (.Revert "Pausable: paused")
      else if !s.posActive acc then .error (.Revert "NoPosition")
      else
        let col := s.posCollateral acc; let dbt := s.posDebt acc; let quoteOut := (col * s.spotPrice) / PRICE_UNIT
        if quoteOut < dbt then .error (.Revert "InsolventClose")
        else .ok { s with activePositions := s.activePositions - 1, totalCollateral := s.totalCollateral - col
                          totalDebt := s.totalDebt - dbt, vaultTotalQuote := s.vaultTotalQuote + (quoteOut - dbt)
                          vaultQuote := updAcc s.vaultQuote acc (s.vaultQuote acc + (quoteOut - dbt))
                          posActive := updAcc s.posActive acc false, posCollateral := updAcc s.posCollateral acc 0
                          posDebt := updAcc s.posDebt acc 0, flashLoanOutstanding := 0 }

/-- Raw admin pause & underlying money-market subsystem (`Contango.sol:709-715`, `AaveMoneyMarket.sol:55-116`). -/
def stepMarketAdmin (s : ContangoWorld) (act : MarketAdminAction) : RuntimeResult ContangoWorld :=
  match act with
  | .pause => .ok { s with paused := true }   -- `Contango.sol:709-711` (`EMERGENCY_BREAK_ROLE`)
  | .unpause => .ok { s with paused := false } -- `Contango.sol:713-715` (`RESTARTER_ROLE`)
  | .accrueInterest acc interestQuote => -- Underlying variable debt accrual (`AaveMoneyMarket.sol:59-61`)
      if !s.posActive acc then .error (.Revert "NoPosition")
      else .ok { s with totalDebt := s.totalDebt + interestQuote, posDebt := updAcc s.posDebt acc (s.posDebt acc + interestQuote) }
  | .updatePrice newPrice => if newPrice == 0 then .error (.Revert "ZeroPrice") else .ok { s with spotPrice := newPrice }
  | .liquidateUnderlying acc seizeCollateral repayDebt => -- Underlying liquidation (bypasses `Contango.paused`)
      if !s.posActive acc then .error (.Revert "NoPosition")
      else if s.posDebt acc * BPS ≤ ((s.posCollateral acc * s.spotPrice) / PRICE_UNIT) * s.liqThresholdBps then .error (.Revert "HealthyPosition")
      else if seizeCollateral == 0 || seizeCollateral > s.posCollateral acc || repayDebt > s.posDebt acc then .error (.Revert "InvalidLiquidation")
      else .ok { s with totalCollateral := s.totalCollateral - seizeCollateral, totalDebt := s.totalDebt - repayDebt
                        posCollateral := updAcc s.posCollateral acc (s.posCollateral acc - seizeCollateral)
                        posDebt := updAcc s.posDebt acc (s.posDebt acc - repayDebt) }

/-- **Contango V2 Global Conservation & Flash-Loan Zero-Residual Invariant**. -/
def ContangoGlobalInv (s : ContangoWorld) : Prop :=
  sumAcc s.vaultQuote = s.vaultTotalQuote ∧ sumAcc s.posCollateral = s.totalCollateral ∧
  sumAcc s.posDebt = s.totalDebt ∧ countActive s.posActive = s.activePositions ∧
  s.flashLoanOutstanding = 0 ∧ 0 < s.spotPrice ∧ s.maxLtvBps ≤ s.liqThresholdBps ∧
  s.liqThresholdBps ≤ BPS ∧ (∀ a, s.posActive a = false → s.posCollateral a = 0 ∧ s.posDebt a = 0)

def contangoV2System (init : ContangoWorld → Prop) : EvmSystem ContangoWorld (Action2 TradeAction MarketAdminAction) := compose2 init stepTrade stepMarketAdmin
private theorem sum_upd (f : ContangoAccount → Nat) (a : ContangoAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v ∧ f a ≤ sumAcc f := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem count_upd_true (f : ContangoAccount → Bool) (a : ContangoAccount) (h : f a = false) :
    countActive (updAcc f a true) = countActive f + 1 := by cases a <;> simp [countActive, updAcc, h] <;> omega
private theorem count_upd_false (f : ContangoAccount → Bool) (a : ContangoAccount) (h : f a = true) :
    countActive (updAcc f a false) + 1 = countActive f ∧ 1 ≤ countActive f := by cases a <;> simp [countActive, updAcc, h] <;> omega
private theorem clean_active_upd (p : ContangoAccount → Bool) (c d : ContangoAccount → Nat) (a : ContangoAccount)
    (vc vd : Nat) (hT : p a = true) (hCl : ∀ x, p x = false → c x = 0 ∧ d x = 0) :
    ∀ x, p x = false → updAcc c a vc x = 0 ∧ updAcc d a vd x = 0 := by
  intro x hx; by_cases hxa : x = a
  · subst hxa; simp [hT] at hx
  · have hne : (x == a) = false := beq_false_of_ne hxa; simp only [updAcc, hne]; exact hCl x hx

theorem stepTrade_preserves_inv (s : ContangoWorld) (act : TradeAction) (s' : ContangoWorld)
    (hInv : ContangoGlobalInv s) (hStep : stepTrade s act = .ok s') : ContangoGlobalInv s' := by
  rcases hInv with ⟨hV, hC, hD, hA, hF, hP, hLtv, hLiq, hClean⟩
  cases act with
  | depositVault acc amount =>
      simp only [stepTrade] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; dsimp only [ContangoGlobalInv]
      have ⟨h1, _⟩ := sum_upd s.vaultQuote acc (s.vaultQuote acc + amount); exact ⟨by omega, hC, hD, hA, hF, hP, hLtv, hLiq, hClean⟩
  | openLeveraged acc marginQuote flashQuote feeQuote =>
      simp only [stepTrade] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; dsimp only [ContangoGlobalInv]
      have hActF : s.posActive acc = false := by cases h : s.posActive acc <;> simp_all
      have ⟨hC0, hD0⟩ := hClean acc hActF
      have ⟨hv1, hvLe1⟩ := sum_upd s.vaultQuote acc (s.vaultQuote acc - (marginQuote + feeQuote))
      have ⟨hv2, _⟩ := sum_upd (updAcc s.vaultQuote acc (s.vaultQuote acc - (marginQuote + feeQuote)))
        .treasury (updAcc s.vaultQuote acc (s.vaultQuote acc - (marginQuote + feeQuote)) .treasury + feeQuote)
      have ⟨hc1, _⟩ := sum_upd s.posCollateral acc ((marginQuote + flashQuote) * PRICE_UNIT / s.spotPrice)
      have ⟨hd1, _⟩ := sum_upd s.posDebt acc flashQuote; have ha1 := count_upd_true s.posActive acc hActF
      refine ⟨by omega, by omega, by omega, by omega, rfl, hP, hLtv, hLiq, ?_⟩
      intro x hx; by_cases hxa : x = acc
      · subst hxa; simp [updAcc] at hx
      · have hne : (x == acc) = false := beq_false_of_ne hxa; simp only [updAcc, hne] at hx ⊢; exact hClean x hx
  | repayDebt acc repayQuote =>
      simp only [stepTrade] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRep, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hRep
      injection hStep with hEq; subst hEq; dsimp only [ContangoGlobalInv]
      have hActT : s.posActive acc = true := by cases h : s.posActive acc <;> simp_all
      have ⟨hv1, hvLe⟩ := sum_upd s.vaultQuote acc (s.vaultQuote acc - repayQuote)
      have ⟨hd1, hdLe⟩ := sum_upd s.posDebt acc (s.posDebt acc - repayQuote)
      exact ⟨by omega, hC, by omega, hA, hF, hP, hLtv, hLiq, fun x hx =>
        ⟨(hClean x hx).1, (clean_active_upd s.posActive s.posCollateral s.posDebt acc (s.posCollateral acc) (s.posDebt acc - repayQuote) hActT hClean x hx).2⟩⟩
  | closePosition acc =>
      simp only [stepTrade] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSol, hStep⟩; injection hStep with hEq; subst hEq; dsimp only [ContangoGlobalInv]
      have hActT : s.posActive acc = true := by cases h : s.posActive acc <;> simp_all
      have ⟨hv1, _⟩ := sum_upd s.vaultQuote acc (s.vaultQuote acc + (s.posCollateral acc * s.spotPrice / PRICE_UNIT - s.posDebt acc))
      have ⟨hc1, hcLe⟩ := sum_upd s.posCollateral acc 0; have ⟨hd1, hdLe⟩ := sum_upd s.posDebt acc 0
      have ⟨ha1, haLe⟩ := count_upd_false s.posActive acc hActT
      refine ⟨by omega, by omega, by omega, by omega, rfl, hP, hLtv, hLiq, ?_⟩
      intro x hx; by_cases hxa : x = acc
      · subst hxa; simp [updAcc]
      · have hne : (x == acc) = false := beq_false_of_ne hxa; simp only [updAcc, hne] at hx ⊢; exact hClean x hx

theorem stepMarketAdmin_preserves_inv (s : ContangoWorld) (act : MarketAdminAction) (s' : ContangoWorld)
    (hInv : ContangoGlobalInv s) (hStep : stepMarketAdmin s act = .ok s') : ContangoGlobalInv s' := by
  rcases hInv with ⟨hV, hC, hD, hA, hF, hP, hLtv, hLiq, hClean⟩
  cases act with
  | pause => simp only [stepMarketAdmin] at hStep; injection hStep with hEq; subst hEq; exact ⟨hV, hC, hD, hA, hF, hP, hLtv, hLiq, hClean⟩
  | unpause => simp only [stepMarketAdmin] at hStep; injection hStep with hEq; subst hEq; exact ⟨hV, hC, hD, hA, hF, hP, hLtv, hLiq, hClean⟩
  | accrueInterest acc interestQuote =>
      simp only [stepMarketAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩
      injection hStep with hEq; subst hEq; dsimp only [ContangoGlobalInv]
      have hActT : s.posActive acc = true := by cases h : s.posActive acc <;> simp_all
      have ⟨hd1, _⟩ := sum_upd s.posDebt acc (s.posDebt acc + interestQuote)
      exact ⟨hV, hC, by omega, hA, hF, hP, hLtv, hLiq, fun x hx =>
        ⟨(hClean x hx).1, (clean_active_upd s.posActive s.posCollateral s.posDebt acc (s.posCollateral acc) (s.posDebt acc + interestQuote) hActT hClean x hx).2⟩⟩
  | updatePrice newPrice =>
      simp only [stepMarketAdmin] at hStep; rcases ite_err_eq_ok hStep with ⟨hNz, hStep⟩
      simp only [beq_iff_eq] at hNz; injection hStep with hEq; subst hEq; dsimp only [ContangoGlobalInv]
      exact ⟨hV, hC, hD, hA, hF, by omega, hLtv, hLiq, hClean⟩
  | liquidateUnderlying acc seizeCollateral repayDebt =>
      simp only [stepMarketAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBounds, hStep⟩
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBounds
      injection hStep with hEq; subst hEq; dsimp only [ContangoGlobalInv]
      have hActT : s.posActive acc = true := by cases h : s.posActive acc <;> simp_all
      have ⟨hc1, hcLe⟩ := sum_upd s.posCollateral acc (s.posCollateral acc - seizeCollateral)
      have ⟨hd1, hdLe⟩ := sum_upd s.posDebt acc (s.posDebt acc - repayDebt)
      exact ⟨hV, by omega, by omega, hA, hF, hP, hLtv, hLiq,
        clean_active_upd s.posActive s.posCollateral s.posDebt acc (s.posCollateral acc - seizeCollateral) (s.posDebt acc - repayDebt) hActT hClean⟩
/-- **Inductive Leveraged-Position Conservation & Flash-Loan Zero-Residual Theorem** (`compose2_inductive_invariant`). -/
theorem contango_v2_conservation_inductive (init : ContangoWorld → Prop) (hInit : ∀ s, init s → ContangoGlobalInv s) :
    ∀ s, Reachable (contangoV2System init) s → ContangoGlobalInv s :=
  compose2_inductive_invariant init ContangoGlobalInv stepTrade stepMarketAdmin hInit stepTrade_preserves_inv stepMarketAdmin_preserves_inv
def witnessContangoState : ContangoWorld := {
  paused := false, activePositions := 0, totalCollateral := 0, totalDebt := 0, vaultTotalQuote := 2_000,
  vaultQuote := fun a => if a == .alice then 2_000 else 0, posActive := fun _ => false,
  posCollateral := fun _ => 0, posDebt := fun _ => 0, flashLoanOutstanding := 0, maxLtvBps := 8_000,
  liqThresholdBps := 8_500, spotPrice := 1_000, baseAsset := specWeth, quoteAsset := specUsdc }
def witnessOpened : ContangoWorld := { witnessContangoState with
  activePositions := 1, totalCollateral := 4_000, totalDebt := 3_000, vaultTotalQuote := 1_000,
  vaultQuote := fun a => if a == .alice then 1_000 else 0, posActive := fun a => a == .alice,
  posCollateral := fun a => if a == .alice then 4_000 else 0, posDebt := fun a => if a == .alice then 3_000 else 0 }
def witnessPaused : ContangoWorld := { witnessOpened with paused := true }
def witnessPriceDrop : ContangoWorld := { witnessPaused with spotPrice := 850 }
def witnessLiquidated : ContangoWorld := { witnessPriceDrop with
  totalCollateral := 2_000, totalDebt := 1_500,
  posCollateral := fun a => if a == .alice then 2_000 else 0,
  posDebt := fun a => if a == .alice then 1_500 else 0 }

theorem witnessContangoState_valid : ContangoGlobalInv witnessContangoState :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Real Seam / Counterexample Theorem (Pause Liveness Halt + Underlying Money-Market Liquidation Seam)**
    (`Contango.sol:128, 266-319, 407-430, 709-715`, `AaveMoneyMarket.sol:55-116`):
    Alice opens a 4x leveraged position (`collateral = 4_000`, `debt = 3_000`) keeping `1_000` quote in `Vault`.
    `EMERGENCY_BREAK_ROLE` pauses `Contango`; price drops to `850` (LTV > `85%`). Because `tradeOnBehalfOf` enforces
    `_requireNotPaused()` on `_close`/`_modify` (`Contango.sol:128`), Alice's `repayDebt` & `closePosition` revert
    `"Pausable: paused"` while an external liquidator seizes `2_000` collateral on the underlying money market. -/
theorem counterexample_contango_pause_underlying_liquidation_seam :
    ContangoGlobalInv witnessContangoState ∧
    (∃ s1 s2 s3 s4,
      stepTrade witnessContangoState (.openLeveraged .alice 1_000 3_000 0) = .ok s1 ∧ ContangoGlobalInv s1 ∧
      stepMarketAdmin s1 .pause = .ok s2 ∧ ContangoGlobalInv s2 ∧
      stepMarketAdmin s2 (.updatePrice 850) = .ok s3 ∧ ContangoGlobalInv s3 ∧
      stepTrade s3 (.repayDebt .alice 500) = .error (.Revert "Pausable: paused") ∧
      stepTrade s3 (.closePosition .alice) = .error (.Revert "Pausable: paused") ∧
      stepMarketAdmin s3 (.liquidateUnderlying .alice 2_000 1_500) = .ok s4 ∧ ContangoGlobalInv s4 ∧
      s4.paused = true ∧ s4.posCollateral .alice < s3.posCollateral .alice) := by
  have h1 : stepTrade witnessContangoState (.openLeveraged .alice 1_000 3_000 0) = .ok witnessOpened := by
    simp [stepTrade, witnessContangoState, witnessOpened, BPS, PRICE_UNIT]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext a; cases a <;> rfl)
  have h4 : stepMarketAdmin witnessPriceDrop (.liquidateUnderlying .alice 2_000 1_500) = .ok witnessLiquidated := by
    simp [stepMarketAdmin, witnessPriceDrop, witnessPaused, witnessOpened, witnessContangoState, witnessLiquidated, BPS, PRICE_UNIT]
    refine ⟨?_, ?_⟩ <;> (funext a; cases a <;> rfl)
  have hInv1 := stepTrade_preserves_inv _ _ _ witnessContangoState_valid h1
  have hInv2 := stepMarketAdmin_preserves_inv _ _ _ hInv1 (rfl : stepMarketAdmin witnessOpened .pause = .ok witnessPaused)
  have hInv3 := stepMarketAdmin_preserves_inv _ _ _ hInv2 (rfl : stepMarketAdmin witnessPaused (.updatePrice 850) = .ok witnessPriceDrop)
  have hInv4 := stepMarketAdmin_preserves_inv _ _ _ hInv3 h4
  exact ⟨witnessContangoState_valid, witnessOpened, witnessPaused, witnessPriceDrop, witnessLiquidated,
    h1, hInv1, rfl, hInv2, rfl, hInv3, rfl, rfl, h4, hInv4, rfl, by decide⟩

end Evm.Protocols.ContangoV2
