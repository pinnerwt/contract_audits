/-
  Evm/Protocols/BendDao/Global.lean — Formal Verification of BendDAO NFT Lending Protocol
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/benddao/contracts/`):
    `protocol/LendPool.sol` (49-922), `protocol/LendPoolLoan.sol` (20-346), `protocol/LendPoolConfigurator.sol` (370-378),
    `protocol/BToken.sol` (22-249), `libraries/logic/SupplyLogic.sol` (55-112), `libraries/logic/BorrowLogic.sol` (101-378),
    `libraries/logic/LiquidateLogic.sol` (123-486), `libraries/logic/ValidationLogic.sol` (38-268), `libraries/logic/GenericLogic.sol` (27-267).
  Composes raw subsystems (`stepPool` + `stepLiquidation`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.BendDao
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def BIP : Nat := 10_000                      -- `PercentageMath.PERCENTAGE_FACTOR`
def ONE_PCT : Nat := 100                     -- `PercentageMath.ONE_PERCENT` (`LiquidateLogic.sol:187`)
def MAX_REDEEM_REPAY_BPS : Nat := 9_000      -- `100% - 10%` (`LiquidateLogic.sol:315`)
def AUCTION_DURATION_48H : Nat := 172_800    -- `48 hours` (`LiquidateLogic.sol:183, 414`)
inductive BendAccount where | alice | bob | liquidator | loanVault deriving DecidableEq, Repr, Inhabited
inductive LoanState where | none | active | auction | repaid | defaulted deriving DecidableEq, Repr, Inhabited
/-- Adversarial multi-account BendDAO NFT lending state (`LendPool` + `BToken` + `LendPoolLoan` + `NFTOracle`). -/
structure BendWorld where
  bEthSupply       : Nat                 -- `BToken.totalSupply()` (`BToken.sol:177-186`)
  bEthBal          : BendAccount → Nat   -- `BToken.balanceOf(user)` (`BToken.sol:146-149`)
  poolEthLiquidity : Nat                 -- `WETH.balanceOf(bToken)` (`ValidationLogic.sol:133`, `BToken.sol:87`)
  auctionEscrowEth : Nat                 -- Escrowed highest bid WETH in `LendPool` (`LiquidateLogic.sol:201-206`)
  loanState        : LoanState           -- `LoanData.state` (`LendPoolLoan.sol:112, 233, 316`)
  loanBorrower     : BendAccount         -- `LoanData.borrower` (`LendPoolLoan.sol:113`)
  loanDebt         : Nat                 -- Accrued loan `borrowAmount` (`GenericLogic.sol:247`)
  nftCustodian     : BendAccount         -- ERC-721 owner of collateral NFT (`LendPoolLoan.sol:105, 206, 333`)
  highestBidder    : Option BendAccount  -- `LoanData.bidderAddress` (`LendPoolLoan.sol:245`)
  highestBid       : Nat                 -- `LoanData.bidPrice` (`LendPoolLoan.sol:246`)
  bidStartTime     : Nat                 -- `LoanData.bidStartTimestamp` (`LendPoolLoan.sol:234`)
  blockTimestamp   : Nat                 -- Current `block.timestamp` (`LiquidateLogic.sol:184, 415`)
  nftFloorPrice    : Nat                 -- `NFTOracle.getAssetPrice(nftAsset)` (`GenericLogic.sol:251`)
  ltvBps           : Nat                 -- NFT collateral LTV (`ValidationLogic.sol:141, 163`)
  liqThresholdBps  : Nat                 -- Liquidation threshold (`GenericLogic.sol:256`)
  liqBonusBps      : Nat                 -- Liquidation bonus (`GenericLogic.sol:258-260`, 500 = 5% → 95% floor)
  auctionDuration  : Nat                 -- Auction duration in seconds (`LiquidateLogic.sol:183, 414`)
  paused           : Bool                -- `LendPool._paused` (`LendPool.sol:96-98, 721-732`)
  reserveAsset     : TokenSpec           -- Underlying WETH reserve (`specWeth`)

def updBal (f : BendAccount → Nat) (a : BendAccount) (v : Nat) : BendAccount → Nat := fun x => if x == a then v else f x
def sumBEth (bal : BendAccount → Nat) : Nat := bal .alice + bal .bob + bal .liquidator + bal .loanVault
def thresholdPrice (s : BendWorld) : Nat := (s.nftFloorPrice * s.liqThresholdBps) / BIP        -- `GenericLogic.sol:256`
def floorDiscountPrice (s : BendWorld) : Nat := (s.nftFloorPrice * (BIP - s.liqBonusBps)) / BIP -- `GenericLogic.sol:258-260`
def liquidatePrice (s : BendWorld) : Nat := max (floorDiscountPrice s) s.loanDebt               -- `GenericLogic.sol:262-264`

inductive PoolAction where
  | deposit (lender : BendAccount) (amount : Nat) | withdraw (lender : BendAccount) (amount : Nat)
  | borrow (borrower : BendAccount) (amount : Nat) | repay (amount : Nat) | setPause (val : Bool) deriving DecidableEq, Repr
inductive LiquidationAction where
  | auction (who : BendAccount) (bidPrice : Nat) | redeem (repayAmount : Nat)
  | liquidate (extraAmount : Nat) | oracleUpdateAndTick (newFloorPrice dt : Nat) deriving DecidableEq, Repr

/-- Raw pool supply/withdraw/borrow/repay/pause subsystem (`LendPool.sol:129-251, 721-732`,
    `SupplyLogic.sol:55-112`, `BorrowLogic.sol:145-378`, `ValidationLogic.sol:38-193`, `LendPoolLoan.sol:83-211`). -/
def stepPool (s : BendWorld) (act : PoolAction) : RuntimeResult BendWorld :=
  match act with
  | .deposit lender amount =>
      if s.paused then .error (.Revert "LP_IS_PAUSED")
      else if amount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
      else
        let delivered := amount - (amount * s.reserveAsset.flags.feeBps) / BIP
        .ok { s with bEthSupply := s.bEthSupply + amount, poolEthLiquidity := s.poolEthLiquidity + delivered
                     bEthBal := updBal s.bEthBal lender (s.bEthBal lender + amount) }
  | .withdraw lender amount =>
      if s.paused then .error (.Revert "LP_IS_PAUSED")
      else if amount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
      else if s.bEthBal lender < amount then .error (.Revert "VL_NOT_ENOUGH_AVAILABLE_USER_BALANCE")
      else if s.poolEthLiquidity < amount then .error (.Revert "ERC20: transfer amount exceeds balance")
      else .ok { s with bEthSupply := s.bEthSupply - amount, poolEthLiquidity := s.poolEthLiquidity - amount
                        bEthBal := updBal s.bEthBal lender (s.bEthBal lender - amount) }
  | .borrow borrower amount =>
      if s.paused then .error (.Revert "LP_IS_PAUSED")
      else if amount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
      else if s.loanState != .none then .error (.Revert "LP_NFT_HAS_USED_AS_COLLATERAL")
      else if s.nftCustodian != borrower then .error (.Revert "ERC721: transfer caller is not owner")
      else if s.poolEthLiquidity < amount then .error (.Revert "ERC20: transfer amount exceeds balance")
      else if (amount * BIP) / s.ltvBps > s.nftFloorPrice then .error (.Revert "VL_COLLATERAL_CANNOT_COVER_NEW_BORROW")
      else .ok { s with poolEthLiquidity := s.poolEthLiquidity - amount, loanState := .active
                        loanBorrower := borrower, loanDebt := amount, nftCustodian := .loanVault }
  | .repay amount =>
      if s.paused then .error (.Revert "LP_IS_PAUSED")
      else if s.loanState != .active then .error (.Revert "LPL_INVALID_LOAN_STATE")
      else if amount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
      else if s.loanDebt == 0 then .error (.Revert "VL_NO_DEBT_OF_SELECTED_TYPE")
      else
        let repayAmt := min amount s.loanDebt
        if repayAmt == s.loanDebt then .ok { s with poolEthLiquidity := s.poolEthLiquidity + repayAmt, loanDebt := 0, loanState := .repaid, nftCustodian := s.loanBorrower }
        else .ok { s with poolEthLiquidity := s.poolEthLiquidity + repayAmt, loanDebt := s.loanDebt - repayAmt }
  | .setPause val => .ok { s with paused := val }

/-- Raw 48h auction / redeem / liquidate / floor-oracle subsystem (`LendPool.sol:282-358`,
    `LiquidateLogic.sol:123-486`, `ValidationLogic.sol:201-268`, `GenericLogic.sol:215-267`, `LendPoolLoan.sol:216-346`). -/
def stepLiquidation (s : BendWorld) (act : LiquidationAction) : RuntimeResult BendWorld :=
  match act with
  | .auction who bidPrice =>
      if s.paused then .error (.Revert "LP_IS_PAUSED")
      else if bidPrice == 0 then .error (.Revert "VL_INVALID_AMOUNT")
      else match s.loanState with
      | .active =>
          if s.loanDebt ≤ thresholdPrice s then .error (.Revert "LP_BORROW_NOT_EXCEED_LIQUIDATION_THRESHOLD")
          else if bidPrice < s.loanDebt then .error (.Revert "LPL_BID_PRICE_LESS_THAN_BORROW")
          else if bidPrice < liquidatePrice s then .error (.Revert "LPL_BID_PRICE_LESS_THAN_LIQUIDATION_PRICE")
          else .ok { s with loanState := .auction, bidStartTime := s.blockTimestamp, highestBidder := some who, highestBid := bidPrice, auctionEscrowEth := bidPrice }
      | .auction =>
          let minDelta := (s.loanDebt * ONE_PCT) / BIP
          if bidPrice < s.loanDebt then .error (.Revert "LPL_BID_PRICE_LESS_THAN_BORROW")
          else if s.blockTimestamp > s.bidStartTime + s.auctionDuration then .error (.Revert "LPL_BID_AUCTION_DURATION_HAS_END")
          else if bidPrice < s.highestBid + minDelta then .error (.Revert "LPL_BID_PRICE_LESS_THAN_HIGHEST_PRICE")
          else .ok { s with highestBidder := some who, highestBid := bidPrice, auctionEscrowEth := bidPrice }
      | _ => .error (.Revert "LPL_INVALID_LOAN_STATE")
  | .redeem repayAmount =>
      if s.paused then .error (.Revert "LP_IS_PAUSED")
      else if s.loanState != .auction then .error (.Revert "LPL_INVALID_LOAN_STATE")
      else if s.highestBidder.isNone then .error (.Revert "LPL_INVALID_BIDDER_ADDRESS")
      else if repayAmount == 0 then .error (.Revert "VL_INVALID_AMOUNT")
      else if s.blockTimestamp > s.bidStartTime + s.auctionDuration then .error (.Revert "LPL_BID_REDEEM_DURATION_HAS_END")
      else if repayAmount > (s.loanDebt * MAX_REDEEM_REPAY_BPS) / BIP then .error (.Revert "LP_AMOUNT_GREATER_THAN_MAX_REPAY")
      else .ok { s with poolEthLiquidity := s.poolEthLiquidity + repayAmount, loanDebt := s.loanDebt - repayAmount, loanState := .active, auctionEscrowEth := 0, highestBidder := none, highestBid := 0, bidStartTime := 0 }
  | .liquidate extraAmount =>
      if s.paused then .error (.Revert "LP_IS_PAUSED")
      else if s.loanState != .auction then .error (.Revert "LPL_INVALID_LOAN_STATE")
      else match s.highestBidder with
      | none => .error (.Revert "LPL_INVALID_BIDDER_ADDRESS")
      | some winner =>
          if s.blockTimestamp ≤ s.bidStartTime + s.auctionDuration then .error (.Revert "LPL_BID_AUCTION_DURATION_NOT_END")
          else if s.highestBid < s.loanDebt && extraAmount < s.loanDebt - s.highestBid then .error (.Revert "LP_AMOUNT_LESS_THAN_EXTRA_DEBT")
          else .ok { s with poolEthLiquidity := s.poolEthLiquidity + s.loanDebt, loanDebt := 0, loanState := .defaulted, nftCustodian := winner, auctionEscrowEth := 0, highestBidder := none, highestBid := 0 }
  | .oracleUpdateAndTick newFloorPrice dt => .ok { s with nftFloorPrice := newFloorPrice, blockTimestamp := s.blockTimestamp + dt }

/-- **BendDAO Global Custody & Pool Liquidity Conservation Invariant**. -/
def BendGlobalInv (s : BendWorld) : Prop :=
  sumBEth s.bEthBal = s.bEthSupply ∧ s.poolEthLiquidity + s.loanDebt = s.bEthSupply ∧
  ((s.loanState = .active ∨ s.loanState = .auction) → s.nftCustodian = .loanVault) ∧
  (s.loanState = .auction → s.auctionEscrowEth = s.highestBid ∧ s.highestBidder.isSome) ∧
  (s.loanState ≠ .auction → s.auctionEscrowEth = 0 ∧ s.highestBid = 0 ∧ s.highestBidder = none) ∧
  ((s.loanState = .none ∨ s.loanState = .repaid ∨ s.loanState = .defaulted) → s.loanDebt = 0) ∧
  0 < s.ltvBps ∧ s.ltvBps ≤ BIP ∧ s.liqBonusBps ≤ BIP ∧ s.reserveAsset.flags.feeBps = 0

/-- Wrapper-free composed BendDAO protocol (`stepPool` + `stepLiquidation`). -/
def bendDaoSystem (init : BendWorld → Prop) : EvmSystem BendWorld (Action2 PoolAction LiquidationAction) :=
  compose2 init stepPool stepLiquidation
private theorem sum_upd (bal : BendAccount → Nat) (a : BendAccount) (v : Nat) :
    sumBEth (updBal bal a v) + bal a = sumBEth bal + v ∧ bal a ≤ sumBEth bal := by cases a <;> simp [sumBEth, updBal] <;> omega

theorem stepPool_preserves_inv (s : BendWorld) (act : PoolAction) (s' : BendWorld)
    (hInv : BendGlobalInv s) (hStep : stepPool s act = .ok s') : BendGlobalInv s' := by
  rcases hInv with ⟨hSum, hLiq, hCust, hAuc, hNoAuc, hZero, hLtvPos, hLtvLe, hBon, hFee0⟩
  cases act with
  | deposit lender amount =>
      simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
      have ⟨h1, _⟩ := sum_upd s.bEthBal lender (s.bEthBal lender + amount)
      have hDel : amount - (amount * s.reserveAsset.flags.feeBps) / BIP = amount := by simp [hFee0]
      exact ⟨by omega, by omega, hCust, hAuc, hNoAuc, hZero, hLtvPos, hLtvLe, hBon, hFee0⟩
  | withdraw lender amount =>
      simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩
      injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
      have ⟨h1, hLe⟩ := sum_upd s.bEthBal lender (s.bEthBal lender - amount)
      exact ⟨by omega, by omega, hCust, hAuc, hNoAuc, hZero, hLtvPos, hLtvLe, hBon, hFee0⟩
  | borrow borrower amount =>
      simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSt, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hPool, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hNone : s.loanState = .none := by cases hs : s.loanState <;> simp_all
      have hDebt0 : s.loanDebt = 0 := hZero (Or.inl hNone); have hNA := hNoAuc (by simp [hNone])
      injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
      exact ⟨hSum, by omega, fun _ => rfl, by simp, fun _ => hNA, by simp, hLtvPos, hLtvLe, hBon, hFee0⟩
  | repay amount =>
      simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSt, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hAct : s.loanState = .active := by cases hs : s.loanState <;> simp_all
      have hNA := hNoAuc (by simp [hAct])
      by_cases hFull : (min amount s.loanDebt == s.loanDebt) = true
      · simp only [hFull, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
        have hMin : min amount s.loanDebt = s.loanDebt := by simpa using hFull
        exact ⟨hSum, by omega, by simp, by simp, fun _ => hNA, fun _ => rfl, hLtvPos, hLtvLe, hBon, hFee0⟩
      · simp only [hFull, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
        exact ⟨hSum, by omega, hCust, hAuc, hNoAuc, by simp [hAct], hLtvPos, hLtvLe, hBon, hFee0⟩
  | setPause val => simp only [stepPool] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSum, hLiq, hCust, hAuc, hNoAuc, hZero, hLtvPos, hLtvLe, hBon, hFee0⟩

theorem stepLiquidation_preserves_inv (s : BendWorld) (act : LiquidationAction) (s' : BendWorld)
    (hInv : BendGlobalInv s) (hStep : stepLiquidation s act = .ok s') : BendGlobalInv s' := by
  rcases hInv with ⟨hSum, hLiq, hCust, hAuc, hNoAuc, hZero, hLtvPos, hLtvLe, hBon, hFee0⟩
  cases act with
  | auction who bidPrice =>
      simp only [stepLiquidation] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hs : s.loanState <;> simp only [hs] at hStep
      · cases hStep
      · rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
        exact ⟨hSum, hLiq, fun _ => hCust (Or.inl hs), fun _ => ⟨rfl, rfl⟩, by simp, by simp, hLtvPos, hLtvLe, hBon, hFee0⟩
      · rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
        rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
        exact ⟨hSum, hLiq, fun _ => hCust (Or.inr hs), fun _ => ⟨rfl, rfl⟩, by simp, by simp, hLtvPos, hLtvLe, hBon, hFee0⟩
      · cases hStep
      · cases hStep
  | redeem repayAmount =>
      simp only [stepLiquidation] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSt, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hMax, hStep⟩
      have hIsAuc : s.loanState = .auction := by cases hs : s.loanState <;> simp_all
      have hLeDebt : repayAmount ≤ s.loanDebt := by simp only [MAX_REDEEM_REPAY_BPS, BIP] at hMax; omega
      injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
      exact ⟨hSum, by omega, fun _ => hCust (Or.inr hIsAuc), by simp, fun _ => ⟨rfl, rfl, rfl⟩, by simp, hLtvPos, hLtvLe, hBon, hFee0⟩
  | liquidate extraAmount =>
      simp only [stepLiquidation] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      cases hb : s.highestBidder with
      | none => simp [hb] at hStep
      | some winner =>
          simp only [hb] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
          injection hStep with hEq; subst hEq; unfold BendGlobalInv; dsimp only
          exact ⟨hSum, by omega, by simp, by simp, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, hLtvPos, hLtvLe, hBon, hFee0⟩
  | oracleUpdateAndTick newFloorPrice dt =>
      simp only [stepLiquidation] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSum, hLiq, hCust, hAuc, hNoAuc, hZero, hLtvPos, hLtvLe, hBon, hFee0⟩

/-- **Inductive NFT Custody & Pool Liquidity Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem benddao_custody_liquidity_inductive (init : BendWorld → Prop) (hInit : ∀ s, init s → BendGlobalInv s) :
    ∀ s, Reachable (bendDaoSystem init) s → BendGlobalInv s :=
  compose2_inductive_invariant init BendGlobalInv stepPool stepLiquidation hInit stepPool_preserves_inv stepLiquidation_preserves_inv

def witnessBendInit : BendWorld :=
  { bEthSupply := 50, bEthBal := fun a => match a with | .alice => 50 | _ => 0, poolEthLiquidity := 50,
    auctionEscrowEth := 0, loanState := .none, loanBorrower := .bob, loanDebt := 0, nftCustodian := .bob,
    highestBidder := none, highestBid := 0, bidStartTime := 0, blockTimestamp := 1_000, nftFloorPrice := 100, ltvBps := 4_000,
    liqThresholdBps := 9_000, liqBonusBps := 500, auctionDuration := AUCTION_DURATION_48H, paused := false, reserveAsset := specWeth }
def witnessBorrowed : BendWorld := { witnessBendInit with poolEthLiquidity := 10, loanState := .active, loanBorrower := .bob, loanDebt := 40, nftCustodian := .loanVault }
def witnessFloorCrash : BendWorld := { witnessBorrowed with nftFloorPrice := 30, blockTimestamp := 1_001 }
theorem witnessBendInit_valid : BendGlobalInv witnessBendInit := by simp [BendGlobalInv, sumBEth, witnessBendInit, BIP, specWeth]

/-- **Real Seam / Counterexample Theorem (NFT Floor-Price Crash → Unbiddable Auction, Bad Debt & Bank-Run DoS)**
    (`LiquidateLogic.sol:164-172`, `GenericLogic.sol:256-264`, `ValidationLogic.sol:265-267`, `BToken.sol:77-90`). -/
theorem counterexample_benddao_bad_debt_bank_run_seam :
    BendGlobalInv witnessBendInit ∧
    (∃ s1 s2,
      stepPool witnessBendInit (.borrow .bob 40) = .ok s1 ∧ BendGlobalInv s1 ∧
      stepLiquidation s1 (.oracleUpdateAndTick 30 1) = .ok s2 ∧ BendGlobalInv s2 ∧
      s2.nftFloorPrice < s2.loanDebt ∧
      (∀ bidPrice, 0 < bidPrice → bidPrice ≤ s2.nftFloorPrice →
        stepLiquidation s2 (.auction .liquidator bidPrice) = .error (.Revert "LPL_BID_PRICE_LESS_THAN_BORROW")) ∧
      stepLiquidation s2 (.liquidate 0) = .error (.Revert "LPL_INVALID_LOAN_STATE") ∧
      stepPool s2 (.withdraw .alice 50) = .error (.Revert "ERC20: transfer amount exceeds balance")) := by
  have h1 : stepPool witnessBendInit (.borrow .bob 40) = .ok witnessBorrowed := by simp [stepPool, witnessBendInit, witnessBorrowed, BIP]
  have h2 : stepLiquidation witnessBorrowed (.oracleUpdateAndTick 30 1) = .ok witnessFloorCrash := by simp [stepLiquidation, witnessBorrowed, witnessFloorCrash, witnessBendInit]
  have hInv1 := stepPool_preserves_inv _ _ _ witnessBendInit_valid h1
  have hInv2 := stepLiquidation_preserves_inv _ _ _ hInv1 h2
  refine ⟨witnessBendInit_valid, witnessBorrowed, witnessFloorCrash, h1, hInv1, h2, hInv2, by decide, ?_, ?_, ?_⟩
  · intro bidPrice hPos hLe
    have hNe0 : (bidPrice == 0) = false := by cases bidPrice with | zero => omega | succ _ => rfl
    have hLtDebt : bidPrice < 40 := by simp [witnessFloorCrash, witnessBorrowed, witnessBendInit] at hLe; omega
    simp [stepLiquidation, thresholdPrice, witnessFloorCrash, witnessBorrowed, witnessBendInit, BIP, hNe0, hLtDebt]
  · simp [stepLiquidation, witnessFloorCrash, witnessBorrowed, witnessBendInit]
  · simp [stepPool, witnessFloorCrash, witnessBorrowed, witnessBendInit]

end Evm.Protocols.BendDao
