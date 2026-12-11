/-
  Evm/Protocols/DeriveV2/Global.lean — Formal Verification of Derive / Lyra V2
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/derive/src/`):
    `SubAccounts.sol` (26-499), `assets/CashAsset.sol` (28-572),
    `liquidation/DutchAuction.sol` (43-740), `SecurityModule.sol` (23-151),
    `risk-managers/BaseManager.sol` (31-476), `risk-managers/StandardManager.sol` (37-356).
  Composes raw subsystems (`stepAccount` + `stepLiquidation`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.DeriveV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def WAD : Nat := 1_000_000_000_000_000_000  -- `DecimalMath.UNIT` (`1e18`, `CashAsset.sol:68, 540`)
def BIP : Nat := 10_000
inductive DeriveAccount where | alice | bob | sm | liquidator deriving DecidableEq, Repr, Inhabited
def DeriveAccount.toAddr : DeriveAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .sm => addr 0x5E01 | .liquidator => addr 0x110D

/-- Global Derive / Lyra V2 subaccount, CashAsset, SecurityModule & DutchAuction state. -/
structure DeriveV2World where
  stableBalance               : Nat                 -- `wrappedAsset.balanceOf(CashAsset)` (`CashAsset.sol:322, 538`)
  totalSupply                 : Nat                 -- `CashAsset.totalSupply` (`CashAsset.sol:56`)
  socializedDebt              : Nat                 -- Unbacked cash printed via `socializeLoss` (`CashAsset.sol:411-445`)
  haircutBurned               : Nat                 -- Excess cash burned via withdraw haircut / `donateBalance` (`CashAsset.sol:238-241, 316-340`)
  totalInsolventMM            : Nat                 -- `DutchAuction.totalInsolventMM` (`DutchAuction.sol:63, 211, 583`)
  insolventAuctionActive      : Bool                -- `auctions[acc].ongoing && auctions[acc].insolvent` (`DutchAuction.sol:213-221`)
  insolventAuctionCachedMM    : Nat                 -- `auctions[acc].cachedMM` (`DutchAuction.sol:218`)
  temporaryWithdrawFeeEnabled : Bool                -- `CashAsset.temporaryWithdrawFeeEnabled` (`CashAsset.sol:84, 439`)
  adjustmentsPaused           : Bool                -- `BaseManager.adjustmentsPaused` (`BaseManager.sol:68, 181-185`)
  cashBal                     : DeriveAccount → Nat -- `SubAccounts.balanceAndOrder[acc][cash][0]` (`SubAccounts.sol:45`)
  stableToken                 : TokenSpec           -- `CashAsset.wrappedAsset` (`CashAsset.sol:37`)

def updBal (f : DeriveAccount → Nat) (a : DeriveAccount) (v : Nat) : DeriveAccount → Nat :=
  fun x => if x == a then v else f x
def sumCash (bal : DeriveAccount → Nat) : Nat := bal .alice + bal .bob + bal .sm + bal .liquidator
def isWithdrawBlocked (s : DeriveV2World) : Bool := -- `DutchAuction.getIsWithdrawBlocked` (`DutchAuction.sol:557-564`)
  decide (s.totalInsolventMM > 0 ∧ s.totalInsolventMM > s.cashBal .sm)
def getExchangeRate (s : DeriveV2World) : Nat := -- `CashAsset._getExchangeRate` (`CashAsset.sol:536-543`)
  if s.stableBalance ≥ s.totalSupply then WAD else (s.stableBalance * WAD) / s.totalSupply

inductive AccountAction where
  | deposit (acc : DeriveAccount) (amount : Nat) | transfer (fromAcc toAcc : DeriveAccount) (amount : Nat)
  | withdraw (acc : DeriveAccount) (stableAmount : Nat) | donateBalance (acc : DeriveAccount) (amount : Nat)
  deriving DecidableEq, Repr
inductive LiquidationAction where
  | startInsolventAuction (cachedMM : Nat) | bidInsolventAuction (cashToBidder : Nat)
  | setAdjustmentsPaused (paused : Bool) deriving DecidableEq, Repr

/-- Raw subaccount & CashAsset user subsystem (`SubAccounts.sol:229-235, 369-416`,
    `CashAsset.sol:155-259, 316-340`, `BaseManager.sol:254-265`). -/
def stepAccount (s : DeriveV2World) (act : AccountAction) : RuntimeResult DeriveV2World :=
  match act with
  | .deposit acc amount => -- `CashAsset.sol:155-195`, `BaseManager.sol:261`
      if s.adjustmentsPaused then .error (.Revert "BM_AdjustmentsPaused")
      else if amount == 0 then .error (.Revert "ZeroDeposit")
      else
        let delivered := amount - (amount * s.stableToken.flags.feeBps) / BIP
        .ok { s with stableBalance := s.stableBalance + delivered, totalSupply := s.totalSupply + amount
                     cashBal := updBal s.cashBal acc (s.cashBal acc + amount) }
  | .transfer fromAcc toAcc amount => -- `SubAccounts.sol:229-235, 369-416`, `BaseManager.sol:261`
      if s.adjustmentsPaused then .error (.Revert "BM_AdjustmentsPaused")
      else if fromAcc == toAcc then .error (.Revert "AC_CannotTransferAssetToOneself")
      else if amount == 0 then .error (.Revert "ZeroTransfer")
      else if s.cashBal fromAcc < amount then .error .InsufficientBalance
      else
        let bal1 := updBal s.cashBal fromAcc (s.cashBal fromAcc - amount)
        .ok { s with cashBal := updBal bal1 toAcc (bal1 toAcc + amount) }
  | .withdraw acc stableAmount => -- `CashAsset.sol:203-259`, `DutchAuction.sol:557-564`
      if s.adjustmentsPaused then .error (.Revert "BM_AdjustmentsPaused")
      else if isWithdrawBlocked s then .error (.Revert "CA_WithdrawBlockedByOngoingAuction")
      else if stableAmount == 0 then .error (.Revert "ZeroWithdraw")
      else if s.stableBalance < stableAmount then .error .InsufficientBalance
      else
        let rate := getExchangeRate s
        if s.temporaryWithdrawFeeEnabled && rate == 0 then .error (.Revert "ZeroExchangeRate")
        else
          let cashBurn := if s.temporaryWithdrawFeeEnabled then (stableAmount * WAD) / rate else stableAmount
          if s.cashBal acc < cashBurn then .error .InsufficientBalance
          else if cashBurn < stableAmount then .error (.Revert "InvalidExchangeRate")
          else
            .ok { s with stableBalance := s.stableBalance - stableAmount, totalSupply := s.totalSupply - cashBurn
                         haircutBurned := s.haircutBurned + (cashBurn - stableAmount)
                         cashBal := updBal s.cashBal acc (s.cashBal acc - cashBurn) }
  | .donateBalance acc amount => -- `CashAsset.sol:316-340`
      if s.adjustmentsPaused then .error (.Revert "BM_AdjustmentsPaused")
      else if s.totalSupply ≤ s.stableBalance then .error (.Revert "CA_NotInsolvent")
      else
        let burnt := min amount (s.totalSupply - s.stableBalance)
        if burnt == 0 then .error (.Revert "ZeroDonation")
        else if s.cashBal acc < burnt then .error .InsufficientBalance
        else
          .ok { s with totalSupply := s.totalSupply - burnt, haircutBurned := s.haircutBurned + burnt
                       cashBal := updBal s.cashBal acc (s.cashBal acc - burnt) }

/-- Raw DutchAuction liquidation, SecurityModule payout & CashAsset loss-socialization subsystem
    (`DutchAuction.sol:148-223, 298-351, 416-448, 579-586`, `SecurityModule.sol:114-141`,
     `CashAsset.sol:411-445`, `BaseManager.sol:181-185`). -/
def stepLiquidation (s : DeriveV2World) (act : LiquidationAction) : RuntimeResult DeriveV2World :=
  match act with
  | .startInsolventAuction cachedMM => -- `DutchAuction.sol:166-182, 208-223`
      if s.insolventAuctionActive then .error (.Revert "DA_AuctionAlreadyStarted")
      else if cachedMM == 0 then .error (.Revert "DA_AccountIsAboveMaintenanceMargin")
      else
        .ok { s with insolventAuctionActive := true, insolventAuctionCachedMM := cachedMM
                     totalInsolventMM := s.totalInsolventMM + cachedMM }
  | .bidInsolventAuction cashToBidder => -- `DutchAuction.sol:416-448`, `SecurityModule.sol:114-141`, `CashAsset.sol:411-445`
      if !s.insolventAuctionActive then .error (.Revert "DA_NotOngoingAuction")
      else if cashToBidder == 0 then .error (.Revert "ZeroBid")
      else
        let smPaid := min (s.cashBal .sm) cashToBidder
        let loss := cashToBidder - smPaid
        let bal1 := updBal s.cashBal .sm (s.cashBal .sm - smPaid)
        let bal2 := updBal bal1 .liquidator (bal1 .liquidator + smPaid + loss)
        let newSupply := s.totalSupply + loss
        let newFeeEnabled := if s.temporaryWithdrawFeeEnabled then true else decide (s.stableBalance < newSupply)
        .ok { s with totalSupply := newSupply, socializedDebt := s.socializedDebt + loss
                     totalInsolventMM := s.totalInsolventMM - s.insolventAuctionCachedMM
                     insolventAuctionActive := false, insolventAuctionCachedMM := 0
                     temporaryWithdrawFeeEnabled := newFeeEnabled, cashBal := bal2 }
  | .setAdjustmentsPaused paused => .ok { s with adjustmentsPaused := paused } -- `BaseManager.sol:181-185`

/-- **Derive / Lyra V2 Global Collateral & Bad-Debt Conservation Invariant**. -/
def DeriveV2GlobalInv (s : DeriveV2World) : Prop :=
  sumCash s.cashBal = s.totalSupply ∧
  s.totalSupply + s.haircutBurned = s.stableBalance + s.socializedDebt ∧
  (s.insolventAuctionActive = true → s.totalInsolventMM = s.insolventAuctionCachedMM) ∧
  (s.insolventAuctionActive = false → s.totalInsolventMM = 0) ∧
  s.stableToken.flags.feeBps = 0

def deriveV2System (init : DeriveV2World → Prop) : EvmSystem DeriveV2World (Action2 AccountAction LiquidationAction) :=
  compose2 init stepAccount stepLiquidation

private theorem sum_upd (bal : DeriveAccount → Nat) (a : DeriveAccount) (v : Nat) :
    sumCash (updBal bal a v) + bal a = sumCash bal + v ∧ bal a ≤ sumCash bal := by
  cases a <;> simp [sumCash, updBal] <;> omega

theorem stepAccount_preserves_inv (s : DeriveV2World) (act : AccountAction) (s' : DeriveV2World)
    (hInv : DeriveV2GlobalInv s) (hStep : stepAccount s act = .ok s') : DeriveV2GlobalInv s' := by
  rcases hInv with ⟨hSum, hBack, hActT, hActF, hFee0⟩
  cases act with
  | deposit acc amount =>
      simp only [stepAccount] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [DeriveV2GlobalInv]
      have hDel : amount - amount * s.stableToken.flags.feeBps / BIP = amount := by simp [hFee0]
      have ⟨h1, _⟩ := sum_upd s.cashBal acc (s.cashBal acc + amount); exact ⟨by omega, by omega, hActT, hActF, hFee0⟩
  | transfer fromAcc toAcc amount =>
      simp only [stepAccount] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [DeriveV2GlobalInv]
      have ⟨h1, hLe1⟩ := sum_upd s.cashBal fromAcc (s.cashBal fromAcc - amount)
      have ⟨h2, _⟩ := sum_upd (updBal s.cashBal fromAcc (s.cashBal fromAcc - amount))
        toAcc (updBal s.cashBal fromAcc (s.cashBal fromAcc - amount) toAcc + amount)
      exact ⟨by omega, hBack, hActT, hActF, hFee0⟩
  | withdraw acc stableAmount =>
      simp only [stepAccount] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hStab, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBurnGe, hStep⟩
      injection hStep with hEq; subst hEq; simp only [DeriveV2GlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.cashBal acc
        (s.cashBal acc - if s.temporaryWithdrawFeeEnabled then (stableAmount * WAD) / getExchangeRate s else stableAmount)
      exact ⟨by omega, by omega, hActT, hActF, hFee0⟩
  | donateBalance acc amount =>
      simp only [stepAccount] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [DeriveV2GlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.cashBal acc (s.cashBal acc - min amount (s.totalSupply - s.stableBalance))
      exact ⟨by omega, by omega, hActT, hActF, hFee0⟩

theorem stepLiquidation_preserves_inv (s : DeriveV2World) (act : LiquidationAction) (s' : DeriveV2World)
    (hInv : DeriveV2GlobalInv s) (hStep : stepLiquidation s act = .ok s') : DeriveV2GlobalInv s' := by
  rcases hInv with ⟨hSum, hBack, hActT, hActF, hFee0⟩
  cases act with
  | startInsolventAuction cachedMM =>
      simp only [stepLiquidation] at hStep
      rcases ite_err_eq_ok hStep with ⟨hNotAct, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hFalse : s.insolventAuctionActive = false := by cases h : s.insolventAuctionActive <;> simp_all
      have hMM0 : s.totalInsolventMM = 0 := hActF hFalse
      injection hStep with hEq; subst hEq; simp only [DeriveV2GlobalInv]
      exact ⟨hSum, hBack, (fun _ => by omega), (fun h => by cases h), hFee0⟩
  | bidInsolventAuction cashToBidder =>
      simp only [stepLiquidation] at hStep
      rcases ite_err_eq_ok hStep with ⟨hAct, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      have hTrue : s.insolventAuctionActive = true := by cases h : s.insolventAuctionActive <;> simp_all
      have hMMEq : s.totalInsolventMM = s.insolventAuctionCachedMM := hActT hTrue
      injection hStep with hEq; subst hEq; simp only [DeriveV2GlobalInv]
      have hSmLe : min (s.cashBal .sm) cashToBidder ≤ s.cashBal .sm := Nat.min_le_left _ _
      have ⟨h1, hLe1⟩ := sum_upd s.cashBal .sm (s.cashBal .sm - min (s.cashBal .sm) cashToBidder)
      have ⟨h2, _⟩ := sum_upd (updBal s.cashBal .sm (s.cashBal .sm - min (s.cashBal .sm) cashToBidder))
        .liquidator (updBal s.cashBal .sm (s.cashBal .sm - min (s.cashBal .sm) cashToBidder) .liquidator +
          min (s.cashBal .sm) cashToBidder + (cashToBidder - min (s.cashBal .sm) cashToBidder))
      exact ⟨by omega, by omega, (fun h => by cases h), (fun _ => by omega), hFee0⟩
  | setAdjustmentsPaused paused =>
      simp only [stepLiquidation] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSum, hBack, hActT, hActF, hFee0⟩

/-- **Inductive Subaccount Collateral & Bad-Debt Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem derive_v2_collateral_conservation_inductive (init : DeriveV2World → Prop)
    (hInit : ∀ s, init s → DeriveV2GlobalInv s) :
    ∀ s, Reachable (deriveV2System init) s → DeriveV2GlobalInv s :=
  compose2_inductive_invariant init DeriveV2GlobalInv stepAccount stepLiquidation
    hInit stepAccount_preserves_inv stepLiquidation_preserves_inv

def witnessDeriveState : DeriveV2World := {
  stableBalance := 1_200, totalSupply := 1_200, socializedDebt := 0, haircutBurned := 0,
  totalInsolventMM := 0, insolventAuctionActive := false, insolventAuctionCachedMM := 0,
  temporaryWithdrawFeeEnabled := false, adjustmentsPaused := false,
  cashBal := fun a => match a with | .alice => 1_000 | .bob => 0 | .sm => 200 | .liquidator => 0,
  stableToken := specUsdc }
def witnessAuctionLive : DeriveV2World := { witnessDeriveState with
  totalInsolventMM := 500, insolventAuctionActive := true, insolventAuctionCachedMM := 500 }
def witnessSocialized : DeriveV2World := { witnessDeriveState with
  totalSupply := 1_500, socializedDebt := 300, temporaryWithdrawFeeEnabled := true,
  cashBal := fun a => match a with | .alice => 1_000 | .bob => 0 | .sm => 0 | .liquidator => 500 }
def witnessHaircutExit : DeriveV2World := { witnessSocialized with
  stableBalance := 400, totalSupply := 500, haircutBurned := 200,
  cashBal := fun a => match a with | .alice => 0 | .bob => 0 | .sm => 0 | .liquidator => 500 }
theorem witnessDeriveState_valid : DeriveV2GlobalInv witnessDeriveState :=
  ⟨rfl, rfl, (fun h => by cases h), (fun _ => rfl), rfl⟩

/-- **Real Seam / Counterexample Theorem (Insolvent Auction Lock & Socialized Haircut Seam)**
    (`DutchAuction.sol:208-223, 416-448, 557-564`, `SecurityModule.sol:114-141`, `CashAsset.sol:205, 238-241, 411-445`). -/
theorem counterexample_derive_v2_insolvency_socialization_seam :
    DeriveV2GlobalInv witnessDeriveState ∧
    (∃ s1 s2 s3,
      stepLiquidation witnessDeriveState (.startInsolventAuction 500) = .ok s1 ∧ DeriveV2GlobalInv s1 ∧
      isWithdrawBlocked s1 = true ∧
      stepAccount s1 (.withdraw .alice 500) = .error (.Revert "CA_WithdrawBlockedByOngoingAuction") ∧
      stepLiquidation s1 (.bidInsolventAuction 500) = .ok s2 ∧ DeriveV2GlobalInv s2 ∧
      s2.cashBal .sm = 0 ∧ s2.stableBalance < s2.totalSupply ∧
      s2.temporaryWithdrawFeeEnabled = true ∧ getExchangeRate s2 = 800_000_000_000_000_000 ∧
      stepAccount s2 (.withdraw .alice 800) = .ok s3 ∧ DeriveV2GlobalInv s3 ∧
      s3.cashBal .alice = 0 ∧ s3.haircutBurned = 200) := by
  have h1 : stepLiquidation witnessDeriveState (.startInsolventAuction 500) = .ok witnessAuctionLive := by
    simp [stepLiquidation, witnessDeriveState, witnessAuctionLive]
  have h2 : stepLiquidation witnessAuctionLive (.bidInsolventAuction 500) = .ok witnessSocialized := by
    simp [stepLiquidation, witnessAuctionLive, witnessSocialized, witnessDeriveState]; funext a; cases a <;> rfl
  have h3 : stepAccount witnessSocialized (.withdraw .alice 800) = .ok witnessHaircutExit := by
    simp [stepAccount, isWithdrawBlocked, getExchangeRate, witnessSocialized, witnessHaircutExit,
          witnessDeriveState, WAD]; funext a; cases a <;> rfl
  have hInv1 := stepLiquidation_preserves_inv _ _ _ witnessDeriveState_valid h1
  have hInv2 := stepLiquidation_preserves_inv _ _ _ hInv1 h2
  have hInv3 := stepAccount_preserves_inv _ _ _ hInv2 h3
  refine ⟨witnessDeriveState_valid, witnessAuctionLive, witnessSocialized, witnessHaircutExit,
    h1, hInv1, rfl, ?_, h2, hInv2, rfl, by decide, rfl, ?_, h3, hInv3, rfl, rfl⟩
  · simp [stepAccount, isWithdrawBlocked, witnessAuctionLive, witnessDeriveState]
  · simp [getExchangeRate, witnessSocialized, witnessDeriveState, WAD]

end Evm.Protocols.DeriveV2
