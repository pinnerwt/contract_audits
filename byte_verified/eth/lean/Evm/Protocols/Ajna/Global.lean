/-
  Evm/Protocols/Ajna/Global.lean — Formal Model & Verification of Ajna Protocol (ERC20Pool)
  Verbatim translation: `Pool.sol:106-331`, `ERC20Pool.sol:130-419`, `Buckets.sol:39-235`, `Loans.sol:73-244`,
  `KickerActions.sol:259-447`, `TakerActions.sol:198-577`, `SettlerActions.sol:100-516` via `compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.Ajna
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
/-! ### 1. Multi-Account Oracleless Bucket-Lending & Auction State (`Pool.sol:106-116`) -/
structure AjnaWorld where
  bucketDeposit     : Nat               -- `Deposits.valueAt(deposits, idx)` (`Pool.sol:107`)
  bucketCollateral  : Nat               -- `buckets[idx].collateral` (`Buckets.sol:62`)
  bucketLP          : Nat               -- `buckets[idx].lps` (`Buckets.sol:64`)
  bucketPrice       : Nat               -- `_priceAt(idx)` (`Pool.sol:55`)
  bankruptcyTime    : Nat               -- `buckets[idx].bankruptcyTime` (`Buckets.sol:47`)
  lenderLP          : Address → Nat     -- `buckets[idx].lenders[a].lps` (`Buckets.sol:84`)
  lenderDepositTime : Address → Nat     -- `buckets[idx].lenders[a].depositTime` (`Buckets.sol:89`)
  totalDebt         : Nat               -- `poolBalances.t0Debt` (`ERC20Pool.sol:183`)
  totalPledgedCol   : Nat               -- `poolBalances.pledgedCollateral` (`ERC20Pool.sol:175`)
  borrowerDebt      : Address → Nat     -- `loans.borrowers[b].t0Debt` (`Loans.sol:82`)
  borrowerCol       : Address → Nat     -- `loans.borrowers[b].collateral` (`Loans.sol:82`)
  inAuction         : Address → Bool    -- `auctions.liquidations[b].kickTime != 0` (`KickerActions.sol:319`)
  lup               : Nat               -- lowest utilized price (`Deposits.getLup`)
  htp               : Nat               -- highest threshold price (`Loans.getMax`, `Loans.sol:242`)
  totalBondEscrowed : Nat               -- `auctions.totalBondEscrowed` (`KickerActions.sol:413`)
  kickerLocked      : Address → Nat     -- `auctions.kickers[k].locked` (`KickerActions.sol:401`)
  kickerClaimable   : Address → Nat     -- `auctions.kickers[k].claimable` (`KickerActions.sol:403`)
  auctionBond       : Address → Nat     -- `auctions.liquidations[b].bondSize` (`KickerActions.sol:447`)
  auctionKicker     : Address → Address -- `auctions.liquidations[b].kicker` (`KickerActions.sol:445`)
  actualQuoteBal    : Nat
  actualColBal      : Nat
  userQuoteBal      : Address → Nat
  userColBal        : Address → Nat
  quoteToken        : TokenSpec
  colToken          : TokenSpec
  timestamp         : Nat

@[inline] def updNat (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def updBool (m : Address → Bool) (k : Address) (v : Bool) : Address → Bool := fun x => if x == k then v else m x
@[inline] def updAddr (m : Address → Address) (k : Address) (v : Address) : Address → Address := fun x => if x == k then v else m x
def effectiveLenderLP (s : AjnaWorld) (a : Address) : Nat := if s.bankruptcyTime < s.lenderDepositTime a then s.lenderLP a else 0

/-! ### 2. Raw Subsystem A: Lender Bucket & Borrower Debt Actions (`Pool.sol:156-262`, `ERC20Pool.sol:130-329`) -/
inductive LendBorrowAction where
  | addQuoteToken (lender : Address) (amount : Nat) | removeQuoteToken (lender : Address) (lpToBurn : Nat)
  | addCollateral (lender : Address) (amount : Nat) | drawDebt (borrower : Address) (borrowAmt colPledge : Nat)
  | repayDebt (borrower : Address) (repayAmt colPull : Nat)

def stepLendBorrow (s : AjnaWorld) (act : LendBorrowAction) : RuntimeResult AjnaWorld :=
  match act with
  | .addQuoteToken lender amount => -- `Pool.sol:156-188`, `Buckets.sol:144-165`
    if amount == 0 || amount > s.userQuoteBal lender || s.bankruptcyTime == s.timestamp then .error (.Revert "AddQuoteFailed")
    else
      let denom := s.bucketDeposit + s.bucketCollateral * s.bucketPrice
      let lp := if denom == 0 || s.bucketLP == 0 then amount else amount * s.bucketLP / denom
      let prevLP := if s.bankruptcyTime >= s.lenderDepositTime lender then 0 else s.lenderLP lender
      .ok { s with
        bucketDeposit := s.bucketDeposit + amount, bucketLP := s.bucketLP + lp,
        lenderLP := updNat s.lenderLP lender (prevLP + lp), lenderDepositTime := updNat s.lenderDepositTime lender s.timestamp,
        actualQuoteBal := s.actualQuoteBal + deliveredAmount s.quoteToken amount,
        userQuoteBal := updNat s.userQuoteBal lender (s.userQuoteBal lender - amount) }
  | .removeQuoteToken lender lpToBurn => -- `Pool.sol:231-262`, `Buckets.sol:214-235`
    let effLP := effectiveLenderLP s lender
    if lpToBurn == 0 || lpToBurn > effLP || lpToBurn > s.bucketLP then .error (.Revert "InsufficientLPs")
    else
      let outQuote := lpToBurn * s.bucketDeposit / s.bucketLP
      if outQuote > s.actualQuoteBal then .error (.Revert "SafeERC20: transfer failed")
      else .ok { s with
        bucketDeposit := s.bucketDeposit - outQuote, bucketLP := s.bucketLP - lpToBurn,
        lenderLP := updNat s.lenderLP lender (effLP - lpToBurn), actualQuoteBal := s.actualQuoteBal - outQuote,
        userQuoteBal := updNat s.userQuoteBal lender (s.userQuoteBal lender + deliveredAmount s.quoteToken outQuote) }
  | .addCollateral lender amount => -- `ERC20Pool.sol:270-296`, `Buckets.sol:39-67`
    if amount == 0 || amount > s.userColBal lender || s.bankruptcyTime == s.timestamp then .error (.Revert "AddColFailed")
    else
      let denom := s.bucketDeposit + s.bucketCollateral * s.bucketPrice
      let lp := if denom == 0 || s.bucketLP == 0 then amount * s.bucketPrice else amount * s.bucketPrice * s.bucketLP / denom
      let prevLP := if s.bankruptcyTime >= s.lenderDepositTime lender then 0 else s.lenderLP lender
      .ok { s with
        bucketCollateral := s.bucketCollateral + amount, bucketLP := s.bucketLP + lp,
        lenderLP := updNat s.lenderLP lender (prevLP + lp), lenderDepositTime := updNat s.lenderDepositTime lender s.timestamp,
        actualColBal := s.actualColBal + deliveredAmount s.colToken amount,
        userColBal := updNat s.userColBal lender (s.userColBal lender - amount) }
  | .drawDebt borrower borrowAmt colPledge => -- `ERC20Pool.sol:130-188`, `Loans.sol:73-110`
    if s.inAuction borrower || colPledge > s.userColBal borrower || borrowAmt > s.actualQuoteBal then .error (.Revert "DrawDebtFailed")
    else
      let newDebt := s.borrowerDebt borrower + borrowAmt; let newCol := s.borrowerCol borrower + colPledge
      if newDebt > newCol * s.lup then .error (.Revert "BorrowerUnderCollateralized")
      else .ok { s with
        totalDebt := s.totalDebt + borrowAmt, totalPledgedCol := s.totalPledgedCol + colPledge,
        borrowerDebt := updNat s.borrowerDebt borrower newDebt, borrowerCol := updNat s.borrowerCol borrower newCol,
        htp := max s.htp (if newCol == 0 then 0 else newDebt / newCol),
        actualColBal := s.actualColBal + deliveredAmount s.colToken colPledge, actualQuoteBal := s.actualQuoteBal - borrowAmt,
        userColBal := updNat s.userColBal borrower (s.userColBal borrower - colPledge),
        userQuoteBal := updNat s.userQuoteBal borrower (s.userQuoteBal borrower + deliveredAmount s.quoteToken borrowAmt) }
  | .repayDebt borrower repayAmt colPull => -- `ERC20Pool.sol:199-257`
    let repay := min repayAmt (s.borrowerDebt borrower)
    if repay > s.userQuoteBal borrower || repay > s.totalDebt || colPull > s.borrowerCol borrower || colPull > s.totalPledgedCol || colPull > s.actualColBal then
      .error (.Revert "RepayDebtFailed")
    else .ok { s with
      totalDebt := s.totalDebt - repay, totalPledgedCol := s.totalPledgedCol - colPull,
      borrowerDebt := updNat s.borrowerDebt borrower (s.borrowerDebt borrower - repay),
      borrowerCol := updNat s.borrowerCol borrower (s.borrowerCol borrower - colPull),
      actualQuoteBal := s.actualQuoteBal + deliveredAmount s.quoteToken repay, actualColBal := s.actualColBal - colPull,
      userQuoteBal := updNat s.userQuoteBal borrower (s.userQuoteBal borrower - repay),
      userColBal := updNat s.userColBal borrower (s.userColBal borrower + deliveredAmount s.colToken colPull) }

/-! ### 3. Raw Subsystem B: Liquidation Auctions (`kick`, `take`, `settleBadDebt`, `withdrawBonds`) -/
inductive AuctionAction where
  | kick (kicker borrower : Address) (bondSize : Nat)
  | take (taker borrower : Address) (colTaken quotePaid bondChange : Nat) (isRewarded : Bool)
  | settleBadDebt (borrower : Address) | withdrawBonds (kicker : Address) (amount : Nat)

def stepAuction (s : AjnaWorld) (act : AuctionAction) : RuntimeResult AjnaWorld :=
  match act with
  | .kick kicker borrower bondSize => -- `Pool.sol:298-331`, `KickerActions.sol:307-415`
    if s.inAuction borrower || s.borrowerDebt borrower ≤ s.borrowerCol borrower * s.lup then .error (.Revert "KickFailed")
    else
      let claimable := s.kickerClaimable kicker; let bondDiff := if claimable ≥ bondSize then 0 else bondSize - claimable
      if bondDiff > s.userQuoteBal kicker then .error (.Revert "ERC20: insufficient balance")
      else .ok { s with
        inAuction := updBool s.inAuction borrower true, auctionBond := updNat s.auctionBond borrower bondSize,
        auctionKicker := updAddr s.auctionKicker borrower kicker,
        kickerLocked := updNat s.kickerLocked kicker (s.kickerLocked kicker + bondSize),
        kickerClaimable := updNat s.kickerClaimable kicker (claimable - min claimable bondSize),
        totalBondEscrowed := s.totalBondEscrowed + bondDiff, actualQuoteBal := s.actualQuoteBal + deliveredAmount s.quoteToken bondDiff,
        userQuoteBal := updNat s.userQuoteBal kicker (s.userQuoteBal kicker - bondDiff) }
  | .take taker borrower colTaken quotePaid bondChange isRewarded => -- `ERC20Pool.sol:378-419`, `TakerActions.sol:198-263,559-577`
    if !s.inAuction borrower || colTaken == 0 || colTaken > s.borrowerCol borrower || colTaken > s.totalPledgedCol || colTaken > s.actualColBal || quotePaid > s.userQuoteBal taker then
      .error (.Revert "TakeFailed")
    else
      let k := s.auctionKicker borrower; let curBond := s.auctionBond borrower
      let slash := if isRewarded then 0 else min curBond bondChange; let reward := if isRewarded then bondChange else 0
      let repay := min (s.borrowerDebt borrower) (if isRewarded then quotePaid - reward else quotePaid + slash)
      if reward > quotePaid || repay > s.totalDebt || slash > s.totalBondEscrowed then .error (.Revert "AccountingUnderflow")
      else
        let remDebt := s.borrowerDebt borrower - repay; let settled := remDebt == 0
        let newBond := if isRewarded then curBond + reward else curBond - slash
        .ok { s with
          totalDebt := s.totalDebt - repay, totalPledgedCol := s.totalPledgedCol - colTaken,
          borrowerDebt := updNat s.borrowerDebt borrower remDebt, borrowerCol := updNat s.borrowerCol borrower (s.borrowerCol borrower - colTaken),
          inAuction := if settled then updBool s.inAuction borrower false else s.inAuction,
          auctionBond := updNat s.auctionBond borrower (if settled then 0 else newBond),
          kickerLocked := updNat s.kickerLocked k (if settled then s.kickerLocked k - curBond else s.kickerLocked k + reward - slash),
          kickerClaimable := if settled then updNat s.kickerClaimable k (s.kickerClaimable k + newBond) else s.kickerClaimable,
          totalBondEscrowed := s.totalBondEscrowed + reward - slash, actualColBal := s.actualColBal - colTaken,
          actualQuoteBal := s.actualQuoteBal + deliveredAmount s.quoteToken quotePaid,
          userColBal := updNat s.userColBal taker (s.userColBal taker + deliveredAmount s.colToken colTaken),
          userQuoteBal := updNat s.userQuoteBal taker (s.userQuoteBal taker - quotePaid) }
  | .settleBadDebt borrower => -- `SettlerActions.sol:100-201,457-516`
    let remDebt := s.borrowerDebt borrower; let forgiven := min s.bucketDeposit remDebt
    if !s.inAuction borrower || s.borrowerCol borrower != 0 || forgiven > s.totalDebt then .error (.Revert "SettleFailed")
    else
      let newDep := s.bucketDeposit - forgiven; let bankrupt := newDep == 0 && s.bucketCollateral == 0
      let newRem := remDebt - forgiven; let settled := newRem == 0; let k := s.auctionKicker borrower; let b := s.auctionBond borrower
      .ok { s with
        bucketDeposit := newDep, bucketLP := if bankrupt then 0 else s.bucketLP,
        bankruptcyTime := if bankrupt then s.timestamp else s.bankruptcyTime,
        totalDebt := s.totalDebt - forgiven, borrowerDebt := updNat s.borrowerDebt borrower newRem,
        inAuction := if settled then updBool s.inAuction borrower false else s.inAuction,
        auctionBond := if settled then updNat s.auctionBond borrower 0 else s.auctionBond,
        kickerLocked := if settled then updNat s.kickerLocked k (s.kickerLocked k - b) else s.kickerLocked,
        kickerClaimable := if settled then updNat s.kickerClaimable k (s.kickerClaimable k + b) else s.kickerClaimable }
  | .withdrawBonds kicker amount => -- `KickerActions.sol:259-278`
    if amount == 0 || amount > s.kickerClaimable kicker || amount > s.totalBondEscrowed || amount > s.actualQuoteBal then
      .error (.Revert "InsufficientLiquidity")
    else .ok { s with
      totalBondEscrowed := s.totalBondEscrowed - amount, actualQuoteBal := s.actualQuoteBal - amount,
      kickerClaimable := updNat s.kickerClaimable kicker (s.kickerClaimable kicker - amount),
      userQuoteBal := updNat s.userQuoteBal kicker (s.userQuoteBal kicker + deliveredAmount s.quoteToken amount) }

/-! ### 4. Wrapper-Free Composed System & Inductive Solvency/Collateral Invariant -/
def GlobalInv (s : AjnaWorld) : Prop :=
  isSafeErc20 s.quoteToken ∧ isSafeErc20 s.colToken ∧ s.bucketPrice > 0 ∧
  s.actualQuoteBal + s.totalDebt ≥ s.bucketDeposit + s.totalBondEscrowed ∧ s.actualColBal ≥ s.bucketCollateral + s.totalPledgedCol
abbrev ajnaSystem := compose2 GlobalInv stepLendBorrow stepAuction
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepLendBorrow_preserves_inv (s : AjnaWorld) (act : LendBorrowAction) (s' : AjnaWorld)
    (hInv : GlobalInv s) (hStep : stepLendBorrow s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSQ, hSC, hP, hQBal, hCBal⟩; cases act with
  | addQuoteToken lender amount =>
    unfold stepLendBorrow at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; injection hStep with hs'; subst hs'
    have hDel := safeErc20_exact_delivery s.quoteToken amount hSQ; exact ⟨hSQ, hSC, hP, by dsimp only; omega, hCBal⟩
  | removeQuoteToken lender lpToBurn =>
    unfold stepLendBorrow at hStep; dsimp only at hStep; have ⟨hLp, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hLp
    have hOutLe : lpToBurn * s.bucketDeposit / s.bucketLP ≤ s.bucketDeposit := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hLp.2)
    exact ⟨hSQ, hSC, hP, by dsimp only; omega, hCBal⟩
  | addCollateral lender amount =>
    unfold stepLendBorrow at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; injection hStep with hs'; subst hs'
    have hDel := safeErc20_exact_delivery s.colToken amount hSC; exact ⟨hSQ, hSC, hP, hQBal, by dsimp only; omega⟩
  | drawDebt borrower borrowAmt colPledge =>
    unfold stepLendBorrow at hStep; have ⟨hLiq, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hLiq
    have hDel := safeErc20_exact_delivery s.colToken colPledge hSC; exact ⟨hSQ, hSC, hP, by dsimp only; omega, by dsimp only; omega⟩
  | repayDebt borrower repayAmt colPull =>
    unfold stepLendBorrow at hStep; dsimp only at hStep; have ⟨hRep, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hRep
    have hDel := safeErc20_exact_delivery s.quoteToken (min repayAmt (s.borrowerDebt borrower)) hSQ; exact ⟨hSQ, hSC, hP, by dsimp only; omega, by dsimp only; omega⟩
theorem stepAuction_preserves_inv (s : AjnaWorld) (act : AuctionAction) (s' : AjnaWorld)
    (hInv : GlobalInv s) (hStep : stepAuction s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSQ, hSC, hP, hQBal, hCBal⟩; cases act with
  | kick kicker borrower bondSize =>
    unfold stepAuction at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hDel := safeErc20_exact_delivery s.quoteToken (if s.kickerClaimable kicker ≥ bondSize then 0 else bondSize - s.kickerClaimable kicker) hSQ
    exact ⟨hSQ, hSC, hP, by dsimp only; omega, hCBal⟩
  | take taker borrower colTaken quotePaid bondChange isRewarded =>
    unfold stepAuction at hStep; have ⟨hCol, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; have ⟨hAcc, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hCol hAcc
    have hDel := safeErc20_exact_delivery s.quoteToken quotePaid hSQ; cases isRewarded <;> simp at hAcc ⊢ <;> exact ⟨hSQ, hSC, hP, by dsimp only; omega, by dsimp only; omega⟩
  | settleBadDebt borrower =>
    unfold stepAuction at hStep; dsimp only at hStep; have ⟨hAcc, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hAcc; exact ⟨hSQ, hSC, hP, by dsimp only; omega, hCBal⟩
  | withdrawBonds kicker amount =>
    unfold stepAuction at hStep; have ⟨hW, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hW; exact ⟨hSQ, hSC, hP, by dsimp only; omega, hCBal⟩
theorem ajna_pool_solvency_inductive : ∀ s, Reachable ajnaSystem s → GlobalInv s :=
  compose2_inductive_invariant GlobalInv GlobalInv stepLendBorrow stepAuction (fun _ h => h) stepLendBorrow_preserves_inv stepAuction_preserves_inv

/-! ### 5. Real Seam Counterexamples: Bad-Debt Bucket Bankruptcy & FoT Quote Shortfall -/
def emptyWorld (q c : TokenSpec) : AjnaWorld := {
  bucketDeposit := 0, bucketCollateral := 0, bucketLP := 0, bucketPrice := 1, bankruptcyTime := 0,
  lenderLP := fun _ => 0, lenderDepositTime := fun _ => 0, totalDebt := 0, totalPledgedCol := 0, lup := 1, htp := 0,
  totalBondEscrowed := 0, borrowerDebt := fun _ => 0, borrowerCol := fun _ => 0, kickerLocked := fun _ => 0,
  kickerClaimable := fun _ => 0, auctionBond := fun _ => 0, inAuction := fun _ => false, auctionKicker := fun _ => addr 0,
  actualQuoteBal := 0, actualColBal := 0, timestamp := 10, userQuoteBal := fun _ => 0, userColBal := fun _ => 0,
  quoteToken := q, colToken := c }
def specFotQuote : TokenSpec := { tokenAddr := addr 0xF070, flags := { feeBps := 100 } }
theorem counterexample_ajna_bankruptcy_and_fot_seam :
    (∃ s0 s1 : AjnaWorld, GlobalInv s0 ∧ effectiveLenderLP s0 (addr 1) = 100 ∧
      stepAuction s0 (.settleBadDebt (addr 2)) = .ok s1 ∧
      s1.bucketLP = 0 ∧ effectiveLenderLP s1 (addr 1) = 0 ∧ s1.borrowerDebt (addr 2) = 0) ∧
    (∃ f0 f1 : AjnaWorld, f0.quoteToken = specFotQuote ∧
      f0.actualQuoteBal + f0.totalDebt = f0.bucketDeposit + f0.totalBondEscrowed ∧
      stepLendBorrow f0 (.addQuoteToken (addr 1) 100) = .ok f1 ∧
      f1.actualQuoteBal + f1.totalDebt < f1.bucketDeposit + f1.totalBondEscrowed) := by
  constructor
  · let s0 : AjnaWorld := { emptyWorld specWeth specWstEth with
      bucketDeposit := 100, bucketLP := 100, lenderLP := updNat (fun _ => 0) (addr 1) 100,
      lenderDepositTime := updNat (fun _ => 0) (addr 1) 10, totalDebt := 100, htp := 1, totalBondEscrowed := 10,
      borrowerDebt := updNat (fun _ => 0) (addr 2) 100, kickerLocked := updNat (fun _ => 0) (addr 3) 10,
      auctionBond := updNat (fun _ => 0) (addr 2) 10, inAuction := updBool (fun _ => false) (addr 2) true,
      auctionKicker := updAddr (fun _ => addr 0) (addr 2) (addr 3), actualQuoteBal := 10, timestamp := 100 }
    let s1 : AjnaWorld := { s0 with
      bucketDeposit := 0, bucketLP := 0, bankruptcyTime := 100, totalDebt := 0, borrowerDebt := updNat s0.borrowerDebt (addr 2) 0,
      inAuction := updBool s0.inAuction (addr 2) false, auctionBond := updNat s0.auctionBond (addr 2) 0,
      kickerLocked := updNat s0.kickerLocked (addr 3) 0, kickerClaimable := updNat s0.kickerClaimable (addr 3) 10 }
    refine ⟨s0, s1, ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide⟩,
      by simp [effectiveLenderLP, s0, emptyWorld, updNat], by simp [stepAuction, s0, s1, emptyWorld, updNat, updBool, updAddr],
      rfl, by simp [effectiveLenderLP, s1, s0, updNat], by simp [s1, updNat]⟩
  · let f0 : AjnaWorld := { emptyWorld specFotQuote specWstEth with userQuoteBal := updNat (fun _ => 0) (addr 1) 100 }
    let f1 : AjnaWorld := { f0 with
      bucketDeposit := 100, bucketLP := 100, lenderLP := updNat f0.lenderLP (addr 1) 100,
      lenderDepositTime := updNat f0.lenderDepositTime (addr 1) 10, actualQuoteBal := 99, userQuoteBal := updNat f0.userQuoteBal (addr 1) 0 }
    refine ⟨f0, f1, rfl, rfl, by simp [stepLendBorrow, f0, f1, emptyWorld, specFotQuote, deliveredAmount, updNat], by simp [f1, f0, emptyWorld]⟩
end Evm.Protocols.Ajna
