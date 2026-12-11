/-
  Evm/Protocols/Frankencoin/Global.lean — Formal Verification of Frankencoin (`ZCHF`)
  Oracle-Free Challenge-Based CDP (`Frankencoin.sol` + `Position.sol` + `MintingHub.sol` / `MintingHubV2.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/frankencoin/contracts/`):
    - `stablecoin/Frankencoin.sol`: `minterReserve` (`L134-136`), `equity` (`L153-161`), `mintWithReserve` (`L178-189`),
      `burnWithoutReserve` (`L224-234`), `burnFromWithReserve` (`L267-277`), `calculateAssignedReserve` (`L284-294`), `coverLoss` (`L321-330`)
    - `minting/Position.sol`: `price` (`L27`), `adjustPrice` (`L316-338`), `mint` (`L348-352`, `_mint` `L381-387`), `repay` (`L409-421`),
      `_checkCollateral` (`L513-516`), `notifyChallengeStarted` (`L527-532`), `notifyChallengeAverted` (`L537-543`), `notifyChallengeSucceeded` (`L554-575`)
    - `minting/MintingHub.sol` & `minting/v2/MintingHubV2.sol`: `challenge` (`L178-194`/`V2:L156-172`), `bid` (`L207-220`/`V2:L185-198`),
      `_finishChallenge` (`L222-252`/`V2:L200-230`), `_avertChallenge` (`L254-270`/`V2:L232-248`), `_calculatePrice` (`L295-305`/`V2:L271-281`)
  Composes raw `stepPosition` + `stepChallenge` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.Frankencoin
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20
inductive FrankenAccount where | owner | challenger | bidder deriving DecidableEq, Repr, Inhabited
def PPM : Nat := 1000000
def CHALLENGER_REWARD : Nat := 20000
def ONE_DEC18 : Nat := 10 ^ 18
/-- Global Frankencoin (`ZCHF`) + Position + MintingHub state. -/
structure FrankenWorld where
  zchfSupply      : Nat                   -- `Frankencoin.totalSupply()` (`Frankencoin.sol:16`)
  reserveBalance  : Nat                   -- `zchf.balanceOf(address(reserve))` (`Frankencoin.sol:154`)
  minterReserve   : Nat                   -- `minterReserveE6 / 1e6` (`Frankencoin.sol:33, 134-136`)
  equity          : Nat                   -- `equity() = balance - minReserve` (`Frankencoin.sol:153-161`)
  positionColl    : Nat                   -- `collateral.balanceOf(position)` (`Position.sol:340-342`)
  positionDebt    : Nat                   -- `Position.minted` (`Position.sol:32`)
  liqPrice        : Nat                   -- `Position.price` (`Position.sol:27`)
  challengeActive : Bool                  -- active challenge flag (`Position.sol:45`, `MintingHub.sol:37`)
  challengeSize   : Nat                   -- `Position.challengedAmount` (`Position.sol:45`)
  minCollateral   : Nat                   -- `Position.minimumCollateral` (`Position.sol:93`)
  reservePPM      : Nat                   -- `Position.reserveContribution` (`Position.sol:104`)
  feesPPM         : Nat                   -- `Position.calculateCurrentFee()` (`Position.sol:358-360`)
  userZchf        : FrankenAccount → Nat  -- multi-account ZCHF balances (`owner`, `challenger`, `bidder`)
  collToken       : TokenSpec             -- collateral ERC-20 (`Position.sol:88`)
def sumAcc (f : FrankenAccount → Nat) : Nat := f .owner + f .challenger + f .bidder
def updAcc (f : FrankenAccount → Nat) (a : FrankenAccount) (v : Nat) : FrankenAccount → Nat := fun x => if x == a then v else f x
def hasSufficientCollateral (coll minColl atPrice debt : Nat) : Bool := decide ((if coll < minColl then 0 else coll) * atPrice ≥ debt * ONE_DEC18)
def calcRepayment (s : FrankenWorld) (collSold : Nat) : Nat := if s.positionColl == 0 then 0 else (s.positionDebt * collSold) / s.positionColl
def calculateAssignedReserve (s : FrankenWorld) (mintedAmount : Nat) : Nat :=
  let th := (s.reservePPM * mintedAmount) / PPM
  if s.reserveBalance < s.minterReserve then (if s.minterReserve == 0 then 0 else (th * s.reserveBalance) / s.minterReserve) else th
inductive PositionAction where
  | mint (amount : Nat) | adjustPrice (newPrice : Nat) | repay (amount : Nat) deriving DecidableEq, Repr
inductive ChallengeAction where
  | launchChallenge (size minPrice : Nat) | avertChallenge (bidSize : Nat) | bid (bidSize auctionPrice : Nat) deriving DecidableEq, Repr

/-- Subsystem A: raw `Position` transitions (`mint`, `adjustPrice`, `repay`). -/
def stepPosition (s : FrankenWorld) (act : PositionAction) : RuntimeResult FrankenWorld :=
  match act with
  | .mint amount =>
      if s.challengeActive then .error (.Revert "Challenged")
      else if amount == 0 then .error (.Revert "ZeroMint")
      else if !hasSufficientCollateral s.positionColl s.minCollateral s.liqPrice (s.positionDebt + amount) then
        .error (.Revert "InsufficientCollateral")
      else
        let u := (amount * (PPM - s.feesPPM - s.reservePPM)) / PPM
        let rB := s.reserveBalance + (amount - u); let mR := s.minterReserve + (amount * s.reservePPM) / PPM
        .ok { s with zchfSupply := s.zchfSupply + amount, reserveBalance := rB, minterReserve := mR,
                     equity := rB - mR, positionDebt := s.positionDebt + amount,
                     userZchf := updAcc s.userZchf .owner (s.userZchf .owner + u) }
  | .adjustPrice newPrice =>
      if s.challengeActive then .error (.Revert "Challenged")
      else if newPrice > s.liqPrice then
        if newPrice > 3 * s.liqPrice then .error (.Revert "PriceIncreaseTooHigh") else .ok { s with liqPrice := newPrice }
      else if !hasSufficientCollateral s.positionColl s.minCollateral newPrice s.positionDebt then
        .error (.Revert "InsufficientCollateral")
      else .ok { s with liqPrice := newPrice }
  | .repay amount =>
      if amount == 0 || amount > s.positionDebt then .error (.Revert "RepaidTooMuch")
      else
        let ass := calculateAssignedReserve s amount; let th := (s.reservePPM * amount) / PPM
        if th > s.minterReserve then .error (.Revert "ReserveUnderflow")
        else if ass > s.reserveBalance then .error (.Revert "ReserveShortfall")
        else if s.userZchf .owner < amount - ass then .error (.Revert "InsufficientZchf")
        else
          let rB := s.reserveBalance - ass; let mR := s.minterReserve - th
          .ok { s with zchfSupply := s.zchfSupply - amount, reserveBalance := rB, minterReserve := mR,
                       equity := rB - mR, positionDebt := s.positionDebt - amount,
                       userZchf := updAcc s.userZchf .owner (s.userZchf .owner - (amount - ass)) }

/-- Subsystem B: raw `MintingHub` / `MintingHubV2` oracle-free challenge transitions. -/
def stepChallenge (s : FrankenWorld) (act : ChallengeAction) : RuntimeResult FrankenWorld :=
  match act with
  | .launchChallenge size minPrice =>
      if s.challengeActive then .error (.Revert "ChallengeAlreadyActive")
      else if s.liqPrice < minPrice then .error (.Revert "UnexpectedPrice")
      else if size == 0 || (size < s.minCollateral && size < s.positionColl) then .error (.Revert "ChallengeTooSmall")
      else
        let deliv := deliveredAmount s.collToken size
        if deliv == 0 then .error (.Revert "ChallengeTooSmall") else .ok { s with challengeActive := true, challengeSize := deliv }
  | .avertChallenge bidSize =>
      if !s.challengeActive then .error (.Revert "NoActiveChallenge")
      else
        let eff := min bidSize s.challengeSize; let cost := (eff * s.liqPrice) / ONE_DEC18
        if eff == 0 then .error (.Revert "ZeroBid")
        else if s.userZchf .bidder < cost then .error (.Revert "InsufficientZchf")
        else
          let u1 := updAcc s.userZchf .bidder (s.userZchf .bidder - cost)
          .ok { s with challengeSize := s.challengeSize - eff, challengeActive := decide (s.challengeSize > eff),
                       userZchf := updAcc u1 .challenger (u1 .challenger + cost) }
  | .bid bidSize auctionPrice =>
      if !s.challengeActive then .error (.Revert "NoActiveChallenge")
      else if auctionPrice > s.liqPrice then .error (.Revert "PriceAboveLiqPrice")
      else
        let eff := min bidSize s.challengeSize
        if eff == 0 then .error (.Revert "ZeroBid")
        else
          let cSold := min eff s.positionColl; let rep := calcRepayment s cSold; let offer := (auctionPrice * cSold) / ONE_DEC18
          if s.userZchf .bidder < offer then .error (.Revert "InsufficientZchf")
          else
            let rew := (offer * CHALLENGER_REWARD) / PPM; let avail := offer - rew
            let mR := s.minterReserve - (rep * s.reservePPM) / PPM
            let u1 := updAcc s.userZchf .bidder (s.userZchf .bidder - offer)
            let u2 := updAcc u1 .challenger (u1 .challenger + rew)
            if avail ≥ rep then
              let ex := avail - rep; let prof := (s.reservePPM * ex) / PPM; let rB := s.reserveBalance + prof
              .ok { s with zchfSupply := s.zchfSupply - rep, reserveBalance := rB, minterReserve := mR,
                           equity := rB - mR, positionColl := s.positionColl - cSold, positionDebt := s.positionDebt - rep,
                           challengeSize := s.challengeSize - eff, challengeActive := decide (s.challengeSize > eff),
                           userZchf := updAcc u2 .owner (u2 .owner + (ex - prof)) }
            else
              let sf := rep - avail; let fR := min s.reserveBalance sf; let rB := s.reserveBalance - fR
              .ok { s with zchfSupply := s.zchfSupply + (sf - fR) - rep, reserveBalance := rB, minterReserve := mR,
                           equity := rB - mR, positionColl := s.positionColl - cSold, positionDebt := s.positionDebt - rep,
                           challengeSize := s.challengeSize - eff, challengeActive := decide (s.challengeSize > eff), userZchf := u2 }

/-- Global Reserve & Equity Solvency Invariant for Frankencoin (`ZCHF`). -/
def FrankenGlobalInv (s : FrankenWorld) : Prop :=
  s.zchfSupply = s.reserveBalance + sumAcc s.userZchf ∧ s.equity = s.reserveBalance - s.minterReserve ∧
  s.reservePPM ≤ PPM ∧ s.feesPPM + s.reservePPM ≤ PPM ∧ (s.challengeActive = false → s.challengeSize = 0)

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

private theorem div_mul_le_self (a b m : Nat) (hm : m > 0) (hb : b ≤ m) : (a * b) / m ≤ a :=
  Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left a hb)) (Nat.le_of_eq (Nat.mul_div_cancel a hm))

private theorem bid_surplus_ok (sup res uOwn uCh uBid offer rew rep prof : Nat)
    (hSup : sup = res + (uOwn + uCh + uBid)) (hBal : offer ≤ uBid) (hRew : rew ≤ offer)
    (hGe : rep ≤ offer - rew) (hProf : prof ≤ offer - rew - rep) :
    sup - rep = res + prof + (uOwn + (offer - rew - rep - prof) + (uCh + rew) + (uBid - offer)) := by omega

private theorem bid_shortfall_ok (sup res uOwn uCh uBid offer rew rep : Nat)
    (hSup : sup = res + (uOwn + uCh + uBid)) (hBal : offer ≤ uBid) (hRew : rew ≤ offer) (hLt : offer - rew < rep) :
    sup + (rep - (offer - rew) - min res (rep - (offer - rew))) - rep =
    res - min res (rep - (offer - rew)) + (uOwn + (uCh + rew) + (uBid - offer)) := by omega

theorem stepPosition_preserves_inv (s : FrankenWorld) (act : PositionAction) (s' : FrankenWorld)
    (hInv : FrankenGlobalInv s) (hStep : stepPosition s act = .ok s') : FrankenGlobalInv s' := by
  rcases hInv with ⟨hSup, hEq, hResPpm, hFeePpm, hChal⟩; cases act with
  | mint amount =>
      simp only [stepPosition] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hS; subst hS
      have hU := div_mul_le_self amount (PPM - s.feesPPM - s.reservePPM) PPM (by decide) (by omega)
      refine ⟨?_, rfl, hResPpm, hFeePpm, hChal⟩; dsimp only; simp [sumAcc, updAcc] at *; omega
  | adjustPrice newPrice =>
      simp only [stepPosition] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hGt : newPrice > s.liqPrice <;> simp only [hGt, ↓reduceIte] at hStep <;>
        (rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hS; subst hS; exact ⟨hSup, hEq, hResPpm, hFeePpm, hChal⟩)
  | repay amount =>
      simp only [stepPosition] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hAssRes, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hOwnBal, hStep⟩; injection hStep with hS; subst hS
      have hAssLe : calculateAssignedReserve s amount ≤ amount := by
        unfold calculateAssignedReserve; dsimp only
        have hTh : (s.reservePPM * amount) / PPM ≤ amount := by rw [Nat.mul_comm]; exact div_mul_le_self amount s.reservePPM PPM (by decide) hResPpm
        split
        · split
          · omega
          · have hLe := div_mul_le_self ((s.reservePPM * amount) / PPM) s.reserveBalance s.minterReserve (by omega) (by omega); omega
        · exact hTh
      refine ⟨?_, rfl, hResPpm, hFeePpm, hChal⟩; dsimp only; simp [sumAcc, updAcc] at *; omega

theorem stepChallenge_preserves_inv (s : FrankenWorld) (act : ChallengeAction) (s' : FrankenWorld)
    (hInv : FrankenGlobalInv s) (hStep : stepChallenge s act = .ok s') : FrankenGlobalInv s' := by
  rcases hInv with ⟨hSup, hEq, hResPpm, hFeePpm, hChal⟩; cases act with
  | launchChallenge size minPrice =>
      simp only [stepChallenge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hS; subst hS
      exact ⟨hSup, hEq, hResPpm, hFeePpm, by intro h; cases h⟩
  | avertChallenge bidSize =>
      simp only [stepChallenge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hS; subst hS
      refine ⟨?_, hEq, hResPpm, hFeePpm, fun hF => by dsimp only at hF ⊢; simp only [decide_eq_false_iff_not, Nat.not_lt] at hF; omega⟩
      dsimp only; simp [sumAcc, updAcc] at *; omega
  | bid bidSize auctionPrice =>
      simp only [stepChallenge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      have hRew := div_mul_le_self ((auctionPrice * min (min bidSize s.challengeSize) s.positionColl) / ONE_DEC18)
        CHALLENGER_REWARD PPM (by decide) (by decide)
      split at hStep
      · next hGe =>
        injection hStep with hS; subst hS
        refine ⟨?_, rfl, hResPpm, hFeePpm, fun hF => by dsimp only at hF ⊢; simp only [decide_eq_false_iff_not, Nat.not_lt] at hF; omega⟩
        dsimp only; simp only [sumAcc, updAcc, beq_self_eq_true, ↓reduceIte] at hSup ⊢
        exact bid_surplus_ok _ _ _ _ _ _ _ _ _ hSup (by omega) hRew hGe
          (by rw [Nat.mul_comm]; exact div_mul_le_self _ s.reservePPM PPM (by decide) hResPpm)
      · next hLt =>
        injection hStep with hS; subst hS
        refine ⟨?_, rfl, hResPpm, hFeePpm, fun hF => by dsimp only at hF ⊢; simp only [decide_eq_false_iff_not, Nat.not_lt] at hF; omega⟩
        dsimp only; simp only [sumAcc, updAcc, beq_self_eq_true, ↓reduceIte] at hSup ⊢
        exact bid_shortfall_ok _ _ _ _ _ _ _ _ hSup (by omega) hRew (by omega)

/-- **Global Composition Theorem (Reserve & Equity Solvency)**:
    Arbitrary interleavings of `Position` (`stepPosition`) and `MintingHub` (`stepChallenge`)
    preserve `FrankenGlobalInv` with zero wrapper guards. -/
theorem frankencoin_solvency_inductive (init : FrankenWorld → Prop) (hInit : ∀ s, init s → FrankenGlobalInv s) :
    ∀ s, Reachable (compose2 init stepPosition stepChallenge) s → FrankenGlobalInv s :=
  compose2_inductive_invariant init FrankenGlobalInv stepPosition stepChallenge
    hInit stepPosition_preserves_inv stepChallenge_preserves_inv

/-- Solvent initial state: 100 coll @ 1000 ZCHF liqPrice, 100k debt, 20% reserve,
    50k reserveBalance = 30k minterReserve (20k this pos + 10k other minters) + 20k FPS equity. -/
def initFrankenWorld : FrankenWorld where
  zchfSupply := 150000 * ONE_DEC18; reserveBalance := 50000 * ONE_DEC18; minterReserve := 30000 * ONE_DEC18
  equity := 20000 * ONE_DEC18; positionColl := 100 * ONE_DEC18; positionDebt := 100000 * ONE_DEC18
  liqPrice := 1000 * ONE_DEC18; challengeActive := false; challengeSize := 0
  minCollateral := 10 * ONE_DEC18; reservePPM := 200000; feesPPM := 10000
  userZchf := fun a => match a with | .owner => 40000 * ONE_DEC18 | .challenger => 0 | .bidder => 60000 * ONE_DEC18
  collToken := Evm.Protocols.TokenRisk.specWeth

/-- **Real Seam / Counterexample Theorem**:
    Dutch auction clearing at 50% of `liqPrice` (`500 ZCHF`) yields `fundsAvailable = 49k < 100k repayment`
    (`shortfall = 51k`). `Frankencoin.coverLoss` (`L321-330`) drains the `50k` reserve (wiping out `20k` FPS
    `equity` to `0` AND leaving other minters' `10k` `minterReserve` unbacked) and mints `1k` deficit ZCHF. -/
theorem counterexample_frankencoin_challenge_loss_wipes_equity_seam :
    ∃ s1 s2,
      FrankenGlobalInv initFrankenWorld ∧ initFrankenWorld.equity = 20000 * ONE_DEC18 ∧
      initFrankenWorld.reserveBalance ≥ initFrankenWorld.minterReserve ∧
      stepChallenge initFrankenWorld (.launchChallenge (100 * ONE_DEC18) (1000 * ONE_DEC18)) = .ok s1 ∧
      stepChallenge s1 (.bid (100 * ONE_DEC18) (500 * ONE_DEC18)) = .ok s2 ∧
      FrankenGlobalInv s2 ∧ s2.equity = 0 ∧ s2.reserveBalance = 0 ∧ s2.reserveBalance < s2.minterReserve := by
  refine ⟨_, _, ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩, rfl, by decide, rfl, rfl,
    ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩, rfl, rfl, by decide⟩

end Evm.Protocols.Frankencoin
