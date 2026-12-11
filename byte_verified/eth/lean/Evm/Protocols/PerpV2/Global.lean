/-
  Evm/Protocols/PerpV2/Global.lean — Formal Verification of Perpetual Protocol V2 Curie
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/perp-v2/contracts/`):
    - `Vault.sol`: `deposit` (`L133-146`), `withdraw` (`L188-201`), `getFreeCollateralByToken` (`L390-409`),
      `settleBadDebt` (`L563-592`), `_transferTokenIn` (`L601-611`, `V_IBA`), `_checkDepositCapAndRegister`
      (`L646-664`, `V_GTSTBC`), `_settleAndDecreaseBalance` (`L666-688`, `V_NEFC`), `_getFreeCollateralByRatio` (`L815-826`)
    - `ClearingHouse.sol`: `openPosition`/`closePosition` (`L305-395, 827-901`), `liquidate` (`L398-410, 600-693`, `CH_IIC` `L662`)
    - `AccountBalance.sol`: `settleOwedRealizedPnl` (`L92-99`), `settleBalanceAndDeregister` (`L102-118`), `getPnlAndPendingFee` (`L251-271`)
    - `InsuranceFund.sol`: `repay` (`L69-89`), `getInsuranceFundCapacity` (`L166-173`)
    - `OwnerPausable.sol`: `pause`/`unpause` (`L17-23`), `ClearingHouseConfig.sol`: ratios & cap (`L28-33, 57-60`)
  Composes raw `stepVault` + `stepClearingHouse` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.PerpV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive PerpAccount where | alice | bob | liquidator | insuranceFund deriving DecidableEq, Repr, Inhabited
def RATIO_BASE : Nat := 1_000_000  -- `_ONE_HUNDRED_PERCENT_RATIO = 1e6` (`Vault.sol:47`)

/-- Global Perpetual Protocol V2 Curie cross-margin state (`Vault.sol`, `AccountBalance.sol`, `InsuranceFund.sol`). -/
structure PerpV2World where
  balance                   : PerpAccount → Int  -- `Vault._balance[u][_settlementToken]` (`Vault.sol:376-378`)
  owedPnl                   : PerpAccount → Int  -- `AccountBalance._owedRealizedPnlMap[u]` (`AccountBalance.sol:95`)
  posSize                   : PerpAccount → Int  -- `AccountBalance._accountMarketMap[u][base].takerPositionSize` (`L348`)
  openNotional              : PerpAccount → Int  -- `AccountBalance._accountMarketMap[u][base].takerOpenNotional` (`L213`)
  vaultActualBalance        : Nat                -- `IERC20(_settlementToken).balanceOf(vault)` (`Vault.sol:607, 655`)
  ifWalletBalance           : Nat                -- `IERC20(_settlementToken).balanceOf(insuranceFund)` (`InsuranceFund.sol:78, 171`)
  settlementTokenBalanceCap : Nat                -- `ClearingHouseConfig._settlementTokenBalanceCap` (`Vault.sol:652-655`)
  markPrice                 : Nat                -- `AccountBalance.getMarkPrice` (`AccountBalance.sol:336-338`)
  imRatio                   : Nat                -- `0.1e6` (`ClearingHouseConfig.sol:28`)
  mmRatio                   : Nat                -- `0.0625e6` (`ClearingHouseConfig.sol:29`)
  liqPenaltyRatio           : Nat                -- `0.025e6` (`ClearingHouseConfig.sol:30`)
  paused                    : Bool               -- `OwnerPausable._paused` (`Vault.sol:136, 191`, `ClearingHouse.sol:308, 402`)
  settlementToken           : TokenSpec          -- `Vault._settlementToken` (`Vault.sol:76, 93`)

def sumAcc (f : PerpAccount → Int) : Int := f .alice + f .bob + f .liquidator + f .insuranceFund
def updAcc (f : PerpAccount → Int) (a : PerpAccount) (v : Int) : PerpAccount → Int := fun x => if x == a then v else f x
def addAcc (f : PerpAccount → Int) (a : PerpAccount) (d : Int) : PerpAccount → Int := updAcc f a (f a + d)
def settlementTokenBalance (s : PerpV2World) (u : PerpAccount) : Int := s.balance u + s.owedPnl u
def unrealizedPnl (s : PerpV2World) (u : PerpAccount) : Int := s.posSize u * Int.ofNat s.markPrice + s.openNotional u
def accountValue (s : PerpV2World) (u : PerpAccount) : Int := settlementTokenBalance s u + unrealizedPnl s u
def marginReq (s : PerpV2World) (u : PerpAccount) (ratio : Nat) : Nat := ((s.posSize u).natAbs * s.markPrice * ratio) / RATIO_BASE
def freeCollateralByRatio (s : PerpV2World) (u : PerpAccount) (ratio : Nat) : Int :=
  min (settlementTokenBalance s u) (accountValue s u) - Int.ofNat (marginReq s u ratio)  -- `Vault.sol:815-826`
def freeCollateral (s : PerpV2World) (u : PerpAccount) : Nat :=  -- `Vault.getFreeCollateralByToken` (`Vault.sol:390-409`)
  if accountValue s u < 0 then 0
  else let fc := freeCollateralByRatio s u s.imRatio; let stb := settlementTokenBalance s u
       if fc ≤ 0 || stb ≤ 0 then 0 else min fc.toNat stb.toNat
def ifCapacity (s : PerpV2World) : Int := accountValue s .insuranceFund + Int.ofNat s.ifWalletBalance  -- `InsuranceFund.sol:166-173`
def realizeIfFlat (pos on pnl : Int) : Int × Int := if pos == 0 then (0, pnl + on) else (on, pnl)

inductive VaultAction where
  | deposit (caller : PerpAccount) (amount : Nat) | withdraw (caller : PerpAccount) (amount : Nat) | repayInsuranceFund
  deriving DecidableEq, Repr
inductive ClearingHouseAction where
  | tradeMatch (buyer seller : PerpAccount) (size notional fee ifFee : Nat) | liquidate (trader liq : PerpAccount)
  | setMarkPrice (newPrice : Nat) | setPaused (flag : Bool) | setCap (newCap : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: raw `Vault` (`deposit` `L133`, `withdraw` `L188`) and `InsuranceFund.repay` (`L69`). -/
def stepVault (s : PerpV2World) (act : VaultAction) : RuntimeResult PerpV2World :=
  match act with
  | .deposit caller amount =>
      if s.paused then .error .Paused                                                       -- `Vault.sol:136`
      else if amount == 0 then .error (.Revert "V_ZA")                                      -- `Vault.sol:624`
      else if deliveredAmount s.settlementToken amount != amount then .error (.Revert "V_IBA") -- `Vault.sol:610`
      else if s.vaultActualBalance + amount > s.settlementTokenBalanceCap then .error (.Revert "V_GTSTBC") -- `L655`
      else .ok { s with vaultActualBalance := s.vaultActualBalance + amount, balance := addAcc s.balance caller (Int.ofNat amount) }
  | .withdraw caller amount =>
      if s.paused then .error .Paused                                                       -- `Vault.sol:191`
      else if amount > freeCollateral s caller then .error (.Revert "V_NEFC")               -- `Vault.sol:678`
      else if amount > s.vaultActualBalance then .error .InsufficientBalance                -- `Vault.sol:696`
      else .ok { s with vaultActualBalance := s.vaultActualBalance - amount,
                        balance := updAcc s.balance caller (s.balance caller + s.owedPnl caller - Int.ofNat amount),
                        owedPnl := updAcc s.owedPnl caller 0 }                              -- `Vault.sol:683-687`
  | .repayInsuranceFund =>
      if s.paused then .error .Paused                                                       -- `InsuranceFund.sol:69`
      else if accountValue s .insuranceFund ≥ 0 then .error (.Revert "IF_RWNN")             -- `InsuranceFund.sol:76`
      else
        let repaid := min s.ifWalletBalance (-accountValue s .insuranceFund).toNat
        if repaid == 0 then .error (.Revert "V_ZA")
        else if s.vaultActualBalance + repaid > s.settlementTokenBalanceCap then .error (.Revert "V_GTSTBC")
        else .ok { s with vaultActualBalance := s.vaultActualBalance + repaid, ifWalletBalance := s.ifWalletBalance - repaid,
                          balance := addAcc s.balance .insuranceFund (Int.ofNat repaid) }

/-- Subsystem B: raw `ClearingHouse` (`openPosition`/`closePosition`, `_liquidate` + `settleBadDebt`, admin). -/
def stepClearingHouse (s : PerpV2World) (act : ClearingHouseAction) : RuntimeResult PerpV2World :=
  match act with
  | .tradeMatch buyer seller size notional fee ifFee =>
      if s.paused then .error .Paused                                                       -- `ClearingHouse.sol:308`
      else if buyer == seller || buyer == .insuranceFund || seller == .insuranceFund then .error (.Revert "CH_INV")
      else if size == 0 || ifFee > fee then .error (.Revert "CH_INV")
      else
        let bPos := s.posSize buyer + Int.ofNat size; let sPos := s.posSize seller - Int.ofNat size
        let (bOn, bPnl) := realizeIfFlat bPos (s.openNotional buyer - Int.ofNat notional - Int.ofNat fee) (s.owedPnl buyer)
        let (sOn, sPnl) := realizeIfFlat sPos (s.openNotional seller + Int.ofNat notional) (s.owedPnl seller + Int.ofNat (fee - ifFee))
        let s1 := { s with posSize := updAcc (updAcc s.posSize buyer bPos) seller sPos,
                           openNotional := updAcc (updAcc s.openNotional buyer bOn) seller sOn,
                           owedPnl := addAcc (updAcc (updAcc s.owedPnl buyer bPnl) seller sPnl) .insuranceFund (Int.ofNat ifFee) }
        let buyerReqRatio := if s.posSize buyer < 0 && bPos ≤ 0 then s.mmRatio else s.imRatio  -- `ClearingHouse.sol:864-885`
        if freeCollateralByRatio s1 buyer buyerReqRatio < 0 then .error (.Revert "CH_NEFCI") else .ok s1
  | .liquidate trader liq =>
      if s.paused then .error .Paused                                                       -- `ClearingHouse.sol:402`
      else if trader == .insuranceFund || liq == .insuranceFund || trader == liq then .error (.Revert "CH_INV")
      else if s.posSize trader == 0 then .error (.Revert "CH_PSZ")                          -- `ClearingHouse.sol:1078`
      else if accountValue s trader ≥ Int.ofNat (marginReq s trader s.mmRatio) then .error (.Revert "CH_EAV") -- `L611`
      else
        let tPos := s.posSize trader; let liqNotional : Int := tPos * Int.ofNat s.markPrice -- `ClearingHouse.sol:1131`
        let liqPenalty : Nat := (liqNotional.natAbs * s.liqPenaltyRatio) / RATIO_BASE       -- `ClearingHouse.sol:634`
        let feeToLiq : Nat := if accountValue s trader < 0 then liqPenalty else liqPenalty / 2 -- `ClearingHouse.sol:640-644`
        let feeToIF : Nat := liqPenalty - feeToLiq                                          -- `ClearingHouse.sol:645`
        let tPnlAfter : Int := s.owedPnl trader + s.openNotional trader + liqNotional - Int.ofNat liqPenalty
        let avAfter : Int := s.balance trader + tPnlAfter
        if avAfter < 0 && ifCapacity s + Int.ofNat feeToIF < -avAfter then .error (.Revert "CH_IIC") -- `ClearingHouse.sol:662`
        else
          let lPos := s.posSize liq + tPos
          let (lOn, lPnl) := realizeIfFlat lPos (s.openNotional liq - liqNotional + Int.ofNat feeToLiq) (s.owedPnl liq)
          let bal' := if avAfter < 0 then addAcc (addAcc s.balance .insuranceFund avAfter) trader (-avAfter) else s.balance -- `Vault.sol:585-588`
          let s1 := { s with balance := bal', posSize := updAcc (updAcc s.posSize trader 0) liq lPos,
                             openNotional := updAcc (updAcc s.openNotional trader 0) liq lOn,
                             owedPnl := addAcc (updAcc (updAcc s.owedPnl trader tPnlAfter) liq lPnl) .insuranceFund (Int.ofNat feeToIF) }
          if freeCollateralByRatio s1 liq s.imRatio < 0 then .error (.Revert "CH_NEFCI") else .ok s1 -- `ClearingHouse.sol:681`
  | .setMarkPrice newPrice => .ok { s with markPrice := newPrice }
  | .setPaused flag        => .ok { s with paused := flag }                                 -- `OwnerPausable.sol:17-23`
  | .setCap newCap         => .ok { s with settlementTokenBalanceCap := newCap }            -- `ClearingHouseConfig.sol:57-60`

/-- Global Perpetual Protocol V2 Curie accounting & position-conservation invariant. -/
def PerpV2GlobalInv (s : PerpV2World) : Prop :=
  sumAcc (fun u => s.balance u + s.owedPnl u + s.openNotional u) = Int.ofNat s.vaultActualBalance ∧
  sumAcc s.posSize = 0 ∧ s.posSize .insuranceFund = 0 ∧ s.openNotional .insuranceFund = 0 ∧
  s.imRatio ≤ RATIO_BASE ∧ s.mmRatio ≤ s.imRatio ∧ s.liqPenaltyRatio ≤ RATIO_BASE

private theorem sumAcc_add3 (f g h : PerpAccount → Int) : sumAcc (fun u => f u + g u + h u) = sumAcc f + sumAcc g + sumAcc h := by simp [sumAcc]; omega
private theorem sumAcc_upd (f : PerpAccount → Int) (a : PerpAccount) (v : Int) : sumAcc (updAcc f a v) = sumAcc f - f a + v := by cases a <;> simp [sumAcc, updAcc] <;> omega
private theorem sumAcc_add (f : PerpAccount → Int) (a : PerpAccount) (d : Int) : sumAcc (addAcc f a d) = sumAcc f + d := by cases a <;> simp [sumAcc, addAcc, updAcc] <;> omega
private theorem updAcc_ne (f : PerpAccount → Int) {a b : PerpAccount} (h : b ≠ a) (v : Int) : updAcc f a v b = f b := by simp [updAcc, h]
private theorem realizeIfFlat_sum (pos on pnl : Int) : (realizeIfFlat pos on pnl).1 + (realizeIfFlat pos on pnl).2 = on + pnl := by unfold realizeIfFlat; split <;> omega
private theorem sumAcc_badDebt (bal : PerpAccount → Int) (t : PerpAccount) (av : Int) :
    sumAcc (if av < 0 then addAcc (addAcc bal .insuranceFund av) t (-av) else bal) = sumAcc bal := by split <;> simp [sumAcc_add] <;> omega

/-- **Theorem 1**: `stepVault` preserves `PerpV2GlobalInv` for every `VaultAction`. -/
theorem stepVault_preserves_inv (s : PerpV2World) (act : VaultAction) (s' : PerpV2World)
    (hInv : PerpV2GlobalInv s) (hStep : stepVault s act = .ok s') : PerpV2GlobalInv s' := by
  rcases hInv with ⟨hCons, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩
  cases act with
  | deposit caller amount =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨?_, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩; dsimp only; rw [sumAcc_add3] at hCons ⊢; simp only [sumAcc_add, Int.ofNat_eq_natCast] at hCons ⊢; omega
  | withdraw caller amount =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨?_, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩; dsimp only; rw [sumAcc_add3] at hCons ⊢; simp only [sumAcc_upd, Int.ofNat_eq_natCast] at hCons ⊢; omega
  | repayInsuranceFund =>
      simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨?_, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩; dsimp only; rw [sumAcc_add3] at hCons ⊢; simp only [sumAcc_add, Int.ofNat_eq_natCast] at hCons ⊢; omega

/-- **Theorem 2**: `stepClearingHouse` preserves `PerpV2GlobalInv` for every `ClearingHouseAction`. -/
theorem stepClearingHouse_preserves_inv (s : PerpV2World) (act : ClearingHouseAction) (s' : PerpV2World)
    (hInv : PerpV2GlobalInv s) (hStep : stepClearingHouse s act = .ok s') : PerpV2GlobalInv s' := by
  rcases hInv with ⟨hCons, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩
  cases act with
  | tradeMatch buyer seller size notional fee ifFee =>
      simp only [stepClearingHouse] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hBS : seller ≠ buyer := fun h => hNe (by simp [h])
      have hBI : .insuranceFund ≠ buyer := fun h => hNe (by simp [h.symm])
      have hSI : .insuranceFund ≠ seller := fun h => hNe (by simp [h.symm])
      have hIfLe : ifFee ≤ fee := Nat.le_of_not_lt (fun h => hFee (by simp [h]))
      have hbR := realizeIfFlat_sum (s.posSize buyer + Int.ofNat size) (s.openNotional buyer - Int.ofNat notional - Int.ofNat fee) (s.owedPnl buyer)
      have hsR := realizeIfFlat_sum (s.posSize seller - Int.ofNat size) (s.openNotional seller + Int.ofNat notional) (s.owedPnl seller + Int.ofNat (fee - ifFee))
      refine ⟨?_, ?_, ?_, ?_, hIm, hMm, hLiq⟩
      · dsimp only; rw [sumAcc_add3] at hCons ⊢; simp only [sumAcc_add, sumAcc_upd, updAcc_ne _ hBS, Int.ofNat_eq_natCast] at hCons hbR hsR ⊢; omega
      · dsimp only; simp only [sumAcc_upd, updAcc_ne _ hBS]; omega
      · dsimp only; simp only [updAcc_ne _ hSI, updAcc_ne _ hBI, hIfPos]
      · dsimp only; simp only [updAcc_ne _ hSI, updAcc_ne _ hBI, hIfOn]
  | liquidate trader liq =>
      simp only [stepClearingHouse] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hTI : .insuranceFund ≠ trader := fun h => hNe (by simp [h.symm])
      have hLI : .insuranceFund ≠ liq := fun h => hNe (by simp [h.symm])
      have hLT : liq ≠ trader := fun h => hNe (by simp [h.symm])
      have hFeeLe : (if accountValue s trader < 0 then ((s.posSize trader * Int.ofNat s.markPrice).natAbs * s.liqPenaltyRatio) / RATIO_BASE
          else (((s.posSize trader * Int.ofNat s.markPrice).natAbs * s.liqPenaltyRatio) / RATIO_BASE) / 2)
          ≤ ((s.posSize trader * Int.ofNat s.markPrice).natAbs * s.liqPenaltyRatio) / RATIO_BASE := by split; exact Nat.le_refl _; exact Nat.div_le_self _ 2
      have hlR := realizeIfFlat_sum (s.posSize liq + s.posSize trader) (s.openNotional liq - s.posSize trader * Int.ofNat s.markPrice +
          Int.ofNat (if accountValue s trader < 0 then ((s.posSize trader * Int.ofNat s.markPrice).natAbs * s.liqPenaltyRatio) / RATIO_BASE
            else (((s.posSize trader * Int.ofNat s.markPrice).natAbs * s.liqPenaltyRatio) / RATIO_BASE) / 2)) (s.owedPnl liq)
      refine ⟨?_, ?_, ?_, ?_, hIm, hMm, hLiq⟩
      · dsimp only; rw [sumAcc_add3] at hCons ⊢; simp only [sumAcc_badDebt, sumAcc_add, sumAcc_upd, updAcc_ne _ hLT, Int.ofNat_eq_natCast] at hCons hlR hFeeLe ⊢; omega
      · dsimp only; simp only [sumAcc_upd, updAcc_ne _ hLT]; omega
      · dsimp only; simp only [updAcc_ne _ hLI, updAcc_ne _ hTI, hIfPos]
      · dsimp only; simp only [updAcc_ne _ hLI, updAcc_ne _ hTI, hIfOn]
  | setMarkPrice _ => injection hStep with hEq; subst hEq; exact ⟨hCons, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩
  | setPaused _    => injection hStep with hEq; subst hEq; exact ⟨hCons, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩
  | setCap _       => injection hStep with hEq; subst hEq; exact ⟨hCons, hPos, hIfPos, hIfOn, hIm, hMm, hLiq⟩

/-- **Theorem 3 (Wrapper-Free Global Composition via `compose2_inductive_invariant`)**:
    Arbitrary interleavings of `stepVault` and `stepClearingHouse` preserve `PerpV2GlobalInv`. -/
theorem perp_v2_global_inductive_invariant (init : PerpV2World → Prop) (hInit : ∀ s, init s → PerpV2GlobalInv s) :
    ∀ s, Reachable (compose2 init stepVault stepClearingHouse) s → PerpV2GlobalInv s :=
  compose2_inductive_invariant init PerpV2GlobalInv stepVault stepClearingHouse hInit stepVault_preserves_inv stepClearingHouse_preserves_inv

/-- **Theorem 4 (Full-Backing Withdrawal Solvency)**:
    When all positions are flat (`openNotional = 0`) and no account carries negative net balance, every account's claim is `≤ vaultActualBalance`. -/
theorem perp_v2_solvency_when_no_bad_debt (s : PerpV2World) (u : PerpAccount) (hInv : PerpV2GlobalInv s)
    (hFlat : ∀ a, s.openNotional a = 0) (hNonNeg : ∀ a, s.balance a + s.owedPnl a ≥ 0) :
    s.balance u + s.owedPnl u ≤ Int.ofNat s.vaultActualBalance := by
  have hCons := hInv.1; have h0 := hNonNeg .alice; have h1 := hNonNeg .bob; have h2 := hNonNeg .liquidator; have h3 := hNonNeg .insuranceFund
  simp only [sumAcc, hFlat] at hCons; cases u <;> omega

def witnessPerpV2State : PerpV2World :=
  { balance := fun | .alice => 100 | .bob => 100 | .liquidator => 200 | .insuranceFund => 0, owedPnl := fun _ => 0,
    posSize := fun | .alice => 10 | .bob => -10 | .liquidator => 0 | .insuranceFund => 0,
    openNotional := fun | .alice => -1000 | .bob => 1000 | .liquidator => 0 | .insuranceFund => 0,
    vaultActualBalance := 400, ifWalletBalance := 100, settlementTokenBalanceCap := 1_000_000, markPrice := 85,
    imRatio := 100_000, mmRatio := 62_500, liqPenaltyRatio := 25_000, paused := false, settlementToken := Evm.Protocols.TokenRisk.specUsdc }

private def unwrapWorld (r : RuntimeResult PerpV2World) : PerpV2World := match r with | .ok x => x | .error _ => witnessPerpV2State
def witnessAfterLiq   : PerpV2World := unwrapWorld (stepClearingHouse witnessPerpV2State (.liquidate .alice .liquidator))
def witnessAfterClose : PerpV2World := unwrapWorld (stepClearingHouse witnessAfterLiq (.tradeMatch .bob .liquidator 10 850 0 0))
def witnessAfterBobWd : PerpV2World := unwrapWorld (stepVault witnessAfterClose (.withdraw .bob 250))
def witnessAfterPause : PerpV2World := unwrapWorld (stepClearingHouse witnessAfterBobWd (.setPaused true))

/-- **Theorem 5 (Machine-Checked Counterexample Seam — Underwater Liquidation Bad Debt & Pause Halt)**:
    Underwater `liquidate` passes `CH_IIC` (`ClearingHouse.sol:662`) via external `ifWalletBalance`, leaving `-71` bad debt
    on `balance[insuranceFund]` (`Vault.sol:585-588`); after `bob` withdraws `250`, `liquidator`'s `freeCollateral = 221`
    withdrawal reverts `.InsufficientBalance` (`Vault.sol:696`), and `OwnerPausable.pause()` (`Vault.sol:191`) halts exits. -/
theorem counterexample_perp_v2_bad_debt_and_pause_seam :
    ∃ sLiq sClose sWd sPaused,
      PerpV2GlobalInv witnessPerpV2State ∧
      stepClearingHouse witnessPerpV2State (.liquidate .alice .liquidator) = .ok sLiq ∧
      PerpV2GlobalInv sLiq ∧ sLiq.balance .insuranceFund = -71 ∧
      stepClearingHouse sLiq (.tradeMatch .bob .liquidator 10 850 0 0) = .ok sClose ∧
      stepVault sClose (.withdraw .bob 250) = .ok sWd ∧
      freeCollateral sWd .liquidator = 221 ∧ sWd.vaultActualBalance = 150 ∧
      stepVault sWd (.withdraw .liquidator 221) = .error .InsufficientBalance ∧
      stepClearingHouse sWd (.setPaused true) = .ok sPaused ∧
      stepVault sPaused (.withdraw .liquidator 1) = .error .Paused := by
  have hInv0 : PerpV2GlobalInv witnessPerpV2State := ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩
  have h1 : stepClearingHouse witnessPerpV2State (.liquidate .alice .liquidator) = .ok witnessAfterLiq := rfl
  exact ⟨witnessAfterLiq, witnessAfterClose, witnessAfterBobWd, witnessAfterPause,
         hInv0, h1, stepClearingHouse_preserves_inv _ _ _ hInv0 h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Evm.Protocols.PerpV2
