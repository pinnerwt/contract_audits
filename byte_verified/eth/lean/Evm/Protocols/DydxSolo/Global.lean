/-
  Evm/Protocols/DydxSolo/Global.lean — Formal Verification of dYdX Solo Margin
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/dydx-solo/contracts/protocol/`):
    `SoloMargin.sol` (36-54), `Operation.sol` (35-67), `Getters.sol` (42-120),
    `impl/OperationImpl.sol` (57-90, 216-306, 310-426, 726-847, 895-931),
    `lib/Storage.sol` (58-132, 169-194, 358-392, 539-650),
    `lib/Account.sol` (43-75), `lib/Interest.sol` (42-193), `lib/Decimal.sol` (37-85).
  Composes raw subsystems (`stepOperate` + `stepRisk`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.DydxSolo
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def BASE : Nat := 1_000_000_000_000_000_000          -- `Interest.sol:42`, `Decimal.sol:37` (`1e18`)
def EARNINGS_RATE : Nat := 950_000_000_000_000_000   -- `Storage.sol:93` (95% of borrower interest to suppliers)
def BIP : Nat := 10_000
inductive SoloAccount where | alice | bob | liquidator deriving DecidableEq, Repr, Inhabited
def SoloAccount.toAddr : SoloAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .liquidator => addr 0x110D
inductive AccountStatus where | normal | liquid | vapor deriving DecidableEq, Repr, Inhabited -- `Account.sol:43-47`
/-- Signed principal balance (`Types.Par`, `Account.sol:59`): `sign = true` is supply, `sign = false` is borrow. -/
structure SignedPar where
  sign  : Bool
  value : Nat
  deriving DecidableEq, Repr, Inhabited

def zeroPar : SignedPar := { sign := true, value := 0 }
def supplyPart (p : SignedPar) : Nat := if p.sign then p.value else 0
def borrowPart (p : SignedPar) : Nat := if p.sign then 0 else p.value

/-- Add/subtract positive `delta` par on a signed par balance (`Storage.sol:473-481`). -/
def addPositivePar (p : SignedPar) (delta : Nat) : SignedPar :=
  if p.sign then { sign := true, value := p.value + delta }
  else if delta ≥ p.value then { sign := true, value := delta - p.value }
  else { sign := false, value := p.value - delta }
def subPositivePar (p : SignedPar) (delta : Nat) : SignedPar :=
  if p.sign then (if p.value ≥ delta then { sign := true, value := p.value - delta }
                  else { sign := false, value := delta - p.value })
  else { sign := false, value := p.value + delta }

/-- Global dYdX Solo Margin single-market state (`Storage.sol:58-132`, `Operation.sol:35-66`). -/
structure SoloWorld where
  totalSupplyPar : Nat                         -- `Storage.Market.totalPar.supply` (`Storage.sol:63`)
  totalBorrowPar : Nat                         -- `Storage.Market.totalPar.borrow` (`Storage.sol:63`)
  supplyIndex    : Nat                         -- `Interest.Index.supply` (`Interest.sol:52`)
  borrowIndex    : Nat                         -- `Interest.Index.borrow` (`Interest.sol:51`)
  vaultBalance   : Nat                         -- `Token.balanceOf(token, address(this))` (`Storage.sol:184`)
  userPar        : SoloAccount → SignedPar     -- `accounts[owner][num].balances[marketId]` (`Account.sol:59`)
  userStatus     : SoloAccount → AccountStatus -- `accounts[owner][num].status` (`Account.sol:60`)
  inOperate      : Bool                        -- `Operation.operate` in-flight before `_verifyFinalState` (`OperationImpl.sol:57-90`)
  asset          : TokenSpec                   -- `Storage.Market.token` (`Storage.sol:60`)

def updPar (f : SoloAccount → SignedPar) (a : SoloAccount) (v : SignedPar) : SoloAccount → SignedPar :=
  fun x => if x == a then v else f x
def updStatus (f : SoloAccount → AccountStatus) (a : SoloAccount) (v : AccountStatus) : SoloAccount → AccountStatus :=
  fun x => if x == a then v else f x
def sumSupplyPar (u : SoloAccount → SignedPar) : Nat :=
  supplyPart (u .alice) + supplyPart (u .bob) + supplyPart (u .liquidator)
def sumBorrowPar (u : SoloAccount → SignedPar) : Nat :=
  borrowPart (u .alice) + borrowPart (u .bob) + borrowPart (u .liquidator)

/-- `Interest.parToWei` (`Interest.sol:124-144`) & `Storage.getNumExcessTokens` (`Storage.sol:169-194`). -/
def parToSupplyWei (parVal supplyIdx : Nat) : Nat := (parVal * supplyIdx) / BASE
def parToBorrowWei (parVal borrowIdx : Nat) : Nat := (parVal * borrowIdx + BASE - 1) / BASE
def excessTokens (s : SoloWorld) : Int :=
  (s.vaultBalance : Int) + (parToBorrowWei s.totalBorrowPar s.borrowIndex : Int) -
    (parToSupplyWei s.totalSupplyPar s.supplyIndex : Int)

/-- `Storage.setPar` (`Storage.sol:592-625`): rolls back `oldPar` and rolls forward `newPar` in `totalPar`. -/
def setPar (s : SoloWorld) (acc : SoloAccount) (newPar : SignedPar) : SoloWorld :=
  let oldPar := s.userPar acc
  { s with totalSupplyPar := s.totalSupplyPar - supplyPart oldPar + supplyPart newPar
           totalBorrowPar := s.totalBorrowPar - borrowPart oldPar + borrowPart newPar
           userPar := updPar s.userPar acc newPar }

inductive OperateAction where
  | beginOperate | deposit (acc : SoloAccount) (parAmt : Nat) | withdraw (acc : SoloAccount) (parAmt : Nat)
  | transfer (fromAcc toAcc : SoloAccount) (parAmt : Nat) | callExternal (acc : SoloAccount) | verifyFinalState
  deriving DecidableEq, Repr
inductive RiskAction where
  | updateIndex (ratePerSec dt : Nat) | markVapor (acc : SoloAccount) | vaporizeUsingExcess (acc : SoloAccount)
  deriving DecidableEq, Repr

/-- Raw `OperationImpl.operate` action subsystem (`OperationImpl.sol:57-90, 216-306, 310-426, 832-847`). -/
def stepOperate (s : SoloWorld) (act : OperateAction) : RuntimeResult SoloWorld :=
  match act with
  | .beginOperate => -- `Operation.sol:54-66`, `OperationImpl.sol:57-75`
      if s.inOperate then .error (.Revert "ReentrancyGuard: reentrant call") else .ok { s with inOperate := true }
  | .deposit acc parAmt => -- `OperationImpl.sol:310-352`
      if !s.inOperate then .error (.Revert "NotInOperate")
      else if parAmt == 0 then .error (.Revert "ZeroDeposit")
      else let weiIn := parToSupplyWei parAmt s.supplyIndex
           let s1 := setPar s acc (addPositivePar (s.userPar acc) parAmt)
           .ok { s1 with vaultBalance := s1.vaultBalance + (weiIn - (weiIn * s.asset.flags.feeBps) / BIP) }
  | .withdraw acc parAmt => -- `OperationImpl.sol:354-389` (NO collateralization check until `_verifyFinalState`!)
      if !s.inOperate then .error (.Revert "NotInOperate")
      else if parAmt == 0 then .error (.Revert "ZeroWithdraw")
      else let weiOut := parToSupplyWei parAmt s.supplyIndex
           if s.vaultBalance < weiOut then .error .InsufficientBalance
           else .ok { setPar s acc (subPositivePar (s.userPar acc) parAmt) with vaultBalance := s.vaultBalance - weiOut }
  | .transfer fromAcc toAcc parAmt => -- `OperationImpl.sol:391-426`
      if !s.inOperate then .error (.Revert "NotInOperate")
      else if fromAcc == toAcc then .error (.Revert "Duplicate accounts in action")
      else if parAmt == 0 then .error (.Revert "ZeroTransfer")
      else let s1 := setPar s fromAcc (subPositivePar (s.userPar fromAcc) parAmt)
           .ok (setPar s1 toAcc (addPositivePar (s1.userPar toAcc) parAmt))
  | .callExternal _acc => -- `OperationImpl.sol:832-847` (`ICallee.callFunction` mid-`operate`)
      if !s.inOperate then .error (.Revert "NotInOperate") else .ok s
  | .verifyFinalState => -- `OperationImpl.sol:259-306`, `Storage.sol:358-392`
      if !s.inOperate then .error (.Revert "NotInOperate")
      else if (s.userStatus .alice == .normal && borrowPart (s.userPar .alice) > 0) ||
              (s.userStatus .bob == .normal && borrowPart (s.userPar .bob) > 0) ||
              (s.userStatus .liquidator == .normal && borrowPart (s.userPar .liquidator) > 0) then
        .error (.Revert "Undercollateralized account")
      else .ok { s with inOperate := false }

/-- Raw interest-index accrual & vaporization subsystem (`Interest.sol:71-107`, `OperationImpl.sol:726-830, 895-931`). -/
def stepRisk (s : SoloWorld) (act : RiskAction) : RuntimeResult SoloWorld :=
  match act with
  | .updateIndex ratePerSec dt => -- `Interest.sol:71-107` (`supplyInterest ≤ borrowInterest`)
      let bi := ratePerSec * dt
      let supWei := parToSupplyWei s.totalSupplyPar s.supplyIndex
      let borWei := parToBorrowWei s.totalBorrowPar s.borrowIndex
      let rawSup := (bi * EARNINGS_RATE) / BASE
      let si := if supWei == 0 then 0 else if borWei < supWei then (rawSup * borWei) / supWei else rawSup
      .ok { s with borrowIndex := s.borrowIndex + (s.borrowIndex * bi) / BASE
                   supplyIndex := s.supplyIndex + (s.supplyIndex * si) / BASE }
  | .markVapor acc => -- `OperationImpl.sol:736-745`, `Storage.sol:539-564`
      if borrowPart (s.userPar acc) == 0 then .error (.Revert "Unvaporizable account")
      else .ok { s with userStatus := updStatus s.userStatus acc .vapor }
  | .vaporizeUsingExcess acc => -- `OperationImpl.sol:748-770, 895-931`
      if s.userStatus acc != .vapor then .error (.Revert "Unvaporizable account")
      else let debtPar := borrowPart (s.userPar acc)
           if debtPar == 0 then .error (.Revert "Unvaporizable account")
           else if excessTokens s < (parToBorrowWei debtPar s.borrowIndex : Int) then
             .error (.Revert "Excess cannot be negative")
           else .ok (setPar s acc zeroPar)

/-- **dYdX Solo Global Par Conservation & Index Monotonicity Invariant** (`Storage.sol:592-625`, `Interest.sol:100`). -/
def DydxSoloGlobalInv (s : SoloWorld) : Prop :=
  sumSupplyPar s.userPar = s.totalSupplyPar ∧ sumBorrowPar s.userPar = s.totalBorrowPar ∧
  0 < s.supplyIndex ∧ 0 < s.borrowIndex ∧ s.supplyIndex ≤ s.borrowIndex ∧ s.asset.flags.feeBps = 0

/-- Wrapper-free composed dYdX Solo Margin system (`stepOperate` + `stepRisk`). -/
def dydxSoloSystem (init : SoloWorld → Prop) : EvmSystem SoloWorld (Action2 OperateAction RiskAction) :=
  compose2 init stepOperate stepRisk

private theorem sum_updPar (u : SoloAccount → SignedPar) (a : SoloAccount) (v : SignedPar) :
    (sumSupplyPar (updPar u a v) + supplyPart (u a) = sumSupplyPar u + supplyPart v ∧
     supplyPart (u a) ≤ sumSupplyPar u) ∧
    (sumBorrowPar (updPar u a v) + borrowPart (u a) = sumBorrowPar u + borrowPart v ∧
     borrowPart (u a) ≤ sumBorrowPar u) := by
  cases a <;> simp [sumSupplyPar, sumBorrowPar, updPar] <;> omega

private theorem setPar_preserves_inv (s : SoloWorld) (acc : SoloAccount) (newPar : SignedPar)
    (hInv : DydxSoloGlobalInv s) : DydxSoloGlobalInv (setPar s acc newPar) := by
  rcases hInv with ⟨hSup, hBor, hSi, hBi, hLe, hFee⟩
  have ⟨⟨hS1, hS2⟩, ⟨hB1, hB2⟩⟩ := sum_updPar s.userPar acc newPar
  exact ⟨by dsimp [setPar]; omega, by dsimp [setPar]; omega, hSi, hBi, hLe, hFee⟩

theorem stepOperate_preserves_inv (s : SoloWorld) (act : OperateAction) (s' : SoloWorld)
    (hInv : DydxSoloGlobalInv s) (hStep : stepOperate s act = .ok s') : DydxSoloGlobalInv s' := by
  cases act with
  | beginOperate => simp only [stepOperate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | deposit acc parAmt =>
      simp only [stepOperate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact setPar_preserves_inv s acc _ hInv
  | withdraw acc parAmt =>
      simp only [stepOperate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact setPar_preserves_inv s acc _ hInv
  | transfer fromAcc toAcc parAmt =>
      simp only [stepOperate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact setPar_preserves_inv _ toAcc _ (setPar_preserves_inv s fromAcc _ hInv)
  | callExternal acc => simp only [stepOperate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | verifyFinalState =>
      simp only [stepOperate] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact hInv

private theorem supplyInterest_le_borrowInterest (bi supWei borWei : Nat) :
    (if supWei == 0 then 0
     else if borWei < supWei then ((bi * EARNINGS_RATE) / BASE * borWei) / supWei
     else (bi * EARNINGS_RATE) / BASE) ≤ bi := by
  have hEarn : (bi * EARNINGS_RATE) / BASE ≤ bi :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm BASE bi]; exact Nat.mul_le_mul_left bi (by decide))
  split
  · exact Nat.zero_le bi
  · split
    · rename_i hLt
      have h3 : ((bi * EARNINGS_RATE) / BASE * borWei) / supWei ≤ (bi * EARNINGS_RATE) / BASE :=
        Nat.div_le_of_le_mul (by rw [Nat.mul_comm supWei _]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hLt))
      omega
    · exact hEarn

theorem stepRisk_preserves_inv (s : SoloWorld) (act : RiskAction) (s' : SoloWorld)
    (hInv : DydxSoloGlobalInv s) (hStep : stepRisk s act = .ok s') : DydxSoloGlobalInv s' := by
  rcases hInv with ⟨hSup, hBor, hSi, hBi, hLe, hFee⟩
  cases act with
  | updateIndex ratePerSec dt =>
      simp only [stepRisk] at hStep; injection hStep with hEq; subst hEq
      have hIntLe := supplyInterest_le_borrowInterest (ratePerSec * dt)
        (parToSupplyWei s.totalSupplyPar s.supplyIndex) (parToBorrowWei s.totalBorrowPar s.borrowIndex)
      have hDivLe := Nat.div_le_div_right (c := BASE) (Nat.mul_le_mul hLe hIntLe)
      exact ⟨hSup, hBor, Nat.add_pos_left hSi _, Nat.add_pos_left hBi _, Nat.add_le_add hLe hDivLe, hFee⟩
  | markVapor acc =>
      simp only [stepRisk] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, hBor, hSi, hBi, hLe, hFee⟩
  | vaporizeUsingExcess acc =>
      simp only [stepRisk] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact setPar_preserves_inv s acc zeroPar ⟨hSup, hBor, hSi, hBi, hLe, hFee⟩

/-- **Inductive Par Conservation & Index Ordering Theorem** (`compose2_inductive_invariant`). -/
theorem dydx_solo_par_conservation_inductive (init : SoloWorld → Prop)
    (hInit : ∀ s, init s → DydxSoloGlobalInv s) :
    ∀ s, Reachable (dydxSoloSystem init) s → DydxSoloGlobalInv s :=
  compose2_inductive_invariant init DydxSoloGlobalInv stepOperate stepRisk
    hInit stepOperate_preserves_inv stepRisk_preserves_inv

def witnessSoloState : SoloWorld := {
  totalSupplyPar := 1_000, totalBorrowPar := 0, supplyIndex := BASE, borrowIndex := BASE, vaultBalance := 1_000,
  userPar := fun a => match a with | .alice => { sign := true, value := 1_000 } | _ => zeroPar,
  userStatus := fun _ => .normal, inOperate := false, asset := specWeth }

theorem witnessSoloState_valid : DydxSoloGlobalInv witnessSoloState := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> decide

/-- **Counterexample 1 (Mid-`operate()` Zero-Fee Flash Loan & Read-Only Reentrancy Seam)**
    (`OperationImpl.sol:57-90, 259-306, 354-389, 832-847`, `Getters.sol:42-44`):
    Bob (0 collateral) withdraws the entire `1_000` vault inside `operate()`, enters `callExternal` with
    `vaultBalance = 0` and `borrowPart = 1_000` (observable via unguarded `Getters.sol`), and repays with 0 fee. -/
theorem counterexample_dydx_solo_flash_loan_call_seam :
    DydxSoloGlobalInv witnessSoloState ∧
    (∃ s1 s2 s3 s4 s5,
      stepOperate witnessSoloState .beginOperate = .ok s1 ∧ stepOperate s1 (.withdraw .bob 1_000) = .ok s2 ∧
      stepOperate s2 (.callExternal .bob) = .ok s3 ∧ s3.inOperate = true ∧ s3.vaultBalance = 0 ∧
      borrowPart (s3.userPar .bob) = 1_000 ∧ stepOperate s3 (.deposit .bob 1_000) = .ok s4 ∧
      stepOperate s4 .verifyFinalState = .ok s5 ∧ s5.inOperate = false ∧ s5.vaultBalance = 1_000 ∧ s5.totalBorrowPar = 0) :=
  ⟨witnessSoloState_valid, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Counterexample 2 (Underwater Vaporization Bad-Debt Socialization Seam)**
    (`OperationImpl.sol:726-770, 895-931`, `Storage.sol:169-194, 539-564`):
    When Bob is underwater (`500` borrow par, `vaultBalance = 500`, Alice `1_000` supply par, `excessTokens = 0`),
    `vaporizeUsingExcess` reverts with `"Excess cannot be negative"`, leaving unbacked bad debt. -/
theorem counterexample_dydx_solo_vaporize_bad_debt_seam :
    let sBad : SoloWorld := {
      totalSupplyPar := 1_000, totalBorrowPar := 500, supplyIndex := BASE, borrowIndex := BASE, vaultBalance := 500,
      userPar := fun a => match a with
        | .alice => { sign := true, value := 1_000 } | .bob => { sign := false, value := 500 } | .liquidator => zeroPar,
      userStatus := fun a => match a with | .bob => .vapor | _ => .normal, inOperate := false, asset := specWeth }
    DydxSoloGlobalInv sBad ∧ excessTokens sBad = 0 ∧
    stepRisk sBad (.vaporizeUsingExcess .bob) = .error (.Revert "Excess cannot be negative") :=
  ⟨⟨rfl, rfl, by decide, by decide, by decide, rfl⟩, rfl, rfl⟩

end Evm.Protocols.DydxSolo
