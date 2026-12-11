/-
  Evm/Protocols/Dolomite/Global.lean — Formal Verification of Dolomite (`DolomiteMargin.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next105/dolomite/contracts/protocol/`):
    `DolomiteMargin.sol` (43-74), `Operation.sol` (57-69: `nonReentrant`),
    `impl/OperationImpl.sol` (66-101: `operate`, 232-311: `_runActions`, 313-420: `_verifyFinalState`),
    `impl/DepositImpl.sol` (40-84), `impl/WithdrawalImpl.sol` (40-77),
    `impl/LiquidateOrVaporizeImpl.sol` (55-189: `liquidate`, 191-372: `vaporize`, `_vaporizeUsingExcess`),
    `lib/Interest.sol` (42, 71-196: `parToWei`/`weiToPar`/`totalParToWei`),
    `lib/Storage.sol` (266-291: `getNumExcessTokens`, 519-563: `isCollateralized`, 765-787: `isVaporizable`, 846-921: `setPar`),
    `lib/Exchange.sol` (43-84: `transferIn`/`transferOut` — no fee-on-transfer balance check).
  Composes raw subsystems (`stepOperate` + `stepLiquidateVaporize`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Dolomite
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BPS : Nat := 10_000
def PRICE_SCALE : Nat := 10_000
def INDEX_BASE : Nat := 1_000_000_000_000_000_000 -- `Interest.sol:42` (`10**18`)

/-- Global state of a Dolomite virtual-balance isolated margin market
    (`Storage.sol:66-113, 180-207`, `Interest.sol:177-196`). -/
structure DolomiteWorld where
  totalSupplyWei : Nat           -- Aggregated market supply wei (`Interest.totalParToWei`, `Storage.sol:285`)
  totalBorrowWei : Nat           -- Aggregated market borrow wei (`Interest.totalParToWei`, `Storage.sol:286`)
  actualBal      : Nat           -- `IERC20(token).balanceOf(address(this))` (`Storage.sol:281`)
  userSupplyWei  : Address → Nat -- Per-account positive virtual supply balance (wei)
  userBorrowWei  : Address → Nat -- Per-account negative virtual borrow balance (wei)
  userColl       : Address → Nat -- Per-account collateral held in paired market (wei)
  marginRatioBps : Nat           -- `RiskParams.marginRatio` in bps (`Storage.sol:118`)
  collPrice      : Nat           -- Cached collateral oracle price (`PRICE_SCALE` = 1.0)
  token          : TokenSpec     -- Underlying market ERC-20 token

def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-- Protocol excess tokens `balanceOf(this) + totalBorrowWei - totalSupplyWei` (`Storage.sol:266-291`). -/
def excessTokens (s : DolomiteWorld) : Nat :=
  if s.actualBal + s.totalBorrowWei ≥ s.totalSupplyWei then s.actualBal + s.totalBorrowWei - s.totalSupplyWei else 0

/-- Account collateralization check `supplyValue ≥ borrowValue * (1 + marginRatio)` (`Storage.sol:519-563`). -/
def isCollateralized (s : DolomiteWorld) (acct : Address) : Bool :=
  let collVal := (s.userColl acct * s.collPrice) / PRICE_SCALE
  let supVal := s.userSupplyWei acct + collVal
  decide (supVal * BPS ≥ s.userBorrowWei acct * (BPS + s.marginRatioBps))

/-- Account vaporizability check: zero positive balances across all markets and positive debt (`Storage.sol:765-787`). -/
def isVaporizable (s : DolomiteWorld) (acct : Address) : Bool :=
  s.userSupplyWei acct == 0 && s.userColl acct == 0 && s.userBorrowWei acct > 0

inductive OperateAction where
  | deposit (user : Address) (amount : Nat) | withdraw (user : Address) (amount : Nat)
  | borrow (user : Address) (amount : Nat) | repay (user : Address) (amount : Nat) deriving DecidableEq, Repr

inductive LiqVapAction where
  | oracleUpdate (newCollPrice : Nat) | liquidate (liquidAcct : Address) (repayWei seizeColl : Nat)
  | vaporize (vaporAcct : Address) (debtWei : Nat) deriving DecidableEq, Repr

/-- Raw `operate` deposit/withdraw/borrow/repay subsystem
    (`OperationImpl.sol:66-101, 245-258, 391-419`, `DepositImpl.sol:40-84`, `WithdrawalImpl.sol:40-77`). -/
def stepOperate (s : DolomiteWorld) (act : OperateAction) : RuntimeResult DolomiteWorld :=
  match act with
  | .deposit user amount => -- `DepositImpl.sol:40-84`, `Exchange.sol:64-84`
      if amount == 0 then .error (.Revert "ZeroAmount")
      else let delivered := amount - (amount * s.token.flags.feeBps) / BPS
      .ok { s with totalSupplyWei := s.totalSupplyWei + amount, actualBal := s.actualBal + delivered,
                   userSupplyWei := updMap s.userSupplyWei user (s.userSupplyWei user + amount) }
  | .withdraw user amount => -- `WithdrawalImpl.sol:40-77`, `OperationImpl.sol:404-413`
      if amount == 0 then .error (.Revert "ZeroAmount")
      else if amount > s.userSupplyWei user || amount > s.totalSupplyWei then .error (.Revert "InsufficientSupply")
      else if amount > s.actualBal then .error (.Revert "InsufficientLiquidity")
      else let s' := { s with totalSupplyWei := s.totalSupplyWei - amount, actualBal := s.actualBal - amount,
                              userSupplyWei := updMap s.userSupplyWei user (s.userSupplyWei user - amount) }
      if !isCollateralized s' user then .error (.Revert "UndercollateralizedAccount") else .ok s'
  | .borrow user amount => -- Negative-par withdrawal (`WithdrawalImpl.sol:40-77`, `Storage.sol:865-876`, `OperationImpl.sol:404-413`)
      if amount == 0 then .error (.Revert "ZeroAmount")
      else if amount > s.actualBal then .error (.Revert "InsufficientLiquidity")
      else let s' := { s with totalBorrowWei := s.totalBorrowWei + amount, actualBal := s.actualBal - amount,
                              userBorrowWei := updMap s.userBorrowWei user (s.userBorrowWei user + amount) }
      if !isCollateralized s' user then .error (.Revert "UndercollateralizedAccount") else .ok s'
  | .repay user amount => -- Negative-par deposit (`DepositImpl.sol:40-84`, `Storage.sol:865-876`)
      if amount == 0 then .error (.Revert "ZeroAmount")
      else if amount > s.userBorrowWei user || amount > s.totalBorrowWei then .error (.Revert "RepayExceedsDebt")
      else let delivered := amount - (amount * s.token.flags.feeBps) / BPS
      .ok { s with totalBorrowWei := s.totalBorrowWei - amount, actualBal := s.actualBal + delivered,
                   userBorrowWei := updMap s.userBorrowWei user (s.userBorrowWei user - amount) }

/-- Raw oracle, `liquidate`, and `vaporize` subsystem
    (`LiquidateOrVaporizeImpl.sol:55-189, 191-372`, `Storage.sol:471, 765-787`). -/
def stepLiquidateVaporize (s : DolomiteWorld) (act : LiqVapAction) : RuntimeResult DolomiteWorld :=
  match act with
  | .oracleUpdate newCollPrice => -- `Storage.sol:470-474`
      if newCollPrice == 0 then .error (.Revert "PriceCannotBeZero")
      else .ok { s with collPrice := newCollPrice }
  | .liquidate liquidAcct repayWei seizeColl => -- `LiquidateOrVaporizeImpl.sol:55-189`
      if isCollateralized s liquidAcct then .error (.Revert "UnliquidatableAccount")
      else if repayWei == 0 || repayWei > s.userBorrowWei liquidAcct || repayWei > s.totalBorrowWei then
        .error (.Revert "InvalidLiquidation")
      else if seizeColl > s.userColl liquidAcct then .error (.Revert "InsufficientCollateral")
      else let delivered := repayWei - (repayWei * s.token.flags.feeBps) / BPS
      .ok { s with totalBorrowWei := s.totalBorrowWei - repayWei, actualBal := s.actualBal + delivered,
                   userBorrowWei := updMap s.userBorrowWei liquidAcct (s.userBorrowWei liquidAcct - repayWei),
                   userColl := updMap s.userColl liquidAcct (s.userColl liquidAcct - seizeColl) }
  | .vaporize vaporAcct debtWei => -- `LiquidateOrVaporizeImpl.sol:191-372` (`_vaporizeUsingExcess` + socialization)
      if !isVaporizable s vaporAcct then .error (.Revert "UnvaporizableAccount")
      else if debtWei == 0 || debtWei > s.userBorrowWei vaporAcct || debtWei > s.totalBorrowWei then
        .error (.Revert "InvalidVaporize")
      else
        let excess := excessTokens s
        let usedExcess := min debtWei excess
        let socialized := debtWei - usedExcess
        if socialized > s.totalSupplyWei then .error (.Revert "InsolventMarket")
        else .ok { s with totalBorrowWei := s.totalBorrowWei - debtWei,
                          totalSupplyWei := s.totalSupplyWei - socialized,
                          userBorrowWei := updMap s.userBorrowWei vaporAcct (s.userBorrowWei vaporAcct - debtWei) }

/-- **Dolomite Margin Pool Solvency Invariant**: `actualBal + totalBorrowWei ≥ totalSupplyWei`
    (non-negative excess tokens per `Storage.sol:266-291`), valid `marginRatioBps ≤ BPS`, and zero-fee ERC-20. -/
def GlobalInv (s : DolomiteWorld) : Prop :=
  s.actualBal + s.totalBorrowWei ≥ s.totalSupplyWei ∧
  s.marginRatioBps ≤ BPS ∧
  s.token.flags.feeBps = 0

/-- Wrapper-free composed Dolomite margin system (`stepOperate` + `stepLiquidateVaporize`). -/
def dolomiteSystem (init : DolomiteWorld → Prop) : EvmSystem DolomiteWorld (Action2 OperateAction LiqVapAction) :=
  compose2 init stepOperate stepLiquidateVaporize

theorem stepOperate_preserves_inv (s : DolomiteWorld) (act : OperateAction) (s' : DolomiteWorld)
    (hInv : GlobalInv s) (hStep : stepOperate s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSolv, hRatio, hFee0⟩
  cases act with
  | deposit _ _ =>
      simp only [stepOperate, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]; exact ⟨by omega, hRatio, hFee0⟩
  | withdraw _ amount =>
      simp only [stepOperate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hSup, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      have hS : amount ≤ s.totalSupplyWei := by simp at hSup; omega
      have hB : amount ≤ s.actualBal := by simp at hBal; omega
      exact ⟨by omega, hRatio, hFee0⟩
  | borrow _ amount =>
      simp only [stepOperate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      have hB : amount ≤ s.actualBal := by simp at hBal; omega
      exact ⟨by omega, hRatio, hFee0⟩
  | repay _ amount =>
      simp only [stepOperate, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDebt, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      have hD : amount ≤ s.totalBorrowWei := by simp at hDebt; omega
      exact ⟨by omega, hRatio, hFee0⟩

theorem stepLiquidateVaporize_preserves_inv (s : DolomiteWorld) (act : LiqVapAction) (s' : DolomiteWorld)
    (hInv : GlobalInv s) (hStep : stepLiquidateVaporize s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSolv, hRatio, hFee0⟩
  cases act with
  | oracleUpdate _ =>
      simp only [stepLiquidateVaporize] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSolv, hRatio, hFee0⟩
  | liquidate _ repayWei _ =>
      simp only [stepLiquidateVaporize, hFee0, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDebt, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [GlobalInv]
      have hD : repayWei ≤ s.totalBorrowWei := by simp at hDebt; omega
      exact ⟨by omega, hRatio, hFee0⟩
  | vaporize _ debtWei =>
      simp only [stepLiquidateVaporize] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hDebt, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSoc, hStep⟩
      injection hStep with hEq; subst hEq
      have hD : debtWei ≤ s.totalBorrowWei := by simp at hDebt; omega
      simp only [GlobalInv, excessTokens, hSolv, ite_true] at hSoc ⊢
      exact ⟨by omega, hRatio, hFee0⟩

/-- **Inductive Margin Pool Solvency Theorem** (`compose2_inductive_invariant`). -/
theorem dolomite_solvency_inductive (init : DolomiteWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (dolomiteSystem init) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepOperate stepLiquidateVaporize
    hInit stepOperate_preserves_inv stepLiquidateVaporize_preserves_inv

def aliceAddr : Address := addr 0xA11CE
def bobAddr : Address := addr 0xB0B

def witnessDolomiteState : DolomiteWorld := {
  totalSupplyWei := 1_000, totalBorrowWei := 0, actualBal := 1_000,
  userSupplyWei := updMap (fun _ => 0) aliceAddr 1_000,
  userBorrowWei := fun _ => 0,
  userColl := updMap (fun _ => 0) bobAddr 1_000,
  marginRatioBps := 1_500, collPrice := 10_000, token := specWeth }

private def wD1 : DolomiteWorld := { witnessDolomiteState with
  totalBorrowWei := 800, actualBal := 200, userBorrowWei := updMap (fun _ => 0) bobAddr 800 }
private def wD2 : DolomiteWorld := { wD1 with collPrice := 3_000 }
private def wD3 : DolomiteWorld := { wD2 with
  totalBorrowWei := 500, actualBal := 500,
  userBorrowWei := updMap wD2.userBorrowWei bobAddr 500,
  userColl := updMap wD2.userColl bobAddr 0 }
private def wD4 : DolomiteWorld := { wD3 with
  totalBorrowWei := 0, totalSupplyWei := 500,
  userBorrowWei := updMap wD3.userBorrowWei bobAddr 0 }

/-- **Real Seam / Counterexample Theorem (Undercollateralized `vaporize` Socializes Excess Debt Across Suppliers)**:
    When Bob's collateral crashes (`10_000` → `3_000`) and liquidation exhausts all collateral (`userColl = 0`)
    leaving `500` wei unbacked debt with `excessTokens = 0`, `vaporize` (`LiquidateOrVaporizeImpl.sol:191-372`,
    `Storage.sol:765-787`) socializes the `500` wei shortfall across suppliers (`totalSupplyWei: 1_000 → 500`),
    so Alice's full `1_000` wei withdrawal reverts (`InsufficientSupply`) while `GlobalInv` remains preserved. -/
theorem counterexample_dolomite_vaporize_socializes_debt_seam :
    ∃ s1 s2 s3 s4,
      GlobalInv witnessDolomiteState ∧
      stepOperate witnessDolomiteState (.borrow bobAddr 800) = .ok s1 ∧
      stepLiquidateVaporize s1 (.oracleUpdate 3_000) = .ok s2 ∧
      isCollateralized s2 bobAddr = false ∧
      stepLiquidateVaporize s2 (.liquidate bobAddr 300 1_000) = .ok s3 ∧
      isVaporizable s3 bobAddr = true ∧ excessTokens s3 = 0 ∧
      stepLiquidateVaporize s3 (.vaporize bobAddr 500) = .ok s4 ∧
      Reachable (dolomiteSystem (· = witnessDolomiteState)) s4 ∧ GlobalInv s4 ∧
      s4.totalSupplyWei = 500 ∧ s4.actualBal = 500 ∧ s4.userSupplyWei aliceAddr = 1_000 ∧
      stepOperate s4 (.withdraw aliceAddr 1_000) = .error (.Revert "InsufficientSupply") := by
  have hInv0 : GlobalInv witnessDolomiteState := ⟨by decide, by decide, rfl⟩
  have h1 : stepOperate witnessDolomiteState (.borrow bobAddr 800) = .ok wD1 := by
    simp [stepOperate, isCollateralized, updMap, witnessDolomiteState, wD1, aliceAddr, bobAddr, BPS, PRICE_SCALE]; decide
  have h2 : stepLiquidateVaporize wD1 (.oracleUpdate 3_000) = .ok wD2 := by
    simp [stepLiquidateVaporize, wD2]
  have hIns : isCollateralized wD2 bobAddr = false := by
    simp [isCollateralized, updMap, wD2, wD1, witnessDolomiteState, aliceAddr, bobAddr, BPS, PRICE_SCALE]; decide
  have h3 : stepLiquidateVaporize wD2 (.liquidate bobAddr 300 1_000) = .ok wD3 := by
    simp only [stepLiquidateVaporize, hIns]
    simp [updMap, wD2, wD1, wD3, witnessDolomiteState, aliceAddr, bobAddr, specWeth, BPS]
  have hVap : isVaporizable wD3 bobAddr = true := by
    simp [isVaporizable, updMap, wD3, wD2, wD1, witnessDolomiteState, aliceAddr, bobAddr]; decide
  have hExc : excessTokens wD3 = 0 := by
    simp [excessTokens, wD3, wD2, wD1, witnessDolomiteState]
  have h4 : stepLiquidateVaporize wD3 (.vaporize bobAddr 500) = .ok wD4 := by
    simp only [stepLiquidateVaporize, hVap, hExc]
    simp [updMap, wD3, wD4, wD2, wD1, witnessDolomiteState, bobAddr]
  have hReach4 : Reachable (dolomiteSystem (· = witnessDolomiteState)) wD4 :=
    .step (.step (.step (.step (.init rfl) (a := .a (.borrow bobAddr 800)) h1)
      (a := .b (.oracleUpdate 3_000)) h2) (a := .b (.liquidate bobAddr 300 1_000)) h3)
      (a := .b (.vaporize bobAddr 500)) h4
  have hInv4 := dolomite_solvency_inductive (· = witnessDolomiteState) (fun _ h => h ▸ hInv0) wD4 hReach4
  refine ⟨wD1, wD2, wD3, wD4, hInv0, h1, h2, hIns, h3, hVap, hExc, h4, hReach4, hInv4, rfl, rfl, ?_, ?_⟩
  · simp [updMap, wD4, wD3, wD2, wD1, witnessDolomiteState, aliceAddr]
  · simp [stepOperate, updMap, wD4, wD3, wD2, wD1, witnessDolomiteState, aliceAddr]

end Evm.Protocols.Dolomite
