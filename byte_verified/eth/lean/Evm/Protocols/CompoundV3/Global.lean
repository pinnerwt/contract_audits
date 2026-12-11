/-
  Evm/Protocols/CompoundV3/Global.lean — Formal Model & Verification of Compound V3 (`Comet`)
  Verbatim Solidity 0.8.15 (`audits/evm-next20/compound-v3/contracts/`):
    - `CometStorage.sol:50-72`, `CometCore.sol:42-57, 90-126` (`BASE_INDEX_SCALE`, `presentValue/principalValue`)
    - `CometWithExtendedAssetList.sol:355-368` (`getCollateralReserves`, `getReserves`), `L375-454` (`isBorrowCollateralized`, `isLiquidatable`),
      `L754-798` (`supplyBase`, `supplyCollateral`), `L976-1024` (`withdrawBase`, `withdrawCollateral`),
      `L1031-1161` (`absorb`, `absorbInternal`, `buyCollateral`, `quoteCollateral`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CompoundV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def BASE_INDEX_SCALE : Nat := 1000000000000000 -- `CometCore.sol:51` (1e15)
def PRICE_SCALE      : Nat := 100000000        -- `CometCore.sol:54` (1e8)
def BPS_SCALE        : Nat := 10000            -- Basis-point factor scale (1e4)
def COMET_ADDR       : Address := addr 0xc3d6  -- Canonical cUSDCv3 Comet proxy

@[inline] def presentValueSupply (idx p : Nat) : Nat := (p * idx) / BASE_INDEX_SCALE
@[inline] def presentValueBorrow (idx p : Nat) : Nat := (p * idx) / BASE_INDEX_SCALE
@[inline] def principalValueSupply (idx pv : Nat) : Nat := (pv * BASE_INDEX_SCALE) / idx
@[inline] def principalValueBorrow (idx pv : Nat) : Nat := (pv * BASE_INDEX_SCALE + idx - 1) / idx

/-! ### Multi-Account State (`CometStorage.sol:50-72`) & Verbatim Views (`Comet.sol:355-454, 1149`) -/

structure CometWorld where
  actualBaseBal   : Nat            -- `IERC20(baseToken).balanceOf(this)` (`Comet.sol:364`)
  totalSupplyBase : Nat            -- `CometStorage.sol:54`
  totalBorrowBase : Nat            -- `CometStorage.sol:55`
  collateralBal   : Nat            -- `IERC20(collToken).balanceOf(this)` (`Comet.sol:356`)
  totalSupplyColl : Nat            -- `totalsCollateral[asset].totalSupplyAsset` (`CometStorage.sol:25`)
  baseSupplyIndex : Nat            -- `CometStorage.sol:50` (init `BASE_INDEX_SCALE`)
  baseBorrowIndex : Nat            -- `CometStorage.sol:51` (init `BASE_INDEX_SCALE`)
  userSupply      : Address → Nat  -- Positive part of `userBasic[u].principal` (`CometStorage.sol:30`)
  userBorrow      : Address → Nat  -- Negative magnitude of `userBasic[u].principal` (`CometStorage.sol:30`)
  userCollateral  : Address → Nat  -- `userCollateral[u][asset].balance` (`CometStorage.sol:38`)
  collateralPrice : Nat            -- Collateral oracle price in `PRICE_SCALE` (`Comet.sol:344`)
  basePrice       : Nat            -- Base oracle price in `PRICE_SCALE` (`Comet.sol:344`)
  borrowCfBps     : Nat            -- `borrowCollateralFactor` in bps (`CometCore.sol:14`)
  liqCfBps        : Nat            -- `liquidateCollateralFactor` in bps (`CometCore.sol:15`)
  liqFactorBps    : Nat            -- `liquidationFactor` in bps (`CometCore.sol:16`)
  storeFrontBps   : Nat            -- `storeFrontPriceFactor` in bps (`Comet.sol:68`)
  targetReserves  : Nat            -- `targetReserves` (`Comet.sol:95`)
  baseToken       : TokenSpec      -- Base ERC-20 (`Comet.sol:26`)
  collToken       : TokenSpec      -- Collateral ERC-20 (`CometCore.sol:11`)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-- `Comet.sol:362-368`: signed base reserves `balance - totalSupply + totalBorrow`. -/
def getReserves (s : CometWorld) : Int := (s.actualBaseBal : Int) - (s.totalSupplyBase : Int) + (s.totalBorrowBase : Int)
/-- `Comet.sol:355-357`: protocol collateral reserves `balance - totalSupplyAsset`. -/
def getCollateralReserves (s : CometWorld) : Nat := s.collateralBal - s.totalSupplyColl
/-- `Comet.sol:375-411`: borrow collateralization check. -/
def isBorrowCollateralized (s : CometWorld) (u : Address) : Bool :=
  if s.userBorrow u == 0 then true
  else decide ((s.userCollateral u * s.collateralPrice * s.borrowCfBps) / BPS_SCALE ≥ s.userBorrow u * s.basePrice)
/-- `Comet.sol:418-454`: liquidation eligibility check. -/
def isLiquidatable (s : CometWorld) (u : Address) : Bool :=
  if s.userBorrow u == 0 then false
  else decide ((s.userCollateral u * s.collateralPrice * s.liqCfBps) / BPS_SCALE < s.userBorrow u * s.basePrice)
/-- `Comet.sol:1149-1161`: collateral storefront quote for `baseAmount`. -/
def quoteCollateral (s : CometWorld) (baseAmount : Nat) : Nat :=
  let discountBps := (s.storeFrontBps * (BPS_SCALE - s.liqFactorBps)) / BPS_SCALE
  let discountedPrice := (s.collateralPrice * (BPS_SCALE - discountBps)) / BPS_SCALE
  if discountedPrice == 0 then 0 else (baseAmount * s.basePrice) / discountedPrice

/-! ### Raw Subsystems (`stepUser`, `stepMarket`, `stepAbsorb`) — Zero Wrapper Guards -/

inductive UserAction where
  | supply (user : Address) (amount : Nat) | withdraw (user : Address) (amount : Nat)
  | supplyCollateral (user : Address) (amount : Nat) | withdrawCollateral (user : Address) (amount : Nat)

inductive MarketAction where
  | buyCollateral (buyer : Address) (baseAmount minColl : Nat) | updatePrice (newCollPrice : Nat)

inductive AbsorbAction where
  | absorb (account : Address) | buyCollateral (buyer : Address) (baseAmount minColl : Nat) | updatePrice (newCollPrice : Nat)

def stepUser (s : CometWorld) (act : UserAction) : RuntimeResult CometWorld := match act with
  | .supply user amount => -- `Comet.sol:754-776` (`supplyBase`, `doTransferIn` balance diff `L660, 677`)
    let received := deliveredAmount s.baseToken amount
    let repayAmt := min (s.userBorrow user) received; let supplyAmt := received - repayAmt
    if repayAmt > s.totalBorrowBase then .error .InsufficientBalance
    else .ok { s with
      actualBaseBal := s.actualBaseBal + received, totalSupplyBase := s.totalSupplyBase + supplyAmt,
      totalBorrowBase := s.totalBorrowBase - repayAmt,
      userBorrow := updMap s.userBorrow user (s.userBorrow user - repayAmt),
      userSupply := updMap s.userSupply user (s.userSupply user + supplyAmt) }
  | .withdraw user amount => -- `Comet.sol:976-1003` (`withdrawBase`)
    let wdAmt := min (s.userSupply user) amount; let borrowAmt := amount - wdAmt
    if amount > s.actualBaseBal || wdAmt > s.totalSupplyBase then .error .InsufficientBalance
    else
      let s' := { s with
        actualBaseBal := s.actualBaseBal - amount, totalSupplyBase := s.totalSupplyBase - wdAmt,
        totalBorrowBase := s.totalBorrowBase + borrowAmt,
        userSupply := updMap s.userSupply user (s.userSupply user - wdAmt),
        userBorrow := updMap s.userBorrow user (s.userBorrow user + borrowAmt) }
      if s'.userBorrow user > 0 && !isBorrowCollateralized s' user then .error (.Revert "NotCollateralized") else .ok s'
  | .supplyCollateral user amount => -- `Comet.sol:781-798`
    let received := deliveredAmount s.collToken amount
    .ok { s with
      collateralBal := s.collateralBal + received, totalSupplyColl := s.totalSupplyColl + received,
      userCollateral := updMap s.userCollateral user (s.userCollateral user + received) }
  | .withdrawCollateral user amount => -- `Comet.sol:1008-1024`
    if amount > s.userCollateral user || amount > s.totalSupplyColl || amount > s.collateralBal then .error .InsufficientBalance
    else
      let s' := { s with
        collateralBal := s.collateralBal - amount, totalSupplyColl := s.totalSupplyColl - amount,
        userCollateral := updMap s.userCollateral user (s.userCollateral user - amount) }
      if !isBorrowCollateralized s' user then .error (.Revert "NotCollateralized") else .ok s'

def stepMarket (s : CometWorld) (act : MarketAction) : RuntimeResult CometWorld := match act with
  | .buyCollateral _ baseAmount minColl => -- `Comet.sol:1122-1141`
    if getReserves s ≥ (s.targetReserves : Int) then .error (.Revert "NotForSale")
    else
      let received := deliveredAmount s.baseToken baseAmount; let collOut := quoteCollateral s received
      if collOut < minColl then .error (.Revert "TooMuchSlippage")
      else if collOut > getCollateralReserves s then .error (.Revert "InsufficientReserves")
      else .ok { s with actualBaseBal := s.actualBaseBal + received, collateralBal := s.collateralBal - collOut }
  | .updatePrice newCollPrice => -- `Comet.sol:344-348`
    if newCollPrice = 0 then .error (.Revert "BadPrice") else .ok { s with collateralPrice := newCollPrice }

def stepAbsorb (s : CometWorld) (act : AbsorbAction) : RuntimeResult CometWorld := match act with
  | .buyCollateral buyer baseAmount minColl => stepMarket s (.buyCollateral buyer baseAmount minColl)
  | .updatePrice newCollPrice => stepMarket s (.updatePrice newCollPrice)
  | .absorb account => -- `Comet.sol:1056-1112` (`absorbInternal`: `actualBaseBal` UNCHANGED!)
    if !isLiquidatable s account then .error (.Revert "NotLiquidatable")
    else
      let seize := s.userCollateral account; let oldBorrow := s.userBorrow account
      if seize > s.totalSupplyColl || oldBorrow > s.totalBorrowBase then .error .InsufficientBalance
      else
        let deltaVal := (seize * s.collateralPrice * s.liqFactorBps) / BPS_SCALE
        let deltaBase := if s.basePrice == 0 then 0 else deltaVal / s.basePrice
        let newSupply := if deltaBase > oldBorrow then deltaBase - oldBorrow else 0
        .ok { s with
          totalSupplyColl := s.totalSupplyColl - seize, totalBorrowBase := s.totalBorrowBase - oldBorrow,
          totalSupplyBase := s.totalSupplyBase + newSupply, userCollateral := updMap s.userCollateral account 0,
          userBorrow := updMap s.userBorrow account 0, userSupply := updMap s.userSupply account newSupply }

/-! ### Global Invariants & Wrapper-Free `compose2_inductive_invariant` Proofs -/

def CometCoreInv (s : CometWorld) : Prop :=
  isSafeErc20 s.baseToken ∧ isSafeErc20 s.collToken ∧
  s.basePrice > 0 ∧ s.collateralPrice > 0 ∧ s.collateralBal ≥ s.totalSupplyColl

def GlobalInv (s : CometWorld) : Prop :=
  CometCoreInv s ∧ s.actualBaseBal + s.totalBorrowBase ≥ s.totalSupplyBase

theorem stepUser_preserves_global (s : CometWorld) (a : UserAction) (s' : CometWorld)
    (hInv : GlobalInv s) (hStep : stepUser s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨⟨hBase, hColl, hBP, hCP, hCollSolv⟩, hBaseSolv⟩
  cases a with
  | supply _ _ =>
    unfold stepUser at hStep; have ⟨h1, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    exact ⟨⟨hBase, hColl, hBP, hCP, hCollSolv⟩, by dsimp only; omega⟩
  | withdraw _ _ =>
    unfold stepUser at hStep; have ⟨h1, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    exact ⟨⟨hBase, hColl, hBP, hCP, hCollSolv⟩, by dsimp only; omega⟩
  | supplyCollateral _ _ =>
    unfold stepUser at hStep; injection hStep with hEq; subst hEq; exact ⟨⟨hBase, hColl, hBP, hCP, by dsimp only; omega⟩, hBaseSolv⟩
  | withdrawCollateral _ _ =>
    unfold stepUser at hStep; have ⟨h1, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    exact ⟨⟨hBase, hColl, hBP, hCP, by dsimp only; omega⟩, hBaseSolv⟩

theorem stepMarket_preserves_global (s : CometWorld) (a : MarketAction) (s' : CometWorld)
    (hInv : GlobalInv s) (hStep : stepMarket s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨⟨hBase, hColl, hBP, hCP, hCollSolv⟩, hBaseSolv⟩
  cases a with
  | buyCollateral _ _ _ =>
    unfold stepMarket at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨h3, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; unfold getCollateralReserves at h3
    exact ⟨⟨hBase, hColl, hBP, hCP, by dsimp only; omega⟩, by dsimp only; omega⟩
  | updatePrice _ =>
    unfold stepMarket at hStep; have ⟨h1, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    exact ⟨⟨hBase, hColl, hBP, by dsimp only; omega, hCollSolv⟩, hBaseSolv⟩

theorem stepUser_preserves_core (s : CometWorld) (a : UserAction) (s' : CometWorld)
    (hInv : CometCoreInv s) (hStep : stepUser s a = .ok s') : CometCoreInv s' := by
  rcases hInv with ⟨hBase, hColl, hBP, hCP, hCollSolv⟩
  cases a with
  | supply _ _ => unfold stepUser at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; exact ⟨hBase, hColl, hBP, hCP, hCollSolv⟩
  | withdraw _ _ => unfold stepUser at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; exact ⟨hBase, hColl, hBP, hCP, hCollSolv⟩
  | supplyCollateral _ _ => unfold stepUser at hStep; injection hStep with hEq; subst hEq; exact ⟨hBase, hColl, hBP, hCP, by dsimp only; omega⟩
  | withdrawCollateral _ _ =>
    unfold stepUser at hStep; have ⟨h1, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; exact ⟨hBase, hColl, hBP, hCP, by dsimp only; omega⟩

theorem stepAbsorb_preserves_core (s : CometWorld) (a : AbsorbAction) (s' : CometWorld)
    (hInv : CometCoreInv s) (hStep : stepAbsorb s a = .ok s') : CometCoreInv s' := by
  rcases hInv with ⟨hBase, hColl, hBP, hCP, hCollSolv⟩
  cases a with
  | buyCollateral _ _ _ =>
    unfold stepAbsorb stepMarket at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨h3, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq; unfold getCollateralReserves at h3
    exact ⟨hBase, hColl, hBP, hCP, by dsimp only; omega⟩
  | updatePrice _ =>
    unfold stepAbsorb stepMarket at hStep; have ⟨h1, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hEq; subst hEq
    exact ⟨hBase, hColl, hBP, by dsimp only; omega, hCollSolv⟩
  | absorb _ =>
    unfold stepAbsorb at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨h2, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hEq; subst hEq; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
    exact ⟨hBase, hColl, hBP, hCP, by dsimp only; omega⟩

/-- **Theorem (Base Reserve Solvency — Wrapper-Free `compose2`)**:
    Under `isSafeErc20`, `actualBaseBal + totalBorrowBase ≥ totalSupplyBase` (`getReserves ≥ 0`). -/
theorem comet_solvency_inductive (init : CometWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepUser stepMarket) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepUser stepMarket
    hInit stepUser_preserves_global stepMarket_preserves_global

/-- **Theorem (Full-System Collateral Solvency — Wrapper-Free `compose2`)**:
    Across ALL raw `stepUser` + `stepAbsorb` (including `absorb`), `collateralBal ≥ totalSupplyColl`. -/
theorem comet_collateral_solvency_inductive (init : CometWorld → Prop) (hInit : ∀ s, init s → CometCoreInv s) :
    ∀ s, Reachable (compose2 init stepUser stepAbsorb) s → CometCoreInv s :=
  compose2_inductive_invariant init CometCoreInv stepUser stepAbsorb
    hInit stepUser_preserves_core stepAbsorb_preserves_core

/-! ### Real Seam: Absorption Deficit / Negative Reserves (`absorb` → `getReserves() < 0`) -/

def initComet (s : CometWorld) : Prop :=
  s.actualBaseBal = 0 ∧ s.totalSupplyBase = 0 ∧ s.totalBorrowBase = 0 ∧ s.collateralBal = 0 ∧
  s.totalSupplyColl = 0 ∧ s.baseSupplyIndex = BASE_INDEX_SCALE ∧ s.baseBorrowIndex = BASE_INDEX_SCALE ∧
  (∀ u, s.userSupply u = 0 ∧ s.userBorrow u = 0 ∧ s.userCollateral u = 0) ∧
  s.basePrice > 0 ∧ s.collateralPrice > 0 ∧ isSafeErc20 s.baseToken ∧ isSafeErc20 s.collToken

def cometFullSystem : EvmSystem CometWorld (Action2 UserAction AbsorbAction) :=
  compose2 initComet stepUser stepAbsorb

/-- **Counterexample Theorem (Absorption Deficit / Negative Reserves Seam)**:
    `absorbInternal` (`Comet.sol:1056-1112`) clears underwater debt without adding base tokens.
    When 1 ETH crashes from $2000 to $500 against 1000 base debt, `absorb` drives
    `totalSupplyBase > actualBaseBal + totalBorrowBase` (`getReserves = -1000 < 0`). -/
theorem counterexample_comet_absorb_negative_reserves :
    ∃ s, Reachable cometFullSystem s ∧
      s.totalSupplyBase > s.actualBaseBal + s.totalBorrowBase ∧ getReserves s < 0 := by
  let alice := addr 0xA11CE; let bob := addr 0xB0B
  have hne : (bob == alice) = false := by decide
  let s0 : CometWorld := {
    actualBaseBal := 0, totalSupplyBase := 0, totalBorrowBase := 0, collateralBal := 0, totalSupplyColl := 0,
    baseSupplyIndex := BASE_INDEX_SCALE, baseBorrowIndex := BASE_INDEX_SCALE,
    userSupply := fun _ => 0, userBorrow := fun _ => 0, userCollateral := fun _ => 0,
    collateralPrice := 2000 * PRICE_SCALE, basePrice := PRICE_SCALE, borrowCfBps := 8000, liqCfBps := 8500,
    liqFactorBps := 9500, storeFrontBps := 6000, targetReserves := 10000, baseToken := specWeth, collToken := specWeth }
  let next (s : CometWorld) (a : Action2 UserAction AbsorbAction) : CometWorld :=
    match cometFullSystem.step s a with | .ok s' => s' | .error _ => s
  let s1 := next s0 (.a (.supply alice 1000));       let s2 := next s1 (.a (.supplyCollateral bob 1))
  let s3 := next s2 (.a (.withdraw bob 1000));       let s4 := next s3 (.b (.updatePrice (500 * PRICE_SCALE)))
  let s5 := next s4 (.b (.absorb bob))
  have h0 : Reachable cometFullSystem s0 :=
    Reachable.init ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
      by decide, by decide, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  have h1 : Reachable cometFullSystem s1 := Reachable.step (a := .a (.supply alice 1000)) h0 rfl
  have h2 : Reachable cometFullSystem s2 := Reachable.step (a := .a (.supplyCollateral bob 1)) h1 rfl
  have h3 : Reachable cometFullSystem s3 := Reachable.step (a := .a (.withdraw bob 1000)) h2
    (by simp [s3, s2, s1, s0, next, cometFullSystem, compose2, stepUser, isBorrowCollateralized, updMap, deliveredAmount, specWeth, hne, PRICE_SCALE, BPS_SCALE])
  have h4 : Reachable cometFullSystem s4 := Reachable.step (a := .b (.updatePrice (500 * PRICE_SCALE))) h3
    (by simp [s4, s3, s2, s1, s0, next, cometFullSystem, compose2, stepAbsorb, stepMarket, stepUser, isBorrowCollateralized, updMap, deliveredAmount, specWeth, hne, PRICE_SCALE, BPS_SCALE])
  have h5 : Reachable cometFullSystem s5 := Reachable.step (a := .b (.absorb bob)) h4
    (by simp [s5, s4, s3, s2, s1, s0, next, cometFullSystem, compose2, stepAbsorb, stepMarket, stepUser, isBorrowCollateralized, isLiquidatable, updMap, deliveredAmount, specWeth, hne, PRICE_SCALE, BPS_SCALE])
  exact ⟨s5, h5,
    by simp [s5, s4, s3, s2, s1, s0, next, cometFullSystem, compose2, stepAbsorb, stepMarket, stepUser, isBorrowCollateralized, isLiquidatable, updMap, deliveredAmount, specWeth, hne, PRICE_SCALE, BPS_SCALE],
    by simp [s5, s4, s3, s2, s1, s0, next, cometFullSystem, compose2, stepAbsorb, stepMarket, stepUser, isBorrowCollateralized, isLiquidatable, getReserves, updMap, deliveredAmount, specWeth, hne, PRICE_SCALE, BPS_SCALE]⟩

end Evm.Protocols.CompoundV3
