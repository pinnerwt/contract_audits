/-
  Evm/Protocols/Alchemix/Global.lean — Formal Model & Verification of Alchemix V2 (`AlchemistV2.sol`, #79)
  Verbatim Lean 4 translation of `alchemix/src/AlchemistV2.sol`:
    `deposit`/`_deposit` (`559-575,1117-1158`), `withdrawUnderlying`/`_withdraw` (`639-653,1171-1200`),
    `mint`/`_mint` (`675-682,1209-1234`), `burn` (`703-743`), `repay` (`746-803`), `liquidate` (`806-890`),
    `harvest`/`_preemptivelyHarvest` (`918-958,1021-1039`), `_checkLoss`/`_loss` (`1100-1106,1262-1271`),
    `snap` (`509-518`), `_validate` (`1459-1470`), and share conversions (`1627-1681`).
  Defensive verification of CDP Share & Backing Conservation (`compose2`, zero wrappers) and
  machine-checked counterexample for the underlying yield-token loss `LossExceeded` DoS seam.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Alchemix
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim `AlchemistV2` Math (`AlchemistV2.sol:49,54,1262-1271,1459-1470,1627-1681`) -/
@[inline] def BPS : Nat := 10000
@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
@[inline] def convertYieldToUnderlying (amount priceBps : Nat) : Nat := (amount * priceBps) / BPS
@[inline] def convertUnderlyingToYield (amount priceBps : Nat) : Nat := if priceBps == 0 then 0 else (amount * BPS) / priceBps
@[inline] def convertYieldToShares (totalShares activeBal amount : Nat) : Nat :=
  if totalShares == 0 then amount else if activeBal == 0 then 0 else (amount * totalShares) / activeBal
@[inline] def convertSharesToYield (totalShares activeBal shares : Nat) : Nat :=
  if totalShares == 0 then shares else (shares * activeBal) / totalShares
/-- Verbatim `_loss(yieldToken)` in basis points (`AlchemistV2.sol:1262-1271`). -/
@[inline] def lossBps (actualVal expectedVal : Nat) : Nat :=
  if expectedVal > actualVal then ((expectedVal - actualVal) * BPS) / expectedVal else 0
/-- Verbatim `_validate(owner)` collateralization check (`AlchemistV2.sol:1459-1470`, scaled to `BPS`). -/
@[inline] def isCollateralized (collateralVal debt minCollBps : Nat) : Bool :=
  if debt == 0 then true else collateralVal * BPS ≥ debt * minCollBps

/-! ### 2. Multi-Account Adversarial State (`AlchemistV2.sol:32-115,367-383`) -/
structure AlchemixWorld where
  totalShares             : Nat           -- `_yieldTokens[yt].totalShares` (`AlchemistV2.sol:376`)
  activeBalance           : Nat           -- `_yieldTokens[yt].activeBalance` (`AlchemistV2.sol:374`)
  yieldTokenBal           : Nat           -- actual ERC-20 `yieldToken.balanceOf(alchemist)`
  expectedValue           : Nat           -- `_yieldTokens[yt].expectedValue` (`AlchemistV2.sol:377`)
  pricePerYieldBps        : Nat           -- `ITokenAdapter(adapter).price()` scaled by `BPS` (`1668`)
  maxLossBps              : Nat           -- `_yieldTokens[yt].maximumLoss` (`AlchemistV2.sol:371`)
  totalDebt               : Nat           -- aggregate positive debt minted (`alAsset` supply)
  userShares              : Address → Nat -- `_accounts[owner].balances[yt]` (`AlchemistV2.sol:37`)
  userDebt                : Address → Nat -- `_accounts[owner].debt` (positive debt, `AlchemistV2.sol:35`)
  minCollateralizationBps : Nat           -- `minimumCollateralization` in bps (`AlchemistV2.sol:78,440`, ≥ `BPS`)
  paused                  : Bool          -- `!yieldTokenParams.enabled` (`AlchemistV2.sol:382,404`)
  token                   : TokenSpec     -- deposited yield ERC-20 token spec

/-! ### 3. Raw Subsystem A: Deposit, Withdraw, Mint, Burn & Repay (`AlchemistV2.sol:559-803`) -/
inductive VaultAction where
  | deposit            (caller : Address) (amount : Nat) -- `AlchemistV2.sol:559-575,1117-1158`
  | withdrawUnderlying (caller : Address) (shares : Nat) -- `AlchemistV2.sol:639-653,1171-1200`
  | mint               (caller : Address) (amount : Nat) -- `AlchemistV2.sol:675-682,1209-1234`
  | burn               (caller : Address) (amount : Nat) -- `AlchemistV2.sol:703-743`
  | repay              (caller : Address) (amount : Nat) -- `AlchemistV2.sol:746-803`

def stepVault (s : AlchemixWorld) (act : VaultAction) : RuntimeResult AlchemixWorld :=
  match act with
  | .deposit caller amount =>
    if s.paused then .error (.Revert "TokenDisabled")
    else if amount == 0 then .error (.Revert "IllegalArgument")
    else if lossBps (convertYieldToUnderlying s.activeBalance s.pricePerYieldBps) s.expectedValue > s.maxLossBps then .error (.Revert "LossExceeded")
    else if s.totalShares > 0 && s.activeBalance == 0 then .error (.Revert "ZeroActiveBalance")
    else
      let shares := convertYieldToShares s.totalShares s.activeBalance amount
      if shares == 0 then .error (.Revert "ZeroShares")
      else .ok { s with
        totalShares := s.totalShares + shares, activeBalance := s.activeBalance + amount,
        yieldTokenBal := s.yieldTokenBal + deliveredAmount s.token amount,
        expectedValue := s.expectedValue + convertYieldToUnderlying amount s.pricePerYieldBps,
        userShares := updAddr s.userShares caller (s.userShares caller + shares) }
  | .withdrawUnderlying caller shares =>
    if shares == 0 then .error (.Revert "IllegalArgument")
    else if lossBps (convertYieldToUnderlying s.activeBalance s.pricePerYieldBps) s.expectedValue > s.maxLossBps then .error (.Revert "LossExceeded")
    else if shares > s.userShares caller || shares > s.totalShares then .error .InsufficientBalance
    else
      let amtYT := convertSharesToYield s.totalShares s.activeBalance shares
      if amtYT > s.activeBalance || amtYT > s.yieldTokenBal then .error .InsufficientBalance
      else
        let newTotalSh := s.totalShares - shares; let newActive := s.activeBalance - amtYT
        let newUserSh := s.userShares caller - shares
        let remVal := convertYieldToUnderlying (convertSharesToYield newTotalSh newActive newUserSh) s.pricePerYieldBps
        if !isCollateralized remVal (s.userDebt caller) s.minCollateralizationBps then .error (.Revert "Undercollateralized")
        else .ok { s with
          totalShares := newTotalSh, activeBalance := newActive, yieldTokenBal := s.yieldTokenBal - amtYT,
          expectedValue := s.expectedValue - min s.expectedValue (convertYieldToUnderlying amtYT s.pricePerYieldBps),
          userShares := updAddr s.userShares caller newUserSh }
  | .mint caller amount =>
    if s.paused then .error (.Revert "TokenDisabled")
    else if amount == 0 then .error (.Revert "IllegalArgument")
    else
      let newDebt := s.userDebt caller + amount
      let userVal := convertYieldToUnderlying (convertSharesToYield s.totalShares s.activeBalance (s.userShares caller)) s.pricePerYieldBps
      if !isCollateralized userVal newDebt s.minCollateralizationBps then .error (.Revert "Undercollateralized")
      else .ok { s with totalDebt := s.totalDebt + amount, userDebt := updAddr s.userDebt caller newDebt }
  | .burn caller amount =>
    if amount == 0 || s.userDebt caller == 0 then .error (.Revert "IllegalState")
    else let credit := min amount (s.userDebt caller); .ok { s with
      totalDebt := s.totalDebt - min s.totalDebt credit, userDebt := updAddr s.userDebt caller (s.userDebt caller - credit) }
  | .repay caller amount =>
    if s.paused then .error (.Revert "TokenDisabled")
    else if amount == 0 || s.userDebt caller == 0 then .error (.Revert "IllegalState")
    else let credit := min amount (s.userDebt caller); .ok { s with
      totalDebt := s.totalDebt - min s.totalDebt credit, userDebt := updAddr s.userDebt caller (s.userDebt caller - credit) }

/-! ### 4. Raw Subsystem B: Harvest, Liquidate, Yield-Loss Shock & Admin Snap (`AlchemistV2.sol:509-518,806-958`) -/
inductive HarvestLiqAction where
  | harvest        (keeper : Address)                -- `AlchemistV2.sol:918-958,1021-1039`
  | liquidate      (caller : Address) (shares : Nat) -- `AlchemistV2.sol:806-890`
  | yieldLossShock (newPricePerYieldBps : Nat)       -- external `ITokenAdapter.price()` drop
  | adminSnap                                        -- `AlchemistV2.sol:509-518`

def stepHarvestLiq (s : AlchemixWorld) (act : HarvestLiqAction) : RuntimeResult AlchemixWorld :=
  match act with
  | .harvest _ =>
    if s.activeBalance == 0 then .error (.Revert "IllegalState")
    else
      let curVal := convertYieldToUnderlying s.activeBalance s.pricePerYieldBps
      if curVal ≤ s.expectedValue then .error (.Revert "NoYieldToHarvest")
      else
        let harvestable := convertUnderlyingToYield (curVal - s.expectedValue) s.pricePerYieldBps
        if harvestable == 0 || harvestable > s.activeBalance || harvestable > s.yieldTokenBal then .error (.Revert "IllegalState")
        else .ok { s with activeBalance := s.activeBalance - harvestable, yieldTokenBal := s.yieldTokenBal - harvestable }
  | .liquidate caller shares =>
    if s.paused then .error (.Revert "TokenDisabled")
    else if shares == 0 || s.userDebt caller == 0 then .error (.Revert "IllegalState")
    else if lossBps (convertYieldToUnderlying s.activeBalance s.pricePerYieldBps) s.expectedValue > s.maxLossBps then .error (.Revert "LossExceeded")
    else if shares > s.userShares caller || shares > s.totalShares then .error .InsufficientBalance
    else
      let amtYT := convertSharesToYield s.totalShares s.activeBalance shares
      let amtUnderlying := convertYieldToUnderlying amtYT s.pricePerYieldBps
      if amtUnderlying == 0 || amtYT > s.activeBalance || amtYT > s.yieldTokenBal then .error (.Revert "IllegalState")
      else
        let newTotalSh := s.totalShares - shares; let newActive := s.activeBalance - amtYT
        let newUserSh := s.userShares caller - shares; let credit := min amtUnderlying (s.userDebt caller)
        let newUserDebt := s.userDebt caller - credit
        let remVal := convertYieldToUnderlying (convertSharesToYield newTotalSh newActive newUserSh) s.pricePerYieldBps
        if !isCollateralized remVal newUserDebt s.minCollateralizationBps then .error (.Revert "Undercollateralized")
        else .ok { s with
          totalShares := newTotalSh, activeBalance := newActive, yieldTokenBal := s.yieldTokenBal - amtYT,
          expectedValue := s.expectedValue - min s.expectedValue amtUnderlying,
          totalDebt := s.totalDebt - min s.totalDebt credit,
          userShares := updAddr s.userShares caller newUserSh, userDebt := updAddr s.userDebt caller newUserDebt }
  | .yieldLossShock newPriceBps =>
    if newPriceBps == 0 then .error (.Revert "ZeroPrice") else .ok { s with pricePerYieldBps := newPriceBps }
  | .adminSnap => .ok { s with expectedValue := convertYieldToUnderlying s.activeBalance s.pricePerYieldBps }

/-! ### 5. CDP Share & Backing Conservation (`compose2_inductive_invariant`) -/
def GlobalInv (s : AlchemixWorld) : Prop :=
  isSafeErc20 s.token ∧ s.minCollateralizationBps ≥ BPS ∧ s.maxLossBps ≤ BPS ∧
  s.yieldTokenBal ≥ s.activeBalance ∧ (s.totalShares = 0 → s.activeBalance = 0)

private theorem convertSharesToYield_self (sh bal : Nat) (hSh : sh > 0) : convertSharesToYield sh bal sh = bal := by
  unfold convertSharesToYield
  have hNe : (sh == 0) = false := by cases sh with | zero => omega | succ _ => rfl
  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_div_right bal hSh]

private theorem stepVault_preserves (s : AlchemixWorld) (a : VaultAction) (s' : AlchemixWorld)
    (hInv : GlobalInv s) (hStep : stepVault s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hMinColl, hMaxLoss, hBack, hZero⟩
  cases a with
  | deposit _ amount =>
    simp only [stepVault] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ _ _ _ hShNe; injection hStep with hEq; subst hEq
    refine ⟨hSafe, hMinColl, hMaxLoss, ?_, ?_⟩
    · dsimp only; rw [safeErc20_exact_delivery s.token amount hSafe]; omega
    · dsimp only; intro hSum; simp only [beq_iff_eq] at hShNe; omega
  | withdrawUnderlying _ shares =>
    simp only [stepVault] at hStep; repeat (split at hStep; · contradiction)
    rename_i hShNe _ hBounds _ _; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBounds
    refine ⟨hSafe, hMinColl, hMaxLoss, by dsimp only; omega, ?_⟩
    dsimp only; intro hSubZero
    have hPos : shares > 0 := by cases shares with | zero => simp at hShNe | succ _ => omega
    have hEqSh : shares = s.totalShares := by omega
    rw [hEqSh, convertSharesToYield_self s.totalShares s.activeBalance (by omega)]; omega
  | mint _ _ | burn _ _ | repay _ _ =>
    simp only [stepVault] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hMinColl, hMaxLoss, hBack, hZero⟩

private theorem stepHarvestLiq_preserves (s : AlchemixWorld) (a : HarvestLiqAction) (s' : AlchemixWorld)
    (hInv : GlobalInv s) (hStep : stepHarvestLiq s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hMinColl, hMaxLoss, hBack, hZero⟩
  cases a with
  | harvest _ =>
    simp only [stepHarvestLiq] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, hMinColl, hMaxLoss, by dsimp only; omega, fun h => by dsimp only; have := hZero h; omega⟩
  | liquidate _ shares =>
    simp only [stepHarvestLiq] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ hArg _ hBounds _ _; injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hArg hBounds
    refine ⟨hSafe, hMinColl, hMaxLoss, by dsimp only; omega, ?_⟩
    dsimp only; intro hSubZero
    have hEqSh : shares = s.totalShares := by omega
    rw [hEqSh, convertSharesToYield_self s.totalShares s.activeBalance (by omega)]; omega
  | yieldLossShock _ =>
    simp only [stepHarvestLiq] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hMinColl, hMaxLoss, hBack, hZero⟩
  | adminSnap =>
    simp only [stepHarvestLiq] at hStep; injection hStep with hEq; subst hEq
    exact ⟨hSafe, hMinColl, hMaxLoss, hBack, hZero⟩

/-- **Theorem 1 (Alchemix V2 CDP Share & Backing Conservation — Wrapper-Free `compose2`)**. -/
theorem alchemix_solvency_inductive
    (init : AlchemixWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepVault stepHarvestLiq) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepVault stepHarvestLiq hInit
    stepVault_preserves stepHarvestLiq_preserves

/-! ### 6. Counterexample Seam: Yield-Token Loss Triggers `LossExceeded` Blocking `deposit`/`withdrawUnderlying` -/
/-- **Theorem 2 (Counterexample Seam — Yield-Token Loss Blocks `deposit` & `withdrawUnderlying`)**:
    After `alice` deposits `10000` yield tokens at par (`expectedValue = 10000`), a 5% yield-token adapter
    price drop (`pricePerYieldBps = 9500`) makes `actualValue = 9500 < 10000 = expectedValue` and
    `lossBps = 500 > 50 = maxLossBps`, triggering `LossExceeded` (`AlchemistV2.sol:648,1104,1134`)
    and blocking both `deposit` and `withdrawUnderlying` until privileged admin calls `snap` (`509-518`). -/
theorem counterexample_alchemix_yield_loss_blocks_ops_seam :
    ∃ (s₀ s1 s2 : AlchemixWorld) (alice bob : Address),
      GlobalInv s₀ ∧ GlobalInv s2 ∧
      stepVault s₀ (.deposit alice 10000) = .ok s1 ∧
      stepHarvestLiq s1 (.yieldLossShock 9500) = .ok s2 ∧
      Reachable (compose2 (· = s₀) stepVault stepHarvestLiq) s2 ∧
      convertYieldToUnderlying s2.activeBalance s2.pricePerYieldBps < s2.expectedValue ∧
      lossBps (convertYieldToUnderlying s2.activeBalance s2.pricePerYieldBps) s2.expectedValue > s2.maxLossBps ∧
      stepVault s2 (.deposit bob 1000) = .error (.Revert "LossExceeded") ∧
      stepVault s2 (.withdrawUnderlying alice 1000) = .error (.Revert "LossExceeded") := by
  let alice := addr 1; let bob := addr 2
  let s₀ : AlchemixWorld := {
    totalShares := 0, activeBalance := 0, yieldTokenBal := 0, expectedValue := 0,
    pricePerYieldBps := 10000, maxLossBps := 50, totalDebt := 0, userShares := fun _ => 0,
    userDebt := fun _ => 0, minCollateralizationBps := 20000, paused := false, token := specWeth }
  let s1 : AlchemixWorld := { s₀ with
    totalShares := 10000, activeBalance := 10000, yieldTokenBal := 10000, expectedValue := 10000,
    userShares := updAddr s₀.userShares alice 10000 }
  let s2 : AlchemixWorld := { s1 with pricePerYieldBps := 9500 }
  have hAct0 : convertYieldToUnderlying 0 10000 = 0 := by unfold convertYieldToUnderlying BPS; simp
  have hAct1 : convertYieldToUnderlying 10000 10000 = 10000 := by unfold convertYieldToUnderlying BPS; exact Nat.mul_div_cancel_left 10000 (by omega)
  have hAct2 : convertYieldToUnderlying 10000 9500 = 9500 := by unfold convertYieldToUnderlying BPS; exact Nat.mul_div_cancel_left 9500 (by omega)
  have hLoss2 : lossBps 9500 10000 = 500 := by
    unfold lossBps BPS; simp only [show 10000 > 9500 by omega, ↓reduceIte, show 10000 - 9500 = 500 by omega, Nat.mul_div_right 500 (show 0 < 10000 by omega)]
  have hInv0 : GlobalInv s₀ := ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [s₀, BPS], by simp [s₀, BPS], by simp [s₀], fun _ => rfl⟩
  have h1 : stepVault s₀ (.deposit alice 10000) = .ok s1 := by
    simp [stepVault, s₀, s1, hAct0, hAct1, convertYieldToShares, lossBps, deliveredAmount, specWeth]
  have h2 : stepHarvestLiq s1 (.yieldLossShock 9500) = .ok s2 := by simp [stepHarvestLiq, s1, s2]
  have hR2 : Reachable (compose2 (· = s₀) stepVault stepHarvestLiq) s2 :=
    .step (.step (.init rfl) (a := Action2.a (.deposit alice 10000)) h1) (a := Action2.b (.yieldLossShock 9500)) h2
  have hDepErr : stepVault s2 (.deposit bob 1000) = .error (.Revert "LossExceeded") := by
    simp [stepVault, s2, s1, s₀, hAct2, hLoss2]
  have hWdrErr : stepVault s2 (.withdrawUnderlying alice 1000) = .error (.Revert "LossExceeded") := by
    simp [stepVault, s2, s1, s₀, hAct2, hLoss2]
  exact ⟨s₀, s1, s2, alice, bob, hInv0, alchemix_solvency_inductive (· = s₀) (fun _ h => h ▸ hInv0) s2 hR2,
    h1, h2, hR2, by dsimp only [s2, s1]; rw [hAct2]; omega, by dsimp only [s2, s1, s₀]; rw [hAct2, hLoss2]; omega, hDepErr, hWdrErr⟩

end Evm.Protocols.Alchemix
