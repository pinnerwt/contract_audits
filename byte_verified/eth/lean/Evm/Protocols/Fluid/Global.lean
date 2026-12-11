/-
  Evm/Protocols/Fluid/Global.lean — Formal Model & Verification of Fluid Lending & Liquidity Layer
  Verbatim Solidity (`audits/evm-next20/fluid/contracts/`):
    - `liquidity/common/helpers.sol:24-37` (`StatusGuard.checkStatus` reentrancy + pause guard)
    - `liquidity/userModule/main.sol:95-330, 335-420, 680-1310` (`operate`, `balanceBefore/After` L823-833,
      `UserModule__WithdrawalLimitReached` L177-182, `UserModule__BorrowLimitReached` L386-389, utilization L1099-1118)
    - `libraries/liquidityCalcs.sol:252-355` (`calcWithdrawalLimitBeforeOperate` / `calcWithdrawalLimitAfterOperate`)
    - `protocols/vault/vaultT1/coreModule/main.sol:611-1308` (`liquidate`, L1281-1290) & `fToken/main.sol:101-124`
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.Fluid
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def FOUR_DECIMALS : Nat := 10000             -- `liquidityCalcs.sol:285`, `userModule/main.sol:1112`
def EXCHANGE_PRICES_PRECISION : Nat := 10^12 -- `1e12` exchange-price precision
/-! ### 1. Finite-Support Multi-Account Supply & Borrow Ledgers -/
def sumMap (accs : List Address) (m : Address → Nat) : Nat := match accs with | [] => 0 | a :: r => m a + sumMap r m
def updAdd (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x + v else m x
def updSub (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x - v else m x
def trackAccount (accs : List Address) (u : Address) : List Address := if u ∈ accs then accs else u :: accs
private theorem sumMap_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) : sumMap accs f = sumMap accs g := by
  induction accs with | nil => rfl | cons a r ih => simp only [sumMap]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem mem_le_sumMap (accs : List Address) (m : Address → Nat) (k : Address) (hm : k ∈ accs) : m k ≤ sumMap accs m := by
  induction accs with | nil => cases hm | cons a r ih => simp only [sumMap]; cases hm with | head => omega | tail _ hr => have := ih hr; omega
private theorem updAdd_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updAdd m k v x = m x := by simp [updAdd, beq_false_of_ne h]
private theorem updSub_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updSub m k v x = m x := by simp [updSub, beq_false_of_ne h]
private theorem sumMap_updAdd_mem (accs : List Address) (m : Address → Nat) (k : Address) (v : Nat) (hnd : accs.Nodup) (hm : k ∈ accs) :
    sumMap accs (updAdd m k v) = sumMap accs m + v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumMap]
    cases hm with
    | head => have hc := sumMap_congr r (updAdd m k v) m (fun x hx => updAdd_ne (fun he : x = k => hnot (he ▸ hx))); simp [updAdd, hc]; omega
    | tail _ hr => rw [updAdd_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem sumMap_updSub_mem (accs : List Address) (m : Address → Nat) (k : Address) (v : Nat) (hnd : accs.Nodup) (hm : k ∈ accs) (hle : v ≤ m k) :
    sumMap accs (updSub m k v) = sumMap accs m - v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumMap]
    cases hm with
    | head => have hc := sumMap_congr r (updSub m k v) m (fun x hx => updSub_ne (fun he : x = k => hnot (he ▸ hx))); simp [updSub, hc]; omega
    | tail _ hr => have hsum := mem_le_sumMap r m k hr; rw [updSub_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem trackAccount_nodup {accs : List Address} {u : Address} (hnd : accs.Nodup) : (trackAccount accs u).Nodup := by
  unfold trackAccount; split; exact hnd; exact List.nodup_cons.mpr ⟨‹_›, hnd⟩
private theorem sumMap_track_unchanged (accs : List Address) (m : Address → Nat) (u : Address) (h0 : u ∉ accs → m u = 0) :
    sumMap (trackAccount accs u) m = sumMap accs m := by unfold trackAccount; split; rfl; simp [sumMap, h0 ‹_›]
private theorem sumMap_track_updAdd (accs : List Address) (m : Address → Nat) (u : Address) (v : Nat) (hnd : accs.Nodup) (h0 : u ∉ accs → m u = 0) :
    sumMap (trackAccount accs u) (updAdd m u v) = sumMap accs m + v := by
  unfold trackAccount; split
  · exact sumMap_updAdd_mem accs m u v hnd ‹_›
  · have hc := sumMap_congr accs (updAdd m u v) m (fun x hx => updAdd_ne (fun he : x = u => ‹u ∉ accs› (he ▸ hx)))
    simp [sumMap, updAdd, h0 ‹_›, hc]; omega
private theorem sumMap_updSub_any (accs : List Address) (m : Address → Nat) (u : Address) (v : Nat) (hnd : accs.Nodup) (h0 : u ∉ accs → m u = 0) (hle : v ≤ m u) :
    sumMap accs (updSub m u v) = sumMap accs m - v := by
  by_cases hm : u ∈ accs
  · exact sumMap_updSub_mem accs m u v hnd hm hle
  · have hv0 : v = 0 := by have := h0 hm; omega
    subst hv0; have heq : updSub m u 0 = m := by funext x; simp [updSub]
    rw [heq]; omega
private theorem le_sum_of_le_entry (accs : List Address) (m : Address → Nat) (u : Address) (v : Nat)
    (h0 : u ∉ accs → m u = 0) (hle : v ≤ m u) : v ≤ sumMap accs m := by
  by_cases hm : u ∈ accs
  · have := mem_le_sumMap accs m u hm; omega
  · have := h0 hm; omega
/-! ### 2. Protocol State (`FluidWorld`) & Raw Subsystems (`stepOperate` + `stepLiquidate`) -/
structure FluidWorld where
  actualBal               : Nat            -- `IERC20(token).balanceOf(Liquidity)` (`userModule/main.sol:823,827`)
  totalSupply             : Nat            -- Total Liquidity supply (`userModule/main.sol:1050`)
  totalBorrow             : Nat            -- Total Liquidity borrow (`userModule/main.sol:1080`)
  supplyExchangePrice     : Nat            -- Supply exchange price in `1e12` (`userModule/main.sol:846`)
  borrowExchangePrice     : Nat            -- Borrow exchange price in `1e12` (`userModule/main.sol:846`)
  withdrawalLimit         : Nat            -- Min remaining supply floor (`liquidityCalcs.sol:252-355`, `main.sol:177`)
  borrowLimit             : Nat            -- Max borrow ceiling (`liquidityCalcs.sol:364`, `main.sol:386`)
  expandPercentBps        : Nat            -- Withdrawal expand % in bps (`≤ 10000`, `liquidityCalcs.sol:284,341`)
  token                   : TokenSpec      -- Underlying ERC-20 token
  liquidityCallbackActive : Bool           -- `_reentrancyStatus == REENTRANCY_ENTERED` (`helpers.sol:24-37`)
  userSupply              : Address → Nat  -- Multi-account supply ledger
  userBorrow              : Address → Nat  -- Multi-account borrow ledger
  trackedAccounts         : List Address   -- Finite support of `userSupply` and `userBorrow`
/-- `calcWithdrawalLimitAfterOperate` (`liquidityCalcs.sol:346-354`): min remaining supply floor. -/
@[inline] def calcWithdrawLimitAfter (newSupply prevLimit expandPctBps : Nat) : Nat :=
  let minLimit := newSupply - (newSupply * expandPctBps) / FOUR_DECIMALS
  if minLimit > prevLimit then minLimit else prevLimit
inductive OperateAction where
  | supply (user : Address) (amt : Nat) | withdraw (user : Address) (amt : Nat)
  | borrow (user : Address) (amt : Nat) | payback (user : Address) (amt : Nat)
  | accrueInterest (supplyDelta borrowDelta : Nat)
inductive LiquidateAction where
  | liquidate (borrower : Address) (debtRepaid colSeized : Nat)
  | expandLimits (newWithdrawLimit newBorrowLimit : Nat)
/-- Subsystem A: Fluid Liquidity `operate()` (`liquidity/userModule/main.sol:680-1310`). -/
def stepOperate (s : FluidWorld) (act : OperateAction) : RuntimeResult FluidWorld :=
  if s.liquidityCallbackActive then .error (.Revert "LiquidityHelpers__Reentrancy") -- helpers.sol:26-27
  else match act with
  | .supply user amt =>
    let del := deliveredAmount s.token amt -- balanceBefore/After callback (`main.sol:823-833`)
    if del < amt then .error (.Revert "UserModule__TransferAmountOutOfBounds")      -- L829-833
    else let newSup := s.totalSupply + amt; .ok { s with
      actualBal := s.actualBal + del, totalSupply := newSup,
      withdrawalLimit := calcWithdrawLimitAfter newSup s.withdrawalLimit s.expandPercentBps,
      userSupply := updAdd s.userSupply user amt, trackedAccounts := trackAccount s.trackedAccounts user }
  | .withdraw user amt =>
    if amt > s.userSupply user then .error .InsufficientBalance                     -- L161
    else if s.totalSupply - amt < s.withdrawalLimit then .error (.Revert "FluidLiquidityWithdrawLimit") -- L177-182
    else if amt > s.actualBal then .error .InsufficientBalance                      -- L1284
    else .ok { s with actualBal := s.actualBal - amt, totalSupply := s.totalSupply - amt, userSupply := updSub s.userSupply user amt }
  | .borrow user amt =>
    if s.totalBorrow + amt > s.borrowLimit then .error (.Revert "UserModule__BorrowLimitReached") -- L386-389
    else if s.totalBorrow + amt > s.totalSupply then .error (.Revert "UserModule__MaxUtilizationReached") -- L1114-1116
    else if amt > s.actualBal then .error .InsufficientBalance                      -- L1290
    else .ok { s with actualBal := s.actualBal - amt, totalBorrow := s.totalBorrow + amt,
                      userBorrow := updAdd s.userBorrow user amt, trackedAccounts := trackAccount s.trackedAccounts user }
  | .payback user amt =>
    if amt > s.userBorrow user then .error .InsufficientBalance                     -- L372
    else let del := deliveredAmount s.token amt
      if del < amt then .error (.Revert "UserModule__TransferAmountOutOfBounds")    -- L829-833
      else .ok { s with actualBal := s.actualBal + del, totalBorrow := s.totalBorrow - amt, userBorrow := updSub s.userBorrow user amt }
  | .accrueInterest supplyDelta borrowDelta =>
    if borrowDelta < supplyDelta then .error (.Revert "InvalidInterestSpread")
    else .ok { s with supplyExchangePrice := s.supplyExchangePrice + supplyDelta, borrowExchangePrice := s.borrowExchangePrice + borrowDelta }
/-- Subsystem B: FluidVaultT1 `liquidate()` (`vaultT1/coreModule/main.sol:1281-1290`) & Limit Expansion. -/
def stepLiquidate (s : FluidWorld) (act : LiquidateAction) : RuntimeResult FluidWorld :=
  if s.liquidityCallbackActive then .error (.Revert "LiquidityHelpers__Reentrancy")
  else match act with
  | .liquidate borrower debtRepaid colSeized =>
    if debtRepaid > s.userBorrow borrower then .error .InsufficientBalance
    else if colSeized > s.userSupply borrower then .error .InsufficientBalance
    else let del := deliveredAmount s.token debtRepaid
      if del < debtRepaid then .error (.Revert "UserModule__TransferAmountOutOfBounds")
      else if s.totalSupply - colSeized < s.withdrawalLimit then .error (.Revert "FluidLiquidityWithdrawLimit")
      else if colSeized > s.actualBal + del then .error .InsufficientBalance
      else .ok { s with actualBal := s.actualBal + del - colSeized, totalBorrow := s.totalBorrow - debtRepaid,
                        totalSupply := s.totalSupply - colSeized, userBorrow := updSub s.userBorrow borrower debtRepaid,
                        userSupply := updSub s.userSupply borrower colSeized }
  | .expandLimits newWithdrawLimit newBorrowLimit =>
    if newWithdrawLimit > s.withdrawalLimit then .error (.Revert "InvalidWithdrawExpansion")
    else if newBorrowLimit < s.borrowLimit then .error (.Revert "InvalidBorrowExpansion")
    else .ok { s with withdrawalLimit := newWithdrawLimit, borrowLimit := newBorrowLimit }
/-! ### 3. Liquidity Layer Solvency Invariant & Wrapper-Free `compose2` Proof -/
def FluidInv (s : FluidWorld) : Prop :=
  isSafeErc20 s.token ∧ s.liquidityCallbackActive = false ∧ s.expandPercentBps ≤ FOUR_DECIMALS ∧
  s.supplyExchangePrice ≥ EXCHANGE_PRICES_PRECISION ∧ s.borrowExchangePrice ≥ EXCHANGE_PRICES_PRECISION ∧
  s.actualBal + s.totalBorrow ≥ s.totalSupply ∧ s.trackedAccounts.Nodup ∧
  (∀ u, u ∉ s.trackedAccounts → s.userSupply u = 0 ∧ s.userBorrow u = 0) ∧
  s.totalSupply = sumMap s.trackedAccounts s.userSupply ∧ s.totalBorrow = sumMap s.trackedAccounts s.userBorrow
def initFluid (s : FluidWorld) : Prop :=
  isSafeErc20 s.token ∧ s.liquidityCallbackActive = false ∧ s.expandPercentBps ≤ FOUR_DECIMALS ∧
  s.supplyExchangePrice = EXCHANGE_PRICES_PRECISION ∧ s.borrowExchangePrice = EXCHANGE_PRICES_PRECISION ∧
  s.actualBal = 0 ∧ s.totalSupply = 0 ∧ s.totalBorrow = 0 ∧ s.withdrawalLimit = 0 ∧
  s.trackedAccounts = [] ∧ (∀ u, s.userSupply u = 0 ∧ s.userBorrow u = 0)
def fluidSystem : EvmSystem FluidWorld (Action2 OperateAction LiquidateAction) :=
  compose2 initFluid stepOperate stepLiquidate
theorem stepOperate_preserves (s : FluidWorld) (a : OperateAction) (s' : FluidWorld)
    (hInv : FluidInv s) (hStep : stepOperate s a = .ok s') : FluidInv s' := by
  rcases hInv with ⟨hTok, hCb, hExp, hSP, hBP, hSolv, hNd, hSup, hSumS, hSumB⟩
  have hDel : ∀ n, deliveredAmount s.token n = n := fun n => safeErc20_exact_delivery s.token n hTok
  cases a with
  | supply user amt =>
    simp only [stepOperate, hCb, Bool.false_eq_true, ↓reduceIte, hDel] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    refine ⟨hTok, rfl, hExp, hSP, hBP, by dsimp only; omega, trackAccount_nodup hNd, ?_, ?_, ?_⟩
    · intro x hx; dsimp only [trackAccount] at hx ⊢; split at hx
      · exact ⟨by rw [updAdd_ne (fun he : x = user => hx (he ▸ ‹user ∈ s.trackedAccounts›))]; exact (hSup x hx).1, (hSup x hx).2⟩
      · exact ⟨by rw [updAdd_ne (fun he : x = user => hx (he ▸ List.Mem.head _))]; exact (hSup x (fun hm => hx (List.Mem.tail _ hm))).1,
               (hSup x (fun hm => hx (List.Mem.tail _ hm))).2⟩
    · dsimp only; rw [sumMap_track_updAdd _ _ _ _ hNd (fun hn => (hSup user hn).1), hSumS]
    · dsimp only; rw [sumMap_track_unchanged _ _ _ (fun hn => (hSup user hn).2), hSumB]
  | withdraw user amt =>
    simp only [stepOperate, hCb, Bool.false_eq_true, ↓reduceIte] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    have hle : amt ≤ s.userSupply user := by omega
    have hleTot : amt ≤ s.totalSupply := hSumS ▸ le_sum_of_le_entry _ _ user amt (fun hn => (hSup user hn).1) hle
    refine ⟨hTok, rfl, hExp, hSP, hBP, by dsimp only; omega, hNd, ?_, ?_, hSumB⟩
    · intro x hx; exact ⟨by dsimp [updSub]; split <;> simp [(hSup x hx).1], (hSup x hx).2⟩
    · dsimp only; rw [sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup user hn).1) hle, hSumS]
  | borrow user amt =>
    simp only [stepOperate, hCb, Bool.false_eq_true, ↓reduceIte] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hTok, rfl, hExp, hSP, hBP, by dsimp only; omega, trackAccount_nodup hNd, ?_, ?_, ?_⟩
    · intro x hx; dsimp only [trackAccount] at hx ⊢; split at hx
      · exact ⟨(hSup x hx).1, by rw [updAdd_ne (fun he : x = user => hx (he ▸ ‹user ∈ s.trackedAccounts›))]; exact (hSup x hx).2⟩
      · exact ⟨(hSup x (fun hm => hx (List.Mem.tail _ hm))).1,
               by rw [updAdd_ne (fun he : x = user => hx (he ▸ List.Mem.head _))]; exact (hSup x (fun hm => hx (List.Mem.tail _ hm))).2⟩
    · dsimp only; rw [sumMap_track_unchanged _ _ _ (fun hn => (hSup user hn).1), hSumS]
    · dsimp only; rw [sumMap_track_updAdd _ _ _ _ hNd (fun hn => (hSup user hn).2), hSumB]
  | payback user amt =>
    simp only [stepOperate, hCb, Bool.false_eq_true, ↓reduceIte, hDel] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    have hle : amt ≤ s.userBorrow user := by omega
    have hleTot : amt ≤ s.totalBorrow := hSumB ▸ le_sum_of_le_entry _ _ user amt (fun hn => (hSup user hn).2) hle
    refine ⟨hTok, rfl, hExp, hSP, hBP, by dsimp only; omega, hNd, ?_, hSumS, ?_⟩
    · intro x hx; exact ⟨(hSup x hx).1, by dsimp [updSub]; split <;> simp [(hSup x hx).2]⟩
    · dsimp only; rw [sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup user hn).2) hle, hSumB]
  | accrueInterest sd bd =>
    simp only [stepOperate, hCb, Bool.false_eq_true, ↓reduceIte] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    exact ⟨hTok, rfl, hExp, by dsimp only; omega, by dsimp only; omega, hSolv, hNd, hSup, hSumS, hSumB⟩
theorem stepLiquidate_preserves (s : FluidWorld) (a : LiquidateAction) (s' : FluidWorld)
    (hInv : FluidInv s) (hStep : stepLiquidate s a = .ok s') : FluidInv s' := by
  rcases hInv with ⟨hTok, hCb, hExp, hSP, hBP, hSolv, hNd, hSup, hSumS, hSumB⟩
  have hDel : ∀ n, deliveredAmount s.token n = n := fun n => safeErc20_exact_delivery s.token n hTok
  cases a with
  | liquidate borrower debtRepaid colSeized =>
    simp only [stepLiquidate, hCb, Bool.false_eq_true, ↓reduceIte, hDel] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    have hleB : debtRepaid ≤ s.userBorrow borrower := by omega
    have hleS : colSeized ≤ s.userSupply borrower := by omega
    have hleTotB : debtRepaid ≤ s.totalBorrow := hSumB ▸ le_sum_of_le_entry _ _ borrower debtRepaid (fun hn => (hSup borrower hn).2) hleB
    have hleTotS : colSeized ≤ s.totalSupply := hSumS ▸ le_sum_of_le_entry _ _ borrower colSeized (fun hn => (hSup borrower hn).1) hleS
    refine ⟨hTok, rfl, hExp, hSP, hBP, by dsimp only; omega, hNd, ?_, ?_, ?_⟩
    · intro x hx; exact ⟨by dsimp [updSub]; split <;> simp [(hSup x hx).1], by dsimp [updSub]; split <;> simp [(hSup x hx).2]⟩
    · dsimp only; rw [sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup borrower hn).1) hleS, hSumS]
    · dsimp only; rw [sumMap_updSub_any _ _ _ _ hNd (fun hn => (hSup borrower hn).2) hleB, hSumB]
  | expandLimits _ _ =>
    simp only [stepLiquidate, hCb, Bool.false_eq_true, ↓reduceIte] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq; exact ⟨hTok, rfl, hExp, hSP, hBP, hSolv, hNd, hSup, hSumS, hSumB⟩
/-- **Theorem (Fluid Liquidity Layer Solvency — Wrapper-Free `compose2`)**:
    Under `isSafeErc20`, `actualBal + totalBorrow ≥ totalSupply` holds for every reachable state. -/
theorem fluid_solvency_inductive : ∀ s, Reachable fluidSystem s → FluidInv s :=
  compose2_inductive_invariant initFluid FluidInv stepOperate stepLiquidate
    (fun s ⟨hTok, hCb, hExp, hSP, hBP, hBal, hTS, hTB, _, hTr, hU⟩ =>
      ⟨hTok, hCb, hExp, by omega, by omega, by omega, hTr ▸ List.nodup_nil,
       fun u _ => hU u, by rw [hTr, hTS]; rfl, by rw [hTr, hTB]; rfl⟩)
    stepOperate_preserves stepLiquidate_preserves
/-- **Corollary (Solvency Inequality)**: `actualBal + totalBorrow ≥ totalSupply` on all reachable states. -/
theorem fluid_solvency_bound (s : FluidWorld) (hR : Reachable fluidSystem s) :
    s.actualBal + s.totalBorrow ≥ s.totalSupply := (fluid_solvency_inductive s hR).2.2.2.2.2.1
/-! ### 4. Machine-Checked Real Seam (Law III: Automated Withdrawal-Limit Liveness Trade-Off) -/
private def baseFluidInit : FluidWorld :=
  { actualBal := 0, totalSupply := 0, totalBorrow := 0,
    supplyExchangePrice := EXCHANGE_PRICES_PRECISION, borrowExchangePrice := EXCHANGE_PRICES_PRECISION,
    withdrawalLimit := 0, borrowLimit := 10000, expandPercentBps := 1000, -- 10% expand limit
    token := specWeth, liquidityCallbackActive := false,
    userSupply := fun _ => 0, userBorrow := fun _ => 0, trackedAccounts := [] }
private theorem baseFluidInit_valid : initFluid baseFluidInit :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- **Counterexample Seam (Law III — Automated Withdrawal-Limit Rate-Limiter Blocks Exit)**:
    Even at 0% utilization (`actualBal = 1000`, `totalBorrow = 0`), after Alice deposits `1000`
    with `expandPercentBps = 1000` (10%), `calcWithdrawalLimitAfterOperate` (`liquidityCalcs.sol:346-354`)
    sets `withdrawalLimit = 900`, so withdrawing `200` reverts `FluidLiquidityWithdrawLimit`
    (`userModule/main.sol:177-182`), trading short-term `VaultLiveness` for anti-drain circuit-breaking. -/
theorem counterexample_fluid_withdrawal_limit_blocks_exit :
    ∃ s alice, Reachable fluidSystem s ∧
      s.actualBal = 1000 ∧ s.totalBorrow = 0 ∧ s.userSupply alice = 1000 ∧ s.withdrawalLimit = 900 ∧
      stepOperate s (.withdraw alice 200) = .error (.Revert "FluidLiquidityWithdrawLimit") := by
  let alice := addr 1
  let s1 : FluidWorld :=
    { baseFluidInit with
      actualBal := 1000, totalSupply := 1000, withdrawalLimit := 900,
      userSupply := updAdd baseFluidInit.userSupply alice 1000, trackedAccounts := [alice] }
  have hS1 : fluidSystem.step baseFluidInit (.a (.supply alice 1000)) = .ok s1 := by
    simp [fluidSystem, compose2, stepOperate, calcWithdrawLimitAfter, trackAccount,
          deliveredAmount, specWeth, FOUR_DECIMALS, baseFluidInit, s1]
  refine ⟨s1, alice, .step (.init baseFluidInit_valid) hS1, rfl, rfl, ?_, rfl, ?_⟩
  · simp [s1, updAdd, baseFluidInit]
  · simp [stepOperate, s1, updAdd, baseFluidInit]
end Evm.Protocols.Fluid
