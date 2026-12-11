/-
  Evm/Protocols/BancorV3/Global.lean — Formal Model & Verification of Bancor V3 (Solidity 0.8.13)
  Source (`/home/pgi/trading/audits/evm-next125/bancor-v3/contracts/`): `BancorNetwork.sol:563-681`,
  `PendingWithdrawals.sol:146,230-310`, `PoolCollection.sol:638-777,1003-1230,1523-1608`,
  `PoolCollectionWithdrawal.sol:82-131,161,234-266`. Composed via `compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.BancorV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def FEE_DENOM : Nat := 10000 -- bps scale (normalized from `PPM_RESOLUTION = 1000000`, `PoolCollectionWithdrawal.sol:4`)
@[inline] def mulDivF (x y d : Nat) : Nat := (x * y) / d         -- `MathEx.mulDivF` (`PoolCollection.sol:1209`)
@[inline] def mulDivC (x y d : Nat) : Nat := (x * y + d - 1) / d -- `MathEx.mulDivC` (`PoolCollection.sol:1229`)
def poolTokenAmountToUnderlying (ptAmt supply staked : Nat) : Nat := if supply == 0 then ptAmt else mulDivF ptAmt staked supply -- `:1195`
def underlyingToPoolToken (baseAmt supply staked : Nat) : Nat := if supply == 0 then baseAmt else mulDivC baseAmt supply staked -- `:1215`
/-- Verbatim `PoolCollectionWithdrawal.calculateWithdrawalAmounts` (`PoolCollectionWithdrawal.sol:105-128,161,245,265`):
    `b + c = vaultBal` (`PoolCollection.sol:1013`), `affordableDeficit = false` (`:161`), so IL deficit
    (`stakedBalance * (1 - n) > vaultBal`) haircuts withdrawing LPs pro-rata by `vaultBal / stakedBalance`. -/
def calcWithdrawalPayout (vaultBal stakedBalance withdrawalFeeBps underlyingAmt : Nat) : Nat :=
  let y := (underlyingAmt * (FEE_DENOM - withdrawalFeeBps)) / FEE_DENOM
  if (stakedBalance * (FEE_DENOM - withdrawalFeeBps)) / FEE_DENOM > vaultBal then mulDivF y vaultBal stakedBalance else y

/-! ### 1. Finite-Support Multi-Account Share Ledger -/
def sumShares (accs : List Address) (sh : Address → Nat) : Nat := match accs with | [] => 0 | a :: r => sh a + sumShares r sh
def updAdd (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x + v else m x
def updSub (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x - v else m x
def updSet (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
private theorem sumShares_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) : sumShares accs f = sumShares accs g := by
  induction accs with | nil => rfl | cons a r ih => simp only [sumShares]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem mem_le_sumShares (accs : List Address) (sh : Address → Nat) (k : Address) (hm : k ∈ accs) : sh k ≤ sumShares accs sh := by
  induction accs with | nil => cases hm | cons a r ih => simp only [sumShares]; cases hm with | head => omega | tail _ hr => have := ih hr; omega
private theorem updAdd_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updAdd m k v x = m x := by simp [updAdd, beq_false_of_ne h]
private theorem updSub_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updSub m k v x = m x := by simp [updSub, beq_false_of_ne h]
@[simp] private theorem updAdd_self (m : Address → Nat) (k : Address) (v : Nat) : updAdd m k v k = m k + v := by simp [updAdd]
@[simp] private theorem updSet_self (m : Address → Nat) (k : Address) (v : Nat) : updSet m k v k = v := by simp [updSet]
private theorem sumShares_updAdd_mem (accs : List Address) (sh : Address → Nat) (k : Address) (v : Nat) (hnd : accs.Nodup) (hm : k ∈ accs) :
    sumShares accs (updAdd sh k v) = sumShares accs sh + v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumShares]; cases hm with
    | head => have hc := sumShares_congr r (updAdd sh k v) sh (fun x hx => updAdd_ne (fun he : x = k => hnot (he ▸ hx))); simp [updAdd, hc]; omega
    | tail _ hr => rw [updAdd_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem sumShares_updSub_mem (accs : List Address) (sh : Address → Nat) (k : Address) (v : Nat) (hnd : accs.Nodup) (hm : k ∈ accs) (hle : v ≤ sh k) :
    sumShares accs (updSub sh k v) = sumShares accs sh - v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumShares]; cases hm with
    | head => have hc := sumShares_congr r (updSub sh k v) sh (fun x hx => updSub_ne (fun he : x = k => hnot (he ▸ hx))); simp [updSub, hc]; omega
    | tail _ hr => have hsum := mem_le_sumShares r sh k hr; rw [updSub_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega

/-! ### 2. Protocol State (`BancorV3World`) & Raw Subsystems (`stepStakeWithdraw` + `stepTradeDeficit`) -/
structure BancorV3World where
  vaultBal         : Nat            -- `pool.balanceOf(_masterVault)` (`PoolCollection.sol:694,1013`)
  stakedBalance    : Nat            -- `liquidity.stakedBalance` (`PoolCollection.sol:130,677,1077`)
  poolTokenSupply  : Nat            -- `poolToken.totalSupply()` (`PoolCollection.sol:648,1070`)
  lockDuration     : Nat            -- `_pendingWithdrawals._lockDuration` (`PendingWithdrawals.sol:146,231`)
  withdrawalFeeBps : Nat            -- `withdrawalFeePPM` in bps (`PoolCollectionWithdrawal.sol:105`)
  bntTradingLiq    : Nat            -- `liquidity.bntTradingLiquidity` (`PoolCollection.sol:130,1510`)
  baseTradingLiq   : Nat            -- `liquidity.baseTokenTradingLiquidity` (`PoolCollection.sol:130,1511`)
  tradingFeeBps    : Nat            -- `tradingFeePPM` in bps (`PoolCollection.sol:1534`)
  nowTs            : Nat            -- block timestamp (`PendingWithdrawals.sol:230,307`)
  locked           : Bool := false  -- `nonReentrant` (`BancorNetwork.sol:554,573,590,606,669`)
  paused           : Bool := false  -- `whenNotPaused` (`BancorNetwork.sol:553,572,589,606,669`)
  token            : TokenSpec      -- underlying base ERC-20 token
  userPoolTokens   : Address → Nat  -- LP `PoolToken.balanceOf` (`PoolCollection.sol:680`)
  pendingShares    : Address → Nat  -- pool tokens locked in `PendingWithdrawals` (`PendingWithdrawals.sol:305`)
  pendingUnlockAt  : Address → Nat  -- `request.createdAt + lockDuration` (`PendingWithdrawals.sol:231,307`)
  userTokenBal     : Address → Nat  -- multi-account external base-token balances
  trackedAccounts  : List Address   -- finite support of pool-token holders

inductive StakeWithdrawAction where
  | deposit (provider : Address) (baseTokenAmount : Nat)        -- `BancorNetwork.sol:563`, `PoolCollection.sol:638`
  | initWithdrawal (provider : Address) (poolTokenAmount : Nat) -- `BancorNetwork.sol:582`, `PendingWithdrawals.sol:290`
  | cancelWithdrawal (provider : Address)                       -- `BancorNetwork.sol:599`
  | withdraw (provider : Address)                               -- `BancorNetwork.sol:606`, `PoolCollection.sol:723`

def stepStakeWithdraw (s : BancorV3World) (act : StakeWithdrawAction) : RuntimeResult BancorV3World :=
  match act with
  | .deposit provider baseTokenAmount =>
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall") else if s.paused then .error (.Revert "Paused")
    else if baseTokenAmount == 0 then .error (.Revert "ZeroValue")
    else if s.poolTokenSupply == 0 && s.stakedBalance > 0 then .error (.Revert "InvalidStakedBalance")
    else if s.poolTokenSupply > 0 && s.stakedBalance == 0 then .error (.Revert "DivisionByZero")
    else let ptAmt := underlyingToPoolToken baseTokenAmount s.poolTokenSupply s.stakedBalance
      let accs := if provider ∈ s.trackedAccounts then s.trackedAccounts else provider :: s.trackedAccounts
      .ok { s with vaultBal := s.vaultBal + deliveredAmount s.token baseTokenAmount,
                   stakedBalance := s.stakedBalance + baseTokenAmount, poolTokenSupply := s.poolTokenSupply + ptAmt,
                   userPoolTokens := updAdd s.userPoolTokens provider ptAmt, trackedAccounts := accs }
  | .initWithdrawal provider poolTokenAmount =>
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall") else if s.paused then .error (.Revert "Paused")
    else if poolTokenAmount == 0 then .error (.Revert "ZeroValue")
    else if poolTokenAmount > s.userPoolTokens provider then .error (.Revert "InsufficientBalance")
    else .ok { s with userPoolTokens := updSub s.userPoolTokens provider poolTokenAmount,
                      pendingShares := updAdd s.pendingShares provider poolTokenAmount,
                      pendingUnlockAt := updSet s.pendingUnlockAt provider (s.nowTs + s.lockDuration) }
  | .cancelWithdrawal provider =>
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall") else if s.paused then .error (.Revert "Paused")
    else if s.pendingShares provider == 0 then .error (.Revert "NoPendingWithdrawal")
    else let ptAmt := s.pendingShares provider
      .ok { s with userPoolTokens := updAdd s.userPoolTokens provider ptAmt, pendingShares := updSub s.pendingShares provider ptAmt }
  | .withdraw provider =>
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall") else if s.paused then .error (.Revert "Paused")
    else let ptAmt := s.pendingShares provider
      if ptAmt == 0 then .error (.Revert "NoPendingWithdrawal")
      else if s.nowTs < s.pendingUnlockAt provider then .error (.Revert "WithdrawalNotAllowed") -- `PendingWithdrawals.sol:231`
      else if ptAmt > s.poolTokenSupply || s.stakedBalance == 0 then .error (.Revert "InvalidState")
      else let x := poolTokenAmountToUnderlying ptAmt s.poolTokenSupply s.stakedBalance
        let payout := calcWithdrawalPayout s.vaultBal s.stakedBalance s.withdrawalFeeBps x
        if payout > s.vaultBal then .error (.Revert "InsufficientVaultBalance")
        else let newSupply := s.poolTokenSupply - ptAmt
          .ok { s with vaultBal := s.vaultBal - payout, stakedBalance := mulDivF s.stakedBalance newSupply s.poolTokenSupply,
                       poolTokenSupply := newSupply, pendingShares := updSub s.pendingShares provider ptAmt,
                       userTokenBal := updAdd s.userTokenBal provider payout }

inductive TradeDeficitAction where
  | tradeBySourceAmount (trader : Address) (isSourceBNT : Bool) (sourceAmount minReturn : Nat)
  | advanceTime (dt : Nat) | setPaused (p : Bool)

def stepTradeDeficit (s : BancorV3World) (act : TradeDeficitAction) : RuntimeResult BancorV3World :=
  match act with
  | .tradeBySourceAmount trader isSourceBNT sourceAmount minReturn =>
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall") else if s.paused then .error (.Revert "Paused")
    else if sourceAmount == 0 then .error (.Revert "ZeroValue")
    else if s.bntTradingLiq == 0 || s.baseTradingLiq == 0 then .error (.Revert "InsufficientLiquidity") -- `:1529`
    else if isSourceBNT then
      let targetAmt := mulDivF s.baseTradingLiq sourceAmount (s.bntTradingLiq + sourceAmount) -- `:1533`
      let feeAmt := mulDivF targetAmt s.tradingFeeBps FEE_DENOM; let outAmt := targetAmt - feeAmt -- `:1534-1537`
      if outAmt < minReturn then .error (.Revert "InsufficientTargetAmount") -- `:1578`
      else if outAmt > s.vaultBal || outAmt > s.baseTradingLiq then .error (.Revert "InsufficientLiquidity")
      else .ok { s with bntTradingLiq := s.bntTradingLiq + sourceAmount, baseTradingLiq := s.baseTradingLiq - outAmt,
                        vaultBal := s.vaultBal - outAmt, stakedBalance := s.stakedBalance + feeAmt, -- `:1604` IL deficit!
                        userTokenBal := updAdd s.userTokenBal trader outAmt }
    else
      let targetAmt := mulDivF s.bntTradingLiq sourceAmount (s.baseTradingLiq + sourceAmount) -- `:1533`
      let outAmt := targetAmt - mulDivF targetAmt s.tradingFeeBps FEE_DENOM -- `:1534-1537`
      if outAmt < minReturn then .error (.Revert "InsufficientTargetAmount")
      else if outAmt > s.bntTradingLiq then .error (.Revert "InsufficientLiquidity")
      else .ok { s with baseTradingLiq := s.baseTradingLiq + sourceAmount, bntTradingLiq := s.bntTradingLiq - outAmt,
                        vaultBal := s.vaultBal + deliveredAmount s.token sourceAmount }
  | .advanceTime dt => .ok { s with nowTs := s.nowTs + dt }
  | .setPaused p => .ok { s with paused := p }

/-! ### 3. Wrapper-Free Composed System & Pool Token Share Conservation (`compose2_inductive_invariant`) -/
def GlobalInv (s : BancorV3World) : Prop :=
  s.locked = false ∧ s.withdrawalFeeBps ≤ FEE_DENOM ∧ s.tradingFeeBps ≤ FEE_DENOM ∧
  s.trackedAccounts.Nodup ∧ (∀ u, u ∉ s.trackedAccounts → s.userPoolTokens u = 0 ∧ s.pendingShares u = 0) ∧
  s.poolTokenSupply = sumShares s.trackedAccounts s.userPoolTokens + sumShares s.trackedAccounts s.pendingShares
def initBancorV3 (s : BancorV3World) : Prop :=
  s.locked = false ∧ s.withdrawalFeeBps ≤ FEE_DENOM ∧ s.tradingFeeBps ≤ FEE_DENOM ∧
  s.poolTokenSupply = 0 ∧ s.stakedBalance = 0 ∧ s.vaultBal = 0 ∧
  s.trackedAccounts = [] ∧ (∀ u, s.userPoolTokens u = 0 ∧ s.pendingShares u = 0)
abbrev bancorV3System := compose2 initBancorV3 stepStakeWithdraw stepTradeDeficit

theorem stepStakeWithdraw_preserves_inv (s : BancorV3World) (act : StakeWithdrawAction) (s' : BancorV3World)
    (hInv : GlobalInv s) (hStep : stepStakeWithdraw s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hL, hW, hT, hNd, hSup, hSum⟩; cases act with
  | deposit provider amt =>
    simp only [stepStakeWithdraw] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hs'; subst hs'; refine ⟨hL, hW, hT, ?_, ?_, ?_⟩
    · dsimp only; split; exact hNd; exact List.nodup_cons.mpr ⟨‹_›, hNd⟩
    · intro x hx; dsimp only at hx ⊢; split at hx
      · exact ⟨by rw [updAdd_ne (fun he : x = provider => hx (he ▸ ‹provider ∈ s.trackedAccounts›))]; exact (hSup x hx).1, (hSup x hx).2⟩
      · have hx' : x ∉ s.trackedAccounts := fun hm => hx (List.Mem.tail _ hm)
        exact ⟨by rw [updAdd_ne (fun he : x = provider => hx (he ▸ List.Mem.head _))]; exact (hSup x hx').1, (hSup x hx').2⟩
    · dsimp only; split
      · rw [sumShares_updAdd_mem _ _ _ _ hNd ‹_›, hSum]; omega
      · let ptAmt := underlyingToPoolToken amt s.poolTokenSupply s.stakedBalance
        have hc := sumShares_congr s.trackedAccounts (updAdd s.userPoolTokens provider ptAmt) s.userPoolTokens
          (fun x hx => updAdd_ne (fun he : x = provider => ‹provider ∉ s.trackedAccounts› (he ▸ hx)))
        change s.poolTokenSupply + ptAmt = sumShares (provider :: s.trackedAccounts) (updAdd s.userPoolTokens provider ptAmt) + sumShares (provider :: s.trackedAccounts) s.pendingShares
        simp only [sumShares, updAdd, beq_self_eq_true, ↓reduceIte, (hSup provider ‹_›).1, (hSup provider ‹_›).2, hc]; omega
  | initWithdrawal provider ptAmt =>
    simp only [stepStakeWithdraw] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hs'; subst hs'
    have hmem : provider ∈ s.trackedAccounts := by by_cases hm : provider ∈ s.trackedAccounts; exact hm; have := (hSup provider hm).1; simp_all
    refine ⟨hL, hW, hT, hNd, fun x hx => ?_, ?_⟩
    · dsimp only at hx ⊢; have hne : x ≠ provider := fun he => hx (he ▸ hmem)
      exact ⟨by rw [updSub_ne hne]; exact (hSup x hx).1, by rw [updAdd_ne hne]; exact (hSup x hx).2⟩
    · dsimp only; have hU := sumShares_updSub_mem s.trackedAccounts s.userPoolTokens provider ptAmt hNd hmem (by omega)
      have hP := sumShares_updAdd_mem s.trackedAccounts s.pendingShares provider ptAmt hNd hmem
      have hge := mem_le_sumShares s.trackedAccounts s.userPoolTokens provider hmem; rw [hU, hP, hSum]; omega
  | cancelWithdrawal provider =>
    simp only [stepStakeWithdraw] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hs'; subst hs'
    have hmem : provider ∈ s.trackedAccounts := by by_cases hm : provider ∈ s.trackedAccounts; exact hm; have := (hSup provider hm).2; simp_all
    refine ⟨hL, hW, hT, hNd, fun x hx => ?_, ?_⟩
    · dsimp only at hx ⊢; have hne : x ≠ provider := fun he => hx (he ▸ hmem)
      exact ⟨by rw [updAdd_ne hne]; exact (hSup x hx).1, by rw [updSub_ne hne]; exact (hSup x hx).2⟩
    · dsimp only; have hU := sumShares_updAdd_mem s.trackedAccounts s.userPoolTokens provider (s.pendingShares provider) hNd hmem
      have hP := sumShares_updSub_mem s.trackedAccounts s.pendingShares provider (s.pendingShares provider) hNd hmem (Nat.le_refl _)
      have hge := mem_le_sumShares s.trackedAccounts s.pendingShares provider hmem; rw [hU, hP, hSum]; omega
  | withdraw provider =>
    simp only [stepStakeWithdraw] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hs'; subst hs'
    have hmem : provider ∈ s.trackedAccounts := by by_cases hm : provider ∈ s.trackedAccounts; exact hm; have := (hSup provider hm).2; simp_all
    refine ⟨hL, hW, hT, hNd, fun x hx => ?_, ?_⟩
    · dsimp only at hx ⊢; have hne : x ≠ provider := fun he => hx (he ▸ hmem)
      exact ⟨(hSup x hx).1, by rw [updSub_ne hne]; exact (hSup x hx).2⟩
    · dsimp only; have hP := sumShares_updSub_mem s.trackedAccounts s.pendingShares provider (s.pendingShares provider) hNd hmem (Nat.le_refl _)
      have hge := mem_le_sumShares s.trackedAccounts s.pendingShares provider hmem; rw [hP, hSum]; omega

theorem stepTradeDeficit_preserves_inv (s : BancorV3World) (act : TradeDeficitAction) (s' : BancorV3World)
    (hInv : GlobalInv s) (hStep : stepTradeDeficit s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hL, hW, hT, hNd, hSup, hSum⟩; cases act with
  | tradeBySourceAmount trader isSourceBNT amt minRet =>
    cases isSourceBNT <;> (simp only [stepTradeDeficit, Bool.false_eq_true, ↓reduceIte] at hStep; repeat (split at hStep; · contradiction))
    all_goals (injection hStep with hs'; subst hs'; exact ⟨hL, hW, hT, hNd, hSup, hSum⟩)
  | advanceTime dt => simp only [stepTradeDeficit] at hStep; injection hStep with hs'; subst hs'; exact ⟨hL, hW, hT, hNd, hSup, hSum⟩
  | setPaused p => simp only [stepTradeDeficit] at hStep; injection hStep with hs'; subst hs'; exact ⟨hL, hW, hT, hNd, hSup, hSum⟩

/-- **(a) Pool Token Share Conservation (Wrapper-Free Composition via `compose2_inductive_invariant`)**. -/
theorem bancorv3_share_conservation_inductive : ∀ s, Reachable bancorV3System s → GlobalInv s :=
  compose2_inductive_invariant initBancorV3 GlobalInv stepStakeWithdraw stepTradeDeficit
    (fun s ⟨hL, hW, hT, hSup0, _, _, hTr, hZ⟩ => ⟨hL, hW, hT, hTr ▸ List.nodup_nil, fun u _ => hZ u, by rw [hTr, hSup0]; rfl⟩)
    stepStakeWithdraw_preserves_inv stepTradeDeficit_preserves_inv

/-! ### 4. Machine-Checked Real Seam / Counterexample Theorem (IL Deficit Pro-Rata Exit Haircut) -/
private def s0D : BancorV3World :=
  { vaultBal := 0, stakedBalance := 0, poolTokenSupply := 0, lockDuration := 604800, withdrawalFeeBps := 25,
    bntTradingLiq := 10000, baseTradingLiq := 10000, tradingFeeBps := 100, nowTs := 1000, locked := false,
    paused := false, token := specWeth, userPoolTokens := fun _ => 0, pendingShares := fun _ => 0,
    pendingUnlockAt := fun _ => 0, userTokenBal := fun _ => 0, trackedAccounts := [] }
private def s1D : BancorV3World := { s0D with vaultBal := 10000, stakedBalance := 10000, poolTokenSupply := 10000, userPoolTokens := updAdd s0D.userPoolTokens (addr 1) 10000, trackedAccounts := [addr 1] }
private def s2D : BancorV3World := { s1D with vaultBal := 5050, stakedBalance := 10050, bntTradingLiq := 20000, baseTradingLiq := 5050, userTokenBal := updAdd s1D.userTokenBal (addr 2) 4950 }
private def s3D : BancorV3World := { s2D with userPoolTokens := updSub s2D.userPoolTokens (addr 1) 10000, pendingShares := updAdd s2D.pendingShares (addr 1) 10000, pendingUnlockAt := updSet s2D.pendingUnlockAt (addr 1) 605800 }
private def s4D : BancorV3World := { s3D with nowTs := 605800 }
private def s5D : BancorV3World := { s4D with vaultBal := 14, stakedBalance := 0, poolTokenSupply := 0, pendingShares := updSub s4D.pendingShares (addr 1) 10000, userTokenBal := updAdd s4D.userTokenBal (addr 1) 5036 }

/-- **(b) Machine-Checked IL Deficit Haircut Seam (`PoolCollectionWithdrawal.sol:107,161,245`)**:
    LP deposits `10000` WETH; BNT→WETH trade drains `4950` WETH from `vaultBal` (`5050`) while adding
    `50` WETH fee to `stakedBalance` (`10050`), causing IL deficit (`vaultBal < stakedBalance`). After
    `lockDuration` (`604800s`), LP withdraws `10000` pool tokens: after-fee entitlement `y = 10024` is
    haircut pro-rata by `vaultBal / stakedBalance` to `5036 < 10000` (~49.6% principal loss). -/
theorem counterexample_bancorv3_deficit_haircut_seam :
    ∃ s0 s1 s2 s3 s4 s5 : BancorV3World,
      initBancorV3 s0 ∧ stepStakeWithdraw s0 (.deposit (addr 1) 10000) = .ok s1 ∧
      stepTradeDeficit s1 (.tradeBySourceAmount (addr 2) true 10000 0) = .ok s2 ∧ s2.vaultBal < s2.stakedBalance ∧
      stepStakeWithdraw s2 (.initWithdrawal (addr 1) 10000) = .ok s3 ∧ stepTradeDeficit s3 (.advanceTime 604800) = .ok s4 ∧
      stepStakeWithdraw s4 (.withdraw (addr 1)) = .ok s5 ∧
      s5.userTokenBal (addr 1) = (10024 * s2.vaultBal) / s2.stakedBalance ∧ s5.userTokenBal (addr 1) < 10000 := by
  have h1 : stepStakeWithdraw s0D (.deposit (addr 1) 10000) = .ok s1D := by simp [stepStakeWithdraw, s0D, s1D, underlyingToPoolToken, deliveredAmount, specWeth]
  have h2 : stepTradeDeficit s1D (.tradeBySourceAmount (addr 2) true 10000 0) = .ok s2D := by simp [stepTradeDeficit, s1D, s2D, s0D, mulDivF, FEE_DENOM]
  have h3 : stepStakeWithdraw s2D (.initWithdrawal (addr 1) 10000) = .ok s3D := by simp [stepStakeWithdraw, s3D, s2D, s1D, s0D]
  have h4 : stepTradeDeficit s3D (.advanceTime 604800) = .ok s4D := by simp [stepTradeDeficit, s4D, s3D, s2D, s1D, s0D]
  have h5 : stepStakeWithdraw s4D (.withdraw (addr 1)) = .ok s5D := by
    simp [stepStakeWithdraw, s5D, s4D, s3D, s2D, s1D, s0D, poolTokenAmountToUnderlying, calcWithdrawalPayout, mulDivF, FEE_DENOM]
  have hne12 : addr 1 ≠ addr 2 := fun h => by have := congrArg BitVec.toNat h; simp [addr] at this
  have hb5 : s5D.userTokenBal (addr 1) = 5036 := by simp [s5D, s4D, s3D, s2D, s1D, s0D, updAdd_ne hne12]
  refine ⟨s0D, s1D, s2D, s3D, s4D, s5D,
    ⟨rfl, by dsimp [s0D, FEE_DENOM]; omega, by dsimp [s0D, FEE_DENOM]; omega, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩,
    h1, h2, by dsimp [s2D]; omega, h3, h4, h5, by rw [hb5]; rfl, by rw [hb5]; omega⟩

end Evm.Protocols.BancorV3
