/-
  Evm/Protocols/VelodromeV2/Global.lean — Formal Model & Verification of Velodrome V2 (`Pool.sol`)
  Verbatim Lean 4 translation of `Pool.sol` (`MINIMUM_LIQUIDITY = 10^3`, `MINIMUM_K = 10^10`,
  `swap`, `mint`, `burn`, `claimFees`, `_update0`/`_update1` `index0`/`index1` fee segregation to
  `PoolFees`, `_k` Solidly stable `x^3y+y^3x` vs volatile `x*y`, `skim`, `sync`, `ReentrancyGuardTransient`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.VelodromeV2
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def MINIMUM_LIQUIDITY : Nat := 1000         -- `Pool.sol:28` (`10 ** 3`)
def MINIMUM_K         : Nat := 10000000000  -- `Pool.sol:29` (`10 ** 10`)
def WAD               : Nat := 1000000000000000000 -- `1e18` (`Pool.sol:157,190,475-479`)
def FEE_DENOM         : Nat := 10000        -- `Pool.sol:368-369`

/-- Verbatim Solidly `_k(x, y)` (`Pool.sol:473-483`): stable `x^3y+y^3x` (scaled by `1e18`) or volatile `x*y`. -/
def calcK (isStable : Bool) (dec0 dec1 x y : Nat) : Nat :=
  if isStable then
    let _x := (x * WAD) / dec0; let _y := (y * WAD) / dec1
    (((_x * _y) / WAD) * ((_x * _x) / WAD + (_y * _y) / WAD)) / WAD
  else x * y

/-! ### 1. Multi-Account Pool State (`Pool.sol:26-73`, `PoolFees.sol:10-30`) -/
structure VeloWorld where
  reserve0       : Nat            -- `uint256 public reserve0` (`Pool.sol:49`)
  reserve1       : Nat            -- `uint256 public reserve1` (`Pool.sol:51`)
  actualBal0     : Nat            -- `IERC20(token0).balanceOf(address(this))` (`Pool.sol:298,359,370`)
  actualBal1     : Nat            -- `IERC20(token1).balanceOf(address(this))` (`Pool.sol:299,360,371`)
  claimableFees0 : Nat            -- segregated `token0` fees in `PoolFees` (`Pool.sol:71,156`, `PoolFees.sol:28`)
  claimableFees1 : Nat            -- segregated `token1` fees in `PoolFees` (`Pool.sol:73,168`, `PoolFees.sol:29`)
  index0         : Nat            -- `uint256 public index0` (`Pool.sol:61,159`)
  index1         : Nat            -- `uint256 public index1` (`Pool.sol:63,171`)
  isStable       : Bool           -- `bool public stable` (`Pool.sol:26`)
  decimals0      : Nat            -- `10 ** token0.decimals()` (`Pool.sol:45,93`)
  decimals1      : Nat            -- `10 ** token1.decimals()` (`Pool.sol:46,94`)
  feeBps         : Nat            -- `IPoolFactory(factory).getFee(address(this), stable)` (`Pool.sol:368`)
  totalSupply    : Nat            -- LP ERC-20 `totalSupply()` (`Pool.sol:19,303,329`)
  locked         : Bool := false  -- `ReentrancyGuardTransient` (`Pool.sol:14,19`)
  paused         : Bool := false  -- `IPoolFactory(factory).isPaused()` (`Pool.sol:345`)
  token0         : TokenSpec      -- `address public token0` (`Pool.sol:32`)
  token1         : TokenSpec      -- `address public token1` (`Pool.sol:34`)
  lpBal          : Address → Nat  -- LP `balanceOf` (`Pool.sol:179,327`)
  userBal0       : Address → Nat  -- multi-account external balances of `token0`
  userBal1       : Address → Nat  -- multi-account external balances of `token1`

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-! ### 2. Raw Subsystem A: Solidly Stable/Volatile Swap (`Pool.sol:153-174, 344-378`) -/
inductive SwapAction where
  | swap (to : Address) (amount0Out amount1Out pay0 pay1 : Nat) -- `Pool.sol:344-378`

def stepSwap (s : VeloWorld) (act : SwapAction) : RuntimeResult VeloWorld :=
  match act with
  | .swap to amount0Out amount1Out pay0 pay1 =>
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall")                         -- :19,344
    else if s.paused then .error (.Revert "IsPaused")                                        -- :345
    else if amount0Out == 0 && amount1Out == 0 then .error (.Revert "InsufficientOutputAmount") -- :346
    else if amount0Out ≥ s.reserve0 || amount1Out ≥ s.reserve1 then .error (.Revert "InsufficientLiquidity") -- :348
    else if to == s.token0.tokenAddr || to == s.token1.tokenAddr then .error (.Revert "InvalidTo") -- :355
    else if amount0Out > s.actualBal0 || amount1Out > s.actualBal1 then .error (.Revert "SafeERC20FailedOperation") -- :356-357
    else
      let bal0Pre := s.actualBal0 - amount0Out + deliveredAmount s.token0 pay0               -- :359
      let bal1Pre := s.actualBal1 - amount1Out + deliveredAmount s.token1 pay1               -- :360
      let amount0In := if bal0Pre > s.reserve0 - amount0Out then bal0Pre - (s.reserve0 - amount0Out) else 0 -- :362
      let amount1In := if bal1Pre > s.reserve1 - amount1Out then bal1Pre - (s.reserve1 - amount1Out) else 0 -- :363
      if amount0In == 0 && amount1In == 0 then .error (.Revert "InsufficientInputAmount")    -- :364
      else
        let fee0 := if amount0In > 0 then (amount0In * s.feeBps) / FEE_DENOM else 0          -- :368
        let fee1 := if amount1In > 0 then (amount1In * s.feeBps) / FEE_DENOM else 0          -- :369
        if fee0 > bal0Pre || fee1 > bal1Pre then .error (.Revert "SafeERC20FailedOperation") -- :156,168
        else if (fee0 > 0 || fee1 > 0) && s.totalSupply == 0 then .error (.Revert "DivisionByZero") -- :157,169
        else
          let bal0 := bal0Pre - fee0; let bal1 := bal1Pre - fee1                             -- :370-371
          if calcK s.isStable s.decimals0 s.decimals1 bal0 bal1 < calcK s.isStable s.decimals0 s.decimals1 s.reserve0 s.reserve1 then
            .error (.Revert "K")                                                             -- :373
          else
            let idx0 := if fee0 > 0 then s.index0 + (fee0 * WAD) / s.totalSupply else s.index0 -- :157-160
            let idx1 := if fee1 > 0 then s.index1 + (fee1 * WAD) / s.totalSupply else s.index1 -- :169-172
            .ok { s with reserve0 := bal0, reserve1 := bal1, actualBal0 := bal0, actualBal1 := bal1,
                         claimableFees0 := s.claimableFees0 + fee0, claimableFees1 := s.claimableFees1 + fee1,
                         index0 := idx0, index1 := idx1,
                         userBal0 := updMap s.userBal0 to (s.userBal0 to + amount0Out),
                         userBal1 := updMap s.userBal1 to (s.userBal1 to + amount1Out) }

/-! ### 3. Raw Subsystem B: Mint / Burn / ClaimFees / Skim / Sync / Donate / Rebase (`Pool.sol:136-150, 296-341, 381-391`) -/
inductive MintBurnAction where
  | donate (amount0 amount1 : Nat) | mint (to : Address) | burn (caller to : Address) (liquidity : Nat)
  | claimFees (caller : Address) (c0 c1 : Nat) | skim (to : Address) | sync | rebaseNegative (loss0 loss1 : Nat)

def stepMintBurn (s : VeloWorld) (act : MintBurnAction) : RuntimeResult VeloWorld :=
  match act with
  | .donate amount0 amount1 =>
    .ok { s with actualBal0 := s.actualBal0 + deliveredAmount s.token0 amount0, actualBal1 := s.actualBal1 + deliveredAmount s.token1 amount1 }
  | .mint to =>                                                                              -- :296-319
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall")                         -- :296
    else if s.actualBal0 < s.reserve0 || s.actualBal1 < s.reserve1 then .error (.Revert "ArithmeticUnderflow") -- :300-301
    else
      let amount0 := s.actualBal0 - s.reserve0; let amount1 := s.actualBal1 - s.reserve1     -- :300-301
      if s.totalSupply == 0 then                                                             -- :304-310
        let root := Nat.sqrt (amount0 * amount1)
        if root < MINIMUM_LIQUIDITY then .error (.Revert "ArithmeticUnderflow")              -- :305
        else
          let liq := root - MINIMUM_LIQUIDITY
          if s.isStable && ((amount0 * WAD) / s.decimals0 != (amount1 * WAD) / s.decimals1) then .error (.Revert "DepositsNotEqual") -- :308
          else if s.isStable && (calcK true s.decimals0 s.decimals1 amount0 amount1 ≤ MINIMUM_K) then .error (.Revert "BelowMinimumK") -- :309
          else if liq < MINIMUM_LIQUIDITY then .error (.Revert "InsufficientLiquidityMinted") -- :314
          else let lp1 := updMap s.lpBal (addr 1) (s.lpBal (addr 1) + MINIMUM_LIQUIDITY)     -- :306
               .ok { s with reserve0 := s.actualBal0, reserve1 := s.actualBal1,
                            totalSupply := MINIMUM_LIQUIDITY + liq, lpBal := updMap lp1 to (lp1 to + liq) }
      else if s.reserve0 == 0 || s.reserve1 == 0 then .error (.Revert "DivisionByZero")      -- :312
      else let liq := min ((amount0 * s.totalSupply) / s.reserve0) ((amount1 * s.totalSupply) / s.reserve1)
           if liq < MINIMUM_LIQUIDITY then .error (.Revert "InsufficientLiquidityMinted")    -- :314
           else .ok { s with reserve0 := s.actualBal0, reserve1 := s.actualBal1,
                             totalSupply := s.totalSupply + liq, lpBal := updMap s.lpBal to (s.lpBal to + liq) }
  | .burn caller to liquidity =>                                                             -- :322-341
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall")                         -- :322
    else if s.totalSupply == 0 || liquidity > s.lpBal caller || liquidity > s.totalSupply then .error (.Revert "InsufficientLiquidityBurned")
    else
      let amount0 := (liquidity * s.actualBal0) / s.totalSupply; let amount1 := (liquidity * s.actualBal1) / s.totalSupply -- :330-331
      if amount0 == 0 || amount1 == 0 then .error (.Revert "InsufficientLiquidityBurned")    -- :332
      else if amount0 > s.actualBal0 || amount1 > s.actualBal1 then .error (.Revert "SafeERC20FailedOperation")
      else let newBal0 := s.actualBal0 - amount0; let newBal1 := s.actualBal1 - amount1      -- :336-337
           .ok { s with reserve0 := newBal0, reserve1 := newBal1, actualBal0 := newBal0, actualBal1 := newBal1,
                        totalSupply := s.totalSupply - liquidity, lpBal := updMap s.lpBal caller (s.lpBal caller - liquidity),
                        userBal0 := updMap s.userBal0 to (s.userBal0 to + amount0), userBal1 := updMap s.userBal1 to (s.userBal1 to + amount1) }
  | .claimFees caller c0 c1 =>                                                               -- :136-150
    if c0 > s.claimableFees0 || c1 > s.claimableFees1 then .error (.Revert "SafeERC20FailedOperation")
    else .ok { s with claimableFees0 := s.claimableFees0 - c0, claimableFees1 := s.claimableFees1 - c1,
                      userBal0 := updMap s.userBal0 caller (s.userBal0 caller + c0), userBal1 := updMap s.userBal1 caller (s.userBal1 caller + c1) }
  | .skim to =>                                                                              -- :381-385
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall")                         -- :381
    else if s.actualBal0 < s.reserve0 || s.actualBal1 < s.reserve1 then .error (.Revert "ArithmeticUnderflow") -- :383-384
    else .ok { s with actualBal0 := s.reserve0, actualBal1 := s.reserve1,
                      userBal0 := updMap s.userBal0 to (s.userBal0 to + (s.actualBal0 - s.reserve0)),
                      userBal1 := updMap s.userBal1 to (s.userBal1 to + (s.actualBal1 - s.reserve1)) }
  | .sync =>                                                                                 -- :388-391
    if s.locked then .error (.Revert "ReentrancyGuardReentrantCall")                         -- :388
    else if s.totalSupply == 0 then .error (.Revert "InsufficientLiquidity")                 -- :389
    else .ok { s with reserve0 := s.actualBal0, reserve1 := s.actualBal1 }                   -- :390
  | .rebaseNegative loss0 loss1 =>
    if (loss0 > 0 && !s.token0.flags.isRebasing) || (loss1 > 0 && !s.token1.flags.isRebasing) then .error (.Revert "NotRebasing")
    else .ok { s with actualBal0 := s.actualBal0 - loss0, actualBal1 := s.actualBal1 - loss1 }

/-! ### 4. Wrapper-Free Composed System & Global Invariant -/
def GlobalInv (s : VeloWorld) : Prop :=
  s.locked = false ∧ isSafeErc20 s.token0 ∧ isSafeErc20 s.token1 ∧
  s.decimals0 > 0 ∧ s.decimals1 > 0 ∧ s.actualBal0 ≥ s.reserve0 ∧ s.actualBal1 ≥ s.reserve1

abbrev initVelo := GlobalInv
abbrev veloSystem := compose2 initVelo stepSwap stepMintBurn

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h

/-- **Solidly `k`-Monotonicity (`Pool.sol:373, 473-483`)**:
    Every `swap` (stable `x^3y+y^3x` or volatile `x*y`) preserves `_k` monotonically and keeps reserves solvent. -/
theorem velo_swap_k_monotonic (s : VeloWorld) (to : Address) (a0 a1 p0 p1 : Nat) (s' : VeloWorld)
    (hStep : stepSwap s (.swap to a0 a1 p0 p1) = .ok s') :
    calcK s'.isStable s'.decimals0 s'.decimals1 s'.reserve0 s'.reserve1 ≥
    calcK s.isStable s.decimals0 s.decimals1 s.reserve0 s.reserve1 ∧ s'.actualBal0 ≥ s'.reserve0 ∧ s'.actualBal1 ≥ s'.reserve1 := by
  unfold stepSwap at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨hK, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  exact ⟨Nat.le_of_not_lt hK, Nat.le_refl _, Nat.le_refl _⟩

theorem stepSwap_preserves_inv (s : VeloWorld) (act : SwapAction) (s' : VeloWorld)
    (hInv : GlobalInv s) (hStep : stepSwap s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hL, ht0, ht1, hd0, hd1, _, _⟩; cases act with
  | swap to a0 a1 p0 p1 =>
    unfold stepSwap at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hL, ht0, ht1, hd0, hd1, Nat.le_refl _, Nat.le_refl _⟩

theorem stepMintBurn_preserves_inv (s : VeloWorld) (act : MintBurnAction) (s' : VeloWorld)
    (hInv : GlobalInv s) (hStep : stepMintBurn s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hL, ht0, ht1, hd0, hd1, hb0, hb1⟩; cases act with
  | donate a0 a1 => unfold stepMintBurn at hStep; injection hStep with hs'; subst hs'; exact ⟨hL, ht0, ht1, hd0, hd1, by dsimp; omega, by dsimp; omega⟩
  | mint to =>
    unfold stepMintBurn at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    split at hStep
    · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hL, ht0, ht1, hd0, hd1, Nat.le_refl _, Nat.le_refl _⟩
    · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      injection hStep with hs'; subst hs'; exact ⟨hL, ht0, ht1, hd0, hd1, Nat.le_refl _, Nat.le_refl _⟩
  | burn caller to liq =>
    unfold stepMintBurn at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hL, ht0, ht1, hd0, hd1, Nat.le_refl _, Nat.le_refl _⟩
  | claimFees caller c0 c1 => unfold stepMintBurn at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hL, ht0, ht1, hd0, hd1, hb0, hb1⟩
  | skim to => unfold stepMintBurn at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hL, ht0, ht1, hd0, hd1, Nat.le_refl _, Nat.le_refl _⟩
  | sync => unfold stepMintBurn at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; exact ⟨hL, ht0, ht1, hd0, hd1, Nat.le_refl _, Nat.le_refl _⟩
  | rebaseNegative l0 l1 =>
    unfold stepMintBurn at hStep; have ⟨hReb, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hnr0 := ht0.2.1; have hnr1 := ht1.2.1
    have hl0 : l0 = 0 := by simp [hnr0, hnr1] at hReb; omega
    have hl1 : l1 = 0 := by simp [hnr0, hnr1] at hReb; omega
    subst hl0; subst hl1; exact ⟨hL, ht0, ht1, hd0, hd1, by simpa using hb0, by simpa using hb1⟩
/-- **(a) Solidly `k`-Monotonicity & Reserve Solvency (Wrapper-Free Composition)**. -/
theorem velodrome_k_and_solvency_inductive :
    (∀ s, Reachable veloSystem s → GlobalInv s) ∧
    (∀ s to a0 a1 p0 p1 s', stepSwap s (.swap to a0 a1 p0 p1) = .ok s' →
      calcK s'.isStable s'.decimals0 s'.decimals1 s'.reserve0 s'.reserve1 ≥
      calcK s.isStable s.decimals0 s.decimals1 s.reserve0 s.reserve1 ∧ s'.actualBal0 ≥ s'.reserve0 ∧ s'.actualBal1 ≥ s'.reserve1) :=
  ⟨compose2_inductive_invariant initVelo GlobalInv stepSwap stepMintBurn
      (fun _ h => h) stepSwap_preserves_inv stepMintBurn_preserves_inv, velo_swap_k_monotonic⟩
/-! ### 5. Real Seam Counterexample: Permissionless `skim` Theft & Rebasing Negative-Drift DoS -/
/-- **(b) Real Seam / Counterexample Theorem (`Pool.sol:330-332, 356, 381-391`)**:
    (1) `skim(attacker)` permissionlessly steals a 50-wei un-synced direct donation;
    (2) Rebasing negative drift (`actualBal0 < reserve0` on `stETH`) breaks `swap`, `burn`,
        and `skim` until `sync()` resets `reserve0 := actualBal0`. -/
theorem counterexample_velodrome_skim_and_rebasing_seam :
    (∃ s0 s1 s2 : VeloWorld, initVelo s0 ∧
      stepMintBurn s0 (.donate 50 0) = .ok s1 ∧ stepMintBurn s1 (.skim (addr 0xBAD)) = .ok s2 ∧
      s0.userBal0 (addr 0xBAD) = 0 ∧ s2.userBal0 (addr 0xBAD) = 50 ∧ s2.actualBal0 = s2.reserve0) ∧
    (∃ r0 r1 r2 r3 : VeloWorld, r0.token0 = specStEth ∧ r0.actualBal0 = r0.reserve0 ∧
      stepMintBurn r0 (.rebaseNegative 95 0) = .ok r1 ∧ r1.actualBal0 < r1.reserve0 ∧
      stepSwap r1 (.swap (addr 2) 50 0 0 150) = .error (.Revert "SafeERC20FailedOperation") ∧
      stepMintBurn r1 (.burn (addr 1) (addr 1) 10) = .error (.Revert "InsufficientLiquidityBurned") ∧
      stepMintBurn r1 (.skim (addr 2)) = .error (.Revert "ArithmeticUnderflow") ∧
      stepMintBurn r1 .sync = .ok r2 ∧ r2.actualBal0 = r2.reserve0 ∧
      stepSwap r2 (.swap (addr 2) 1 0 0 30) = .ok r3) := by
  have hne0 : addr 2 ≠ specStEth.tokenAddr := fun h => by have := congrArg (·.getLsbD 15) h; simp [addr, specStEth] at this
  have hne1 : addr 2 ≠ specWeth.tokenAddr  := fun h => by have := congrArg (·.getLsbD 15) h; simp [addr, specWeth] at this
  have hb0 : (addr 2 == specStEth.tokenAddr) = false := beq_false_of_ne hne0
  have hb1 : (addr 2 == specWeth.tokenAddr)  = false := beq_false_of_ne hne1
  constructor
  · let s0 : VeloWorld := ⟨100, 100, 100, 100, 0, 0, 0, 0, true, WAD, WAD, 5, 100, false, false, specWeth, specWstEth, fun _ => 0, fun _ => 0, fun _ => 0⟩
    let s1 : VeloWorld := ⟨100, 100, 150, 100, 0, 0, 0, 0, true, WAD, WAD, 5, 100, false, false, specWeth, specWstEth, fun _ => 0, fun _ => 0, fun _ => 0⟩
    let s2 : VeloWorld := ⟨100, 100, 100, 100, 0, 0, 0, 0, true, WAD, WAD, 5, 100, false, false, specWeth, specWstEth, fun _ => 0, updMap (fun _ => 0) (addr 0xBAD) 50, updMap (fun _ => 0) (addr 0xBAD) 0⟩
    refine ⟨s0, s1, s2, ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, Nat.le_refl _, Nat.le_refl _⟩,
      by unfold stepMintBurn; dsimp only [s0, s1, deliveredAmount, specWeth, specWstEth]; rfl,
      by unfold stepMintBurn; dsimp only [s1, s2]; rfl, rfl, by simp [s2, updMap], rfl⟩
  · let lp0 := updMap (fun _ => 0) (addr 1) 10
    let r0 : VeloWorld := ⟨100, 100, 100, 100, 0, 0, 0, 0, false, WAD, WAD, 30, 100, false, false, specStEth, specWeth, lp0, fun _ => 0, fun _ => 0⟩
    let r1 : VeloWorld := ⟨100, 100, 5, 100, 0, 0, 0, 0, false, WAD, WAD, 30, 100, false, false, specStEth, specWeth, lp0, fun _ => 0, fun _ => 0⟩
    let r2 : VeloWorld := ⟨5, 100, 5, 100, 0, 0, 0, 0, false, WAD, WAD, 30, 100, false, false, specStEth, specWeth, lp0, fun _ => 0, fun _ => 0⟩
    let r3 : VeloWorld := ⟨4, 130, 4, 130, 0, 0, 0, 0, false, WAD, WAD, 30, 100, false, false, specStEth, specWeth, lp0, updMap (fun _ => 0) (addr 2) 1, updMap (fun _ => 0) (addr 2) 0⟩
    refine ⟨r0, r1, r2, r3, rfl, rfl,
      by unfold stepMintBurn; dsimp only [r0, r1, specStEth]; rfl, by decide,
      by unfold stepSwap; dsimp only [r1]; rw [hb0, hb1]; rfl,
      by unfold stepMintBurn; simp [r1, lp0, updMap],
      by unfold stepMintBurn; dsimp only [r1]; rfl,
      by unfold stepMintBurn; dsimp only [r1, r2]; rfl, rfl,
      by unfold stepSwap; simp [r2, r3, deliveredAmount, specStEth, specWeth, calcK, FEE_DENOM, WAD]; exact ⟨hne0, hne1⟩⟩

end Evm.Protocols.VelodromeV2
