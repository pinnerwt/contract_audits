/-
  Evm/Protocols/Tokemak/Global.lean — Formal Verification of Tokemak AUTOfinance
  (`AutopoolETH.sol` — ERC-4626 Automated Liquidity Vault, #82, $21.0M TVL)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/tokemak/src/vault/`):
    - `AutopoolETH.sol`: `WETH_INIT_DEPOSIT = 100_000` (`L63`), `DEAD_ADDRESS` (`L66`),
      `_assetBreakdown` (`L142`), `noNavPerShareDecrease` (`L187-191`, `L1010-1024`),
      `ensureNoNavOps` / `trackNavOps` (`L195-207`), `initialize` (`L236-267`),
      `deposit` (`L272-299`), `withdraw` (`L326-354`), `redeem` (`L357-390`),
      `totalAssets` (`L527-537`), `convertToShares` (`L551-559`), `convertToAssets` (`L571-579`),
      `updateDebtReporting` (`L803-832`), `flashRebalance` (`L902-940`), `_updateStrategyNav` (`L942-944`)
    - `libs/Autopool4626.sol`: `totalAssets` (`L54-67`), `maxMint` (`L69-103`),
      `transferAndMint` (`L114-142`), `recover` (`L145-176`; note commented-out asset check `L161-167`)
    - `libs/AutopoolDebt.sol`: `flashRebalance` (`L127-206`), `_handleRebalanceIn` (`L214-230`),
      `_handleRebalanceOut` (`L243-290`), `withdraw` (`L504-687`, `TooFewAssets` `L497-499, L652-654`),
      `redeem` (`L802-955`, `PositivePriceRecoupNotCovered` `L923-925`), `completeWithdrawal` (`L968-997`)
  Composes raw `stepUser` + `stepRebalance` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Tokemak
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive TokemakAccount where | alice | bob | dead deriving DecidableEq, Repr, Inhabited

def ONE : Nat := 10 ^ 18            -- `AutopoolETH.sol:76, 222` (`10 ** _baseAssetDecimals`)
def WETH_INIT_DEPOSIT : Nat := 100000 -- `AutopoolETH.sol:63, 259`

/-- Global Tokemak AUTOfinance (`AutopoolETH`) vault state. -/
structure TokemakWorld where
  totalIdle   : Nat                    -- `_assetBreakdown.totalIdle` (`AutopoolETH.sol:142`)
  totalDebt   : Nat                    -- `_assetBreakdown.totalDebt` (`AutopoolETH.sol:142`)
  liquidDebt  : Nat                    -- withdrawable destination-vault liquidity (`≤ totalDebt`)
  totalSupply : Nat                    -- `AutopoolETH.totalSupply()` (`AutopoolETH.sol:588-590`)
  navPerShare : Nat                    -- `assets * ONE / supply` (`AutopoolETH.sol:942-944`)
  paused      : Bool                   -- `Pausable.paused()` (`AutopoolETH.sol:46, 335, 366, 906`)
  userShares  : TokemakAccount → Nat   -- `_tokenData.balances[a]` (`AutopoolETH.sol:96, 594-596`)
  asset       : TokenSpec              -- `_baseAsset` ERC-20 risk profile (`AutopoolETH.sol:84`)

def updAcc {α : Type} (f : TokemakAccount → α) (a : TokemakAccount) (v : α) : TokemakAccount → α :=
  fun x => if x == a then v else f x
def sumShares (s : TokemakWorld) : Nat := s.userShares .alice + s.userShares .bob + s.userShares .dead
def totalAssets (s : TokemakWorld) : Nat := s.totalIdle + s.totalDebt
def calcNav (assets supply : Nat) : Nat := if supply == 0 then 0 else (assets * ONE) / supply

inductive UserAction where
  | deposit  (a : TokemakAccount) (assets : Nat) -- `AutopoolETH.deposit` (`L272-299`)
  | withdraw (a : TokemakAccount) (assets : Nat) -- `AutopoolETH.withdraw` (`L326-354`)
  | redeem   (a : TokemakAccount) (shares : Nat) -- `AutopoolETH.redeem` (`L357-390`)
  deriving DecidableEq, Repr

inductive RebalanceAction where
  | deployIdle (amt liquidAmt : Nat)                 -- `flashRebalance` idle -> DV (`AutopoolDebt.sol:273-288`)
  | rebalance  (debtOut debtIn newLiquidDebt : Nat)  -- `flashRebalance` DV -> DV (`AutopoolETH.sol:902-940`)
  | setPaused  (p : Bool)                            -- `Pausable` pause/unpause (`AutopoolETH.sol:46`)
  deriving DecidableEq, Repr

/-- Subsystem A: raw ERC-4626 user actions (`deposit`, `withdraw`, `redeem`). -/
def stepUser (s : TokemakWorld) (act : UserAction) : RuntimeResult TokemakWorld :=
  match act with
  | .deposit a assets =>
      if s.paused then .error (.Revert "Paused")                                     -- `Autopool4626.sol:80-82`
      else if assets == 0 then .error (.Revert "ZeroAssets")                         -- `AutopoolETH.sol:284`
      else
        let ta := totalAssets s
        if s.totalSupply > 0 && ta == 0 then .error (.Revert "ZeroTotalAssets")      -- `Autopool4626.sol:94-96`
        else
          let shares := if s.totalSupply == 0 then assets else (assets * s.totalSupply) / ta -- `L558`
          if shares == 0 then .error (.Revert "ZeroShares")                          -- `AutopoolETH.sol:296`
          else
            let newIdle := s.totalIdle + assets; let newSupply := s.totalSupply + shares
            .ok { s with totalIdle := newIdle, totalSupply := newSupply,
                         navPerShare := calcNav (newIdle + s.totalDebt) newSupply,
                         userShares := updAcc s.userShares a (s.userShares a + shares) }
  | .withdraw a assets =>
      if s.paused then .error (.Revert "Paused")                                     -- `AutopoolETH.sol:335`
      else if assets == 0 then .error (.Revert "ZeroAssets")                         -- `AutopoolETH.sol:340`
      else
        let ta := totalAssets s
        if s.totalSupply == 0 || ta == 0 then .error (.Revert "EmptyVault")
        else if assets > s.totalIdle + s.liquidDebt then .error (.Revert "TooFewAssets") -- `AutopoolDebt.sol:497-499, 652-654`
        else
          let shares := (assets * s.totalSupply + ta - 1) / ta                       -- `AutopoolDebt.sol:656-661`
          if shares > s.userShares a then .error (.Revert "InsufficientShares")      -- `AutopoolDebt.sol:988`
          else
            let fromDebt := if assets ≤ s.totalIdle then 0 else if assets ≤ s.liquidDebt then assets else s.liquidDebt
            let adjIdle  := if assets ≤ s.totalIdle then assets else assets - fromDebt
            let newIdle := s.totalIdle - adjIdle; let newDebt := s.totalDebt - fromDebt
            let newLiq  := s.liquidDebt - fromDebt; let newSup := s.totalSupply - shares
            .ok { s with totalIdle := newIdle, totalDebt := newDebt, liquidDebt := newLiq,
                         totalSupply := newSup, navPerShare := calcNav (newIdle + newDebt) newSup,
                         userShares := updAcc s.userShares a (s.userShares a - shares) }
  | .redeem a shares =>
      if s.paused then .error (.Revert "Paused")                                     -- `AutopoolETH.sol:366, 721`
      else if shares == 0 then .error (.Revert "ZeroShares")
      else if shares > s.userShares a then .error (.Revert "ExceededMaxRedeem")      -- `AutopoolETH.sol:374-376`
      else
        let ta := totalAssets s
        if s.totalSupply == 0 || ta == 0 then .error (.Revert "Uncollateralized")    -- `AutopoolETH.sol:720`
        else
          let possibleAssets := (shares * ta) / s.totalSupply                        -- `AutopoolETH.sol:378, 578`
          if possibleAssets == 0 then .error (.Revert "ZeroPossibleAssets")          -- `AutopoolETH.sol:379`
          else if possibleAssets > s.totalIdle + s.liquidDebt then
            .error (.Revert "IlliquidDestinationPool")                               -- `AutopoolDebt.sol:815-817, 923-925`
          else
            let fromDebt := if possibleAssets ≤ s.totalIdle then 0
                            else if possibleAssets ≤ s.liquidDebt then possibleAssets else s.liquidDebt
            let fromIdle := possibleAssets - fromDebt
            let newIdle := s.totalIdle - fromIdle; let newDebt := s.totalDebt - fromDebt
            let newLiq  := s.liquidDebt - fromDebt; let newSup := s.totalSupply - shares
            .ok { s with totalIdle := newIdle, totalDebt := newDebt, liquidDebt := newLiq,
                         totalSupply := newSup, navPerShare := calcNav (newIdle + newDebt) newSup,
                         userShares := updAcc s.userShares a (s.userShares a - shares) }

/-- Subsystem B: raw solver `flashRebalance` & pause transitions (no `noNavPerShareDecrease`!). -/
def stepRebalance (s : TokemakWorld) (act : RebalanceAction) : RuntimeResult TokemakWorld :=
  match act with
  | .deployIdle amt liquidAmt =>
      if s.paused then .error (.Revert "Paused")                                     -- `AutopoolETH.sol:906`
      else if amt == 0 then .error (.Revert "InvalidParams")                         -- `AutopoolETH.sol:952`
      else if amt > s.totalIdle then .error (.Revert "InsufficientIdle")             -- `AutopoolDebt.sol:282-283`
      else if liquidAmt > amt then .error (.Revert "InvalidLiquidity")
      else
        let newIdle := s.totalIdle - amt; let newDebt := s.totalDebt + amt
        .ok { s with totalIdle := newIdle, totalDebt := newDebt, liquidDebt := s.liquidDebt + liquidAmt,
                     navPerShare := calcNav (newIdle + newDebt) s.totalSupply }
  | .rebalance debtOut debtIn newLiquidDebt =>
      if s.paused then .error (.Revert "Paused")                                     -- `AutopoolETH.sol:906`
      else if debtOut == 0 && debtIn == 0 then .error (.Revert "InvalidParams")      -- `AutopoolETH.sol:952`
      else if debtOut > s.totalDebt then .error (.Revert "DebtUnderflow")            -- `AutopoolETH.sol:914`
      else
        let newDebt := s.totalDebt - debtOut + debtIn
        if newLiquidDebt > newDebt then .error (.Revert "InvalidLiquidity")
        else
          .ok { s with totalDebt := newDebt, liquidDebt := newLiquidDebt,
                       navPerShare := calcNav (s.totalIdle + newDebt) s.totalSupply } -- `AutopoolETH.sol:937, 942-944`
  | .setPaused p => .ok { s with paused := p }

/-- Global Autopool Share & Idle/Debt Conservation Invariant. -/
def TokemakGlobalInv (s : TokemakWorld) : Prop :=
  s.totalSupply = sumShares s ∧
  s.liquidDebt ≤ s.totalDebt ∧
  s.navPerShare = calcNav (s.totalIdle + s.totalDebt) s.totalSupply

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepUser_preserves_inv (s : TokemakWorld) (act : UserAction) (s' : TokemakWorld)
    (hInv : TokemakGlobalInv s) (hStep : stepUser s act = .ok s') : TokemakGlobalInv s' := by
  rcases hInv with ⟨hSup, hLiq, hNav⟩
  cases act with
  | deposit a assets =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hS; subst hS
      refine ⟨?_, hLiq, rfl⟩
      cases a <;> simp [sumShares, updAcc] at hSup ⊢ <;> omega
  | withdraw a assets =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSh, hStep⟩
      injection hStep with hS; subst hS
      refine ⟨?_, by dsimp only; split <;> (try split) <;> omega, rfl⟩
      cases a <;> simp [sumShares, updAcc] at hSup hSh ⊢ <;> omega
  | redeem a shares =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hSh, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hS; subst hS
      refine ⟨?_, by dsimp only; split <;> (try split) <;> omega, rfl⟩
      cases a <;> simp [sumShares, updAcc] at hSup hSh ⊢ <;> omega

theorem stepRebalance_preserves_inv (s : TokemakWorld) (act : RebalanceAction) (s' : TokemakWorld)
    (hInv : TokemakGlobalInv s) (hStep : stepRebalance s act = .ok s') : TokemakGlobalInv s' := by
  rcases hInv with ⟨hSup, hLiq, hNav⟩
  cases act with
  | deployIdle amt liquidAmt =>
      simp only [stepRebalance] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hL, hStep⟩
      injection hStep with hS; subst hS
      exact ⟨hSup, by dsimp only; omega, rfl⟩
  | rebalance debtOut debtIn newLiquidDebt =>
      simp only [stepRebalance] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hL, hStep⟩
      injection hStep with hS; subst hS
      exact ⟨hSup, by dsimp only; omega, rfl⟩
  | setPaused p =>
      simp only [stepRebalance] at hStep; injection hStep with hS; subst hS
      exact ⟨hSup, hLiq, hNav⟩

/-- **(a) Global Composition Theorem (Autopool Share & Idle/Debt Conservation)**:
    Arbitrary interleavings of `stepUser` and `stepRebalance` preserve `TokemakGlobalInv` (0 wrappers). -/
theorem tokemak_solvency_inductive (init : TokemakWorld → Prop)
    (hInit : ∀ s, init s → TokemakGlobalInv s) :
    ∀ s, Reachable (compose2 init stepUser stepRebalance) s → TokemakGlobalInv s :=
  compose2_inductive_invariant init TokemakGlobalInv stepUser stepRebalance
    hInit stepUser_preserves_inv stepRebalance_preserves_inv

/-- Initial post-`initialize()` AutopoolETH world (`AutopoolETH.sol:259`, 100k WETH to `DEAD_ADDRESS`). -/
def initTokemakWorld : TokemakWorld where
  totalIdle   := WETH_INIT_DEPOSIT
  totalDebt   := 0
  liquidDebt  := 0
  totalSupply := WETH_INIT_DEPOSIT
  navPerShare := ONE
  paused      := false
  userShares  := fun a => if a == .dead then WETH_INIT_DEPOSIT else 0
  asset       := { tokenAddr := addr 0xC02a
                   flags     := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
                                  hasBlacklist := false, isUpgradeable := false } }

/-- **(b) Real Seam / Counterexample Theorem (Solver Rebalance Loss & Illiquid Destination Seam)**:
    `AutopoolETH.flashRebalance` (`L902-940`) omits `noNavPerShareDecrease`: a solver rebalance
    with 10% slippage (`debtOut = 900_000`, `debtIn = 810_000`) reduces `totalDebt` and slashes
    `navPerShare` from `1e18` to `0.91e18`, while illiquid destination pools (`liquidDebt = 0`)
    block Alice's `redeem` (`IlliquidDestinationPool`) despite `totalAssets = 910_000 ≥ 819_000`. -/
theorem counterexample_tokemak_rebalance_loss_and_illiquidity_seam :
    ∃ s1 s2 s3,
      TokemakGlobalInv initTokemakWorld ∧
      stepUser initTokemakWorld (.deposit .alice 900000) = .ok s1 ∧
      stepRebalance s1 (.deployIdle 900000 0) = .ok s2 ∧
      stepRebalance s2 (.rebalance 900000 810000 0) = .ok s3 ∧
      TokemakGlobalInv s3 ∧
      s3.totalDebt < s2.totalDebt ∧
      s3.navPerShare < s2.navPerShare ∧
      stepUser s3 (.redeem .alice 900000) = .error (.Revert "IlliquidDestinationPool") := by
  refine ⟨
    { initTokemakWorld with totalIdle := 1000000, totalSupply := 1000000,
                            userShares := updAcc initTokemakWorld.userShares .alice 900000 },
    { initTokemakWorld with totalIdle := 100000, totalDebt := 900000, totalSupply := 1000000,
                            userShares := updAcc initTokemakWorld.userShares .alice 900000 },
    { initTokemakWorld with totalIdle := 100000, totalDebt := 810000, totalSupply := 1000000,
                            navPerShare := 910000000000000000,
                            userShares := updAcc initTokemakWorld.userShares .alice 900000 },
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · exact ⟨by decide, by decide, by decide⟩
  · rfl
  · rfl
  · rfl
  · exact ⟨by decide, by decide, by decide⟩
  · rfl

end Evm.Protocols.Tokemak
