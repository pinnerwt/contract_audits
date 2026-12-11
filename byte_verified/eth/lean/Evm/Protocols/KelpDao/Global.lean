/-
  Evm/Protocols/KelpDao/Global.lean — Formal Verification of Kelp DAO (`rsETH`, `LRTDepositPool`, `LRTOracle`)

  Audited Solidity sources (`/home/pgi/trading/audits/evm-next45/kelp/contracts/`):
    - `LRTDepositPool.sol` (lines 99-118, 348-356, 385-397, 426-462, 506-521, 648-690)
    - `RSETH.sol`          (lines 13-35, 42-56, 161-177, 184-191, 206-220, 229-248, 287-306)
    - `LRTOracle.sol`      (lines 26-38, 87-96, 138-146, 156-158, 214-316, 331-349)

  Composes raw deposit/token actions (`stepDeposit`) and oracle/slashing/admin actions
  (`stepOracleAdmin`) via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.KelpDao

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive KelpAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def KelpAccount.toAddr : KelpAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def WAD : Nat := 10 ^ 18  -- `LRTOracle.sol:24, 219, 234, 250` (`WadMath` 1e18 precision)

/-- Global Kelp DAO state (`LRTDepositPool` + `RSETH` + `LRTOracle`). -/
structure KelpWorld where
  totalRsEthSupply     : Nat                 -- `RSETH.totalSupply()`
  assetDeposits        : Nat                 -- `LRTDepositPool.getTotalAssetDeposits(asset)` (`LRTDepositPool.sol:385-397`)
  assetOraclePrice     : Nat                 -- `LRTOracle.getAssetPrice(asset)` in 1e18 (`LRTOracle.sol:156-158`)
  rsEthPrice           : Nat                 -- Stored `LRTOracle.rsETHPrice` in 1e18 (`LRTOracle.sol:28`)
  highestRsEthPrice    : Nat                 -- `LRTOracle.highestRsethPrice` (`LRTOracle.sol:30`)
  pricePercentageLimit : Nat                 -- `LRTOracle.pricePercentageLimit` in 1e18 (`LRTOracle.sol:29, 125-128`)
  paused               : Bool                -- `LRTDepositPool` / `RSETH` / `LRTOracle` paused flag
  userRsEth            : KelpAccount → Nat   -- Per-account `RSETH` balances
  asset                : TokenSpec           -- Underlying LST asset ERC-20 profile (e.g., `stETH`, `ETHx`)

def sumUserRsEth (s : KelpWorld) : Nat :=
  s.userRsEth .alice + s.userRsEth .bob + s.userRsEth .attacker + s.userRsEth .treasury

def updRsEth (f : KelpAccount → Nat) (a : KelpAccount) (v : Nat) : KelpAccount → Nat :=
  fun x => if x == a then v else f x

/-! ### Verbatim Pricing & Minting Math (`LRTDepositPool.sol:506-521`, `LRTOracle.sol:231-251, 331-349`) -/

/-- `LRTDepositPool.getRsETHAmountToMint(asset, amount)` (`LRTDepositPool.sol:520`):
    `(amount * lrtOracle.getAssetPrice(asset)) / lrtOracle.rsETHPrice()`. -/
def getRsEthAmountToMint (s : KelpWorld) (amount : Nat) : Nat :=
  (amount * s.assetOraclePrice) / s.rsEthPrice

/-- `LRTOracle._getTotalEthInProtocol()` (`LRTOracle.sol:331-349`): `totalAssetAmt.mulWad(assetER)`. -/
def totalEthInProtocol (s : KelpWorld) : Nat :=
  (s.assetDeposits * s.assetOraclePrice) / WAD

/-- Implied spot `rsETH` price `(totalEthInProtocol * WAD) / totalRsEthSupply` (`LRTOracle.sol:250`). -/
def impliedRsEthPrice (s : KelpWorld) : Nat :=
  if s.totalRsEthSupply == 0 then WAD else (totalEthInProtocol s * WAD) / s.totalRsEthSupply

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive DepositAction where
  | depositAsset  (caller : KelpAccount) (depositAmount minRsEthExpected : Nat)
  | transferRsEth (sender recipient : KelpAccount) (amount : Nat)
  | burnRsEth     (caller : KelpAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive OracleAdminAction where
  | slashUnderlying        (slashAssetAmount : Nat)
  | updateAssetOraclePrice (newAssetPrice : Nat)
  | updateRsEthPrice
  | setPaused              (p : Bool)
  deriving DecidableEq, Repr

def stepDeposit (s : KelpWorld) (act : DepositAction) : RuntimeResult KelpWorld :=
  match act with
  | .depositAsset caller depositAmount minRsEthExpected =>
      -- `LRTDepositPool.sol:99-118, 648-670`: checks `_beforeDeposit`, `safeTransferFrom`, `_mintRsETH`
      if s.paused then .error .Paused
      else if depositAmount == 0 then .error (.Revert "InvalidAmountToDeposit")
      else if s.rsEthPrice == 0 then .error (.Revert "DivisionByZero")
      else
        let rsethOut := getRsEthAmountToMint s depositAmount
        if rsethOut < minRsEthExpected then .error (.Revert "MinimumAmountToReceiveNotMet")
        else
          let received := deliveredAmount s.asset depositAmount
          .ok { s with
            totalRsEthSupply := s.totalRsEthSupply + rsethOut
            assetDeposits    := s.assetDeposits + received
            userRsEth        := updRsEth s.userRsEth caller (s.userRsEth caller + rsethOut) }
  | .transferRsEth sender recipient amount =>
      -- `RSETH.sol:287-291`: ERC-20 transfer
      if amount > s.userRsEth sender then .error .InsufficientBalance
      else
        let afterSub := updRsEth s.userRsEth sender (s.userRsEth sender - amount)
        .ok { s with userRsEth := updRsEth afterSub recipient (afterSub recipient + amount) }
  | .burnRsEth caller amount =>
      -- `RSETH.sol:245-248`: authorized burn on withdrawal
      if s.paused then .error .Paused
      else if amount > s.userRsEth caller then .error .InsufficientBalance
      else
        .ok { s with
          totalRsEthSupply := s.totalRsEthSupply - amount
          userRsEth        := updRsEth s.userRsEth caller (s.userRsEth caller - amount) }

def stepOracleAdmin (s : KelpWorld) (act : OracleAdminAction) : RuntimeResult KelpWorld :=
  match act with
  | .slashUnderlying slashAssetAmount =>
      -- EigenLayer / NodeDelegator slashing reduces `getTotalAssetDeposits` (`LRTDepositPool.sol:385-397`)
      -- while stored `LRTOracle.rsETHPrice` remains stale until `updateRSETHPrice()` is called.
      if slashAssetAmount > s.assetDeposits then .error (.Revert "SlashingExceedsDeposits")
      else .ok { s with assetDeposits := s.assetDeposits - slashAssetAmount }
  | .updateAssetOraclePrice newAssetPrice =>
      -- Underlying LST oracle (`IPriceFetcher.getAssetPrice`, `LRTOracle.sol:156-158`)
      if newAssetPrice == 0 then .error (.Revert "InvalidPriceOracle")
      else .ok { s with assetOraclePrice := newAssetPrice }
  | .updateRsEthPrice =>
      -- `LRTOracle.sol:87-89, 214-316`: lazily updates `rsETHPrice` with downside-protection pause
      if s.paused then .error .Paused
      else if s.totalRsEthSupply == 0 then
        .ok { s with rsEthPrice := WAD, highestRsEthPrice := WAD }
      else
        let peak := if s.highestRsEthPrice == 0 then s.rsEthPrice else s.highestRsEthPrice
        let newPrice := impliedRsEthPrice s
        if newPrice < peak && s.pricePercentageLimit > 0 &&
           peak - newPrice > (s.pricePercentageLimit * peak) / WAD then
          -- `LRTOracle.sol:277-282`: pauses protocol and returns EARLY without updating `rsETHPrice`!
          .ok { s with highestRsEthPrice := peak, paused := true }
        else
          let newPeak := if newPrice > peak then newPrice else peak
          .ok { s with rsEthPrice := newPrice, highestRsEthPrice := newPeak }
  | .setPaused p =>
      -- `LRTDepositPool.sol:349-356`, `LRTOracle.sol:138-146`, `RSETH.sol:184-191`
      .ok { s with paused := p }

/-! ### Global Invariant & Wrapper-Free Composition -/

def KelpGlobalInv (s : KelpWorld) : Prop := sumUserRsEth s = s.totalRsEthSupply

def kelpSystem (init : KelpWorld → Prop) : EvmSystem KelpWorld (Action2 DepositAction OracleAdminAction) :=
  compose2 init stepDeposit stepOracleAdmin

private theorem sum_upd_add (f : KelpAccount → Nat) (a : KelpAccount) (d : Nat) :
    (updRsEth f a (f a + d) .alice + updRsEth f a (f a + d) .bob +
     updRsEth f a (f a + d) .attacker + updRsEth f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by
  cases a <;> simp [updRsEth] <;> omega

private theorem sum_upd_sub (f : KelpAccount → Nat) (a : KelpAccount) (d : Nat) (h : d ≤ f a) :
    (updRsEth f a (f a - d) .alice + updRsEth f a (f a - d) .bob +
     updRsEth f a (f a - d) .attacker + updRsEth f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by
  cases a <;> simp [updRsEth] <;> omega

private theorem bal_le_sum (f : KelpAccount → Nat) (a : KelpAccount) :
    f a ≤ f .alice + f .bob + f .attacker + f .treasury := by cases a <;> omega

theorem stepDeposit_preserves_inv (s : KelpWorld) (act : DepositAction) (s' : KelpWorld)
    (hInv : KelpGlobalInv s) (hStep : stepDeposit s act = .ok s') : KelpGlobalInv s' := by
  cases act with
  | depositAsset caller depositAmount minRsEthExpected =>
      simp only [stepDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userRsEth caller (getRsEthAmountToMint s depositAmount)
      simp only [KelpGlobalInv, sumUserRsEth] at *; omega
  | transferRsEth sender recipient amount =>
      simp only [stepDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userRsEth sender amount (by omega)
      have hAdd := sum_upd_add (updRsEth s.userRsEth sender (s.userRsEth sender - amount)) recipient amount
      simp only [KelpGlobalInv, sumUserRsEth] at *; omega
  | burnRsEth caller amount =>
      simp only [stepDeposit] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hLeSup : amount ≤ s.totalRsEthSupply := by
        have hb := bal_le_sum s.userRsEth caller; unfold KelpGlobalInv sumUserRsEth at hInv; omega
      have hSub := sum_upd_sub s.userRsEth caller amount (by omega)
      simp only [KelpGlobalInv, sumUserRsEth] at *; omega

theorem stepOracleAdmin_preserves_inv (s : KelpWorld) (act : OracleAdminAction) (s' : KelpWorld)
    (hInv : KelpGlobalInv s) (hStep : stepOracleAdmin s act = .ok s') : KelpGlobalInv s' := by
  cases act with
  | slashUnderlying slashAssetAmount =>
      simp only [stepOracleAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact hInv
  | updateAssetOraclePrice newAssetPrice =>
      simp only [stepOracleAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact hInv
  | updateRsEthPrice =>
      simp only [stepOracleAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      by_cases hZero : (s.totalRsEthSupply == 0) = true
      · simp only [hZero, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq; exact hInv
      · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hStep
        split at hStep <;> split at hStep <;> (injection hStep with hEq; subst hEq; exact hInv)
  | setPaused p =>
      simp only [stepOracleAdmin] at hStep
      injection hStep with hEq; subst hEq; exact hInv

/-- **Inductive rsETH Supply Conservation Theorem** (`compose2_inductive_invariant`, zero wrappers). -/
theorem kelp_supply_conservation_inductive (init : KelpWorld → Prop)
    (hInit : ∀ s, init s → KelpGlobalInv s) :
    ∀ s, Reachable (kelpSystem init) s → KelpGlobalInv s :=
  compose2_inductive_invariant init KelpGlobalInv stepDeposit stepOracleAdmin
    hInit stepDeposit_preserves_inv stepOracleAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Real Kelp DAO Oracle / Slashing Seams) -/

def witnessKelpState : KelpWorld := {
  totalRsEthSupply     := 100 * WAD, assetDeposits := 100 * WAD, assetOraclePrice := WAD
  rsEthPrice           := WAD, highestRsEthPrice := WAD, pricePercentageLimit := 5 * 10 ^ 16
  paused               := false
  userRsEth            := fun a => if a == .alice then 60 * WAD else if a == .bob then 40 * WAD else 0
  asset                := Evm.Protocols.TokenRisk.specStEth }

theorem witnessKelpState_valid : KelpGlobalInv witnessKelpState := rfl

/-- **Counterexample — Kelp DAO Underlying Slashing & Stale `LRTOracle.rsETHPrice` Seam**
    (`LRTDepositPool.sol:385-397, 506-521`, `LRTOracle.sol:28, 214-282`):
    1. Moderate 4% slashing: `rsETHPrice` stays stale (`1.0e18 > 0.96e18`) until `updateRSETHPrice()`,
       then drops (`0.96e18 < 1.0e18`) while `userRsEth .alice` is unchanged.
    2. Severe 10% slashing (> 5% `pricePercentageLimit`): `updateRSETHPrice()` pauses the protocol
       and returns early WITHOUT updating `rsETHPrice`, freezing it stale (`1.0e18 > 0.90e18`). -/
theorem counterexample_kelp_oracle_slashing_seam :
    (∃ sSlash sUpd,
      stepOracleAdmin witnessKelpState (.slashUnderlying (4 * WAD)) = .ok sSlash ∧
      impliedRsEthPrice sSlash < sSlash.rsEthPrice ∧
      stepOracleAdmin sSlash .updateRsEthPrice = .ok sUpd ∧
      KelpGlobalInv sUpd ∧
      sUpd.userRsEth .alice = witnessKelpState.userRsEth .alice ∧
      sUpd.rsEthPrice < witnessKelpState.rsEthPrice) ∧
    (∃ sSlash sPaused,
      stepOracleAdmin witnessKelpState (.slashUnderlying (10 * WAD)) = .ok sSlash ∧
      stepOracleAdmin sSlash .updateRsEthPrice = .ok sPaused ∧
      KelpGlobalInv sPaused ∧
      sPaused.paused = true ∧
      sPaused.rsEthPrice = witnessKelpState.rsEthPrice ∧
      impliedRsEthPrice sPaused < sPaused.rsEthPrice) :=
  ⟨⟨{ witnessKelpState with assetDeposits := 96 * WAD },
    { witnessKelpState with assetDeposits := 96 * WAD, rsEthPrice := 96 * 10 ^ 16 },
    rfl, by decide, rfl, rfl, rfl, by decide⟩,
   ⟨{ witnessKelpState with assetDeposits := 90 * WAD },
    { witnessKelpState with assetDeposits := 90 * WAD, paused := true },
    rfl, rfl, rfl, rfl, rfl, by decide⟩⟩

end Evm.Protocols.KelpDao
