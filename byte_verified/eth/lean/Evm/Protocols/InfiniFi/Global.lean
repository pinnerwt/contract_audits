/-
  Evm/Protocols/InfiniFi/Global.lean — Formal Verification of infiniFi (`iUSD` / `siUSD` / `liUSD`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/infinifi/src/`):
    `tokens/ReceiptToken.sol` (11-34), `tokens/StakedToken.sol` (15-181),
    `tokens/LockedPositionToken.sol` (13-57), `gateway/InfiniFiGatewayV1.sol` (22-348),
    `funding/MintController.sol` (16-112), `funding/RedeemController.sol` (18-195),
    `funding/RedemptionPool.sol` (11-135), `finance/Accounting.sol` (13-92),
    `finance/YieldSharing.sol` (17-278), `locking/LockingController.sol` (13-493),
    `integrations/Farm.sol` (12-120), `libraries/FarmTypes.sol` (4-13).
  Composes raw subsystems (`stepUser` + `stepAllocator`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.InfiniFi
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive InfiniFiAccount where | alice | bob | stakedVault | lockingModule deriving DecidableEq, Repr, Inhabited

def InfiniFiAccount.toAddr : InfiniFiAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .stakedVault => addr 0x5105 | .lockingModule => addr 0x1105

/-- Global infiniFi fractional-reserve state (`MintController`/`RedeemController` + `StakedToken`/`LockingController` + Farms). -/
structure InfiniFiWorld where
  liquidReserves      : Nat                    -- `MintController.sol:68`, `RedeemController.sol:72`, `FarmTypes.sol:9`
  illiquidDeployed    : Nat                    -- `Accounting.sol:59`, `FarmTypes.sol:12` (`MATURITY` illiquid farms)
  receiptSupply       : Nat                    -- `ReceiptToken.sol:11` (`iUSD` `totalSupply`)
  stakedSupply        : Nat                    -- `StakedToken.sol:15`, `YieldSharing.sol:263` (`iUSD` in `siUSD`)
  lockedSupply        : Nat                    -- `LockingController.sol:62, 186` (`iUSD` in `liUSD`)
  minLiquidReserveBps : Nat                    -- Target minimum liquid reserve floor in bps (`≤ 10000`)
  paused              : Bool                   -- `CoreControlled.sol:9, 54-61`
  userReceipt         : InfiniFiAccount → Nat  -- `ReceiptToken.sol:11` (`iUSD` balances)
  asset               : TokenSpec              -- Backing collateral ERC-20 (`specUsdc`)

def updBal (f : InfiniFiAccount → Nat) (a : InfiniFiAccount) (v : Nat) : InfiniFiAccount → Nat := fun x => if x == a then v else f x
def sumReceipt (bal : InfiniFiAccount → Nat) : Nat := bal .alice + bal .bob + bal .stakedVault + bal .lockingModule

inductive UserAction where
  | mint (receiver : InfiniFiAccount) (amount : Nat) | redeem (caller : InfiniFiAccount) (amount : Nat)
  | stake (caller : InfiniFiAccount) (amount : Nat) | lock (caller : InfiniFiAccount) (amount : Nat)
  | setPaused (p : Bool)
  deriving DecidableEq, Repr

inductive AllocatorAction where
  | deployToIlliquid (amount : Nat) | unwindIlliquid (amount : Nat) | applyFarmLoss (loss : Nat)
  deriving DecidableEq, Repr

/-- Raw user mint/redeem/stake/lock subsystem (`InfiniFiGatewayV1.sol:91-315`, `MintController.sol:73-95`,
    `RedeemController.sol:77-135`, `StakedToken.sol:83-86`, `LockingController.sol:203-226`). -/
def stepUser (s : InfiniFiWorld) (act : UserAction) : RuntimeResult InfiniFiWorld :=
  match act with
  | .mint receiver amount => -- `MintController.sol:73-95`, `InfiniFiGatewayV1.sol:91-98`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount == 0 then .error (.Revert "AssetAmountTooLow")
      else if receiver == .stakedVault || receiver == .lockingModule then .error (.Revert "InvalidReceiver")
      else
        let delivered := amount - (amount * s.asset.flags.feeBps) / 10000
        .ok { s with liquidReserves := s.liquidReserves + delivered, receiptSupply := s.receiptSupply + amount
                     userReceipt := updBal s.userReceipt receiver (s.userReceipt receiver + amount) }
  | .redeem caller amount => -- `RedeemController.sol:77-135`, `InfiniFiGatewayV1.sol:299-315`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount == 0 then .error (.Revert "RedeemAmountTooLow")
      else if caller == .stakedVault || caller == .lockingModule then .error (.Revert "InvalidCaller")
      else if s.userReceipt caller < amount then .error .InsufficientBalance
      else if s.liquidReserves < amount then .error (.Revert "InsufficientLiquidReserves")
      else .ok { s with liquidReserves := s.liquidReserves - amount, receiptSupply := s.receiptSupply - amount
                        userReceipt := updBal s.userReceipt caller (s.userReceipt caller - amount) }
  | .stake caller amount => -- `StakedToken.sol:83-86`, `InfiniFiGatewayV1.sol:100-113`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount == 0 then .error (.Revert "InvalidAmount")
      else if caller == .stakedVault || caller == .lockingModule then .error (.Revert "InvalidCaller")
      else if s.userReceipt caller < amount then .error .InsufficientBalance
      else let b1 := updBal s.userReceipt caller (s.userReceipt caller - amount)
           .ok { s with stakedSupply := s.stakedSupply + amount
                        userReceipt := updBal b1 .stakedVault (b1 .stakedVault + amount) }
  | .lock caller amount => -- `LockingController.sol:203-226`, `InfiniFiGatewayV1.sol:247-259`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount == 0 then .error (.Revert "InvalidAmount")
      else if caller == .stakedVault || caller == .lockingModule then .error (.Revert "InvalidCaller")
      else if s.userReceipt caller < amount then .error .InsufficientBalance
      else let b1 := updBal s.userReceipt caller (s.userReceipt caller - amount)
           .ok { s with lockedSupply := s.lockedSupply + amount
                        userReceipt := updBal b1 .lockingModule (b1 .lockingModule + amount) }
  | .setPaused p => .ok { s with paused := p } -- `CoreControlled.sol:54-61`

/-- Raw farm allocator & yield-sharing loss waterfall (`Farm.sol:97-120`, `RedeemController.sol:146-158`,
    `YieldSharing.sol:147-157, 244-270`, `LockingController.sol:422-481`, `StakedToken.sol:126-137`). -/
def stepAllocator (s : InfiniFiWorld) (act : AllocatorAction) : RuntimeResult InfiniFiWorld :=
  match act with
  | .deployToIlliquid amount => -- `Farm.sol:97-115`, `FarmTypes.sol:12`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount == 0 then .error (.Revert "InvalidAmount")
      else if s.liquidReserves < amount then .error (.Revert "InsufficientLiquidReserves")
      else if (s.liquidReserves - amount) * 10000 < (s.liquidReserves + s.illiquidDeployed) * s.minLiquidReserveBps then
        .error (.Revert "BelowMinLiquidReserve")
      else .ok { s with liquidReserves := s.liquidReserves - amount, illiquidDeployed := s.illiquidDeployed + amount }
  | .unwindIlliquid amount => -- `Farm.sol:119-120`, `RedeemController.sol:146-158`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount == 0 then .error (.Revert "InvalidAmount")
      else if s.illiquidDeployed < amount then .error (.Revert "InsufficientIlliquidDeployed")
      else .ok { s with illiquidDeployed := s.illiquidDeployed - amount, liquidReserves := s.liquidReserves + amount }
  | .applyFarmLoss loss => -- `YieldSharing.sol:244-270` (`liUSD` first-loss → `siUSD` second-loss)
      if s.paused then .error (.Revert "EnforcedPause")
      else if loss == 0 then .error (.Revert "InvalidAmount")
      else if s.illiquidDeployed < loss then .error (.Revert "LossExceedsDeployed")
      else if s.lockedSupply + s.stakedSupply < loss then .error (.Revert "InsufficientJuniorBuffer")
      else
        let lockSlash := Nat.min loss s.lockedSupply
        let stakeSlash := loss - lockSlash
        let b1 := updBal s.userReceipt .lockingModule (s.userReceipt .lockingModule - lockSlash)
        let b2 := updBal b1 .stakedVault (b1 .stakedVault - stakeSlash)
        .ok { s with illiquidDeployed := s.illiquidDeployed - loss, receiptSupply := s.receiptSupply - loss
                     lockedSupply := s.lockedSupply - lockSlash, stakedSupply := s.stakedSupply - stakeSlash
                     userReceipt := b2 }

/-- **infiniFi Global Fractional-Reserve Solvency & Supply Conservation Invariant**:
    1. Exact `iUSD` receipt supply conservation across external users, `siUSD` vault, and `liUSD` locking module.
    2. `stakedSupply` and `lockedSupply` match the `iUSD` balances held by `StakedToken` and `LockingController`.
    3. Asset/Liability Conservation: `receiptSupply ≤ liquidReserves + illiquidDeployed`.
    4. Backing collateral asset has zero transfer fee (`asset.flags.feeBps = 0`). -/
def InfiniFiGlobalInv (s : InfiniFiWorld) : Prop :=
  sumReceipt s.userReceipt = s.receiptSupply ∧
  s.stakedSupply = s.userReceipt .stakedVault ∧
  s.lockedSupply = s.userReceipt .lockingModule ∧
  s.receiptSupply ≤ s.liquidReserves + s.illiquidDeployed ∧
  s.asset.flags.feeBps = 0

/-- Wrapper-free composed infiniFi system (`stepUser` + `stepAllocator`). -/
def infinifiSystem (init : InfiniFiWorld → Prop) : EvmSystem InfiniFiWorld (Action2 UserAction AllocatorAction) :=
  compose2 init stepUser stepAllocator

private theorem sum_upd (bal : InfiniFiAccount → Nat) (a : InfiniFiAccount) (v : Nat) :
    sumReceipt (updBal bal a v) + bal a = sumReceipt bal + v ∧ bal a ≤ sumReceipt bal := by
  cases a <;> simp [sumReceipt, updBal] <;> omega

theorem stepUser_preserves_inv (s : InfiniFiWorld) (act : UserAction) (s' : InfiniFiWorld)
    (hInv : InfiniFiGlobalInv s) (hStep : stepUser s act = .ok s') : InfiniFiGlobalInv s' := by
  rcases hInv with ⟨hSum, hStk, hLck, hBack, hFee0⟩
  cases act with
  | mint receiver amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRcv, hStep⟩; injection hStep with hEq; subst hEq
      have hDel : amount - (amount * s.asset.flags.feeBps) / 10000 = amount := by rw [hFee0]; simp
      have ⟨h1, _⟩ := sum_upd s.userReceipt receiver (s.userReceipt receiver + amount)
      cases receiver <;> simp [InfiniFiGlobalInv, updBal] at hRcv ⊢ <;> omega
  | redeem caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hCal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩; injection hStep with hEq; subst hEq
      have ⟨h1, hLe⟩ := sum_upd s.userReceipt caller (s.userReceipt caller - amount)
      cases caller <;> simp [InfiniFiGlobalInv, updBal] at hCal hBal ⊢ <;> omega
  | stake caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hCal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      cases caller <;> simp [InfiniFiGlobalInv, sumReceipt, updBal] at hCal hBal hSum ⊢ <;> omega
  | lock caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hCal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      cases caller <;> simp [InfiniFiGlobalInv, sumReceipt, updBal] at hCal hBal hSum ⊢ <;> omega
  | setPaused p =>
      simp only [stepUser] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSum, hStk, hLck, hBack, hFee0⟩

theorem stepAllocator_preserves_inv (s : InfiniFiWorld) (act : AllocatorAction) (s' : InfiniFiWorld)
    (hInv : InfiniFiGlobalInv s) (hStep : stepAllocator s act = .ok s') : InfiniFiGlobalInv s' := by
  rcases hInv with ⟨hSum, hStk, hLck, hBack, hFee0⟩
  cases act with
  | deployToIlliquid amount =>
      simp only [stepAllocator] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLiq, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [InfiniFiGlobalInv]
      exact ⟨hSum, hStk, hLck, by omega, hFee0⟩
  | unwindIlliquid amount =>
      simp only [stepAllocator] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hIll, hStep⟩; injection hStep with hEq; subst hEq
      simp only [InfiniFiGlobalInv]; exact ⟨hSum, hStk, hLck, by omega, hFee0⟩
  | applyFarmLoss loss =>
      simp only [stepAllocator] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hIll, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBuf, hStep⟩
      injection hStep with hEq; subst hEq
      have hM1 := Nat.min_le_left loss s.lockedSupply; have hM2 := Nat.min_le_right loss s.lockedSupply
      simp [InfiniFiGlobalInv, sumReceipt, updBal, Nat.min_def] at hSum ⊢
      split <;> exact ⟨by omega, by omega, by omega, by omega, hFee0⟩

/-- **Inductive Fractional-Reserve Asset/Liability Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem infinifi_solvency_inductive (init : InfiniFiWorld → Prop) (hInit : ∀ s, init s → InfiniFiGlobalInv s) :
    ∀ s, Reachable (infinifiSystem init) s → InfiniFiGlobalInv s :=
  compose2_inductive_invariant init InfiniFiGlobalInv stepUser stepAllocator
    hInit stepUser_preserves_inv stepAllocator_preserves_inv

def witnessInfiniFiState : InfiniFiWorld := {
  liquidReserves := 1_000, illiquidDeployed := 0, receiptSupply := 1_000,
  stakedSupply := 200, lockedSupply := 200, minLiquidReserveBps := 2_000, paused := false,
  userReceipt := fun a => match a with | .alice => 600 | .bob => 0 | .stakedVault => 200 | .lockingModule => 200,
  asset := specUsdc }

def witnessDeployed : InfiniFiWorld := { witnessInfiniFiState with liquidReserves := 200, illiquidDeployed := 800 }
def witnessUnwound : InfiniFiWorld := { witnessDeployed with liquidReserves := 700, illiquidDeployed := 300 }
def witnessRedeemed : InfiniFiWorld := { witnessUnwound with
  liquidReserves := 200, receiptSupply := 500,
  userReceipt := updBal witnessUnwound.userReceipt .alice (witnessUnwound.userReceipt .alice - 500) }
def witnessHaircut : InfiniFiWorld :=
  let b1 := updBal witnessDeployed.userReceipt .lockingModule (witnessDeployed.userReceipt .lockingModule - 200)
  let b2 := updBal b1 .stakedVault (b1 .stakedVault - 100)
  { witnessDeployed with illiquidDeployed := 500, receiptSupply := 700, lockedSupply := 0, stakedSupply := 100, userReceipt := b2 }

theorem witnessInfiniFiState_valid : InfiniFiGlobalInv witnessInfiniFiState := ⟨rfl, rfl, rfl, by decide, rfl⟩

/-- **Real Seam / Counterexample Theorem** (`RedeemController.sol:110-134`, `InfiniFiGatewayV1.sol:312-313`,
    `YieldSharing.sol:244-270`, `LockingController.sol:422-481`, `StakedToken.sol:126-137`):
    1. Fractional-reserve deployment (`deployToIlliquid 800`, leaving `liquidReserves = 200`) preserves
       `InfiniFiGlobalInv` yet blocks Alice's instant `redeem 500` (`InsufficientLiquidReserves`).
    2. Unwinding illiquid maturity farms (`unwindIlliquid 500`) restores `liquidReserves = 700` and
       unblocks Alice's `redeem 500`.
    3. A farm loss of `300` (`applyFarmLoss 300`) wipes out `liUSD` (`lockedSupply: 200 → 0`) and
       haircuts `siUSD` (`stakedSupply: 200 → 100`) while preserving `iUSD` backing conservation. -/
theorem counterexample_infinifi_fractional_reserve_illiquidity_seam :
    InfiniFiGlobalInv witnessInfiniFiState ∧
    (∃ s1, stepAllocator witnessInfiniFiState (.deployToIlliquid 800) = .ok s1 ∧ InfiniFiGlobalInv s1 ∧
      s1.liquidReserves < 500 ∧
      stepUser s1 (.redeem .alice 500) = .error (.Revert "InsufficientLiquidReserves") ∧
      (∃ s2 s3, stepAllocator s1 (.unwindIlliquid 500) = .ok s2 ∧ InfiniFiGlobalInv s2 ∧
        stepUser s2 (.redeem .alice 500) = .ok s3 ∧ InfiniFiGlobalInv s3) ∧
      (∃ sLoss, stepAllocator s1 (.applyFarmLoss 300) = .ok sLoss ∧ InfiniFiGlobalInv sLoss ∧
        sLoss.lockedSupply = 0 ∧ sLoss.stakedSupply < s1.stakedSupply)) := by
  have h1 : stepAllocator witnessInfiniFiState (.deployToIlliquid 800) = .ok witnessDeployed := by
    simp [stepAllocator, witnessInfiniFiState, witnessDeployed]
  have h2 : stepAllocator witnessDeployed (.unwindIlliquid 500) = .ok witnessUnwound := by
    simp [stepAllocator, witnessDeployed, witnessUnwound, witnessInfiniFiState]
  have h3 : stepUser witnessUnwound (.redeem .alice 500) = .ok witnessRedeemed := by
    unfold stepUser witnessRedeemed; simp [witnessUnwound, witnessDeployed, witnessInfiniFiState]
  have hLoss : stepAllocator witnessDeployed (.applyFarmLoss 300) = .ok witnessHaircut := by
    unfold stepAllocator witnessHaircut; simp [witnessDeployed, witnessInfiniFiState]
  have hInv1 := stepAllocator_preserves_inv _ _ _ witnessInfiniFiState_valid h1
  have hInv2 := stepAllocator_preserves_inv _ _ _ hInv1 h2
  have hInv3 := stepUser_preserves_inv _ _ _ hInv2 h3
  have hInvLoss := stepAllocator_preserves_inv _ _ _ hInv1 hLoss
  exact ⟨witnessInfiniFiState_valid, witnessDeployed, h1, hInv1, by decide,
    by simp [stepUser, witnessDeployed, witnessInfiniFiState],
    ⟨witnessUnwound, witnessRedeemed, h2, hInv2, h3, hInv3⟩,
    ⟨witnessHaircut, hLoss, hInvLoss, rfl, by decide⟩⟩

end Evm.Protocols.InfiniFi
