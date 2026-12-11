/-
  Evm/Protocols/SushiSwap/Global.lean — Formal Model & Verification of SushiSwap MasterChefV2
  Verbatim Lean 4 translation of `MasterChefV2.sol` (`sushiswap/sushiswap`, `0xEF0881eC094552b2e128Cf945EF17a6752B4Ec5d`):
  `updatePool` (:191-204), `deposit` (:210-227), `withdraw` (:233-250), `harvest` (:255-275),
  `withdrawAndHarvest` (:281-303), `harvestFromMasterChef` (:306-308), `emergencyWithdraw` (:313-327).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.SushiSwap
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

def ACC_SUSHI_PRECISION : Nat := 10 ^ 12       -- `MasterChefV2.sol:69`
def UINT128_MAX         : Nat := 2 ^ 128 - 1   -- `MasterChefV2.sol:42,198` (`.to128()`)

/-! ### 1. Multi-Account MasterChefV2 Pool State (`MasterChefV2.sol:33-66`) -/

structure SushiWorld where
  lpSupply         : Nat            -- aggregate accounted staked LP (`∑ user.amount`)
  actualLpBal      : Nat            -- `lpToken[pid].balanceOf(address(this))` (:164,194)
  accSushiPerShare : Nat            -- `uint128 PoolInfo.accSushiPerShare` (:42)
  lastRewardBlock  : Nat            -- `uint64 PoolInfo.lastRewardBlock` (:43)
  allocPoint       : Nat            -- `uint64 PoolInfo.allocPoint` (:44)
  totalAllocPoint  : Nat            -- `uint256 totalAllocPoint` (:66)
  rewardPoolBal    : Nat            -- `SUSHI.balanceOf(address(this))` (:266,292)
  userAmount       : Address → Nat  -- `UserInfo.amount` (:34,64)
  userRewardDebt   : Address → Int  -- `int256 UserInfo.rewardDebt` (:35,64)
  userLpBal        : Address → Nat  -- multi-account external LP balances
  userSushiBal     : Address → Nat  -- multi-account external SUSHI balances
  lpToken          : TokenSpec      -- `lpToken[pid]` (:59)

@[inline] def updNat (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

@[inline] def updInt (m : Address → Int) (k : Address) (v : Int) : Address → Int :=
  fun x => if x == k then v else m x

/-! ### 2. Raw Subsystem A: LP Staking (`MasterChefV2.sol:210-250,313-327`) -/

inductive StakeAction where
  | deposit           (caller to : Address) (amount : Nat)  -- `MasterChefV2.sol:210-227`
  | withdraw          (caller to : Address) (amount : Nat)  -- `MasterChefV2.sol:233-250`
  | emergencyWithdraw (caller to : Address)                 -- `MasterChefV2.sol:313-327`
  | donateLp          (amount : Nat)                        -- direct LP ERC-20 transfer to MCV2
  | rebaseNegativeLp  (loss : Nat)                          -- spontaneous negative rebase of LP token

def stepStake (s : SushiWorld) (act : StakeAction) : RuntimeResult SushiWorld :=
  match act with
  | .deposit caller to amount =>                            -- `MasterChefV2.sol:210-227`
    if amount > s.userLpBal caller then .error (.Revert "BoringERC20: TransferFrom failed") -- :224
    else
      let debtDelta : Int := Int.ofNat (amount * s.accSushiPerShare / ACC_SUSHI_PRECISION)  -- :216
      let received := deliveredAmount s.lpToken amount      -- :224 (no balance-before/after check!)
      .ok { s with
        lpSupply       := s.lpSupply + amount,
        actualLpBal    := s.actualLpBal + received,
        userAmount     := updNat s.userAmount to (s.userAmount to + amount),                -- :215
        userRewardDebt := updInt s.userRewardDebt to (s.userRewardDebt to + debtDelta),     -- :216
        userLpBal      := updNat s.userLpBal caller (s.userLpBal caller - amount) }
  | .withdraw caller to amount =>                           -- `MasterChefV2.sol:233-250`
    if amount > s.userAmount caller then .error (.Revert "BoringMath: Underflow")           -- :239
    else if amount > s.actualLpBal then .error (.Revert "BoringERC20: Transfer failed")     -- :247
    else
      let debtDelta : Int := Int.ofNat (amount * s.accSushiPerShare / ACC_SUSHI_PRECISION)  -- :238
      .ok { s with
        lpSupply       := s.lpSupply - amount,
        actualLpBal    := s.actualLpBal - amount,
        userAmount     := updNat s.userAmount caller (s.userAmount caller - amount),        -- :239
        userRewardDebt := updInt s.userRewardDebt caller (s.userRewardDebt caller - debtDelta), -- :238
        userLpBal      := updNat s.userLpBal to (s.userLpBal to + amount) }
  | .emergencyWithdraw caller to =>                         -- `MasterChefV2.sol:313-327`
    let amount := s.userAmount caller                       -- :315
    if amount > s.actualLpBal then .error (.Revert "BoringERC20: Transfer failed")          -- :325
    else
      .ok { s with
        lpSupply       := s.lpSupply - amount,
        actualLpBal    := s.actualLpBal - amount,
        userAmount     := updNat s.userAmount caller 0,     -- :316
        userRewardDebt := updInt s.userRewardDebt caller 0, -- :317
        userLpBal      := updNat s.userLpBal to (s.userLpBal to + amount) }
  | .donateLp amount =>
    .ok { s with actualLpBal := s.actualLpBal + deliveredAmount s.lpToken amount }
  | .rebaseNegativeLp loss =>
    if loss > 0 && !s.lpToken.flags.isRebasing then .error (.Revert "NotRebasing")
    else .ok { s with actualLpBal := s.actualLpBal - loss }

/-! ### 3. Raw Subsystem B: Pool Accrual & SUSHI Rewards (`MasterChefV2.sol:191-204,255-308`) -/

inductive RewardAction where
  | updatePool            (blockNumber sushiPerBlock : Nat)      -- `MasterChefV2.sol:191-204`
  | harvestFromMasterChef (minted : Nat)                         -- `MasterChefV2.sol:306-308`
  | harvest               (caller to : Address)                  -- `MasterChefV2.sol:255-275`
  | withdrawAndHarvest    (caller to : Address) (amount : Nat)   -- `MasterChefV2.sol:281-303`

def stepReward (s : SushiWorld) (act : RewardAction) : RuntimeResult SushiWorld :=
  match act with
  | .updatePool blockNumber sushiPerBlock =>                -- `MasterChefV2.sol:191-204`
    if blockNumber ≤ s.lastRewardBlock then .ok s           -- :193
    else if s.actualLpBal > 0 && s.totalAllocPoint > 0 then -- :194-195
      let blocks := blockNumber - s.lastRewardBlock         -- :196
      let sushiReward := blocks * sushiPerBlock * s.allocPoint / s.totalAllocPoint -- :197
      let deltaAcc := sushiReward * ACC_SUSHI_PRECISION / s.actualLpBal            -- :198
      if s.accSushiPerShare + deltaAcc > UINT128_MAX then
        .error (.Revert "BoringMath: uint128 Overflow")     -- :198 (`.to128()`)
      else
        .ok { s with accSushiPerShare := s.accSushiPerShare + deltaAcc, lastRewardBlock := blockNumber }
    else .ok { s with lastRewardBlock := blockNumber }      -- :200
  | .harvestFromMasterChef minted =>                        -- `MasterChefV2.sol:306-308`
    .ok { s with rewardPoolBal := s.rewardPoolBal + minted }
  | .harvest caller to =>                                   -- `MasterChefV2.sol:255-275`
    let accSushi : Int := Int.ofNat (s.userAmount caller * s.accSushiPerShare / ACC_SUSHI_PRECISION) -- :258
    let pendingInt : Int := accSushi - s.userRewardDebt caller -- :259
    if pendingInt < 0 then .error (.Revert "SignedSafeMath: negative toUInt256")   -- :259
    else
      let pending := pendingInt.toNat
      if pending > s.rewardPoolBal then .error (.Revert "BoringERC20: Transfer failed") -- :266
      else
        .ok { s with
          rewardPoolBal  := s.rewardPoolBal - pending,
          userRewardDebt := updInt s.userRewardDebt caller accSushi,               -- :262
          userSushiBal   := updNat s.userSushiBal to (s.userSushiBal to + pending) }
  | .withdrawAndHarvest caller to amount =>                 -- `MasterChefV2.sol:281-303`
    if amount > s.userAmount caller then .error (.Revert "BoringMath: Underflow")  -- :289
    else if amount > s.actualLpBal then .error (.Revert "BoringERC20: Transfer failed") -- :299
    else
      let accSushi : Int := Int.ofNat (s.userAmount caller * s.accSushiPerShare / ACC_SUSHI_PRECISION) -- :284
      let pendingInt : Int := accSushi - s.userRewardDebt caller -- :285
      if pendingInt < 0 then .error (.Revert "SignedSafeMath: negative toUInt256") -- :285
      else
        let pending := pendingInt.toNat
        if pending > s.rewardPoolBal then .error (.Revert "BoringERC20: Transfer failed") -- :292
        else
          let debtDelta : Int := Int.ofNat (amount * s.accSushiPerShare / ACC_SUSHI_PRECISION) -- :288
          .ok { s with
            lpSupply       := s.lpSupply - amount,
            actualLpBal    := s.actualLpBal - amount,
            rewardPoolBal  := s.rewardPoolBal - pending,
            userAmount     := updNat s.userAmount caller (s.userAmount caller - amount), -- :289
            userRewardDebt := updInt s.userRewardDebt caller (accSushi - debtDelta),     -- :288
            userLpBal      := updNat s.userLpBal to (s.userLpBal to + amount),
            userSushiBal   := updNat s.userSushiBal to (s.userSushiBal to + pending) }

/-! ### 4. Wrapper-Free Composed System & Global Invariant -/

def initSushi (s : SushiWorld) : Prop :=
  isSafeErc20 s.lpToken ∧ s.actualLpBal ≥ s.lpSupply ∧ s.accSushiPerShare ≤ UINT128_MAX
def GlobalInv (s : SushiWorld) : Prop :=
  isSafeErc20 s.lpToken ∧ s.actualLpBal ≥ s.lpSupply ∧ s.accSushiPerShare ≤ UINT128_MAX
abbrev sushiSystem := compose2 initSushi stepStake stepReward

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepStake_preserves_inv (s : SushiWorld) (act : StakeAction) (s' : SushiWorld)
    (hInv : GlobalInv s) (hStep : stepStake s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hAcc⟩; cases act with
  | deposit caller to amount =>
    unfold stepStake at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
    injection hStep with hs'; subst hs'
    have hDel := safeErc20_exact_delivery s.lpToken amount hSafe
    exact ⟨hSafe, by dsimp only; omega, hAcc⟩
  | withdraw caller to amount =>
    unfold stepStake at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; injection hStep with hs'; subst hs'
    exact ⟨hSafe, by dsimp only; omega, hAcc⟩
  | emergencyWithdraw caller to =>
    unfold stepStake at hStep; dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; exact ⟨hSafe, by dsimp only; omega, hAcc⟩
  | donateLp amount =>
    unfold stepStake at hStep; injection hStep with hs'; subst hs'
    exact ⟨hSafe, by dsimp only; omega, hAcc⟩
  | rebaseNegativeLp loss =>
    unfold stepStake at hStep; have ⟨hReb, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; rcases hSafe with ⟨hf, hnr, hc, hb⟩
    have hl0 : loss = 0 := by simp [hnr] at hReb; omega
    subst hl0; exact ⟨⟨hf, hnr, hc, hb⟩, by simpa using hSolv, hAcc⟩

theorem stepReward_preserves_inv (s : SushiWorld) (act : RewardAction) (s' : SushiWorld)
    (hInv : GlobalInv s) (hStep : stepReward s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hAcc⟩; cases act with
  | updatePool blockNumber sushiPerBlock =>
    unfold stepReward at hStep; dsimp only at hStep
    split at hStep
    · injection hStep with hs'; subst hs'; exact ⟨hSafe, hSolv, hAcc⟩
    · split at hStep
      · have ⟨hOv, hStep⟩ := ite_err_eq_ok hStep
        injection hStep with hs'; subst hs'; exact ⟨hSafe, hSolv, by dsimp only; omega⟩
      · injection hStep with hs'; subst hs'; exact ⟨hSafe, hSolv, hAcc⟩
  | harvestFromMasterChef minted =>
    unfold stepReward at hStep; injection hStep with hs'; subst hs'; exact ⟨hSafe, hSolv, hAcc⟩
  | harvest caller to =>
    unfold stepReward at hStep; dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hSafe, hSolv, hAcc⟩
  | withdrawAndHarvest caller to amount =>
    unfold stepReward at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hSafe, by dsimp only; omega, hAcc⟩

/-- **(a) Staked LP Conservation (`sushiswap_lp_solvency_inductive`, Wrapper-Free Composition)**:
    `compose2_inductive_invariant` proves `actualLpBal ≥ lpSupply` and `accSushiPerShare ≤ UINT128_MAX`
    across arbitrary interleavings of `stepStake` and `stepReward` whenever `isSafeErc20 lpToken`. -/
theorem sushiswap_lp_solvency_inductive :
    ∀ s, Reachable sushiSystem s → GlobalInv s :=
  compose2_inductive_invariant initSushi GlobalInv stepStake stepReward
    (fun _ h => h) stepStake_preserves_inv stepReward_preserves_inv

/-! ### 5. Real Seam Counterexample: Fee-on-Transfer & Rebasing LP Short-Delivery (`MasterChefV2.sol:215,224,247`) -/

def specFotLp : TokenSpec := { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }

/-- **(b) Real Seam / Counterexample Theorem (`MasterChefV2.sol:215,224,247`)**:
    (1) A 1% FoT LP token (`feeBps = 100`) delivers `9900 < 10000`, breaking `actualLpBal ≥ lpSupply`
        and making full `withdraw(10000)` revert `"BoringERC20: Transfer failed"`;
    (2) A rebasing LP token (`specStEth`) delivers `9999 < 10000` (1-wei rounding loss), breaking
        `actualLpBal ≥ lpSupply` and blocking full `emergencyWithdraw`. -/
theorem counterexample_sushiswap_fot_lp_shortfall_seam :
    (∃ s0 s1 : SushiWorld,
      s0.lpToken = specFotLp ∧ s0.actualLpBal = s0.lpSupply ∧
      stepStake s0 (.deposit (addr 1) (addr 1) 10000) = .ok s1 ∧
      s1.actualLpBal < s1.lpSupply ∧
      stepStake s1 (.withdraw (addr 1) (addr 1) 10000) = .error (.Revert "BoringERC20: Transfer failed")) ∧
    (∃ r0 r1 : SushiWorld,
      r0.lpToken = specStEth ∧ r0.actualLpBal = r0.lpSupply ∧
      stepStake r0 (.deposit (addr 1) (addr 1) 10000) = .ok r1 ∧
      r1.actualLpBal < r1.lpSupply ∧
      stepStake r1 (.emergencyWithdraw (addr 1) (addr 1)) = .error (.Revert "BoringERC20: Transfer failed")) := by
  constructor
  · let s0 : SushiWorld :=
      { lpSupply := 0, actualLpBal := 0, accSushiPerShare := 0, lastRewardBlock := 100,
        allocPoint := 100, totalAllocPoint := 100, rewardPoolBal := 0, userAmount := fun _ => 0,
        userRewardDebt := fun _ => 0, userLpBal := updNat (fun _ => 0) (addr 1) 10000,
        userSushiBal := fun _ => 0, lpToken := specFotLp }
    let s1 : SushiWorld :=
      { s0 with lpSupply := 10000, actualLpBal := 9900, userAmount := updNat s0.userAmount (addr 1) 10000,
                userRewardDebt := updInt s0.userRewardDebt (addr 1) 0, userLpBal := updNat s0.userLpBal (addr 1) 0 }
    refine ⟨s0, s1, rfl, rfl, by simp [stepStake, s0, s1, specFotLp, deliveredAmount, updNat], by decide,
            by simp [stepStake, s1, updNat]⟩
  · let r0 : SushiWorld :=
      { lpSupply := 0, actualLpBal := 0, accSushiPerShare := 0, lastRewardBlock := 100,
        allocPoint := 100, totalAllocPoint := 100, rewardPoolBal := 0, userAmount := fun _ => 0,
        userRewardDebt := fun _ => 0, userLpBal := updNat (fun _ => 0) (addr 1) 10000,
        userSushiBal := fun _ => 0, lpToken := specStEth }
    let r1 : SushiWorld :=
      { r0 with lpSupply := 10000, actualLpBal := 9999, userAmount := updNat r0.userAmount (addr 1) 10000,
                userRewardDebt := updInt r0.userRewardDebt (addr 1) 0, userLpBal := updNat r0.userLpBal (addr 1) 0 }
    refine ⟨r0, r1, rfl, rfl, by simp [stepStake, r0, r1, specStEth, deliveredAmount, updNat], by decide,
            by simp [stepStake, r1, updNat]⟩

end Evm.Protocols.SushiSwap
