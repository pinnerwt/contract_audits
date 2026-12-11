/-
  Solana/Protocols/SplSinglePool/Global.lean — First-Principles Formal Verification
  of SPL Single-Validator Stake Pool (`spl-single-pool` v6.0.1, SVSPxpvHdN29nkVg9rPapPNDddN5DipNLRUFhyjFThE).
  1:1 verbatim formalization of `lib.rs:22-35`, `state.rs:12-62`, `processor.rs:59-1697`:
    - Law I (`NoRiskFreeExtraction`): PROVED unconditionally across all permissionless actions
    - Law II (`GlobalVaultSolvency`): PROVED unconditionally in every reachable state
    - Law III (`VaultLiveness`):
        * VIOLATED (Counterexample 1): On-ramp NAV coupling traps withdrawals (`WithdrawalTooLarge`, `processor.rs:59-79, 914-935, 1194-1261`)
        * VIOLATED (Counterexample 2): Sub-minimum-delegation `DepositSol` lockout (`WithdrawalTooSmall`, `processor.rs:1252-1254, 1649-1660`)
        * PROVED conditionally when `onramp` is empty, `poolStake` is fully delegated, and claim ≥ `minDelegation`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.SplSinglePool
open Solana.Runtime Solana.Ecosystem.FirstPrinciples
def LAMPORTS_PER_SOL : Nat := 1_000_000_000
def PHANTOM_TOKEN_AMOUNT : Nat := LAMPORTS_PER_SOL  -- `lib.rs:33`
def DEPOSIT_SOL_FEE_BPS : Nat := 100                -- `lib.rs:22`
def MAX_BPS : Nat := 10_000                         -- `lib.rs:23`
def U64_MAX : Nat := 18_446_744_073_709_551_615
/-! ### 1. Exact Pool Math (`processor.rs:59-113, 1643-1660`) -/
def poolNetAssetValue (psL psR orL orR : Nat) : Nat := (psL - psR) + (orL - orR)
def calculateDepositAmount (preSup preNav amt : Nat) : Option Nat :=
  if preNav > 0 && preSup > 0 then
    let r := (amt * preSup) / preNav; if r ≤ U64_MAX then some r else none
  else some amt
def calculateWithdrawAmount (preSup preNav burn : Nat) : Option Nat :=
  let num := burn * preNav
  if num ≥ preSup && preSup > 0 then
    let r := num / preSup; if r ≤ U64_MAX then some r else none
  else some 0
def calculateDepositSolTokens (preSup preNav amt : Nat) : RuntimeResult Nat :=
  match calculateDepositAmount preSup preNav amt with
  | none => .error (.ProgramError 14)
  | some raw =>
    if raw * DEPOSIT_SOL_FEE_BPS > U64_MAX then .error (.ProgramError 14)
    else let fee := (raw * DEPOSIT_SOL_FEE_BPS) / MAX_BPS
         if fee == 0 then .error (.ProgramError 8) else .ok (raw - fee)
/-! ### 2. Pure-Nat Floor-Rounding No-Arbitrage Lemmas -/
private theorem nat_div_lt_succ_mul (a b : Nat) (hb : b > 0) : a < (a / b + 1) * b := by
  have h1 := Nat.div_add_mod a b; have h2 := Nat.mod_lt a hb
  have h3 : (a / b + 1) * b = b * (a / b) + b := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega
private theorem div_le_self_of_le {a b c : Nat} (hc : c > 0) (hab : b ≤ c) : (a * b) / c ≤ a := by
  have h1 := Nat.mul_le_mul_left a hab
  have h2 : a * b < c * (a + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm c a]; omega
  have h3 := Nat.div_lt_of_lt_mul h2; omega
theorem deposit_claim_no_gain {u S N d m : Nat} (hS : S > 0) (hu : u ≤ S) (hm : m * N ≤ d * S) :
    ((u + m) * (N + d)) / (S + m) ≤ d + (u * N) / S := by
  have hSm : S + m > 0 := by omega
  have hMul : S * ((u + m) * (N + d)) ≤ (d * S + u * N) * (S + m) := by
    have h1 := Nat.mul_le_mul_left (S - u) hm; have hSu := Nat.sub_add_cancel hu
    have hEq : S * ((u + m) * (N + d)) + (S - u) * (d * S) = (d * S + u * N) * (S + m) + (S - u) * (m * N) := by grind
    omega
  have hDivLt := nat_div_lt_succ_mul (u * N) S hS
  have h2 : d * S + u * N < S * (d + u * N / S + 1) := by have : S * (d + u * N / S + 1) = d * S + (u * N / S + 1) * S := (by grind); omega
  have h3 : (d * S + u * N) * (S + m) < S * ((d + u * N / S + 1) * (S + m)) := by have := Nat.mul_lt_mul_of_pos_right h2 hSm; rwa [Nat.mul_assoc] at this
  have hCancel : (u + m) * (N + d) < (S + m) * (d + u * N / S + 1) := by
    have h4 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hMul h3); rw [Nat.mul_comm (S + m)]; exact h4
  have hDiv := Nat.div_lt_of_lt_mul hCancel; omega
theorem withdraw_claim_no_gain {u S N t w : Nat}
    (hS : S > 0) (hu : u ≤ S) (ht : t ≤ u) (hSt : S - t > 0) (hw : w * S ≤ t * N) (hwN : w ≤ N) :
    w + ((u - t) * (N - w)) / (S - t) ≤ (u * N) / S := by
  have hwLe : w ≤ (u * N) / S := (Nat.le_div_iff_mul_le hS).mpr (Nat.le_trans hw (Nat.mul_le_mul_right N ht))
  have hMul : S * (w * (S - t) + (u - t) * (N - w)) ≤ u * N * (S - t) := by
    have h1 := Nat.mul_le_mul_left (S - u) hw; have hSu := Nat.sub_add_cancel hu
    have hUt := Nat.sub_add_cancel ht; have hNw := Nat.sub_add_cancel hwN; have hStEq := Nat.sub_add_cancel (Nat.le_trans ht hu)
    have hEq : S * (w * (S - t) + (u - t) * (N - w)) + (S - u) * (t * N) = u * N * (S - t) + (S - u) * (w * S) := by grind
    omega
  have hDivLt := nat_div_lt_succ_mul (u * N) S hS
  have h3 : u * N * (S - t) < S * ((u * N / S + 1) * (S - t)) := by
    have := Nat.mul_lt_mul_of_pos_right hDivLt hSt; have hEq : (u * N / S + 1) * S * (S - t) = S * ((u * N / S + 1) * (S - t)) := (by grind); omega
  have hCancel := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hMul h3)
  have hRem : (u - t) * (N - w) < (S - t) * (u * N / S - w + 1) := by
    have hW : w + (u * N / S - w + 1) = u * N / S + 1 := by omega
    have hEq : (u * N / S + 1) * (S - t) = w * (S - t) + (S - t) * (u * N / S - w + 1) := (by grind); omega
  have hDiv := Nat.div_lt_of_lt_mul hRem; omega
theorem withdraw_preserves_ratio {S N t w : Nat}
    (hS : S > 0) (hSN : S ≤ N) (ht : t < S) (hw : w * S ≤ t * N) : S - t ≤ N - w := by
  have hSt := Nat.sub_add_cancel (Nat.le_of_lt ht)
  have hwN : w ≤ N := by
    have h1 : w * S ≤ N * S := by have h0 := Nat.le_trans hw (Nat.mul_le_mul_right N (Nat.le_of_lt ht)); rw [Nat.mul_comm N S]; exact h0
    exact Nat.le_of_mul_le_mul_right h1 hS
  have hNw := Nat.sub_add_cancel hwN
  have hProd : (S - t) * S ≤ (N - w) * S := by
    have h1 := Nat.mul_le_mul_left (S - t) hSN; have hEq : (S - t) * N + t * N = (N - w) * S + w * S := (by grind); omega
  exact Nat.le_of_mul_le_mul_right hProd hS
private theorem calcDeposit_bounds {S N d m : Nat} (hS : S > 0) (hN : N > 0) (hSN : S ≤ N)
    (h : calculateDepositAmount S N d = some m) : m ≤ d ∧ m * N ≤ d * S := by
  unfold calculateDepositAmount at h; have hc : (N > 0 && S > 0) = true := by simp [hN, hS]
  simp only [hc, ↓reduceIte] at h; split at h
  · injection h with hm; subst hm; exact ⟨div_le_self_of_le hN hSN, Nat.div_mul_le_self _ _⟩
  · cases h
theorem calcDepositSol_bounds {S N d m : Nat} (hS : S > 0) (hN : N > 0) (hSN : S ≤ N)
    (h : calculateDepositSolTokens S N d = .ok m) : m ≤ d ∧ m * N ≤ d * S := by
  unfold calculateDepositSolTokens at h
  cases hc : calculateDepositAmount S N d with
  | none => rw [hc] at h; cases h
  | some raw =>
    rw [hc] at h; dsimp only at h; have ⟨hRawLe, hRawMul⟩ := calcDeposit_bounds hS hN hSN hc
    split at h; · cases h
    split at h; · cases h
    injection h with hm; subst hm
    exact ⟨Nat.le_trans (Nat.sub_le _ _) hRawLe, Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hRawMul⟩
private theorem calcWithdraw_bounds {S N t w : Nat} (hw0 : w > 0)
    (h : calculateWithdrawAmount S N t = some w) : w * S ≤ t * N := by
  unfold calculateWithdrawAmount at h; dsimp only at h; split at h
  · split at h; · injection h with hw; subst hw; exact Nat.div_mul_le_self _ _
    · cases h
  · injection h with hw; omega
/-! ### 3. Protocol State & Verbatim Transition System (`processor.rs:601-1697`) -/
inductive StakeStatus where | inactive | activating | fullyActive | deactivating
  deriving DecidableEq, Repr
structure SinglePoolState where
  initialized        : Bool
  onrampInitialized  : Bool
  poolStakeLamports  : Nat
  poolStakeDelegated : Nat
  poolStakeRent      : Nat
  poolStakeStatus    : StakeStatus
  onrampLamports     : Nat
  onrampDelegated    : Nat
  onrampRent         : Nat
  onrampStatus       : StakeStatus
  mintSupply         : Nat
  minDelegation      : Nat
  userTokens         : Nat
  otherTokens        : Nat
  userLamports       : Nat
  userStake          : Nat
  deriving DecidableEq, Repr
def notionalSupply (s : SinglePoolState) : Nat := s.mintSupply + PHANTOM_TOKEN_AMOUNT
def poolNav (s : SinglePoolState) : Nat :=
  poolNetAssetValue s.poolStakeLamports s.poolStakeRent s.onrampLamports s.onrampRent
def userClaim (s : SinglePoolState) : Nat :=
  if s.initialized then (s.userTokens * poolNav s) / notionalSupply s else 0
def userNetValue (s : SinglePoolState) : Nat := s.userLamports + s.userStake + userClaim s
inductive SinglePoolAction where
  | initializePool (seedStake : Nat) | initializePoolOnRamp | replenishPool
  | depositStake (stakeAdded : Nat) | depositSol (lamports : Nat)
  | withdrawStake (tokenAmount : Nat) | accrueRewards (rewardLamports : Nat) | advanceEpoch
  deriving DecidableEq, Repr
def isPermissionlessAction : SinglePoolAction → Prop
  | .accrueRewards _ => False | .advanceEpoch => False | _ => True
def stepReplenish (s : SinglePoolState) : RuntimeResult SinglePoolState :=
  if !s.initialized then .error (.ProgramError 0)
  else if !s.onrampInitialized then .error (.ProgramError 21)
  else if s.poolStakeStatus == .deactivating || s.poolStakeStatus == .inactive then
    .ok { s with poolStakeStatus := .activating }
  else if s.poolStakeStatus == .fullyActive then
    let poolExcess := s.poolStakeLamports - s.poolStakeDelegated - s.poolStakeRent
    let moveAmt := if s.onrampStatus == .fullyActive && s.onrampDelegated > 0 then s.onrampDelegated else 0
    let psL := s.poolStakeLamports + moveAmt - poolExcess
    let psD := s.poolStakeDelegated + moveAmt
    let orL := s.onrampLamports - moveAmt + poolExcess
    let orD1 := if moveAmt > 0 then 0 else s.onrampDelegated
    let orSt1 := if moveAmt > 0 then StakeStatus.inactive else s.onrampStatus
    let orNonRent := orL - s.onrampRent
    let delegateNow :=
      (s.onrampStatus == .activating && s.onrampDelegated > 0 && orNonRent ≥ s.minDelegation && orNonRent > s.onrampDelegated) ||
      (orSt1 == .inactive && orNonRent ≥ s.minDelegation)
    .ok { s with
      poolStakeLamports := psL, poolStakeDelegated := psD, onrampLamports := orL,
      onrampDelegated := if delegateNow then orNonRent else orD1,
      onrampStatus := if delegateNow then .activating else orSt1 }
  else .ok s
def stepSinglePool (s : SinglePoolState) (a : SinglePoolAction) : RuntimeResult SinglePoolState :=
  match a with
  | .initializePool seedStake =>
    if s.initialized then .error (.ProgramError 19)
    else if seedStake < max s.minDelegation LAMPORTS_PER_SOL then .error (.ProgramError 17)
    else if s.userLamports < seedStake then .error (.ProgramError 17)
    else .ok { s with
      initialized := true, poolStakeLamports := s.poolStakeRent + seedStake,
      poolStakeDelegated := seedStake, poolStakeStatus := .activating,
      mintSupply := 0, userTokens := 0, otherTokens := 0, userLamports := s.userLamports - seedStake }
  | .initializePoolOnRamp =>
    if !s.initialized then .error (.ProgramError 0)
    else if s.onrampInitialized then .error (.ProgramError 19)
    else if s.onrampLamports < s.onrampRent then .error (.ProgramError 17)
    else .ok { s with onrampInitialized := true, onrampDelegated := 0, onrampStatus := .inactive }
  | .replenishPool => stepReplenish s
  | .depositStake stakeAdded =>
    if !s.initialized then .error (.ProgramError 0)
    else if !s.onrampInitialized then .error (.ProgramError 21)
    else if s.poolStakeStatus != .fullyActive && s.poolStakeStatus != .activating then .error (.ProgramError 22)
    else if stakeAdded == 0 then .error (.ProgramError 8)
    else if s.userStake < stakeAdded then .error (.ProgramError 8)
    else match calculateDepositAmount (notionalSupply s) (poolNav s) stakeAdded with
      | none => .error (.ProgramError 14)
      | some minted =>
        if minted == 0 then .error (.ProgramError 8)
        else .ok { s with
          poolStakeLamports := s.poolStakeLamports + stakeAdded, poolStakeDelegated := s.poolStakeDelegated + stakeAdded,
          mintSupply := s.mintSupply + minted, userTokens := s.userTokens + minted, userStake := s.userStake - stakeAdded }
  | .depositSol lamports =>
    if !s.initialized then .error (.ProgramError 0)
    else if !s.onrampInitialized then .error (.ProgramError 21)
    else if lamports == 0 then .error (.ProgramError 8)
    else if s.poolStakeStatus != .fullyActive then .error (.ProgramError 12)
    else if s.userLamports < lamports then .error (.ProgramError 24)
    else match calculateDepositSolTokens (notionalSupply s) (poolNav s) lamports with
      | .error e => .error e
      | .ok minted =>
        if minted == 0 then .error (.ProgramError 14)
        else stepReplenish { s with
          onrampLamports := s.onrampLamports + lamports, mintSupply := s.mintSupply + minted,
          userTokens := s.userTokens + minted, userLamports := s.userLamports - lamports }
  | .withdrawStake tokenAmount =>
    if !s.initialized then .error (.ProgramError 0)
    else if !s.onrampInitialized then .error (.ProgramError 21)
    else if tokenAmount == 0 then .error (.ProgramError 9)
    else if s.userTokens < tokenAmount then .error (.ProgramError 11)
    else
      let poolIsInactive := s.poolStakeStatus == .inactive
      let poolStakeVal := if poolIsInactive then s.poolStakeLamports - s.poolStakeRent else s.poolStakeDelegated
      let withdrawable := poolStakeVal - s.minDelegation
      if withdrawable == 0 then .error (.ProgramError 23)
      else match calculateWithdrawAmount (notionalSupply s) (poolNav s) tokenAmount with
        | none => .error (.ProgramError 14)
        | some stakeOut =>
          if stakeOut == 0 then .error (.ProgramError 9)
          else if stakeOut == s.poolStakeLamports then .error (.ProgramError 23)
          else if !poolIsInactive && stakeOut < s.minDelegation then .error (.ProgramError 9)
          else if stakeOut > withdrawable then .error (.ProgramError 10)
          else .ok { s with
            poolStakeLamports := s.poolStakeLamports - stakeOut,
            poolStakeDelegated := if poolIsInactive then min s.poolStakeDelegated (s.poolStakeLamports - stakeOut - s.poolStakeRent) else s.poolStakeDelegated - stakeOut,
            mintSupply := s.mintSupply - tokenAmount, userTokens := s.userTokens - tokenAmount, userStake := s.userStake + stakeOut }
  | .accrueRewards rewardLamports =>
    if !s.initialized || s.poolStakeStatus != .fullyActive then .error (.ProgramError 12)
    else .ok { s with poolStakeLamports := s.poolStakeLamports + rewardLamports, poolStakeDelegated := s.poolStakeDelegated + rewardLamports }
  | .advanceEpoch =>
    if !s.initialized then .error (.ProgramError 0)
    else .ok { s with
      poolStakeStatus := if s.poolStakeStatus == .activating then .fullyActive else s.poolStakeStatus,
      onrampStatus := if s.onrampStatus == .activating then .fullyActive else s.onrampStatus }
/-! ### 4. Inductive Invariant & Modular Preservation / No-Gain Proofs -/
def SinglePoolInv (s : SinglePoolState) : Prop :=
  s.minDelegation ≥ 1 ∧ s.mintSupply = s.userTokens + s.otherTokens ∧
  s.onrampLamports ≥ s.onrampRent + s.onrampDelegated ∧
  (s.initialized = true →
    s.poolStakeLamports ≥ s.poolStakeRent + s.poolStakeDelegated ∧ s.poolStakeDelegated ≥ s.minDelegation ∧
    notionalSupply s ≤ poolNav s)
def SinglePoolInit (s : SinglePoolState) : Prop :=
  s.initialized = false ∧ s.onrampInitialized = false ∧ s.minDelegation ≥ 1 ∧
  s.mintSupply = 0 ∧ s.userTokens = 0 ∧ s.otherTokens = 0 ∧ s.poolStakeDelegated = 0 ∧
  s.onrampDelegated = 0 ∧ s.poolStakeLamports = s.poolStakeRent ∧ s.onrampLamports = s.onrampRent
theorem init_implies_inv {s : SinglePoolState} (h : SinglePoolInit s) : SinglePoolInv s := by
  rcases h with ⟨hi, _, hmd, hms, hut, hot, _, hod, _, hor⟩
  exact ⟨hmd, by omega, by omega, fun hT => by rw [hi] at hT; cases hT⟩
local macro "esplit" h:ident : tactic => `(tactic| (split at $h:ident; · cases $h:ident))
theorem stepReplenish_preserves {s s' : SinglePoolState}
    (hInv : SinglePoolInv s) (hOk : stepReplenish s = .ok s') :
    SinglePoolInv s' ∧ s.initialized = true ∧ s'.initialized = true ∧ poolNav s' = poolNav s ∧ notionalSupply s' = notionalSupply s ∧
    s'.userLamports = s.userLamports ∧ s'.userStake = s.userStake ∧ s'.userTokens = s.userTokens ∧ s'.otherTokens = s.otherTokens := by
  rcases hInv with ⟨hmd, hms, hOrL, hBody⟩; unfold stepReplenish at hOk; dsimp only at hOk
  esplit hOk; esplit hOk
  have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
  have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
  split at hOk
  · injection hOk with hs'; subst hs'; exact ⟨⟨hmd, hms, hOrL, fun _ => ⟨hPsL, hPsD, hRatio⟩⟩, hInit, hInit, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at hOk
    · injection hOk with hs'
      have hNavEq : poolNav s' = poolNav s := by subst hs'; unfold poolNav poolNetAssetValue; dsimp only; split <;> omega
      refine ⟨⟨by subst hs'; exact hmd, by subst hs'; exact hms,
        by subst hs'; dsimp only; split <;> (try split) <;> (try split) <;> omega,
        fun _ => ⟨by subst hs'; dsimp only; split <;> omega, by subst hs'; dsimp only; split <;> omega,
        by rw [hNavEq]; subst hs'; exact hRatio⟩⟩, hInit, by subst hs'; exact hInit, hNavEq,
        by subst hs'; rfl, by subst hs'; rfl, by subst hs'; rfl, by subst hs'; rfl, by subst hs'; rfl⟩
    · injection hOk with hs'; subst hs'; exact ⟨⟨hmd, hms, hOrL, fun _ => ⟨hPsL, hPsD, hRatio⟩⟩, hInit, hInit, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem withdrawStake_inv_noGain {s s' : SinglePoolState} {tokenAmount : Nat}
    (hInv : SinglePoolInv s) (hOk : stepSinglePool s (.withdrawStake tokenAmount) = .ok s') :
    SinglePoolInv s' ∧ userNetValue s' ≤ userNetValue s := by
  rcases hInv with ⟨hmd, hms, hOrL, hBody⟩; unfold stepSinglePool at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
  have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
  have hSupPos : notionalSupply s > 0 := by unfold notionalSupply PHANTOM_TOKEN_AMOUNT LAMPORTS_PER_SOL; omega
  cases hInact : (s.poolStakeStatus == StakeStatus.inactive) <;>
  · simp only [hInact, Bool.false_eq_true, ↓reduceIte] at hOk; esplit hOk
    cases hCalc : calculateWithdrawAmount (notionalSupply s) (poolNav s) tokenAmount with
    | none => rw [hCalc] at hOk; cases hOk
    | some stakeOut =>
      rw [hCalc] at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'
      have hOutPos : stakeOut > 0 := by cases h0 : stakeOut with | zero => simp_all | succ _ => omega
      have hwMul := calcWithdraw_bounds hOutPos hCalc
      have htLt : tokenAmount < notionalSupply s := by unfold notionalSupply PHANTOM_TOKEN_AMOUNT LAMPORTS_PER_SOL; omega
      have hRat' := withdraw_preserves_ratio hSupPos hRatio htLt hwMul
      have hwNav : stakeOut ≤ poolNav s := by unfold poolNav poolNetAssetValue; omega
      have hNavEq : poolNav s' = poolNav s - stakeOut := by subst hs'; unfold poolNav poolNetAssetValue; dsimp only; omega
      have hSupEq : notionalSupply s' = notionalSupply s - tokenAmount := by subst hs'; unfold notionalSupply; dsimp only; omega
      refine ⟨⟨by subst hs'; exact hmd, by subst hs'; dsimp only; omega, by subst hs'; exact hOrL, fun _ => ⟨by subst hs'; dsimp only; omega, by subst hs'; dsimp only; omega, by rw [hNavEq, hSupEq]; exact hRat'⟩⟩, ?_⟩
      have hGain := withdraw_claim_no_gain (u := s.userTokens) hSupPos (by unfold notionalSupply; omega) (by omega) (by omega) hwMul hwNav
      have hInit' : s'.initialized = true := by subst hs'; exact hInit
      unfold userNetValue userClaim; rw [hInit, hInit', hNavEq, hSupEq]; simp only [↓reduceIte]; subst hs'; dsimp only; omega
theorem stepSinglePool_inv_and_noGain (s : SinglePoolState) (a : SinglePoolAction) (s' : SinglePoolState)
    (hInv : SinglePoolInv s) (hOk : stepSinglePool s a = .ok s') :
    SinglePoolInv s' ∧ (isPermissionlessAction a → userNetValue s' ≤ userNetValue s) := by
  cases a with
  | withdrawStake tokenAmount => have ⟨h1, h2⟩ := withdrawStake_inv_noGain hInv hOk; exact ⟨h1, fun _ => h2⟩
  | initializePool seedStake =>
    rcases hInv with ⟨hmd, _, hOrL, _⟩; unfold stepSinglePool at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    exact ⟨⟨hmd, rfl, hOrL, fun _ => ⟨by dsimp only; omega, by dsimp only; omega, by unfold notionalSupply poolNav poolNetAssetValue PHANTOM_TOKEN_AMOUNT; dsimp only; omega⟩⟩, fun _ => by unfold userNetValue userClaim; simp; omega⟩
  | initializePoolOnRamp =>
    rcases hInv with ⟨hmd, hms, _, hBody⟩; unfold stepSinglePool at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
    have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
    exact ⟨⟨hmd, hms, by dsimp only; omega, fun _ => ⟨hPsL, hPsD, hRatio⟩⟩, fun _ => by unfold userNetValue userClaim poolNav poolNetAssetValue notionalSupply; simp [hInit]⟩
  | replenishPool =>
    have ⟨hInv', hInit, hInit', hNav, hSup, hL, hSt, hT, _⟩ := stepReplenish_preserves hInv hOk
    exact ⟨hInv', fun _ => by unfold userNetValue userClaim; rw [hInit, hInit', hNav, hSup, hL, hSt, hT]; exact Nat.le_refl _⟩
  | depositStake stakeAdded =>
    rcases hInv with ⟨hmd, hms, hOrL, hBody⟩; unfold stepSinglePool at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
    have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
    have hSupPos : notionalSupply s > 0 := by unfold notionalSupply PHANTOM_TOKEN_AMOUNT LAMPORTS_PER_SOL; omega
    cases hCalc : calculateDepositAmount (notionalSupply s) (poolNav s) stakeAdded with
    | none => rw [hCalc] at hOk; cases hOk
    | some minted =>
      rw [hCalc] at hOk; dsimp only at hOk; esplit hOk; injection hOk with hs'
      have ⟨hmLe, hmMul⟩ := calcDeposit_bounds hSupPos (by omega) hRatio hCalc
      have hNavEq : poolNav s' = poolNav s + stakeAdded := by subst hs'; unfold poolNav poolNetAssetValue; dsimp only; omega
      have hSupEq : notionalSupply s' = notionalSupply s + minted := by subst hs'; unfold notionalSupply; dsimp only; omega
      refine ⟨⟨by subst hs'; exact hmd, by subst hs'; dsimp only; omega, by subst hs'; exact hOrL, fun _ => ⟨by subst hs'; dsimp only; omega, by subst hs'; dsimp only; omega, by rw [hNavEq, hSupEq]; omega⟩⟩, fun _ => ?_⟩
      have hGain := deposit_claim_no_gain (u := s.userTokens) hSupPos (by unfold notionalSupply; omega) hmMul
      have hInit' : s'.initialized = true := by subst hs'; exact hInit
      unfold userNetValue userClaim; rw [hInit, hInit', hNavEq, hSupEq]; simp only [↓reduceIte]; subst hs'; dsimp only; omega
  | depositSol lamports =>
    rcases hInv with ⟨hmd, hms, hOrL, hBody⟩; unfold stepSinglePool at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
    have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
    have hSupPos : notionalSupply s > 0 := by unfold notionalSupply PHANTOM_TOKEN_AMOUNT LAMPORTS_PER_SOL; omega
    cases hCalc : calculateDepositSolTokens (notionalSupply s) (poolNav s) lamports with
    | error _ => rw [hCalc] at hOk; cases hOk
    | ok minted =>
      rw [hCalc] at hOk; dsimp only at hOk; esplit hOk
      have ⟨hmLe, hmMul⟩ := calcDepositSol_bounds hSupPos (by omega) hRatio hCalc
      let sMid : SinglePoolState := { s with onrampLamports := s.onrampLamports + lamports, mintSupply := s.mintSupply + minted, userTokens := s.userTokens + minted, userLamports := s.userLamports - lamports }
      have hMid : SinglePoolInv sMid := ⟨hmd, by dsimp only [sMid]; omega, by dsimp only [sMid]; omega, fun _ => ⟨hPsL, hPsD, by unfold notionalSupply poolNav poolNetAssetValue at hRatio ⊢; dsimp only [sMid]; omega⟩⟩
      have ⟨hInv', _, hInit', hNavRep, hSupRep, hLRep, hStRep, hTRep, _⟩ := stepReplenish_preserves hMid hOk
      refine ⟨hInv', fun _ => ?_⟩
      have hGain := deposit_claim_no_gain (u := s.userTokens) hSupPos (by unfold notionalSupply; omega) hmMul
      have hNavMid : poolNav sMid = poolNav s + lamports := by unfold poolNav poolNetAssetValue; dsimp only [sMid]; omega
      have hSupMid : notionalSupply sMid = notionalSupply s + minted := by unfold notionalSupply; dsimp only [sMid]; omega
      unfold userNetValue userClaim; rw [hInit, hInit', hNavRep, hSupRep, hLRep, hStRep, hTRep, hNavMid, hSupMid]; simp only [↓reduceIte, sMid]; omega
  | accrueRewards rewardLamports =>
    rcases hInv with ⟨hmd, hms, hOrL, hBody⟩; unfold stepSinglePool at hOk; dsimp only at hOk; esplit hOk; injection hOk with hs'; subst hs'
    have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
    have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
    exact ⟨⟨hmd, hms, hOrL, fun _ => ⟨by dsimp only; omega, by dsimp only; omega, by unfold notionalSupply poolNav poolNetAssetValue at hRatio ⊢; dsimp only; omega⟩⟩, False.elim⟩
  | advanceEpoch =>
    rcases hInv with ⟨hmd, hms, hOrL, hBody⟩; unfold stepSinglePool at hOk; dsimp only at hOk; esplit hOk; injection hOk with hs'; subst hs'
    have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
    have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
    exact ⟨⟨hmd, hms, hOrL, fun _ => ⟨hPsL, hPsD, hRatio⟩⟩, False.elim⟩
theorem stepSinglePool_preserves_inv (s : SinglePoolState) (a : SinglePoolAction) (s' : SinglePoolState)
    (hInv : SinglePoolInv s) (hOk : stepSinglePool s a = .ok s') : SinglePoolInv s' :=
  (stepSinglePool_inv_and_noGain s a s' hInv hOk).1
/-! ### 5. Instantiation of the 3 Universal First-Principles Laws -/
def singlePoolSys : SolanaSystem SinglePoolState SinglePoolAction := { init := SinglePoolInit, step := stepSinglePool }
def singlePoolEco : DeFiEcosystem SinglePoolState SinglePoolAction :=
  { sys := singlePoolSys, isPermissionless := isPermissionlessAction, netValue := fun _ s => userNetValue s,
    vaultBal := fun s _ => if s.initialized then poolNav s else 0,
    vaultLiabilities := fun s _ => if s.initialized then userClaim s + (s.otherTokens * poolNav s) / notionalSupply s else 0,
    maturedClaim := fun _ _ s => userClaim s, receivedValue := fun _ s s' => s'.userStake - s.userStake }
/-- **LAW I (`NoRiskFreeExtraction`) — PROVED**. -/
theorem singlePool_noRiskFreeExtraction (attacker : Pubkey) : NoRiskFreeExtraction singlePoolEco attacker :=
  noRiskFreeExtraction_of_step singlePoolEco SinglePoolInv attacker
    (inductive_invariant singlePoolSys SinglePoolInv (fun _ => init_implies_inv) stepSinglePool_preserves_inv)
    stepSinglePool_preserves_inv (fun s a s' hInv hPerm hOk => (stepSinglePool_inv_and_noGain s a s' hInv hOk).2 hPerm)
/-- **LAW II (`GlobalVaultSolvency`) — PROVED**. -/
theorem singlePool_globalVaultSolvency : GlobalVaultSolvency singlePoolEco := by
  apply globalVaultSolvency_of_inv singlePoolEco SinglePoolInv (fun _ => init_implies_inv) stepSinglePool_preserves_inv
  intro s _ hInv; dsimp only [singlePoolEco]; split
  · rename_i hInit; rcases hInv with ⟨_, hms, _, _⟩
    have hSupPos : notionalSupply s > 0 := by unfold notionalSupply PHANTOM_TOKEN_AMOUNT LAMPORTS_PER_SOL; omega
    unfold userClaim; simp only [hInit, ↓reduceIte]
    have hSum : (s.userTokens * poolNav s) / notionalSupply s + (s.otherTokens * poolNav s) / notionalSupply s ≤
                ((s.userTokens + s.otherTokens) * poolNav s) / notionalSupply s := by
      have h1 := Nat.div_mul_le_self (s.userTokens * poolNav s) (notionalSupply s)
      have h2 := Nat.div_mul_le_self (s.otherTokens * poolNav s) (notionalSupply s)
      exact (Nat.le_div_iff_mul_le hSupPos).mpr (by rw [Nat.add_mul, Nat.add_mul]; omega)
    have hTot : ((s.userTokens + s.otherTokens) * poolNav s) / notionalSupply s ≤ poolNav s := by
      rw [Nat.mul_comm]; exact div_le_self_of_le hSupPos (by unfold notionalSupply; omega)
    omega
  · exact Nat.le_refl 0
/-! ### 6. Law III (`VaultLiveness`): 2 Concrete Counterexamples + Conditional Proof -/
theorem counterexample_onramp_nav_traps_withdrawal :
    let s : SinglePoolState := { initialized := true, onrampInitialized := true, poolStakeLamports := 11_002_282_880, poolStakeDelegated := 11_000_000_000, poolStakeRent := 2_282_880, poolStakeStatus := .fullyActive, onrampLamports := 502_282_880, onrampDelegated := 0, onrampRent := 2_282_880, onrampStatus := .inactive, mintSupply := 10_000_000_000, minDelegation := LAMPORTS_PER_SOL, userTokens := 10_000_000_000, otherTokens := 0, userLamports := 0, userStake := 0 }
    SinglePoolInv s ∧ stepSinglePool s .replenishPool = .ok s ∧ stepSinglePool s (.withdrawStake s.userTokens) = .error (.ProgramError 10) := by
  refine ⟨⟨by decide, by decide, by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩, ?_, ?_⟩
  · simp [stepSinglePool, stepReplenish, LAMPORTS_PER_SOL]
  · simp [stepSinglePool, calculateWithdrawAmount, notionalSupply, poolNav, poolNetAssetValue, PHANTOM_TOKEN_AMOUNT, LAMPORTS_PER_SOL, U64_MAX]
theorem counterexample_small_deposit_sol_withdrawal_lockout :
    let s : SinglePoolState := { initialized := true, onrampInitialized := true, poolStakeLamports := 10_002_282_880, poolStakeDelegated := 10_000_000_000, poolStakeRent := 2_282_880, poolStakeStatus := .fullyActive, onrampLamports := 2_282_880, onrampDelegated := 0, onrampRent := 2_282_880, onrampStatus := .inactive, mintSupply := 9_000_000_000, minDelegation := LAMPORTS_PER_SOL, userTokens := 0, otherTokens := 9_000_000_000, userLamports := 10_000, userStake := 0 }
    ∃ s', stepSinglePool s (.depositSol 10_000) = .ok s' ∧ s'.userTokens = 9_900 ∧ stepSinglePool s' (.withdrawStake s'.userTokens) = .error (.ProgramError 9) := by
  refine ⟨{ initialized := true, onrampInitialized := true, poolStakeLamports := 10_002_282_880, poolStakeDelegated := 10_000_000_000, poolStakeRent := 2_282_880, poolStakeStatus := .fullyActive, onrampLamports := 2_292_880, onrampDelegated := 0, onrampRent := 2_282_880, onrampStatus := .inactive, mintSupply := 9_000_009_900, minDelegation := LAMPORTS_PER_SOL, userTokens := 9_900, otherTokens := 9_000_000_000, userLamports := 0, userStake := 0 }, ?_, rfl, ?_⟩
  · simp [stepSinglePool, stepReplenish, calculateDepositSolTokens, calculateDepositAmount, notionalSupply, poolNav, poolNetAssetValue, PHANTOM_TOKEN_AMOUNT, LAMPORTS_PER_SOL, DEPOSIT_SOL_FEE_BPS, MAX_BPS, U64_MAX]
  · simp [stepSinglePool, calculateWithdrawAmount, notionalSupply, poolNav, poolNetAssetValue, PHANTOM_TOKEN_AMOUNT, LAMPORTS_PER_SOL, U64_MAX]
/-- **Conditional Law III (`VaultLiveness`) — PROVED**. -/
def SinglePoolLiquid (s : SinglePoolState) : Prop :=
  s.initialized = true ∧ s.onrampInitialized = true ∧ s.onrampLamports = s.onrampRent ∧
  s.poolStakeLamports = s.poolStakeRent + s.poolStakeDelegated ∧
  s.poolStakeDelegated ≤ U64_MAX ∧ s.minDelegation ≤ LAMPORTS_PER_SOL ∧ userClaim s ≥ s.minDelegation
theorem singlePool_conditional_liveness : VaultLiveness singlePoolEco SinglePoolLiquid := by
  apply vaultLiveness_of_inv singlePoolEco SinglePoolInv SinglePoolLiquid (fun _ => init_implies_inv) stepSinglePool_preserves_inv
  intro s _ _ hInv hLiq _; rcases hInv with ⟨hmd, hms, _, hBody⟩
  rcases hLiq with ⟨hInit, hOnr, hOrEmpty, hPsFull, hPsU64, hMinSol, hClaimMin⟩
  have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
  have hSupPos : notionalSupply s > 0 := by unfold notionalSupply PHANTOM_TOKEN_AMOUNT LAMPORTS_PER_SOL; omega
  have hNavEq : poolNav s = s.poolStakeDelegated := by unfold poolNav poolNetAssetValue; omega
  have hClaimEq : userClaim s = (s.userTokens * s.poolStakeDelegated) / notionalSupply s := by unfold userClaim; simp only [hInit, ↓reduceIte, hNavEq]
  have hUserPos : s.userTokens > 0 := by cases Nat.eq_zero_or_pos s.userTokens with | inl h0 => rw [h0] at hClaimEq; simp at hClaimEq; omega | inr hp => exact hp
  have hClaimLe : userClaim s ≤ s.poolStakeDelegated - s.minDelegation := by
    rw [hClaimEq]; have hRatD : notionalSupply s ≤ s.poolStakeDelegated := hNavEq ▸ hRatio
    have h1 := Nat.le_trans (Nat.mul_le_mul_right (notionalSupply s) hMinSol) (Nat.mul_le_mul_left PHANTOM_TOKEN_AMOUNT hRatD)
    have h2 : s.userTokens * s.poolStakeDelegated + PHANTOM_TOKEN_AMOUNT * s.poolStakeDelegated ≤ notionalSupply s * s.poolStakeDelegated := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by unfold notionalSupply; omega)
    have h3 : (s.poolStakeDelegated - s.minDelegation) * notionalSupply s + s.minDelegation * notionalSupply s = notionalSupply s * s.poolStakeDelegated := by rw [← Nat.add_mul, Nat.sub_add_cancel hPsD, Nat.mul_comm]
    have hLt : s.userTokens * s.poolStakeDelegated < notionalSupply s * (s.poolStakeDelegated - s.minDelegation + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (notionalSupply s)]; omega
    have := Nat.div_lt_of_lt_mul hLt; omega
  have hCalc : calculateWithdrawAmount (notionalSupply s) (poolNav s) s.userTokens = some (userClaim s) := by
    unfold calculateWithdrawAmount; dsimp only; rw [hNavEq]
    have hNumGe : s.userTokens * s.poolStakeDelegated ≥ notionalSupply s := by
      have h1 := Nat.div_mul_le_self (s.userTokens * s.poolStakeDelegated) (notionalSupply s); rw [← hClaimEq] at h1
      have h2 := Nat.mul_le_mul_right (notionalSupply s) (by omega : 1 ≤ userClaim s); omega
    have hLeU64 : (s.userTokens * s.poolStakeDelegated) / notionalSupply s ≤ U64_MAX := by rw [← hClaimEq]; omega
    simp [hNumGe, hSupPos, hLeU64, hClaimEq]
  let s' : SinglePoolState := { s with
    poolStakeLamports := s.poolStakeLamports - userClaim s,
    poolStakeDelegated := if (s.poolStakeStatus == StakeStatus.inactive) = true then min s.poolStakeDelegated (s.poolStakeLamports - userClaim s - s.poolStakeRent) else s.poolStakeDelegated - userClaim s,
    mintSupply := s.mintSupply - s.userTokens, userTokens := 0, userStake := s.userStake + userClaim s }
  refine ⟨.withdrawStake s.userTokens, s', trivial, ?_, by simp only [singlePoolEco, s']; omega⟩
  dsimp only [singlePoolEco, singlePoolSys]; unfold stepSinglePool; dsimp only
  rw [hInit, hOnr, hCalc]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, s']
  cases s.poolStakeStatus <;> (simp [hInit, hOnr]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; first | (rw [ite_eq_right (by omega), ite_eq_right (by omega)]) | (rw [ite_eq_right (by omega)]))
end Solana.Protocols.SplSinglePool
