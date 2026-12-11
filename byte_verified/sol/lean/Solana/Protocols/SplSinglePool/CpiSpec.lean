/-
  Solana/Protocols/SplSinglePool/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for SPL Single-Validator Stake Pool (`spl-single-pool` v6.0.1).

  Provides:
    1. Content-addressed `FeatureSet` pinning (`FeatureSet.v2`, Solana 4.1 / BPF Stake 5.1)
    2. Pool Mint `TokenRiskProfile` classification (`RiskTier.tier0Safe` — classic SPL Token,
       `freeze_authority = None`, `processor.rs:708-714`)
    3. Caller-facing CPI Hoare specs (`ReplenishPool`, `DepositStake`, `DepositSol`, `WithdrawStake`)
       with exact invariant preservation, value conservation, and frame conditions
    4. Re-exported Law III liveness counterexamples for downstream integrators
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplSinglePool.Global

namespace Solana.Protocols.SplSinglePool.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.SplSinglePool

/-- Pinned target `FeatureSet` for `spl-single-pool` v6.0.1 (`solana-program` 3.x/4.x, SBPFv2). -/
def SPL_SINGLE_POOL_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Pool Mint Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (Pool Mint is `RiskTier.tier0Safe`)**:
  `InitializePool` (`processor.rs:632, 708-714`) initializes the pool mint exclusively under
  classic SPL Token (`spl_token::id()`) with `freeze_authority = None`, making `spl-single-pool`
  LSTs `Tier0_Safe` (immune to Token-2022 `TransferFee`, `TransferHook`, `PermanentDelegate`).
-/
theorem singlePool_mint_is_tier0_safe (poolMint : Mint)
    (hKind : poolMint.programKind = .splToken) (hFreeze : poolMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint poolMint) = .tier0Safe ∧ isSafeMint poolMint ∧
    (classifyMint poolMint).hasTransferFee = false ∧ (classifyMint poolMint).hasTransferHook = false ∧
    (classifyMint poolMint).hasPermanentDelegate = false := by
  have hTier : RiskTier.ofProfile (classifyMint poolMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint poolMint hTier,
         by simp [classifyMint, hKind], by simp [classifyMint, hKind], by simp [classifyMint, hKind]⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

local macro "esplit" h:ident : tactic => `(tactic| (split at $h:ident; · cases $h:ident))

/-- **CPI Spec 1 (`ReplenishPool`)**: Preserves `SinglePoolInv`, conserves `poolNav` and
    `notionalSupply`, and leaves all user balances (`userLamports`, `userStake`, `userTokens`,
    `otherTokens`) bit-for-bit UNCHANGED. -/
theorem cpi_replenish_spec {s s' : SinglePoolState}
    (hInv : SinglePoolInv s) (hOk : stepSinglePool s .replenishPool = .ok s') :
    SinglePoolInv s' ∧ poolNav s' = poolNav s ∧ notionalSupply s' = notionalSupply s ∧
    s'.userLamports = s.userLamports ∧ s'.userStake = s.userStake ∧
    s'.userTokens = s.userTokens ∧ s'.otherTokens = s.otherTokens := by
  have ⟨hInv', _, _, hNav, hSup, hL, hSt, hT, hO⟩ := stepReplenish_preserves hInv hOk
  exact ⟨hInv', hNav, hSup, hL, hSt, hT, hO⟩

/-- **CPI Spec 2 (`DepositStake`)**: Preserves `SinglePoolInv` and `userNetValue s' ≤ userNetValue s`;
    adds `stakeAdded` to `poolStakeLamports`, debits `userStake`, and leaves `onramp*`, `otherTokens`,
    and `userLamports` UNCHANGED. -/
theorem cpi_depositStake_spec {s s' : SinglePoolState} {stakeAdded : Nat}
    (hInv : SinglePoolInv s) (hOk : stepSinglePool s (.depositStake stakeAdded) = .ok s') :
    SinglePoolInv s' ∧ userNetValue s' ≤ userNetValue s ∧
    s'.poolStakeLamports = s.poolStakeLamports + stakeAdded ∧ s'.userStake = s.userStake - stakeAdded ∧
    s'.onrampLamports = s.onrampLamports ∧ s'.onrampDelegated = s.onrampDelegated ∧
    s'.onrampStatus = s.onrampStatus ∧ s'.otherTokens = s.otherTokens ∧ s'.userLamports = s.userLamports := by
  have ⟨hInv', hNoGain⟩ := stepSinglePool_inv_and_noGain s (.depositStake stakeAdded) s' hInv hOk
  unfold stepSinglePool at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  cases hCalc : calculateDepositAmount (notionalSupply s) (poolNav s) stakeAdded with
  | none => rw [hCalc] at hOk; cases hOk
  | some minted =>
    rw [hCalc] at hOk; dsimp only at hOk; esplit hOk
    injection hOk with hs'; subst hs'
    exact ⟨hInv', hNoGain trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`DepositSol`)**: Preserves `SinglePoolInv` and `userNetValue s' ≤ userNetValue s`;
    increases `poolNav` by `lamports` (including self-CPI `ReplenishPool`), debits `userLamports`,
    and leaves `userStake` and `otherTokens` UNCHANGED. -/
theorem cpi_depositSol_spec {s s' : SinglePoolState} {lamports : Nat}
    (hInv : SinglePoolInv s) (hOk : stepSinglePool s (.depositSol lamports) = .ok s') :
    SinglePoolInv s' ∧ userNetValue s' ≤ userNetValue s ∧
    poolNav s' = poolNav s + lamports ∧ s'.userLamports = s.userLamports - lamports ∧
    s'.userStake = s.userStake ∧ s'.otherTokens = s.otherTokens := by
  have ⟨hInv', hNoGain⟩ := stepSinglePool_inv_and_noGain s (.depositSol lamports) s' hInv hOk
  rcases hInv with ⟨hmd, hms, hOrL, hBody⟩
  unfold stepSinglePool at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  have hInit : s.initialized = true := by cases h : s.initialized <;> simp_all
  have ⟨hPsL, hPsD, hRatio⟩ := hBody hInit
  have hSupPos : notionalSupply s > 0 := by unfold notionalSupply PHANTOM_TOKEN_AMOUNT LAMPORTS_PER_SOL; omega
  cases hCalc : calculateDepositSolTokens (notionalSupply s) (poolNav s) lamports with
  | error _ => rw [hCalc] at hOk; cases hOk
  | ok minted =>
    rw [hCalc] at hOk; dsimp only at hOk; esplit hOk
    have ⟨hmLe, _⟩ := calcDepositSol_bounds hSupPos (by omega) hRatio hCalc
    let sMid : SinglePoolState := { s with
      onrampLamports := s.onrampLamports + lamports, mintSupply := s.mintSupply + minted,
      userTokens := s.userTokens + minted, userLamports := s.userLamports - lamports }
    have hMid : SinglePoolInv sMid :=
      ⟨hmd, by dsimp only [sMid]; omega, by dsimp only [sMid]; omega,
       fun _ => ⟨hPsL, hPsD, by unfold notionalSupply poolNav poolNetAssetValue at hRatio ⊢; dsimp only [sMid]; omega⟩⟩
    have ⟨_, _, _, hNavRep, _, hLRep, hStRep, _, hORep⟩ := stepReplenish_preserves hMid hOk
    have hNavMid : poolNav sMid = poolNav s + lamports := by unfold poolNav poolNetAssetValue; dsimp only [sMid]; omega
    exact ⟨hInv', hNoGain trivial, by rw [hNavRep, hNavMid], hLRep, hStRep, hORep⟩

/-- **CPI Spec 4 (`WithdrawStake`)**: Preserves `SinglePoolInv` and `userNetValue s' ≤ userNetValue s`;
    burns `tokenAmount` from `mintSupply` & `userTokens`, and leaves `onramp*`, `otherTokens`, and
    `userLamports` UNCHANGED. -/
theorem cpi_withdrawStake_spec {s s' : SinglePoolState} {tokenAmount : Nat}
    (hInv : SinglePoolInv s) (hOk : stepSinglePool s (.withdrawStake tokenAmount) = .ok s') :
    SinglePoolInv s' ∧ userNetValue s' ≤ userNetValue s ∧
    s'.mintSupply = s.mintSupply - tokenAmount ∧ s'.userTokens = s.userTokens - tokenAmount ∧
    s'.onrampLamports = s.onrampLamports ∧ s'.onrampDelegated = s.onrampDelegated ∧
    s'.onrampStatus = s.onrampStatus ∧ s'.otherTokens = s.otherTokens ∧ s'.userLamports = s.userLamports := by
  have ⟨hInv', hNoGain⟩ := stepSinglePool_inv_and_noGain s (.withdrawStake tokenAmount) s' hInv hOk
  unfold stepSinglePool at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk
  cases hInact : (s.poolStakeStatus == StakeStatus.inactive) <;>
  · simp only [hInact, Bool.false_eq_true, ↓reduceIte] at hOk; esplit hOk
    cases hCalc : calculateWithdrawAmount (notionalSupply s) (poolNav s) tokenAmount with
    | none => rw [hCalc] at hOk; cases hOk
    | some stakeOut =>
      rw [hCalc] at hOk; dsimp only at hOk
      esplit hOk; esplit hOk; esplit hOk; esplit hOk
      injection hOk with hs'; subst hs'
      exact ⟨hInv', hNoGain trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Re-Exported Liveness Caveats for Downstream Integrators -/

/-- Re-export: On-ramp NAV coupling can cause `WithdrawStake` to revert with `WithdrawalTooLarge (10)`. -/
theorem integrator_caveat_onramp_nav :
    let s : SinglePoolState := {
      initialized := true, onrampInitialized := true, poolStakeLamports := 11_002_282_880,
      poolStakeDelegated := 11_000_000_000, poolStakeRent := 2_282_880, poolStakeStatus := .fullyActive,
      onrampLamports := 502_282_880, onrampDelegated := 0, onrampRent := 2_282_880, onrampStatus := .inactive,
      mintSupply := 10_000_000_000, minDelegation := LAMPORTS_PER_SOL,
      userTokens := 10_000_000_000, otherTokens := 0, userLamports := 0, userStake := 0 }
    SinglePoolInv s ∧ stepSinglePool s .replenishPool = .ok s ∧
    stepSinglePool s (.withdrawStake s.userTokens) = .error (.ProgramError 10) :=
  counterexample_onramp_nav_traps_withdrawal

/-- Re-export: Sub-minimum-delegation `DepositSol` positions cannot exit via `WithdrawStake` (`WithdrawalTooSmall (9)`). -/
theorem integrator_caveat_small_deposit_sol :
    let s : SinglePoolState := {
      initialized := true, onrampInitialized := true, poolStakeLamports := 10_002_282_880,
      poolStakeDelegated := 10_000_000_000, poolStakeRent := 2_282_880, poolStakeStatus := .fullyActive,
      onrampLamports := 2_282_880, onrampDelegated := 0, onrampRent := 2_282_880, onrampStatus := .inactive,
      mintSupply := 9_000_000_000, minDelegation := LAMPORTS_PER_SOL,
      userTokens := 0, otherTokens := 9_000_000_000, userLamports := 10_000, userStake := 0 }
    ∃ s', stepSinglePool s (.depositSol 10_000) = .ok s' ∧ s'.userTokens = 9_900 ∧
      stepSinglePool s' (.withdrawStake s'.userTokens) = .error (.ProgramError 9) :=
  counterexample_small_deposit_sol_withdrawal_lockout

end Solana.Protocols.SplSinglePool.CpiSpec
