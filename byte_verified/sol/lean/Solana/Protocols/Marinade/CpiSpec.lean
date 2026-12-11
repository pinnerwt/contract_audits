/-
  Solana/Protocols/Marinade/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol (aggregator, lending
  market, leveraged restaking vault, liquidator) that invokes Marinade Liquid Staking
  (`MarBmsSgKXdrN1egZf5sqe1TMai9K1rChYNDJgjq7aD`) via CPI:
    - `cpi_deposit_spec`
    - `cpi_liquid_unstake_spec`
    - `cpi_add_liquidity_spec`
    - `cpi_remove_liquidity_spec`
    - `cpi_order_unstake_spec`
    - `cpi_claim_spec`

  Every CPI spec provides:
    1. Caller Postcondition (`GlobalInv w'`, solvency & ticket non-replay)
    2. Frame Condition (non-interference: unrelated tickets, mints, and unrelated state fields
       are bit-for-bit UNCHANGED)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — BOTH `msol_mint` and `lp_mint`
       are provably `RiskTier.tier0Safe` & `SplToken.isSafeMint`, since Marinade binds
       legacy `anchor_spl::token::Token` and `initialize.rs:112,234` enforces `freeze_authority = none`)
    4. Content-Addressed Feature-Gate Pinning (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.Marinade.Global

namespace Solana.Protocols.Marinade.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.Marinade

/-- Pinned target `FeatureSet` for Marinade Liquid Staking (`MarBmsSgKXdrN1egZf5sqe1TMai9K1rChYNDJgjq7aD`). -/
def MARINADE_FEATURES : FeatureSet := FeatureSet.v2

/--
  **Token Risk Classification Theorem (`initialize.rs:112,234`, `TokenRiskProfile.lean`)**:
  Under `GlobalInv w`, BOTH `msol_mint` and `lp_mint` are classified as `RiskTier.tier0Safe`
  and satisfy `SplToken.isSafeMint` (zero transfer fee, zero transfer hook, zero permanent
  delegate, zero freeze authority).
-/
theorem marinade_mints_tier0_safe {w : MarinadeWorld} (hInv : GlobalInv w) :
    RiskTier.ofProfile (classifyMint w.msolMintInfo) = .tier0Safe ∧
    isSafeMint w.msolMintInfo ∧
    RiskTier.ofProfile (classifyMint w.lpMintInfo) = .tier0Safe ∧
    isSafeMint w.lpMintInfo := by
  have hmKind : w.msolMintInfo.programKind = .splToken := hInv.2.2.2.2.2.2.2.1
  have hmFrz  : w.msolMintInfo.freezeAuthority = none  := hInv.2.2.2.2.2.2.2.2.1
  have hlKind : w.lpMintInfo.programKind = .splToken   := hInv.2.2.2.2.2.2.2.2.2.1
  have hlFrz  : w.lpMintInfo.freezeAuthority = none    := hInv.2.2.2.2.2.2.2.2.2.2
  have hmTier : RiskTier.ofProfile (classifyMint w.msolMintInfo) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hmKind, hmFrz]
  have hlTier : RiskTier.ofProfile (classifyMint w.lpMintInfo) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hlKind, hlFrz]
  exact ⟨hmTier, tier0_implies_isSafeMint _ hmTier, hlTier, tier0_implies_isSafeMint _ hlTier⟩

/--
  **CPI Spec 1 (`cpi::deposit`)**:
  1. Preserves `GlobalInv w'`.
  2. Frame: all delayed-unstake tickets, LP mint supply, and `treasuryMsolAmount` are UNCHANGED.
  3. Monotonicity: `reserveLamports' ≥ reserveLamports` and `solLegLamports' ≥ solLegLamports`.
-/
theorem cpi_deposit_spec {w w' : MarinadeWorld} {lamports userSolBalance : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepDeposit w lamports userSolBalance = .ok w') :
    GlobalInv w' ∧
    w'.tickets = w.tickets ∧
    w'.lpMintRealSupply = w.lpMintRealSupply ∧
    w'.treasuryMsolAmount = w.treasuryMsolAmount ∧
    w'.reserveLamports ≥ w.reserveLamports ∧
    w'.solLegLamports ≥ w.solLegLamports := by
  have hG := stepDeposit_preserves_inv hInv hOk
  unfold stepDeposit at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  dsimp only at hOk
  cases h1 : w.state.calcMsolFromLamports (lamports - feeCentsApply w.state.depositSolFeeCents lamports) with
  | error e => rw [h1] at hOk; cases hOk
  | ok buyOrder =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : (if min buyOrder w.msolLegAmount > 0 then
                  if buyOrder == min buyOrder w.msolLegAmount then Except.ok lamports
                  else w.state.msolToSol (min buyOrder w.msolLegAmount)
                else Except.ok 0) with
    | error e => rw [h2] at hOk; cases hOk
    | ok solSwapped =>
      rw [h2] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      injection hOk with hw'; subst hw'
      exact ⟨hG, rfl, rfl, rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/--
  **CPI Spec 2 (`cpi::liquid_unstake`)**:
  1. Preserves `GlobalInv w'`.
  2. Frame: `state`, `reserveLamports`, `tickets`, `lpMintRealSupply`, and `msolMintRealSupply`
     are ALL bit-for-bit UNCHANGED.
  3. LiqPool solvency: `solLegLamports' ≥ state.rentExemptForTokenAcc`.
-/
theorem cpi_liquid_unstake_spec {w w' : MarinadeWorld} {msolAmount userMsolBalance : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepLiquidUnstake w msolAmount userMsolBalance = .ok w') :
    GlobalInv w' ∧
    w'.state = w.state ∧
    w'.reserveLamports = w.reserveLamports ∧
    w'.tickets = w.tickets ∧
    w'.lpMintRealSupply = w.lpMintRealSupply ∧
    w'.msolMintRealSupply = w.msolMintRealSupply ∧
    w'.solLegLamports ≥ w.state.rentExemptForTokenAcc := by
  have hG := stepLiquidUnstake_preserves_inv hInv hOk
  unfold stepLiquidUnstake at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  dsimp only at hOk
  cases h1 : w.state.msolToSol msolAmount with
  | error e => rw [h1] at hOk; cases hOk
  | ok ur =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : w.state.msolToSol (msolAmount - feeApply (if ur ≥ w.solLegLamports - w.state.rentExemptForTokenAcc then
                  w.state.liqPool.lpMaxFeeBp
                else w.state.liqPool.linearFee (w.solLegLamports - w.state.rentExemptForTokenAcc - ur)) msolAmount) with
    | error e => rw [h2] at hOk; cases hOk
    | ok wl =>
      rw [h2] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      injection hOk with hw'; subst hw'
      exact ⟨hG, rfl, rfl, rfl, rfl, rfl, hG.2.2.1⟩

/--
  **CPI Spec 3 (`cpi::add_liquidity`)**:
  1. Preserves `GlobalInv w'`.
  2. Frame: `reserveLamports`, `msolLegAmount`, `tickets`, and `msolMintRealSupply` are UNCHANGED.
-/
theorem cpi_add_liquidity_spec {w w' : MarinadeWorld} {lamports userSolBalance : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepAddLiquidity w lamports userSolBalance = .ok w') :
    GlobalInv w' ∧
    w'.reserveLamports = w.reserveLamports ∧
    w'.msolLegAmount = w.msolLegAmount ∧
    w'.tickets = w.tickets ∧
    w'.msolMintRealSupply = w.msolMintRealSupply := by
  have hG := stepAddLiquidity_preserves_inv hInv hOk
  unfold stepAddLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  dsimp only at hOk
  cases h1 : w.state.msolToSol w.msolLegAmount with
  | error e => rw [h1] at hOk; cases hOk
  | ok mv =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : sharesFromValue lamports (w.solLegLamports - w.state.rentExemptForTokenAcc + mv) w.lpMintRealSupply with
    | error e => rw [h2] at hOk; cases hOk
    | ok sh =>
      rw [h2] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      injection hOk with hw'; subst hw'
      exact ⟨hG, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 4 (`cpi::remove_liquidity`)**:
  1. Preserves `GlobalInv w'`.
  2. Frame: `reserveLamports`, `tickets`, and `msolMintRealSupply` are UNCHANGED.
  3. Solvency: `solLegLamports' ≥ state.rentExemptForTokenAcc`.
-/
theorem cpi_remove_liquidity_spec {w w' : MarinadeWorld} {tokens userLpBalance : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepRemoveLiquidity w tokens userLpBalance = .ok w') :
    GlobalInv w' ∧
    w'.reserveLamports = w.reserveLamports ∧
    w'.tickets = w.tickets ∧
    w'.msolMintRealSupply = w.msolMintRealSupply ∧
    w'.solLegLamports ≥ w.state.rentExemptForTokenAcc := by
  have hG := stepRemoveLiquidity_preserves_inv hInv hOk
  unfold stepRemoveLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  dsimp only at hOk
  have hLpLe : ¬(w.lpMintRealSupply > w.state.liqPool.lpSupply) := by
    have := hInv.2.2.2.2.2.1; omega
  simp only [hLpLe, ↓reduceIte] at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases h1 : proportional tokens (w.solLegLamports - w.state.rentExemptForTokenAcc) w.lpMintRealSupply with
  | error e => rw [h1] at hOk; cases hOk
  | ok solOut =>
    rw [h1] at hOk; dsimp only at hOk
    cases h2 : proportional tokens w.msolLegAmount w.lpMintRealSupply with
    | error e => rw [h2] at hOk; cases hOk
    | ok msolOut =>
      rw [h2] at hOk; dsimp only at hOk
      cases h3 : w.state.msolToSol msolOut with
      | error e => rw [h3] at hOk; cases hOk
      | ok msolOutSol =>
        rw [h3] at hOk; dsimp only at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        injection hOk with hw'; subst hw'
        exact ⟨hG, rfl, rfl, rfl, hG.2.2.1⟩

/--
  **CPI Spec 5 (`cpi::order_unstake`)**:
  1. Preserves `GlobalInv w'`.
  2. Frame: `reserveLamports`, `solLegLamports`, `msolLegAmount`, `lpMintRealSupply`,
     and EVERY other ticket `otherPk ≠ ticketPk` are bit-for-bit UNCHANGED.
-/
theorem cpi_order_unstake_spec {w w' : MarinadeWorld} {ticketPk beneficiary : Pubkey}
    {msolAmount userMsolBalance currentEpoch : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepOrderUnstake w ticketPk beneficiary msolAmount userMsolBalance currentEpoch = .ok w') :
    GlobalInv w' ∧
    w'.reserveLamports = w.reserveLamports ∧
    w'.solLegLamports = w.solLegLamports ∧
    w'.msolLegAmount = w.msolLegAmount ∧
    w'.lpMintRealSupply = w.lpMintRealSupply ∧
    (∀ otherPk, otherPk ≠ ticketPk → w'.tickets otherPk = w.tickets otherPk) := by
  have hG := stepOrderUnstake_preserves_inv hInv hOk
  unfold stepOrderUnstake at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases h1 : w.state.msolToSol msolAmount with
  | error e => rw [h1] at hOk; cases hOk
  | ok solVal =>
    rw [h1] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hw'; subst hw'
    refine ⟨hG, rfl, rfl, rfl, rfl, ?_⟩
    intro otherPk hNe
    have hBeq : (otherPk == ticketPk) = false := beq_false_of_ne hNe
    simp [hBeq]

/--
  **CPI Spec 6 (`cpi::claim`)**:
  1. Preserves `GlobalInv w'`.
  2. Exact Conservation: `w'.state.totalVirtualStakedLamports = w.state.totalVirtualStakedLamports`.
  3. Ticket Non-Replay: `w'.tickets ticketPk = none` and any replay `stepClaim` returns `.error`.
  4. Frame: `solLegLamports`, `msolLegAmount`, `lpMintRealSupply`, `msolMintRealSupply`,
     and EVERY other ticket `otherPk ≠ ticketPk` are bit-for-bit UNCHANGED.
-/
theorem cpi_claim_spec {w w' : MarinadeWorld} {ticketPk transferSolTo : Pubkey}
    {currentEpoch : Nat} {ts ets : Int}
    (hInv : GlobalInv w)
    (hSum : TicketSumSound w ticketPk)
    (hOk  : stepClaim w ticketPk transferSolTo currentEpoch ts ets = .ok w') :
    GlobalInv w' ∧
    w'.state.totalVirtualStakedLamports = w.state.totalVirtualStakedLamports ∧
    w'.tickets ticketPk = none ∧
    (∀ to2 e2 ts2 ets2, ∃ err, stepClaim w' ticketPk to2 e2 ts2 ets2 = .error err) ∧
    w'.solLegLamports = w.solLegLamports ∧
    w'.msolLegAmount = w.msolLegAmount ∧
    w'.lpMintRealSupply = w.lpMintRealSupply ∧
    w'.msolMintRealSupply = w.msolMintRealSupply ∧
    (∀ otherPk, otherPk ≠ ticketPk → w'.tickets otherPk = w.tickets otherPk) := by
  have hG := stepClaim_preserves_inv hInv hSum hOk
  have ⟨hVirt, hClosed, hNoReplay⟩ := claim_conserves_virtual_and_prevents_replay hInv hOk
  unfold stepClaim at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : w.tickets ticketPk with
  | none => rw [ht] at hOk; cases hOk
  | some ticket =>
    rw [ht] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    injection hOk with hw'; subst hw'
    refine ⟨hG, hVirt, hClosed, hNoReplay, rfl, rfl, rfl, rfl, ?_⟩
    intro otherPk hNe
    have hBeq : (otherPk == ticketPk) = false := beq_false_of_ne hNe
    simp [hBeq]

end Solana.Protocols.Marinade.CpiSpec
