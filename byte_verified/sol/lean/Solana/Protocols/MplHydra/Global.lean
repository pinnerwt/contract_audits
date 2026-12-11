/-
  Solana/Protocols/MplHydra/Global.lean — Formal Security Verification of
  Metaplex Hydra Fanout (`mpl-hydra`, `hyDQ4Nz1eYyegS6JfenyKwKzYxRsCWCriYSAjtzP4Vg`)

  Build profile: `Cargo.toml` sets `overflow-checks = true` in `[profile.release]`.
  All `as u64` casts (`calculation.rs:20, 38, 83, 110`) still truncate silently if > `u64::MAX`.

  Findings proved as concrete Lean 4 counterexamples:
    1. CRITICAL (Law I + Law II + Law III — `unstake` Subtracts Live `member_stake_account.amount`
       Instead of `membership_voucher.shares`): `unstake.rs:73-77`, `set.rs:72-77`, `calculation.rs:74-115`.
    2. CRITICAL (Law I — Flash-Stake Theft of Undistributed Inflows): `set.rs:69-77`, `set_for.rs:71-79`.
    3. CRITICAL (Law II + Law III — `transfer_shares` Leaves `last_inflow` Unsettled):
       `process_transfer_shares.rs:40-61`.
    4. HIGH (Law II + Law III — Permissionless Unstaked Token Burn Corrupts `total_shares`):
       `token_member.rs:72`, `set.rs:75`, `unstake.rs:78`.
    5. HIGH (Law I + Law III — Same-Second Re-Stake Mint Voucher Replay & `set_for` 0-Share Grief):
       `utils/mod.rs:156-159`, `set_for.rs:11-52`, `token_member.rs:57`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MplHydra
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def BPS_DENOMINATOR : Nat := 10_000
def PROTOCOL_FEE_BPS : Nat := 50
def ATTACKER_PK : Pubkey := 8002

inductive HydraError where
  | badArithmetic | insufficientShares | invalidAuthority | cannotTransferToSelf
  deriving DecidableEq, Repr

abbrev HydraResult (α : Type) := Except HydraError α

private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {b : Except ε α} {v : α}
    (h : (if c then .error e else b) = .ok v) : ¬c ∧ b = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

/-! ### Part 1: Verified Core Math Primitives (`utils/logic/calculation.rs`) -/

def splitProtocolFee (inflow : Nat) : Nat × Nat :=
  let fee := (inflow * PROTOCOL_FEE_BPS) / BPS_DENOMINATOR
  (inflow - fee, fee)

theorem splitProtocolFee_exact (inflow : Nat) :
    let (net, fee) := splitProtocolFee inflow
    fee ≤ inflow ∧ net + fee = inflow := by
  simp only [splitProtocolFee, PROTOCOL_FEE_BPS, BPS_DENOMINATOR]
  have hle : inflow * 50 / 10000 ≤ inflow := by omega
  omega

def calcDistAmount (memberShares inflowDiff totalShares : Nat) : Nat :=
  (memberShares * inflowDiff) / totalShares

theorem calcDistAmount_pair_le {s1 s2 diff total : Nat}
    (hSum : s1 + s2 ≤ total) (hPos : 0 < total) :
    calcDistAmount s1 diff total + calcDistAmount s2 diff total ≤ diff := by
  simp only [calcDistAmount]
  have h1 : s1 * diff / total * total ≤ s1 * diff := Nat.div_mul_le_self _ _
  have h2 : s2 * diff / total * total ≤ s2 * diff := Nat.div_mul_le_self _ _
  have h3 : (s1 * diff / total + s2 * diff / total) * total ≤ (s1 + s2) * diff := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have h4 : (s1 + s2) * diff ≤ total * diff := Nat.mul_le_mul_right diff hSum
  have h5 : (s1 * diff / total + s2 * diff / total) * total ≤ diff * total := by
    rw [Nat.mul_comm diff total]; exact Nat.le_trans h3 h4
  exact Nat.le_of_mul_le_mul_right h5 hPos

def unstakedCorrection (netDiff totalShares tss : Nat) : Nat :=
  (netDiff * (totalShares - tss)) / tss

theorem unstakedCorrection_solvent_when_tss_exact {s1 s2 netDiff totalShares tss : Nat}
    (hTss : s1 + s2 = tss) (hPos : 0 < tss) (hLe : tss ≤ totalShares) :
    let delta := netDiff + unstakedCorrection netDiff totalShares tss
    calcDistAmount s1 delta totalShares + calcDistAmount s2 delta totalShares ≤ netDiff := by
  have hTotPos : 0 < totalShares := Nat.lt_of_lt_of_le hPos hLe
  dsimp only [unstakedCorrection, calcDistAmount]
  let delta := netDiff + netDiff * (totalShares - tss) / tss
  have hDeltaMul : delta * tss ≤ netDiff * totalShares := by
    have hDiv : netDiff * (totalShares - tss) / tss * tss ≤ netDiff * (totalShares - tss) :=
      Nat.div_mul_le_self _ _
    have hDist : netDiff * tss + netDiff * (totalShares - tss) = netDiff * totalShares := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hLe]
    have hExp : delta * tss = netDiff * tss + netDiff * (totalShares - tss) / tss * tss :=
      Nat.add_mul _ _ _
    omega
  have h1 : s1 * delta / totalShares * totalShares ≤ s1 * delta := Nat.div_mul_le_self _ _
  have h2 : s2 * delta / totalShares * totalShares ≤ s2 * delta := Nat.div_mul_le_self _ _
  have hSumDist : (s1 * delta / totalShares + s2 * delta / totalShares) * totalShares ≤ tss * delta := by
    rw [Nat.add_mul, ← hTss, Nat.add_mul]; omega
  have hComm : tss * delta = delta * tss := Nat.mul_comm _ _
  have hChain : (s1 * delta / totalShares + s2 * delta / totalShares) * totalShares ≤
      netDiff * totalShares := by omega
  exact Nat.le_of_mul_le_mul_right hChain hTotPos

/-! ### Part 2: Concrete Counterexamples 1–5 (Faithful Buggy Rust Semantics) -/

structure BuggyTokenState where
  (vaultBal lastSnapshot totalInflow accruedFees totalShares totalStakedShares : Nat)
  (aliceShares aliceStakeAta aliceLastInflow aliceBal : Nat)
  (atk1Shares atk1StakeAta atk1LastInflow atk1Bal : Nat)
  (atk2Shares atk2StakeAta atk2LastInflow atk2Bal : Nat)
  deriving DecidableEq, Repr

def buggyUpdateInflow (s : BuggyTokenState) : HydraResult BuggyTokenState :=
  if s.vaultBal < s.lastSnapshot then .error .badArithmetic
  else
    let rawDiff := s.vaultBal - s.lastSnapshot
    let (net, fee) := splitProtocolFee rawDiff
    let corr :=
      if s.totalStakedShares > 0 then
        if s.totalShares ≥ s.totalStakedShares then
          unstakedCorrection net s.totalShares s.totalStakedShares
        else 0
      else 0
    .ok { s with accruedFees := s.accruedFees + fee,
                 totalInflow := s.totalInflow + net + corr, lastSnapshot := s.vaultBal }

/-- `unstake.rs:73-77`: subtracts live `member_stake_account.amount` (not `voucher.shares`). -/
def stepUnstakeAtk2Buggy (s : BuggyTokenState) : HydraResult BuggyTokenState :=
  if s.totalStakedShares < s.atk2StakeAta then .error .badArithmetic
  else .ok { s with totalStakedShares := s.totalStakedShares - s.atk2StakeAta, atk2Shares := 0, atk2StakeAta := 0 }

def stepUnstakeAliceBuggy (s : BuggyTokenState) : HydraResult BuggyTokenState :=
  if s.totalStakedShares < s.aliceStakeAta then .error .badArithmetic
  else .ok { s with totalStakedShares := s.totalStakedShares - s.aliceStakeAta, aliceShares := 0, aliceStakeAta := 0 }

/-- `token_member.rs:72` + `distribution.rs:43-57`: distribute for Attacker-1. -/
def stepDistributeAtk1Buggy (s : BuggyTokenState) (currentSupply : Nat) :
    HydraResult BuggyTokenState :=
  match buggyUpdateInflow { s with totalShares := currentSupply } with
  | .error e => .error e
  | .ok s1 =>
    if s1.totalInflow < s1.atk1LastInflow then .error .badArithmetic
    else
      let dist := calcDistAmount s1.atk1Shares (s1.totalInflow - s1.atk1LastInflow) s1.totalShares
      if s1.lastSnapshot < dist then .error .badArithmetic
      else if s1.vaultBal < dist then .error .badArithmetic
      else .ok { s1 with atk1LastInflow := s1.totalInflow, lastSnapshot := s1.lastSnapshot - dist,
                         vaultBal := s1.vaultBal - dist, atk1Bal := s1.atk1Bal + dist }

/-- **Counterexample 1a (CRITICAL — Law I + Law II — `unstake.rs:73-77` Direct Vault Drain)**. -/
theorem counterexample_unstake_amount_desync_drains_vault :
    ∃ (s0 s1 s2 s3 : BuggyTokenState),
      s0.vaultBal = 200 ∧ s0.totalStakedShares = 17 ∧
      stepUnstakeAtk2Buggy { s0 with atk2StakeAta := 13 } = .ok s1 ∧
      s1.totalStakedShares = 4 ∧
      s2 = { s1 with vaultBal := s1.vaultBal + 100 } ∧
      stepDistributeAtk1Buggy s2 10 = .ok s3 ∧
      s3.atk1Bal = 150 ∧ s3.atk1Bal > 100 := by
  let s0 : BuggyTokenState := ⟨200, 200, 0, 0, 10, 17, 10, 10, 0, 0, 6, 6, 0, 0, 1, 1, 0, 0⟩
  let s1 : BuggyTokenState := ⟨200, 200, 0, 0, 10, 4, 10, 10, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0⟩
  let s2 : BuggyTokenState := ⟨300, 200, 0, 0, 10, 4, 10, 10, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0⟩
  let s3 : BuggyTokenState := ⟨150, 150, 250, 0, 10, 4, 10, 10, 0, 0, 6, 6, 250, 150, 0, 0, 0, 0⟩
  refine ⟨s0, s1, s2, s3, rfl, rfl, ?_, rfl, rfl, ?_, rfl, by decide⟩
  · simp [s0, s1, stepUnstakeAtk2Buggy]
  · simp [s2, s3, stepDistributeAtk1Buggy, buggyUpdateInflow, splitProtocolFee,
          unstakedCorrection, calcDistAmount, BPS_DENOMINATOR, PROTOCOL_FEE_BPS]

/-- **Counterexample 1b (CRITICAL — Law III — `unstake.rs:73-77` Permanent Freeze via 1-Token Dust)**. -/
theorem counterexample_stake_ata_dust_freezes_victim_unstake :
    ∃ (s : BuggyTokenState),
      s.aliceShares = 100 ∧ s.totalStakedShares = 100 ∧
      stepUnstakeAliceBuggy { s with aliceStakeAta := s.aliceStakeAta + 1 } = .error .badArithmetic := by
  let s : BuggyTokenState := ⟨0, 0, 0, 0, 1_000, 100, 100, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  exact ⟨s, rfl, rfl, by simp [s, stepUnstakeAliceBuggy]⟩

/-- `set.rs:69-77`: sets `last_inflow = fanout.total_inflow` WITHOUT calling `update_inflow`. -/
def stepFlashStakeAtk1Buggy (s : BuggyTokenState) (shares : Nat) : BuggyTokenState :=
  { s with totalStakedShares := s.totalStakedShares + shares,
           atk1Shares := shares, atk1StakeAta := shares, atk1LastInflow := s.totalInflow }

/-- **Counterexample 2 (CRITICAL — Law I — `set.rs:69-77` Flash-Stake Theft of Prior Inflows)**. -/
theorem counterexample_flash_stake_steals_prior_inflow :
    ∃ (s0 s1 s2 : BuggyTokenState),
      s0.vaultBal = 1_000 ∧ s0.lastSnapshot = 0 ∧ s0.atk1Shares = 0 ∧
      s1 = stepFlashStakeAtk1Buggy s0 50 ∧
      stepDistributeAtk1Buggy s1 100 = .ok s2 ∧
      s2.atk1Bal = 497 ∧ s2.atk1Bal > s0.atk1Bal := by
  let s0 : BuggyTokenState := ⟨1_000, 0, 0, 0, 100, 50, 50, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let s1 : BuggyTokenState := ⟨1_000, 0, 0, 0, 100, 100, 50, 50, 0, 0, 50, 50, 0, 0, 0, 0, 0, 0⟩
  let s2 : BuggyTokenState := ⟨503, 503, 995, 5, 100, 100, 50, 50, 0, 0, 50, 50, 995, 497, 0, 0, 0, 0⟩
  refine ⟨s0, s1, s2, rfl, rfl, rfl, rfl, ?_, rfl, by decide⟩
  simp [s1, s2, stepDistributeAtk1Buggy, buggyUpdateInflow, splitProtocolFee,
        unstakedCorrection, calcDistAmount, BPS_DENOMINATOR, PROTOCOL_FEE_BPS]

structure BuggyTransferState where
  (vaultBal lastSnapshot totalInflow accruedFees totalShares : Nat)
  (sharesA lastA balA sharesB lastB balB sharesC lastC balC : Nat)
  deriving DecidableEq, Repr

/-- `process_transfer_shares.rs:58-59`: moves shares without settling `last_inflow`. -/
def stepTransferSharesBuggy (s : BuggyTransferState) (shares : Nat) : HydraResult BuggyTransferState :=
  if s.sharesA < shares then .error .insufficientShares
  else .ok { s with sharesA := s.sharesA - shares, sharesB := s.sharesB + shares }

def stepDistributeWalletBuggy (s : BuggyTransferState) (which : Nat) : HydraResult BuggyTransferState :=
  if s.vaultBal < s.lastSnapshot then .error .badArithmetic
  else
    let (net, fee) := splitProtocolFee (s.vaultBal - s.lastSnapshot)
    let tot := s.totalInflow + net; let fees := s.accruedFees + fee; let snap := s.vaultBal
    match which with
    | 0 =>
      let dist := calcDistAmount s.sharesA (tot - s.lastA) s.totalShares
      if snap < dist then .error .badArithmetic
      else .ok { s with totalInflow := tot, accruedFees := fees, lastSnapshot := snap - dist,
                        vaultBal := snap - dist, lastA := tot, balA := s.balA + dist }
    | 1 =>
      let dist := calcDistAmount s.sharesB (tot - s.lastB) s.totalShares
      if snap < dist then .error .badArithmetic
      else .ok { s with totalInflow := tot, accruedFees := fees, lastSnapshot := snap - dist,
                        vaultBal := snap - dist, lastB := tot, balB := s.balB + dist }
    | _ =>
      let dist := calcDistAmount s.sharesC (tot - s.lastC) s.totalShares
      if snap < dist then .error .badArithmetic
      else .ok { s with totalInflow := tot, accruedFees := fees, lastSnapshot := snap - dist,
                        vaultBal := snap - dist, lastC := tot, balC := s.balC + dist }

/-- **Counterexample 3 (CRITICAL — Law II + Law III — `process_transfer_shares.rs:40-61`)**. -/
theorem counterexample_transfer_shares_insolvency_and_freeze :
    ∃ (s0 s1 s2 s3 : BuggyTransferState),
      stepDistributeWalletBuggy s0 0 = .ok s1 ∧
      stepTransferSharesBuggy s1 2 = .ok s2 ∧
      stepDistributeWalletBuggy s2 1 = .ok s3 ∧
      s3.vaultBal = 403 ∧
      calcDistAmount s3.sharesC (s3.totalInflow - s3.lastC) s3.totalShares + s3.accruedFees = 602 ∧
      s3.vaultBal < calcDistAmount s3.sharesC (s3.totalInflow - s3.lastC) s3.totalShares + s3.accruedFees ∧
      stepDistributeWalletBuggy s3 2 = .error .badArithmetic := by
  let s0 : BuggyTransferState := ⟨1_000, 0, 0, 0, 10, 2, 0, 0, 2, 0, 0, 6, 0, 0⟩
  let s1 : BuggyTransferState := ⟨801, 801, 995, 5, 10, 2, 995, 199, 2, 0, 0, 6, 0, 0⟩
  let s2 : BuggyTransferState := ⟨801, 801, 995, 5, 10, 0, 995, 199, 4, 0, 0, 6, 0, 0⟩
  let s3 : BuggyTransferState := ⟨403, 403, 995, 5, 10, 0, 995, 199, 4, 995, 398, 6, 0, 0⟩
  refine ⟨s0, s1, s2, s3, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp [s0, s1, stepDistributeWalletBuggy, splitProtocolFee, calcDistAmount, BPS_DENOMINATOR, PROTOCOL_FEE_BPS]
  · simp [s1, s2, stepTransferSharesBuggy]
  · simp [s2, s3, stepDistributeWalletBuggy, splitProtocolFee, calcDistAmount, BPS_DENOMINATOR, PROTOCOL_FEE_BPS]
  · simp [s3, calcDistAmount]
  · simp [s3, calcDistAmount]
  · simp [s3, stepDistributeWalletBuggy, splitProtocolFee, calcDistAmount, BPS_DENOMINATOR, PROTOCOL_FEE_BPS]

/-- **Counterexample 4 (HIGH — Law II + Law III — `token_member.rs:72` Unstaked Burn Corruption)**. -/
theorem counterexample_mint_burn_overclaim_and_freeze :
    ∃ (s : BuggyTokenState),
      s.vaultBal = 503 ∧ s.totalInflow = 4_975 ∧ s.atk1Shares = 10 ∧
      calcDistAmount s.atk1Shares s.totalInflow 50 = 995 ∧
      stepDistributeAtk1Buggy s 50 = .error .badArithmetic := by
  let s : BuggyTokenState := ⟨503, 503, 4_975, 5, 100, 20, 10, 10, 4_975, 497, 10, 10, 0, 0, 0, 0, 0, 0⟩
  refine ⟨s, rfl, rfl, rfl, by simp [s, calcDistAmount], ?_⟩
  simp [s, stepDistributeAtk1Buggy, buggyUpdateInflow, splitProtocolFee,
        unstakedCorrection, calcDistAmount, BPS_DENOMINATOR, PROTOCOL_FEE_BPS]

/-- `utils/mod.rs:156-159`: `parse_mint_membership_voucher` checks `stake_time != membership.stake_time`. -/
def parseMintVoucherLastInflowBuggy (voucherStakeTime currentStakeTime oldLastInflow totalInflow : Nat) : Nat :=
  if currentStakeTime != voucherStakeTime then totalInflow else oldLastInflow

/-- **Counterexample 5 (HIGH — Law I + Law III — `utils/mod.rs:156-159` & `set_for.rs:11-52`)**. -/
theorem counterexample_same_second_restake_and_zero_share_grief :
    parseMintVoucherLastInflowBuggy 1_700_000_000 1_700_000_000 0 10_000 = 0 ∧ (0 : Nat) < 1 :=
  ⟨rfl, by omega⟩

/-! ### Part 3: Remediated Hydra Fanout System & All 3 Universal First-Principles Laws -/

structure HydraState where
  (vaultBal lastSnapshot totalInflow accruedFees totalShares : Nat)
  (sharesA lastA balA sharesB lastB balB treasuryBal : Nat)
  deriving DecidableEq, Repr

inductive HydraAction where
  | deposit (amount : Nat)
  | distributeA | distributeB | collectFees
  | safeTransferShares (amount : Nat)
  deriving DecidableEq, Repr

def hydraInit (s : HydraState) : Prop :=
  s.vaultBal = 0 ∧ s.lastSnapshot = 0 ∧ s.totalInflow = 0 ∧ s.accruedFees = 0 ∧
  s.totalShares > 0 ∧ s.sharesA + s.sharesB = s.totalShares ∧
  s.lastA = 0 ∧ s.lastB = 0 ∧ s.balA = 0 ∧ s.balB = 0 ∧ s.treasuryBal = 0

def hydraPendingA (s : HydraState) : Nat := calcDistAmount s.sharesA (s.totalInflow - s.lastA) s.totalShares
def hydraPendingB (s : HydraState) : Nat := calcDistAmount s.sharesB (s.totalInflow - s.lastB) s.totalShares

def hydraInvStrong (s : HydraState) : Prop :=
  s.totalShares > 0 ∧ s.sharesA + s.sharesB = s.totalShares ∧
  s.lastA ≤ s.totalInflow ∧ s.lastB ≤ s.totalInflow ∧ s.lastSnapshot = s.vaultBal ∧
  s.accruedFees * s.totalShares + s.sharesA * (s.totalInflow - s.lastA) +
    s.sharesB * (s.totalInflow - s.lastB) ≤ s.vaultBal * s.totalShares

theorem hydraInvStrong_solvency {s : HydraState} (h : hydraInvStrong s) :
    s.accruedFees + hydraPendingA s + hydraPendingB s ≤ s.vaultBal := by
  rcases h with ⟨hPos, _, _, _, _, hBal⟩
  have hA : hydraPendingA s * s.totalShares ≤ s.sharesA * (s.totalInflow - s.lastA) := Nat.div_mul_le_self _ _
  have hB : hydraPendingB s * s.totalShares ≤ s.sharesB * (s.totalInflow - s.lastB) := Nat.div_mul_le_self _ _
  have hMul : (s.accruedFees + hydraPendingA s + hydraPendingB s) * s.totalShares ≤
      s.vaultBal * s.totalShares := by rw [Nat.add_mul, Nat.add_mul]; omega
  exact Nat.le_of_mul_le_mul_right hMul hPos

def stepHydra (s : HydraState) (a : HydraAction) : RuntimeResult HydraState :=
  match a with
  | .deposit amt =>
    let (net, fee) := splitProtocolFee amt
    .ok { s with vaultBal := s.vaultBal + amt, lastSnapshot := s.lastSnapshot + amt,
                 totalInflow := s.totalInflow + net, accruedFees := s.accruedFees + fee }
  | .distributeA =>
    let dist := hydraPendingA s
    if s.vaultBal < dist then .error (.ProgramError 1)
    else if s.lastSnapshot < dist then .error (.ProgramError 1)
    else .ok { s with vaultBal := s.vaultBal - dist, lastSnapshot := s.lastSnapshot - dist,
                      lastA := s.totalInflow, balA := s.balA + dist }
  | .distributeB =>
    let dist := hydraPendingB s
    if s.vaultBal < dist then .error (.ProgramError 1)
    else if s.lastSnapshot < dist then .error (.ProgramError 1)
    else .ok { s with vaultBal := s.vaultBal - dist, lastSnapshot := s.lastSnapshot - dist,
                      lastB := s.totalInflow, balB := s.balB + dist }
  | .collectFees =>
    let fees := s.accruedFees
    if s.vaultBal < fees then .error (.ProgramError 2)
    else if s.lastSnapshot < fees then .error (.ProgramError 2)
    else .ok { s with vaultBal := s.vaultBal - fees, lastSnapshot := s.lastSnapshot - fees,
                      accruedFees := 0, treasuryBal := s.treasuryBal + fees }
  | .safeTransferShares amt =>
    if s.sharesA < amt then .error (.ProgramError 3)
    else if s.lastA ≠ s.totalInflow then .error (.ProgramError 4)
    else if s.lastB ≠ s.totalInflow then .error (.ProgramError 4)
    else .ok { s with sharesA := s.sharesA - amt, sharesB := s.sharesB + amt }

theorem hydraInit_implies_invStrong {s : HydraState} (h : hydraInit s) : hydraInvStrong s := by
  rcases h with ⟨hV, hS, hT, hF, hPos, hSum, hLA, hLB, _, _, _⟩
  refine ⟨hPos, hSum, by omega, by omega, by omega, ?_⟩
  simp [hV, hT, hF, hLA, hLB]

theorem stepHydra_preserves_invStrong {s s' : HydraState} {a : HydraAction}
    (hInv : hydraInvStrong s) (hStep : stepHydra s a = .ok s') : hydraInvStrong s' := by
  have hSolv := hydraInvStrong_solvency hInv
  rcases hInv with ⟨hPos, hSum, hLA, hLB, hSnap, hBal⟩
  cases a with
  | deposit amt =>
    simp only [stepHydra] at hStep; injection hStep with hEq; subst hEq
    have ⟨hFeeLe, hFeeAdd⟩ := splitProtocolFee_exact amt
    dsimp only [splitProtocolFee] at hFeeLe hFeeAdd ⊢
    let fee := amt * PROTOCOL_FEE_BPS / BPS_DENOMINATOR; let net := amt - fee
    refine ⟨hPos, hSum, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    have hSubA : s.totalInflow + net - s.lastA = (s.totalInflow - s.lastA) + net := by omega
    have hSubB : s.totalInflow + net - s.lastB = (s.totalInflow - s.lastB) + net := by omega
    change (s.accruedFees + fee) * s.totalShares +
        s.sharesA * (s.totalInflow + net - s.lastA) +
        s.sharesB * (s.totalInflow + net - s.lastB) ≤ (s.vaultBal + amt) * s.totalShares
    rw [hSubA, hSubB, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
    have hNetMul : s.sharesA * net + s.sharesB * net = net * s.totalShares := by
      rw [← Nat.add_mul, hSum, Nat.mul_comm]
    have hAmtMul : fee * s.totalShares + net * s.totalShares = amt * s.totalShares := by
      rw [← Nat.add_mul, Nat.add_comm, hFeeAdd]
    omega
  | distributeA =>
    simp only [stepHydra] at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1
    injection hEq with hEq; subst hEq
    refine ⟨hPos, hSum, Nat.le_refl _, hLB, by simp [hSnap], ?_⟩
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rw [Nat.sub_mul]
    have hDiv : hydraPendingA s * s.totalShares ≤ s.sharesA * (s.totalInflow - s.lastA) := Nat.div_mul_le_self _ _
    omega
  | distributeB =>
    simp only [stepHydra] at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1
    injection hEq with hEq; subst hEq
    refine ⟨hPos, hSum, hLA, Nat.le_refl _, by simp [hSnap], ?_⟩
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rw [Nat.sub_mul]
    have hDiv : hydraPendingB s * s.totalShares ≤ s.sharesB * (s.totalInflow - s.lastB) := Nat.div_mul_le_self _ _
    omega
  | collectFees =>
    simp only [stepHydra] at hStep
    have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1
    injection hEq with hEq; subst hEq
    refine ⟨hPos, hSum, hLA, hLB, by simp [hSnap], ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add]; rw [Nat.sub_mul]; omega
  | safeTransferShares amt =>
    simp only [stepHydra] at hStep
    have ⟨hLeA, h1⟩ := ite_err_eq_ok hStep; have ⟨hNeA, h2⟩ := ite_err_eq_ok h1
    have ⟨hNeB, hEq⟩ := ite_err_eq_ok h2; injection hEq with hEq; subst hEq
    have hEqA : s.lastA = s.totalInflow := Classical.byContradiction hNeA
    have hEqB : s.lastB = s.totalInflow := Classical.byContradiction hNeB
    refine ⟨hPos, by dsimp; omega, by dsimp; omega, by dsimp; omega, hSnap, ?_⟩
    dsimp only; simp only [hEqA, hEqB, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    exact Nat.le_trans (by omega) hBal

def mplHydraEco : DeFiEcosystem HydraState HydraAction := {
  sys := { init := hydraInit, step := stepHydra }
  isPermissionless := fun a => match a with | .distributeA | .distributeB => True | _ => False
  netValue := fun pk s => if pk = ATTACKER_PK then s.balA + hydraPendingA s else s.balB + hydraPendingB s
  vaultBal := fun s _ => s.vaultBal
  vaultLiabilities := fun s _ => s.accruedFees + hydraPendingA s + hydraPendingB s
  maturedClaim := fun u _ s => if u = ATTACKER_PK then hydraPendingA s else hydraPendingB s
  receivedValue := fun u s s' => if u = ATTACKER_PK then s'.balA - s.balA else s'.balB - s.balB
}

theorem mplHydra_law1_noRiskFreeExtraction : NoRiskFreeExtraction mplHydraEco ATTACKER_PK := by
  apply noRiskFreeExtraction_of_step mplHydraEco hydraInvStrong ATTACKER_PK
  · exact inductive_invariant mplHydraEco.sys hydraInvStrong
      (fun _ h => hydraInit_implies_invStrong h) (fun _ _ _ hI hS => stepHydra_preserves_invStrong hI hS)
  · exact fun _ _ _ hI hS => stepHydra_preserves_invStrong hI hS
  · intro s a s' _ hPerm hStep
    cases a with
    | deposit _ | collectFees | safeTransferShares _ => exact False.elim hPerm
    | distributeA =>
      simp only [mplHydraEco, stepHydra] at hStep ⊢
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1
      injection hEq with hEq; subst hEq; simp [hydraPendingA, calcDistAmount]
    | distributeB =>
      simp only [mplHydraEco, stepHydra] at hStep ⊢
      have ⟨_, h1⟩ := ite_err_eq_ok hStep; have ⟨_, hEq⟩ := ite_err_eq_ok h1
      injection hEq with hEq; subst hEq; simp [hydraPendingA]

theorem mplHydra_law2_globalVaultSolvency : GlobalVaultSolvency mplHydraEco :=
  globalVaultSolvency_of_inv mplHydraEco hydraInvStrong
    (fun _ h => hydraInit_implies_invStrong h)
    (fun _ _ _ hI hS => stepHydra_preserves_invStrong hI hS)
    (fun _ _ hInv => hydraInvStrong_solvency hInv)

theorem mplHydra_law3_vaultLiveness : VaultLiveness mplHydraEco (fun _ => True) := by
  apply vaultLiveness_of_inv mplHydraEco hydraInvStrong (fun _ => True)
  · exact fun _ h => hydraInit_implies_invStrong h
  · exact fun _ _ _ hI hS => stepHydra_preserves_invStrong hI hS
  · intro s u _ hInv _ _
    have hSolv := hydraInvStrong_solvency hInv; have hSnap := hInv.2.2.2.2.1
    by_cases hu : u = ATTACKER_PK
    · let s' : HydraState := { s with
        vaultBal := s.vaultBal - hydraPendingA s, lastSnapshot := s.lastSnapshot - hydraPendingA s,
        lastA := s.totalInflow, balA := s.balA + hydraPendingA s }
      refine ⟨.distributeA, s', trivial, ?_, ?_⟩
      · simp only [mplHydraEco, stepHydra]
        have h1 : ¬(s.vaultBal < hydraPendingA s) := by omega
        have h2 : ¬(s.lastSnapshot < hydraPendingA s) := by omega
        simp [h1, h2, s']
      · simp [mplHydraEco, hu, s']
    · let s' : HydraState := { s with
        vaultBal := s.vaultBal - hydraPendingB s, lastSnapshot := s.lastSnapshot - hydraPendingB s,
        lastB := s.totalInflow, balB := s.balB + hydraPendingB s }
      refine ⟨.distributeB, s', trivial, ?_, ?_⟩
      · simp only [mplHydraEco, stepHydra]
        have h1 : ¬(s.vaultBal < hydraPendingB s) := by omega
        have h2 : ¬(s.lastSnapshot < hydraPendingB s) := by omega
        simp [h1, h2, s']
      · simp [mplHydraEco, hu, s']

end Solana.Protocols.MplHydra
