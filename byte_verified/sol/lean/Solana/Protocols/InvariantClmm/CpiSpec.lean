/-
  Solana/Protocols/InvariantClmm/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for Invariant CLMM (`HyaB3W9q6XdA5xwpU4XnSZV94htfmbmqJXZcEbRaJutt`, Anchor 0.21.0).

  Exports reusable CPI contracts for external Solana protocols invoking Invariant CLMM:
    1. Postconditions (`FixedInv s'`) & Frame Conditions (unrelated users' token balances,
       `feeReceiver`, and LP/protocol fee fields unchanged) for patched `swap`, `create_position`,
       `claim_fee`, and `remove_position`.
    2. `TokenRiskProfile` classification links: legacy SPL Token (`Tokenkeg`) is supported and
       safe (`isSafeMint`), while all Token-2022 mints (`tier1..tier4`) are rejected by hardcoded
       `#[account(address = token::ID)]`.
    3. Unpatched Cross-Pool CPI Hazard Warning (`claim_fee.rs:15-73`, `remove_position.rs:17-94`)
       pinned to `FeatureSet.v0`.
-/
import Solana.FeatureGates
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.InvariantClmm.Global

namespace Solana.Protocols.InvariantClmm.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.InvariantClmm

/-- Pinned target `FeatureSet` for Invariant CLMM (`anchor-lang = 0.21.0`, sBPF v0). -/
def INVARIANT_CLMM_FEATURES : FeatureSet := FeatureSet.v0

/-- **CPI Spec 1 (Patched `cpi::swap`)**:
    Preserves `FixedInv s'`; leaves `actorClaim`, `otherClaim`, `feeReceiver`, and all
    unrelated users' balances (`u ≠ payer`) UNCHANGED. -/
theorem cpi_swap_spec
    {s s' : FixedPoolState} {payer : Pubkey} {amtIn amtOut feeProto : Nat}
    (hInv : FixedInv s)
    (hOk  : fixedStep s (.swap payer amtIn amtOut feeProto) = .ok s') :
    FixedInv s' ∧
    s'.actorClaim = s.actorClaim ∧ s'.otherClaim = s.otherClaim ∧
    s'.feeReceiver = s.feeReceiver ∧
    (∀ u, u ≠ payer → s'.userBal u = s.userBal u) := by
  have hG := fixedStep_preserves_inv s (.swap payer amtIn amtOut feeProto) s' hInv hOk
  unfold fixedStep at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; injection hOk with hEq; subst hEq
  refine ⟨hG, rfl, rfl, rfl, fun u hNe => ?_⟩
  simp [beq_eq_false_iff_ne.mpr hNe]

/-- **CPI Spec 2 (Patched `cpi::create_position`)**:
    Preserves `FixedInv s'`; leaves `protoFee`, `feeReceiver`, and all unrelated users'
    balances (`u ≠ owner`) UNCHANGED. -/
theorem cpi_createPosition_spec
    {s s' : FixedPoolState} {owner : Pubkey} {dep : Nat}
    (hInv : FixedInv s)
    (hOk  : fixedStep s (.createPosition owner dep) = .ok s') :
    FixedInv s' ∧
    s'.protoFee = s.protoFee ∧ s'.feeReceiver = s.feeReceiver ∧
    (∀ u, u ≠ owner → s'.userBal u = s.userBal u) := by
  have hG := fixedStep_preserves_inv s (.createPosition owner dep) s' hInv hOk
  unfold fixedStep at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; injection hOk with hEq; subst hEq
  refine ⟨hG, rfl, rfl, fun u hNe => ?_⟩
  simp [beq_eq_false_iff_ne.mpr hNe]

/-- **CPI Spec 3 (Patched `cpi::claim_fee`)**:
    Preserves `FixedInv s'`; leaves `protoFee`, `feeReceiver`, and all unrelated users'
    balances (`u ≠ owner`) UNCHANGED. -/
theorem cpi_claimFee_spec
    {s s' : FixedPoolState} {owner : Pubkey} {feeAmt : Nat}
    (hInv : FixedInv s)
    (hOk  : fixedStep s (.claimFee owner feeAmt) = .ok s') :
    FixedInv s' ∧
    s'.protoFee = s.protoFee ∧ s'.feeReceiver = s.feeReceiver ∧
    (∀ u, u ≠ owner → s'.userBal u = s.userBal u) := by
  have hG := fixedStep_preserves_inv s (.claimFee owner feeAmt) s' hInv hOk
  unfold fixedStep at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; injection hOk with hEq; subst hEq
  refine ⟨hG, rfl, rfl, fun u hNe => ?_⟩
  simp [beq_eq_false_iff_ne.mpr hNe]

/-- **CPI Spec 4 (Patched `cpi::remove_position`)**:
    Preserves `FixedInv s'`; leaves `protoFee`, `feeReceiver`, and all unrelated users'
    balances (`u ≠ owner`) UNCHANGED. -/
theorem cpi_removePosition_spec
    {s s' : FixedPoolState} {owner : Pubkey}
    (hInv : FixedInv s)
    (hOk  : fixedStep s (.removePosition owner) = .ok s') :
    FixedInv s' ∧
    s'.protoFee = s.protoFee ∧ s'.feeReceiver = s.feeReceiver ∧
    (∀ u, u ≠ owner → s'.userBal u = s.userBal u) := by
  have hG := fixedStep_preserves_inv s (.removePosition owner) s' hInv hOk
  unfold fixedStep at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; injection hOk with hEq; subst hEq
  refine ⟨hG, rfl, rfl, fun u hNe => ?_⟩
  simp [beq_eq_false_iff_ne.mpr hNe]

/-- **Token Risk Classification Link 1 (Legacy SPL Token Safe)**:
    Every legacy `Tokenkeg` mint is accepted by `isSupportedMint` and satisfies `isSafeMint`
    (exact delivery, zero transfer-hook CPI reentrancy, zero permanent delegate). -/
theorem splToken_supported_and_safe (m : Mint) (hSpl : m.programKind = .splToken) :
    isSupportedMint m = true ∧ isSafeMint m := by
  refine ⟨by simp [isSupportedMint, hSpl], Or.inl hSpl⟩

/-- **Token Risk Classification Link 2 (Token-2022 Strictly Rejected)**:
    All Token-2022 mints (including `tier4PermanentDelegate` and `tier3TransferHook`) are
    rejected by hardcoded `#[account(address = token::ID)]` across all instructions. -/
theorem token2022_rejected_by_invariant (m : Mint) (h22 : m.programKind = .token2022) :
    isSupportedMint m = false := by
  simp [isSupportedMint, h22]

theorem tier4_rejected_by_invariant (m : Mint)
    (hTier : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    isSupportedMint m = false := by
  obtain ⟨h22, _⟩ := tier4_has_permanentDelegate m hTier
  exact token2022_rejected_by_invariant m h22

/-- **Unpatched Cross-Pool CPI Hazard Warning (`claim_fee.rs:15-73`, `remove_position.rs:17-94`)**:
    External protocols MUST NOT deposit liquidity into unpatched Invariant CLMM pools:
    missing `position.pool == pool.key()` breaks BOTH `NoRiskFreeExtraction` and
    `GlobalVaultSolvency` permissionlessly. -/
theorem unpatched_cross_pool_cpi_hazard :
    ¬ Solana.Ecosystem.FirstPrinciples.NoRiskFreeExtraction rawEco ATTACKER ∧
    ¬ Solana.Ecosystem.FirstPrinciples.GlobalVaultSolvency rawEco :=
  ⟨raw_claim_fee_violates_noRiskFreeExtraction, raw_claim_fee_violates_globalVaultSolvency⟩

end Solana.Protocols.InvariantClmm.CpiSpec
