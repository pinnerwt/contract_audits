/-
  Solana/Protocols/HeliumPrograms/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for the Helium Program Library
  (`treasury-management`, `circuit-breaker`, `lazy-distributor`, `voter-stake-registry`).

  Provides:
    1. Pinned `FeatureSet.v2` (Agave 2.2.1 / Anchor 0.31.2) & `TokenRiskProfile` classification
    2. Caller-facing CPI Hoare specs (`vsrDeposit`, `vsrWithdraw`, `redeemTreasury`, `ldDistribute`)
    3. Re-exported counterexamples for downstream CPI callers
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.HeliumPrograms.Global

namespace Solana.Protocols.HeliumPrograms.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.HeliumPrograms

/-- Pinned target `FeatureSet` for Helium Program Library (`solana-program = 2.2.1`, SBPFv2). -/
def HELIUM_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Asset & Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (Classic SPL Token Safety Classification for HNT / IOT / MOBILE)**:
  All four audited Helium programs (`treasury-management`, `circuit-breaker`,
  `lazy-distributor`, `voter-stake-registry`) constrain `token_program: Program<'info, Token>`
  (classic SPL Token, NOT Token-2022). Any mint with `programKind = .splToken` and
  `freezeAuthority = none` (e.g., HNT, IOT, MOBILE) operates in `Tier0_Safe` and is immune
  to Token-2022 `TransferFee`, `TransferHook`, and `PermanentDelegate` extensions.
-/
theorem helium_spl_mint_is_tier0_safe (m : Mint)
    (hKind   : m.programKind = .splToken)
    (hFreeze : m.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧
    isSafeMint m ∧
    (classifyMint m).hasTransferFee = false ∧
    (classifyMint m).hasTransferHook = false ∧
    (classifyMint m).hasPermanentDelegate = false := by
  have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint m hTier,
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind],
         by simp [classifyMint, hKind]⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {k : RuntimeResult α} {r : α}
    (h : (if c then .error e else k) = .ok r) : ¬ c ∧ k = .ok r := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

/--
  **CPI Spec 1 (`voter-stake-registry::deposit_v0`)**:
  1. Preserves `HeliumInv`.
  2. Conserves HNT across `attackerHnt` and `vsrVaultBal`, and increases `posDeposited` by `amt`.
  3. **Frame**: `treasuryBal`, `subDaoSupply`, `rewardsEscrowBal`, `cbLastAgg`, `userHnt`,
     and `currTs` are bit-for-bit UNCHANGED.
-/
theorem cpi_vsr_deposit_spec
    {s s' : HeliumState} {amt : Nat}
    (hInv : HeliumInv s)
    (hOk  : stepHelium s (.vsrDeposit amt) = .ok s') :
    HeliumInv s' ∧
    s'.vsrVaultBal + s'.attackerHnt = s.vsrVaultBal + s.attackerHnt ∧
    s'.posDeposited = s.posDeposited + amt ∧
    s'.treasuryBal = s.treasuryBal ∧
    s'.subDaoSupply = s.subDaoSupply ∧
    s'.rewardsEscrowBal = s.rewardsEscrowBal ∧
    s'.cbLastAgg = s.cbLastAgg ∧
    s'.userHnt = s.userHnt ∧
    s'.currTs = s.currTs := by
  have hInv' := stepHelium_preserves_inv s (.vsrDeposit amt) s' hInv hOk
  unfold stepHelium at hOk
  rcases ite_err_eq_ok hOk with ⟨hLe, hOk⟩
  injection hOk with hs'; subst hs'
  refine ⟨hInv', by dsimp; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 2 (`voter-stake-registry::withdraw_v0` — Hardened)**:
  1. Preserves `HeliumInv`.
  2. Conserves HNT across `vsrVaultBal`, `attackerHnt`, and `userHnt`, and decreases
     `posDeposited` by `amt`.
  3. **Frame**: `treasuryBal`, `subDaoSupply`, `rewardsEscrowBal`, `cbLastAgg`,
     and `currTs` are bit-for-bit UNCHANGED.
-/
theorem cpi_vsr_withdraw_spec
    {s s' : HeliumState} {amt : Nat} {toUser : Bool}
    (hInv : HeliumInv s)
    (hOk  : stepHelium s (.vsrWithdraw amt toUser) = .ok s') :
    HeliumInv s' ∧
    s'.vsrVaultBal + s'.attackerHnt + s'.userHnt = s.vsrVaultBal + s.attackerHnt + s.userHnt ∧
    s'.posDeposited = s.posDeposited - amt ∧
    s'.treasuryBal = s.treasuryBal ∧
    s'.subDaoSupply = s.subDaoSupply ∧
    s'.rewardsEscrowBal = s.rewardsEscrowBal ∧
    s'.cbLastAgg = s.cbLastAgg ∧
    s'.currTs = s.currTs := by
  have hInv' := stepHelium_preserves_inv s (.vsrWithdraw amt toUser) s' hInv hOk
  unfold stepHelium at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨hBal, hOk⟩
  injection hOk with hs'; subst hs'
  refine ⟨hInv', ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases toUser <;> simp <;> omega

/--
  **CPI Spec 3 (`treasury-management::redeem_v0` + `circuit-breaker::transfer_v0` — Hardened)**:
  1. Preserves `HeliumInv`.
  2. Conserves HNT across `treasuryBal` and `attackerHnt`, and burns `burnAmt` from `subDaoSupply`.
  3. Enforces slippage floor `calcRedeemOut burnAmt s.treasuryBal s.subDaoSupply ≥ minOut`.
  4. **Frame**: `vsrVaultBal`, `posDeposited`, `rewardsEscrowBal`, `userHnt`, and `currTs` UNCHANGED.
-/
theorem cpi_treasury_redeem_spec
    {s s' : HeliumState} {burnAmt minOut : Nat}
    (hInv : HeliumInv s)
    (hOk  : stepHelium s (.redeemTreasury burnAmt minOut) = .ok s') :
    HeliumInv s' ∧
    s'.treasuryBal + s'.attackerHnt = s.treasuryBal + s.attackerHnt ∧
    s'.subDaoSupply = s.subDaoSupply - burnAmt ∧
    calcRedeemOut burnAmt s.treasuryBal s.subDaoSupply ≥ minOut ∧
    s'.vsrVaultBal = s.vsrVaultBal ∧
    s'.posDeposited = s.posDeposited ∧
    s'.rewardsEscrowBal = s.rewardsEscrowBal ∧
    s'.userHnt = s.userHnt ∧
    s'.currTs = s.currTs := by
  have hInv' := stepHelium_preserves_inv s (.redeemTreasury burnAmt minOut) s' hInv hOk
  unfold stepHelium at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  dsimp only at hOk
  rcases ite_err_eq_ok hOk with ⟨hSlip, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨hBal, hOk⟩
  cases hcb : enforceWindow s.cbWindowSize s.cbThreshold s.cbLastAgg s.cbLastTs
      (calcRedeemOut burnAmt s.treasuryBal s.subDaoSupply) s.currTs with
  | error e => simp [hcb] at hOk
  | ok res =>
      rcases res with ⟨newAgg, newTs⟩
      simp [hcb] at hOk; subst hOk
      refine ⟨hInv', by dsimp; omega, rfl, Nat.le_of_not_lt hSlip, rfl, rfl, rfl, rfl, rfl⟩

/--
  **CPI Spec 4 (`lazy-distributor::distribute_rewards_v0` — Hardened)**:
  1. Preserves `HeliumInv`.
  2. Conserves HNT across `rewardsEscrowBal`, `attackerHnt`, and `userHnt`, and enforces
     config version match `s.recipientConfigVer = s.ldConfigVer`.
  3. **Frame**: `treasuryBal`, `subDaoSupply`, `vsrVaultBal`, `posDeposited`, `currTs` UNCHANGED.
-/
theorem cpi_lazy_distribute_spec
    {s s' : HeliumState} {delta : Nat} {toUser : Bool}
    (hInv : HeliumInv s)
    (hOk  : stepHelium s (.ldDistribute delta toUser) = .ok s') :
    HeliumInv s' ∧
    s.recipientConfigVer = s.ldConfigVer ∧
    s'.rewardsEscrowBal + s'.attackerHnt + s'.userHnt =
      s.rewardsEscrowBal + s.attackerHnt + s.userHnt ∧
    s'.recipientTotalClaim = s.recipientTotalClaim + delta ∧
    s'.treasuryBal = s.treasuryBal ∧
    s'.subDaoSupply = s.subDaoSupply ∧
    s'.vsrVaultBal = s.vsrVaultBal ∧
    s'.posDeposited = s.posDeposited ∧
    s'.currTs = s.currTs := by
  have hInv' := stepHelium_preserves_inv s (.ldDistribute delta toUser) s' hInv hOk
  unfold stepHelium at hOk
  rcases ite_err_eq_ok hOk with ⟨hVer, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨hBal, hOk⟩
  injection hOk with hs'; subst hs'
  refine ⟨hInv', Classical.byContradiction (fun h => hVer h), ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases toUser <;> simp <;> omega

/-! ### 3. Re-Exported Security Warnings for Downstream Integrators -/

/-- Re-export: `voter-stake-registry::vote_v0` arbitrary CPI signer escalation. -/
abbrev integrator_warning_vsr_arbitrary_cpi :=
  @counterexample_vsr_arbitrary_cpi_registrar_signer

/-- Re-export: `lazy-distributor` 1-of-4 oracle quorum bypass via upper median. -/
abbrev integrator_warning_lazy_dist_quorum :=
  @counterexample_lazy_dist_partial_quorum_upper_median

/-- Re-export: `voter-stake-registry` `LockupKind::Constant` early withdrawal bypass. -/
abbrev integrator_warning_vsr_constant_withdraw :=
  @counterexample_vsr_constant_lockup_early_withdraw

end Solana.Protocols.HeliumPrograms.CpiSpec
