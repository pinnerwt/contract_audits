/-
  Solana/Protocols/SplToken2022/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana DeFi protocol integrating with
  SPL Token-2022 v12.0.0 (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`):
    1. Pinned `FeatureSet` (`FeatureSet.v2`)
    2. `cpi_transfer_fee_bounds_and_anti_split`: ceiling fee `≤ amount`, `≤ maxFee`, exact
       conservation `(amount - fee) + fee = amount`, and anti-split subadditivity
    3. `cpi_mint_close_recreate_extension_bypass_risk`: LOW counterexample (`processor.rs:440-465,1095-1110,1407-1425`)
    4. `cpi_permanent_delegate_bypasses_cpi_guard`: Tier-4 spec (`processor.rs:474-495`)
    5. `cpi_self_transfer_skips_fee_and_hook`: Edge spec (`processor.rs:537-542`)
    6. `cpi_withdraw_withheld_ignores_pause`: INFO spec (`transfer_fee/processor.rs:117-167`)
    7. `cpi_token2022_risk_tier_classification`: `TokenRiskProfile` integration (`tier0Safe`..`tier4PermanentDelegate`)
    8. `cpi_token2022_first_principles`: all 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplToken2022.Global

namespace Solana.Protocols.SplToken2022.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.SplToken2022

/-- Pinned target `FeatureSet` for SPL Token-2022 v12.0.0. -/
def TOKEN2022_CPI_FEATURES : FeatureSet := TOKEN2022_FEATURES

/-- **CPI Spec 1 (TransferFee Ceiling Math — `interface/src/extension/transfer_fee/mod.rs:50-70`)**:
    For every valid `feeBps ≤ 10_000`, `calcTransferFee` never exceeds `amount` or `maxFee`,
    preserves exact conservation `(amount - fee) + fee = amount`, and is subadditive under
    ceiling division (splitting transfers cannot evade fees). -/
theorem cpi_transfer_fee_bounds_and_anti_split (feeBps maxFee a b : Nat)
    (hBps : feeBps ≤ MAX_FEE_BPS) :
    calcTransferFee feeBps maxFee a ≤ a ∧
    calcTransferFee feeBps maxFee a ≤ maxFee ∧
    (a - calcTransferFee feeBps maxFee a) + calcTransferFee feeBps maxFee a = a ∧
    ceilDiv ((a + b) * feeBps) MAX_FEE_BPS ≤
      ceilDiv (a * feeBps) MAX_FEE_BPS + ceilDiv (b * feeBps) MAX_FEE_BPS :=
  ⟨calcTransferFee_le_amount feeBps maxFee a hBps,
   calcTransferFee_le_maxFee feeBps maxFee a,
   calcTransferFee_conservation feeBps maxFee a hBps,
   ceilDiv_subadditive a b feeBps⟩

/-- **CPI Risk Spec 2 (LOW — `processor.rs:440-465, 1095-1110, 1407-1425`)**:
    If a mint with `MintCloseAuthority` is closed at `supply == 0` and recreated with
    `Pausable`, `TransferFeeConfig`, and `TransferHook`, pre-existing token accounts lack
    the corresponding account-level extensions; `MintTo` still mints to them and unchecked
    `Transfer` bypasses pause, fee, and transfer hook. -/
theorem cpi_mint_close_recreate_extension_bypass_risk :
    ∃ s0 s1 s2 s3 s4 : T22State,
      stepCloseAndRecreateMint s0 97 500 1000 false true = .ok s1 ∧
      stepMintTo s1 99 true 1000 = .ok s2 ∧
      s3 = { s2 with mint := { s2.mint with paused := true } } ∧
      stepTransferUnchecked s3 1 1000 false = .ok s4 ∧
      s4.mint.paused = true ∧ s4.accB.amount = 1000 ∧ s4.accB.withheld = 0 ∧
      s4.hookInvoked = false :=
  counterexample_mint_close_recreate_bypasses_pausable_fee_hook

/-- **CPI Risk Spec 3 (Tier-4 PermanentDelegate — `processor.rs:474-495`)**:
    A mint's `PermanentDelegate` (when `≠ owner`) bypasses both `CpiGuard` and `owner`
    signature in CPI and takes precedence over regular `delegate` without decrementing
    `delegatedAmt`. Integrators MUST reject `tier4PermanentDelegate` mints for vaults. -/
theorem cpi_permanent_delegate_bypasses_cpi_guard :
    ∃ s0 s1 : T22State,
      s0.accA.cpiGuard = true ∧ s0.accA.delegatedAmt = 500 ∧
      stepTransferChecked s0 77 true false 500 true = .ok s1 ∧
      s1.accA.amount = 500 ∧ s1.accB.amount = 500 ∧ s1.accA.delegatedAmt = 500 :=
  counterexample_permanent_delegate_bypasses_cpi_guard_and_delegate

/-- **CPI Edge Spec 4 (Self-Transfer — `processor.rs:537-542`)**:
    Self-transfer (`source == destination`) returns `.ok` without withholding transfer fees
    or invoking the mint's `TransferHook`. -/
theorem cpi_self_transfer_skips_fee_and_hook :
    ∃ s0 s1 : T22State,
      s0.mint.hasTransferFee = true ∧ s0.mint.hasTransferHook = true ∧
      stepTransferChecked s0 1 true true 1000 false = .ok s1 ∧
      s1.accA.withheld = 0 ∧ s1.hookInvoked = false :=
  counterexample_self_transfer_skips_fee_and_hook

/-- **CPI Edge Spec 5 (INFO — `transfer_fee/processor.rs:117-167`)**:
    `WithdrawWithheldTokensFromMint` credits `destination.amount` even while `mint.paused = true`. -/
theorem cpi_withdraw_withheld_ignores_pause :
    ∃ s0 s1 : T22State,
      s0.mint.paused = true ∧
      stepWithdrawFromMint s0 98 false = .ok s1 ∧
      s1.accB.amount = 250 ∧ s1.mint.withheld = 0 :=
  counterexample_withdraw_withheld_ignores_pause

/-- **CPI Risk Classification (`TokenRiskProfile`)**:
    Any Token-2022 mint with `permanentDelegate = some d` is classified as `tier4PermanentDelegate`;
    any extension-free Token-2022 mint without `freezeAuthority` is `tier0Safe` and satisfies `isSafeMint`. -/
theorem cpi_token2022_risk_tier_classification (m : Mint) (h22 : m.programKind = .token2022) :
    (m.extensions.permanentDelegate.isSome = true →
      RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) ∧
    (m.extensions.permanentDelegate = none ∧ m.extensions.transferHook = none ∧
     m.extensions.transferFee = none ∧ m.extensions.nonTransferable = false ∧
     m.freezeAuthority = none →
      RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m) := by
  constructor
  · intro hPD
    simp [classifyMint, h22, RiskTier.ofProfile, hPD]
  · rintro ⟨hPD, hTH, hTF, hNT, hFr⟩
    have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
      simp [classifyMint, h22, RiskTier.ofProfile, hPD, hTH, hTF, hNT, hFr]
    exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩

/-- **CPI Ecosystem Spec 6 (All 3 Universal First-Principles Laws)**:
    SPL Token-2022 core satisfies `NoRiskFreeExtraction`, `GlobalVaultSolvency`, and `VaultLiveness`
    (in unpaused states without self-delegation shadowing). -/
theorem cpi_token2022_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction t22Eco attacker ∧
    GlobalVaultSolvency t22Eco ∧
    VaultLiveness t22Eco (fun s => ¬ (s.mint.hasPausable ∧ s.mint.paused) ∧ s.accA.delegate ≠ some s.accA.owner) :=
  ⟨t22_law1_no_risk_free_extraction attacker,
   t22_law2_global_vault_solvency,
   t22_law3_vault_liveness⟩

end Solana.Protocols.SplToken2022.CpiSpec
