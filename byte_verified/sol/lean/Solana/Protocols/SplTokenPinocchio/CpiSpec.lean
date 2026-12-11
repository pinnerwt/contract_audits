/-
  Solana/Protocols/SplTokenPinocchio/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana DeFi protocol integrating with
  SPL Token Pinocchio (`p-token`, `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`):
    1. Pinned `FeatureSet` (`FeatureSet.v2`)
    2. `cpi_ptoken_unchecked_arith_sound`: proves Pinocchio's unchecked `+`/`-` in
       `transfer`/`mint_to`/`burn`/`unwrap_lamports` never overflows or underflows under `PTokenInv`
    3. `cpi_ptoken_delegate_self_revoke_diff`: INFO differential spec (`revoke.rs:38-51` vs `processor.rs:407-417`)
    4. `cpi_ptoken_self_unwrap_recoverable`: INFO edge spec (`unwrap_lamports.rs:88-106`, `sync_native.rs:37-44`)
    5. `cpi_ptoken_validate_owner_t22_boundary`: INFO defense-in-depth spec (`processor/mod.rs:118-146`)
    6. `cpi_ptoken_risk_tier_classification`: `TokenRiskProfile` integration (`tier0Safe` vs `tier1FreezeAuth`)
    7. `cpi_ptoken_first_principles`: all 3 Universal First-Principles Laws
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.SplTokenPinocchio.Global

namespace Solana.Protocols.SplTokenPinocchio.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.SplTokenPinocchio

/-- Pinned target `FeatureSet` for SPL Token Pinocchio (`p-token`). -/
def PTOKEN_CPI_FEATURES : FeatureSet := PTOKEN_FEATURES

/-- **CPI Spec 1 (Unchecked Arithmetic Soundness — `shared/transfer.rs:172,179,187`,
    `shared/mint_to.rs:72`, `shared/burn.rs:94`, `unwrap_lamports.rs:98,105`)**:
    Under `PTokenInv`, every unchecked `+`/`-` in Pinocchio stays within `[0, u64::MAX]`
    without wrapping. -/
theorem cpi_ptoken_unchecked_arith_sound (s : PTokenState) (amt : Nat) (hInv : PTokenInv s)
    (hOpenA : s.accA.closed = false) (hAmt : amt ≤ s.accA.amount) :
    (s.isNativeSys = false →
      s.accB.amount + amt ≤ PTOKEN_U64_MAX ∧
      amt ≤ s.mint.supply) ∧
    (s.isNativeSys = true →
      amt ≤ s.accA.lamports ∧
      s.accB.lamports + amt ≤ PTOKEN_U64_MAX ∧
      s.extLamports + amt ≤ PTOKEN_U64_MAX) :=
  unchecked_arithmetic_safe s amt hInv hOpenA hAmt

/-- **CPI Differential Spec 2 (INFO — `revoke.rs:38-51` vs `program/src/processor.rs:407-417`)**:
    Pinocchio allows a delegate to self-revoke (Classic rejects with `OwnerMismatch`),
    and leaves the cleared delegate's 32-byte pubkey payload non-zero in account data. -/
theorem cpi_ptoken_delegate_self_revoke_diff :
    ∃ s0 s1 : PTokenState,
      stepRevokeClassic s0 5 = .error (perr 4) ∧
      stepRevokePinocchio s0 5 = .ok s1 ∧
      s1.accA.delegate = none ∧ s1.accA.delegatedAmt = 0 ∧ s1.accA.staleDelegateKey = 5 :=
  diff_revoke_delegate_self_revoke

/-- **CPI Edge Spec 3 (INFO — `unwrap_lamports.rs:88-106`, `sync_native.rs:37-44`)**:
    Self-unwrapping a native WSOL account (`source == destination`) decrements `amount`
    without moving `lamports`; a subsequent `SyncNative` restores `amount` with zero SOL loss. -/
theorem cpi_ptoken_self_unwrap_recoverable :
    ∃ s0 s1 s2 : PTokenState,
      stepUnwrapLamports s0 1 (some 400) true = .ok s1 ∧
      s1.accA.amount = 600 ∧ s1.accA.lamports = s0.accA.lamports ∧
      stepSyncNative s1 = .ok s2 ∧
      s2.accA.amount = 1000 ∧ s2.accA.lamports = s0.accA.lamports :=
  diff_unwrap_lamports_self_desync_recoverable

/-- **CPI Differential Spec 4 (INFO — `processor/mod.rs:118-146` vs `processor.rs:998-1021`)**:
    Pinocchio accepts `TOKEN_2022_PROG_ID`-owned 355-byte accounts as `Multisig` without checking
    `m ≥ 1` (relying on Token-2022's 355→356 byte padding rule for non-multisig extended accounts). -/
theorem cpi_ptoken_validate_owner_t22_boundary :
    ∃ acc : MultisigAcc,
      validateOwnerClassic acc.key acc [] = .error (perr 11) ∧
      validateOwnerPinocchio acc.key acc [] = .ok () :=
  diff_validate_owner_t22_355byte_zero_signer

/-- **CPI Risk Classification (`TokenRiskProfile`)**:
    Any classic SPL Token mint (`programKind = .splToken`) without `freezeAuthority` is
    `tier0Safe` and satisfies `isSafeMint`; any classic mint with `freezeAuthority = some _`
    is `tier2FreezeOrNonTransferable`. -/
theorem cpi_ptoken_risk_tier_classification (m : Mint) (hClassic : m.programKind = .splToken) :
    (m.freezeAuthority = none →
      RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m) ∧
    (m.freezeAuthority.isSome = true →
      RiskTier.ofProfile (classifyMint m) = .tier2FreezeOrNonTransferable) := by
  constructor
  · intro hNoFr
    have hTier : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
      simp [classifyMint, hClassic, RiskTier.ofProfile, hNoFr]
    exact ⟨hTier, tier0_implies_isSafeMint m hTier⟩
  · intro hFr
    simp [classifyMint, hClassic, RiskTier.ofProfile, hFr]

/-- **CPI Ecosystem Spec 5 (All 3 Universal First-Principles Laws)**:
    SPL Token Pinocchio (`p-token`) satisfies `NoRiskFreeExtraction`, `GlobalVaultSolvency`,
    and `VaultLiveness` across arbitrary instruction interleaving. -/
theorem cpi_ptoken_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction ptokenEco attacker ∧
    GlobalVaultSolvency ptokenEco ∧
    VaultLiveness ptokenEco PTokenUnpaused :=
  ⟨ptoken_noRiskFreeExtraction attacker,
   ptoken_globalVaultSolvency,
   ptoken_vaultLiveness⟩

end Solana.Protocols.SplTokenPinocchio.CpiSpec
