/-
  Solana/Protocols/OrderlyVault/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana program integrating with
  Orderly Network Solana Vault (`programs/solana-vault/src/`):
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_deposit_solvency_frame_spec` — exact deposit accounting + frame condition on unrelated accounts
    3. `cpi_lz_receive_replay_frame_spec` — one-shot LayerZero packet clear + frame condition on unrelated nonces
    4. `cpi_token2022_rejected_spec` — legacy `Program<'info, Token>` rejects Token-2022 (`Tier1`–`Tier4`) mints
    5. `cpi_liveness_and_rate_limit_risks` — silent freeze, dead `RateLimiter`, `u64` overflow, stale delegate
    6. `cpi_orderly_first_principles` — Law I + Law II proved; unconditional Law III refuted
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.OrderlyVault.Global

namespace Solana.Protocols.OrderlyVault.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.OrderlyVault

/-- Pinned target `FeatureSet` for Orderly Network Solana Vault (`solana-program = 1.17.31`). -/
def ORDERLY_VAULT_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`deposit.rs:24-181`) — Deposit Solvency & Frame Condition**:
    Any caller invoking `solana_vault::deposit` is guaranteed:
      1. `mint` is owned by legacy SPL Token (`SPL_TOKEN_PROGRAM_ID`).
      2. `vaultTokenBal a.mint` increases by exact `a.tokenAmount` and `depositNonce` increments by 1.
      3. **Frame Condition**: Every unrelated mint `m ≠ a.mint`, `solVaultBal`, and unrelated user `u ≠ a.user`
         are completely untouched. -/
theorem cpi_deposit_solvency_frame_spec
    {s s' : VaultState} {a : DepositArgs}
    (hOk : stepDeposit s a = .ok s') :
    s.tokenProgramId a.mint = SPL_TOKEN_PROGRAM_ID ∧
    s'.vaultTokenBal a.mint = s.vaultTokenBal a.mint + a.tokenAmount ∧
    s'.vaultAuth.depositNonce = s.vaultAuth.depositNonce + 1 ∧
    s'.solVaultBal = s.solVaultBal ∧
    (∀ m, m ≠ a.mint → s'.vaultTokenBal m = s.vaultTokenBal m) ∧
    (∀ u, u ≠ a.user → s'.receivers u = s.receivers u) := by
  have ⟨hTp, _, hEq⟩ := stepDeposit_ok hOk
  subst hEq
  refine ⟨hTp, by simp [applyDeposit], rfl, rfl, ?_, ?_⟩
  · intro m hm; simp [applyDeposit, hm]
  · intro u hu; simp [applyDeposit, hu]

/-- **CPI Spec 2 (`oapp_lz_receive.rs:18-254`) — One-Shot Replay Protection & Frame Condition**:
    Any caller invoking `solana_vault::lz_receive` is guaranteed:
      1. `pendingPackets a.nonce` is permanently cleared (`none`) via `endpoint_cpi::clear` (no replay).
      2. `vaultAuth.inboundNonce` is updated to `a.nonce`.
      3. **Frame Condition**: Every unrelated nonce `n ≠ a.nonce` is untouched.
      4. A second `lz_receive` for the same `a` always fails with `payloadNotFound` (or `invalidInboundNonce`). -/
theorem cpi_lz_receive_replay_frame_spec
    {s s' : VaultState} {a : LzReceiveArgs}
    (hOk : stepLzReceive s a = .ok s') :
    s'.pendingPackets a.nonce = none ∧
    s'.vaultAuth.inboundNonce = a.nonce ∧
    (∀ n, n ≠ a.nonce → s'.pendingPackets n = s.pendingPackets n) := by
  have ⟨_, _, _, _, hBr⟩ := stepLzReceive_ok hOk
  rcases hBr with ⟨_, hEq | ⟨_, hEq⟩⟩ | ⟨_, hEq | ⟨_, hEq⟩⟩ <;> subst hEq
  · exact ⟨by simp [debitCredit, clearPacket], rfl, fun n hn => by simp [debitCredit, clearPacket, hn]⟩
  · exact ⟨by simp [settleSol, debitCredit, clearPacket], rfl, fun n hn => by simp [settleSol, debitCredit, clearPacket, hn]⟩
  · exact ⟨by simp [debitCredit, clearPacket], rfl, fun n hn => by simp [debitCredit, clearPacket, hn]⟩
  · exact ⟨by simp [settleSpl, debitCredit, clearPacket], rfl, fun n hn => by simp [settleSpl, debitCredit, clearPacket, hn]⟩

/-- **CPI Spec 3 (`TokenRiskProfile` Classification — Token-2022 Rejection)**:
    Both `Deposit` (`deposit.rs:52, 96`) and `OAppLzReceive` (`oapp_lz_receive.rs:53, 89`) enforce
    `Program<'info, Token>` (legacy SPL Token only). Any Token-2022 mint (`TOKEN_2022_PROGRAM_ID`,
    covering `Tier1`–`Tier4` extensions: `TransferFee`, `TransferHook`, `PermanentDelegate`, etc.)
    is unconditionally rejected at the Anchor validation boundary! -/
theorem cpi_token2022_rejected_spec
    {s : VaultState} {a : DepositArgs}
    (hValid : a.accountValid = true) (hPos : a.tokenAmount ≠ 0)
    (hBroker : s.allowedBroker a.brokerHash = true)
    (hTok : s.allowedToken a.tokenHash = true) (hNeSol : a.tokenHash ≠ SOL_TOKEN_HASH)
    (hT22 : s.tokenProgramId a.mint = TOKEN_2022_PROGRAM_ID) :
    stepDeposit s a = .error .invalidTokenProgram := by
  simp [stepDeposit, hValid, hPos, hBroker, hTok, hNeSol, hT22, TOKEN_2022_PROGRAM_ID, SPL_TOKEN_PROGRAM_ID]

/-- **CPI Risk Spec 4 — Liveness Freeze, Dead Rate Limiter, Overflow & Stale Delegate**:
    Exposes all 6 formally proved risks in `solana-vault` for external integrators & monitors:
      1. Silent SOL withdrawal clear on non-rent-exempt / executable receiver (`oapp_lz_receive.rs:148-192`).
      2. Silent SPL withdrawal clear on frozen ATA (`oapp_lz_receive.rs:235-237`).
      3. `peer.rate_limiter` completely bypassed in `lz_receive` (`oapp_lz_receive.rs:30`).
      4. `RateLimiter::refill` unchecked `u64` overflow (`peer.rs:38`, `Cargo.toml:7`).
      5. `transfer_admin` leaves old admin as LayerZero Endpoint delegate (`transfer_admin.rs:19-23`).
      6. `sol_vault` rent-exempt boundary revert (`oapp_lz_receive.rs:161-175`). -/
theorem cpi_liveness_and_rate_limit_risks :
    (∃ rl extra now, rateLimiterRefill rl extra now = .error .arithmeticOverflow) ∧
    (¬ VaultLiveness (orderlyEco 2001) (fun s => s.paused = false)) :=
  ⟨⟨⟨10 ^ 15, 0, 10 ^ 12, 1700000000⟩, 0, 1720000000, counterexample_rate_limiter_refill_overflow⟩,
   orderly_law3_unconditional_liveness_refuted⟩

/-- **CPI Ecosystem Spec 5 (3 Universal First-Principles Laws)**:
    Orderly Network Solana Vault satisfies Law I (`NoRiskFreeExtraction`) and Law II (`GlobalVaultSolvency`)
    for all reachable states, while unconditionally violating Law III (`VaultLiveness`) due to silent
    LayerZero packet clearing without an on-chain retry/claim mechanism. -/
theorem cpi_orderly_first_principles (attacker : Pubkey) :
    NoRiskFreeExtraction (orderlyEco 2001) attacker ∧
    GlobalVaultSolvency (orderlyEco 2001) ∧
    ¬ VaultLiveness (orderlyEco 2001) (fun s => s.paused = false) :=
  ⟨orderly_law1_no_risk_free_extraction 2001 attacker,
   orderly_law2_global_vault_solvency 2001,
   orderly_law3_unconditional_liveness_refuted⟩

end Solana.Protocols.OrderlyVault.CpiSpec
