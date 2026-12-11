/-
  Solana/Protocols/GmxSolana/PoolsCpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for GMX Solana (`GMTrade` Store Pools & GLV).

  Provides:
    1. `TokenRiskProfile` classification for GM market/collateral tokens (`Tokenkeg`)
       and GLV tokens (extension-free `Token2022` created in `InitializeGlv`).
    2. Caller-facing CPI Hoare specs (postconditions + non-interference frame conditions)
       for `marketDeposit`, `marketWithdraw`, `glvDepositGm`, and `glvWithdrawGm`.
    3. Re-exported counterexamples for integrators and protocol auditors.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.GmxSolana.PoolsGlobal

namespace Solana.Protocols.GmxSolana.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.GmxSolana

/-- Pinned target `FeatureSet` for GMX Solana (`GMTrade`). -/
def GMX_SOLANA_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Market & Collateral Mint Immunity**:
  `CreateDeposit`, `ExecuteDeposit`, `CreateWithdrawal`, `ExecuteWithdrawal`, `CreateShift`,
  `ExecuteShift`, `CreateGlvDeposit`, `ExecuteGlvDeposit`, `CreateGlvWithdrawal`,
  `ExecuteGlvWithdrawal`, and `ExecuteGlvShift` all strictly enforce `Program<'info, Token>`
  (legacy `Tokenkeg`, `.splToken`) for market (`GM`) and collateral (`long`/`short`) tokens.
  Therefore they are structurally immune to Token-2022 `TransferFee`, `TransferHook`,
  and `PermanentDelegate` (`isSafeMint m`).
-/
theorem gmx_market_and_collateral_immune_to_token2022 (m : Mint)
    (hKind : m.programKind = .splToken) :
    (classifyMint m).hasTransferFee = false ∧
    (classifyMint m).hasTransferHook = false ∧
    (classifyMint m).hasPermanentDelegate = false ∧
    (classifyMint m).isNonTransferable = false ∧
    isSafeMint m := by
  simp [classifyMint, hKind]
  exact Or.inl hKind

/--
  **GLV Token-2022 Mint Safety (`instructions/glv/management.rs:39-52`)**:
  `InitializeGlv` initializes `glv_token` as a bare `Token2022` mint (`mint::authority = store`,
  no `TransferFee`, no `TransferHook`, no `PermanentDelegate`, not `NonTransferable`).
  Hence `glv_token` satisfies `isSafeMint` and `RiskTier.tier0Safe` when `freezeAuthority = none`.
-/
theorem gmx_glv_token2022_safe_mint (glvMint : Mint)
    (hKind : glvMint.programKind = .token2022)
    (hExt  : glvMint.extensions = {})
    (hFrz  : glvMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint glvMint) = .tier0Safe ∧
    isSafeMint glvMint := by
  have hTier : RiskTier.ofProfile (classifyMint glvMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hExt, hFrz]
  exact ⟨hTier, tier0_implies_isSafeMint glvMint hTier⟩

/-! ### 2. Caller-Facing CPI Hoare Specifications (Postconditions + Frame Conditions) -/

/-- **CPI Spec 1 (`execute_deposit`)**: Preserves `PoolInvariants`, leaves `glv` completely
    unchanged (non-interference frame), and monotonically increases `gmSupply`. -/
theorem cpi_market_deposit_spec
    {s s' : GmxPoolState} {l r f rec : Nat} {p : MarketPrices}
    (hInv : PoolInvariants s)
    (hOk  : stepGmxPool s (.marketDeposit l r f rec p) = some s') :
    PoolInvariants s' ∧
    s'.glv = s.glv ∧
    s.market.gmSupply ≤ s'.market.gmSupply := by
  have hInv' := gmx_pool_step_preserves_invariants hInv hOk
  unfold stepGmxPool at hOk
  cases hd : execMarketDeposit s.market l r p f rec with
  | none => simp [hd] at hOk
  | some res =>
      rcases res with ⟨m', minted⟩
      simp [hd] at hOk; subst hOk
      rcases hInv with ⟨hDiv, hL, hS, _, _⟩
      have hDep := deposit_preserves_solvency hDiv hL hS hd
      exact ⟨hInv', rfl, hDep.2.2.2⟩

/-- **CPI Spec 2 (`execute_withdrawal`)**: Preserves `PoolInvariants` and leaves `glv`
    completely unchanged (non-interference frame). -/
theorem cpi_market_withdraw_spec
    {s s' : GmxPoolState} {b f rec : Nat} {p : MarketPrices}
    (hInv : PoolInvariants s)
    (hOk  : stepGmxPool s (.marketWithdraw b f rec p) = some s') :
    PoolInvariants s' ∧
    s'.glv = s.glv := by
  have hInv' := gmx_pool_step_preserves_invariants hInv hOk
  unfold stepGmxPool at hOk
  cases hw : execMarketWithdraw s.market b p f rec with
  | none => simp [hw] at hOk
  | some res =>
      rcases res with ⟨m', outL, outS⟩
      simp [hw] at hOk
      rcases hOk with ⟨_, rfl⟩
      exact ⟨hInv', rfl⟩

/-- **CPI Spec 3 (`execute_glv_deposit`)**: Preserves `PoolInvariants`, leaves `market`
    unchanged when depositing existing GM tokens, and increases both `glvMarketBalance`
    and `glvVaultActual` equally. -/
theorem cpi_glv_deposit_spec
    {s s' : GmxPoolState} {gmIn : Nat} {p : MarketPrices}
    (hInv : PoolInvariants s)
    (hOk  : stepGmxPool s (.glvDepositGm gmIn p) = some s') :
    PoolInvariants s' ∧
    s'.market = s.market ∧
    s'.glv.glvMarketBalance = s.glv.glvMarketBalance + gmIn ∧
    s'.glv.glvVaultActual = s.glv.glvVaultActual + gmIn := by
  have hInv' := gmx_pool_step_preserves_invariants hInv hOk
  unfold stepGmxPool at hOk
  cases hg : execGlvDepositGm s gmIn p with
  | none => simp [hg] at hOk
  | some res =>
      rcases res with ⟨s1, mint⟩
      simp [hg] at hOk; subst hOk
      unfold execGlvDepositGm at hg
      dsimp only [bind, Option.bind] at hg
      split at hg; · cases hg
      cases h1 : glvMarketVal s p true with
      | none => simp [h1] at hg
      | some gv =>
          simp [h1] at hg
          cases h2 : marketTokenAmountToUsd gmIn (s.market.poolValueUsd p false) s.market.gmSupply with
          | none => simp [h2] at hg
          | some rv =>
              simp [h2] at hg
              cases h3 : usdToMarketTokenAmount rv gv s.glv.glvSupply s.market.usdDivisor with
              | none => simp [h3] at hg
              | some gm =>
                  simp [h3] at hg
                  rcases hg with ⟨rfl, rfl⟩
                  exact ⟨hInv', rfl, rfl, rfl⟩

/-- **CPI Spec 4 (`execute_glv_withdrawal`)**: Preserves `PoolInvariants` and leaves
    `market` unchanged in the GLV-to-GM leg while decreasing `glvSupply` by `glvBurn`. -/
theorem cpi_glv_withdraw_spec
    {s s' : GmxPoolState} {glvBurn : Nat} {p : MarketPrices}
    (hInv : PoolInvariants s)
    (hOk  : stepGmxPool s (.glvWithdrawGm glvBurn p) = some s') :
    PoolInvariants s' ∧
    s'.market = s.market ∧
    s'.glv.glvSupply = s.glv.glvSupply - glvBurn := by
  have hInv' := gmx_pool_step_preserves_invariants hInv hOk
  unfold stepGmxPool at hOk
  cases hg : execGlvWithdrawGm s glvBurn p with
  | none => simp [hg] at hOk
  | some res =>
      rcases res with ⟨s1, gmOut⟩
      simp [hg] at hOk; subst hOk
      unfold execGlvWithdrawGm at hg
      dsimp only [bind, Option.bind] at hg
      split at hg; · cases hg
      cases h1 : glvMarketVal s p false with
      | none => simp [h1] at hg
      | some gv =>
          simp [h1] at hg
          cases h2 : marketTokenAmountToUsd glvBurn gv s.glv.glvSupply with
          | none => simp [h2] at hg
          | some u =>
              simp [h2] at hg
              cases h3 : usdToMarketTokenAmount u (s.market.poolValueUsd p true) s.market.gmSupply s.market.usdDivisor with
              | none => simp [h3] at hg
              | some go =>
                  simp [h3] at hg
                  rcases hg with ⟨_, rfl, rfl⟩
                  exact ⟨hInv', rfl, rfl⟩

/-! ### 3. Re-Exported Concrete Counterexamples for Integrators -/

export Solana.Protocols.GmxSolana (
  counterexample_dual_deposit_double_counts_pool_value
  counterexample_glv_full_shift_div_by_zero_dos
  counterexample_glv_zero_supply_residual_capture
)

end Solana.Protocols.GmxSolana.CpiSpec
