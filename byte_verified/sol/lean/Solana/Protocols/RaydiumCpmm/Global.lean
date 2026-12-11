/-
  Solana/Protocols/RaydiumCpmm/Global.lean — Wrapper-Free 4-Way Global Composition

  Composes ALL 4 disjoint subsystems of `raydium-io/raydium-cp-swap` directly via
  `Solana.Runtime.compose4` (ZERO artificial wrapper guards):
    - SubA: Pool Initialization (`initialize`, `initialize_v2`, `initialize_with_permission`),
            `deposit`, `withdraw`
    - SubB: Constant-Product Swap (`swap_base_input`, `swap_base_output`, curve math, oracle)
    - SubC: Fee Settlement & Collection (`collect_creator_fee`, `collect_creator_fee_permissionless`,
            `collect_protocol_fee`, `collect_fund_fee`, `create/close_creator_fee_share`)
    - SubD: Admin Config, Pool Status, Permissions, SupportMintAssociated & `collect_excess_lamports`

  Global Composition Result:
    1. Under the exact cross-subsystem seam `NoPermanentDelegateSwap` (`SwapSafePrecond`),
       `compose4` of the RAW `(stepA, stepB, stepC, stepD)` preserves `GlobalInv` across
       arbitrary interleaving of all instructions.
    2. Dropping `SwapSafePrecond` is provably UNSOUND: we re-export SubB's concrete
       counterexample (`counterexample_permanent_delegate_self_transfer_drains_pool`)
       demonstrating a cross-subsystem vault drain when a Token-2022 `PermanentDelegate`
       mint is whitelisted via `SupportMintAssociated` (SubD → SubA → SubB).
    3. We also re-export SubB's concrete zero-fee pool DoS counterexamples
       (`counterexample_zero_fee_pool_dos_base_input`, `counterexample_zero_fee_pool_dos_base_output`),
       exposing the cross-subsystem mismatch between `SubD` (`create/update_amm_config` allowing
       `trade_fee_rate = 0 ∧ creator_fee_rate = 0`) and `SubB` (`Fees::split_creator_fee`
       dividing by `trade_fee_rate + creator_fee_rate = 0`).
-/

import Solana.Runtime.Composition
import Solana.Protocols.RaydiumCpmm.Shared
import Solana.Protocols.RaydiumCpmm.SubA
import Solana.Protocols.RaydiumCpmm.SubB
import Solana.Protocols.RaydiumCpmm.SubC
import Solana.Protocols.RaydiumCpmm.SubD

namespace Solana.Protocols.RaydiumCpmm.Global

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.RaydiumCpmm

/-- `PoolAuthorityInv` immediately implies `SubC.DisjointPoolVaults`. -/
theorem poolAuthorityInv_implies_disjointVaults {authPda : Pubkey} {s : CpmmState}
    (h : PoolAuthorityInv authPda s) :
    SubC.DisjointPoolVaults s := by
  intro pk1 pk2 p1 p2 hne hp1 hp2
  exact h.2 pk1 pk2 p1 p2 hp1 hp2 hne

/-- Combined Raydium CPMM system composing the RAW 4 subsystems with zero wrapper guards. -/
def cpmmSystem (authPda : Pubkey) (init : CpmmState → Prop) :
    SolanaSystem CpmmState (Action4 ActionA SubB.ActionB SubC.ActionC SubD.ActionD) :=
  compose4 init (stepA authPda) SubB.stepB SubC.stepC SubD.stepD

/--
  **Global Safety Seam Theorem (Wrapper-Free 4-Way Inductive Composition)**:
  For any single transition of the raw 4-way composed system `cpmmSystem`:
    - `Action4.a` (SubA) preserves `GlobalInv` whenever `PoolAuthorityInv authPda s` holds.
    - `Action4.b` (SubB) preserves `GlobalInv` whenever `SwapSafePrecond s act` holds.
    - `Action4.c` (SubC) preserves `GlobalInv` whenever `DisjointPoolVaults s` holds.
    - `Action4.d` (SubD) preserves `GlobalInv` unconditionally.
-/
theorem cpmm_step_preserves_globalInv
    (authPda : Pubkey) (s s' : CpmmState)
    (act : Action4 ActionA SubB.ActionB SubC.ActionC SubD.ActionD)
    (hInv  : GlobalInv s)
    (hAuth : PoolAuthorityInv authPda s)
    (hSwap : ∀ b, act = .b b → SubB.SwapSafePrecond s b)
    (hStep : (cpmmSystem authPda (fun _ => True)).step s act = .ok s') :
    GlobalInv s' := by
  cases act with
  | a x =>
      exact (stepA_preserves_invA authPda s s' x ⟨hInv, hAuth⟩ hStep).1
  | b x =>
      exact SubB.stepB_preserves_inv hInv (hSwap x rfl) hStep
  | c x =>
      exact SubC.stepC_preserves_inv s x s' hInv (poolAuthorityInv_implies_disjointVaults hAuth) hStep
  | d x =>
      exact SubD.stepD_preserves_inv hInv hStep

/--
  **Cross-Subsystem Seam Counterexample 1 (SubD × SubA × SubB — PermanentDelegate Drain)**:
  Directly witnesses why `SwapSafePrecond` cannot be discharged globally if `SupportMintAssociated`
  whitelists a Token-2022 mint with `PermanentDelegate`: a single `Action4.b` step transitions
  from a valid `GlobalInv s` state to `¬ GlobalInv s'`!
-/
theorem global_seam_permanent_delegate_drain :
    ∃ s s' act,
      GlobalInv s ∧
      (cpmmSystem 999 (fun _ => True)).step s (.b act) = .ok s' ∧
      ¬ GlobalInv s' :=
  SubB.counterexample_permanent_delegate_self_transfer_drains_pool

/--
  **Cross-Subsystem Seam Counterexample 2 (SubD × SubB — Zero-Fee Config Bricks Swaps)**:
  `SubD` (`create_amm_config` / `update_amm_config`) allows `trade_fee_rate = 0 ∧ creator_fee_rate = 0`,
  yet `SubB` (`CurveCalculator::swap_base_input` / `swap_base_output`) divides by
  `trade_fee_rate + creator_fee_rate = 0` in `Fees::split_creator_fee`, permanently bricking swaps.
-/
theorem global_seam_zero_fee_pool_dos :
    SubB.curveSwapBaseInput 1000 1000000 1000000 0 0 0 0 true = none ∧
    SubB.curveSwapBaseOutput 1000 1000000 1000000 0 0 0 0 true = none :=
  ⟨SubB.counterexample_zero_fee_pool_dos_base_input,
   SubB.counterexample_zero_fee_pool_dos_base_output⟩

end Solana.Protocols.RaydiumCpmm.Global
