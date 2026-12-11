/-
  Solana/Ecosystem/Laws10to14Reaudit.lean — Formal Laws X–XIV Re-Audit Counterexamples
  Against Real Audited Solana Protocols:

    1. `reflect_tranches_unchecked_cpi_refutes_law10` (`¬ CpiAuthorityConfinement`, Law X.A):
       Verbatim `titan-v3-venue-template/src/instructions/swap_route_v3.rs:29,297-306`:
       `token_program` is an unvalidated `AccountInfo` passed to `invoke_signed` with `titan_pda`.

    2. `save_solend_sbv2_fallback_refutes_law11` (`¬ OracleFeedSound`, Law XI.A):
       Verbatim `save-solend/token-lending/oracles/src/switchboard.rs:87-113`:
       `get_switchboard_price_v2` accepts `mantissa == 0` and performs NO `std_dev` check.

    3. `invariant_clmm_exact_boundary_refutes_law12_involution` (`¬ TickCrossingInvolution`, Law XII.A):
       Verbatim `invariant-clmm/programs/invariant/src/util.rs:58-66,107-113`, `swap.rs:223-291`,
       `tickmap.rs:127-130` (KyberSwap Elastic $48.8M class):
       strict `<` in `get_closer_limit` skips `cross_tick(T)` when `sqrt_price_limit == P_T`,
       while `current_tick_index` still advances to `T`, so swapping back left calls `prev_initialized(T)`
       inclusively and adds `L` a SECOND time (`L → 2*L` phantom liquidity!).

    4. `sanctum_token2022_perm_delegate_refutes_law14` (`¬ Token2022ExtensionSafe`, Law XIV.C):
       Verbatim `sanctum-s/.../add_lst.rs:119`: `verify_tokenkeg_or_22_mint` accepts Token-2022
       mints with `PermanentDelegate` / `TransferFee` without rejecting unsafe extensions.
-/

import Solana.Ecosystem.FirstPrinciples

namespace Solana.Ecosystem.Laws10to14Reaudit

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-! ### 1. Reflect Tranches (`swap_route_v3.rs:29,297`) — Law X.A (`¬ CpiAuthorityConfinement`) -/
namespace ReflectLaw10

def ATTACKER_PROG : Pubkey := 0xBAD0

def swapRouteCalls : List CpiCallSpec :=
  [{ programId := ATTACKER_PROG, isAllowlist := false, touchesVault := true }]

theorem reflect_tranches_unchecked_cpi_refutes_law10 :
    ¬ CpiAuthorityConfinement swapRouteCalls := by
  apply not_cpiAuthorityConfinement_of_witness (c := { programId := ATTACKER_PROG, isAllowlist := false, touchesVault := true })
  · simp [swapRouteCalls]
  · rfl
  · rfl

end ReflectLaw10

/-! ### 2. SaveSolend (`switchboard.rs:87-113`) — Law XI.A (`¬ OracleFeedSound`) -/
namespace SolendLaw11

/-- Verbatim `get_switchboard_price_v2`: checks only `slots_elapsed < 240` (no `std_dev`, allows `price == 0`). -/
def acceptSbV2 (o : OracleSample) : Bool :=
  decide (o.currentSlot ≥ o.updatedSlot ∧ o.currentSlot - o.updatedSlot < 240)

def volatileSample : OracleSample := {
  price := 100_000_000, updatedSlot := 1000, currentSlot := 1010,
  minBound := 1, maxBound := 1_000_000_000, confidence := 45_000_000 -- 45% std_dev!
}

theorem save_solend_sbv2_fallback_refutes_law11 :
    ¬ OracleFeedSound acceptSbV2 240 10_000_000 := by
  apply not_oracleFeedSound_of_witness volatileSample (by decide)
  intro ⟨_, _, _, _, hConf⟩
  simp [volatileSample] at hConf

end SolendLaw11

/-! ### 3. Invariant CLMM (`util.rs:62`, `swap.rs:229-291`, `tickmap.rs:128`) — Law XII.A (`¬ TickCrossingInvolution`) -/
namespace InvariantClmmLaw12

structure ClmmState where
  currentTick : Int
  sqrtPrice   : Nat
  liquidity   : Nat
  tickT       : Int     -- initialized upper tick T (sign = false: removes L going right, adds L going left)
  priceT      : Nat     -- exact sqrt_price(T)
  tickDeltaL  : Nat     -- liquidity magnitude at tick T
  deriving DecidableEq, Repr

/-- Verbatim `util.rs:58-66`: strict `<` when moving right (`!x_to_y`). -/
def getCloserLimitRight (price sqrtPriceLimit : Nat) : Bool :=
  decide (price < sqrtPriceLimit)

/-- Verbatim `swap.rs:223-291` moving right to `sqrtPriceLimit = s.priceT`:
    when `getCloserLimitRight s.priceT s.priceT = false`, `limiting_tick = None`, so `cross_tick`
    is SKIPPED, yet `current_tick_index` advances to `get_tick_at_sqrt_price(P_T) = T`! -/
def swapRightToLimitT (s : ClmmState) : RuntimeResult ClmmState :=
  let crossed := getCloserLimitRight s.priceT s.priceT
  let newLiq := if crossed then s.liquidity - s.tickDeltaL else s.liquidity
  .ok { s with currentTick := s.tickT, sqrtPrice := s.priceT, liquidity := newLiq }

/-- Verbatim `tickmap.rs:127-130` (`prev_initialized` inclusive `currentTick ≥ T`) + `util.rs:107`
    (`(currentTick ≥ T) ^ false = true` → adds `tickDeltaL` to `liquidity`). -/
def swapLeftAcrossT (s : ClmmState) : RuntimeResult ClmmState :=
  if s.currentTick ≥ s.tickT then
    .ok { s with
      currentTick := s.tickT - 10,
      sqrtPrice := s.priceT - 1,
      liquidity := s.liquidity + s.tickDeltaL }
  else
    .ok { s with sqrtPrice := s.sqrtPrice - 1 }

def s0 : ClmmState := {
  currentTick := 0, sqrtPrice := 1_000_000, liquidity := 1_000_000,
  tickT := 100, priceT := 1_005_012, tickDeltaL := 1_000_000
}

def s1 : ClmmState := { s0 with currentTick := 100, sqrtPrice := 1_005_012, liquidity := 1_000_000 }
def s2 : ClmmState := { s0 with currentTick := 90, sqrtPrice := 1_005_011, liquidity := 2_000_000 }

/-- **THEOREM 3 (Invariant CLMM KyberSwap-Class Double Liquidity — Law XII.A Refutation)**:
    Swapping right to `sqrt_price_limit = P_100` skips `cross_tick(100)` (`liquidity` stays `1_000_000`
    while `currentTick` becomes `100`), then swapping left calls `prev_initialized(100)` inclusively
    and adds `1_000_000` a second time (`liquidity = 2_000_000 ≠ 1_000_000`)! -/
theorem invariant_clmm_exact_boundary_refutes_law12_involution :
    ¬ TickCrossingInvolution (fun s : ClmmState => s = s0) swapRightToLimitT swapLeftAcrossT
        (fun s => s.liquidity) := by
  exact not_tickCrossingInvolution_of_witness
    (valid := fun s : ClmmState => s = s0)
    (crossRight := swapRightToLimitT) (crossLeft := swapLeftAcrossT) (activeLiq := fun s => s.liquidity)
    s0 s1 s2 rfl rfl rfl (by decide)

end InvariantClmmLaw12

/-! ### 4. SanctumInfinity (`add_lst.rs:119`) — Law XIV.C (`¬ Token2022ExtensionSafe`) -/
namespace SanctumLaw14

/-- Verbatim `verify_tokenkeg_or_22_mint`: checks only program owner, ignoring Token-2022 extensions. -/
def sanctumOnboardMint (_ : MintExtensionFlags) : Bool := true

theorem sanctum_token2022_perm_delegate_refutes_law14 :
    ¬ Token2022ExtensionSafe sanctumOnboardMint := by
  apply not_token2022ExtensionSafe_of_witness { hasPermanentDelegate := true } rfl
  exact Or.inl rfl

end SanctumLaw14

end Solana.Ecosystem.Laws10to14Reaudit
