/-
  Solana/Ecosystem/Laws5to9Reaudit.lean — Formal Laws V–IX Re-Audit Counterexamples
  on Existing Solana Lean 4 Protocol Models:

    1. `marinade_macro_split_refutes_law5` (`¬ NoSplitAmplification`, Law V.B):
       Directly over verbatim `LiqPoolState.linearFee` + `feeApply` (`Marinade/Global.lean:96-127`),
       splitting a `10_000` SOL liquid unstake into `5_000 + 5_000` yields strictly more SOL
       (`9_768_500 > 9_700_000`, saving `68.5 SOL` = 22.8% of the fee!).

    2. `marinade_dust_split_refutes_law5` (`¬ NoSplitAmplification`, Law V.B):
       Floor-rounded `feeApply 30 666 = 1` vs `feeApply 30 333 = 0`, giving 100% dust fee bypass.

    3. `saber_withdraw_fee_split_refutes_law5` (`¬ NoSplitAmplification`, Law V.B):
       Verbatim `SaberStableSwap` floor `withdraw_fee` (`50 / 10_000`): splitting `300` into
       `150 + 150` bypasses the fee completely (`300 > 299`).
-/

import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.Marinade.Global

namespace Solana.Ecosystem.Laws5to9Reaudit

open Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.Marinade

/-! ### 1. Marinade (`Solana/Protocols/Marinade/Global.lean`) — Law V.B (`¬ NoSplitAmplification`) -/

def marinadePool : LiqPoolState := {
  lpMint := 1, msolLeg := 2,
  lpLiquidityTarget := 10_000_000,  -- 10,000 SOL (scaled by 1,000)
  lpMaxFeeBp := 300,                -- 3.00%
  lpMinFeeBp := 30,                 -- 0.30%
  treasuryCutBp := 0, lpSupply := 10_000_000, liquiditySolCap := 100_000_000
}

/-- Verbatim `liquid_unstake.rs:81-96` output for 1:1 mSOL/SOL given current `avail` SOL in pool. -/
def marinadeOut (avail amt : Nat) : Nat :=
  let afterLamports := avail - amt
  let feeBp := marinadePool.linearFee afterLamports
  amt - feeApply feeBp amt

def marinadeApply (avail amt : Nat) : Nat :=
  avail - marinadeOut avail amt

/--
  **THEOREM 1 (Marinade Macro Split Amplification — Law V.B Refutation)**:
  At `avail = 10_000 SOL` (`10_000_000` milli-SOL):
    - Single unstake of `10_000 SOL` pays `300 bps` on the entire amount → `9_700.000 SOL`.
    - Splitting into `5_000 + 5_000 SOL` pays `165 bps` then `298 bps` → `9_768.500 SOL`.
  Strictly violates `NoSplitAmplification` (`+68.5 SOL` = 22.8% fee reduction!).
-/
theorem marinade_macro_split_refutes_law5 :
    ¬ NoSplitAmplification (fun _ : Nat => True) marinadeApply marinadeOut := by
  apply not_noSplitAmplification_of_witness 10_000_000 5_000_000 5_000_000 trivial
  decide

/-- **THEOREM 2 (Marinade Dust Floor-Fee Split — Law V.B Refutation)**:
    At `avail = 20_000 SOL` (`fee = 30 bps`), single `666` pays `fee = 1` (`665` out),
    while `333 + 333` pays `0 + 0` (`666 > 665`). -/
theorem marinade_dust_split_refutes_law5 :
    ¬ NoSplitAmplification (fun _ : Nat => True) marinadeApply marinadeOut := by
  apply not_noSplitAmplification_of_witness 20_000_000 333 333 trivial
  decide

/-! ### 2. SaberStableSwap (`stable-swap-math/src/math.rs:72-105`) — Law V.B (`¬ NoSplitAmplification`) -/

/-- Verbatim balanced withdrawal net output (`withdraw_fee = 50 / 10_000`, floor division). -/
def saberWithdrawOut (_ : Unit) (amt : Nat) : Nat :=
  amt - (amt * 50) / 10_000

theorem saber_withdraw_fee_split_refutes_law5 :
    ¬ NoSplitAmplification (fun _ : Unit => True) (fun s _ => s) saberWithdrawOut := by
  apply not_noSplitAmplification_of_witness () 150 150 trivial
  decide

end Solana.Ecosystem.Laws5to9Reaudit
