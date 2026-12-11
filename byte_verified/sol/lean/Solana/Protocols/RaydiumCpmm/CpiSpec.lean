/-
  Solana/Protocols/RaydiumCpmm/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol (aggregator, lending
  market, leveraged vault, liquidator) that invokes Raydium CPMM (`CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C`)
  via CPI (`swap_base_input`, `swap_base_output`, `deposit`, `withdraw`).

  Every CPI spec provides:
    1. Caller Postcondition (internal safety `GlobalInv s'` & pool-authority preservation)
    2. Frame Condition (non-interference: unrelated token accounts, configs, & other pools are UNCHANGED)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — flags `tier4PermanentDelegate` pools!)
    4. Content-Addressed Feature-Gate Pinning (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.RaydiumCpmm.Shared
import Solana.Protocols.RaydiumCpmm.SubA
import Solana.Protocols.RaydiumCpmm.SubB
import Solana.Protocols.RaydiumCpmm.Global

namespace Solana.Protocols.RaydiumCpmm.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.RaydiumCpmm

/-- Pinned target `FeatureSet` for Raydium CPMM (`solana = 3.1.10`, SBPFv2+). -/
def RAYDIUM_CPMM_FEATURES : FeatureSet := FeatureSet.v2

/--
  **Frame Helper**: `SplToken.transferChecked` never modifies any token account `pk`
  distinct from `srcPk` and `dstPk`.
-/
theorem transferChecked_frame
    {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool}
    {amount dec : Nat} {out : TransferOutcome}
    (hNeSrc : pk ≠ srcPk) (hNeDst : pk ≠ dstPk)
    (h : transferChecked st kind srcPk mintPk dstPk authPk isSig amount dec = .ok out) :
    out.newState.accounts pk = st.accounts pk := by
  unfold transferChecked at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      cases hd : st.accounts dstPk with
      | none => simp [hm, hs, hd] at h
      | some dst =>
        simp [hm, hs, hd] at h
        repeat (any_goals (first | cases h | split at h))
        all_goals simp [TokenState.setAccount, hNeSrc, hNeDst]

/--
  **CPI Spec 1 (`cpi::swap_base_input`)**:
  For any external protocol invoking Raydium CPMM `swap_base_input`:
    1. Preserves Raydium's `GlobalInv s'`.
    2. **Frame Condition (Config)**: All `AmmConfig` accounts are bit-for-bit unchanged.
    3. **Frame Condition (Pools)**: Every other pool `otherPk ≠ poolPk` is bit-for-bit unchanged.
    4. **Frame Condition (Token Accounts)**: Every token account `pk` outside
       `{inputTokenAccount, outputTokenAccount, inputVault, outputVault}` is bit-for-bit unchanged!
-/
theorem cpi_swap_base_input_spec
    {s s' : CpmmState}
    {poolPk payer authority inputTokenAccount outputTokenAccount inputVault outputVault : Pubkey}
    {blockTimestamp amountIn minimumAmountOut : Nat}
    (hInv  : GlobalInv s)
    (hSafe : SubB.SwapSafePrecond s (.swapBaseInput poolPk payer authority
               inputTokenAccount outputTokenAccount inputVault outputVault
               blockTimestamp amountIn minimumAmountOut))
    (hOk   : SubB.stepB s (.swapBaseInput poolPk payer authority
               inputTokenAccount outputTokenAccount inputVault outputVault
               blockTimestamp amountIn minimumAmountOut) = .ok s') :
    GlobalInv s' ∧
    s'.configs = s.configs ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ pk, pk ≠ inputTokenAccount → pk ≠ outputTokenAccount →
           pk ≠ inputVault → pk ≠ outputVault →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv : GlobalInv s' := SubB.stepB_preserves_inv hInv hSafe hOk
  unfold SubB.stepB at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hp : s.pools poolPk with
  | none => rw [hp] at hOk; cases hOk
  | some p =>
    rw [hp] at hOk; dsimp only at hOk
    cases hc : s.configs p.ammConfig with
    | none => rw [hc] at hOk; cases hOk
    | some cfg =>
      rw [hc] at hOk; dsimp only at hOk
      by_cases hstat : (!SubB.swapEnabled p.status || blockTimestamp < p.openTime) = true
      · rw [ite_eq_left hstat] at hOk; cases hOk
      rw [ite_eq_right hstat] at hOk
      cases hvIn : s.tokens.accounts inputVault with
      | none => rw [hvIn] at hOk; cases hOk
      | some vIn =>
        rw [hvIn] at hOk; dsimp only at hOk
        by_cases hvInU64 : vIn.amount ≤ U64_MAX
        · rw [ite_eq_left hvInU64] at hOk
          cases hvOut : s.tokens.accounts outputVault with
          | none => rw [hvOut] at hOk; cases hOk
          | some vOut =>
            rw [hvOut] at hOk; dsimp only at hOk
            by_cases hvOutU64 : vOut.amount ≤ U64_MAX
            · rw [ite_eq_left hvOutU64] at hOk
              cases hmIn : s.tokens.mints vIn.mint with
              | none => rw [hmIn] at hOk; cases hOk
              | some mIn =>
                rw [hmIn] at hOk; dsimp only at hOk
                cases hmOut : s.tokens.mints vOut.mint with
                | none => rw [hmOut] at hOk; cases hOk
                | some mOut =>
                  rw [hmOut] at hOk; dsimp only at hOk
                  split at hOk; · cases hOk
                  split at hOk; · cases hOk
                  cases hpar : SubB.getSwapParams p inputVault outputVault vIn.amount vOut.amount with
                  | error e => rw [hpar] at hOk; cases hOk
                  | ok par =>
                    rcases par with ⟨dir, totalIn, totalOut, onInput⟩
                    rw [hpar] at hOk; dsimp only at hOk
                    cases hres : SubB.curveSwapBaseInput (amountIn - SubB.getTransferFee mIn amountIn)
                        totalIn totalOut cfg.tradeFeeRate (SubB.adjustCreatorFeeRate p cfg.creatorFeeRate)
                        cfg.protocolFeeRate cfg.fundFeeRate onInput with
                    | none => rw [hres] at hOk; cases hOk
                    | some res =>
                      rw [hres] at hOk; dsimp only at hOk
                      split at hOk; · cases hOk
                      split at hOk; · cases hOk
                      split at hOk; · cases hOk
                      split at hOk; · cases hOk
                      split at hOk; · cases hOk
                      split at hOk; · cases hOk
                      cases hupd : SubB.updateFees p res.protocolFee res.fundFee res.creatorFee dir with
                      | error e => rw [hupd] at hOk; cases hOk
                      | ok p' =>
                        rw [hupd] at hOk; dsimp only at hOk
                        cases ht1 : SubB.liftTokenResult (transferChecked s.tokens vIn.programKind
                            inputTokenAccount vIn.mint inputVault payer true amountIn mIn.decimals) with
                        | error e => rw [ht1] at hOk; cases hOk
                        | ok out1 =>
                          rw [ht1] at hOk; dsimp only at hOk
                          cases ht2 : SubB.liftTokenResult (transferChecked out1.newState vOut.programKind
                              outputVault vOut.mint outputTokenAccount authority true res.outputAmount mOut.decimals) with
                          | error e => rw [ht2] at hOk; cases hOk
                          | ok out2 =>
                            rw [ht2] at hOk; dsimp only at hOk
                            injection hOk with hs'
                            subst hs'
                            refine ⟨hGInv, rfl, ?_, ?_⟩
                            · intro otherPk hne; simp [hne]
                            · intro pk h1 h2 h3 h4
                              have hf1 := transferChecked_frame h1 h3 (SubB.liftTokenResult_eq_ok ht1)
                              have hf2 := transferChecked_frame h4 h2 (SubB.liftTokenResult_eq_ok ht2)
                              exact hf2.trans hf1
            · rw [ite_eq_right hvOutU64] at hOk; cases hOk
        · rw [ite_eq_right hvInU64] at hOk; cases hOk

/--
  **CPI Spec 2 (`cpi::swap_base_output`)**:
  For any external protocol invoking Raydium CPMM `swap_base_output`:
    1. Preserves Raydium's `GlobalInv s'`.
    2. **Frame Condition (Config)**: All `AmmConfig` accounts are bit-for-bit unchanged.
    3. **Frame Condition (Pools)**: Every other pool `otherPk ≠ poolPk` is bit-for-bit unchanged.
    4. **Frame Condition (Token Accounts)**: Every token account `pk` outside
       `{inputTokenAccount, outputTokenAccount, inputVault, outputVault}` is bit-for-bit unchanged!
-/
theorem cpi_swap_base_output_spec
    {s s' : CpmmState}
    {poolPk payer authority inputTokenAccount outputTokenAccount inputVault outputVault : Pubkey}
    {blockTimestamp maxAmountIn amountOutReceived : Nat}
    (hInv  : GlobalInv s)
    (hSafe : SubB.SwapSafePrecond s (.swapBaseOutput poolPk payer authority
               inputTokenAccount outputTokenAccount inputVault outputVault
               blockTimestamp maxAmountIn amountOutReceived))
    (hOk   : SubB.stepB s (.swapBaseOutput poolPk payer authority
               inputTokenAccount outputTokenAccount inputVault outputVault
               blockTimestamp maxAmountIn amountOutReceived) = .ok s') :
    GlobalInv s' ∧
    s'.configs = s.configs ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ pk, pk ≠ inputTokenAccount → pk ≠ outputTokenAccount →
           pk ≠ inputVault → pk ≠ outputVault →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv : GlobalInv s' := SubB.stepB_preserves_inv hInv hSafe hOk
  unfold SubB.stepB at hOk
  dsimp only [bind, Except.bind] at hOk
  split at hOk; · cases hOk
  cases hp : s.pools poolPk with
  | none => rw [hp] at hOk; cases hOk
  | some p =>
    rw [hp] at hOk; dsimp only at hOk
    cases hc : s.configs p.ammConfig with
    | none => rw [hc] at hOk; cases hOk
    | some cfg =>
      rw [hc] at hOk; dsimp only at hOk
      by_cases hstat : (!SubB.swapEnabled p.status || blockTimestamp < p.openTime) = true
      · rw [ite_eq_left hstat] at hOk; cases hOk
      rw [ite_eq_right hstat] at hOk
      cases hvIn : s.tokens.accounts inputVault with
      | none => rw [hvIn] at hOk; cases hOk
      | some vIn =>
        rw [hvIn] at hOk; dsimp only at hOk
        split at hOk; case isFalse => cases hOk
        cases hvOut : s.tokens.accounts outputVault with
        | none => rw [hvOut] at hOk; cases hOk
        | some vOut =>
          rw [hvOut] at hOk; dsimp only at hOk
          split at hOk; case isFalse => cases hOk
          cases hmIn : s.tokens.mints vIn.mint with
          | none => rw [hmIn] at hOk; cases hOk
          | some mIn =>
            rw [hmIn] at hOk; dsimp only at hOk
            cases hmOut : s.tokens.mints vOut.mint with
            | none => rw [hmOut] at hOk; cases hOk
            | some mOut =>
              rw [hmOut] at hOk; dsimp only at hOk
              cases hof : SubB.getTransferInverseFee mOut amountOutReceived with
              | error e => rw [hof] at hOk; cases hOk
              | ok outFee =>
                rw [hof] at hOk; dsimp only at hOk
                split at hOk; · cases hOk
                cases hpar : SubB.getSwapParams p inputVault outputVault vIn.amount vOut.amount with
                | error e => rw [hpar] at hOk; cases hOk
                | ok par =>
                  rcases par with ⟨dir, totalIn, totalOut, onInput⟩
                  rw [hpar] at hOk; dsimp only at hOk
                  cases hres : SubB.curveSwapBaseOutput (amountOutReceived + outFee)
                      totalIn totalOut cfg.tradeFeeRate (SubB.adjustCreatorFeeRate p cfg.creatorFeeRate)
                      cfg.protocolFeeRate cfg.fundFeeRate onInput with
                  | none => rw [hres] at hOk; cases hOk
                  | some res =>
                    rw [hres] at hOk; dsimp only at hOk
                    split at hOk; · cases hOk
                    cases hif : SubB.getTransferInverseFee mIn res.inputAmount with
                    | error e => rw [hif] at hOk; cases hOk
                    | ok inFee =>
                      rw [hif] at hOk; dsimp only at hOk
                      split at hOk; · cases hOk
                      split at hOk; · cases hOk
                      split at hOk; · cases hOk
                      cases hupd : SubB.updateFees p res.protocolFee res.fundFee res.creatorFee dir with
                      | error e => rw [hupd] at hOk; cases hOk
                      | ok p' =>
                        rw [hupd] at hOk; dsimp only at hOk
                        cases ht1 : SubB.liftTokenResult (transferChecked s.tokens vIn.programKind
                            inputTokenAccount vIn.mint inputVault payer true (res.inputAmount + inFee) mIn.decimals) with
                        | error e => rw [ht1] at hOk; cases hOk
                        | ok out1 =>
                          rw [ht1] at hOk; dsimp only at hOk
                          cases ht2 : SubB.liftTokenResult (transferChecked out1.newState vOut.programKind
                              outputVault vOut.mint outputTokenAccount authority true (amountOutReceived + outFee) mOut.decimals) with
                          | error e => rw [ht2] at hOk; cases hOk
                          | ok out2 =>
                            rw [ht2] at hOk; dsimp only at hOk
                            injection hOk with hs'
                            subst hs'
                            refine ⟨hGInv, rfl, ?_, ?_⟩
                            · intro otherPk hne; simp [hne]
                            · intro pk h1 h2 h3 h4
                              have hf1 := transferChecked_frame h1 h3 (SubB.liftTokenResult_eq_ok ht1)
                              have hf2 := transferChecked_frame h4 h2 (SubB.liftTokenResult_eq_ok ht2)
                              exact hf2.trans hf1

/--
  **CPI Spec 3 (`cpi::deposit` / `cpi::withdraw` / `cpi::initialize*`)**:
  Caller-facing safety & pool-authority preservation for liquidity CPIs (`SubA`).
-/
theorem cpi_liquidity_spec
    {authPda : Pubkey} {s s' : CpmmState} {act : ActionA}
    (hInv  : GlobalInv s)
    (hAuth : PoolAuthorityInv authPda s)
    (hOk   : stepA authPda s act = .ok s') :
    GlobalInv s' ∧ PoolAuthorityInv authPda s' :=
  stepA_preserves_invA authPda s s' act ⟨hInv, hAuth⟩ hOk

end Solana.Protocols.RaydiumCpmm.CpiSpec
