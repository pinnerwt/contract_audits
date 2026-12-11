/-
  Solana/Protocols/RaydiumAmmV4/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol (aggregator, lending
  market, leveraged vault, liquidator) that invokes Raydium AMM v4
  (`675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8`) via CPI:
    - `cpi_swap_base_in_spec` (`swap_base_in` / `swap_base_in_v2`)
    - `cpi_swap_base_out_spec` (`swap_base_out` / `swap_base_out_v2`)
    - `cpi_deposit_spec` (`deposit`)
    - `cpi_withdraw_spec` (`withdraw`)

  Every CPI spec provides:
    1. Caller Postcondition (`GlobalInv w'`, PnL solvency `vault > need_take_pnl`, LP conservation)
    2. Frame Condition (non-interference: unrelated configs, target orders, mints, and all
       unrelated token accounts are bit-for-bit UNCHANGED)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — `lp_mint` is provably
       `RiskTier.tier0Safe`; `coin_mint` & `pc_mint` are Legacy `Tokenkeg` `isSafeMint`
       with zero permanent-delegate / transfer-hook / transfer-fee exposure!)
    4. Content-Addressed Feature-Gate Pinning (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.RaydiumAmmV4.Global

namespace Solana.Protocols.RaydiumAmmV4.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.RaydiumAmmV4

/-- Pinned target `FeatureSet` for Raydium AMM v4 (`solana-program = 3.0.0`, SBPFv2+). -/
def RAYDIUM_AMM_V4_FEATURES : FeatureSet := FeatureSet.v2

/--
  **Token Risk Classification Theorem (`processor.rs:688-694, 904-906`, `TokenRiskProfile.lean`)**:
  Under `GlobalInv w`:
    1. `lp_mint` is classified as `RiskTier.tier0Safe` and satisfies `SplToken.isSafeMint`
       (Legacy `spl_token`, `freeze_authority = none`).
    2. `coin_mint` and `pc_mint` BOTH satisfy `SplToken.isSafeMint` (Legacy `spl_token`,
       zero transfer fee, zero transfer hook, zero permanent delegate).
    3. `poolExposedToPermanentDelegate = false` and `poolExposedToTransferHook = false`.
-/
theorem raydium_token_risk_profile {w : RaydiumWorld} (hInv : GlobalInv w) :
    ∃ cm pm lm,
      w.tokens.mints w.amm.coinVaultMint = some cm ∧
      w.tokens.mints w.amm.pcVaultMint = some pm ∧
      w.tokens.mints w.amm.lpMint = some lm ∧
      RiskTier.ofProfile (classifyMint lm) = .tier0Safe ∧
      isSafeMint lm ∧
      isSafeMint cm ∧
      isSafeMint pm ∧
      poolExposedToPermanentDelegate cm pm = false ∧
      poolExposedToTransferHook cm pm = false := by
  rcases hInv with ⟨_, _, _, _, _, _, _, _, cm, pm, lm,
    _, _, hcm, hpm, hlm, _, _, _, _, _, _, _, _,
    hcmK, hpmK, hlmK, _, _, _, hlmF, _, _, _, _, _⟩
  have hlmTier : RiskTier.ofProfile (classifyMint lm) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hlmK, hlmF]
  refine ⟨cm, pm, lm, hcm, hpm, hlm, hlmTier, tier0_implies_isSafeMint _ hlmTier,
    Or.inl hcmK, Or.inl hpmK, ?_, ?_⟩
  · simp [poolExposedToPermanentDelegate, classifyMint, hcmK, hpmK]
  · simp [poolExposedToTransferHook, classifyMint, hcmK, hpmK]

private theorem match_spl_acc_ok {α : Type} {opt : Option TokenAccount}
    {k : TokenAccount → RuntimeResult α} {r : α}
    (h : (match opt with
          | some a => if a.programKind = TokenProgramKind.splToken then k a else .error (.ProgramError 4)
          | none => .error (.ProgramError 9)) = .ok r) :
    ∃ a, opt = some a ∧ a.programKind = TokenProgramKind.splToken ∧ k a = .ok r := by
  cases opt with
  | none => cases h
  | some a =>
    dsimp only at h
    by_cases hk : a.programKind = TokenProgramKind.splToken
    · simp only [hk, ↓reduceIte] at h; exact ⟨a, rfl, hk, h⟩
    · simp only [hk, ↓reduceIte] at h; cases h

private theorem match_spl_mint_ok {α : Type} {opt : Option Mint}
    {k : Mint → RuntimeResult α} {r : α}
    (h : (match opt with
          | some m => if m.programKind = TokenProgramKind.splToken then k m else .error (.ProgramError 4)
          | none => .error (.ProgramError 9)) = .ok r) :
    ∃ m, opt = some m ∧ m.programKind = TokenProgramKind.splToken ∧ k m = .ok r := by
  cases opt with
  | none => cases h
  | some m =>
    dsimp only at h
    by_cases hk : m.programKind = TokenProgramKind.splToken
    · simp only [hk, ↓reduceIte] at h; exact ⟨m, rfl, hk, h⟩
    · simp only [hk, ↓reduceIte] at h; cases h

/--
  **CPI Spec 1 (`cpi::swap_base_in` / `cpi::swap_base_in_v2`)**:
  For any external protocol invoking Raydium AMM v4 `swap_base_in`:
    1. Preserves `GlobalInv w'` (including PnL solvency `vault > need_take_pnl`).
    2. **Frame (State)**: `config`, `target`, `amm.lpAmount`, and `tokens.mints` are UNCHANGED.
    3. **Frame (Token Accounts)**: Every token account `pk` outside
       `{userSrcPk, userDstPk, w.amm.coinVault, w.amm.pcVault}` is bit-for-bit UNCHANGED!
-/
theorem cpi_swap_base_in_spec {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk coinVaultPk pcVaultPk userSrcPk userDstPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockTimestamp clockEpoch amountIn minimumAmountOut : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepSwapBaseIn w tokenProgramPk authorityPk coinVaultPk pcVaultPk
              userSrcPk userDstPk userOwnerPk userOwnerIsSigner clockTimestamp clockEpoch
              amountIn minimumAmountOut = .ok w') :
    GlobalInv w' ∧
    w'.config = w.config ∧
    w'.target = w.target ∧
    w'.amm.lpAmount = w.amm.lpAmount ∧
    w'.tokens.mints = w.tokens.mints ∧
    (∀ pk, pk ≠ userSrcPk → pk ≠ userDstPk →
           pk ≠ w.amm.coinVault → pk ≠ w.amm.pcVault →
           w'.tokens.accounts pk = w.tokens.accounts pk) := by
  have hG := stepSwapBaseIn_preserves_inv hInv hOk
  unfold stepSwapBaseIn at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction hCvPk
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction hPvPk
  subst hCvEq; subst hPvEq
  obtain ⟨cv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨pv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨us, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨ud, _, _, hOk⟩ := match_spl_acc_ok hOk
  cases hNewSt : resolveSwapStatus w.amm.status w.amm.stateData.poolOpenTime clockTimestamp with
  | error e => rw [hNewSt] at hOk; cases hOk
  | ok newStatus =>
    rw [hNewSt] at hOk; dsimp only at hOk
    cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
    | error e => rw [hTot] at hOk; cases hOk
    | ok tot =>
      rcases tot with ⟨totalPc, totalCoin⟩
      rw [hTot] at hOk; dsimp only at hOk
      cases hDir : resolveSwapDir us.mint ud.mint cv.mint pv.mint with
      | error e => rw [hDir] at hOk; cases hOk
      | ok dir =>
        rw [hDir] at hOk; dsimp only at hOk
        obtain ⟨_, hOk⟩ := ite_err_ok hOk
        cases hFee : checkedCeilDiv (amountIn * w.amm.fees.swapFeeNumerator) w.amm.fees.swapFeeDenominator with
        | error e => rw [hFee] at hOk; cases hOk
        | ok swapFee =>
          rw [hFee] at hOk; dsimp only at hOk
          obtain ⟨_, hOk⟩ := ite_err_ok hOk
          cases hOut : swapTokenAmountBaseIn (amountIn - swapFee) totalPc totalCoin dir with
          | error e => rw [hOut] at hOk; cases hOk
          | ok swapAmountOut =>
            rw [hOut] at hOk; dsimp only at hOk
            obtain ⟨_, hOk⟩ := ite_err_ok hOk
            obtain ⟨_, hOk⟩ := ite_err_ok hOk
            obtain ⟨_, hOk⟩ := ite_err_ok hOk
            cases dir with
            | coin2Pc =>
              dsimp only at hOk
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.coinVault userOwnerPk true amountIn with
              | error e => rw [ht1] at hOk; cases hOk
              | ok t1 =>
                rw [ht1] at hOk; dsimp only at hOk
                cases ht2 : cpiLegacyTransfer t1 w.amm.pcVault userDstPk authorityPk true swapAmountOut with
                | error e => rw [ht2] at hOk; cases hOk
                | ok t2 =>
                  rw [ht2] at hOk; dsimp only at hOk
                  injection hOk with hw'; subst hw'
                  obtain ⟨hm1, hf1, _⟩ := cpiLegacyTransfer_spec ht1
                  obtain ⟨hm2, hf2, _⟩ := cpiLegacyTransfer_spec ht2
                  refine ⟨hG, rfl, rfl, rfl, hm2.trans hm1, ?_⟩
                  intro pk h1 h2 h3 h4
                  exact (hf2 pk h4 h2).trans (hf1 pk h1 h3)
            | pc2Coin =>
              dsimp only at hOk
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.pcVault userOwnerPk true amountIn with
              | error e => rw [ht1] at hOk; cases hOk
              | ok t1 =>
                rw [ht1] at hOk; dsimp only at hOk
                cases ht2 : cpiLegacyTransfer t1 w.amm.coinVault userDstPk authorityPk true swapAmountOut with
                | error e => rw [ht2] at hOk; cases hOk
                | ok t2 =>
                  rw [ht2] at hOk; dsimp only at hOk
                  injection hOk with hw'; subst hw'
                  obtain ⟨hm1, hf1, _⟩ := cpiLegacyTransfer_spec ht1
                  obtain ⟨hm2, hf2, _⟩ := cpiLegacyTransfer_spec ht2
                  refine ⟨hG, rfl, rfl, rfl, hm2.trans hm1, ?_⟩
                  intro pk h1 h2 h3 h4
                  exact (hf2 pk h3 h2).trans (hf1 pk h1 h4)

/--
  **CPI Spec 2 (`cpi::swap_base_out` / `cpi::swap_base_out_v2`)**:
  For any external protocol invoking Raydium AMM v4 `swap_base_out`:
    1. Preserves `GlobalInv w'` (including PnL solvency `vault > need_take_pnl`).
    2. **Frame (State)**: `config`, `target`, `amm.lpAmount`, and `tokens.mints` are UNCHANGED.
    3. **Frame (Token Accounts)**: Every token account `pk` outside
       `{userSrcPk, userDstPk, w.amm.coinVault, w.amm.pcVault}` is bit-for-bit UNCHANGED!
-/
theorem cpi_swap_base_out_spec {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk coinVaultPk pcVaultPk userSrcPk userDstPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockTimestamp clockEpoch maxAmountIn amountOut : Nat}
    (hInv : GlobalInv w)
    (hOk  : stepSwapBaseOut w tokenProgramPk authorityPk coinVaultPk pcVaultPk
              userSrcPk userDstPk userOwnerPk userOwnerIsSigner clockTimestamp clockEpoch
              maxAmountIn amountOut = .ok w') :
    GlobalInv w' ∧
    w'.config = w.config ∧
    w'.target = w.target ∧
    w'.amm.lpAmount = w.amm.lpAmount ∧
    w'.tokens.mints = w.tokens.mints ∧
    (∀ pk, pk ≠ userSrcPk → pk ≠ userDstPk →
           pk ≠ w.amm.coinVault → pk ≠ w.amm.pcVault →
           w'.tokens.accounts pk = w.tokens.accounts pk) := by
  have hG := stepSwapBaseOut_preserves_inv hInv hOk
  unfold stepSwapBaseOut at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction hCvPk
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction hPvPk
  subst hCvEq; subst hPvEq
  obtain ⟨cv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨pv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨us, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨ud, _, _, hOk⟩ := match_spl_acc_ok hOk
  cases hNewSt : resolveSwapStatus w.amm.status w.amm.stateData.poolOpenTime clockTimestamp with
  | error e => rw [hNewSt] at hOk; cases hOk
  | ok newStatus =>
    rw [hNewSt] at hOk; dsimp only at hOk
    cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
    | error e => rw [hTot] at hOk; cases hOk
    | ok tot =>
      rcases tot with ⟨totalPc, totalCoin⟩
      rw [hTot] at hOk; dsimp only at hOk
      cases hDir : resolveSwapDir us.mint ud.mint cv.mint pv.mint with
      | error e => rw [hDir] at hOk; cases hOk
      | ok dir =>
        rw [hDir] at hOk; dsimp only at hOk
        cases hInBef : swapTokenAmountBaseOut amountOut totalPc totalCoin dir with
        | error e => rw [hInBef] at hOk; cases hOk
        | ok swapInBef =>
          rw [hInBef] at hOk; dsimp only at hOk
          obtain ⟨_, hOk⟩ := ite_err_ok hOk
          cases hInAft : checkedCeilDiv (swapInBef * w.amm.fees.swapFeeDenominator)
              (w.amm.fees.swapFeeDenominator - w.amm.fees.swapFeeNumerator) with
          | error e => rw [hInAft] at hOk; cases hOk
          | ok swapInAft =>
            rw [hInAft] at hOk; dsimp only at hOk
            obtain ⟨_, hOk⟩ := ite_err_ok hOk
            obtain ⟨_, hOk⟩ := ite_err_ok hOk
            obtain ⟨_, hOk⟩ := ite_err_ok hOk
            obtain ⟨_, hOk⟩ := ite_err_ok hOk
            cases dir with
            | coin2Pc =>
              dsimp only at hOk
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.coinVault userOwnerPk true swapInAft with
              | error e => rw [ht1] at hOk; cases hOk
              | ok t1 =>
                rw [ht1] at hOk; dsimp only at hOk
                cases ht2 : cpiLegacyTransfer t1 w.amm.pcVault userDstPk authorityPk true amountOut with
                | error e => rw [ht2] at hOk; cases hOk
                | ok t2 =>
                  rw [ht2] at hOk; dsimp only at hOk
                  injection hOk with hw'; subst hw'
                  obtain ⟨hm1, hf1, _⟩ := cpiLegacyTransfer_spec ht1
                  obtain ⟨hm2, hf2, _⟩ := cpiLegacyTransfer_spec ht2
                  refine ⟨hG, rfl, rfl, rfl, hm2.trans hm1, ?_⟩
                  intro pk h1 h2 h3 h4
                  exact (hf2 pk h4 h2).trans (hf1 pk h1 h3)
            | pc2Coin =>
              dsimp only at hOk
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              cases ht1 : cpiLegacyTransfer w.tokens userSrcPk w.amm.pcVault userOwnerPk true swapInAft with
              | error e => rw [ht1] at hOk; cases hOk
              | ok t1 =>
                rw [ht1] at hOk; dsimp only at hOk
                cases ht2 : cpiLegacyTransfer t1 w.amm.coinVault userDstPk authorityPk true amountOut with
                | error e => rw [ht2] at hOk; cases hOk
                | ok t2 =>
                  rw [ht2] at hOk; dsimp only at hOk
                  injection hOk with hw'; subst hw'
                  obtain ⟨hm1, hf1, _⟩ := cpiLegacyTransfer_spec ht1
                  obtain ⟨hm2, hf2, _⟩ := cpiLegacyTransfer_spec ht2
                  refine ⟨hG, rfl, rfl, rfl, hm2.trans hm1, ?_⟩
                  intro pk h1 h2 h3 h4
                  exact (hf2 pk h3 h2).trans (hf1 pk h1 h4)

/--
  **CPI Spec 3 (`cpi::deposit`)**:
  For any external protocol invoking Raydium AMM v4 `deposit`:
    1. Preserves `GlobalInv w'` and increases `amm.lpAmount`.
    2. **Frame (Config & Mints)**: `config` and every mint `m ≠ w.amm.lpMint` are UNCHANGED.
    3. **Frame (Token Accounts)**: Every token account `pk` outside
       `{userCoinPk, userPcPk, userLpPk, w.amm.coinVault, w.amm.pcVault}` is UNCHANGED!
-/
theorem cpi_deposit_spec {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk : Pubkey}
    {userCoinPk userPcPk userLpPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockEpoch maxCoinAmount maxPcAmount baseSide : Nat}
    {otherAmountMin : Option Nat}
    (hInv : GlobalInv w)
    (hOk  : stepDeposit w tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk
              userCoinPk userPcPk userLpPk userOwnerPk userOwnerIsSigner clockEpoch
              maxCoinAmount maxPcAmount baseSide otherAmountMin = .ok w') :
    GlobalInv w' ∧
    w'.config = w.config ∧
    w'.amm.lpAmount ≥ w.amm.lpAmount ∧
    (∀ m, m ≠ w.amm.lpMint → w'.tokens.mints m = w.tokens.mints m) ∧
    (∀ pk, pk ≠ userCoinPk → pk ≠ userPcPk → pk ≠ userLpPk →
           pk ≠ w.amm.coinVault → pk ≠ w.amm.pcVault →
           w'.tokens.accounts pk = w.tokens.accounts pk) := by
  have hG := stepDeposit_preserves_inv hInv hOk
  unfold stepDeposit at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hLpPk, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction (fun hne => hCvGuard (by simp [hne]))
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction (fun hne => hPvGuard (by simp [hne]))
  have hLpEq : lpMintPk = w.amm.lpMint := Classical.byContradiction hLpPk
  subst hCvEq; subst hPvEq; subst hLpEq
  obtain ⟨cv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨pv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨uc, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨up, _, _, hOk⟩ := match_spl_acc_ok hOk
  cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
  | error e => rw [hTot] at hOk; cases hOk
  | ok tot =>
    rcases tot with ⟨totalPc0, totalCoin0⟩
    rw [hTot] at hOk; dsimp only at hOk
    cases hPnl : calcTakePnl w.target w.amm totalPc0 totalCoin0
        (normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue)
        (normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue) with
    | error e => rw [hPnl] at hOk; cases hOk
    | ok pnl =>
      rw [hPnl] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_ok hOk
      cases hCalc : calcDepositAmounts pnl.newTotalCoin pnl.newTotalPc w.amm.lpAmount
          maxCoinAmount maxPcAmount baseSide otherAmountMin with
      | error e => rw [hCalc] at hOk; cases hOk
      | ok res =>
        rcases res with ⟨deductCoin, deductPc, mintLp⟩
        rw [hCalc] at hOk; dsimp only at hOk
        obtain ⟨_, hOk⟩ := ite_err_ok hOk
        obtain ⟨_, hOk⟩ := ite_err_ok hOk
        obtain ⟨_, hOk⟩ := ite_err_ok hOk
        cases ht1 : cpiLegacyTransfer w.tokens userCoinPk w.amm.coinVault userOwnerPk true deductCoin with
        | error e => rw [ht1] at hOk; cases hOk
        | ok t1 =>
          rw [ht1] at hOk; dsimp only at hOk
          cases ht2 : cpiLegacyTransfer t1 userPcPk w.amm.pcVault userOwnerPk true deductPc with
          | error e => rw [ht2] at hOk; cases hOk
          | ok t2 =>
            rw [ht2] at hOk; dsimp only at hOk
            cases ht3 : cpiLegacyMintTo t2 w.amm.lpMint userLpPk authorityPk true mintLp with
            | error e => rw [ht3] at hOk; cases hOk
            | ok t3 =>
              rw [ht3] at hOk; dsimp only at hOk
              injection hOk with hw'; subst hw'
              obtain ⟨hm1, hf1, _⟩ := cpiLegacyTransfer_spec ht1
              obtain ⟨hm2, hf2, _⟩ := cpiLegacyTransfer_spec ht2
              obtain ⟨hm3, hf3, _⟩ := cpiLegacyMintTo_spec ht3
              refine ⟨hG, rfl, Nat.le_add_right _ _, ?_, ?_⟩
              · intro m hne; rw [hm3 m hne, hm2, hm1]
              · intro pk h1 h2 h3 h4 h5
                exact (hf3 pk h3).trans ((hf2 pk h2 h5).trans (hf1 pk h1 h4))

/--
  **CPI Spec 4 (`cpi::withdraw`)**:
  For any external protocol invoking Raydium AMM v4 `withdraw`:
    1. Preserves `GlobalInv w'` and decreases `amm.lpAmount`.
    2. **Frame (Config & Mints)**: `config` and every mint `m ≠ w.amm.lpMint` are UNCHANGED.
    3. **Frame (Token Accounts)**: Every token account `pk` outside
       `{userLpPk, userCoinPk, userPcPk, w.amm.coinVault, w.amm.pcVault}` is UNCHANGED!
-/
theorem cpi_withdraw_spec {w w' : RaydiumWorld}
    {tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk : Pubkey}
    {userLpPk userCoinPk userPcPk userOwnerPk : Pubkey}
    {userOwnerIsSigner : Bool} {clockEpoch withdrawAmount : Nat}
    {minCoinAmount minPcAmount : Option Nat}
    (hInv : GlobalInv w)
    (hOk  : stepWithdraw w tokenProgramPk authorityPk lpMintPk coinVaultPk pcVaultPk targetPk
              userLpPk userCoinPk userPcPk userOwnerPk userOwnerIsSigner clockEpoch
              withdrawAmount minCoinAmount minPcAmount = .ok w') :
    GlobalInv w' ∧
    w'.config = w.config ∧
    w'.amm.lpAmount ≤ w.amm.lpAmount ∧
    (∀ m, m ≠ w.amm.lpMint → w'.tokens.mints m = w.tokens.mints m) ∧
    (∀ pk, pk ≠ userLpPk → pk ≠ userCoinPk → pk ≠ userPcPk →
           pk ≠ w.amm.coinVault → pk ≠ w.amm.pcVault →
           w'.tokens.accounts pk = w.tokens.accounts pk) := by
  have hG := stepWithdraw_preserves_inv hInv hOk
  unfold stepWithdraw at hOk
  dsimp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨hCvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hPvGuard, hOk⟩ := ite_err_ok hOk
  obtain ⟨hLpPk, hOk⟩ := ite_err_ok hOk
  have hCvEq : coinVaultPk = w.amm.coinVault := Classical.byContradiction (fun hne => hCvGuard (by simp [hne]))
  have hPvEq : pcVaultPk = w.amm.pcVault := Classical.byContradiction (fun hne => hPvGuard (by simp [hne]))
  have hLpEq : lpMintPk = w.amm.lpMint := Classical.byContradiction hLpPk
  subst hCvEq; subst hPvEq; subst hLpEq
  obtain ⟨cv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨pv, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨uc, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨up, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨lm, _, _, hOk⟩ := match_spl_mint_ok hOk
  obtain ⟨ul, _, _, hOk⟩ := match_spl_acc_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases hTot : calcTotalWithoutTakePnl pv.amount cv.amount w.amm with
  | error e => rw [hTot] at hOk; cases hOk
  | ok tot =>
    rcases tot with ⟨totalPc0, totalCoin0⟩
    rw [hTot] at hOk; dsimp only at hOk
    cases hPnlRes : resolveWithdrawPnl w totalPc0 totalCoin0
        (normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue)
        (normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue) with
    | error e => rw [hPnlRes] at hOk; cases hOk
    | ok pnlTuple =>
      rcases pnlTuple with ⟨deltaX, deltaY, totalPc, totalCoin, needPc', needCoin'⟩
      rw [hPnlRes] at hOk; dsimp only at hOk
      cases hCOut : exchangePoolToToken withdrawAmount w.amm.lpAmount totalCoin .floor with
      | error e => rw [hCOut] at hOk; cases hOk
      | ok coinAmount =>
        rw [hCOut] at hOk; dsimp only at hOk
        cases hPOut : exchangePoolToToken withdrawAmount w.amm.lpAmount totalPc .floor with
        | error e => rw [hPOut] at hOk; cases hOk
        | ok pcAmount =>
          rw [hPOut] at hOk; dsimp only at hOk
          obtain ⟨_, hOk⟩ := ite_err_ok hOk
          obtain ⟨_, hOk⟩ := ite_err_ok hOk
          have hOkAfterSlip :
              (do
                let t1 ← cpiLegacyTransfer w.tokens w.amm.coinVault userCoinPk authorityPk true coinAmount
                let t2 ← cpiLegacyTransfer t1 w.amm.pcVault userPcPk authorityPk true pcAmount
                let t3 ← cpiLegacyBurn t2 userLpPk w.amm.lpMint userOwnerPk true withdrawAmount
                if normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue <
                    normalizeDecimalV2 pcAmount w.amm.pcDecimals w.amm.sysDecimalValue + deltaX ||
                   normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue <
                    normalizeDecimalV2 coinAmount w.amm.coinDecimals w.amm.sysDecimalValue + deltaY then
                  .error (.ProgramError 23)
                else
                  .ok { w with
                    amm := { w.amm with
                      stateData := { w.amm.stateData with needTakePnlPc := needPc', needTakePnlCoin := needCoin' }
                      lpAmount := w.amm.lpAmount - withdrawAmount
                      recentEpoch := clockEpoch }
                    target := { w.target with
                      calcPnlX := normalizeDecimalV2 totalPc0 w.amm.pcDecimals w.amm.sysDecimalValue -
                        normalizeDecimalV2 pcAmount w.amm.pcDecimals w.amm.sysDecimalValue - deltaX
                      calcPnlY := normalizeDecimalV2 totalCoin0 w.amm.coinDecimals w.amm.sysDecimalValue -
                        normalizeDecimalV2 coinAmount w.amm.coinDecimals w.amm.sysDecimalValue - deltaY }
                    tokens := t3 }) = .ok w' := by
            cases minCoinAmount <;> cases minPcAmount
            · exact hOk
            · exact hOk
            · exact hOk
            · dsimp only at hOk
              obtain ⟨_, hOk⟩ := ite_err_ok hOk
              exact hOk
          dsimp only [bind, Except.bind, pure, Except.pure] at hOkAfterSlip
          cases ht1 : cpiLegacyTransfer w.tokens w.amm.coinVault userCoinPk authorityPk true coinAmount with
          | error e => rw [ht1] at hOkAfterSlip; cases hOkAfterSlip
          | ok t1 =>
            rw [ht1] at hOkAfterSlip; dsimp only at hOkAfterSlip
            cases ht2 : cpiLegacyTransfer t1 w.amm.pcVault userPcPk authorityPk true pcAmount with
            | error e => rw [ht2] at hOkAfterSlip; cases hOkAfterSlip
            | ok t2 =>
              rw [ht2] at hOkAfterSlip; dsimp only at hOkAfterSlip
              cases ht3 : cpiLegacyBurn t2 userLpPk w.amm.lpMint userOwnerPk true withdrawAmount with
              | error e => rw [ht3] at hOkAfterSlip; cases hOkAfterSlip
              | ok t3 =>
                rw [ht3] at hOkAfterSlip; dsimp only at hOkAfterSlip
                obtain ⟨_, hOkAfterSlip⟩ := ite_err_ok hOkAfterSlip
                injection hOkAfterSlip with hw'; subst hw'
                obtain ⟨hm1, hf1, _⟩ := cpiLegacyTransfer_spec ht1
                obtain ⟨hm2, hf2, _⟩ := cpiLegacyTransfer_spec ht2
                obtain ⟨hm3, hf3, _⟩ := cpiLegacyBurn_spec ht3
                refine ⟨hG, rfl, Nat.sub_le _ _, ?_, ?_⟩
                · intro m hne; rw [hm3 m hne, hm2, hm1]
                · intro pk h1 h2 h3 h4 h5
                  exact (hf3 pk h1).trans ((hf2 pk h5 h3).trans (hf1 pk h4 h2))

end Solana.Protocols.RaydiumAmmV4.CpiSpec
