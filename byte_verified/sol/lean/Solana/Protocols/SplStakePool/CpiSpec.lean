/-
  Solana/Protocols/SplStakePool/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for SPL Stake Pool (`SPoo1Ku8WFXoNDMHPsrGSTSG1Y47rzgn41SLUNakuHy`)

  Reusable CPI contract theorems for ANY external Solana protocol (lending market,
  DEX router, leveraged staking vault, liquidator, LST aggregator) that invokes
  SPL Stake Pool (`DepositSol`, `WithdrawSol`, `UpdateStakePoolBalance`) or accepts
  SPL Stake Pool LSTs (JitoSOL, JupSOL, BNSOL, Sanctum Validator LSTs) as collateral.

  Every CPI spec provides:
    1. Caller Postcondition (`GlobalInv s'`, exchange-rate monotonicity, epoch freshness)
    2. Frame Conditions (non-interference: unrelated pools, token accounts, & lamport accounts UNCHANGED)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — proves NO Tier3/Tier4 exposure,
       while flagging Tier1 `TransferFeeConfig` and Tier2 `freezeAuthority` risks!)
    4. Content-Addressed Feature-Gate Pinning (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.SplStakePool.Global

namespace Solana.Protocols.SplStakePool.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.SplStakePool

/-- Pinned target `FeatureSet` for SPL Stake Pool (`solana = 4.2.2`, SBPFv2+). -/
def SPL_STAKE_POOL_FEATURES : FeatureSet := FeatureSet.v2

/-! ### Token-2022 Risk Classification for SPL Stake Pool LST Mints -/

/--
  **Token Risk Theorem 1 (`supportedPoolMint_never_tier3_or_tier4`)**:
  Because `is_extension_supported_for_mint` (`state.rs:500-520`) explicitly rejects
  `TransferHook`, `PermanentDelegate`, and `NonTransferable`, ANY valid SPL Stake Pool
  LST mint is **provably immune** to `Tier3_TransferHook` (CPI reentrancy) and
  `Tier4_PermanentDelegate` (vault-ownership bypass).
-/
theorem supportedPoolMint_never_tier3_or_tier4 (m : Mint)
    (hSupp : isSupportedPoolMint m) :
    (classifyMint m).hasTransferHook = false ∧
    (classifyMint m).hasPermanentDelegate = false ∧
    (classifyMint m).isNonTransferable = false ∧
    RiskTier.ofProfile (classifyMint m) ≠ .tier3TransferHook ∧
    RiskTier.ofProfile (classifyMint m) ≠ .tier4PermanentDelegate := by
  rcases hSupp with ⟨_, _, hExt⟩
  unfold classifyMint
  cases hk : m.programKind
  · cases hf : m.freezeAuthority <;> simp [RiskTier.ofProfile]
  · simp [hk] at hExt
    rcases hExt with ⟨hHook, hPD, hNT⟩
    cases hf : m.freezeAuthority <;> cases ht : m.extensions.transferFee <;>
      simp [hHook, hPD, hNT, RiskTier.ofProfile]

/--
  **Token Risk Theorem 2 (`supportedPoolMint_tier0_iff`)**:
  A valid SPL Stake Pool LST mint achieves `Tier0_Safe` (exact delivery, zero freeze DoS,
  zero CPI reentrancy, `SplToken.isSafeMint m`) if and only if:
    1. `m.freezeAuthority = none` (revoked freeze authority), AND
    2. `m.programKind = .splToken ∨ m.extensions.transferFee = none`.
-/
theorem supportedPoolMint_tier0_iff (m : Mint)
    (hSupp : isSupportedPoolMint m) :
    RiskTier.ofProfile (classifyMint m) = .tier0Safe ↔
      (m.freezeAuthority = none ∧ (m.programKind = .splToken ∨ m.extensions.transferFee = none)) := by
  have ⟨hHook, hPD, hNT, _, _⟩ := supportedPoolMint_never_tier3_or_tier4 m hSupp
  unfold RiskTier.ofProfile
  simp only [hPD, hHook, hNT, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold classifyMint
  cases hk : m.programKind
  · simp only [Bool.false_eq_true, ↓reduceIte, true_or, and_true]
    cases hf : m.freezeAuthority <;> simp
  · simp only [reduceCtorEq, false_or]
    cases hf : m.freezeAuthority <;> cases ht : m.extensions.transferFee <;> simp

/--
  **Token Risk Counterexample 1 (`processor.rs:767-794` — Freeze Authority Allowed)**:
  `process_initialize` does NOT check `pool_mint.base.freeze_authority.is_none()`.
  Therefore, a valid SPL Stake Pool mint can have `RiskTier = tier2FreezeOrNonTransferable`,
  meaning downstream DeFi protocols MUST still verify `freezeAuthority = none` on-chain!
-/
theorem counterexample_supportedPoolMint_can_be_tier2_freeze :
    let m : Mint := {
      programKind     := .splToken
      mintAuthority   := some 3
      freezeAuthority := some 99
      supply          := 0
      decimals        := 9
      isInitialized   := true
      extensions      := {}
    }
    isSupportedPoolMint m ∧
    RiskTier.ofProfile (classifyMint m) = .tier2FreezeOrNonTransferable := by
  refine ⟨⟨rfl, rfl, trivial⟩, by decide⟩

/--
  **Token Risk Counterexample 2 (`state.rs:503` — Token-2022 `TransferFeeConfig` Allowed)**:
  `is_extension_supported_for_mint` explicitly whitelists `ExtensionType::TransferFeeConfig`.
  Therefore, a valid Token-2022 SPL Stake Pool mint can have `RiskTier = tier1FeeOnTransfer`!
-/
theorem counterexample_supportedPoolMint_can_be_tier1_transferFee :
    let m : Mint := {
      programKind     := .token2022
      mintAuthority   := some 3
      freezeAuthority := none
      supply          := 0
      decimals        := 9
      isInitialized   := true
      extensions      := { transferFee := some { feeBps := 50, maxFee := 1000000 } }
    }
    isSupportedPoolMint m ∧
    RiskTier.ofProfile (classifyMint m) = .tier1FeeOnTransfer := by
  refine ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl⟩⟩, by decide⟩

/-! ### SPL Token Frame Helpers -/

theorem mintTo_account_frame {st st' : TokenState} {kind : TokenProgramKind}
    {mintPk dstPk authPk pk : Pubkey} {isSig : Bool} {amount : Nat}
    (hNe : pk ≠ dstPk)
    (h : mintTo st kind mintPk dstPk authPk isSig amount = .ok st') :
    st'.accounts pk = st.accounts pk := by
  unfold mintTo at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hd : st.accounts dstPk with
    | none => simp [hm, hd] at h
    | some dst =>
      simp [hm, hd] at h
      repeat (any_goals (first | cases h | split at h))
      all_goals simp [TokenState.setAccount, TokenState.setMint, hNe]

theorem burn_account_frame {st st' : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk authPk pk : Pubkey} {isSig : Bool} {amount : Nat}
    (hNe : pk ≠ srcPk)
    (h : burn st kind srcPk mintPk authPk isSig amount = .ok st') :
    st'.accounts pk = st.accounts pk := by
  unfold burn at h
  cases hm : st.mints mintPk with
  | none => simp [hm] at h
  | some mint =>
    cases hs : st.accounts srcPk with
    | none => simp [hm, hs] at h
    | some src =>
      simp [hm, hs] at h
      repeat (any_goals (first | cases h | split at h))
      all_goals simp [TokenState.setAccount, TokenState.setMint, hNe]

theorem transferChecked_account_frame {st : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk dstPk authPk pk : Pubkey} {isSig : Bool} {amount dec : Nat}
    {out : TransferOutcome}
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

/-! ### Caller-Facing CPI Hoare Specifications -/

/--
  **CPI Spec 1 (`cpi::deposit_sol`)**:
  For any external protocol invoking SPL Stake Pool `DepositSol`:
    1. Preserves `GlobalInv s'`.
    2. **Epoch Freshness & Exchange-Rate Monotonicity**: `p.lastUpdateEpoch ≥ s.clockEpoch`,
       and whenever `p.totalLamports > 0 ∧ p.poolTokenSupply > 0`,
       `p.totalLamports * p'.poolTokenSupply ≤ p'.totalLamports * p.poolTokenSupply`.
    3. **Frame Condition (Pools)**: Every other pool `otherPk ≠ poolPk` is bit-for-bit unchanged.
    4. **Frame Condition (Token Accounts)**: Every token account outside
       `{destUserPoolPk, managerFeePk, referrerFeePk}` is bit-for-bit unchanged.
    5. **Frame Condition (Lamports)**: Every lamport account outside
       `{fromUserPk, reservePk}` is bit-for-bit unchanged.
-/
theorem cpi_deposit_sol_spec
    {s s' : StakePoolState}
    {poolPk withdrawAuthPk reservePk fromUserPk destUserPoolPk
     managerFeePk referrerFeePk poolMintPk : Pubkey}
    {solDepositAuthSigner : Option Pubkey}
    {depositLamports : Nat}
    {minPoolTokensOut : Option Nat}
    (hInv : GlobalInv s)
    (hOk  : stepDepositSol s poolPk withdrawAuthPk reservePk fromUserPk destUserPoolPk
              managerFeePk referrerFeePk poolMintPk solDepositAuthSigner
              depositLamports minPoolTokensOut = .ok s') :
    GlobalInv s' ∧
    (∃ p p', s.pools poolPk = some p ∧ s'.pools poolPk = some p' ∧
      p.lastUpdateEpoch ≥ s.clockEpoch ∧
      (0 < p.totalLamports → 0 < p.poolTokenSupply →
        p.totalLamports * p'.poolTokenSupply ≤ p'.totalLamports * p.poolTokenSupply)) ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ pk, pk ≠ destUserPoolPk → pk ≠ managerFeePk → pk ≠ referrerFeePk →
           s'.tokens.accounts pk = s.tokens.accounts pk) ∧
    (∀ pk, pk ≠ fromUserPk → pk ≠ reservePk → s'.lamports pk = s.lamports pk) := by
  have hGInv : GlobalInv s' := depositSol_preserves_globalInv hInv hOk
  unfold stepDepositSol at hOk
  cases hp : s.pools poolPk with
  | none => simp [hp] at hOk
  | some p =>
    simp only [hp] at hOk
    split at hOk; · cases hOk
    rename_i hChecks
    have hFresh : p.lastUpdateEpoch ≥ s.clockEpoch := by
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
        not_or] at hChecks
      omega
    cases hc1 : calcPoolTokensForDeposit p depositLamports with
    | none => simp [hc1] at hOk
    | some newPoolTokens =>
      simp only [hc1] at hOk
      cases hc2 : calcPoolTokensSolDepositFee p newPoolTokens with
      | none => simp [hc2] at hOk
      | some depositFee =>
        simp only [hc2] at hOk
        cases hc3 : checkedSubU64 newPoolTokens depositFee with
        | none => simp [hc3] at hOk
        | some userTokens =>
          simp only [hc3] at hOk
          cases hc4 : calcPoolTokensSolReferralFee p depositFee with
          | none => simp [hc4] at hOk
          | some referralFee =>
            simp only [hc4] at hOk
            cases hc5 : checkedSubU64 depositFee referralFee with
            | none => simp [hc5] at hOk
            | some managerFee =>
              simp only [hc5] at hOk
              split at hOk; · cases hOk
              cases hs1 : checkedAddU64 p.poolTokenSupply newPoolTokens with
              | none => simp [hs1] at hOk
              | some newSupply =>
                cases hs2 : checkedAddU64 p.totalLamports depositLamports with
                | none => simp [hs1, hs2] at hOk
                | some newTotalLamports =>
                  simp only [hs1, hs2, StakePoolState.setLamports] at hOk
                  cases ht1 : liftToken (mintTo s.tokens p.tokenProgramKind poolMintPk destUserPoolPk withdrawAuthPk true userTokens) with
                  | error e => simp [ht1] at hOk
                  | ok t1 =>
                    simp only [ht1] at hOk
                    cases ht2 : (if managerFee > 0 then liftToken (mintTo t1 p.tokenProgramKind poolMintPk managerFeePk withdrawAuthPk true managerFee) else .ok t1) with
                    | error e => simp [ht2] at hOk
                    | ok t2 =>
                      simp only [ht2] at hOk
                      cases ht3 : (if referralFee > 0 then liftToken (mintTo t2 p.tokenProgramKind poolMintPk referrerFeePk withdrawAuthPk true referralFee) else .ok t2) with
                      | error e => simp [ht3] at hOk
                      | ok t3 =>
                        simp only [ht3] at hOk
                        injection hOk with hsEq; subst hsEq
                        unfold checkedAddU64 at hs1 hs2
                        split at hs1; case isFalse => cases hs1
                        split at hs2; case isFalse => cases hs2
                        injection hs1 with hSupEq; injection hs2 with hTLEq
                        refine ⟨hGInv, ?_, ?_, ?_, ?_⟩
                        · refine ⟨p, { p with poolTokenSupply := newSupply, totalLamports := newTotalLamports }, rfl, ?_, hFresh, ?_⟩
                          · simp [StakePoolState.setPool]
                          · intro hL hS
                            dsimp only
                            rw [← hSupEq, ← hTLEq]
                            exact deposit_exchange_rate_monotonic hL hS hc1
                        · intro otherPk hne
                          simp [StakePoolState.setPool, hne]
                        · intro pk h1 h2 h3
                          have hf1 := mintTo_account_frame h1 (liftToken_eq_ok ht1)
                          have hf2 : t2.accounts pk = t1.accounts pk := by
                            split at ht2
                            · exact mintTo_account_frame h2 (liftToken_eq_ok ht2)
                            · injection ht2 with hEq2; subst hEq2; rfl
                          have hf3 : t3.accounts pk = t2.accounts pk := by
                            split at ht3
                            · exact mintTo_account_frame h3 (liftToken_eq_ok ht3)
                            · injection ht3 with hEq3; subst hEq3; rfl
                          exact hf3.trans (hf2.trans hf1)
                        · intro pk h1 h2
                          simp [StakePoolState.setPool, h1, h2]

/--
  **CPI Spec 2 (`cpi::withdraw_sol`)**:
  For any external protocol invoking SPL Stake Pool `WithdrawSol`:
    1. Preserves `GlobalInv s'`.
    2. **Epoch Freshness & Exchange-Rate Monotonicity**: `p.lastUpdateEpoch ≥ s.clockEpoch`,
       and `p.totalLamports * p'.poolTokenSupply ≤ p'.totalLamports * p.poolTokenSupply`.
    3. **Frame Condition (Pools)**: Every other pool `otherPk ≠ poolPk` is bit-for-bit unchanged.
    4. **Frame Condition (Token Accounts)**: Every token account outside
       `{burnFromPoolPk, managerFeePk}` is bit-for-bit unchanged.
    5. **Frame Condition (Lamports)**: Every lamport account outside
       `{reservePk, destLamportsPk}` is bit-for-bit unchanged.
-/
theorem cpi_withdraw_sol_spec
    {s s' : StakePoolState}
    {poolPk withdrawAuthPk userTransferAuthPk burnFromPoolPk
     reservePk destLamportsPk managerFeePk poolMintPk : Pubkey}
    {solWithdrawAuthSigner : Option Pubkey}
    {poolTokens : Nat}
    {minLamportsOut : Option Nat}
    (hInv : GlobalInv s)
    (hOk  : stepWithdrawSol s poolPk withdrawAuthPk userTransferAuthPk burnFromPoolPk
              reservePk destLamportsPk managerFeePk poolMintPk solWithdrawAuthSigner
              poolTokens minLamportsOut = .ok s') :
    GlobalInv s' ∧
    (∃ p p', s.pools poolPk = some p ∧ s'.pools poolPk = some p' ∧
      p.lastUpdateEpoch ≥ s.clockEpoch ∧
      p.totalLamports * p'.poolTokenSupply ≤ p'.totalLamports * p.poolTokenSupply) ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ pk, pk ≠ burnFromPoolPk → pk ≠ managerFeePk →
           s'.tokens.accounts pk = s.tokens.accounts pk) ∧
    (∀ pk, pk ≠ reservePk → pk ≠ destLamportsPk → s'.lamports pk = s.lamports pk) := by
  have hGInv : GlobalInv s' := withdrawSol_preserves_globalInv hInv hOk
  unfold stepWithdrawSol at hOk
  cases hp : s.pools poolPk with
  | none => simp [hp] at hOk
  | some p =>
    cases hm : s.tokens.mints poolMintPk with
    | none => simp [hp, hm] at hOk
    | some mint =>
      simp only [hp, hm] at hOk
      split at hOk; · cases hOk
      rename_i hChecks
      have hFresh : p.lastUpdateEpoch ≥ s.clockEpoch := by
        simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq,
          not_or] at hChecks
        omega
      simp only [beq_iff_eq] at hOk
      cases hf : (if p.managerFeeAccount = burnFromPoolPk then some 0 else calcPoolTokensSolWithdrawalFee p poolTokens) with
      | none => simp [hf] at hOk
      | some feeTokens =>
        rw [hf] at hOk; dsimp only at hOk
        cases hb : checkedSubU64 poolTokens feeTokens with
        | none => simp [hb] at hOk
        | some burntTokens =>
          simp only [hb] at hOk
          cases hw : calcLamportsWithdrawAmount p burntTokens with
          | none => simp [hw] at hOk
          | some withdrawLamports =>
            simp only [hw] at hOk
            split at hOk; · cases hOk
            cases hs1 : checkedSubU64 p.poolTokenSupply burntTokens with
            | none => simp [hs1] at hOk
            | some newSupply =>
              cases hs2 : checkedSubU64 p.totalLamports withdrawLamports with
              | none => simp [hs1, hs2] at hOk
              | some newTotalLamports =>
                simp only [hs1, hs2] at hOk
                cases ht1 : liftToken (burn s.tokens p.tokenProgramKind burnFromPoolPk poolMintPk userTransferAuthPk true burntTokens) with
                | error e => simp [ht1] at hOk
                | ok t1 =>
                  simp only [ht1] at hOk
                  split at hOk
                  · cases hOk
                  · rename_i t2 ht2
                    injection hOk with hsEq; subst hsEq
                    unfold checkedSubU64 at hs1 hs2
                    split at hs1; case isFalse => cases hs1
                    split at hs2; case isFalse => cases hs2
                    injection hs1 with hSupEq; injection hs2 with hTLEq
                    refine ⟨hGInv, ?_, ?_, ?_, ?_⟩
                    · refine ⟨p, { p with poolTokenSupply := newSupply, totalLamports := newTotalLamports }, rfl, ?_, hFresh, ?_⟩
                      · simp [StakePoolState.setPool]
                      · dsimp only
                        rw [← hSupEq, ← hTLEq]
                        exact withdraw_exchange_rate_monotonic (Nat.le_refl withdrawLamports) hw
                    · intro otherPk hne
                      simp only [StakePoolState.setPool, hne, ↓reduceIte]
                      split <;> rfl
                    · intro pk h1 h2
                      have hf1 := burn_account_frame h1 (liftToken_eq_ok ht1)
                      have hf2 : t2.accounts pk = t1.accounts pk := by
                        split at ht2
                        · cases htr : liftToken (transferChecked t1 p.tokenProgramKind burnFromPoolPk poolMintPk managerFeePk userTransferAuthPk true feeTokens mint.decimals) with
                          | error e => simp [htr] at ht2
                          | ok out =>
                            simp only [htr] at ht2; injection ht2 with hEq2; subst hEq2
                            exact transferChecked_account_frame h1 h2 (liftToken_eq_ok htr)
                        · injection ht2 with hEq2; subst hEq2; rfl
                      exact hf2.trans hf1
                    · intro pk h1 h2
                      simp only [StakePoolState.setPool]
                      split
                      · rfl
                      · simp [StakePoolState.setLamports, h1, h2]

/--
  **CPI Spec 3 (`cpi::update_stake_pool_balance`)**:
  For any external protocol invoking SPL Stake Pool `UpdateStakePoolBalance`:
    1. Preserves `GlobalInv s'`.
    2. **Epoch Sync**: Post-state `p'.lastUpdateEpoch ≥ s.clockEpoch`.
    3. **Frame Condition (Pools)**: Every other pool `otherPk ≠ poolPk` is bit-for-bit unchanged.
    4. **Frame Condition (Token Accounts)**: Every token account outside `{managerFeePk}` is unchanged.
    5. **Frame Condition (Lamports)**: ALL lamport balances are bit-for-bit unchanged.
-/
theorem cpi_update_stake_pool_balance_spec
    {s s' : StakePoolState}
    {poolPk withdrawAuthPk reservePk managerFeePk poolMintPk : Pubkey}
    {validatorStakeSum : Nat}
    {managerFeeValid : Bool}
    (hInv : GlobalInv s)
    (hOk  : stepUpdateStakePoolBalance s poolPk withdrawAuthPk reservePk managerFeePk poolMintPk
              validatorStakeSum managerFeeValid = .ok s') :
    GlobalInv s' ∧
    (∃ p', s'.pools poolPk = some p' ∧ p'.lastUpdateEpoch ≥ s.clockEpoch) ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ pk, pk ≠ managerFeePk → s'.tokens.accounts pk = s.tokens.accounts pk) ∧
    s'.lamports = s.lamports := by
  have hGInv : GlobalInv s' := updateStakePoolBalance_preserves_globalInv hInv hOk
  unfold stepUpdateStakePoolBalance at hOk
  cases hp : s.pools poolPk with
  | none => simp [hp] at hOk
  | some p =>
    simp only [hp] at hOk
    split at hOk; · cases hOk
    cases hs1 : checkedAddU64 (s.lamports reservePk - s.reserveRent reservePk) validatorStakeSum with
    | none => simp [hs1] at hOk
    | some newTotalLamports =>
      simp only [hs1] at hOk
      cases hf : (if managerFeeValid then calcEpochFeeAmount p (newTotalLamports - p.totalLamports) else some 0) with
      | none => simp [hf] at hOk
      | some fee =>
        simp only [hf] at hOk
        cases ht1 : (if fee > 0 then
            liftToken (mintTo s.tokens p.tokenProgramKind poolMintPk managerFeePk withdrawAuthPk true fee)
          else .ok s.tokens) with
        | error e => simp [ht1] at hOk
        | ok t1 =>
          simp only [ht1] at hOk
          cases hm : t1.mints poolMintPk with
          | none => simp [hm] at hOk
          | some liveMint =>
            simp only [hm] at hOk
            split at hOk; · cases hOk
            injection hOk with hsEq; subst hsEq
            refine ⟨hGInv, ?_, ?_, ?_, rfl⟩
            · refine ⟨{ p with
                  lastUpdateEpoch := if p.lastUpdateEpoch < s.clockEpoch then s.clockEpoch else p.lastUpdateEpoch
                  totalLamports   := newTotalLamports
                  poolTokenSupply := liveMint.supply
                }, ?_, ?_⟩
              · simp [StakePoolState.setPool]
              · dsimp only; split <;> omega
            · intro otherPk hne
              simp [StakePoolState.setPool, hne]
            · intro pk h1
              split at ht1
              · exact mintTo_account_frame h1 (liftToken_eq_ok ht1)
              · injection ht1 with hEq1; subst hEq1; rfl

end Solana.Protocols.SplStakePool.CpiSpec
