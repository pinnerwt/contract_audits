/-
  Solana/Protocols/JitoRestaking/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  & Token Risk Classification for Jito Restaking (`jito-foundation/restaking`)

  Reusable CPI contract theorems for ANY external Solana protocol (LRT aggregator,
  lending market, leveraged restaking vault, NCN) that invokes Jito Vault Program via CPI
  (`mint_to`, `enqueue_withdrawal`, `burn_withdrawal_ticket`, `add_delegation`).

  Every CPI spec provides:
    1. Caller Postcondition (`VaultRecordInv` preservation & exact share/solvency guarantees)
    2. Frame Conditions (non-interference: `config`, unrelated vaults, unrelated withdrawal tickets,
       and unrelated SPL token accounts are bit-for-bit UNCHANGED)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — proves immunity to Token-2022
       `TransferFee`, `TransferHook`, and `PermanentDelegate` due to `core/src/loader.rs`
       strictly enforcing legacy `Tokenkeg`, and proves `vrt_mint` is `Tier0_Safe`!)
    4. Content-Addressed Feature-Gate Pinning (`FeatureSet.v2`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.JitoRestaking.Global

namespace Solana.Protocols.JitoRestaking.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.JitoRestaking

/-- Pinned target `FeatureSet` for Jito Restaking (`solana-program = 3.0.0`, SBPFv2+). -/
def JITO_RESTAKING_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`TokenRiskProfile.lean`) -/

/--
  **Theorem (`vrt_mint` is `Tier0_Safe`)**:
  `initialize_vault.rs:120-126` initializes `vrt_mint` via `spl_token_interface::initialize_mint2`
  with `programKind = .splToken` and `freezeAuthority = none`.
  Therefore every Jito VRT mint has `RiskTier.ofProfile (classifyMint vrtMint) = .tier0Safe`
  and satisfies `SplToken.isSafeMint vrtMint` (exact delivery, 0 transfer fee, 0 hook, 0 permanent delegate).
-/
theorem jito_vrt_mint_is_tier0_safe (vrtMint : Mint)
    (hKind   : vrtMint.programKind = .splToken)
    (hFreeze : vrtMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint vrtMint) = .tier0Safe ∧ isSafeMint vrtMint := by
  have hTier : RiskTier.ofProfile (classifyMint vrtMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint vrtMint hTier⟩

/--
  **Theorem (`supported_mint` Immune to Token-2022 Extensions)**:
  `core/src/loader.rs:71-78, 139, 183, 230` strictly requires `spl_token_interface::id()`
  (`programKind = .splToken`) for every supported mint and token account.
  Therefore Jito Vaults are structurally immune to Token-2022 `TransferFee` (Tier 1),
  `TransferHook` reentrancy (Tier 3), and `PermanentDelegate` vault bypass (Tier 4);
  the only possible risk flag on `supported_mint` is an active legacy `freezeAuthority` (Tier 2).
-/
theorem jito_supported_mint_immune_to_token2022_extensions (stMint : Mint)
    (hKind : stMint.programKind = .splToken) :
    (classifyMint stMint).hasTransferFee = false ∧
    (classifyMint stMint).hasTransferHook = false ∧
    (classifyMint stMint).hasPermanentDelegate = false ∧
    (classifyMint stMint).isNonTransferable = false ∧
    isSafeMint stMint := by
  simp [classifyMint, hKind]
  exact Or.inl hKind

/--
  **Theorem (Pair-Level Exposure Check)**:
  For any Jito Vault `(vrtMint, stMint)` passing `load_token_mint`, neither mint is exposed
  to `PermanentDelegate` or `TransferHook` CPI reentrancy.
-/
theorem jito_vault_not_exposed_to_permanent_delegate_or_hook (vrtMint stMint : Mint)
    (hVrt : vrtMint.programKind = .splToken)
    (hSt  : stMint.programKind = .splToken) :
    poolExposedToPermanentDelegate vrtMint stMint = false ∧
    poolExposedToTransferHook vrtMint stMint = false := by
  simp [poolExposedToPermanentDelegate, poolExposedToTransferHook, classifyMint, hVrt, hSt]

/-! ### 2. SPL Token Frame Helpers -/

theorem liftToken_eq_ok {α : Type} {r : TokenResult α} {x : α}
    (h : liftToken r = .ok x) : r = .ok x := by
  cases r with
  | error e => simp [liftToken] at h
  | ok y    => simp [liftToken] at h; subst h; rfl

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

theorem mintTo_frame
    {st st' : TokenState} {kind : TokenProgramKind}
    {mintPk dstPk authPk pk : Pubkey} {isSig : Bool} {amount : Nat}
    (hNeDst : pk ≠ dstPk)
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
      all_goals simp [TokenState.setAccount, TokenState.setMint, hNeDst]

theorem burn_frame
    {st st' : TokenState} {kind : TokenProgramKind}
    {srcPk mintPk authPk pk : Pubkey} {isSig : Bool} {amount : Nat}
    (hNeSrc : pk ≠ srcPk)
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
      all_goals simp [TokenState.setAccount, TokenState.setMint, hNeSrc]

/-! ### 3. Caller-Facing CPI Hoare Specifications -/

/--
  **CPI Spec 1 (`cpi::mint_to`)**:
  For any external protocol invoking Jito Vault `mint_to`:
    1. Preserves `VaultRecordInv` on the target vault (and all other vaults).
    2. **Frame (Config)**: `s'.config = s.config`.
    3. **Frame (Vaults)**: Every other vault `otherPk ≠ vaultPk` is bit-for-bit unchanged.
    4. **Frame (Tickets)**: All withdrawal tickets are bit-for-bit unchanged.
    5. **Frame (Token Accounts)**: Every token account `pk` outside
       `{depositorSt, vaultSt, depositorVrt, vaultFeeVrt}` is bit-for-bit unchanged!
-/
theorem cpi_mint_to_spec
    {s s' : JitoVaultState}
    {vaultPk depositor depositorSt vaultSt depositorVrt vaultFeeVrt : Pubkey}
    {amountIn minOut stDec : Nat}
    (hInv : ∀ pk v, s.vaults pk = some v → VaultRecordInv v)
    (hOk  : stepVault s (.mintTo vaultPk depositor depositorSt vaultSt
              depositorVrt vaultFeeVrt amountIn minOut stDec) = .ok s') :
    (∀ pk v, s'.vaults pk = some v → VaultRecordInv v) ∧
    s'.config = s.config ∧
    (∀ otherPk, otherPk ≠ vaultPk → s'.vaults otherPk = s.vaults otherPk) ∧
    s'.tickets = s.tickets ∧
    (∀ pk, pk ≠ depositorSt → pk ≠ vaultSt → pk ≠ depositorVrt → pk ≠ vaultFeeVrt →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  unfold stepVault at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hv : s.vaults vaultPk with
  | none => rw [hv] at hOk; cases hOk
  | some v =>
    rw [hv] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    cases hmf : v.mintWithFee amountIn minOut with
    | error e => rw [hmf] at hOk; cases hOk
    | ok pair =>
      rcases pair with ⟨v', ms⟩
      rw [hmf] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      cases ht1 : liftToken (transferChecked s.tokens .splToken
          depositorSt v.supportedMint vaultSt depositor true amountIn stDec) with
      | error e => rw [ht1] at hOk; cases hOk
      | ok out1 =>
        rw [ht1] at hOk; dsimp only at hOk
        cases ht2 : liftToken (mintTo out1.newState .splToken
            v.vrtMint depositorVrt vaultPk true ms.vrtToDepositor) with
        | error e => rw [ht2] at hOk; cases hOk
        | ok ts2 =>
          rw [ht2] at hOk; dsimp only at hOk
          cases ht3 : liftToken (mintTo ts2 .splToken
              v.vrtMint vaultFeeVrt vaultPk true ms.vrtToFeeWallet) with
          | error e => rw [ht3] at hOk; cases hOk
          | ok ts3 =>
            rw [ht3] at hOk; dsimp only at hOk
            injection hOk with hs'
            subst hs'
            have hVInv := hInv vaultPk v hv
            obtain ⟨hSup, hDep, _⟩ := mintWithFee_conserves_vrt_and_share_price hVInv.2.2.2.2.1 hmf
            have hV'Fields :
                v'.depositFeeBps = v.depositFeeBps ∧
                v'.withdrawalFeeBps = v.withdrawalFeeBps ∧
                v'.rewardFeeBps = v.rewardFeeBps ∧
                v'.programFeeBps = v.programFeeBps ∧
                v'.delegationState = v.delegationState := by
              unfold Vault.mintWithFee at hmf
              dsimp only [bind, Except.bind] at hmf
              repeat (any_goals (first | cases hmf | split at hmf |
                (cases _ : _ <;> simp_all)))
              all_goals simp_all
            refine ⟨?_, rfl, ?_, rfl, ?_⟩
            · intro pk w hw
              simp [JitoVaultState.setVault] at hw
              split at hw
              · injection hw with heq; subst heq
                rcases hVInv with ⟨h1, h2, h3, h4, h5, h6, h7⟩
                rcases hV'Fields with ⟨f1, f2, f3, f4, f5⟩
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by rw [f5]; omega⟩
              · exact hInv pk w hw
            · intro otherPk hne; simp [JitoVaultState.setVault, hne]
            · intro pk h1 h2 h3 h4
              have hf1 := transferChecked_frame h1 h2 (liftToken_eq_ok ht1)
              have hf2 := mintTo_frame h3 (liftToken_eq_ok ht2)
              have hf3 := mintTo_frame h4 (liftToken_eq_ok ht3)
              exact (hf3.trans hf2).trans hf1

/--
  **CPI Spec 2 (`cpi::enqueue_withdrawal`)**:
  For any external protocol invoking Jito Vault `enqueue_withdrawal`:
    1. Preserves `VaultRecordInv` on all vaults.
    2. **Frame (Config)**: `s'.config = s.config`.
    3. **Frame (Vaults)**: Every other vault `otherPk ≠ vaultPk` is bit-for-bit unchanged.
    4. **Frame (Tickets)**: Every other ticket `otherTk ≠ ticketPk` is bit-for-bit unchanged.
    5. **Frame (Token Accounts)**: Every token account `pk` outside `{stakerVrt, ticketVrt}`
       is bit-for-bit unchanged!
-/
theorem cpi_enqueue_withdrawal_spec
    {s s' : JitoVaultState}
    {vaultPk ticketPk ticketVrt staker stakerVrt : Pubkey}
    {vrtAmount slot vrtDec : Nat}
    (hInv : ∀ pk v, s.vaults pk = some v → VaultRecordInv v)
    (hOk  : stepVault s (.enqueueWithdrawal vaultPk ticketPk ticketVrt
              staker stakerVrt vrtAmount slot vrtDec) = .ok s') :
    (∀ pk v, s'.vaults pk = some v → VaultRecordInv v) ∧
    s'.config = s.config ∧
    (∀ otherPk, otherPk ≠ vaultPk → s'.vaults otherPk = s.vaults otherPk) ∧
    (∀ otherTk, otherTk ≠ ticketPk → s'.tickets otherTk = s.tickets otherTk) ∧
    (∀ pk, pk ≠ stakerVrt → pk ≠ ticketVrt →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  unfold stepVault at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hv : s.vaults vaultPk with
  | none => rw [hv] at hOk; cases hOk
  | some v =>
    rw [hv] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    cases ha : checkedAddU64 v.vrtEnqueuedForCooldown vrtAmount with
    | error e => rw [ha] at hOk; cases hOk
    | ok enq' =>
      rw [ha] at hOk; dsimp only at hOk
      cases ht1 : liftToken (transferChecked s.tokens .splToken
          stakerVrt v.vrtMint ticketVrt staker true vrtAmount vrtDec) with
      | error e => rw [ht1] at hOk; cases hOk
      | ok out1 =>
        rw [ht1] at hOk; dsimp only at hOk
        injection hOk with hs'
        subst hs'
        refine ⟨?_, rfl, ?_, ?_, ?_⟩
        · intro pk w hw
          simp [JitoVaultState.setVault, JitoVaultState.setTicket] at hw
          split at hw
          · injection hw with heq; subst heq
            exact hInv vaultPk v hv
          · exact hInv pk w hw
        · intro otherPk hne; simp [JitoVaultState.setVault, JitoVaultState.setTicket, hne]
        · intro otherTk hne; simp [JitoVaultState.setVault, JitoVaultState.setTicket, hne]
        · intro pk h1 h2
          exact transferChecked_frame h1 h2 (liftToken_eq_ok ht1)

/--
  **CPI Spec 3 (`cpi::burn_withdrawal_ticket`)**:
  For any external protocol invoking Jito Vault `burn_withdrawal_ticket`:
    1. Preserves `VaultRecordInv` on all vaults whenever the vault retains positive locked
       shares (`v'.tokensDeposited > 0 ∧ v'.vrtSupply > 0`, guaranteed on-chain by the
       permanently locked `burn_vault` initial shares from `initialize_vault.rs:222-245`).
    2. **Frame (Config)**: `s'.config = s.config`.
    3. **Frame (Vaults)**: Every other vault `otherPk ≠ vaultPk` is bit-for-bit unchanged.
    4. **Frame (Tickets)**: Every other ticket `otherTk ≠ ticketPk` is bit-for-bit unchanged.
    5. **Frame (Token Accounts)**: Every token account `pk` outside
       `{vaultSt, stakerSt, ticketVrt, vaultFeeVrt, programFeeVrt}` is bit-for-bit unchanged!
-/
theorem cpi_burn_withdrawal_ticket_spec
    {s s' : JitoVaultState}
    {vaultPk vaultSt ticketPk ticketVrt staker stakerSt vaultFeeVrt programFeeVrt : Pubkey}
    {stDec vrtDec : Nat}
    (hInv : ∀ pk v, s.vaults pk = some v → VaultRecordInv v)
    (hBurnVaultPos : ∀ v', s'.vaults vaultPk = some v' → v'.tokensDeposited > 0 ∧ v'.vrtSupply > 0)
    (hOk  : stepVault s (.burnWithdrawalTicket vaultPk vaultSt ticketPk ticketVrt
              staker stakerSt vaultFeeVrt programFeeVrt stDec vrtDec) = .ok s') :
    (∀ pk v, s'.vaults pk = some v → VaultRecordInv v) ∧
    s'.config = s.config ∧
    (∀ otherPk, otherPk ≠ vaultPk → s'.vaults otherPk = s.vaults otherPk) ∧
    (∀ otherTk, otherTk ≠ ticketPk → s'.tickets otherTk = s.tickets otherTk) ∧
    (∀ pk, pk ≠ vaultSt → pk ≠ stakerSt → pk ≠ ticketVrt →
           pk ≠ vaultFeeVrt → pk ≠ programFeeVrt →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  unfold stepVault at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hv : s.vaults vaultPk with
  | none => rw [hv] at hOk; cases hOk
  | some v =>
    rw [hv] at hOk; dsimp only at hOk
    cases htk : s.tickets ticketPk with
    | none => rw [htk] at hOk; cases hOk
    | some t =>
      rw [htk] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      cases hbf : v.burnWithFee (s.config.programFeeWallet == staker) (v.feeWallet == staker) t.vrtAmount with
      | error e => rw [hbf] at hOk; cases hOk
      | ok pair =>
        rcases pair with ⟨v1, bs⟩
        rw [hbf] at hOk; dsimp only at hOk
        cases hsub : checkedSubU64 v1.vrtReadyToClaim t.vrtAmount with
        | error e => rw [hsub] at hOk; cases hOk
        | ok ready' =>
          rw [hsub] at hOk; dsimp only at hOk
          cases ht1 : liftToken (transferChecked s.tokens .splToken
              ticketVrt v.vrtMint vaultFeeVrt ticketPk true bs.vaultFeeAmount vrtDec) with
          | error e => rw [ht1] at hOk; cases hOk
          | ok out1 =>
            rw [ht1] at hOk; dsimp only at hOk
            cases ht2 : liftToken (transferChecked out1.newState .splToken
                ticketVrt v.vrtMint programFeeVrt ticketPk true bs.programFeeAmount vrtDec) with
            | error e => rw [ht2] at hOk; cases hOk
            | ok out2 =>
              rw [ht2] at hOk; dsimp only at hOk
              cases ht3 : liftToken (burn out2.newState .splToken
                  ticketVrt v.vrtMint ticketPk true bs.burnAmount) with
              | error e => rw [ht3] at hOk; cases hOk
              | ok ts3 =>
                rw [ht3] at hOk; dsimp only at hOk
                cases ht4 : liftToken (transferChecked ts3 .splToken
                    vaultSt v.supportedMint stakerSt vaultPk true bs.outAmount stDec) with
                | error e => rw [ht4] at hOk; cases hOk
                | ok out4 =>
                  rw [ht4] at hOk; dsimp only at hOk
                  injection hOk with hs'
                  subst hs'
                  have hVInv := hInv vaultPk v hv
                  obtain ⟨_, _, _, hSolv, _⟩ := burnWithFee_conserves_vrt_and_solvency hbf
                  have hFees :
                      v1.depositFeeBps = v.depositFeeBps ∧
                      v1.withdrawalFeeBps = v.withdrawalFeeBps ∧
                      v1.rewardFeeBps = v.rewardFeeBps ∧
                      v1.programFeeBps = v.programFeeBps := by
                    unfold Vault.burnWithFee at hbf
                    dsimp only [bind, Except.bind] at hbf
                    split at hbf; · cases hbf
                    split at hbf; · cases hbf
                    cases h1 : v.calculateBurnSummary _ _ _ with
                    | error e => rw [h1] at hbf; cases hbf
                    | ok b =>
                      rw [h1] at hbf; dsimp only at hbf
                      cases h2 : v.delegationState.totalSecurity with
                      | error e => rw [h2] at hbf; cases hbf
                      | ok ts =>
                        rw [h2] at hbf; dsimp only at hbf
                        cases h3 : checkedSubU64 v.tokensDeposited ts with
                        | error e => rw [h3] at hbf; cases hbf
                        | ok mw =>
                          rw [h3] at hbf; dsimp only at hbf
                          split at hbf; · cases hbf
                          cases h4 : checkedSubU64 v.vrtSupply b.burnAmount with
                          | error e => rw [h4] at hbf; cases hbf
                          | ok ns =>
                            rw [h4] at hbf; dsimp only at hbf
                            cases h5 : checkedSubU64 v.tokensDeposited b.outAmount with
                            | error e => rw [h5] at hbf; cases hbf
                            | ok nd =>
                              rw [h5] at hbf; dsimp only at hbf
                              injection hbf with hp; injection hp with hv1 _
                              subst hv1; exact ⟨rfl, rfl, rfl, rfl⟩
                  refine ⟨?_, rfl, ?_, ?_, ?_⟩
                  · intro pk w hw
                    simp [JitoVaultState.setVault, JitoVaultState.deleteTicket] at hw
                    split at hw
                    · injection hw with heq; subst heq
                      have hPos := hBurnVaultPos { v1 with vrtReadyToClaim := ready' } (by
                        simp [JitoVaultState.setVault, JitoVaultState.deleteTicket])
                      rcases hVInv with ⟨h1, h2, h3, h4, _, _, _⟩
                      rcases hFees with ⟨f1, f2, f3, f4⟩
                      exact ⟨by simp [f1]; omega, by simp [f2]; omega,
                             by simp [f3]; omega, by simp [f4]; omega,
                             hPos.1, hPos.2, hSolv⟩
                    · exact hInv pk w hw
                  · intro otherPk hne; simp [JitoVaultState.setVault, JitoVaultState.deleteTicket, hne]
                  · intro otherTk hne; simp [JitoVaultState.setVault, JitoVaultState.deleteTicket, hne]
                  · intro pk h1 h2 h3 h4 h5
                    have hf1 := transferChecked_frame h3 h4 (liftToken_eq_ok ht1)
                    have hf2 := transferChecked_frame h3 h5 (liftToken_eq_ok ht2)
                    have hf3 := burn_frame h3 (liftToken_eq_ok ht3)
                    have hf4 := transferChecked_frame h1 h2 (liftToken_eq_ok ht4)
                    exact ((hf4.trans hf3).trans hf2).trans hf1

/--
  **CPI Spec 4 (`cpi::add_delegation`)**:
  Preserves `VaultRecordInv`, leaves `config`, `tickets`, `tokens`, and all other vaults unchanged.
-/
theorem cpi_add_delegation_spec
    {s s' : JitoVaultState} {vaultPk : Pubkey} {amount : Nat}
    (hInv : ∀ pk v, s.vaults pk = some v → VaultRecordInv v)
    (hOk  : stepVault s (.addDelegation vaultPk amount) = .ok s') :
    (∀ pk v, s'.vaults pk = some v → VaultRecordInv v) ∧
    s'.config = s.config ∧
    (∀ otherPk, otherPk ≠ vaultPk → s'.vaults otherPk = s.vaults otherPk) ∧
    s'.tickets = s.tickets ∧
    s'.tokens = s.tokens := by
  unfold stepVault at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hv : s.vaults vaultPk with
  | none => rw [hv] at hOk; cases hOk
  | some v =>
    rw [hv] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    cases hd : v.delegate amount with
    | error e => rw [hd] at hOk; cases hOk
    | ok v' =>
      rw [hd] at hOk; dsimp only at hOk
      injection hOk with hs'
      subst hs'
      have hSolv := delegate_preserves_solvency hd
      have hVInv := hInv vaultPk v hv
      have hFields :
          v'.depositFeeBps = v.depositFeeBps ∧
          v'.withdrawalFeeBps = v.withdrawalFeeBps ∧
          v'.rewardFeeBps = v.rewardFeeBps ∧
          v'.programFeeBps = v.programFeeBps ∧
          v'.tokensDeposited = v.tokensDeposited ∧
          v'.vrtSupply = v.vrtSupply := by
        unfold Vault.delegate at hd
        dsimp only [bind, Except.bind] at hd
        split at hd; · cases hd
        split at hd; · cases hd
        cases h1 : v.calculateSupportedAssetsRequestedForWithdrawal with
        | error e => rw [h1] at hd; cases hd
        | ok r =>
          rw [h1] at hd; dsimp only at hd
          cases h2 : v.delegationState.totalSecurity with
          | error e => rw [h2] at hd; cases hd
          | ok ts =>
            rw [h2] at hd; dsimp only at hd
            cases h3 : checkedSubU64 v.tokensDeposited ts with
            | error e => rw [h3] at hd; cases hd
            | ok r1 =>
              rw [h3] at hd; dsimp only at hd
              cases h4 : checkedSubU64 r1 r with
              | error e => rw [h4] at hd; cases hd
              | ok av =>
                rw [h4] at hd; dsimp only at hd
                split at hd; · cases hd
                cases h5 : v.delegationState.delegate amount with
                | error e => rw [h5] at hd; cases hd
                | ok ds' =>
                  rw [h5] at hd; dsimp only at hd
                  injection hd with hv'
                  subst hv'
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨?_, rfl, ?_, rfl, rfl⟩
      · intro pk w hw
        simp [JitoVaultState.setVault] at hw
        split at hw
        · injection hw with heq; subst heq
          rcases hVInv with ⟨h1, h2, h3, h4, h5, h6, _⟩
          rcases hFields with ⟨f1, f2, f3, f4, f5, f6⟩
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hSolv⟩
        · exact hInv pk w hw
      · intro otherPk hne; simp [JitoVaultState.setVault, hne]

/-! ### 4. Re-Exported Counterexamples for External Integrators -/

/-- Re-export: Fee-wallet withdrawal under-reservation DoS (`vault.rs:1130`). -/
abbrev cpi_caveat_fee_wallet_withdrawal_under_reserved :=
  @counterexample_fee_wallet_withdrawal_under_reserved

/-- Re-export: Missing self-transfer guard in `burn_withdrawal_ticket` (`burn_withdrawal_ticket.rs:43-47`). -/
abbrev cpi_caveat_burn_self_transfer_desyncs_accounting :=
  @counterexample_burn_self_transfer_desyncs_accounting

end Solana.Protocols.JitoRestaking.CpiSpec
