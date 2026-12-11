/-
  Solana/Protocols/WormholeSolana/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol integrating with
  Wormhole Solana Core Bridge + Token Bridge:
    1. Feature-gate pinning (`FeatureSet.v2`)
    2. `cpi_post_vaa_spec` — guardian quorum `> 2/3`, active guardian set, body-hash binding
    3. `cpi_claim_consume_spec` — one-shot VAA replay protection + frame condition
    4. `cpi_transfer_native_safe_spec` — exact custody delivery for `Tier0` safe mints + frame condition
    5. `cpi_complete_wrapped_spec` — replay-protected wrapped supply conservation
    6. `cpi_permanent_delegate_custody_exposure` — Token-2022 `Tier4_PermanentDelegate` mints
       allow the permanent delegate to debit Wormhole custody accounts directly without `custody_signer`!
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.WormholeSolana.Global

namespace Solana.Protocols.WormholeSolana.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.WormholeSolana

/-- Pinned target `FeatureSet` for Wormhole Solana Core Bridge & Token Bridge. -/
def WORMHOLE_SOLANA_FEATURES : FeatureSet := FeatureSet.v2

/-- **Frame Helper**: `SplToken.transferChecked` never modifies any token account `pk`
    distinct from `srcPk` and `dstPk`. -/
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

/-- **CPI Spec 1 (`cpi::post_vaa`)**:
    Any caller reading a `PostedVAA` produced by `post_vaa` is guaranteed:
      1. Guardian set was active & non-expired at posting time.
      2. Signature set matches guardian set index and exact `vaa.bodyHash`.
      3. Strict `> 2/3` guardian quorum signed (`3 * sigCount > 2 * gs.keys.length`). -/
theorem cpi_post_vaa_spec
    {gs : GuardianSet} {sigSet : SignatureSet} {vaa out : VaaBody}
    {now : Int} {bl : List Pubkey}
    (hOk : postVaa gs sigSet vaa now bl = .ok out) :
    out = vaa ∧
    sigSet.guardianSetIndex = gs.index ∧
    sigSet.hash = vaa.bodyHash ∧
    sigSet.key ∉ bl ∧
    (gs.expirationTime ≠ 0 → now ≤ (gs.expirationTime : Int)) ∧
    3 * countTrue sigSet.signatures > 2 * gs.keys.length :=
  post_vaa_quorum_and_binding hOk

/-- **CPI Spec 2 (`cpi::claim_consume`)**:
    Consuming a VAA claim marks `key` as claimed, blocks all future replays of `key`,
    and leaves every unrelated `ClaimKey` unchanged (frame condition). -/
theorem cpi_claim_consume_spec
    {ledger ledger' : ClaimLedger} {key : ClaimKey}
    (hOk : claimConsume ledger key = .ok ledger') :
    ledger' key = true ∧
    (∀ k, k ≠ key → ledger' k = ledger k) ∧
    claimConsume ledger' key = .error .alreadyClaimed :=
  claim_prevents_replay hOk

/-- **CPI Spec 3 (`cpi::transfer_native` on `Tier0` Safe Mints)**:
    For any `Tier0` safe mint (Legacy SPL or extension-free Token-2022):
      1. `fee ≤ amount` and `amount * truncDivisor decimals ≤ rawAmount` (no dust burn).
      2. Exact custody delivery (`out.amountDelivered = amount * truncDivisor decimals`).
      3. Zero CPI reentrancy (`out.triggeredHookProg = none`).
      4. **Frame Condition**: Every token account `pk ∉ {fromPk, custodyPk}` is unchanged. -/
theorem cpi_transfer_native_safe_spec
    {st : TokenState} {kind : TokenProgramKind}
    {fromPk mintPk custodyPk authPk : Pubkey}
    {decimals rawAmount rawFee targetChain amount fee : Nat}
    {out : TransferOutcome} {mint : Mint}
    (hm : st.mints mintPk = some mint)
    (hTier0 : RiskTier.ofProfile (classifyMint mint) = .tier0Safe)
    (hOk : transferNative st kind fromPk mintPk custodyPk authPk decimals rawAmount rawFee targetChain
            = .ok (amount, fee, out)) :
    fee ≤ amount ∧
    amount * truncDivisor decimals ≤ rawAmount ∧
    out.amountDelivered = amount * truncDivisor decimals ∧
    out.triggeredHookProg = none ∧
    (∀ pk, pk ≠ fromPk → pk ≠ custodyPk → out.newState.accounts pk = st.accounts pk) := by
  have hSafe := tier0_implies_isSafeMint mint hTier0
  have hMain := transfer_native_safe_exact_custody hm hSafe hOk
  refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2, ?_⟩
  unfold transferNative at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  dsimp only at hOk
  cases ht : transferChecked st kind fromPk mintPk custodyPk authPk true
               (rawAmount / truncDivisor decimals * truncDivisor decimals) decimals with
  | error e => rw [ht] at hOk; cases hOk
  | ok o =>
      rw [ht] at hOk
      injection hOk with hEq
      injection hEq with _ hRest
      injection hRest with _ hO
      subst hO
      intro pk hNeF hNeC
      exact transferChecked_frame hNeF hNeC ht

/-- **CPI Spec 4 (`cpi::complete_wrapped`)**:
    Consumes the VAA claim (blocking replay) and increases wrapped mint supply by exact `vaaAmount`. -/
theorem cpi_complete_wrapped_spec
    {ledger ledger' : ClaimLedger} {key : ClaimKey} {st st' : TokenState}
    {mintPk toPk toFeesPk mintAuthPk : Pubkey} {vaaAmount vaaFee : Nat}
    {mint : Mint} {toAcc feeAcc : TokenAccount}
    (hm : st.mints mintPk = some mint)
    (hto : st.accounts toPk = some toAcc)
    (hfee : st.accounts toFeesPk = some feeAcc)
    (hOk : completeWrapped ledger key st mintPk toPk toFeesPk mintAuthPk vaaAmount vaaFee
            = .ok (ledger', st')) :
    ledger' key = true ∧
    ∃ mint', st'.mints mintPk = some mint' ∧ mint'.supply = mint.supply + vaaAmount :=
  complete_wrapped_supply_conservation hm hto hfee hOk

/-- **CPI Risk Spec 5 (`TokenRiskProfile` `Tier4_PermanentDelegate` Custody Exposure)**:
    Because `modules/token_bridge/program/src/types.rs:320-330` accepts `spl_token_2022::id()`
    without rejecting `PermanentDelegate`, ANY `Tier4_PermanentDelegate` mint allows its
    permanent delegate `d` to debit Wormhole's `custody` PDA directly via Token-2022 without
    `custody_signer`! -/
theorem cpi_permanent_delegate_custody_exposure
    {mint : Mint} {custodyAcc : TokenAccount} {amount : Nat}
    (hTier4 : RiskTier.ofProfile (classifyMint mint) = .tier4PermanentDelegate)
    (hNeOwner : ∀ d, mint.extensions.permanentDelegate = some d → custodyAcc.owner ≠ d) :
    ∃ d, mint.extensions.permanentDelegate = some d ∧
         authorizeDebit mint custodyAcc d true amount = .ok none := by
  obtain ⟨hk, d, hpd⟩ := tier4_has_permanentDelegate mint hTier4
  exact ⟨d, hpd, token2022_permanent_delegate_bypasses_owner mint custodyAcc d amount hk hpd (hNeOwner d hpd)⟩

end Solana.Protocols.WormholeSolana.CpiSpec
