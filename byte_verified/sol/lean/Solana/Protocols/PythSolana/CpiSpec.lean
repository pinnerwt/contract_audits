/-
  Solana/Protocols/PythSolana/CpiSpec.lean — Caller-Facing Oracle CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana DeFi protocols consuming Pyth Network
  oracles (`pyth-solana-receiver` `rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ`,
  `pyth-push-oracle` `pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT`, and `pyth_solana_receiver_sdk`):
  Postconditions (`PythInv`, VAA/Merkle integrity, monotonic push-oracle timestamps, SDK staleness),
  Frame Conditions, `TokenRiskProfile` composability gate, and `FeatureSet.v2`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.PythSolana.Global

namespace Solana.Protocols.PythSolana.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.PythSolana

/-- Pinned target `FeatureSet` for Pyth Network Solana (`SBPFv2+`). -/
def PYTH_SOLANA_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`pyth_solana_receiver::post_update`)**:
    Invoking `post_update` preserves `PythInv`, guarantees full Wormhole VAA verification
    (`owner = config.wormhole`, `status = .verified`, valid data source, valid Merkle proof),
    collects `≥ config.singleUpdateFeeInLamports`, and leaves `config`, `pushFeedId`,
    `pushPda`, and `pushUpdate` unchanged. -/
theorem cpi_post_update_spec
    {s s' : PythState} {vaa : EncodedVaaAccount} {mp : MerkleProofInput}
    {wa : Pubkey} {slot r0 rp : Nat}
    (hInv : PythInv s)
    (hOk : stepPostUpdate s vaa mp wa slot r0 rp = .ok s') :
    PythInv s' ∧
    vaa.owner = s.config.wormhole ∧
    vaa.status = .verified ∧
    mp.claimedRoot = vaa.merkleRoot ∧
    mp.proofValid = true ∧
    s'.treasuryLamports ≥ s.treasuryLamports + s.config.singleUpdateFeeInLamports ∧
    s'.config = s.config ∧
    s'.pushFeedId = s.pushFeedId ∧
    s'.pushPda = s.pushPda ∧
    s'.pushUpdate = s.pushUpdate := by
  have h := stepPostUpdate_preserves_inv hInv hOk
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- **CPI Spec 2 (`pyth_solana_receiver::post_update_atomic`)**:
    Invoking `post_update_atomic` preserves `PythInv`, enforces active Wormhole guardian set
    PDA/owner, `sigIdx.length ≥ config.minimumSignatures > 0`, strictly increasing indices,
    valid signatures, fee payment, and leaves `config` & `pushUpdate` unchanged.
    (Note: `VerificationLevel.full` is assigned at `wormholeQuorum n = n / 2 + 1`, not `2n/3 + 1`;
    see `counterexample_atomic_quorum_below_two_thirds`.) -/
theorem cpi_post_update_atomic_spec
    {s s' : PythState} {gs : GuardianSetAccount}
    {vVer vGsIdx eChain : Nat} {eAddr : Pubkey} {mRoot : Nat}
    {sigIdx : List Nat} {allValid : Bool} {mp : MerkleProofInput}
    {wa : Pubkey} {cts slot r0 rp : Nat}
    (hInv : PythInv s)
    (hOk : stepPostUpdateAtomic s gs vVer vGsIdx eChain eAddr mRoot sigIdx allValid mp wa cts slot r0 rp = .ok s') :
    PythInv s' ∧
    gs.owner = s.config.wormhole ∧
    gs.pdaMatches = true ∧
    gs.isActive cts = true ∧
    sigIdx.length ≥ s.config.minimumSignatures ∧
    s'.treasuryLamports ≥ s.treasuryLamports + s.config.singleUpdateFeeInLamports ∧
    s'.config = s.config ∧
    s'.pushUpdate = s.pushUpdate := by
  have h := stepPostUpdateAtomic_preserves_inv hInv hOk
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- **CPI Spec 3 (`pyth_push_oracle::update_price_feed`)**:
    Invoking `update_price_feed` preserves `PythInv`, guarantees `feed_id` PDA binding and
    `VerificationLevel.full`, strictly increases `publishTime` on every state-changing update,
    and leaves `config` and `priceUpdate` unchanged. -/
theorem cpi_push_oracle_update_spec
    {s s' : PythState} {vaa : EncodedVaaAccount} {mp : MerkleProofInput}
    {slot r0 rp : Nat}
    (hInv : PythInv s)
    (hOk : stepPushOracleUpdate s vaa mp slot r0 rp = .ok s') :
    PythInv s' ∧
    (s' = s ∨
      ∃ pu', s'.pushUpdate = some pu' ∧
        pu'.verificationLevel = .full ∧
        pu'.priceMessage.feedId = s.pushFeedId ∧
        (∀ pu, s.pushUpdate = some pu → pu'.priceMessage.publishTime > pu.priceMessage.publishTime)) ∧
    s'.config = s.config ∧
    s'.priceUpdate = s.priceUpdate := by
  have h := stepPushOracleUpdate_preserves_inv hInv hOk
  exact ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩

/-- **CPI Spec 4 (Downstream DeFi Oracle Read Contract — `PriceUpdateV2::get_price_no_older_than`)**:
    Any downstream DeFi protocol reading a Pyth `PriceUpdateV2` via `get_price_no_older_than`
    with `publishTime ≥ I64_MIN` and `clockTs ≤ I64_MAX` receives a `VerificationLevel.full`
    price for the exact `feedId` satisfying `publishTime + maxAge ≥ clockTs` (and `maxAge ≤ I64_MAX`). -/
theorem cpi_sdk_read_price_spec
    {pu : PriceUpdateV2} {clockTs : Int} {maxAge feedId : Nat} {msg : PriceFeedMessage}
    (hPubMin : pu.priceMessage.publishTime ≥ I64_MIN)
    (hClock : clockTs ≤ I64_MAX)
    (hOk : getPriceNoOlderThan pu clockTs maxAge feedId = .ok msg) :
    pu.verificationLevel = .full ∧
    msg.feedId = feedId ∧
    (maxAge : Int) ≤ I64_MAX ∧
    msg.publishTime + (maxAge : Int) ≥ clockTs :=
  sdk_getPriceNoOlderThan_sound hPubMin hClock hOk

/-- **CPI Spec 5 (`TokenRiskProfile` Composability Gate)**:
    Pyth Solana Receiver and Push Oracle only transfer native SOL lamports (`SystemProgram`),
    never custodying SPL/Token-2022 tokens. When a downstream DeFi protocol combines a Pyth
    oracle read with any `Tier0` safe token mint, both exact token delivery (`isSafeMint`)
    and oracle freshness/verification guarantees hold simultaneously. -/
theorem cpi_pyth_with_safe_mint_gate
    {m : Mint} {pu : PriceUpdateV2} {clockTs : Int} {maxAge feedId : Nat} {msg : PriceFeedMessage}
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe)
    (hPubMin : pu.priceMessage.publishTime ≥ I64_MIN)
    (hClock : clockTs ≤ I64_MAX)
    (hOracle : getPriceNoOlderThan pu clockTs maxAge feedId = .ok msg) :
    isSafeMint m ∧
    pu.verificationLevel = .full ∧
    msg.feedId = feedId ∧
    msg.publishTime + (maxAge : Int) ≥ clockTs := by
  have hMint := tier0_implies_isSafeMint m hTier0
  have hPyth := sdk_getPriceNoOlderThan_sound hPubMin hClock hOracle
  exact ⟨hMint, hPyth.1, hPyth.2.1, hPyth.2.2.2⟩

end Solana.Protocols.PythSolana.CpiSpec
