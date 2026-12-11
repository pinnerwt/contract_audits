/-
  Solana/Protocols/PythPushStore/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols invoking:
    1. `pyth-push-oracle::update_price_feed` (`pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT`)
    2. `pyth-price-store::{initialize, initialize_publisher, submit_prices}`
  Includes Postconditions, Frame Conditions on unrelated accounts, `TokenRiskProfile`
  composability gate, and pinned `FeatureSet.v2`.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.PythPushStore.Global

namespace Solana.Protocols.PythPushStore.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.PythPushStore

/-- Pinned target `FeatureSet` for Pyth Push Oracle & Pyth Price Store (`SBPFv2+`). -/
def PYTH_PUSH_STORE_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`pyth_push_oracle::update_price_feed`)**:
    Invoking `update_price_feed` preserves `PythPushStoreInv`, guarantees `VerificationLevel.full`,
    PDA-bound `feed_id`, strictly increasing `publish_time` on every state-changing update,
    no-op on stale timestamps, and leaves all `pyth-price-store` state (`storeConfig`,
    `pubConfigs`, `buffers`) untouched. -/
theorem cpi_update_price_feed_spec
    {s s' : PythPushStoreState} {inp : PushUpdateInput}
    (hInv : PythPushStoreInv s)
    (hOk : stepUpdatePriceFeed s inp = .ok s') :
    PythPushStoreInv s' ∧
    (∀ u, s'.wallets u ≤ s.wallets u) ∧
    (s' = s ∨
      let k := s.pushPda inp.shardId inp.feedId
      (s'.priceFeeds k).initialized = true ∧
      (s'.priceFeeds k).verificationLevel = .full ∧
      (s'.priceFeeds k).feedId = inp.feedId ∧
      ((s.priceFeeds k).initialized = true → (s'.priceFeeds k).publishTime > (s.priceFeeds k).publishTime)) ∧
    s'.storeConfig = s.storeConfig ∧
    s'.pubConfigs = s.pubConfigs ∧
    s'.buffers = s.buffers := by
  have hPres := stepUpdatePriceFeed_preserves hInv hOk
  unfold stepUpdatePriceFeed at hOk
  obtain ⟨_, h1⟩ := ite_err_eq_ok hOk
  obtain ⟨_, h2⟩ := ite_err_eq_ok h1
  by_cases hStale : !(inp.msgPublishTime > (if (s.priceFeeds (s.pushPda inp.shardId inp.feedId)).initialized
                                             then (s.priceFeeds (s.pushPda inp.shardId inp.feedId)).publishTime else 0))
  · simp only [hStale, ↓reduceIte, Except.ok.injEq] at h2; subst h2
    exact ⟨hPres.1, hPres.2.1, hPres.2.2, rfl, rfl, rfl⟩
  · simp only [hStale] at h2
    obtain ⟨_, h3⟩ := ite_err_eq_ok h2; obtain ⟨_, h4⟩ := ite_err_eq_ok h3
    obtain ⟨_, h5⟩ := ite_err_eq_ok h4; obtain ⟨_, h6⟩ := ite_err_eq_ok h5
    simp only [Except.ok.injEq] at h6; subst h6
    exact ⟨hPres.1, hPres.2.1, hPres.2.2, rfl, rfl, rfl⟩

/-- **CPI Spec 2 (`pyth_price_store::initialize_publisher`)**:
    Invoking `initialize_publisher` preserves `PythPushStoreInv`, binds
    `pubConfigs[pda(pub)].bufferAccount = bufKey` and `buffers[bufKey].publisher = pub`,
    requires `authority = storeConfig.authority`, and leaves `treasuryBal`, `priceFeeds`,
    and `storeConfig` untouched.
    (Precondition: `pubConfigs[pda(pub)].lamports = 0`; otherwise blocked by
    `counterexample_prefund_dos_initialize_publisher`.) -/
theorem cpi_initialize_publisher_spec
    {s s' : PythPushStoreState} {authority publisher bufKey : Pubkey} {sig : Bool}
    (hInv : PythPushStoreInv s)
    (hOk : stepInitializePublisher s authority publisher bufKey sig = .ok s') :
    PythPushStoreInv s' ∧
    authority = s.storeConfig.authority ∧
    (s'.pubConfigs (s.pubConfigPda publisher)).format = PUBLISHER_CONFIG_FORMAT ∧
    (s'.pubConfigs (s.pubConfigPda publisher)).bufferAccount = bufKey ∧
    (s'.buffers bufKey).format = BUFFER_FORMAT ∧
    (s'.buffers bufKey).publisher = publisher ∧
    s'.treasuryBal = s.treasuryBal ∧
    s'.priceFeeds = s.priceFeeds ∧
    s'.storeConfig = s.storeConfig := by
  have hPres := stepInitializePublisher_preserves hInv hOk
  unfold stepInitializePublisher at hOk
  obtain ⟨_, h1⟩ := ite_err_eq_ok hOk; obtain ⟨_, h2⟩ := ite_err_eq_ok h1
  obtain ⟨hAuthNe, h3⟩ := ite_err_eq_ok h2; obtain ⟨_, h4⟩ := ite_err_eq_ok h3
  obtain ⟨_, h5⟩ := ite_err_eq_ok h4; obtain ⟨_, h6⟩ := ite_err_eq_ok h5
  obtain ⟨_, h7⟩ := ite_err_eq_ok h6; obtain ⟨_, h8⟩ := ite_err_eq_ok h7
  obtain ⟨_, h9⟩ := ite_err_eq_ok h8; obtain ⟨_, h10⟩ := ite_err_eq_ok h9
  simp only [Except.ok.injEq] at h10; subst h10
  have hAuthEq : authority = s.storeConfig.authority := by
    cases Decidable.em (authority = s.storeConfig.authority) with
    | inl h => exact h | inr h => exact absurd h hAuthNe
  exact ⟨hPres.1, hAuthEq, by simp, by simp, by simp, by simp, rfl, rfl, rfl⟩

/-- **CPI Spec 3 (`pyth_price_store::submit_prices`)**:
    Invoking `submit_prices` on-chain preserves `PythPushStoreInv` (including strict buffer
    bounds `numPrices * 20 ≤ dataLen - 48`), leaves all wallets, treasury balances,
    push-oracle feeds, `storeConfig`, `pubConfigs`, and unrelated buffers untouched. -/
theorem cpi_submit_prices_spec
    {s s' : PythPushStoreState} {publisher bufKey : Pubkey} {sig : Bool}
    {slot len : Nat}
    (hInv : PythPushStoreInv s)
    (hOk : stepSubmitPrices s publisher bufKey sig slot len = .ok s') :
    PythPushStoreInv s' ∧
    (s'.buffers bufKey).numPrices * BUFFERED_PRICE_SIZE ≤
      (s'.buffers bufKey).dataLen - BUFFER_HEADER_SIZE ∧
    (∀ k, k ≠ bufKey → s'.buffers k = s.buffers k) ∧
    s'.wallets = s.wallets ∧
    s'.treasuryBal = s.treasuryBal ∧
    s'.priceFeeds = s.priceFeeds ∧
    s'.storeConfig = s.storeConfig ∧
    s'.pubConfigs = s.pubConfigs := by
  have hPres := stepSubmitPrices_preserves hInv hOk
  unfold stepSubmitPrices at hOk
  obtain ⟨_, h1⟩ := ite_err_eq_ok hOk; obtain ⟨_, h2⟩ := ite_err_eq_ok h1
  obtain ⟨_, h3⟩ := ite_err_eq_ok h2; obtain ⟨_, h4⟩ := ite_err_eq_ok h3
  obtain ⟨_, h5⟩ := ite_err_eq_ok h4; obtain ⟨_, h6⟩ := ite_err_eq_ok h5
  obtain ⟨_, h7⟩ := ite_err_eq_ok h6
  cases hRes : (bufferUpdateRaw (s.buffers bufKey) slot len).2 with
  | error e => rw [hRes] at h7; simp at h7
  | ok newBuf =>
      rw [hRes] at h7; simp only [Except.ok.injEq] at h7; subst h7
      obtain ⟨_, _, hNLen, _, hNBound⟩ := bufferUpdateRaw_ok_spec hRes
      refine ⟨hPres.1, ?_, fun k hk => by simp [hk], rfl, rfl, rfl, rfl, rfl⟩
      simp only [↓reduceIte, hNLen]; exact hNBound

/-- **CPI Spec 4 (`TokenRiskProfile` Composability Gate)**:
    `pyth-push-oracle` and `pyth-price-store` only handle native SOL lamports (rent & fees)
    and never custody SPL/Token-2022 mints. Any downstream DeFi protocol combining a
    `pyth-push-oracle` feed with a `Tier0` safe mint satisfies both `isSafeMint` and
    `VerificationLevel.full` + `feedId` PDA binding. -/
theorem cpi_push_oracle_with_safe_mint_gate
    {m : Mint} {s : PythPushStoreState} {shard feed : Nat}
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe)
    (hInv : PythPushStoreInv s)
    (hInit : (s.priceFeeds (s.pushPda shard feed)).initialized = true) :
    isSafeMint m ∧
    (s.priceFeeds (s.pushPda shard feed)).verificationLevel = .full ∧
    (s.priceFeeds (s.pushPda shard feed)).feedId = feed := by
  have hMint := tier0_implies_isSafeMint m hTier0
  have hFeed := hInv.2.1 shard feed hInit
  exact ⟨hMint, hFeed.1, hFeed.2.2.1⟩

end Solana.Protocols.PythPushStore.CpiSpec
