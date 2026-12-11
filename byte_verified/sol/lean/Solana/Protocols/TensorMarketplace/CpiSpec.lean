/-
  Solana/Protocols/TensorMarketplace/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for Tensor Marketplace (`tcomp`, `TCMPhJdwDryooaGtiocG1u3xcYbRpiJzb283XfCZsDp`, v0.7.1).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.TensorMarketplace.Global

namespace Solana.Protocols.TensorMarketplace.CpiSpec

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Protocols.TensorMarketplace

/-- Pinned target `FeatureSet` for Tensor Marketplace (`TCMPhJdwDryooaGtiocG1u3xcYbRpiJzb283XfCZsDp`). -/
def TCOMP_FEATURES : FeatureSet := FeatureSet.v2

/-! ### 1. Token Risk Classification (`Solana.Protocols.TokenRisk`) -/

/-- Native SOL and classic SPL currency mints (`freezeAuthority = none`) are `Tier0_Safe`
    under `buy` / `buy_*_spl` and `bid` / `take_bid_*`. -/
theorem tcomp_classic_spl_currency_tier0 (currencyMint : Mint)
    (hKind : currencyMint.programKind = .splToken) (hFreeze : currencyMint.freezeAuthority = none) :
    RiskTier.ofProfile (classifyMint currencyMint) = .tier0Safe ∧ isSafeMint currencyMint := by
  have hTier : RiskTier.ofProfile (classifyMint currencyMint) = .tier0Safe := by
    simp [RiskTier.ofProfile, classifyMint, hKind, hFreeze]
  exact ⟨hTier, tier0_implies_isSafeMint currencyMint hTier⟩

/-- Token-2022 currency mints with `TransferFee` are **AT RISK** (`tier1FeeOnTransfer`)
    in `buy_*_spl`: `transfer_checked` transfers gross `amount`, so seller & fee vault receive `amount - fee`. -/
theorem tcomp_t22_transfer_fee_currency_at_risk (currencyMint : Mint)
    (hKind : currencyMint.programKind = .token2022)
    (hNoPerm : currencyMint.extensions.permanentDelegate = none)
    (hNoHook : currencyMint.extensions.transferHook = none)
    (hNoNonTr : currencyMint.extensions.nonTransferable = false)
    (hNoFreeze : currencyMint.freezeAuthority = none)
    (feeCfg : TransferFeeConfig) (hFee : currencyMint.extensions.transferFee = some feeCfg) :
    RiskTier.ofProfile (classifyMint currencyMint) = .tier1FeeOnTransfer := by
  simp [RiskTier.ofProfile, classifyMint, hKind, hNoPerm, hNoHook, hNoNonTr, hNoFreeze, hFee]

/-- Token-2022 NFT mints with `PermanentDelegate` are **AT RISK** (`tier4PermanentDelegate`):
    the permanent delegate can drain an escrowed NFT from `list_ta`, freezing `delist`/`buy`. -/
theorem tcomp_t22_permanent_delegate_nft_at_risk (nftMint : Mint)
    (hKind : nftMint.programKind = .token2022)
    (delegate : Pubkey) (hPerm : nftMint.extensions.permanentDelegate = some delegate) :
    RiskTier.ofProfile (classifyMint nftMint) = .tier4PermanentDelegate := by
  simp [RiskTier.ofProfile, classifyMint, hKind, hPerm]

/-! ### 2. Caller-Facing CPI Hoare Specifications -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-- **CPI Spec 1 (`bid` — non-marginated)**: Preserves global bid solvency, sets `bidPk.lamports`
    to exact remaining liability `amount * (quantity - filledQuantity)`, and frames all unrelated
    bids and listings. -/
theorem cpi_bid_non_margin_spec {s s' : MarketplaceWorld}
    {bidPk owner rentPayer : Pubkey} {amount quantity expireInSec : Nat}
    {cosigner privateTaker makerBroker : Option Pubkey} {signers : List Pubkey}
    (hSolv : ∀ pk, BidSolvent (s.bids pk))
    (hOk : stepMarketplace s (.bid bidPk owner rentPayer amount quantity expireInSec
             none cosigner privateTaker makerBroker signers) = .ok s') :
    (∀ pk, BidSolvent (s'.bids pk)) ∧
    (s'.bids bidPk).active = true ∧
    (s'.bids bidPk).lamports = amount * ((s'.bids bidPk).quantity - (s'.bids bidPk).filledQuantity) ∧
    (∀ k, k ≠ bidPk → s'.bids k = s.bids k) ∧
    (∀ l, s'.listings l = s.listings l) := by
  have hSolv' := (stepMarketplace_preserves 0 s _ s' hSolv hOk).1
  unfold stepMarketplace at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  by_cases hGt : (if (s.bids bidPk).active then (s.bids bidPk).lamports else 0) >
      amount * (quantity - if (s.bids bidPk).active then (s.bids bidPk).filledQuantity else 0)
  · simp only [hGt, ↓reduceIte] at hOk; injection hOk with hs'; subst hs'
    exact ⟨hSolv', by simp [MarketplaceWorld.setBid], by simp [MarketplaceWorld.setBid],
           fun k hne => by simp [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, hne],
           fun _ => rfl⟩
  · simp only [hGt, ↓reduceIte] at hOk; esplit hOk; injection hOk with hs'; subst hs'
    exact ⟨hSolv', by simp [MarketplaceWorld.setBid], by simp [MarketplaceWorld.setBid],
           fun k hne => by simp [MarketplaceWorld.setBid, MarketplaceWorld.subWallet, MarketplaceWorld.setWallet, hne],
           fun _ => rfl⟩

/-- **CPI Spec 2 (`cancelBid`)**: Preserves global bid solvency, refunds full escrowed lamports to
    `owner`, closes `bidPk`, and frames all unrelated bids, listings, and wallets. -/
theorem cpi_cancelBid_spec {s s' : MarketplaceWorld} {bidPk owner : Pubkey} {signers : List Pubkey}
    (hSolv : ∀ pk, BidSolvent (s.bids pk))
    (hOk : stepMarketplace s (.cancelBid bidPk owner signers) = .ok s') :
    (∀ pk, BidSolvent (s'.bids pk)) ∧
    (s'.bids bidPk).active = false ∧
    (s'.bids bidPk).lamports = 0 ∧
    s'.wallets owner = s.wallets owner + (s.bids bidPk).lamports ∧
    (∀ k, k ≠ bidPk → s'.bids k = s.bids k) ∧
    (∀ l, s'.listings l = s.listings l) ∧
    (∀ w, w ≠ owner → s'.wallets w = s.wallets w) := by
  have hSolv' := (stepMarketplace_preserves 0 s _ s' hSolv hOk).1
  unfold stepMarketplace at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  exact ⟨hSolv', by simp [MarketplaceWorld.setBid], by simp [MarketplaceWorld.setBid],
         by simp [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet],
         fun k hne => by simp [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, hne],
         fun _ => rfl,
         fun w hne => by simp [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, hne]⟩

/-- **CPI Spec 3 (`takeBid` — standard Legacy/T22/Core/cNFT)**: Preserves global bid solvency,
    enforces seller slippage `amount - creatorFee ≥ minAmount`, increments `filledQuantity` by 1,
    and frames all unrelated bids and listings. -/
theorem cpi_takeBid_spec {s s' : MarketplaceWorld}
    {bidPk seller owner : Pubkey} {minAmount sellerFeeBps : Nat} {optRoyaltyPct : Option Nat}
    {makerBroker takerBroker cosigner : Option Pubkey} {payMbf payTbf : Bool} {signers : List Pubkey}
    (hSolv : ∀ pk, BidSolvent (s.bids pk))
    (hOk : stepMarketplace s (.takeBid bidPk seller owner minAmount sellerFeeBps optRoyaltyPct
             makerBroker takerBroker cosigner payMbf payTbf signers) = .ok s') :
    (∀ pk, BidSolvent (s'.bids pk)) ∧
    (s.bids bidPk).amount - calcCreatorsFee sellerFeeBps (s.bids bidPk).amount optRoyaltyPct ≥ minAmount ∧
    (s'.bids bidPk).filledQuantity = (s.bids bidPk).filledQuantity + 1 ∧
    (∀ k, k ≠ bidPk → s'.bids k = s.bids k) ∧
    (∀ l, s'.listings l = s.listings l) := by
  have hSolv' := (stepMarketplace_preserves 0 s _ s' hSolv hOk).1
  unfold stepMarketplace at hOk; dsimp only at hOk; esplit hOk
  unfold execTakeBidShared at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  rename_i _ _ _ _ _ _ _ _ hSlip _ _ _
  have hGe : (s.bids bidPk).amount - calcCreatorsFee sellerFeeBps (s.bids bidPk).amount optRoyaltyPct ≥ minAmount := by
    omega
  split at hOk
  · injection hOk with hs'; subst hs'
    refine ⟨hSolv', hGe, by simp [MarketplaceWorld.setBid],
            fun k hne => by simp [MarketplaceWorld.setBid, hne, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids, withdrawMargin_bids],
            fun _ => by simp [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_listings, withdrawMargin_listings]⟩
  · injection hOk with hs'; subst hs'
    refine ⟨hSolv', hGe, by simp [MarketplaceWorld.setBid],
            fun k hne => by simp [MarketplaceWorld.setBid, hne, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids, withdrawMargin_bids],
            fun _ => by simp [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_listings, withdrawMargin_listings]⟩

/-- **CPI Spec 4 (`buy`)**: Preserves global bid solvency, enforces buyer slippage
    `amount + creatorFee ≤ maxAmount`, closes `listPk`, and frames all bids & unrelated listings. -/
theorem cpi_buy_spec {s s' : MarketplaceWorld}
    {listPk buyer payer owner : Pubkey} {maxAmount sellerFeeBps : Nat} {optRoyaltyPct : Option Nat}
    {makerBroker takerBroker cosigner : Option Pubkey} {signers : List Pubkey}
    (hSolv : ∀ pk, BidSolvent (s.bids pk))
    (hOk : stepMarketplace s (.buy listPk buyer payer owner maxAmount sellerFeeBps optRoyaltyPct
             makerBroker takerBroker cosigner signers) = .ok s') :
    (∀ pk, BidSolvent (s'.bids pk)) ∧
    (s.listings listPk).amount + calcCreatorsFee sellerFeeBps (s.listings listPk).amount optRoyaltyPct ≤ maxAmount ∧
    (s'.listings listPk).active = false ∧
    (∀ b, s'.bids b = s.bids b) ∧
    (∀ l, l ≠ listPk → s'.listings l = s.listings l) := by
  have hSolv' := (stepMarketplace_preserves 0 s _ s' hSolv hOk).1
  unfold stepMarketplace at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
  rename_i _ _ _ _ _ _ _ hSlip _
  refine ⟨hSolv', by omega, by simp [MarketplaceWorld.setList],
          fun _ => by simp [MarketplaceWorld.setList, MarketplaceWorld.addWallet, MarketplaceWorld.subWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids],
          fun l hne => by simp [MarketplaceWorld.setList, MarketplaceWorld.addWallet, MarketplaceWorld.subWallet, MarketplaceWorld.setWallet, applyBrokerFees_listings, hne]⟩

end Solana.Protocols.TensorMarketplace.CpiSpec
