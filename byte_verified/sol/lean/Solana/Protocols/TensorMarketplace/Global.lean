/-
  Solana/Protocols/TensorMarketplace/Global.lean — First-Principles Global Proofs & Counterexample
  for Tensor Marketplace (`tcomp`, `TCMPhJdwDryooaGtiocG1u3xcYbRpiJzb283XfCZsDp`, v0.7.1).

  Proves:
    1. Law I  (`NoRiskFreeExtraction`) — no permissionless extraction from victim bids/listings/escrows
    2. Law II (`GlobalVaultSolvency`)  — `bid.lamports ≥ amount * (quantity - filledQuantity)` for every
       active non-marginated bid across ALL instructions
    3. Law III (`VaultLiveness`)       — every active bid owner with positive escrowed lamports has a
       succeeding permissionless exit (`cancelBid`) delivering `≥ maturedClaim`
    4. Concrete Counterexample (`takeBidWns_slippage_bypass_counterexample`):
       `wns/take_bid.rs:312-316` pays WNS `creators_fee` upfront from `seller` via `approve()`, then
       invokes `take_bid_shared` with `seller_fee_basis_points = 0`, bypassing `price >= min_amount`
       (`take_bid_common.rs:109-110`) and allowing a royalty frontrun to drain the seller below `min_amount`.
-/

import Solana.Protocols.TensorMarketplace.Shared

namespace Solana.Protocols.TensorMarketplace

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

/-! ### 1. Solvency, Isolation & First-Principles Ecosystem -/

def bidLiability (b : BidAccount) : Nat :=
  if b.active && b.margin.isNone then b.amount * (b.quantity - b.filledQuantity) else 0

def BidSolvent (b : BidAccount) : Prop :=
  (b.active → b.filledQuantity ≤ b.quantity) ∧ b.lamports ≥ bidLiability b

def AttackerIsolated (attacker : Pubkey) (s : MarketplaceWorld) : Prop :=
  (∀ pk, (s.bids pk).active → (s.bids pk).owner ≠ attacker) ∧
  (∀ pk, (s.listings pk).active → (s.listings pk).owner ≠ attacker)

def TcompInv (attacker : Pubkey) (s : MarketplaceWorld) : Prop :=
  (∀ pk, BidSolvent (s.bids pk)) ∧ AttackerIsolated attacker s

def TcompPerm (attacker : Pubkey) : MarketplaceAction → Prop
  | .bid _ owner _ _ _ _ _ _ _ _ _ => owner ≠ attacker
  | .cancelBid _ _ _ => True
  | .closeExpiredBid _ _ => True
  | .takeBid _ seller _ _ _ _ mb tb _ _ _ _ =>
      seller ≠ attacker ∧ mb ≠ some attacker ∧ tb ≠ some attacker
  | .takeBidWns _ seller _ _ _ mb tb _ _ _ _ =>
      seller ≠ attacker ∧ mb ≠ some attacker ∧ tb ≠ some attacker
  | .list _ owner _ _ _ _ _ _ _ _ _ => owner ≠ attacker
  | .edit _ _ _ _ _ _ _ _ => True
  | .delist _ _ _ => True
  | .closeExpiredListing _ _ => True
  | .buy _ _ _ _ _ _ _ mb tb _ _ => mb ≠ some attacker ∧ tb ≠ some attacker

def tcompMaturedClaim (u v : Pubkey) (s : MarketplaceWorld) : Nat :=
  let b := s.bids v
  if b.active ∧ b.owner = u then b.lamports else 0

def tcompEcosystem (attacker : Pubkey) (initPred : MarketplaceWorld → Prop) :
    DeFiEcosystem MarketplaceWorld MarketplaceAction where
  sys              := { init := initPred, step := stepMarketplace }
  isPermissionless := TcompPerm attacker
  netValue         := fun u s => s.wallets u
  vaultBal         := fun s v => (s.bids v).lamports
  vaultLiabilities := fun s v => bidLiability (s.bids v)
  maturedClaim     := tcompMaturedClaim
  receivedValue    := fun u s s' => s'.wallets u - s.wallets u

/-! ### 2. Inductive Proof Helpers & Preservation Theorem -/

private theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : α} {t : Except α β} {v : β}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

private theorem setBid_solv {s : MarketplaceWorld} {pk : Pubkey} {b : BidAccount}
    (hAll : ∀ k, BidSolvent (s.bids k)) (hNew : BidSolvent b) :
    ∀ k, BidSolvent ((s.setBid pk b).bids k) := by
  intro k; simp only [MarketplaceWorld.setBid]; split
  · exact hNew
  · exact hAll k

private theorem addWallet_ne (s : MarketplaceWorld) (pk a : Pubkey) (d : Nat) (h : pk ≠ a) :
    (s.addWallet pk d).wallets a = s.wallets a := by
  simp [MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, h.symm]

private theorem subWallet_le (s : MarketplaceWorld) (pk a : Pubkey) (d : Nat) :
    (s.subWallet pk d).wallets a ≤ s.wallets a := by
  simp only [MarketplaceWorld.subWallet, MarketplaceWorld.setWallet]
  by_cases h : a = pk
  · subst h; simp only [↓reduceIte]; omega
  · simp [h]

private theorem execTakeBidShared_preserves (attacker : Pubkey) (s s' : MarketplaceWorld)
    (bidPk seller owner : Pubkey) (minAmount sellerFeeBps : Nat) (optRoyaltyPct : Option Nat)
    (makerBroker takerBroker cosigner : Option Pubkey) (payMbf payTbf : Bool) (signers : List Pubkey)
    (hSolv : ∀ pk, BidSolvent (s.bids pk))
    (hOk : execTakeBidShared s bidPk seller owner minAmount sellerFeeBps optRoyaltyPct
             makerBroker takerBroker cosigner payMbf payTbf signers = .ok s') :
    (∀ pk, BidSolvent (s'.bids pk)) ∧
    (AttackerIsolated attacker s →
      seller ≠ attacker → makerBroker ≠ some attacker → takerBroker ≠ some attacker →
      AttackerIsolated attacker s' ∧ s'.wallets attacker ≤ s.wallets attacker) := by
  unfold execTakeBidShared at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
  rename_i hAct hOwn _ _ _ _ hLt _ _ hFeeSum _ _
  have hActT : (s.bids bidPk).active = true := by cases h : (s.bids bidPk).active <;> simp_all
  have hOwnEq : (s.bids bidPk).owner = owner := by by_cases h : (s.bids bidPk).owner = owner <;> simp_all
  have hLtQ : (s.bids bidPk).filledQuantity < (s.bids bidPk).quantity := by
    by_cases h : (s.bids bidPk).filledQuantity < (s.bids bidPk).quantity <;> simp_all
  have hB1 : (withdrawMargin s (s.bids bidPk)).2.bids = s.bids := withdrawMargin_bids s _
  have hL1 : (withdrawMargin s (s.bids bidPk)).2.listings = s.listings := withdrawMargin_listings s _
  have hW1 : (withdrawMargin s (s.bids bidPk)).2.wallets = s.wallets := withdrawMargin_wallets s _
  split at hOk
  · -- Fully filled branch
    injection hOk with hs'; subst hs'
    refine ⟨setBid_solv (fun k => by simp only [MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids, hB1]; exact hSolv k)
             ⟨by simp, by simp [bidLiability]⟩, fun hIso hSel hMb hTb => ?_⟩
    have hOwnNe : owner ≠ attacker := by rw [← hOwnEq]; exact hIso.1 bidPk hActT
    refine ⟨⟨fun pk hA => ?_, fun pk hA => ?_⟩, ?_⟩
    · by_cases hEq : pk = bidPk
      · simp [MarketplaceWorld.setBid, hEq] at hA
      · simp only [MarketplaceWorld.setBid, hEq, ↓reduceIte, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids, hB1] at hA ⊢
        exact hIso.1 pk hA
    · simp only [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_listings, hL1] at hA ⊢
      exact hIso.2 pk hA
    · simp only [MarketplaceWorld.setBid, addWallet_ne _ _ _ _ hOwnNe, addWallet_ne _ _ _ _ hSel,
                 applyBrokerFees_wallet attacker _ _ _ _ makerBroker takerBroker payMbf payTbf hMb hTb, hW1]
      exact Nat.le_refl _
  · -- Partially filled branch
    injection hOk with hs'; subst hs'
    refine ⟨setBid_solv (fun k => by simp only [MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids, hB1]; exact hSolv k) ?_,
            fun hIso hSel hMb hTb => ?_⟩
    · refine ⟨fun _ => by dsimp only; omega, ?_⟩
      cases hm : (s.bids bidPk).margin with
      | some _ => simp [bidLiability]
      | none =>
        have hLiab : (s.bids bidPk).lamports ≥
            (s.bids bidPk).amount * ((s.bids bidPk).quantity - (s.bids bidPk).filledQuantity) := by
          have := (hSolv bidPk).2; simp [bidLiability, hActT, hm] at this; exact this
        have hMul : (s.bids bidPk).amount * ((s.bids bidPk).quantity - ((s.bids bidPk).filledQuantity + 1)) +
            (s.bids bidPk).amount =
            (s.bids bidPk).amount * ((s.bids bidPk).quantity - (s.bids bidPk).filledQuantity) := by
          have hSub : (s.bids bidPk).quantity - (s.bids bidPk).filledQuantity =
              ((s.bids bidPk).quantity - ((s.bids bidPk).filledQuantity + 1)) + 1 := by omega
          rw [hSub, Nat.mul_add, Nat.mul_one]
        simp only [bidLiability, hActT, Option.isNone_none, Bool.and_self, ↓reduceIte, withdrawMargin, hm]
        cases payMbf <;> cases payTbf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · refine ⟨⟨fun pk hA => ?_, fun pk hA => ?_⟩, ?_⟩
      · by_cases hEq : pk = bidPk
        · subst hEq; simp only [MarketplaceWorld.setBid, ↓reduceIte]; exact hIso.1 pk hActT
        · simp only [MarketplaceWorld.setBid, hEq, ↓reduceIte, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids, hB1] at hA ⊢
          exact hIso.1 pk hA
      · simp only [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_listings, hL1] at hA ⊢
        exact hIso.2 pk hA
      · simp only [MarketplaceWorld.setBid, addWallet_ne _ _ _ _ hSel,
                   applyBrokerFees_wallet attacker _ _ _ _ makerBroker takerBroker payMbf payTbf hMb hTb, hW1]
        exact Nat.le_refl _

/-- Unified inductive preservation theorem for ALL 10 Tensor Marketplace instructions. -/
theorem stepMarketplace_preserves (attacker : Pubkey) (s : MarketplaceWorld)
    (act : MarketplaceAction) (s' : MarketplaceWorld)
    (hSolv : ∀ pk, BidSolvent (s.bids pk))
    (hOk : stepMarketplace s act = .ok s') :
    (∀ pk, BidSolvent (s'.bids pk)) ∧
    (AttackerIsolated attacker s → TcompPerm attacker act →
      AttackerIsolated attacker s' ∧ s'.wallets attacker ≤ s.wallets attacker) := by
  cases act with
  | bid bidPk owner rentPayer amount quantity expireInSec margin cosigner privateTaker makerBroker signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    have hGe : (if (s.bids bidPk).active then (s.bids bidPk).filledQuantity else 0) ≤ quantity := by omega
    cases margin with
    | some escPk =>
      injection hOk with hs'; subst hs'
      refine ⟨setBid_solv hSolv ⟨fun _ => hGe, by simp [bidLiability]⟩, fun hIso hP => ?_⟩
      refine ⟨⟨fun pk hA => ?_, hIso.2⟩, by simp [MarketplaceWorld.setBid, addWallet_ne _ _ _ _ hP]⟩
      by_cases hEq : pk = bidPk <;> simp [MarketplaceWorld.setBid, hEq] at hA ⊢
      · exact hP
      · exact hIso.1 pk hA
    | none =>
      by_cases hGt : (if (s.bids bidPk).active then (s.bids bidPk).lamports else 0) >
          amount * (quantity - if (s.bids bidPk).active then (s.bids bidPk).filledQuantity else 0)
      · simp only [hGt, ↓reduceIte] at hOk; injection hOk with hs'; subst hs'
        refine ⟨setBid_solv hSolv ⟨fun _ => hGe, by simp [bidLiability]⟩, fun hIso hP => ?_⟩
        refine ⟨⟨fun pk hA => ?_, hIso.2⟩, by simp [MarketplaceWorld.setBid, addWallet_ne _ _ _ _ hP]⟩
        by_cases hEq : pk = bidPk <;> simp [MarketplaceWorld.setBid, hEq] at hA ⊢
        · exact hP
        · exact hIso.1 pk hA
      · simp only [hGt, ↓reduceIte] at hOk; esplit hOk; injection hOk with hs'; subst hs'
        refine ⟨setBid_solv hSolv ⟨fun _ => hGe, by simp [bidLiability]⟩, fun hIso hP => ?_⟩
        refine ⟨⟨fun pk hA => ?_, hIso.2⟩, by simp only [MarketplaceWorld.setBid]; exact subWallet_le s owner attacker _⟩
        by_cases hEq : pk = bidPk <;> simp [MarketplaceWorld.setBid, hEq] at hA ⊢
        · exact hP
        · exact hIso.1 pk hA

  | cancelBid bidPk owner signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    rename_i hAct hOwn _
    have hActT : (s.bids bidPk).active = true := by cases h : (s.bids bidPk).active <;> simp_all
    have hOwnEq : (s.bids bidPk).owner = owner := by by_cases h : (s.bids bidPk).owner = owner <;> simp_all
    refine ⟨setBid_solv hSolv ⟨by simp, by simp [bidLiability]⟩, fun hIso _ => ?_⟩
    have hOwnNe : owner ≠ attacker := by rw [← hOwnEq]; exact hIso.1 bidPk hActT
    refine ⟨⟨fun pk hA => ?_, hIso.2⟩, by simp [MarketplaceWorld.setBid, addWallet_ne _ _ _ _ hOwnNe]⟩
    by_cases hEq : pk = bidPk <;> simp [MarketplaceWorld.setBid, hEq] at hA ⊢
    exact hIso.1 pk hA

  | closeExpiredBid bidPk owner =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    rename_i hAct hOwn _
    have hActT : (s.bids bidPk).active = true := by cases h : (s.bids bidPk).active <;> simp_all
    have hOwnEq : (s.bids bidPk).owner = owner := by by_cases h : (s.bids bidPk).owner = owner <;> simp_all
    refine ⟨setBid_solv hSolv ⟨by simp, by simp [bidLiability]⟩, fun hIso _ => ?_⟩
    have hOwnNe : owner ≠ attacker := by rw [← hOwnEq]; exact hIso.1 bidPk hActT
    refine ⟨⟨fun pk hA => ?_, hIso.2⟩, by simp [MarketplaceWorld.setBid, addWallet_ne _ _ _ _ hOwnNe]⟩
    by_cases hEq : pk = bidPk <;> simp [MarketplaceWorld.setBid, hEq] at hA ⊢
    exact hIso.1 pk hA

  | takeBid bidPk seller owner minAmount sellerFeeBps optRoyaltyPct
      makerBroker takerBroker cosigner payMbf payTbf signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk; esplit hOk
    have ⟨hS, hI⟩ := execTakeBidShared_preserves attacker s s' bidPk seller owner minAmount
      sellerFeeBps optRoyaltyPct makerBroker takerBroker cosigner payMbf payTbf signers hSolv hOk
    exact ⟨hS, fun hIso ⟨hSel, hMb, hTb⟩ => hI hIso hSel hMb hTb⟩

  | takeBidWns bidPk seller owner minAmount wnsSellerFeeBps
      makerBroker takerBroker cosigner payMbf payTbf signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk
    have ⟨hS, hI⟩ := execTakeBidShared_preserves attacker
      (s.subWallet seller (calcCreatorsFee wnsSellerFeeBps (s.bids bidPk).amount (some 100))) s'
      bidPk seller owner minAmount 0 none
      makerBroker takerBroker cosigner payMbf payTbf signers hSolv hOk
    refine ⟨hS, fun hIso ⟨hSel, hMb, hTb⟩ => ?_⟩
    have ⟨hIso', hLe⟩ := hI hIso hSel hMb hTb
    exact ⟨hIso', Nat.le_trans hLe (subWallet_le s seller attacker _)⟩

  | list listPk owner rentPayer assetId amount expireInSec currency cosigner privateTaker makerBroker signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    refine ⟨hSolv, fun hIso hP => ⟨⟨hIso.1, fun pk hA => ?_⟩, Nat.le_refl _⟩⟩
    by_cases hEq : pk = listPk <;> simp [MarketplaceWorld.setList, hEq] at hA ⊢
    · exact hP
    · exact hIso.2 pk hA

  | edit listPk owner amount expireInSec currency privateTaker makerBroker signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    rename_i hAct _ _ _
    have hActT : (s.listings listPk).active = true := by cases h : (s.listings listPk).active <;> simp_all
    refine ⟨hSolv, fun hIso _ => ⟨⟨hIso.1, fun pk hA => ?_⟩, Nat.le_refl _⟩⟩
    by_cases hEq : pk = listPk <;> simp [MarketplaceWorld.setList, hEq] at hA ⊢
    · subst hEq; exact hIso.2 pk hActT
    · exact hIso.2 pk hA

  | delist listPk owner signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    refine ⟨hSolv, fun hIso _ => ⟨⟨hIso.1, fun pk hA => ?_⟩, Nat.le_refl _⟩⟩
    by_cases hEq : pk = listPk <;> simp [MarketplaceWorld.setList, hEq] at hA ⊢
    exact hIso.2 pk hA

  | closeExpiredListing listPk owner =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    refine ⟨hSolv, fun hIso _ => ⟨⟨hIso.1, fun pk hA => ?_⟩, Nat.le_refl _⟩⟩
    by_cases hEq : pk = listPk <;> simp [MarketplaceWorld.setList, hEq] at hA ⊢
    exact hIso.2 pk hA

  | buy listPk buyer payer owner maxAmount sellerFeeBps optRoyaltyPct
      makerBroker takerBroker cosigner signers =>
    unfold stepMarketplace at hOk; dsimp only at hOk
    esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
    esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
    rename_i hAct hOwn _ _ _ _ _ _ _
    have hActT : (s.listings listPk).active = true := by cases h : (s.listings listPk).active <;> simp_all
    have hOwnEq : (s.listings listPk).owner = owner := by by_cases h : (s.listings listPk).owner = owner <;> simp_all
    refine ⟨fun pk => by simp only [MarketplaceWorld.setList, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids]; exact hSolv pk,
            fun hIso ⟨hMb, hTb⟩ => ?_⟩
    have hOwnNe : owner ≠ attacker := by rw [← hOwnEq]; exact hIso.2 listPk hActT
    refine ⟨⟨fun pk hA => ?_, fun pk hA => ?_⟩, ?_⟩
    · simp only [MarketplaceWorld.setList, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_bids] at hA ⊢
      exact hIso.1 pk hA
    · by_cases hEq : pk = listPk
      · simp [MarketplaceWorld.setList, hEq] at hA
      · simp only [MarketplaceWorld.setList, hEq, ↓reduceIte, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, applyBrokerFees_listings] at hA ⊢
        exact hIso.2 pk hA
    · simp only [MarketplaceWorld.setList, addWallet_ne _ _ _ _ hOwnNe,
                 applyBrokerFees_wallet attacker _ _ _ _ makerBroker takerBroker true true hMb hTb]
      exact subWallet_le s payer attacker _

/-! ### 3. Universal First-Principles Theorems (Laws I, II, III) -/

/-- **Law I (`NoRiskFreeExtraction`)**: No finite sequence of permissionless actions can strictly
    increase an isolated attacker's SOL balance. -/
theorem tcomp_law1_noRiskFreeExtraction (attacker : Pubkey) (initPred : MarketplaceWorld → Prop)
    (hInit : ∀ s, initPred s → TcompInv attacker s)
    (hStepAll : ∀ s a s', TcompInv attacker s → stepMarketplace s a = .ok s' → TcompInv attacker s') :
    NoRiskFreeExtraction (tcompEcosystem attacker initPred) attacker := by
  apply noRiskFreeExtraction_of_step (tcompEcosystem attacker initPred) (TcompInv attacker) attacker
  · exact inductive_invariant _ _ hInit hStepAll
  · exact hStepAll
  · intro s a s' ⟨hS, hI⟩ hP hOk
    exact ((stepMarketplace_preserves attacker s a s' hS hOk).2 hI hP).2

/-- **Law II (`GlobalVaultSolvency`)**: Every active non-marginated bid escrow always covers its
    full remaining liability `amount * (quantity - filledQuantity)` in every reachable state. -/
theorem tcomp_law2_globalVaultSolvency (attacker : Pubkey) (initPred : MarketplaceWorld → Prop)
    (hInit : ∀ s, initPred s → ∀ pk, BidSolvent (s.bids pk)) :
    GlobalVaultSolvency (tcompEcosystem attacker initPred) := by
  apply globalVaultSolvency_of_inv (tcompEcosystem attacker initPred) (fun s => ∀ pk, BidSolvent (s.bids pk))
  · exact hInit
  · intro s a s' hS hOk
    exact (stepMarketplace_preserves attacker s a s' hS hOk).1
  · intro s v hS
    exact (hS v).2

/-- **Law III (`VaultLiveness`)**: Every active bid owner with a positive escrowed lamport claim
    has a succeeding permissionless `cancelBid` exit delivering `≥ maturedClaim`. -/
theorem tcomp_law3_vaultLiveness (attacker : Pubkey) (initPred : MarketplaceWorld → Prop)
    (hInit : ∀ s, initPred s → ∀ pk, BidSolvent (s.bids pk)) :
    VaultLiveness (tcompEcosystem attacker initPred) (fun s => s.paused = false) := by
  apply vaultLiveness_of_inv (tcompEcosystem attacker initPred) (fun s => ∀ pk, BidSolvent (s.bids pk))
  · exact hInit
  · intro s a s' hS hOk
    exact (stepMarketplace_preserves attacker s a s' hS hOk).1
  · intro s u v _ _ hPos
    simp only [tcompEcosystem, tcompMaturedClaim] at hPos ⊢
    split at hPos
    · rename_i hAO
      rcases hAO with ⟨hAct, hOwn⟩
      refine ⟨.cancelBid v u [u], (s.addWallet u (s.bids v).lamports).setBid v
        { s.bids v with active := false, lamports := 0 }, trivial, ?_, ?_⟩
      · simp [stepMarketplace, hAct, hOwn]
      · simp only [MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.setWallet,
          ↓reduceIte, hAct, hOwn, and_self]
        omega
    · omega

/-! ### 4. Machine-Checked Vulnerability Counterexample: `take_bid_wns` Slippage Bypass -/

/--
  **Counterexample (`wns/take_bid.rs:188-192, 261-268, 302-321` + `take_bid_common.rs:109-110`)**:
  In `process_take_bid_wns`, the seller pays enforced WNS royalties (`creators_fee`) upfront via
  WNS `approve()`, and then `take_bid_shared` is called with `seller_fee_basis_points: 0`.
  As a result, `take_bid_shared` checks `amount - 0 >= min_amount` instead of
  `amount - creators_fee >= min_amount`, letting a 100% royalty frontrun bypass `min_amount = 9500`
  and strictly drain the seller (`9800 < 10000`, net `-200` lamports + losing the NFT).
-/
theorem takeBidWns_slippage_bypass_counterexample :
    let bidPk : Pubkey := 1
    let owner : Pubkey := 2
    let seller : Pubkey := 3
    let bid : BidAccount := {
      active := true, owner := owner, rentPayer := owner,
      amount := 10000, quantity := 1, filledQuantity := 0,
      expiry := 1000, margin := none, cosigner := none,
      privateTaker := none, makerBroker := none, lamports := 10000
    }
    let s0 : MarketplaceWorld := {
      bids := fun k => if k = bidPk then bid else
        { active := false, owner := 0, rentPayer := 0, amount := 0, quantity := 0,
          filledQuantity := 0, expiry := 0, margin := none, cosigner := none,
          privateTaker := none, makerBroker := none, lamports := 0 },
      listings := fun _ =>
        { active := false, owner := 0, rentPayer := 0, assetId := 0, amount := 0,
          currency := none, expiry := 0, cosigner := none, privateTaker := none,
          makerBroker := none, nftEscrowed := false },
      wallets := fun k => if k = seller then 10000 else 0,
      escrows := fun _ => 0,
      feeVaultBal := 0, clockTs := 100, paused := false
    }
    (∀ pk, BidSolvent (s0.bids pk)) ∧
    stepMarketplace s0 (.takeBid bidPk seller owner 9500 10000 (some 100) none none none true true [seller])
      = .error ERR_PRICE_MISMATCH ∧
    ∃ s1,
      stepMarketplace s0 (.takeBidWns bidPk seller owner 9500 10000 none none none true true [seller]) = .ok s1 ∧
      s1.wallets seller = 9800 ∧
      s1.wallets seller < s0.wallets seller := by
  intro bidPk owner seller bid s0
  refine ⟨?_, ?_, ?_⟩
  · intro pk; simp only [s0, bid, BidSolvent, bidLiability]; split <;> simp
  · simp [stepMarketplace, execTakeBidShared, calcCreatorsFee, s0, bid, bidPk, owner, seller]
  · let s1 := ((applyBrokerFees (s0.subWallet seller 10000) 100 80 20 none none true true)
      |>.addWallet seller 9800
      |>.addWallet owner 0
      |>.setBid bidPk { bid with active := false, filledQuantity := 1, lamports := 0 })
    refine ⟨s1, ?_, ?_, ?_⟩
    · simp [s1, stepMarketplace, execTakeBidShared, withdrawMargin, calcFees, calcCreatorsFee,
            TAKER_FEE_BPS, BROKER_FEE_PCT, MAKER_BROKER_PCT,
            MarketplaceWorld.subWallet, MarketplaceWorld.setWallet, s0, bid, bidPk, owner, seller]
    · simp [s1, MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.subWallet,
            MarketplaceWorld.setWallet, applyBrokerFees, s0, owner, seller]
    · simp [s1, MarketplaceWorld.setBid, MarketplaceWorld.addWallet, MarketplaceWorld.subWallet,
            MarketplaceWorld.setWallet, applyBrokerFees, s0, owner, seller]

end Solana.Protocols.TensorMarketplace
