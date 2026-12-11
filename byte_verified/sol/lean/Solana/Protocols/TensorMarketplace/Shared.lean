/-
  Solana/Protocols/TensorMarketplace/Shared.lean — Core State, Fee/Royalty Math & 1:1
  Instruction Semantics for Tensor Marketplace (`tcomp`, `TCMPhJdwDryooaGtiocG1u3xcYbRpiJzb283XfCZsDp`, v0.7.1).

  Audited source: `/home/pgi/trading/audits/tensor-marketplace/program/src/`
    - `state.rs`, `shared.rs`, `error.rs`, `lib.rs`
    - `instructions/{bid,cancel_bid,close_expired_bid,edit,take_bid_common,noop}.rs`
    - `instructions/{compressed,legacy,token22,mpl_core,wns}/{list,delist,buy,buy_spl,close_expired_listing,take_bid}.rs`
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.TensorMarketplace

open Solana.Runtime

/-! ### 1. Constants, Error Codes (`error.rs`) & Fee/Royalty Math -/

def CURRENT_TCOMP_VERSION : Nat := 1
def MAX_EXPIRY_SEC : Nat := 31536000
def TAKER_FEE_BPS : Nat := 200
def BROKER_FEE_PCT : Nat := 50
def MAKER_BROKER_PCT : Nat := 80

-- Exact Anchor error codes (`error.rs`: 6000 + variant discriminant)
def ERR_ARITHMETIC       : RuntimeError := .ProgramError 6100
def ERR_EXPIRY_TOO_LARGE : RuntimeError := .ProgramError 6101
def ERR_BAD_OWNER        : RuntimeError := .ProgramError 6102
def ERR_PRICE_MISMATCH   : RuntimeError := .ProgramError 6105
def ERR_INSUFF_BAL       : RuntimeError := .ProgramError 6107
def ERR_BID_EXPIRED      : RuntimeError := .ProgramError 6108
def ERR_TAKER_NOT_ALLOW  : RuntimeError := .ProgramError 6109
def ERR_BID_NOT_EXPIRED  : RuntimeError := .ProgramError 6111
def ERR_BROKER_MISMATCH  : RuntimeError := .ProgramError 6124
def ERR_LISTING_EXPIRED  : RuntimeError := .ProgramError 6126
def ERR_LIST_NOT_EXPIRED : RuntimeError := .ProgramError 6127
def ERR_BAD_QUANTITY     : RuntimeError := .ProgramError 6128
def ERR_BID_FULLY_FILLED : RuntimeError := .ProgramError 6129
def ERR_BAD_COSIGNER     : RuntimeError := .ProgramError 6132
def ERR_NOT_ACTIVE       : RuntimeError := .ProgramError 6199

/-- Exact 1:1 model of `tensor_toolbox::calc_fees` (`take_bid_common.rs:70-76`, `buy.rs:208-214`).
    Returns `(tcompFee, makerBrokerFee, takerBrokerFee)`. -/
def calcFees (amount : Nat) (tnsrDiscount : Bool) : Nat × Nat × Nat :=
  let baseTakerFee := (amount * TAKER_FEE_BPS) / 10000
  let takerFee := if tnsrDiscount then (baseTakerFee * 75) / 100 else baseTakerFee
  let brokerFee := (takerFee * BROKER_FEE_PCT) / 100
  let makerBrokerFee := (brokerFee * MAKER_BROKER_PCT) / 100
  let takerBrokerFee := brokerFee - makerBrokerFee
  let tcompFee := takerFee - brokerFee
  (tcompFee, makerBrokerFee, takerBrokerFee)

theorem calcFees_sum_le (amount : Nat) (tnsrDiscount : Bool) :
    let (tf, mbf, tbf) := calcFees amount tnsrDiscount
    tf + mbf + tbf ≤ amount := by
  cases tnsrDiscount <;>
    simp only [calcFees, TAKER_FEE_BPS, BROKER_FEE_PCT, MAKER_BROKER_PCT, ↓reduceIte, Bool.false_eq_true] <;>
    omega

/-- Exact 1:1 model of `tensor_toolbox::calc_creators_fee` (`take_bid_common.rs:78-86`). -/
def calcCreatorsFee (sellerFeeBps amount : Nat) (optRoyaltyPct : Option Nat) : Nat :=
  let pct := optRoyaltyPct.getD 0
  let rawFee := (amount * sellerFeeBps) / 10000
  (rawFee * pct) / 100

/-! ### 2. Protocol State (`state.rs:27-167`) -/

structure BidAccount where
  active         : Bool
  owner          : Pubkey
  rentPayer      : Pubkey
  amount         : Nat
  quantity       : Nat
  filledQuantity : Nat
  expiry         : Nat
  margin         : Option Pubkey
  cosigner       : Option Pubkey
  privateTaker   : Option Pubkey
  makerBroker    : Option Pubkey
  lamports       : Nat
  deriving DecidableEq

structure ListAccount where
  active       : Bool
  owner        : Pubkey
  rentPayer    : Pubkey
  assetId      : Pubkey
  amount       : Nat
  currency     : Option Pubkey
  expiry       : Nat
  cosigner     : Option Pubkey
  privateTaker : Option Pubkey
  makerBroker  : Option Pubkey
  nftEscrowed  : Bool
  deriving DecidableEq

structure MarketplaceWorld where
  bids        : Pubkey → BidAccount
  listings    : Pubkey → ListAccount
  wallets     : Pubkey → Nat
  escrows     : Pubkey → Nat
  feeVaultBal : Nat
  clockTs     : Nat
  paused      : Bool

def MarketplaceWorld.setBid (s : MarketplaceWorld) (pk : Pubkey) (b : BidAccount) :
    MarketplaceWorld :=
  { s with bids := fun k => if k = pk then b else s.bids k }

def MarketplaceWorld.setList (s : MarketplaceWorld) (pk : Pubkey) (l : ListAccount) :
    MarketplaceWorld :=
  { s with listings := fun k => if k = pk then l else s.listings k }

def MarketplaceWorld.setWallet (s : MarketplaceWorld) (pk : Pubkey) (bal : Nat) :
    MarketplaceWorld :=
  { s with wallets := fun k => if k = pk then bal else s.wallets k }

def MarketplaceWorld.addWallet (s : MarketplaceWorld) (pk : Pubkey) (delta : Nat) :
    MarketplaceWorld :=
  s.setWallet pk (s.wallets pk + delta)

def MarketplaceWorld.subWallet (s : MarketplaceWorld) (pk : Pubkey) (delta : Nat) :
    MarketplaceWorld :=
  s.setWallet pk (s.wallets pk - delta)

def MarketplaceWorld.setEscrow (s : MarketplaceWorld) (pk : Pubkey) (bal : Nat) :
    MarketplaceWorld :=
  { s with escrows := fun k => if k = pk then bal else s.escrows k }

/-- Optional shared-escrow withdrawal (`take_bid_common.rs:115-142`). -/
def withdrawMargin (s : MarketplaceWorld) (b : BidAccount) : Nat × MarketplaceWorld :=
  match b.margin with
  | some escPk =>
    if s.escrows escPk < b.amount then (0, s)
    else (b.lamports + b.amount, s.setEscrow escPk (s.escrows escPk - b.amount))
  | none => (b.lamports, s)

theorem withdrawMargin_bids (s : MarketplaceWorld) (b : BidAccount) :
    (withdrawMargin s b).2.bids = s.bids := by
  unfold withdrawMargin; cases b.margin with | none => rfl | some escPk => by_cases h : s.escrows escPk < b.amount <;> simp [h, MarketplaceWorld.setEscrow]

theorem withdrawMargin_listings (s : MarketplaceWorld) (b : BidAccount) :
    (withdrawMargin s b).2.listings = s.listings := by
  unfold withdrawMargin; cases b.margin with | none => rfl | some escPk => by_cases h : s.escrows escPk < b.amount <;> simp [h, MarketplaceWorld.setEscrow]

theorem withdrawMargin_wallets (s : MarketplaceWorld) (b : BidAccount) :
    (withdrawMargin s b).2.wallets = s.wallets := by
  unfold withdrawMargin; cases b.margin with | none => rfl | some escPk => by_cases h : s.escrows escPk < b.amount <;> simp [h, MarketplaceWorld.setEscrow]

/-- Distribute protocol + optional maker/taker broker fees (`take_bid_common.rs:145-157`, `buy.rs:270-289`). -/
def applyBrokerFees (s : MarketplaceWorld) (tcompFee mbf tbf : Nat)
    (mb tb : Option Pubkey) (payMb payTb : Bool) : MarketplaceWorld :=
  let s1 := { s with feeVaultBal := s.feeVaultBal + tcompFee }
  let s2 := match mb with
    | some m => if payMb then s1.addWallet m mbf else s1
    | none => { s1 with feeVaultBal := s1.feeVaultBal + (if payMb then mbf else 0) }
  match tb with
  | some t => if payTb then s2.addWallet t tbf else s2
  | none => { s2 with feeVaultBal := s2.feeVaultBal + (if payTb then tbf else 0) }

theorem applyBrokerFees_bids (s : MarketplaceWorld) (tf mbf tbf : Nat)
    (mb tb : Option Pubkey) (p1 p2 : Bool) :
    (applyBrokerFees s tf mbf tbf mb tb p1 p2).bids = s.bids := by
  unfold applyBrokerFees; cases mb <;> cases tb <;> cases p1 <;> cases p2 <;> rfl

theorem applyBrokerFees_listings (s : MarketplaceWorld) (tf mbf tbf : Nat)
    (mb tb : Option Pubkey) (p1 p2 : Bool) :
    (applyBrokerFees s tf mbf tbf mb tb p1 p2).listings = s.listings := by
  unfold applyBrokerFees; cases mb <;> cases tb <;> cases p1 <;> cases p2 <;> rfl

theorem applyBrokerFees_wallet (a : Pubkey) (s : MarketplaceWorld) (tf mbf tbf : Nat)
    (mb tb : Option Pubkey) (p1 p2 : Bool) (hMb : mb ≠ some a) (hTb : tb ≠ some a) :
    (applyBrokerFees s tf mbf tbf mb tb p1 p2).wallets a = s.wallets a := by
  unfold applyBrokerFees
  cases mb with
  | none =>
    cases tb with
    | none => rfl
    | some t =>
      have ht : t ≠ a := fun h => hTb (by simp [h])
      cases p2 <;> simp [MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, ht.symm]
  | some m =>
    have hm : m ≠ a := fun h => hMb (by simp [h])
    cases tb with
    | none =>
      cases p1 <;> simp [MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, hm.symm]
    | some t =>
      have ht : t ≠ a := fun h => hTb (by simp [h])
      cases p1 <;> cases p2 <;> simp [MarketplaceWorld.addWallet, MarketplaceWorld.setWallet, hm.symm, ht.symm]

/-! ### 3. Instructions (1:1 Verbatim Translation) -/

inductive MarketplaceAction where
  | bid (bidPk owner rentPayer : Pubkey) (amount quantity expireInSec : Nat)
      (margin cosigner privateTaker makerBroker : Option Pubkey) (signers : List Pubkey)
  | cancelBid (bidPk owner : Pubkey) (signers : List Pubkey)
  | closeExpiredBid (bidPk owner : Pubkey)
  | takeBid (bidPk seller owner : Pubkey) (minAmount sellerFeeBps : Nat)
      (optRoyaltyPct : Option Nat) (makerBroker takerBroker cosigner : Option Pubkey)
      (payMakerBroker payTakerBroker : Bool) (signers : List Pubkey)
  | takeBidWns (bidPk seller owner : Pubkey) (minAmount wnsSellerFeeBps : Nat)
      (makerBroker takerBroker cosigner : Option Pubkey)
      (payMakerBroker payTakerBroker : Bool) (signers : List Pubkey)
  | list (listPk owner rentPayer assetId : Pubkey) (amount expireInSec : Nat)
      (currency cosigner privateTaker makerBroker : Option Pubkey) (signers : List Pubkey)
  | edit (listPk owner : Pubkey) (amount expireInSec : Nat)
      (currency privateTaker makerBroker : Option Pubkey) (signers : List Pubkey)
  | delist (listPk owner : Pubkey) (signers : List Pubkey)
  | closeExpiredListing (listPk owner : Pubkey)
  | buy (listPk buyer payer owner : Pubkey) (maxAmount sellerFeeBps : Nat)
      (optRoyaltyPct : Option Nat) (makerBroker takerBroker cosigner : Option Pubkey)
      (signers : List Pubkey)

/-- Shared bid-take settlement (`instructions/take_bid_common.rs:35-202`). -/
def execTakeBidShared (s : MarketplaceWorld) (bidPk seller owner : Pubkey)
    (minAmount sellerFeeBps : Nat) (optRoyaltyPct : Option Nat)
    (makerBroker takerBroker cosigner : Option Pubkey)
    (payMakerBroker payTakerBroker : Bool) (signers : List Pubkey) :
    RuntimeResult MarketplaceWorld :=
  let b := s.bids bidPk
  if !b.active then .error ERR_NOT_ACTIVE
  else if b.owner ≠ owner then .error ERR_BAD_OWNER
  else if b.expiry < s.clockTs then .error ERR_BID_EXPIRED
  else if b.privateTaker.isSome && b.privateTaker ≠ some seller then .error ERR_TAKER_NOT_ALLOW
  else if b.makerBroker ≠ makerBroker then .error ERR_BROKER_MISMATCH
  else if b.cosigner.isSome && (b.cosigner ≠ cosigner || !cosigner.all (fun c => signers.contains c)) then
    .error ERR_BAD_COSIGNER
  else if !(b.filledQuantity < b.quantity) then .error ERR_BID_FULLY_FILLED
  else
    let (tcompFee, makerBrokerFee, takerBrokerFee) := calcFees b.amount false
    let creatorFee := calcCreatorsFee sellerFeeBps b.amount optRoyaltyPct
    -- `take_bid_common.rs:109-110`: price = amount - creator_fee >= min_amount
    if b.amount < creatorFee then .error ERR_ARITHMETIC
    else if b.amount - creatorFee < minAmount then .error ERR_PRICE_MISMATCH
    else if b.amount < tcompFee + makerBrokerFee + takerBrokerFee + creatorFee then
      .error ERR_ARITHMETIC
    else
      let sellerProceeds := b.amount - (tcompFee + makerBrokerFee + takerBrokerFee + creatorFee)
      let actualMbf := if payMakerBroker then makerBrokerFee else 0
      let actualTbf := if payTakerBroker then takerBrokerFee else 0
      let totalDebited := tcompFee + actualMbf + actualTbf + creatorFee + sellerProceeds
      let (avail, s1) := withdrawMargin s b
      if b.margin.isSome && s.escrows (b.margin.getD 0) < b.amount then .error ERR_INSUFF_BAL
      else if avail < totalDebited then .error ERR_INSUFF_BAL
      else
        let remLamports := avail - totalDebited
        let newFilled := b.filledQuantity + 1
        let s4 := applyBrokerFees s1 tcompFee makerBrokerFee takerBrokerFee
          makerBroker takerBroker payMakerBroker payTakerBroker
        let s5 := s4.addWallet seller sellerProceeds
        if newFilled = b.quantity then
          let s6 := s5.addWallet owner remLamports
          .ok (s6.setBid bidPk { b with active := false, filledQuantity := newFilled, lamports := 0 })
        else
          .ok (s5.setBid bidPk { b with filledQuantity := newFilled, lamports := remLamports })

/-- Master state transition function for Tensor Marketplace (`tcomp`). -/
def stepMarketplace (s : MarketplaceWorld) (act : MarketplaceAction) :
    RuntimeResult MarketplaceWorld :=
  match act with
  | .bid bidPk owner rentPayer amount quantity expireInSec margin cosigner privateTaker makerBroker signers =>
    if !signers.contains owner then .error (.MissingRequiredSignature owner)
    else if expireInSec > MAX_EXPIRY_SEC then .error ERR_EXPIRY_TOO_LARGE
    else if quantity < 1 then .error ERR_BAD_QUANTITY
    else
      let prev := s.bids bidPk
      let prevFilled := if prev.active then prev.filledQuantity else 0
      if prev.active && prev.owner ≠ owner then .error ERR_BAD_OWNER
      else if quantity < prevFilled then .error ERR_BAD_QUANTITY
      else
        let remQty := quantity - prevFilled
        let depositAmt := amount * remQty
        let prevBal := if prev.active then prev.lamports else 0
        let newCosigner := if prev.active then prev.cosigner else cosigner
        let newRentPayer := if prev.active then prev.rentPayer else rentPayer
        match margin with
        | some escPk =>
          let s1 := s.addWallet owner prevBal
          .ok (s1.setBid bidPk {
            active := true, owner := owner, rentPayer := newRentPayer,
            amount := amount, quantity := quantity, filledQuantity := prevFilled,
            expiry := s.clockTs + expireInSec, margin := some escPk,
            cosigner := newCosigner, privateTaker := privateTaker,
            makerBroker := makerBroker, lamports := 0 })
        | none =>
          if prevBal > depositAmt then
            let s1 := s.addWallet owner (prevBal - depositAmt)
            .ok (s1.setBid bidPk {
              active := true, owner := owner, rentPayer := newRentPayer,
              amount := amount, quantity := quantity, filledQuantity := prevFilled,
              expiry := s.clockTs + expireInSec, margin := none,
              cosigner := newCosigner, privateTaker := privateTaker,
              makerBroker := makerBroker, lamports := depositAmt })
          else
            let diff := depositAmt - prevBal
            if s.wallets owner < diff then .error ERR_INSUFF_BAL
            else
              let s1 := s.subWallet owner diff
              .ok (s1.setBid bidPk {
                active := true, owner := owner, rentPayer := newRentPayer,
                amount := amount, quantity := quantity, filledQuantity := prevFilled,
                expiry := s.clockTs + expireInSec, margin := none,
                cosigner := newCosigner, privateTaker := privateTaker,
                makerBroker := makerBroker, lamports := depositAmt })

  | .cancelBid bidPk owner signers =>
    let b := s.bids bidPk
    if !b.active then .error ERR_NOT_ACTIVE
    else if b.owner ≠ owner then .error ERR_BAD_OWNER
    else if !signers.contains owner then .error (.MissingRequiredSignature owner)
    else
      let s1 := s.addWallet owner b.lamports
      .ok (s1.setBid bidPk { b with active := false, lamports := 0 })

  | .closeExpiredBid bidPk owner =>
    let b := s.bids bidPk
    if !b.active then .error ERR_NOT_ACTIVE
    else if b.owner ≠ owner then .error ERR_BAD_OWNER
    else if !(b.expiry < s.clockTs) then .error ERR_BID_NOT_EXPIRED
    else
      let s1 := s.addWallet owner b.lamports
      .ok (s1.setBid bidPk { b with active := false, lamports := 0 })

  | .takeBid bidPk seller owner minAmount sellerFeeBps optRoyaltyPct
      makerBroker takerBroker cosigner payMbf payTbf signers =>
    if !signers.contains seller then .error (.MissingRequiredSignature seller)
    else execTakeBidShared s bidPk seller owner minAmount sellerFeeBps optRoyaltyPct
      makerBroker takerBroker cosigner payMbf payTbf signers

  | .takeBidWns bidPk seller owner minAmount wnsSellerFeeBps
      makerBroker takerBroker cosigner payMbf payTbf signers =>
    let b := s.bids bidPk
    if !signers.contains seller then .error (.MissingRequiredSignature seller)
    else if !b.active then .error ERR_NOT_ACTIVE
    else
      -- `wns/take_bid.rs:188-192, 261-268`: seller pays enforced WNS royalty upfront via `approve()`
      let wnsCreatorFee := calcCreatorsFee wnsSellerFeeBps b.amount (some 100)
      if s.wallets seller < wnsCreatorFee then .error ERR_INSUFF_BAL
      else
        let sAfterApprove := s.subWallet seller wnsCreatorFee
        -- BUG (`wns/take_bid.rs:312-316`): passes `seller_fee_basis_points: 0` to `take_bid_shared`!
        execTakeBidShared sAfterApprove bidPk seller owner minAmount 0 none
          makerBroker takerBroker cosigner payMbf payTbf signers

  | .list listPk owner rentPayer assetId amount expireInSec currency cosigner privateTaker makerBroker signers =>
    let l := s.listings listPk
    if l.active then .error ERR_NOT_ACTIVE
    else if !signers.contains owner then .error (.MissingRequiredSignature owner)
    else if expireInSec > MAX_EXPIRY_SEC then .error ERR_EXPIRY_TOO_LARGE
    else
      .ok (s.setList listPk {
        active := true, owner := owner, rentPayer := rentPayer, assetId := assetId,
        amount := amount, currency := currency, expiry := s.clockTs + expireInSec,
        cosigner := cosigner, privateTaker := privateTaker, makerBroker := makerBroker,
        nftEscrowed := true })

  | .edit listPk owner amount expireInSec currency privateTaker makerBroker signers =>
    let l := s.listings listPk
    if !l.active then .error ERR_NOT_ACTIVE
    else if l.owner ≠ owner then .error ERR_BAD_OWNER
    else if !signers.contains owner then .error (.MissingRequiredSignature owner)
    else if expireInSec > MAX_EXPIRY_SEC then .error ERR_EXPIRY_TOO_LARGE
    else
      .ok (s.setList listPk { l with
        amount := amount, currency := currency, expiry := s.clockTs + expireInSec,
        privateTaker := privateTaker, makerBroker := makerBroker })

  | .delist listPk owner signers =>
    let l := s.listings listPk
    if !l.active then .error ERR_NOT_ACTIVE
    else if l.owner ≠ owner then .error ERR_BAD_OWNER
    else if !signers.contains owner then .error (.MissingRequiredSignature owner)
    else .ok (s.setList listPk { l with active := false, nftEscrowed := false })

  | .closeExpiredListing listPk owner =>
    let l := s.listings listPk
    if !l.active then .error ERR_NOT_ACTIVE
    else if l.owner ≠ owner then .error ERR_BAD_OWNER
    else if !(l.expiry < s.clockTs) then .error ERR_LIST_NOT_EXPIRED
    else .ok (s.setList listPk { l with active := false, nftEscrowed := false })

  | .buy listPk buyer payer owner maxAmount sellerFeeBps optRoyaltyPct
      makerBroker takerBroker cosigner signers =>
    let l := s.listings listPk
    if !l.active then .error ERR_NOT_ACTIVE
    else if l.owner ≠ owner then .error ERR_BAD_OWNER
    else if !signers.contains payer then .error (.MissingRequiredSignature payer)
    else if l.expiry < s.clockTs then .error ERR_LISTING_EXPIRED
    else if l.privateTaker.isSome && l.privateTaker ≠ some buyer then .error ERR_TAKER_NOT_ALLOW
    else if l.makerBroker ≠ makerBroker then .error ERR_BROKER_MISMATCH
    else if l.cosigner.isSome && (l.cosigner ≠ cosigner || !cosigner.all (fun c => signers.contains c)) then
      .error ERR_BAD_COSIGNER
    else
      let (tcompFee, makerBrokerFee, takerBrokerFee) := calcFees l.amount false
      let creatorFee := calcCreatorsFee sellerFeeBps l.amount optRoyaltyPct
      if l.amount + creatorFee > maxAmount then .error ERR_PRICE_MISMATCH
      else
        let totalCost := l.amount + tcompFee + makerBrokerFee + takerBrokerFee + creatorFee
        if s.wallets payer < totalCost then .error ERR_INSUFF_BAL
        else
          let s1 := s.subWallet payer totalCost
          let s4 := applyBrokerFees s1 tcompFee makerBrokerFee takerBrokerFee
            makerBroker takerBroker true true
          let s5 := s4.addWallet owner l.amount
          .ok (s5.setList listPk { l with active := false, nftEscrowed := false })

end Solana.Protocols.TensorMarketplace
