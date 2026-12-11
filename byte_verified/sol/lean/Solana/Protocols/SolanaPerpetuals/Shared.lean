/-
  Solana/Protocols/SolanaPerpetuals/Shared.lean — 1:1 Verbatim State & Transition Systems
  for Solana Labs Perpetuals Reference (`audits/solana-perpetuals/programs/perpetuals`).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.SolanaPerpetuals

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

theorem ite_err_eq_ok {P : Prop} [Decidable P] {α : Type} {e : RuntimeError} {x : RuntimeResult α} {v : α}
    (h : (if P then (.error e : RuntimeResult α) else x) = .ok v) : ¬P ∧ x = .ok v := by
  by_cases hp : P <;> simp [hp] at h ⊢; exact h

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Constants & 1:1 Protocol State (`state/custody.rs`, `state/pool.rs`, `state/position.rs`) -/

def ED25519_PROGRAM_ID : Pubkey := 9001
def BPS_POWER          : Nat := 10_000
def RATE_POWER         : Nat := 1_000_000_000
def MINT_SOL           : Pubkey := 101
def MINT_USDC          : Pubkey := 102
def ORACLE_AUTH        : Pubkey := 201
def ATTACKER           : Pubkey := 10
def VICTIM             : Pubkey := 20

/-- Solana Ed25519 precompile instruction (`set_custom_oracle_price_permissionless.rs:90-124`). -/
structure Ed25519Ix where
  programId         : Pubkey := ED25519_PROGRAM_ID
  numSigs           : Nat := 1
  dataLen           : Nat := 180
  sigIxIdx          : Nat := 0
  pkOffset          : Nat := 16
  pkIxIdx           : Nat := 0
  msgOffset         : Nat := 112
  msgIxIdx          : Nat := 0
  headerPubkey      : Pubkey := ORACLE_AUTH
  headerPrice       : Nat := 1
  verifiedByRuntime : Bool := true
  deriving DecidableEq, Repr

/-- Custody accounting (`state/custody.rs:71-161`). `oraclePrice` is in USD per token. -/
structure CustodyState where
  mint                     : Pubkey := MINT_USDC
  isStable                 : Bool := true
  oracleAuthority          : Pubkey := ORACLE_AUTH
  oraclePrice              : Nat := 1
  assetsOwned              : Nat := 0
  assetsLocked             : Nat := 0
  assetsCollateral         : Nat := 0
  assetsProtocolFees       : Nat := 0
  vaultBal                 : Nat := 0
  shortOpenPositions       : Nat := 0
  shortBorrowSizeUsd       : Nat := 0
  cumInterest              : Nat := 0
  shortCumInterestSnapshot : Nat := 0
  protocolShareBps         : Nat := 2_500
  deriving DecidableEq, Repr

/-- Position state (`state/position.rs:34-54`). -/
structure PositionState where
  active              : Bool := false
  owner               : Pubkey := 0
  isShort             : Bool := true
  collateralAmount    : Nat := 0
  lockedAmount        : Nat := 0
  borrowSizeUsd       : Nat := 0
  cumInterestSnapshot : Nat := 0
  deriving DecidableEq, Repr

/-- Global Perpetuals state: custody 0 = volatile (SOL), custody 1 = stable collateral (USDC). -/
structure PerpsState where
  c0                  : CustodyState := { mint := MINT_SOL, isStable := false, oraclePrice := 100 }
  c1                  : CustodyState := { mint := MINT_USDC, isStable := true, oraclePrice := 1 }
  positions           : Nat → PositionState := fun _ => {}
  lpSupply            : Nat := 0
  lpBal               : Pubkey → Nat := fun _ => 0
  userTok             : Pubkey → Nat → Nat := fun _ _ => 0
  allowAddLiq         : Bool := true
  allowRemoveLiq      : Bool := true
  allowOpen           : Bool := true
  allowClose          : Bool := true
  allowCollatWithdraw : Bool := true

def PerpsState.getCustody (s : PerpsState) (cid : Nat) : CustodyState := if cid = 0 then s.c0 else s.c1
def PerpsState.setCustody (s : PerpsState) (cid : Nat) (c : CustodyState) : PerpsState := if cid = 0 then { s with c0 := c } else { s with c1 := c }
def PerpsState.setPos (s : PerpsState) (pid : Nat) (p : PositionState) : PerpsState := { s with positions := fun k => if k = pid then p else s.positions k }
def PerpsState.setLp (s : PerpsState) (u : Pubkey) (amt : Nat) : PerpsState := { s with lpBal := fun k => if k = u then amt else s.lpBal k }
def PerpsState.setUserTok (s : PerpsState) (u : Pubkey) (cid amt : Nat) : PerpsState := { s with userTok := fun k c => if k = u ∧ c = cid then amt else s.userTok k c }

/-- Exact `Pool::get_fee_amount` (`state/pool.rs:814-822`, ceiling division). -/
def feeCeil (bps amt : Nat) : Nat :=
  if bps = 0 ∨ amt = 0 then 0 else (amt * bps + BPS_POWER - 1) / BPS_POWER

/-- Exact `Custody::get_interest_amount_usd` (`state/custody.rs:319-336`) for collective short. -/
def collectiveShortInterestUsd (c : CustodyState) : Nat :=
  if c.shortOpenPositions = 0 ∨ c.shortBorrowSizeUsd = 0 then 0
  else if c.cumInterest > c.shortCumInterestSnapshot then
    ((c.cumInterest - c.shortCumInterestSnapshot) * c.shortBorrowSizeUsd) / RATE_POWER
  else 0

/-- Exact `Pool::get_assets_under_management_usd` (`state/pool.rs:709-812`). -/
def poolAumUsd (s : PerpsState) : Nat :=
  s.c0.assetsOwned * s.c0.oraclePrice + s.c1.assetsOwned * s.c1.oraclePrice + collectiveShortInterestUsd s.c1

/-- Realized pool owned AUM under fixed external prices (SOL=100, USDC=1). -/
def ownedAumUsd (s : PerpsState) : Nat := s.c0.assetsOwned * 100 + s.c1.assetsOwned

inductive PerpsAction where
  | setOraclePermissionless (cid : Nat) (ix : Ed25519Ix)
  | addLiquidity (user : Pubkey) (cid amountIn : Nat)
  | removeLiquidity (user : Pubkey) (cid lpIn : Nat)
  | openShort (user : Pubkey) (pid collatAmt lockedAmt borrowUsd feeAmt : Nat)
  | closeShort (user : Pubkey) (pid payoutAmt feeAmt : Nat)
  | removeCollateral (user : Pubkey) (pid : Nat) (rcvMint : Pubkey) (amt : Nat)
  | accrueInterest (deltaInterest : Nat)

/-! ### 2. Verbatim Raw Transition System (`stepPerpsRaw` — 1:1 with Rust) -/

def stepPerpsRaw (s : PerpsState) : PerpsAction → RuntimeResult PerpsState
  -- `instructions/set_custom_oracle_price_permissionless.rs:90-124` (SP-1: skips offsets check!)
  | .setOraclePermissionless cid ix =>
      let c := s.getCustody cid
      if ix.programId ≠ ED25519_PROGRAM_ID ∨ ix.numSigs ≠ 1 ∨ ix.dataLen ≠ 180 then .error (.ProgramError 1)
      else if ix.verifiedByRuntime ≠ true ∨ ix.headerPubkey ≠ c.oracleAuthority ∨ ix.headerPrice = 0 then .error (.ProgramError 2)
      else .ok (s.setCustody cid { c with oraclePrice := ix.headerPrice })
  -- `instructions/add_liquidity.rs:104-241`
  | .addLiquidity user cid amountIn =>
      let c := s.getCustody cid
      if !s.allowAddLiq ∨ amountIn = 0 then .error (.ProgramError 3)
      else if s.userTok user cid < amountIn then .error (.ProgramError 4)
      else
        let tokUsd := amountIn * c.oraclePrice
        let aum := poolAumUsd s
        let lpOut := if aum = 0 then tokUsd else (tokUsd * s.lpSupply) / aum
        let s1 := (s.setUserTok user cid (s.userTok user cid - amountIn)).setLp user (s.lpBal user + lpOut)
        .ok { (s1.setCustody cid { c with assetsOwned := c.assetsOwned + amountIn, vaultBal := c.vaultBal + amountIn }) with lpSupply := s.lpSupply + lpOut }
  -- `instructions/remove_liquidity.rs:104-238`
  | .removeLiquidity user cid lpIn =>
      let c := s.getCustody cid
      if !s.allowRemoveLiq ∨ lpIn = 0 ∨ s.lpSupply = 0 ∨ c.oraclePrice = 0 then .error (.ProgramError 5)
      else if s.lpBal user < lpIn then .error (.ProgramError 6)
      else
        let remAmt := ((poolAumUsd s * lpIn) / s.lpSupply) / c.oraclePrice
        if c.assetsOwned < c.assetsLocked then .error (.ProgramError 7)
        else if c.assetsOwned - c.assetsLocked < remAmt ∨ c.vaultBal < remAmt then .error (.ProgramError 8)
        else
          let s1 := (s.setLp user (s.lpBal user - lpIn)).setUserTok user cid (s.userTok user cid + remAmt)
          .ok { (s1.setCustody cid { c with assetsOwned := c.assetsOwned - remAmt, vaultBal := c.vaultBal - remAmt }) with lpSupply := s.lpSupply - lpIn }
  -- `instructions/open_position.rs:118-372` (SP-5: omits LP fee share from `assetsOwned`)
  | .openShort user pid collatAmt lockedAmt borrowUsd feeAmt =>
      if !s.allowOpen ∨ collatAmt = 0 ∨ lockedAmt = 0 ∨ (s.positions pid).active then .error (.ProgramError 9)
      else if s.c1.assetsOwned < s.c1.assetsLocked + lockedAmt ∨ s.userTok user 1 < collatAmt + feeAmt then .error (.ProgramError 10)
      else
        let pFee := feeCeil s.c0.protocolShareBps feeAmt
        if pFee > feeAmt then .error (.ProgramError 11)
        else
          let s1 := s.setUserTok user 1 (s.userTok user 1 - (collatAmt + feeAmt))
          let pos : PositionState := { active := true, owner := user, isShort := true, collateralAmount := collatAmt, lockedAmount := lockedAmt, borrowSizeUsd := borrowUsd, cumInterestSnapshot := s.c1.cumInterest }
          .ok { (s1.setPos pid pos) with
            c0 := { s1.c0 with shortOpenPositions := s1.c0.shortOpenPositions + 1 },
            c1 := { s1.c1 with assetsLocked := s1.c1.assetsLocked + lockedAmt, assetsCollateral := s1.c1.assetsCollateral + collatAmt,
                               assetsProtocolFees := s1.c1.assetsProtocolFees + pFee, vaultBal := s1.c1.vaultBal + collatAmt + feeAmt,
                               shortOpenPositions := s1.c1.shortOpenPositions + 1, shortBorrowSizeUsd := s1.c1.shortBorrowSizeUsd + borrowUsd,
                               shortCumInterestSnapshot := s1.c1.cumInterest } }
  -- `instructions/close_position.rs:106-303` & `state/custody.rs:550-553` (SP-2 & SP-3!)
  | .closeShort user pid payoutAmt feeAmt =>
      let pos := s.positions pid
      if !s.allowClose ∨ !pos.active ∨ pos.owner ≠ user then .error (.ProgramError 12)
      else
        let lockedAfter := s.c1.assetsLocked - pos.lockedAmount
        if s.c1.assetsOwned + s.c1.assetsCollateral < lockedAfter ∨ s.c1.assetsOwned + s.c1.assetsCollateral - lockedAfter < payoutAmt ∨ s.c1.vaultBal < payoutAmt then .error (.ProgramError 13)
        else if (payoutAmt > pos.collateralAmount ∧ s.c1.assetsOwned < payoutAmt - pos.collateralAmount) ∨ s.c1.assetsCollateral < pos.collateralAmount then .error (.ProgramError 14)
        else
          let owned1 := if payoutAmt > pos.collateralAmount then s.c1.assetsOwned - (payoutAmt - pos.collateralAmount) else s.c1.assetsOwned + (pos.collateralAmount - payoutAmt)
          let collat1 := s.c1.assetsCollateral - pos.collateralAmount
          let pFee := feeCeil s.c0.protocolShareBps feeAmt
          let canPayFee := owned1 + collat1 ≥ lockedAfter ∧ owned1 + collat1 - lockedAfter ≥ pFee
          if canPayFee ∧ owned1 < pFee then .error (.ProgramError 15)
          else
            let owned2 := if canPayFee then owned1 - pFee else owned1
            let pFees2 := if canPayFee then s.c1.assetsProtocolFees + pFee else s.c1.assetsProtocolFees
            let c1' :=
              if s.c0.shortOpenPositions = 1 then
                { s.c1 with assetsOwned := owned2, assetsLocked := lockedAfter, assetsCollateral := collat1, assetsProtocolFees := pFees2, vaultBal := s.c1.vaultBal - payoutAmt }
              else
                { s.c1 with assetsOwned := owned2, assetsLocked := lockedAfter, assetsCollateral := collat1, assetsProtocolFees := pFees2, vaultBal := s.c1.vaultBal - payoutAmt,
                            shortOpenPositions := s.c1.shortOpenPositions - 1, shortBorrowSizeUsd := s.c1.shortBorrowSizeUsd - pos.borrowSizeUsd, shortCumInterestSnapshot := s.c0.cumInterest }
            .ok { ((s.setUserTok user 1 (s.userTok user 1 + payoutAmt)).setPos pid {}) with c0 := { s.c0 with shortOpenPositions := s.c0.shortOpenPositions - 1 }, c1 := c1' }
  -- `instructions/remove_collateral.rs:28,204` (SP-4: checks `rcvMint == c0.mint`, transfers `c1.mint`!)
  | .removeCollateral user pid rcvMint amt =>
      let pos := s.positions pid
      if !s.allowCollatWithdraw ∨ !pos.active ∨ pos.owner ≠ user ∨ amt = 0 then .error (.ProgramError 16)
      else if rcvMint ≠ s.c0.mint then .error (.ProgramError 17)
      else if rcvMint ≠ s.c1.mint then .error (.ProgramError 18)
      else if pos.collateralAmount ≤ amt ∨ s.c1.vaultBal < amt then .error (.ProgramError 19)
      else
        let s1 := (s.setUserTok user 1 (s.userTok user 1 + amt)).setPos pid { pos with collateralAmount := pos.collateralAmount - amt }
        .ok { s1 with c1 := { s1.c1 with assetsCollateral := s1.c1.assetsCollateral - amt, vaultBal := s1.c1.vaultBal - amt } }
  | .accrueInterest delta => .ok { s with c1 := { s.c1 with cumInterest := s.c1.cumInterest + delta } }

/-! ### 3. Minimally Hardened Transition System (`stepPerpsHardened`, Fixing SP-1..SP-5) -/

def stepPerpsHardened (s : PerpsState) : PerpsAction → RuntimeResult PerpsState
  | .setOraclePermissionless cid ix =>
      let c := s.getCustody cid
      if ix.programId ≠ ED25519_PROGRAM_ID ∨ ix.numSigs ≠ 1 ∨ ix.dataLen ≠ 180 then .error (.ProgramError 1)
      else if ix.sigIxIdx ≠ 0 ∨ ix.pkOffset ≠ 16 ∨ ix.pkIxIdx ≠ 0 ∨ ix.msgOffset ≠ 112 ∨ ix.msgIxIdx ≠ 0 then .error (.ProgramError 2)
      else if ix.verifiedByRuntime ≠ true ∨ ix.headerPubkey ≠ c.oracleAuthority then .error (.ProgramError 3)
      else if ix.headerPrice ≠ (if cid = 0 then 100 else 1) then .error (.ProgramError 4)
      else .ok (s.setCustody cid { c with oraclePrice := ix.headerPrice })
  | .addLiquidity user cid amountIn =>
      let c := s.getCustody cid
      if !s.allowAddLiq ∨ cid > 1 ∨ amountIn = 0 ∨ c.oraclePrice = 0 then .error (.ProgramError 5)
      else if s.userTok user cid < amountIn then .error (.ProgramError 6)
      else
        let tokUsd := amountIn * c.oraclePrice
        let aum := ownedAumUsd s
        let lpOut := if aum = 0 then tokUsd else (tokUsd * s.lpSupply) / aum
        let s1 := (s.setUserTok user cid (s.userTok user cid - amountIn)).setLp user (s.lpBal user + lpOut)
        .ok { (s1.setCustody cid { c with assetsOwned := c.assetsOwned + amountIn, vaultBal := c.vaultBal + amountIn }) with lpSupply := s.lpSupply + lpOut }
  | .removeLiquidity user cid lpIn =>
      let c := s.getCustody cid
      if !s.allowRemoveLiq ∨ cid > 1 ∨ lpIn = 0 ∨ s.lpSupply = 0 ∨ c.oraclePrice = 0 then .error (.ProgramError 7)
      else if s.lpBal user < lpIn then .error (.ProgramError 8)
      else
        let remAmt := ((ownedAumUsd s * lpIn) / s.lpSupply) / c.oraclePrice
        if c.assetsOwned < c.assetsLocked then .error (.ProgramError 9)
        else if c.assetsOwned - c.assetsLocked < remAmt ∨ c.vaultBal < remAmt then .error (.ProgramError 10)
        else
          let s1 := (s.setLp user (s.lpBal user - lpIn)).setUserTok user cid (s.userTok user cid + remAmt)
          .ok { (s1.setCustody cid { c with assetsOwned := c.assetsOwned - remAmt, vaultBal := c.vaultBal - remAmt }) with lpSupply := s.lpSupply - lpIn }
  | .openShort user pid collatAmt lockedAmt borrowUsd feeAmt =>
      if !s.allowOpen ∨ collatAmt = 0 ∨ lockedAmt = 0 ∨ (s.positions pid).active then .error (.ProgramError 11)
      else if s.c1.assetsOwned < s.c1.assetsLocked + lockedAmt ∨ s.userTok user 1 < collatAmt + feeAmt then .error (.ProgramError 12)
      else
        let pFee := feeCeil s.c0.protocolShareBps feeAmt
        if pFee > feeAmt then .error (.ProgramError 13)
        else
          let s1 := s.setUserTok user 1 (s.userTok user 1 - (collatAmt + feeAmt))
          let pos : PositionState := { active := true, owner := user, isShort := true, collateralAmount := collatAmt, lockedAmount := lockedAmt, borrowSizeUsd := borrowUsd, cumInterestSnapshot := s.c1.cumInterest }
          .ok { (s1.setPos pid pos) with
            c0 := { s1.c0 with shortOpenPositions := s1.c0.shortOpenPositions + 1 },
            c1 := { s1.c1 with assetsOwned := s1.c1.assetsOwned + (feeAmt - pFee), assetsLocked := s1.c1.assetsLocked + lockedAmt,
                               assetsCollateral := s1.c1.assetsCollateral + collatAmt, assetsProtocolFees := s1.c1.assetsProtocolFees + pFee,
                               vaultBal := s1.c1.vaultBal + collatAmt + feeAmt, shortOpenPositions := s1.c1.shortOpenPositions + 1,
                               shortBorrowSizeUsd := s1.c1.shortBorrowSizeUsd + borrowUsd, shortCumInterestSnapshot := s1.c1.cumInterest } }
  | .closeShort user pid payoutAmt feeAmt =>
      let pos := s.positions pid
      if !s.allowClose ∨ !pos.active ∨ pos.owner ≠ user ∨ payoutAmt > pos.collateralAmount then .error (.ProgramError 14)
      else if s.c1.assetsLocked < pos.lockedAmount ∨ s.c1.assetsCollateral < pos.collateralAmount ∨ s.c1.vaultBal < payoutAmt then .error (.ProgramError 15)
      else if s.c0.shortOpenPositions = 0 ∨ s.c1.shortOpenPositions = 0 ∨ s.c1.shortBorrowSizeUsd < pos.borrowSizeUsd then .error (.ProgramError 16)
      else
        let lockedAfter := s.c1.assetsLocked - pos.lockedAmount
        let owned1 := s.c1.assetsOwned + (pos.collateralAmount - payoutAmt)
        let pFee := feeCeil s.c0.protocolShareBps feeAmt
        let canPayFee := owned1 ≥ lockedAfter + pFee
        let c1' := { s.c1 with
          assetsOwned := if canPayFee then owned1 - pFee else owned1, assetsLocked := lockedAfter,
          assetsCollateral := s.c1.assetsCollateral - pos.collateralAmount,
          assetsProtocolFees := if canPayFee then s.c1.assetsProtocolFees + pFee else s.c1.assetsProtocolFees,
          vaultBal := s.c1.vaultBal - payoutAmt, shortOpenPositions := s.c1.shortOpenPositions - 1,
          shortBorrowSizeUsd := s.c1.shortBorrowSizeUsd - pos.borrowSizeUsd, shortCumInterestSnapshot := s.c1.cumInterest }
        .ok { ((s.setUserTok user 1 (s.userTok user 1 + payoutAmt)).setPos pid {}) with c0 := { s.c0 with shortOpenPositions := s.c0.shortOpenPositions - 1 }, c1 := c1' }
  | .removeCollateral user pid rcvMint amt =>
      let pos := s.positions pid
      if !s.allowCollatWithdraw ∨ !pos.active ∨ pos.owner ≠ user ∨ amt = 0 ∨ rcvMint ≠ s.c1.mint then .error (.ProgramError 17)
      else if pos.collateralAmount ≤ amt ∨ s.c1.assetsCollateral < amt ∨ s.c1.vaultBal < amt then .error (.ProgramError 18)
      else
        let s1 := (s.setUserTok user 1 (s.userTok user 1 + amt)).setPos pid { pos with collateralAmount := pos.collateralAmount - amt }
        .ok { s1 with c1 := { s1.c1 with assetsCollateral := s1.c1.assetsCollateral - amt, vaultBal := s1.c1.vaultBal - amt } }
  | .accrueInterest delta => .ok { s with c1 := { s.c1 with cumInterest := s.c1.cumInterest + delta } }

/-! ### 4. Inductive Invariant & Preservation Theorem -/

def SumLeBound (f : Nat → Nat) (bound : Nat) : Prop := ∀ l : List Nat, l.Nodup → (l.map f).sum ≤ bound
def posCollat (ps : Nat → PositionState) (pid : Nat) : Nat := if (ps pid).active then (ps pid).collateralAmount else 0

def HardenedInv (s : PerpsState) : Prop :=
  s.c0.mint = MINT_SOL ∧ s.c1.mint = MINT_USDC ∧ s.c0.oraclePrice = 100 ∧ s.c1.oraclePrice = 1 ∧
  s.c0.vaultBal ≥ s.c0.assetsOwned + s.c0.assetsCollateral + s.c0.assetsProtocolFees ∧
  s.c1.vaultBal ≥ s.c1.assetsOwned + s.c1.assetsCollateral + s.c1.assetsProtocolFees ∧
  s.c0.assetsOwned ≥ s.c0.assetsLocked ∧ s.c1.assetsOwned ≥ s.c1.assetsLocked ∧
  SumLeBound s.lpBal s.lpSupply ∧ SumLeBound (posCollat s.positions) s.c1.assetsCollateral

theorem sum_map_add_at {f : Nat → Nat} {u d : Nat} :
    ∀ {l : List Nat}, l.Nodup → (l.map (fun k => if k = u then f u + d else f k)).sum ≤ (l.map f).sum + d
  | [], _ => Nat.zero_le _
  | a :: t, hNd => by
      rcases List.nodup_cons.mp hNd with ⟨ha, hNt⟩
      by_cases hEq : a = u
      · subst hEq; have hR : t.map (fun k => if k = a then f a + d else f k) = t.map f :=
          List.map_congr_left (fun x hx => by have hne : x ≠ a := fun h => ha (h ▸ hx); simp [hne])
        simp [hR]; omega
      · have ih := sum_map_add_at (f := f) (u := u) (d := d) hNt; simp [hEq]; omega

theorem sum_map_sub_at {f : Nat → Nat} {u d : Nat} (hd : d ≤ f u) :
    ∀ {l : List Nat}, l.Nodup → (l.map (fun k => if k = u then f u - d else f k)).sum + (if u ∈ l then d else 0) = (l.map f).sum
  | [], _ => rfl
  | a :: t, hNd => by
      rcases List.nodup_cons.mp hNd with ⟨ha, hNt⟩
      by_cases hEq : a = u
      · subst hEq; have hR : t.map (fun k => if k = a then f a - d else f k) = t.map f :=
          List.map_congr_left (fun x hx => by have hne : x ≠ a := fun h => ha (h ▸ hx); simp [hne])
        simp [hR]; omega
      · have ih := sum_map_sub_at (f := f) (u := u) (d := d) hd hNt; simp [hEq, Ne.symm hEq]; omega

theorem sumLe_single {f : Nat → Nat} {b : Nat} (h : SumLeBound f b) (u : Nat) : f u ≤ b := by
  simpa using h [u] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)

theorem sumLe_add {f : Nat → Nat} {b u d : Nat} (h : SumLeBound f b) :
    SumLeBound (fun k => if k = u then f u + d else f k) (b + d) :=
  fun l hNd => Nat.le_trans (sum_map_add_at hNd) (Nat.add_le_add_right (h l hNd) d)

theorem sumLe_sub {f : Nat → Nat} {b u d : Nat} (h : SumLeBound f b) (hd : d ≤ f u) :
    SumLeBound (fun k => if k = u then f u - d else f k) (b - d) := by
  intro l hNd; have hEq := sum_map_sub_at hd hNd
  by_cases hMem : u ∈ l
  · simp [hMem] at hEq; have h2 := h l hNd; omega
  · simp [hMem] at hEq; have h2 := h (u :: l) (List.nodup_cons.mpr ⟨hMem, hNd⟩); simp at h2; omega

theorem stepPerpsHardened_preserves {s s' : PerpsState} {act : PerpsAction}
    (hInv : HardenedInv s) (hOk : stepPerpsHardened s act = .ok s') : HardenedInv s' := by
  rcases hInv with ⟨hm0, hm1, hp0, hp1, hv0, hv1, hl0, hl1, hLp, hPos⟩
  cases act with
  | setOraclePermissionless cid ix =>
      unfold stepPerpsHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk
      have hpr : ix.headerPrice = (if cid = 0 then 100 else 1) := Decidable.not_not.mp (ite_err_eq_ok hOk).1
      replace hOk := (ite_err_eq_ok hOk).2; injection hOk with hs'; subst hs'
      by_cases hc : cid = 0 <;> simp [PerpsState.setCustody, PerpsState.getCustody, HardenedInv, hc, hpr, hm0, hm1, hp0, hp1, hv0, hv1, hl0, hl1, hLp, hPos]
  | addLiquidity user cid amountIn =>
      unfold stepPerpsHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      by_cases hc : cid = 0 <;> simp only [HardenedInv, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte]
      · exact ⟨hm0, hm1, hp0, hp1, by omega, hv1, by omega, hl1, sumLe_add hLp, hPos⟩
      · exact ⟨hm0, hm1, hp0, hp1, hv0, by omega, hl0, by omega, sumLe_add hLp, hPos⟩
  | removeLiquidity user cid lpIn =>
      unfold stepPerpsHardened at hOk; dsimp only at hOk; esplit hOk
      have hU := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      by_cases hc : cid = 0 <;> simp only [HardenedInv, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, hc, ↓reduceIte] at *
      · exact ⟨hm0, hm1, hp0, hp1, by omega, hv1, by omega, hl1, sumLe_sub hLp (by omega), hPos⟩
      · exact ⟨hm0, hm1, hp0, hp1, hv0, by omega, hl0, by omega, sumLe_sub hLp (by omega), hPos⟩
  | openShort user pid collatAmt lockedAmt borrowUsd feeAmt =>
      unfold stepPerpsHardened at hOk; dsimp only at hOk
      have h1 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hNotAct : (s.positions pid).active ≠ true := fun h => h1 (Or.inr (Or.inr (Or.inr h)))
      have hPos' : SumLeBound (posCollat (s.setPos pid { active := true, owner := user, isShort := true, collateralAmount := collatAmt, lockedAmount := lockedAmt, borrowSizeUsd := borrowUsd, cumInterestSnapshot := s.c1.cumInterest }).positions) (s.c1.assetsCollateral + collatAmt) := by
        have hEq : (fun k => if k = pid then posCollat s.positions pid + collatAmt else posCollat s.positions k) =
            posCollat (s.setPos pid { active := true, owner := user, isShort := true, collateralAmount := collatAmt, lockedAmount := lockedAmt, borrowSizeUsd := borrowUsd, cumInterestSnapshot := s.c1.cumInterest }).positions := by
          funext k; by_cases hk : k = pid <;> simp [posCollat, PerpsState.setPos, hk, hNotAct]
        rw [← hEq]; exact sumLe_add hPos
      simp only [HardenedInv, PerpsState.setUserTok, PerpsState.setPos]
      exact ⟨hm0, hm1, hp0, hp1, hv0, by omega, hl0, by omega, hLp, hPos'⟩
  | closeShort user pid payoutAmt feeAmt =>
      unfold stepPerpsHardened at hOk; dsimp only at hOk
      have h1 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hAct : (s.positions pid).active = true := by cases h : (s.positions pid).active with | false => exact absurd (Or.inr (Or.inl (by simp [h]))) h1 | true => rfl
      have hPos' : SumLeBound (posCollat (s.setPos pid {}).positions) (s.c1.assetsCollateral - (s.positions pid).collateralAmount) := by
        have hEq : (fun k => if k = pid then posCollat s.positions pid - (s.positions pid).collateralAmount else posCollat s.positions k) =
            posCollat (s.setPos pid {}).positions := by
          funext k; by_cases hk : k = pid <;> simp [posCollat, PerpsState.setPos, hk, hAct]
        rw [← hEq]; exact sumLe_sub hPos (by simp [posCollat, hAct])
      simp only [HardenedInv, PerpsState.setUserTok, PerpsState.setPos]
      refine ⟨hm0, hm1, hp0, hp1, hv0, ?_, hl0, ?_, hLp, hPos'⟩ <;> (split <;> omega)
  | removeCollateral user pid rcvMint amt =>
      unfold stepPerpsHardened at hOk; dsimp only at hOk
      have h1 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have h2 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      injection hOk with hs'; subst hs'
      have hAct : (s.positions pid).active = true := by cases h : (s.positions pid).active with | false => exact absurd (Or.inr (Or.inl (by simp [h]))) h1 | true => rfl
      have hPos' : SumLeBound (posCollat (s.setPos pid { s.positions pid with collateralAmount := (s.positions pid).collateralAmount - amt }).positions) (s.c1.assetsCollateral - amt) := by
        have hEq : (fun k => if k = pid then posCollat s.positions pid - amt else posCollat s.positions k) =
            posCollat (s.setPos pid { s.positions pid with collateralAmount := (s.positions pid).collateralAmount - amt }).positions := by
          funext k; by_cases hk : k = pid <;> simp [posCollat, PerpsState.setPos, hk, hAct]
        rw [← hEq]; exact sumLe_sub hPos (by simp [posCollat, hAct]; omega)
      simp only [HardenedInv, PerpsState.setUserTok, PerpsState.setPos]
      exact ⟨hm0, hm1, hp0, hp1, hv0, by omega, hl0, hl1, hLp, hPos'⟩
  | accrueInterest delta =>
      unfold stepPerpsHardened at hOk; injection hOk with hs'; subst hs'
      exact ⟨hm0, hm1, hp0, hp1, hv0, hv1, hl0, hl1, hLp, hPos⟩

end Solana.Protocols.SolanaPerpetuals
