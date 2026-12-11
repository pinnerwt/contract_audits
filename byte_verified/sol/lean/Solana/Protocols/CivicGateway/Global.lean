/-
  Solana/Protocols/CivicGateway/Global.lean — 1:1 Verbatim Formal Model, Counterexamples &
  First-Principles Proofs for Civic / Identity.com On-Chain Gateway (v1 & v2).
  Audited: `solana/program/src/*.rs` (v1), `solana/program_v2/programs/gateway_v2/src/**/*.rs` (v2).
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.CivicGateway
open Solana.Runtime Solana.Ecosystem.FirstPrinciples

theorem ite_err_eq_ok {c : Prop} [Decidable c] {e : RuntimeError} {x : RuntimeResult α} {v : α}
    (h : (if c then .error e else x) = .ok v) : ¬c ∧ x = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. Constants, Errors & On-Chain State -/
def GATEWAY_V1_PROGRAM_ID : Pubkey := 201 -- `gatem74V238djXdzWnJf94Wo1DcnuGkfijbf3AuBhfs`
def GATEWAY_V2_PROGRAM_ID : Pubkey := 202 -- `gate2TBGydKNyMNUqz64s8bz4uaWS9PNreMbmAjb1Ft`
def MAX_NETWORK_FEE       : Nat := 10000  -- `v2/constants.rs:3`
def RENT_MIN_LAMPS        : Nat := 890880
abbrev gwErr (code : Nat) : RuntimeError := .ProgramError code
inductive TokenState where | active | frozen | revoked deriving DecidableEq, Repr
inductive GatekeeperState where | active | frozen | halted deriving DecidableEq, Repr
def isValidStateChange : TokenState → TokenState → Bool
  | .frozen, .active | .active, .frozen | .active, .revoked | .frozen, .revoked => true | _, _ => false
def canSetPassState : GatekeeperState → TokenState → Bool
  | .active, _ | .frozen, .frozen | .frozen, .revoked => true | _, _ => false
def isV1Expired (clockTime : Int) (et : Option Int) (tol : Nat) : Bool :=
  match et with | some t => decide ((clockTime - Int.ofNat tol) > t) | none => false
def calcFeeSplit (fee bps : Nat) : Nat × Nat :=
  let netFee := (fee * min MAX_NETWORK_FEE bps) / MAX_NETWORK_FEE; (netFee, fee - netFee)

structure V1Gatekeeper where
  owner : Pubkey := SYSTEM_PROGRAM_ID
  lamports : Nat := 0
  authority : Pubkey := 0
  network : Pubkey := 0
  deriving DecidableEq, Repr
structure V1Token where
  owner : Pubkey := SYSTEM_PROGRAM_ID
  lamports : Nat := 0
  ownerWallet : Pubkey := 0
  network : Pubkey := 0
  issuingGatekeeper : Pubkey := 0
  state : TokenState := .active
  expireTime : Option Int := none
  deriving DecidableEq, Repr
structure V2Network where
  initialized : Bool := false
  authority : Pubkey := 0
  passExpireTime : Int := 0
  feeBps : Nat := 0
  vaultPk : Pubkey := 0
  deriving DecidableEq, Repr
structure V2Gatekeeper where
  initialized : Bool := false
  subject : Pubkey := 0
  network : Pubkey := 0
  state : GatekeeperState := .active
  feeAmount : Nat := 0
  vaultPk : Pubkey := 0
  deriving DecidableEq, Repr
structure V2Pass where
  initialized : Bool := false
  subject : Pubkey := 0
  network : Pubkey := 0
  gatekeeper : Pubkey := 0
  issueTime : Int := 0
  state : TokenState := .active
  deriving DecidableEq, Repr
structure GatewayWorld where
  clockTime : Int
  v1Gatekeepers : Pubkey → V1Gatekeeper
  v1Tokens : Pubkey → V1Token
  v2Networks : Pubkey → V2Network
  v2Gatekeepers : Pubkey → V2Gatekeeper
  v2Passes : Pubkey → V2Pass
  tokenBal : Pubkey → Nat
  tokenOwner : Pubkey → Pubkey
  tokenIs2022 : Pubkey → Bool
  isVaultAta : Pubkey → Bool
  vaultLiab : Pubkey → Nat
  solBal : Pubkey → Nat

@[inline] def GatewayWorld.setV1Gk (s : GatewayWorld) (k : Pubkey) (v : V1Gatekeeper) : GatewayWorld := { s with v1Gatekeepers := fun x => if x = k then v else s.v1Gatekeepers x }
@[inline] def GatewayWorld.setV1Tok (s : GatewayWorld) (k : Pubkey) (v : V1Token) : GatewayWorld := { s with v1Tokens := fun x => if x = k then v else s.v1Tokens x }
@[inline] def GatewayWorld.setV2Net (s : GatewayWorld) (k : Pubkey) (v : V2Network) : GatewayWorld := { s with v2Networks := fun x => if x = k then v else s.v2Networks x }
@[inline] def GatewayWorld.setV2Gk (s : GatewayWorld) (k : Pubkey) (v : V2Gatekeeper) : GatewayWorld := { s with v2Gatekeepers := fun x => if x = k then v else s.v2Gatekeepers x }
@[inline] def GatewayWorld.setV2Pass (s : GatewayWorld) (k : Pubkey) (v : V2Pass) : GatewayWorld := { s with v2Passes := fun x => if x = k then v else s.v2Passes x }
@[inline] def GatewayWorld.setTokBal (s : GatewayWorld) (k : Pubkey) (b : Nat) : GatewayWorld := { s with tokenBal := fun x => if x = k then b else s.tokenBal x }
@[inline] def GatewayWorld.setLiab (s : GatewayWorld) (k : Pubkey) (b : Nat) : GatewayWorld := { s with vaultLiab := fun x => if x = k then b else s.vaultLiab x }
@[inline] def GatewayWorld.setSol (s : GatewayWorld) (k : Pubkey) (b : Nat) : GatewayWorld := { s with solBal := fun x => if x = k then b else s.solBal x }

/-- Shared V2 fee split transfer (`v2/util.rs:61-92`, `issue_pass.rs:31-52`, `verify_pass.rs:27-48`). -/
def applyFeeTransfer (s : GatewayWorld) (funder funderAta netVault gkVault : Pubkey)
    (feeAmt feeBps : Nat) : RuntimeResult GatewayWorld :=
  if s.tokenOwner funderAta ≠ funder ∨ s.isVaultAta funderAta then .error (gwErr 1)
  else if funderAta = netVault ∨ funderAta = gkVault ∨ netVault = gkVault then .error (gwErr 16)
  else if s.tokenBal funderAta < feeAmt then .error (gwErr 14)
  else
    let (netFee, gkFee) := calcFeeSplit feeAmt feeBps
    let s1 := s.setTokBal funderAta (s.tokenBal funderAta - feeAmt)
    let s2 := s1.setTokBal netVault (s1.tokenBal netVault + netFee)
    let s3 := s2.setTokBal gkVault (s2.tokenBal gkVault + gkFee)
    .ok ((s3.setLiab netVault (s3.vaultLiab netVault + netFee)).setLiab gkVault (s3.vaultLiab gkVault + gkFee))

/-! ### 2. 1:1 Verbatim Transition System (`v1/processor.rs`, `v2/instructions/*.rs`) -/
inductive GatewayAction where
  | v1AddGatekeeper      (funder gkPk gkAuth netPk : Pubkey) (signers : List Pubkey)
  | v1RemoveGatekeeper   (fundsTo gkPk gkAuth netPk : Pubkey) (signers : List Pubkey)
  | v1ReviveGkLamports   (funder gkPk : Pubkey) (amount : Nat) (signers : List Pubkey)
  | v1Issue              (funder tokPk wallet gkPk gkAuth netPk : Pubkey) (exp : Option Int) (signers : List Pubkey)
  | v1SetState           (tokPk gkAuth gkPk : Pubkey) (newState : TokenState) (signers : List Pubkey)
  | v1BurnToken          (tokPk gkAuth gkPk recipient : Pubkey) (signers : List Pubkey)
  | v1VerifyToken        (tokPk expectedOwner expectedNet : Pubkey) (checkExp : Bool) (tol : Nat)
  | v2CreateNetwork      (netPk auth vaultPk : Pubkey) (expireTime : Int) (feeBps : Nat) (signers : List Pubkey)
  | v2CreateGatekeeper   (gkPk netPk auth subject vaultPk : Pubkey) (feeAmt : Nat) (signers : List Pubkey)
  | v2SetGatekeeperState (gkPk netPk auth : Pubkey) (newState : GatekeeperState) (signers : List Pubkey)
  | v2IssuePass          (passPk netPk gkPk auth funder funderAta subject : Pubkey) (signers : List Pubkey)
  | v2PassSetState       (passPk gkPk auth : Pubkey) (newState : TokenState) (signers : List Pubkey)
  | v2ExpirePass         (passPk netPk gkPk auth : Pubkey) (signers : List Pubkey)
  | v2VerifyPass         (passPk netPk gkPk auth funder funderAta : Pubkey) (signers : List Pubkey)
  | v2GatekeeperWithdraw (gkPk auth gkAta recvAta : Pubkey) (amount : Nat) (signers : List Pubkey)
  deriving DecidableEq, Repr

/-- Exact 1:1 verbatim translation preserving all real Rust bugs without artificial guards:
    1. `v1RemoveGatekeeper` (`v1/processor.rs:322-326`): zeroes lamports, omits `assign(System)`.
    2. `v2SetGatekeeperState` (`set_gatekeeper_state.rs:21-32`): omits `gk.network == netPk`!
    3. `v2VerifyPass` (`verify_pass.rs:50-92`, `pass.rs:70-85`): ignores `clockTime`/`passExpireTime` & `pass.subject == auth`!
    4. `v2GatekeeperWithdraw` (`gatekeeper_withdraw.rs:45`): invokes SPL Token v1 only! -/
def stepGateway (s : GatewayWorld) (act : GatewayAction) : RuntimeResult GatewayWorld :=
  match act with
  | .v1AddGatekeeper funder gkPk gkAuth netPk signers =>
      let gk := s.v1Gatekeepers gkPk
      if !(funder ∈ signers) ∨ !(netPk ∈ signers) then .error (.MissingRequiredSignature funder)
      else if gk.lamports > 0 ∨ gk.owner ≠ SYSTEM_PROGRAM_ID ∨ s.solBal funder < RENT_MIN_LAMPS then .error (gwErr 15)
      else .ok ((s.setSol funder (s.solBal funder - RENT_MIN_LAMPS)).setV1Gk gkPk { owner := GATEWAY_V1_PROGRAM_ID, lamports := RENT_MIN_LAMPS, authority := gkAuth, network := netPk })
  | .v1RemoveGatekeeper fundsTo gkPk gkAuth netPk signers =>
      let gk := s.v1Gatekeepers gkPk
      if !(netPk ∈ signers) then .error (.MissingRequiredSignature netPk)
      else if gk.authority ≠ gkAuth ∨ gk.network ≠ netPk ∨ gk.owner ≠ GATEWAY_V1_PROGRAM_ID then .error (gwErr 16)
      else .ok ((s.setSol fundsTo (s.solBal fundsTo + gk.lamports)).setV1Gk gkPk { gk with lamports := 0 })
  | .v1ReviveGkLamports funder gkPk amount signers =>
      let gk := s.v1Gatekeepers gkPk
      if !(funder ∈ signers) then .error (.MissingRequiredSignature funder)
      else if s.solBal funder < amount then .error (gwErr 14)
      else .ok ((s.setSol funder (s.solBal funder - amount)).setV1Gk gkPk { gk with lamports := gk.lamports + amount })
  | .v1Issue funder tokPk wallet gkPk gkAuth netPk exp signers =>
      let gk := s.v1Gatekeepers gkPk; let tok := s.v1Tokens tokPk
      if !(gkAuth ∈ signers) ∨ !(funder ∈ signers) then .error (.MissingRequiredSignature gkAuth)
      else if gk.owner ≠ GATEWAY_V1_PROGRAM_ID ∨ gk.authority ≠ gkAuth ∨ gk.network ≠ netPk ∨ tok.owner ≠ SYSTEM_PROGRAM_ID ∨ s.solBal funder < RENT_MIN_LAMPS then .error (gwErr 0)
      else .ok ((s.setSol funder (s.solBal funder - RENT_MIN_LAMPS)).setV1Tok tokPk { owner := GATEWAY_V1_PROGRAM_ID, lamports := RENT_MIN_LAMPS, ownerWallet := wallet, network := netPk, issuingGatekeeper := gkAuth, state := .active, expireTime := exp })
  | .v1SetState tokPk gkAuth gkPk newState signers =>
      let tok := s.v1Tokens tokPk; let gk := s.v1Gatekeepers gkPk
      if !(gkAuth ∈ signers) then .error (.MissingRequiredSignature gkAuth)
      else if tok.owner ≠ GATEWAY_V1_PROGRAM_ID ∨ gk.owner ≠ GATEWAY_V1_PROGRAM_ID ∨ gk.authority ≠ gkAuth ∨ gk.network ≠ tok.network ∨ !isValidStateChange tok.state newState ∨ ((newState = .frozen ∨ newState = .active) ∧ tok.issuingGatekeeper ≠ gkAuth) then .error (gwErr 5)
      else .ok (s.setV1Tok tokPk { tok with state := newState })
  | .v1BurnToken tokPk gkAuth gkPk recipient signers =>
      let tok := s.v1Tokens tokPk; let gk := s.v1Gatekeepers gkPk
      if !(gkAuth ∈ signers) then .error (.MissingRequiredSignature gkAuth)
      else if tok.owner ≠ GATEWAY_V1_PROGRAM_ID ∨ gk.owner ≠ GATEWAY_V1_PROGRAM_ID ∨ gk.authority ≠ gkAuth ∨ gk.network ≠ tok.network then .error (gwErr 0)
      else .ok ((s.setSol recipient (s.solBal recipient + tok.lamports)).setV1Tok tokPk { owner := SYSTEM_PROGRAM_ID, lamports := 0 })
  | .v1VerifyToken tokPk expectedOwner expectedNet checkExp tol =>
      let tok := s.v1Tokens tokPk
      if tok.owner ≠ GATEWAY_V1_PROGRAM_ID then .error (gwErr 6)
      else if tok.ownerWallet ≠ expectedOwner then .error (gwErr 1)
      else if tok.network ≠ expectedNet then .error (gwErr 0)
      else if tok.state ≠ .active then .error (gwErr 3)
      else if checkExp && isV1Expired s.clockTime tok.expireTime tol then .error (gwErr 7)
      else .ok s
  | .v2CreateNetwork netPk auth vaultPk expireTime feeBps signers =>
      let net := s.v2Networks netPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if net.initialized ∨ feeBps > MAX_NETWORK_FEE then .error (gwErr 13)
      else if s.tokenOwner vaultPk ≠ netPk ∨ !s.isVaultAta vaultPk then .error (gwErr 1)
      else .ok (s.setV2Net netPk { initialized := true, authority := auth, passExpireTime := expireTime, feeBps := feeBps, vaultPk := vaultPk })
  | .v2CreateGatekeeper gkPk netPk auth subject vaultPk feeAmt signers =>
      let net := s.v2Networks netPk; let gk := s.v2Gatekeepers gkPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !net.initialized ∨ net.authority ≠ auth ∨ gk.initialized then .error (gwErr 12)
      else if s.tokenOwner vaultPk ≠ gkPk ∨ !s.isVaultAta vaultPk then .error (gwErr 1)
      else .ok (s.setV2Gk gkPk { initialized := true, subject := subject, network := netPk, state := .active, feeAmount := feeAmt, vaultPk := vaultPk })
  | .v2SetGatekeeperState gkPk netPk auth newState signers =>
      let gk := s.v2Gatekeepers gkPk; let net := s.v2Networks netPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !gk.initialized ∨ !net.initialized ∨ auth ≠ netPk ∨ net.authority ≠ auth then .error (gwErr 12)
      else .ok (s.setV2Gk gkPk { gk with state := newState }) -- BUG (`set_gatekeeper_state.rs:21-32`): no `gk.network == netPk`!
  | .v2IssuePass passPk netPk gkPk auth funder funderAta subject signers =>
      let net := s.v2Networks netPk; let gk := s.v2Gatekeepers gkPk; let p := s.v2Passes passPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !(funder ∈ signers) then .error (.MissingRequiredSignature funder)
      else if !net.initialized ∨ !gk.initialized ∨ p.initialized then .error (gwErr 16)
      else if gk.network ≠ netPk ∨ gk.subject ≠ auth then .error (gwErr 12)
      else if gk.state ≠ .active then .error (gwErr 10)
      else match applyFeeTransfer s funder funderAta net.vaultPk gk.vaultPk gk.feeAmount net.feeBps with
        | .error e => .error e
        | .ok sFee => .ok (sFee.setV2Pass passPk { initialized := true, subject := subject, network := netPk, gatekeeper := gkPk, issueTime := s.clockTime, state := .active })
  | .v2PassSetState passPk gkPk auth newState signers =>
      let p := s.v2Passes passPk; let gk := s.v2Gatekeepers gkPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !p.initialized ∨ !gk.initialized ∨ p.gatekeeper ≠ gkPk ∨ gk.subject ≠ auth ∨ !isValidStateChange p.state newState ∨ !canSetPassState gk.state newState then .error (gwErr 10)
      else .ok (s.setV2Pass passPk { p with state := newState })
  | .v2ExpirePass passPk netPk gkPk auth signers =>
      let p := s.v2Passes passPk; let gk := s.v2Gatekeepers gkPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !p.initialized ∨ !gk.initialized ∨ gk.network ≠ netPk ∨ p.network ≠ netPk ∨ p.gatekeeper ≠ gkPk ∨ gk.subject ≠ auth ∨ gk.state = .halted ∨ p.state ≠ .active ∨ p.issueTime < 0 then .error (gwErr 11)
      else .ok (s.setV2Pass passPk { p with issueTime := -1 })
  | .v2VerifyPass passPk netPk gkPk auth funder funderAta signers =>
      let p := s.v2Passes passPk; let net := s.v2Networks netPk; let gk := s.v2Gatekeepers gkPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !(funder ∈ signers) then .error (.MissingRequiredSignature funder)
      else if !p.initialized ∨ !net.initialized ∨ !gk.initialized then .error (gwErr 16)
      else if gk.network ≠ netPk ∨ p.network ≠ netPk ∨ p.gatekeeper ≠ gkPk then .error (gwErr 16)
      else if gk.state = .halted then .error (gwErr 10)
      else if p.state ≠ .active ∨ p.issueTime < 0 then .error (gwErr 11) -- BUGS (`verify_pass.rs:53-92`, `pass.rs:70-85`)
      else applyFeeTransfer s funder funderAta net.vaultPk gk.vaultPk gk.feeAmount net.feeBps
  | .v2GatekeeperWithdraw gkPk auth gkAta recvAta amount signers =>
      let gk := s.v2Gatekeepers gkPk
      if !(auth ∈ signers) then .error (.MissingRequiredSignature auth)
      else if !gk.initialized then .error (gwErr 16)
      else if gk.subject ≠ auth then .error (gwErr 12)
      else if s.tokenOwner gkAta ≠ gkPk then .error (gwErr 1)
      else if s.tokenIs2022 gkAta then .error (gwErr 6) -- BUG (`gatekeeper_withdraw.rs:45`): SPL Token v1 only!
      else
        let amt := if amount = 0 then s.tokenBal gkAta else amount
        if s.tokenBal gkAta < amt then .error (gwErr 14)
        else if gkAta = recvAta then .ok s
        else
          let s1 := s.setTokBal gkAta (s.tokenBal gkAta - amt)
          .ok ((s1.setTokBal recvAta (s1.tokenBal recvAta + amt)).setLiab gkAta (s1.vaultLiab gkAta - amt))

/-! ### 3. Machine-Checked Counterexample Theorems (Zero `sorry`) -/
def baseWorld (t : Int) : GatewayWorld :=
  { clockTime := t, v1Gatekeepers := fun _ => {}, v1Tokens := fun _ => {},
    v2Networks := fun _ => {}, v2Gatekeepers := fun _ => {}, v2Passes := fun _ => {},
    tokenBal := fun _ => 0, tokenOwner := fun _ => 0, tokenIs2022 := fun _ => false,
    isVaultAta := fun _ => false, vaultLiab := fun _ => 0, solBal := fun _ => 0 }

/-- **COUNTEREXAMPLE 1 (CRITICAL — `set_gatekeeper_state.rs:21-32`)**: Cross-network gatekeeper hijack! -/
theorem counterexample_v2_cross_network_gatekeeper_hijack :
    let s0 : GatewayWorld := { baseWorld 1000 with
      v2Networks := fun k => if k = 1 then { initialized := true, authority := 1, vaultPk := 50 } else {},
      v2Gatekeepers := fun k => if k = 10 then { initialized := true, subject := 2, network := 1, state := .active, vaultPk := 51 } else {},
      tokenOwner := fun k => if k = 90 then 99 else 0, isVaultAta := fun k => k = 90 }
    ∃ s1 s2, stepGateway s0 (.v2CreateNetwork 99 99 90 0 0 [99]) = .ok s1 ∧
      stepGateway s1 (.v2SetGatekeeperState 10 99 99 .halted [99]) = .ok s2 ∧
      (s2.v2Gatekeepers 10).network = 1 ∧ (s2.v2Gatekeepers 10).state = .halted := ⟨_, _, rfl, rfl, rfl, rfl⟩
/-- **COUNTEREXAMPLE 2 (HIGH — `state/pass.rs:70-85`, `verify_pass.rs:50`)**: Time-based expiry completely ignored! -/
theorem counterexample_v2_expiry_bypass :
    let s0 : GatewayWorld := { baseWorld 1000000 with
      v2Networks := fun k => if k = 1 then { initialized := true, authority := 1, passExpireTime := 60, vaultPk := 50 } else {},
      v2Gatekeepers := fun k => if k = 10 then { initialized := true, subject := 2, network := 1, state := .active, vaultPk := 51 } else {},
      v2Passes := fun k => if k = 20 then { initialized := true, subject := 3, network := 1, gatekeeper := 10, issueTime := 100, state := .active } else {},
      tokenOwner := fun k => if k = 60 then 3 else 0 }
    s0.clockTime > (s0.v2Passes 20).issueTime + (s0.v2Networks 1).passExpireTime ∧
    ∃ s1, stepGateway s0 (.v2VerifyPass 20 1 10 3 3 60 [3]) = .ok s1 := ⟨by decide, _, rfl⟩
/-- **COUNTEREXAMPLE 3 (HIGH — `verify_pass.rs:53-92`)**: Stolen/borrowed pass succeeds for `attacker ≠ pass.subject`! -/
theorem counterexample_v2_stolen_pass_verify_bypass :
    let s0 : GatewayWorld := { baseWorld 1000 with
      v2Networks := fun k => if k = 1 then { initialized := true, authority := 1, vaultPk := 50 } else {},
      v2Gatekeepers := fun k => if k = 10 then { initialized := true, subject := 2, network := 1, state := .active, vaultPk := 51 } else {},
      v2Passes := fun k => if k = 20 then { initialized := true, subject := 3, network := 1, gatekeeper := 10, issueTime := 500, state := .active } else {},
      tokenOwner := fun k => if k = 60 then 77 else 0 }
    (s0.v2Passes 20).subject ≠ 77 ∧
    ∃ s1, stepGateway s0 (.v2VerifyPass 20 1 10 77 77 60 [77]) = .ok s1 := ⟨by decide, _, rfl⟩
/-- **COUNTEREXAMPLE 4 (MEDIUM — `v1/processor.rs:322-326`)**: Removed v1 gatekeeper revived in same tx! -/
theorem counterexample_v1_removed_gatekeeper_revival :
    let s0 : GatewayWorld := { baseWorld 1000 with
      v1Gatekeepers := fun k => if k = 10 then { owner := GATEWAY_V1_PROGRAM_ID, lamports := RENT_MIN_LAMPS, authority := 2, network := 1 } else {},
      solBal := fun k => if k = 99 then 2 * RENT_MIN_LAMPS else 0 }
    ∃ s1 s2 s3, stepGateway s0 (.v1RemoveGatekeeper 5 10 2 1 [1]) = .ok s1 ∧
      stepGateway s1 (.v1ReviveGkLamports 99 10 RENT_MIN_LAMPS [99]) = .ok s2 ∧
      stepGateway s2 (.v1Issue 99 30 4 10 2 1 none [2, 99]) = .ok s3 ∧
      (s3.v1Tokens 30).state = .active := ⟨_, _, _, rfl, rfl, rfl, rfl⟩

/-! ### 4. Universal First-Principles Laws (`Solana.Ecosystem.FirstPrinciples`) -/
def isPermissionlessFor (attacker : Pubkey) : GatewayAction → Prop
  | .v1ReviveGkLamports f _ _ _ | .v2VerifyPass _ _ _ _ f _ _ => f = attacker
  | .v1VerifyToken _ _ _ _ _ => True
  | .v2CreateNetwork _ a _ _ _ _ | .v2SetGatekeeperState _ _ a _ _ => a = attacker
  | _ => False

def Inv (s : GatewayWorld) : Prop :=
  (∀ v, s.tokenBal v ≥ s.vaultLiab v) ∧ (∀ v, s.isVaultAta v = false → s.vaultLiab v = 0) ∧
  (∀ n, (s.v2Networks n).initialized = true → s.isVaultAta (s.v2Networks n).vaultPk = true) ∧
  (∀ g, (s.v2Gatekeepers g).initialized = true → s.isVaultAta (s.v2Gatekeepers g).vaultPk = true)

theorem applyFeeTransfer_preserves_inv {s s' : GatewayWorld} {f fa nv gv : Pubkey} {amt bps : Nat}
    (hInv : Inv s) (hNv : s.isVaultAta nv = true) (hGv : s.isVaultAta gv = true)
    (hOk : applyFeeTransfer s f fa nv gv amt bps = .ok s') :
    Inv s' ∧ s'.isVaultAta = s.isVaultAta ∧ s'.solBal = s.solBal ∧
    (∀ k, k ≠ nv → k ≠ gv → s'.tokenBal k ≤ s.tokenBal k) := by
  rcases hInv with ⟨hBalInv, hUserZ, hNetV, hGkV⟩; unfold applyFeeTransfer at hOk
  have hFa : ¬(s.tokenOwner fa ≠ f ∨ s.isVaultAta fa = true) := (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2
  have hNe : ¬(fa = nv ∨ fa = gv ∨ nv = gv) := (ite_err_eq_ok hOk).1
  replace hOk := (ite_err_eq_ok hOk).2; esplit hOk; injection hOk with hs'; subst hs'
  have hFaZ : s.vaultLiab fa = 0 := hUserZ fa (Bool.eq_false_iff.mpr (fun h => hFa (Or.inr h)))
  refine ⟨⟨fun v => ?_, fun v hvF => ?_, hNetV, hGkV⟩, rfl, rfl, fun k hk1 hk2 => ?_⟩
  · have hv := hBalInv v; simp only [GatewayWorld.setLiab, GatewayWorld.setTokBal]
    by_cases h1 : v = gv
    · subst h1; have hne1 : v ≠ nv := fun h => hNe (Or.inr (Or.inr h.symm))
      have hne2 : v ≠ fa := fun h => hNe (Or.inr (Or.inl h.symm)); simp [hne1, hne2]; omega
    · by_cases h2 : v = nv
      · subst h2; have hne2 : v ≠ fa := fun h => hNe (Or.inl h.symm); simp [h1, hne2]; omega
      · by_cases h3 : v = fa
        · subst h3; simp [h1, h2, hFaZ]
        · simp [h1, h2, h3]; exact hv
  · simp only [GatewayWorld.setLiab, GatewayWorld.setTokBal] at hvF ⊢
    have h1 : v ≠ gv := fun h => by rw [h, hGv] at hvF; cases hvF
    have h2 : v ≠ nv := fun h => by rw [h, hNv] at hvF; cases hvF
    simp [h1, h2, hUserZ v hvF]
  · simp only [GatewayWorld.setLiab, GatewayWorld.setTokBal, hk1, hk2, ite_false]
    by_cases h3 : k = fa <;> simp [h3]

theorem stepGateway_preserves_inv {s s' : GatewayWorld} {a : GatewayAction}
    (hInv : Inv s) (hStep : stepGateway s a = .ok s') : Inv s' ∧ s'.isVaultAta = s.isVaultAta := by
  rcases hInv with ⟨hBalInv, hUserZ, hNetV, hGkV⟩
  cases a with
  | v1AddGatekeeper _ _ _ _ _ | v1RemoveGatekeeper _ _ _ _ _ | v1ReviveGkLamports _ _ _ _
  | v1Issue _ _ _ _ _ _ _ _ | v1SetState _ _ _ _ _ | v1BurnToken _ _ _ _ _ | v1VerifyToken _ _ _ _ _
  | v2PassSetState _ _ _ _ _ | v2ExpirePass _ _ _ _ _ =>
      unfold stepGateway at hStep; dsimp only at hStep; repeat esplit hStep
      injection hStep with hs'; subst hs'; exact ⟨⟨hBalInv, hUserZ, hNetV, hGkV⟩, rfl⟩
  | v2CreateNetwork n a v e bps sig =>
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep
      have hVault : ¬(s.tokenOwner v ≠ n ∨ (!s.isVaultAta v) = true) := (ite_err_eq_ok hStep).1
      replace hStep := (ite_err_eq_ok hStep).2; injection hStep with hs'; subst hs'
      have hV : s.isVaultAta v = true := by cases h : s.isVaultAta v <;> simp [h] at hVault ⊢
      refine ⟨⟨hBalInv, hUserZ, fun k hk => ?_, hGkV⟩, rfl⟩
      simp only [GatewayWorld.setV2Net] at hk ⊢; by_cases hkn : k = n <;> simp [hkn] at hk ⊢; exact hV; exact hNetV k hk
  | v2CreateGatekeeper gk n a sub v fee sig =>
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep
      have hVault : ¬(s.tokenOwner v ≠ gk ∨ (!s.isVaultAta v) = true) := (ite_err_eq_ok hStep).1
      replace hStep := (ite_err_eq_ok hStep).2; injection hStep with hs'; subst hs'
      have hV : s.isVaultAta v = true := by cases h : s.isVaultAta v <;> simp [h] at hVault ⊢
      refine ⟨⟨hBalInv, hUserZ, hNetV, fun k hk => ?_⟩, rfl⟩
      simp only [GatewayWorld.setV2Gk] at hk ⊢; by_cases hkg : k = gk <;> simp [hkg] at hk ⊢; exact hV; exact hGkV k hk
  | v2SetGatekeeperState gk n a ns sig =>
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep
      injection hStep with hs'; subst hs'
      refine ⟨⟨hBalInv, hUserZ, hNetV, fun k hk => ?_⟩, rfl⟩
      simp only [GatewayWorld.setV2Gk] at hk ⊢; by_cases hkg : k = gk <;> simp [hkg] at hk ⊢; exact hGkV gk hk; exact hGkV k hk
  | v2IssuePass p n gk a f fa sub sig =>
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep
      have hInit : ¬((!((s.v2Networks n).initialized)) = true ∨ (!((s.v2Gatekeepers gk).initialized)) = true ∨ (s.v2Passes p).initialized = true) := (ite_err_eq_ok hStep).1
      replace hStep := (ite_err_eq_ok hStep).2; esplit hStep; esplit hStep
      cases hFee : applyFeeTransfer s f fa (s.v2Networks n).vaultPk (s.v2Gatekeepers gk).vaultPk (s.v2Gatekeepers gk).feeAmount (s.v2Networks n).feeBps with
      | error e => simp [hFee] at hStep
      | ok sFee =>
          simp [hFee] at hStep; subst hStep
          have hNetI : (s.v2Networks n).initialized = true := by cases h : (s.v2Networks n).initialized <;> simp [h] at hInit ⊢
          have hGkI : (s.v2Gatekeepers gk).initialized = true := by cases h : (s.v2Gatekeepers gk).initialized <;> simp [h] at hInit ⊢
          have ⟨hi, hiv, _⟩ := applyFeeTransfer_preserves_inv ⟨hBalInv, hUserZ, hNetV, hGkV⟩ (hNetV n hNetI) (hGkV gk hGkI) hFee
          exact ⟨hi, hiv⟩
  | v2VerifyPass p n gk a f fa sig =>
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep
      have hInit : ¬((!((s.v2Passes p).initialized)) = true ∨ (!((s.v2Networks n).initialized)) = true ∨ (!((s.v2Gatekeepers gk).initialized)) = true) := (ite_err_eq_ok hStep).1
      replace hStep := (ite_err_eq_ok hStep).2; esplit hStep; esplit hStep; esplit hStep
      have hNetI : (s.v2Networks n).initialized = true := by cases h : (s.v2Networks n).initialized <;> simp [h] at hInit ⊢
      have hGkI : (s.v2Gatekeepers gk).initialized = true := by cases h : (s.v2Gatekeepers gk).initialized <;> simp [h] at hInit ⊢
      have ⟨hi, hiv, _⟩ := applyFeeTransfer_preserves_inv ⟨hBalInv, hUserZ, hNetV, hGkV⟩ (hNetV n hNetI) (hGkV gk hGkI) hStep
      exact ⟨hi, hiv⟩
  | v2GatekeeperWithdraw gk a gka rca amt sig =>
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep; esplit hStep; esplit hStep; esplit hStep
      have hBal : ¬(s.tokenBal gka < if amt = 0 then s.tokenBal gka else amt) := (ite_err_eq_ok hStep).1
      replace hStep := (ite_err_eq_ok hStep).2
      by_cases hEq : gka = rca
      · simp [hEq] at hStep; subst hStep; exact ⟨⟨hBalInv, hUserZ, hNetV, hGkV⟩, rfl⟩
      · simp [hEq] at hStep; subst hStep
        refine ⟨⟨fun v => ?_, fun v hvF => ?_, hNetV, hGkV⟩, rfl⟩
        · have hv := hBalInv v; simp only [GatewayWorld.setLiab, GatewayWorld.setTokBal]
          by_cases h1 : v = gka
          · subst h1; simp [hEq]; omega
          · by_cases h2 : v = rca
            · subst h2; simp [h1]; omega
            · simp [h1, h2]; exact hv
        · simp only [GatewayWorld.setLiab, GatewayWorld.setTokBal] at hvF ⊢
          by_cases h1 : v = gka
          · subst h1; simp [hUserZ v hvF]
          · simp [h1, hUserZ v hvF]

def gatewayEco (attacker attackerAta : Pubkey) (initPred : GatewayWorld → Prop) : DeFiEcosystem GatewayWorld GatewayAction := {
  sys := { init := initPred, step := stepGateway }, isPermissionless := isPermissionlessFor attacker
  netValue := fun pk s => s.solBal pk + s.tokenBal attackerAta, vaultBal := fun s v => s.tokenBal v
  vaultLiabilities := fun s v => s.vaultLiab v, maturedClaim := fun _ v s => s.vaultLiab v
  receivedValue := fun u s s' => s'.tokenBal u - s.tokenBal u }

/-- **Law I (`NoRiskFreeExtraction`)**: Permissionless Gateway actions never increase `attacker`'s liquid SOL + token balance. -/
theorem civicGateway_noRiskFreeExtraction (attacker attackerAta : Pubkey) (initPred : GatewayWorld → Prop)
    (hInit : ∀ s, initPred s → Inv s ∧ s.isVaultAta attackerAta = false) :
    NoRiskFreeExtraction (gatewayEco attacker attackerAta initPred) attacker := by
  let InvExt := fun s => Inv s ∧ s.isVaultAta attackerAta = false
  have hStepInv : ∀ s a s', InvExt s → stepGateway s a = .ok s' → InvExt s' := fun s a s' ⟨hi, hfa⟩ hst =>
    let ⟨hi', hiv⟩ := stepGateway_preserves_inv hi hst; ⟨hi', by rw [hiv]; exact hfa⟩
  have hReach : ∀ s, Reachable (gatewayEco attacker attackerAta initPred).sys s → InvExt s :=
    inductive_invariant _ InvExt hInit hStepInv
  apply noRiskFreeExtraction_of_step _ InvExt attacker hReach hStepInv
  intro s a s' ⟨hi, hNotV⟩ hPerm hStep; dsimp only [gatewayEco] at hPerm hStep ⊢
  cases a with
  | v1ReviveGkLamports f gk amt sig =>
      dsimp only [isPermissionlessFor] at hPerm; subst hPerm
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep
      injection hStep with hs'; subst hs'; simp [GatewayWorld.setV1Gk, GatewayWorld.setSol]
  | v1VerifyToken _ _ _ _ _ | v2CreateNetwork _ _ _ _ _ _ | v2SetGatekeeperState _ _ _ _ _ =>
      unfold stepGateway at hStep; dsimp only at hStep; repeat esplit hStep
      injection hStep with hs'; subst hs'; exact Nat.le_refl _
  | v2VerifyPass p n gk a f fa sig =>
      unfold stepGateway at hStep; dsimp only at hStep; esplit hStep; esplit hStep
      have hInit2 : ¬((!((s.v2Passes p).initialized)) = true ∨ (!((s.v2Networks n).initialized)) = true ∨ (!((s.v2Gatekeepers gk).initialized)) = true) := (ite_err_eq_ok hStep).1
      replace hStep := (ite_err_eq_ok hStep).2; esplit hStep; esplit hStep; esplit hStep
      have hNetI : (s.v2Networks n).initialized = true := by cases h : (s.v2Networks n).initialized <;> simp [h] at hInit2 ⊢
      have hGkI : (s.v2Gatekeepers gk).initialized = true := by cases h : (s.v2Gatekeepers gk).initialized <;> simp [h] at hInit2 ⊢
      have ⟨_, _, hSol, hTok⟩ := applyFeeTransfer_preserves_inv hi (hi.2.2.1 n hNetI) (hi.2.2.2 gk hGkI) hStep
      have hne1 : attackerAta ≠ (s.v2Networks n).vaultPk := fun h => by rw [h, hi.2.2.1 n hNetI] at hNotV; cases hNotV
      have hne2 : attackerAta ≠ (s.v2Gatekeepers gk).vaultPk := fun h => by rw [h, hi.2.2.2 gk hGkI] at hNotV; cases hNotV
      rw [hSol]; exact Nat.add_le_add_left (hTok attackerAta hne1 hne2) _
  | _ => simp [isPermissionlessFor] at hPerm

/-- **Law II (`GlobalVaultSolvency`)**: Every fee vault's actual balance covers its tracked liabilities. -/
theorem civicGateway_globalVaultSolvency (attacker attackerAta : Pubkey) (initPred : GatewayWorld → Prop)
    (hInit : ∀ s, initPred s → Inv s) : GlobalVaultSolvency (gatewayEco attacker attackerAta initPred) :=
  globalVaultSolvency_of_inv _ Inv hInit (fun _ _ _ hi hs => (stepGateway_preserves_inv hi hs).1) (fun _ v hi => hi.1 v)
/-- **Law III (`VaultLiveness` — SPL Token v1 Vaults)**: Succeeding exit witness delivering `≥ vaultLiab`. -/
theorem civicGateway_vaultLiveness_splToken (s : GatewayWorld) (gkPk gkAta recvAta : Pubkey)
    (hInv : Inv s) (hInit : (s.v2Gatekeepers gkPk).initialized = true) (hOwn : s.tokenOwner gkAta = gkPk)
    (hV1 : s.tokenIs2022 gkAta = false) (hNe : gkAta ≠ recvAta) (hPos : s.vaultLiab gkAta > 0) :
    ∃ s', stepGateway s (.v2GatekeeperWithdraw gkPk (s.v2Gatekeepers gkPk).subject gkAta recvAta
                         (s.vaultLiab gkAta) [(s.v2Gatekeepers gkPk).subject]) = .ok s' ∧
      s'.tokenBal recvAta - s.tokenBal recvAta ≥ s.vaultLiab gkAta := by
  have hBal : s.tokenBal gkAta ≥ s.vaultLiab gkAta := hInv.1 gkAta
  have hNz : s.vaultLiab gkAta ≠ 0 := Nat.ne_of_gt hPos
  let amt := s.vaultLiab gkAta; let s1 := s.setTokBal gkAta (s.tokenBal gkAta - amt)
  let s2 := s1.setTokBal recvAta (s1.tokenBal recvAta + amt)
  refine ⟨s2.setLiab gkAta (s1.vaultLiab gkAta - amt), ?_, ?_⟩
  · unfold stepGateway; dsimp only; simp [hInit, hOwn, hV1, hNz, hNe, Nat.not_lt_of_ge hBal, amt, s1, s2]
  · simp [GatewayWorld.setLiab, GatewayWorld.setTokBal, hNe.symm, amt, s1, s2]
/-- **Law III VIOLATION (`gatekeeper_withdraw.rs:45` — Token-2022 Permanent Freeze)**: SPL Token v1 only! -/
theorem civicGateway_vaultLiveness_violated_token2022 (s : GatewayWorld) (gkPk auth gkAta recvAta : Pubkey)
    (amount : Nat) (signers : List Pubkey) (h2022 : s.tokenIs2022 gkAta = true) :
    ∀ s', stepGateway s (.v2GatekeeperWithdraw gkPk auth gkAta recvAta amount signers) ≠ .ok s' := by
  intro s' hOk; unfold stepGateway at hOk; dsimp only at hOk
  esplit hOk; esplit hOk; esplit hOk; esplit hOk; have hF := (ite_err_eq_ok hOk).1; simp [h2022] at hF
end Solana.Protocols.CivicGateway
