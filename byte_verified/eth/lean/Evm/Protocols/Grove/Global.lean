/-
  Evm/Protocols/Grove/Global.lean — Formal Verification of Grove Finance (`SDAO` SubDAO Token)
  Source: `/home/pgi/trading/audits/evm-next20/grove/Grove.sol` (`contract SDAO`, lines 30-418)
    - Governance: `wards` (`L32`), `auth` (`L99-102`), `rely` (`L153-156`), `deny` (`L162-165`), `file` (`L174-184`)
    - ERC-20 / Supply: `transfer` (`L195-210`), `transferFrom` (`L220-246`), `approve` (`L260-266`),
      `mint` (`L278-288`), `burn` (`L297-320`)
    - Permit: `_DOMAIN_SEPARATOR` (`L94,116`), `DOMAIN_SEPARATOR` (`L143-145`), `permit` (`L371-392`)
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
import Evm.Ecosystem.FirstPrinciples

namespace Evm.Protocols.Grove

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Unlimited allowance sentinel `type(uint256).max` (`Grove.sol:227, 303`). -/
def MAX_UINT256 : Nat := 2 ^ 256 - 1

/-- Three distinct non-zero, non-self accounts (`Grove.sol:196, 221, 279`). -/
inductive Acct where | alice | bob | treasury
  deriving DecidableEq, Repr, Inhabited

/-- Multi-account adversarial `SDAO` world state (`Grove.sol:32-95`). -/
structure GroveWorld where
  balAlice            : Nat  -- `balanceOf[alice]` (`Grove.sol:48`)
  balBob              : Nat  -- `balanceOf[bob]` (`Grove.sol:48`)
  balTreasury         : Nat  -- `balanceOf[treasury]` (`Grove.sol:48`)
  totalSupply         : Nat  -- `totalSupply` (`Grove.sol:45`)
  totalMinted         : Nat  -- cumulative `mint` volume (`Grove.sol:278-288`)
  totalBurned         : Nat  -- cumulative `burn` volume (`Grove.sol:297-320`)
  wardAlice           : Nat  -- `wards[alice]` (`Grove.sol:32`)
  wardBob             : Nat  -- `wards[bob]` (`Grove.sol:32`)
  wardTreasury        : Nat  -- `wards[treasury]` (`Grove.sol:32`)
  allowAliceBob       : Nat  -- `allowance[alice][bob]` (`Grove.sol:50`)
  allowBobAlice       : Nat  -- `allowance[bob][alice]` (`Grove.sol:50`)
  allowTreasuryAlice  : Nat  -- `allowance[treasury][alice]` (`Grove.sol:50`)
  nonceAlice          : Nat  -- `nonces[alice]` (`Grove.sol:56`)
  nonceBob            : Nat  -- `nonces[bob]` (`Grove.sol:56`)
  nonceTreasury       : Nat  -- `nonces[treasury]` (`Grove.sol:56`)
  nameTag             : Nat  -- `string public name` (`Grove.sol:37, 175-176`)
  symbolTag           : Nat  -- `string public symbol` (`Grove.sol:38, 177-178`)
  deploymentChainId   : Nat  -- `immutable deploymentChainId` (`Grove.sol:92, 115`)
  currentChainId      : Nat  -- `block.chainid` (`Grove.sol:144, 383`)
  cachedDomainNameTag : Nat  -- immutable `_DOMAIN_SEPARATOR` bound to initial `name` (`Grove.sol:94, 116`)
  deriving DecidableEq, Repr, Inhabited

def getBal (w : GroveWorld) : Acct → Nat | .alice => w.balAlice | .bob => w.balBob | .treasury => w.balTreasury
def setBal (w : GroveWorld) (a : Acct) (v : Nat) : GroveWorld :=
  match a with | .alice => { w with balAlice := v } | .bob => { w with balBob := v } | .treasury => { w with balTreasury := v }
def getWard (w : GroveWorld) : Acct → Nat | .alice => w.wardAlice | .bob => w.wardBob | .treasury => w.wardTreasury
def setWard (w : GroveWorld) (a : Acct) (v : Nat) : GroveWorld :=
  match a with | .alice => { w with wardAlice := v } | .bob => { w with wardBob := v } | .treasury => { w with wardTreasury := v }
def getAllow (w : GroveWorld) (o s : Acct) : Nat :=
  match o, s with | .alice, .bob => w.allowAliceBob | .bob, .alice => w.allowBobAlice | .treasury, .alice => w.allowTreasuryAlice | _, _ => 0
def setAllow (w : GroveWorld) (o s : Acct) (v : Nat) : GroveWorld :=
  match o, s with | .alice, .bob => { w with allowAliceBob := v } | .bob, .alice => { w with allowBobAlice := v } | .treasury, .alice => { w with allowTreasuryAlice := v } | _, _ => w
def spendAllow (w : GroveWorld) (fromAcct caller : Acct) (value : Nat) : GroveWorld :=
  if fromAcct != caller && getAllow w fromAcct caller != MAX_UINT256 then
    setAllow w fromAcct caller (getAllow w fromAcct caller - value)
  else w
def incNonce (w : GroveWorld) (o : Acct) : GroveWorld :=
  match o with | .alice => { w with nonceAlice := w.nonceAlice + 1 } | .bob => { w with nonceBob := w.nonceBob + 1 } | .treasury => { w with nonceTreasury := w.nonceTreasury + 1 }

/-- Verbatim `DOMAIN_SEPARATOR()` logic (`Grove.sol:143-145, 383`). -/
def effectiveDomainNameTag (w : GroveWorld) : Nat :=
  if w.currentChainId == w.deploymentChainId then w.cachedDomainNameTag else w.nameTag

/-- Subsystem A: Token allocation (`mint`/`burn`) and ERC-20 transfers/approvals/permits (`Grove.sol:195-320, 371-392`). -/
inductive AllocateAction where
  | mint         (caller to : Acct) (value : Nat)
  | burn         (caller fromAcct : Acct) (value : Nat)
  | transfer     (caller to : Acct) (value : Nat)
  | transferFrom (caller fromAcct to : Acct) (value : Nat)
  | approve      (caller spender : Acct) (value : Nat)
  | permit       (owner spender : Acct) (value deadline now signedDomainNameTag : Nat)
  deriving DecidableEq, Repr

/-- Subsystem B: Ward authorization and token parameter governance (`Grove.sol:153-184`). -/
inductive GovernanceAction where
  | rely       (caller usr : Acct)
  | deny       (caller usr : Acct)
  | fileName   (caller : Acct) (newNameTag : Nat)
  | fileSymbol (caller : Acct) (newSymbolTag : Nat)
  deriving DecidableEq, Repr

/-- Raw transition for Subsystem A (`Grove.sol:195-320, 371-392`, zero wrapper guards). -/
def stepAllocate (w : GroveWorld) (act : AllocateAction) : RuntimeResult GroveWorld :=
  match act with
  | .mint caller to value =>
      if getWard w caller != 1 then .error .Unauthorized
      else
        let w1 := setBal w to (getBal w to + value)
        .ok { w1 with totalSupply := w.totalSupply + value, totalMinted := w.totalMinted + value }
  | .burn caller fromAcct value =>
      if getBal w fromAcct < value then .error .InsufficientBalance
      else if fromAcct != caller && getAllow w fromAcct caller != MAX_UINT256 &&
              getAllow w fromAcct caller < value then .error .InsufficientAllowance
      else
        let wA := spendAllow w fromAcct caller value
        let w1 := setBal wA fromAcct (getBal wA fromAcct - value)
        .ok { w1 with totalSupply := w.totalSupply - value, totalBurned := w.totalBurned + value }
  | .transfer caller to value =>
      if getBal w caller < value then .error .InsufficientBalance
      else
        let w1 := setBal w caller (getBal w caller - value)
        .ok (setBal w1 to (getBal w1 to + value))
  | .transferFrom caller fromAcct to value =>
      if getBal w fromAcct < value then .error .InsufficientBalance
      else if fromAcct != caller && getAllow w fromAcct caller != MAX_UINT256 &&
              getAllow w fromAcct caller < value then .error .InsufficientAllowance
      else
        let wA := spendAllow w fromAcct caller value
        let w1 := setBal wA fromAcct (getBal wA fromAcct - value)
        .ok (setBal w1 to (getBal w1 to + value))
  | .approve caller spender value => .ok (setAllow w caller spender value)
  | .permit owner spender value deadline now signedDomainNameTag =>
      if now > deadline then .error (.Revert "SDAO/permit-expired")
      else if signedDomainNameTag != effectiveDomainNameTag w then .error (.Revert "SDAO/invalid-permit")
      else .ok (setAllow (incNonce w owner) owner spender value)

/-- Raw transition for Subsystem B (`Grove.sol:153-184`, zero wrapper guards). -/
def stepGovernance (w : GroveWorld) (act : GovernanceAction) : RuntimeResult GroveWorld :=
  match act with
  | .rely caller usr => if getWard w caller != 1 then .error .Unauthorized else .ok (setWard w usr 1)
  | .deny caller usr => if getWard w caller != 1 then .error .Unauthorized else .ok (setWard w usr 0)
  | .fileName caller t => if getWard w caller != 1 then .error .Unauthorized else .ok { w with nameTag := t }
  | .fileSymbol caller t => if getWard w caller != 1 then .error .Unauthorized else .ok { w with symbolTag := t }

/-! ### Global Conservation Invariant & Wrapper-Free Composition -/

/-- **Grove `SDAO` Supply & Allocation Conservation Invariant**:
    1. Exact multi-account balance conservation: `balAlice + balBob + balTreasury = totalSupply`.
    2. Exact mint/burn supply conservation: `totalSupply + totalBurned = totalMinted`. -/
def GroveInv (w : GroveWorld) : Prop :=
  w.balAlice + w.balBob + w.balTreasury = w.totalSupply ∧
  w.totalSupply + w.totalBurned = w.totalMinted

def groveInit (w : GroveWorld) : Prop :=
  GroveInv w ∧ w.cachedDomainNameTag = w.nameTag

abbrev GroveAction := Action2 AllocateAction GovernanceAction

def groveSystem : EvmSystem GroveWorld GroveAction :=
  compose2 groveInit stepAllocate stepGovernance

private theorem setAllow_inv (w : GroveWorld) (o s : Acct) (v : Nat) :
    (setAllow w o s v).balAlice = w.balAlice ∧ (setAllow w o s v).balBob = w.balBob ∧
    (setAllow w o s v).balTreasury = w.balTreasury ∧ (setAllow w o s v).totalSupply = w.totalSupply ∧
    (setAllow w o s v).totalMinted = w.totalMinted ∧ (setAllow w o s v).totalBurned = w.totalBurned := by
  cases o <;> cases s <;> simp [setAllow]

private theorem spendAllow_inv (w : GroveWorld) (f c : Acct) (v : Nat) :
    (spendAllow w f c v).balAlice = w.balAlice ∧ (spendAllow w f c v).balBob = w.balBob ∧
    (spendAllow w f c v).balTreasury = w.balTreasury ∧ (spendAllow w f c v).totalSupply = w.totalSupply ∧
    (spendAllow w f c v).totalMinted = w.totalMinted ∧ (spendAllow w f c v).totalBurned = w.totalBurned := by
  unfold spendAllow; split
  · exact setAllow_inv w f c (getAllow w f c - v)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stepAllocate_preserves_inv (w : GroveWorld) (a : AllocateAction) (w' : GroveWorld)
    (hInv : GroveInv w) (hStep : stepAllocate w a = .ok w') : GroveInv w' := by
  rcases hInv with ⟨hSum, hMB⟩
  cases a with
  | mint caller to value =>
      unfold stepAllocate at hStep; rcases ite_err_eq_ok hStep with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq
      cases to <;> unfold GroveInv <;> simp [setBal, getBal] <;> omega
  | burn caller fromAcct value =>
      unfold stepAllocate at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, h1⟩; rcases ite_err_eq_ok h1 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; have hS := spendAllow_inv w fromAcct caller value
      cases fromAcct <;> unfold GroveInv <;> simp [setBal, getBal, hS] at hBal ⊢ <;> omega
  | transfer caller to value =>
      unfold stepAllocate at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hOk⟩
      injection hOk with hEq; subst hEq
      cases caller <;> cases to <;> unfold GroveInv <;> simp [setBal, getBal] at hBal ⊢ <;> omega
  | transferFrom caller fromAcct to value =>
      unfold stepAllocate at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, h1⟩; rcases ite_err_eq_ok h1 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; have hS := spendAllow_inv w fromAcct caller value
      cases fromAcct <;> cases to <;> unfold GroveInv <;> simp [setBal, getBal, hS] at hBal ⊢ <;> omega
  | approve caller spender value =>
      unfold stepAllocate at hStep; injection hStep with hEq; subst hEq
      have hS := setAllow_inv w caller spender value; unfold GroveInv; omega
  | permit owner spender value deadline now signedDomainNameTag =>
      unfold stepAllocate at hStep
      rcases ite_err_eq_ok hStep with ⟨_, h1⟩; rcases ite_err_eq_ok h1 with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; have hS := setAllow_inv (incNonce w owner) owner spender value
      cases owner <;> unfold GroveInv <;> simp [incNonce] at hS ⊢ <;> omega

theorem stepGovernance_preserves_inv (w : GroveWorld) (a : GovernanceAction) (w' : GroveWorld)
    (hInv : GroveInv w) (hStep : stepGovernance w a = .ok w') : GroveInv w' := by
  cases a with
  | rely _ usr | deny _ usr =>
      unfold stepGovernance at hStep; rcases ite_err_eq_ok hStep with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; cases usr <;> exact hInv
  | fileName _ _ | fileSymbol _ _ =>
      unfold stepGovernance at hStep; rcases ite_err_eq_ok hStep with ⟨_, hOk⟩
      injection hOk with hEq; subst hEq; exact hInv

/-- **Theorem (Grove `SDAO` Supply & Allocation Conservation)**:
    Across any finite sequence of interleaved `mint`, `burn`, `transfer`, `transferFrom`,
    `approve`, `permit`, `rely`, `deny`, and `file` actions, `GroveInv` holds inductively. -/
theorem grove_solvency_inductive :
    ∀ w, Reachable groveSystem w → GroveInv w :=
  compose2_inductive_invariant groveInit GroveInv stepAllocate stepGovernance
    (fun _ h => h.1) stepAllocate_preserves_inv stepGovernance_preserves_inv

/-! ### Counterexample: Stale Immutable `_DOMAIN_SEPARATOR` + Unbounded Ward Mint & Self-Lockout -/

def seamInitWorld : GroveWorld := {
  balAlice := 100, balBob := 0, balTreasury := 0, totalSupply := 100, totalMinted := 100, totalBurned := 0,
  wardAlice := 1, wardBob := 0, wardTreasury := 0,
  allowAliceBob := 0, allowBobAlice := 0, allowTreasuryAlice := 0,
  nonceAlice := 0, nonceBob := 0, nonceTreasury := 0,
  nameTag := 1, symbolTag := 1, deploymentChainId := 1, currentChainId := 1, cachedDomainNameTag := 1
}

/-- **Counterexample Theorem (Grove `SDAO` Verbatim Governance & Domain-Separator Seam)**:
    1. `file("name", 2)` (`Grove.sol:174-176`) mutates `name` without updating immutable
       `_DOMAIN_SEPARATOR` (`Grove.sol:94, 116`). On `deploymentChainId`, `DOMAIN_SEPARATOR()`
       (`Grove.sol:143-145`) and `permit()` (`Grove.sol:383`) stay pinned to stale name `1`,
       so valid permits signed against live `name()` (`2`) REVERT (`"SDAO/invalid-permit"`).
    2. Any single `ward` can `mint` unbounded supply (`Grove.sol:278-288`, 10x dilution here)
       and then `deny` themselves (`Grove.sol:162-165`), permanently bricking governance (`0` wards). -/
theorem counterexample_grove_allocation_or_ward_seam :
    groveInit seamInitWorld ∧
    ∃ w1 w2 w3,
      stepGovernance seamInitWorld (.fileName .alice 2) = .ok w1 ∧
      effectiveDomainNameTag w1 ≠ w1.nameTag ∧
      stepAllocate w1 (.permit .alice .bob 50 100 50 w1.nameTag) =
        .error (.Revert "SDAO/invalid-permit") ∧
      stepAllocate w1 (.mint .alice .treasury 1000) = .ok w2 ∧
      w2.totalSupply = 1100 ∧
      stepGovernance w2 (.deny .alice .alice) = .ok w3 ∧
      w3.wardAlice = 0 ∧ w3.wardBob = 0 ∧ w3.wardTreasury = 0 ∧
      GroveInv w3 := by
  refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
  let w1 : GroveWorld := { seamInitWorld with nameTag := 2 }
  let w2 : GroveWorld := { w1 with balTreasury := 1000, totalSupply := 1100, totalMinted := 1100 }
  let w3 : GroveWorld := { w2 with wardAlice := 0 }
  refine ⟨w1, w2, w3, ?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  · simp [stepGovernance, getWard, seamInitWorld, w1]
  · simp [effectiveDomainNameTag, seamInitWorld, w1]
  · simp [stepAllocate, effectiveDomainNameTag, w1, seamInitWorld]
  · simp [stepAllocate, getWard, getBal, setBal, w1, w2, seamInitWorld]
  · simp [stepGovernance, getWard, setWard, w2, w3, w1, seamInitWorld]

end Evm.Protocols.Grove
