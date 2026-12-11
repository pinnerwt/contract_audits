/-
  Evm/Protocols/SynapseBridge/Global.lean — Formal Verification of Synapse Bridge (#129)
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/synapse/contracts/`):
    - `bridge/SynapseBridge.sol`: roles & state (`:21-36`), `addKappas`/`withdrawFees`/`pause`/`unpause`
      (`:56-61, 124-156`), `deposit`/`redeem`/`depositAndSwap`/`redeemAndSwap`/`redeemAndRemove`/`redeemV2`
      (`:165-190, 263-323, 524-532`), `withdraw`/`mint`/`mintAndSwap`/`withdrawAndRemove` (`:200-250, 339-514`).
    - `amm/Swap.sol` (`:30, 361-453`): `OwnerPausableUpgradeable`, `ReentrancyGuardUpgradeable`,
      `swap` (`:361-376`) and `removeLiquidityOneToken` (`:434-453`) invoked via `try/catch` fallback.
  Composes raw subsystems (`stepUser` + `stepBridge`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.SynapseBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

@[inline] def updNat (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool := fun x => if x == k then v else m x
@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-- Multi-account adversarial global state of `SynapseBridge.sol` (`:26-36`). -/
structure SynapseBridgeWorld where
  escrowBal        : Nat           -- ERC-20 balance held by `SynapseBridge` (`address(this)`)
  feesAccrued      : Nat           -- `fees[address(token)]` (`SynapseBridge.sol:29, 211, 243`)
  totalDeposited   : Nat           -- Cumulative raw `amount` emitted by `deposit` (`:171`)
  totalWithdrawn   : Nat           -- Cumulative `amount - fee` sent out by `withdraw` (`:219`)
  totalMintedFees  : Nat           -- Cumulative `fee` retained in escrow by `mint` (`:243-246`)
  totalFeesClaimed : Nat           -- Cumulative `fees` withdrawn by `withdrawFees` (`:142-143`)
  userBal          : Address → Nat -- Multi-account external ERC-20 balances
  kappaMap         : Nat → Bool    -- `kappaMap[kappa]` replay protection (`:36, 209-210, 241-242`)
  paused           : Bool          -- `PausableUpgradeable` flag (`:21, 148-156`)
  nodeGroup        : Address       -- `NODEGROUP_ROLE` MPC signer (`:26, 207, 239`)
  governance       : Address       -- `GOVERNANCE_ROLE` admin (`:27, 57, 139, 149, 154`)
  token            : TokenSpec     -- Bridged ERC-20 asset specification

inductive UserAction where
  | deposit (caller : Address) (amount : Nat) -- `SynapseBridge.sol:165-173`
  | redeem  (caller : Address) (amount : Nat) -- `SynapseBridge.sol:182-190`
  deriving DecidableEq, Repr

inductive BridgeAction where
  | withdraw     (caller to : Address) (amount fee kappa : Nat) -- `SynapseBridge.sol:200-221`
  | mint         (caller to : Address) (amount fee kappa : Nat) -- `SynapseBridge.sol:232-250`
  | withdrawFees (caller to : Address)                          -- `SynapseBridge.sol:138-145`
  | addKappas    (caller : Address) (kappa : Nat)               -- `SynapseBridge.sol:56-61`
  | setPaused    (caller : Address) (flag : Bool)               -- `SynapseBridge.sol:148-156`
  deriving DecidableEq, Repr

/-- Raw outbound user subsystem (`SynapseBridge.sol:165-190`): verbatim `whenNotPaused`, no balance-delta check. -/
def stepUser (s : SynapseBridgeWorld) (act : UserAction) : RuntimeResult SynapseBridgeWorld :=
  match act with
  | .deposit caller amount =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.userBal caller < amount then .error .InsufficientBalance
      else .ok { s with escrowBal := s.escrowBal + deliveredAmount s.token amount, totalDeposited := s.totalDeposited + amount
                        userBal := updAddr s.userBal caller (s.userBal caller - amount) }
  | .redeem caller amount =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.userBal caller < amount then .error .InsufficientBalance
      else .ok { s with userBal := updAddr s.userBal caller (s.userBal caller - amount) }

/-- Raw inbound MPC (`NODEGROUP_ROLE`) & governance (`GOVERNANCE_ROLE`) subsystem (`:56-61, 138-156, 200-250`). -/
def stepBridge (s : SynapseBridgeWorld) (act : BridgeAction) : RuntimeResult SynapseBridgeWorld :=
  match act with
  | .withdraw caller to amount fee kappa =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if caller != s.nodeGroup then .error (.Revert "Caller is not a node group")
      else if !(amount > fee) then .error (.Revert "Amount must be greater than fee")
      else if s.kappaMap kappa then .error (.Revert "Kappa is already present")
      else if s.escrowBal < amount - fee then .error .InsufficientBalance
      else let net := amount - fee
        .ok { s with kappaMap := updNat s.kappaMap kappa true, feesAccrued := s.feesAccrued + fee
                     escrowBal := s.escrowBal - net, totalWithdrawn := s.totalWithdrawn + net
                     userBal := updAddr s.userBal to (s.userBal to + deliveredAmount s.token net) }
  | .mint caller to amount fee kappa =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if caller != s.nodeGroup then .error (.Revert "Caller is not a node group")
      else if !(amount > fee) then .error (.Revert "Amount must be greater than fee")
      else if s.kappaMap kappa then .error (.Revert "Kappa is already present")
      else let net := amount - fee
        .ok { s with kappaMap := updNat s.kappaMap kappa true, feesAccrued := s.feesAccrued + fee
                     escrowBal := s.escrowBal + fee, totalMintedFees := s.totalMintedFees + fee
                     userBal := updAddr s.userBal to (s.userBal to + deliveredAmount s.token net) }
  | .withdrawFees caller to =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if caller != s.governance then .error (.Revert "Not governance")
      else if to == addr 0 then .error (.Revert "Address is 0x000")
      else if s.feesAccrued == 0 then .ok s
      else if s.escrowBal < s.feesAccrued then .error .InsufficientBalance
      else let f := s.feesAccrued
        .ok { s with escrowBal := s.escrowBal - f, feesAccrued := 0, totalFeesClaimed := s.totalFeesClaimed + f
                     userBal := updAddr s.userBal to (s.userBal to + deliveredAmount s.token f) }
  | .addKappas caller kappa =>
      if caller != s.governance then .error (.Revert "Not governance")
      else .ok { s with kappaMap := updNat s.kappaMap kappa true }
  | .setPaused caller flag =>
      if caller != s.governance then .error (.Revert "Not governance")
      else .ok { s with paused := flag }

/-- Global invariant: exact escrow conservation under `isSafeErc20`, plus unconditional
    `kappa` replay protection across both `withdraw` (`:209`) and `mint` (`:241`). -/
def GlobalInv (s : SynapseBridgeWorld) : Prop :=
  (isSafeErc20 s.token →
    s.escrowBal + s.totalWithdrawn + s.totalFeesClaimed =
      s.totalDeposited + s.totalMintedFees) ∧
  (∀ kappa, s.kappaMap kappa = true →
    ∀ caller to amount fee s',
      stepBridge s (.withdraw caller to amount fee kappa) ≠ .ok s' ∧
      stepBridge s (.mint caller to amount fee kappa) ≠ .ok s')

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {t : RuntimeResult α} {v : α} (h : (if c then .error e else t) = .ok v) :
    ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem kappa_cannot_replay (s : SynapseBridgeWorld) (kappa : Nat)
    (hUsed : s.kappaMap kappa = true) (caller to : Address) (amount fee : Nat)
    (s' : SynapseBridgeWorld) :
    stepBridge s (.withdraw caller to amount fee kappa) ≠ .ok s' ∧
    stepBridge s (.mint caller to amount fee kappa) ≠ .ok s' := by
  constructor <;> intro hOk <;> simp only [stepBridge] at hOk <;>
    (rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩;
     rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨hNotUsed, _⟩;
     exact hNotUsed hUsed)

theorem stepUser_preserves_inv (s : SynapseBridgeWorld) (act : UserAction)
    (s' : SynapseBridgeWorld) (hInv : GlobalInv s) (hStep : stepUser s act = .ok s') :
    GlobalInv s' := by
  rcases hInv with ⟨hCons, _⟩
  cases act with
  | deposit caller amount =>
    simp only [stepUser] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    refine ⟨fun hSafe => ?_, fun k hk => kappa_cannot_replay _ k hk⟩
    have hDel := safeErc20_exact_delivery s.token amount hSafe
    have hPrev := hCons hSafe; dsimp only; omega
  | redeem caller amount =>
    simp only [stepUser] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    exact ⟨hCons, fun k hk => kappa_cannot_replay _ k hk⟩

theorem stepBridge_preserves_inv (s : SynapseBridgeWorld) (act : BridgeAction)
    (s' : SynapseBridgeWorld) (hInv : GlobalInv s) (hStep : stepBridge s act = .ok s') :
    GlobalInv s' := by
  rcases hInv with ⟨hCons, _⟩
  cases act with
  | withdraw caller to amount fee kappa =>
    simp only [stepBridge] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
    injection hStep with hEq; subst hEq
    refine ⟨fun hSafe => ?_, fun k hk => kappa_cannot_replay _ k hk⟩
    have hPrev := hCons hSafe; dsimp only; omega
  | mint caller to amount fee kappa =>
    simp only [stepBridge] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq
    refine ⟨fun hSafe => ?_, fun k hk => kappa_cannot_replay _ k hk⟩
    have hPrev := hCons hSafe; dsimp only; omega
  | withdrawFees caller to =>
    simp only [stepBridge] at hStep
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    by_cases hZero : s.feesAccrued == 0
    · simp [hZero] at hStep; subst hStep; exact ⟨hCons, fun k hk => kappa_cannot_replay _ k hk⟩
    · simp only [hZero] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      refine ⟨fun hSafe => ?_, fun k hk => kappa_cannot_replay _ k hk⟩
      have hPrev := hCons hSafe; dsimp only; omega
  | addKappas caller kappa =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq; exact ⟨hCons, fun k hk => kappa_cannot_replay _ k hk⟩
  | setPaused caller flag =>
    simp only [stepBridge] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq; exact ⟨hCons, fun k hk => kappa_cannot_replay _ k hk⟩

/-- **Theorem 1 (Synapse Bridge Escrow Conservation & `kappa` Replay Protection — Wrapper-Free `compose2`)**:
    Across arbitrary interleavings of `stepUser` and `stepBridge`, exact escrow conservation holds
    for all `isSafeErc20` assets and any spent `kappa` unconditionally reverts on replay. -/
theorem synapse_solvency_and_kappa_replay_inductive
    (init : SynapseBridgeWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepUser stepBridge) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepUser stepBridge hInit
    stepUser_preserves_inv stepBridge_preserves_inv

def specFot100Bps : TokenSpec :=
  { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }

def mkSynapseInit (tok : TokenSpec) (user node gov : Address) : SynapseBridgeWorld :=
  { escrowBal := 0, feesAccrued := 0, totalDeposited := 0, totalWithdrawn := 0
    totalMintedFees := 0, totalFeesClaimed := 0
    userBal := fun a => if a == user then 1000 else 0
    kappaMap := fun _ => false, paused := false
    nodeGroup := node, governance := gov, token := tok }

/-- **Theorem 2 (Counterexample — `NODEGROUP_ROLE` MPC Drain, Fee Insolvency, Pause Halt & FoT Shortfall)**:
    1. Compromised `NODEGROUP_ROLE` drains user deposit (`1000`) and fee reserve (`100`) (`:200-221`),
       leaving `escrowBal = 0 < feesAccrued = 100` so `withdrawFees` (`:138-145`) reverts (`InsufficientBalance`).
    2. Replaying `kappa = 1` reverts with `"Kappa is already present"` (`:209`).
    3. `GOVERNANCE_ROLE` `pause()` (`:148-151`) halts `deposit` and `withdraw` with `"Pausable: paused"`.
    4. Depositing `1000` of a 1% FoT token (`specFot100Bps`) breaks escrow conservation (`990 < 1000`). -/
theorem counterexample_synapse_mpc_drain_pause_and_fot_seam :
    ∃ (user attacker node gov : Address) (s1 s2 s3 sPaused sFot1 : SynapseBridgeWorld),
      let s0 := mkSynapseInit specWeth user node gov
      let sFot0 := mkSynapseInit specFot100Bps user node gov
      GlobalInv s0 ∧
      stepUser s0 (.deposit user 1000) = .ok s1 ∧
      stepBridge s1 (.withdraw node attacker 1000 100 1) = .ok s2 ∧
      stepBridge s2 (.withdraw node attacker 100 0 2) = .ok s3 ∧
      s3.escrowBal = 0 ∧ s3.feesAccrued = 100 ∧ s3.escrowBal < s3.feesAccrued ∧
      s3.userBal attacker = 1000 ∧
      stepBridge s3 (.withdrawFees gov gov) = .error .InsufficientBalance ∧
      stepBridge s2 (.withdraw node attacker 100 0 1) = .error (.Revert "Kappa is already present") ∧
      stepBridge s1 (.setPaused gov true) = .ok sPaused ∧
      stepUser sPaused (.deposit user 1) = .error (.Revert "Pausable: paused") ∧
      stepBridge sPaused (.withdraw node attacker 100 0 3) = .error (.Revert "Pausable: paused") ∧
      ¬ isSafeErc20 sFot0.token ∧
      stepUser sFot0 (.deposit user 1000) = .ok sFot1 ∧
      sFot1.escrowBal = 990 ∧ sFot1.totalDeposited = 1000 ∧
      sFot1.escrowBal < sFot1.totalDeposited := by
  let user := addr 0x1111; let attacker := addr 0xBAD1
  let node := addr 0x2222; let gov := addr 0x3333
  let s0 := mkSynapseInit specWeth user node gov
  let sFot0 := mkSynapseInit specFot100Bps user node gov
  let s1 : SynapseBridgeWorld :=
    { s0 with escrowBal := 1000, totalDeposited := 1000, userBal := updAddr s0.userBal user 0 }
  let s2 : SynapseBridgeWorld :=
    { s1 with kappaMap := updNat s1.kappaMap 1 true, feesAccrued := 100, escrowBal := 100
              totalWithdrawn := 900, userBal := updAddr s1.userBal attacker 900 }
  let s3 : SynapseBridgeWorld :=
    { s2 with kappaMap := updNat s2.kappaMap 2 true, feesAccrued := 100, escrowBal := 0
              totalWithdrawn := 1000, userBal := updAddr s2.userBal attacker 1000 }
  let sPaused : SynapseBridgeWorld := { s1 with paused := true }
  let sFot1 : SynapseBridgeWorld :=
    { sFot0 with escrowBal := 990, totalDeposited := 1000, userBal := updAddr sFot0.userBal user 0 }
  refine ⟨user, attacker, node, gov, s1, s2, s3, sPaused, sFot1,
    ⟨fun _ => rfl, fun k hk => by simp [mkSynapseInit] at hk⟩,
    ?_, ?_, ?_, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, by decide⟩
  · simp [s0, s1, mkSynapseInit, stepUser, specWeth, deliveredAmount, user]
  · simp [s1, s2, s0, mkSynapseInit, stepBridge, specWeth, deliveredAmount, updAddr, user, attacker, node, addr]
  · simp [s2, s3, s1, s0, mkSynapseInit, stepBridge, specWeth, deliveredAmount, updAddr, updNat, user, attacker, node, addr]
  · simp [s3, updAddr, attacker]
  · simp [s3, s2, s1, s0, mkSynapseInit, stepBridge, gov, addr]
  · simp [s2, s1, s0, mkSynapseInit, stepBridge, updNat, node]
  · simp [s1, sPaused, s0, mkSynapseInit, stepBridge, gov]
  · simp [sPaused, stepUser]
  · simp [sPaused, stepBridge]
  · intro hSafe; rcases hSafe with ⟨hFee, _⟩; simp [mkSynapseInit, specFot100Bps] at hFee
  · simp [sFot0, sFot1, mkSynapseInit, stepUser, specFot100Bps, deliveredAmount, user]

end Evm.Protocols.SynapseBridge
