/-
  Evm/Protocols/CelerCBridge/Global.lean — Formal Verification of Celer cBridge
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/celer/contracts/`):
    `liquidity-bridge/Bridge.sol` (40-45, 59-70, 96-115, 125-165),
    `liquidity-bridge/Pool.sol` (18, 25, 59-64, 87-116, 126-139),
    `liquidity-bridge/Signers.sol` (15-21, 35-44, 54-89, 92-126),
    `safeguard/DelayedTransfer.sol` (8-16, 24-61), `safeguard/VolumeControl.sol` (8-11, 16-48),
    `safeguard/Pauser.sol` (8-29).
  Composes raw subsystems (`stepInbound` + `stepOutbound`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CelerCBridge
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Global Celer cBridge (`Bridge` + `Pool` + `Signers` + `DelayedTransfer` + `VolumeControl` + `Pauser`) state. -/
structure CBridgeWorld where
  poolEscrowBal    : Nat         -- ERC-20 balance held by Bridge/Pool (`Bridge.sol:68`, `Pool.sol:62, 137`)
  accountedLiq     : Nat         -- Nominal liquidity credited via `send`/`addLiquidity` minus paid-out transfers
  transfers        : Nat → Bool  -- `Bridge.sol:40`: replay map shared by `_send` (`:112-113`) & `relay` (`:146-147`)
  withdraws        : Nat → Bool  -- `Pool.sol:25`: replay map for `withdraw` (`:101-102`)
  delayedAmount    : Nat → Nat   -- `DelayedTransfer.sol:11, 14`: queued payout amount (0 = none)
  delayedTimestamp : Nat → Nat   -- `DelayedTransfer.sol:12, 14`: queued timestamp (0 = not queued)
  delayThreshold   : Nat         -- `DelayedTransfer.sol:15`: `amount > delayThreshold` queues delay (`Bridge.sol:150`)
  delayPeriod      : Nat         -- `DelayedTransfer.sol:16`: strict lock (`block.timestamp > ts + delayPeriod`)
  epochLength      : Nat         -- `VolumeControl.sol:8`: epoch duration in seconds
  epochVolume      : Nat         -- `VolumeControl.sol:9`: cumulative outbound volume in current epoch
  epochVolumeCap   : Nat         -- `VolumeControl.sol:10`: max outbound volume per epoch (`:45`)
  lastOpTimestamp  : Nat         -- `VolumeControl.sol:11`: last outbound operation timestamp
  totalSignerPower : Nat         -- `Signers.sol:99-102`: sum of active SGN validator powers
  paused           : Bool        -- `Pauser.sol:8, 23-29`: pauser emergency halt flag
  now              : Nat         -- `block.timestamp`
  token            : TokenSpec   -- Bridged ERC-20 asset specification

inductive InboundAction where | send (txId amount : Nat) | addLiquidity (amount : Nat) deriving DecidableEq, Repr
inductive OutboundAction where
  | relay (txId amount signedPower : Nat) | withdraw (wdId amount signedPower : Nat)
  | executeDelayed (id : Nat) | adminSetPaused (flag : Bool) | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

/-- Verbatim SGN `+2/3` signing power quorum (`Signers.sol:103, 120`). -/
def quorumReached (totalPower signedPower : Nat) : Bool := signedPower ≥ (totalPower * 2) / 3 + 1

/-- Verbatim epoch volume cap update (`VolumeControl.sol:29-48`). -/
def updateVolume (s : CBridgeWorld) (amount : Nat) : RuntimeResult (Nat × Nat) :=
  if s.epochLength == 0 || s.epochVolumeCap == 0 then .ok (s.epochVolume, s.lastOpTimestamp)
  else
    let epochStart := (s.now / s.epochLength) * s.epochLength
    let vol := if s.lastOpTimestamp < epochStart then amount else s.epochVolume + amount
    if vol > s.epochVolumeCap then .error (.Revert "volume exceeds cap") else .ok (vol, s.now)

/-- Shared delay-queue vs immediate payout (`Bridge.sol:148-154`, `Pool.sol:103-109`, `DelayedTransfer.sol:37-51`). -/
def settleOutbound (s : CBridgeWorld) (id amount : Nat) : RuntimeResult CBridgeWorld :=
  match updateVolume s amount with
  | .error e => .error e
  | .ok (newVol, newTs) =>
      if s.delayThreshold > 0 && amount > s.delayThreshold then
        if s.delayedTimestamp id != 0 then .error (.Revert "delayed transfer already exists")
        else if s.now == 0 then .error (.Revert "zero timestamp")
        else .ok { s with
          epochVolume := newVol, lastOpTimestamp := newTs
          delayedAmount := fun x => if x == id then amount else s.delayedAmount x
          delayedTimestamp := fun x => if x == id then s.now else s.delayedTimestamp x }
      else if s.poolEscrowBal < amount then .error .InsufficientBalance
      else .ok { s with
        epochVolume := newVol, lastOpTimestamp := newTs
        poolEscrowBal := s.poolEscrowBal - amount, accountedLiq := s.accountedLiq - amount }

/-- Raw inbound subsystem: `Bridge.send` (`:59-70, 96-115`) & `Pool.addLiquidity` (`:59-64`).
    No balance-before/after FoT guard (`Bridge.sol:49, 68`, `Pool.sol:55, 62`). -/
def stepInbound (s : CBridgeWorld) (act : InboundAction) : RuntimeResult CBridgeWorld :=
  match act with
  | .send txId amount =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if amount == 0 then .error (.Revert "amount too small")
      else if s.transfers txId then .error (.Revert "transfer exists")
      else .ok { s with
        poolEscrowBal := s.poolEscrowBal + deliveredAmount s.token amount
        accountedLiq  := s.accountedLiq + amount
        transfers     := fun id => if id == txId then true else s.transfers id }
  | .addLiquidity amount =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if amount == 0 then .error (.Revert "amount too small")
      else .ok { s with
        poolEscrowBal := s.poolEscrowBal + deliveredAmount s.token amount
        accountedLiq  := s.accountedLiq + amount }

/-- Raw outbound & governance subsystem: `Bridge.relay` (`:125-165`), `Pool.withdraw` (`:87-111`),
    `Pool.executeDelayedTransfer` (`:113-116`, `DelayedTransfer.sol:54-61`), & `Pauser.pause/unpause` (`:23-29`). -/
def stepOutbound (s : CBridgeWorld) (act : OutboundAction) : RuntimeResult CBridgeWorld :=
  match act with
  | .relay txId amount signedPower =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if !quorumReached s.totalSignerPower signedPower then .error (.Revert "quorum not reached")
      else if s.transfers txId then .error (.Revert "transfer exists")
      else settleOutbound { s with transfers := fun id => if id == txId then true else s.transfers id } txId amount
  | .withdraw wdId amount signedPower =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if !quorumReached s.totalSignerPower signedPower then .error (.Revert "quorum not reached")
      else if s.withdraws wdId then .error (.Revert "withdraw already succeeded")
      else settleOutbound { s with withdraws := fun id => if id == wdId then true else s.withdraws id } wdId amount
  | .executeDelayed id =>
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.delayedTimestamp id == 0 then .error (.Revert "delayed transfer not exist")
      else if !(s.now > s.delayedTimestamp id + s.delayPeriod) then .error (.Revert "delayed transfer still locked")
      else
        let amt := s.delayedAmount id
        if s.poolEscrowBal < amt then .error .InsufficientBalance
        else .ok { s with
          delayedAmount := fun x => if x == id then 0 else s.delayedAmount x
          delayedTimestamp := fun x => if x == id then 0 else s.delayedTimestamp x
          poolEscrowBal := s.poolEscrowBal - amt, accountedLiq := s.accountedLiq - amt }
  | .adminSetPaused flag => .ok { s with paused := flag }
  | .advanceTime dt      => .ok { s with now := s.now + dt }

/-- Global Celer cBridge pool solvency & epoch volume-cap invariant under `isSafeErc20`. -/
def CBridgeGlobalInv (s : CBridgeWorld) : Prop :=
  isSafeErc20 s.token ∧ s.poolEscrowBal ≥ s.accountedLiq ∧
  (s.epochLength > 0 → s.epochVolumeCap > 0 → s.epochVolume ≤ s.epochVolumeCap)

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α}
    {v : α} (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem updateVolume_preserves_cap (s : CBridgeWorld) (amount newVol newTs : Nat)
    (hUpd : updateVolume s amount = .ok (newVol, newTs)) :
    s.epochLength > 0 → s.epochVolumeCap > 0 → newVol ≤ s.epochVolumeCap := by
  intro hLen hPos; unfold updateVolume at hUpd
  have hNZ : (s.epochLength == 0 || s.epochVolumeCap == 0) = false := by
    simp [Nat.ne_of_gt hLen, Nat.ne_of_gt hPos]
  rw [hNZ] at hUpd; simp only [Bool.false_eq_true, ↓reduceIte] at hUpd
  rcases ite_err_eq_ok hUpd with ⟨hLe, hEq⟩
  injection hEq with hPair; injection hPair with hV _; subst hV; omega

theorem settleOutbound_preserves_inv (s : CBridgeWorld) (id amount : Nat) (s' : CBridgeWorld)
    (hInv : CBridgeGlobalInv s) (hStep : settleOutbound s id amount = .ok s') : CBridgeGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, _⟩; unfold settleOutbound at hStep
  cases hVol : updateVolume s amount with
  | error e => simp [hVol] at hStep
  | ok pair =>
    rcases pair with ⟨newVol, newTs⟩; simp only [hVol] at hStep
    have hCap' := updateVolume_preserves_cap s amount newVol newTs hVol
    by_cases hDel : (s.delayThreshold > 0 && amount > s.delayThreshold) = true
    · simp only [hDel, ↓reduceIte] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCap'⟩
    · simp only [hDel] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; refine ⟨hSafe, ?_, hCap'⟩; dsimp; omega

theorem stepInbound_preserves_inv (s : CBridgeWorld) (act : InboundAction) (s' : CBridgeWorld)
    (hInv : CBridgeGlobalInv s) (hStep : stepInbound s act = .ok s') : CBridgeGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hCap⟩
  cases act with
  | send txId amount =>
    simp only [stepInbound] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    injection hStep with hEq; subst hEq; have hDeliv := safeErc20_exact_delivery s.token amount hSafe
    refine ⟨hSafe, ?_, hCap⟩; dsimp; omega
  | addLiquidity amount =>
    simp only [stepInbound] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    have hDeliv := safeErc20_exact_delivery s.token amount hSafe; refine ⟨hSafe, ?_, hCap⟩; dsimp; omega
theorem stepOutbound_preserves_inv (s : CBridgeWorld) (act : OutboundAction) (s' : CBridgeWorld)
    (hInv : CBridgeGlobalInv s) (hStep : stepOutbound s act = .ok s') : CBridgeGlobalInv s' := by
  rcases hInv with ⟨hSafe, hSolv, hCap⟩
  cases act with
  | relay txId amount signedPower =>
    simp only [stepOutbound] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    exact settleOutbound_preserves_inv _ txId amount s' (by exact ⟨hSafe, hSolv, hCap⟩) hStep
  | withdraw wdId amount signedPower =>
    simp only [stepOutbound] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    exact settleOutbound_preserves_inv _ wdId amount s' (by exact ⟨hSafe, hSolv, hCap⟩) hStep
  | executeDelayed id =>
    simp only [stepOutbound] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    refine ⟨hSafe, ?_, hCap⟩; dsimp; omega
  | adminSetPaused flag =>
    simp only [stepOutbound] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCap⟩
  | advanceTime dt =>
    simp only [stepOutbound] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSafe, hSolv, hCap⟩

theorem relay_cannot_replay (s : CBridgeWorld) (txId amount signedPower : Nat)
    (hSeen : s.transfers txId = true) :
    ∀ s', stepOutbound s (.relay txId amount signedPower) ≠ .ok s' := by
  intro s' hOk; simp only [stepOutbound] at hOk
  rcases ite_err_eq_ok hOk with ⟨_, hOk⟩; rcases ite_err_eq_ok hOk with ⟨_, hOk⟩
  rcases ite_err_eq_ok hOk with ⟨hNotSeen, _⟩; exact hNotSeen hSeen

/-- **Theorem 1 (Replay Protection, Epoch Volume Cap & Pool Solvency — Wrapper-Free 2-Way Composition)**:
    Under arbitrary interleavings of `stepInbound` and `stepOutbound`, for any `isSafeErc20` asset:
    (1) `poolEscrowBal ≥ accountedLiq`, (2) `epochVolume ≤ epochVolumeCap` (`VolumeControl.sol:45`), and
    (3) any seen `transfers[txId]` unconditionally reverts on `relay` replay (`Bridge.sol:146`). -/
theorem celer_cbridge_solvency_cap_replay_inductive (init : CBridgeWorld → Prop)
    (hInit : ∀ s, init s → CBridgeGlobalInv s) :
    ∀ s, Reachable (compose2 init stepInbound stepOutbound) s →
      isSafeErc20 s.token ∧ s.poolEscrowBal ≥ s.accountedLiq ∧
      (s.epochLength > 0 → s.epochVolumeCap > 0 → s.epochVolume ≤ s.epochVolumeCap) ∧
      (∀ txId amt sp s', s.transfers txId = true → stepOutbound s (.relay txId amt sp) ≠ .ok s') := by
  intro s hReach
  have hInv := compose2_inductive_invariant init CBridgeGlobalInv
    stepInbound stepOutbound hInit stepInbound_preserves_inv stepOutbound_preserves_inv s hReach
  exact ⟨hInv.1, hInv.2.1, hInv.2.2, fun id amt sp s' hSeen => relay_cannot_replay s id amt sp hSeen s'⟩

def witnessCBridgeInit : CBridgeWorld :=
  { poolEscrowBal := 0, accountedLiq := 0, transfers := fun _ => false, withdraws := fun _ => false
    delayedAmount := fun _ => 0, delayedTimestamp := fun _ => 0, delayThreshold := 300, delayPeriod := 60
    epochLength := 3600, epochVolume := 0, epochVolumeCap := 500, lastOpTimestamp := 0
    totalSignerPower := 100, paused := false, now := 100, token := specWeth }

def specFotToken : TokenSpec := { tokenAddr := Evm.Vm.addr 0xF077, flags := { feeBps := 500 } }

/-- **Theorem 2 (Counterexample — Quorum, DelayThreshold, EpochVolumeCap, Pause & FoT Escrow Shortfall)**:
    Demonstrates SGN `+2/3` quorum revert (`Signers.sol:103, 125`), `delayThreshold`/`delayPeriod` lock
    (`DelayedTransfer.sol:57`), `epochVolumeCap` revert (`VolumeControl.sol:45`), `Pauser.pause()` halt
    (`Pool.sol:113`), and unguarded 5% FoT escrow shortfall (`Bridge.sol:49, 68`: `950 < 1000`). -/
theorem counterexample_celer_cbridge_seams :
    ∃ s1 sDel sLock sUnlock sPaused sFot,
      CBridgeGlobalInv witnessCBridgeInit ∧
      stepInbound witnessCBridgeInit (.send 1 1000) = .ok s1 ∧
      stepOutbound s1 (.relay 2 400 66) = .error (.Revert "quorum not reached") ∧
      stepOutbound s1 (.relay 2 400 67) = .ok sDel ∧
      stepOutbound sDel (.relay 3 200 67) = .error (.Revert "volume exceeds cap") ∧
      stepOutbound sDel (.advanceTime 60) = .ok sLock ∧
      stepOutbound sLock (.executeDelayed 2) = .error (.Revert "delayed transfer still locked") ∧
      stepOutbound sLock (.advanceTime 1) = .ok sUnlock ∧
      stepOutbound sUnlock (.adminSetPaused true) = .ok sPaused ∧
      stepOutbound sPaused (.executeDelayed 2) = .error (.Revert "Pausable: paused") ∧
      stepInbound { witnessCBridgeInit with token := specFotToken } (.send 1 1000) = .ok sFot ∧
      sFot.poolEscrowBal = 950 ∧ sFot.accountedLiq = 1000 ∧ sFot.poolEscrowBal < sFot.accountedLiq := by
  let s1 : CBridgeWorld := { witnessCBridgeInit with
    poolEscrowBal := 1000, accountedLiq := 1000
    transfers := fun id => if id == 1 then true else witnessCBridgeInit.transfers id }
  let sDel : CBridgeWorld := { s1 with
    transfers := fun id => if id == 2 then true else s1.transfers id, epochVolume := 400, lastOpTimestamp := 100
    delayedAmount := fun id => if id == 2 then 400 else s1.delayedAmount id
    delayedTimestamp := fun id => if id == 2 then 100 else s1.delayedTimestamp id }
  let sLock : CBridgeWorld := { sDel with now := 160 }
  let sUnlock : CBridgeWorld := { sLock with now := 161 }
  let sPaused : CBridgeWorld := { sUnlock with paused := true }
  let sFot : CBridgeWorld := { witnessCBridgeInit with
    token := specFotToken, poolEscrowBal := 950, accountedLiq := 1000
    transfers := fun id => if id == 1 then true else witnessCBridgeInit.transfers id }
  refine ⟨s1, sDel, sLock, sUnlock, sPaused, sFot,
    ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl 0, fun _ _ => Nat.zero_le 500⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, by decide⟩ <;>
    simp [s1, sDel, sLock, sUnlock, sPaused, sFot, witnessCBridgeInit, specWeth, specFotToken,
          stepInbound, stepOutbound, settleOutbound, updateVolume, quorumReached, deliveredAmount]

end Evm.Protocols.CelerCBridge
