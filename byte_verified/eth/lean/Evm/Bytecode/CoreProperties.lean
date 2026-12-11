/-
  Evm/Bytecode/CoreProperties.lean — The Two Universal EVM Bytecode Security Properties

  Reduces smart contract security directly at the deployed EVM bytecode layer (`eth_getCode`)
  to the two canonical Critical properties:

    1. **`NoFrozenFunds` (Liveness / Exitability, ∀∃ + Bounded Gas)**:
       In every reachable world state `w`, for every user `u` holding a positive claim
       `claim w u > 0` in target contract `target`, there exists a valid transaction `tx`
       signed *only* by `u` (`tx.caller = u ∧ tx.origin = u ∧ tx.to = target`) with bounded
       gas (`tx.gasLimit ≤ maxExitGas`) such that executing the actual deployed bytecode
       `execBytecodeTx cfg w tx` succeeds (`.ok (w', _, _)`) and delivers at least `claim w u`
       (`w'.ethBalance u ≥ w.ethBalance u + claim w u`).

    2. **`NoUnauthorizedTransfer` (Authority Safety, ∀)**:
       In every reachable world state `w`, for every user `u` and every transaction `tx`
       targeting `target` where `tx` is NOT authorized by `u` (`¬ isAuthorized w u tx`),
       executing the actual deployed bytecode `execBytecodeTx cfg w tx = .ok (w', _, _)`
       preserves `u`'s total value (`w'.ethBalance u + claim w' u ≥ w.ethBalance u + claim w u`).
-/

import Evm.Vm.Bytecode

namespace Evm.Bytecode

open Evm.Vm
open Evm.Vm.Bytecode

/-- A bytecode verification target: a deployed contract address, hardfork, claim accounting,
    authority predicate, gas bound, and valid initial world states. -/
structure BytecodeTarget where
  cfg          : HardforkConfig := HardforkConfig.cancun
  target       : Address
  init         : BytecodeWorld → Prop
  claim        : BytecodeWorld → Address → Nat
  isAuthorized : BytecodeWorld → Address → BytecodeTx → Prop
  maxExitGas   : Nat := 300_000

/-- Multi-step reachability of `BytecodeWorld` via arbitrary transactions targeting `T.target`. -/
inductive BcReachable (T : BytecodeTarget) : BytecodeWorld → Prop where
  | init {w} : T.init w → BcReachable T w
  | step {w w' tx ret gasRem} :
      BcReachable T w →
      tx.to = T.target →
      execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) →
      BcReachable T w'

/-- General inductive invariant principle over real EVM bytecode execution. -/
theorem bc_inductive_invariant (T : BytecodeTarget) (Inv : BytecodeWorld → Prop)
    (hInit : ∀ w, T.init w → Inv w)
    (hStep : ∀ w tx w' ret gasRem,
      Inv w → tx.to = T.target → execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) → Inv w') :
    ∀ w, BcReachable T w → Inv w := by
  intro w hR
  induction hR with
  | init h0 => exact hInit _ h0
  | step _ hTo hExec ih => exact hStep _ _ _ _ _ ih hTo hExec

/-! ### Property 1: No Frozen Funds (∀∃ Liveness + Bounded Gas on Raw Bytecode) -/

def NoFrozenFunds (T : BytecodeTarget) : Prop :=
  ∀ w u, BcReachable T w → T.claim w u > 0 →
    ∃ tx w' ret gasRem,
      tx.caller = u ∧ tx.origin = u ∧ tx.to = T.target ∧
      tx.callValue = 0 ∧ tx.gasLimit ≤ T.maxExitGas ∧
      execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) ∧
      w'.ethBalance u ≥ w.ethBalance u + T.claim w u

theorem noFrozenFunds_of_inv (T : BytecodeTarget) (Inv : BytecodeWorld → Prop)
    (hInit : ∀ w, T.init w → Inv w)
    (hStep : ∀ w tx w' ret gasRem,
      Inv w → tx.to = T.target → execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) → Inv w')
    (hExit : ∀ w u, Inv w → T.claim w u > 0 →
      ∃ tx w' ret gasRem,
        tx.caller = u ∧ tx.origin = u ∧ tx.to = T.target ∧
        tx.callValue = 0 ∧ tx.gasLimit ≤ T.maxExitGas ∧
        execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) ∧
        w'.ethBalance u ≥ w.ethBalance u + T.claim w u) :
    NoFrozenFunds T := by
  intro w u hReach hPos
  exact hExit w u (bc_inductive_invariant T Inv hInit hStep w hReach) hPos

/-! ### Property 2: No Unauthorized Funds Transfer (∀ Authority Safety on Raw Bytecode) -/

def NoUnauthorizedTransfer (T : BytecodeTarget) : Prop :=
  ∀ w u tx w' ret gasRem,
    BcReachable T w →
    tx.to = T.target →
    ¬ T.isAuthorized w u tx →
    execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) →
    w'.ethBalance u + T.claim w' u ≥ w.ethBalance u + T.claim w u

theorem noUnauthorizedTransfer_of_inv (T : BytecodeTarget) (Inv : BytecodeWorld → Prop)
    (hInit : ∀ w, T.init w → Inv w)
    (hStep : ∀ w tx w' ret gasRem,
      Inv w → tx.to = T.target → execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) → Inv w')
    (hSafe : ∀ w u tx w' ret gasRem,
      Inv w → tx.to = T.target → ¬ T.isAuthorized w u tx →
      execBytecodeTx T.cfg w tx = .ok (w', ret, gasRem) →
      w'.ethBalance u + T.claim w' u ≥ w.ethBalance u + T.claim w u) :
    NoUnauthorizedTransfer T := by
  intro w u tx w' ret gasRem hReach hTo hUnauth hExec
  exact hSafe w u tx w' ret gasRem (bc_inductive_invariant T Inv hInit hStep w hReach) hTo hUnauth hExec

/-- Combined Bytecode Security Certificate: neither Frozen Funds nor Unauthorized Transfer exists. -/
def BytecodeSecure (T : BytecodeTarget) : Prop :=
  NoFrozenFunds T ∧ NoUnauthorizedTransfer T

/-! ### Versioned Proxy Security (`by proxy address + EIP-1967 implementation version`) -/

/-- A version-pinned proxy target: binds `T.target = pv.proxyAddr` to a specific on-chain
    implementation address `pv.implAddr` stored in `pv.implSlot` (e.g., `EIP1967_IMPL_SLOT`).
    If the proxy is upgraded to a new implementation address, the version predicate
    `matchesProxyVersion w pv` immediately invalidates the old version certificate! -/
structure VersionedProxyTarget where
  base    : BytecodeTarget
  version : ProxyVersion
  hProxy  : base.target = version.proxyAddr := by rfl

/-- Version-pinned `NoFrozenFunds`: holds strictly while `matchesProxyVersion w V.version` holds. -/
def VersionedNoFrozenFunds (V : VersionedProxyTarget) : Prop :=
  ∀ w u, BcReachable V.base w → matchesProxyVersion w V.version → V.base.claim w u > 0 →
    ∃ tx w' ret gasRem,
      tx.caller = u ∧ tx.origin = u ∧ tx.to = V.version.proxyAddr ∧
      tx.callValue = 0 ∧ tx.gasLimit ≤ V.base.maxExitGas ∧
      execBytecodeTx V.base.cfg w tx = .ok (w', ret, gasRem) ∧
      w'.ethBalance u ≥ w.ethBalance u + V.base.claim w u

/-- Version-pinned `NoUnauthorizedTransfer`: holds strictly while `matchesProxyVersion w V.version` holds. -/
def VersionedNoUnauthorizedTransfer (V : VersionedProxyTarget) : Prop :=
  ∀ w u tx w' ret gasRem,
    BcReachable V.base w →
    matchesProxyVersion w V.version →
    tx.to = V.version.proxyAddr →
    ¬ V.base.isAuthorized w u tx →
    execBytecodeTx V.base.cfg w tx = .ok (w', ret, gasRem) →
    w'.ethBalance u + V.base.claim w' u ≥ w.ethBalance u + V.base.claim w u

end Evm.Bytecode
