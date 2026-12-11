/-
  Solana/Protocols/GmxSolana/Law4NoFreeOption.lean — Formal Law IV (`NoFreeOption` / `SPO-9`)
  Re-Audit of GMX Solana (`PerpsGlobal.lean`):

    1. `gmx_solana_refutes_law4_noFreeOption`:
       Directly over the RAW `stepCreateOrder`, `stepIncreasePosition`, and `stepCloseOrder`
       from `PerpsGlobal.lean`, constructs a concrete `FreeOptionWitness` refuting Law IV
       (`¬ NoFreeOption gmxAsyncMarket ATTACKER_PK`), formally reproducing the Dec 5–6, 2026
       `$832k` market-order cancel loophole ("heads you win, tails you cancel").

    2. `gmx_solana_fixed_satisfies_law4_noFreeOption`:
       Models GMX's post-incident fix (disabling owner cancellation on `.pending` market orders)
       and proves `NoFreeOption` via Theorem IV.1 (`noFreeOption_of_irrevocable`).
-/

import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.GmxSolana.PerpsGlobal

namespace Solana.Protocols.GmxSolana.Law4

open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples
open Solana.Protocols.GmxSolana.Perps

def STORE_AUTH  : Pubkey := 10
def KEEPER_PK   : Pubkey := 20
def ATTACKER_PK : Pubkey := 30
def COLL_MINT   : Pubkey := 40
def MKT_VAULT   : Pubkey := 50
def ATK_ATA     : Pubkey := 60
def ORD_ESCROW  : Pubkey := 70

/-- Unified action type wrapping RAW `PerpsGlobal` transitions (zero artificial guards). -/
inductive GmxPerpAction where
  | createOrder (mktIdx ordIdx : Nat) (ownerPk srcPk escrowPk : Pubkey) (collDelta sizeDelta : Nat)
  | increasePosition (ordIdx posIdx : Nat) (caller : Pubkey) (indexPrice : Price) (feePool feeRecv : Nat)
  | closeOrder (ordIdx : Nat) (caller dstPk mintPk : Pubkey)

def toRuntime {α : Type} : Except GmxError α → RuntimeResult α
  | .ok v    => .ok v
  | .error _ => .error (.ProgramError 1)

def stepGmxRaw (s : PerpsState) : GmxPerpAction → RuntimeResult PerpsState
  | .createOrder m o ow src esc c sz => toRuntime (stepCreateOrder s m o ow src esc c sz)
  | .increasePosition o p cal pr fp fr => toRuntime (stepIncreasePosition s o p cal pr fp fr)
  | .closeOrder o cal dst mt => toRuntime (stepCloseOrder s o cal dst mt)

/-- Permissionless actions available to the unprivileged trader (`ATTACKER_PK`). -/
def isPermGmx : GmxPerpAction → Prop
  | .createOrder _ _ ow _ _ _ _   => ow = ATTACKER_PK
  | .closeOrder _ cal _ _         => cal = ATTACKER_PK
  | .increasePosition _ _ _ _ _ _ => False

/-- Initial reachable state `s₀`: attacker holds `1000` USDC in `ATK_ATA`, empty long position. -/
def initTokens : TokenState := {
  codeDigest := 1
  features := FeatureSet.v3
  mints := fun pk =>
    if pk = COLL_MINT then
      some { programKind := .splToken, mintAuthority := some STORE_AUTH, freezeAuthority := none,
             supply := 100000, decimals := 6, isInitialized := true, extensions := {} }
    else none
  accounts := fun pk =>
    if pk = MKT_VAULT then
      some { programKind := .splToken, mint := COLL_MINT, owner := STORE_AUTH, amount := 50000, state := .initialized }
    else if pk = ATK_ATA then
      some { programKind := .splToken, mint := COLL_MINT, owner := ATTACKER_PK, amount := 1000, state := .initialized }
    else if pk = ORD_ESCROW then
      some { programKind := .splToken, mint := COLL_MINT, owner := ORD_ESCROW, amount := 0, state := .initialized }
    else none
}

def s0 : PerpsState := {
  storeAuth := STORE_AUTH
  orderKeeper := KEEPER_PK
  markets := fun i =>
    if i = 0 then
      some { collateralMint := COLL_MINT, vault := MKT_VAULT, poolAmount := 50000,
             claimableFeePool := 0, collateralSum := 0, openInterestUsd := 0,
             openInterestTokens := 0, cumBorrowingFactor := 0, fundingFeePerSize := 0 }
    else none
  positions := fun i =>
    if i = 0 then
      some { owner := ATTACKER_PK, marketIdx := 0, isLong := true,
             sizeInUsd := 0, sizeInTokens := 0, collateralAmount := 0,
             borrowingFactor := 0, fundingFeePerSize := 0 }
    else none
  orders := fun _ => none
  tokens := initTokens
}

/-- Mark-to-market equity of `ATTACKER_PK` at external spot price `extPrice : Nat`:
    liquid ATA balance + escrowed pending collateral + open long position equity
    (`collateral + sizeInTokens * extPrice - sizeInUsd`). -/
def attackerMtm (extPrice : Nat) (s : PerpsState) : Int :=
  let liquid : Int := match s.tokens.accounts ATK_ATA with | some a => Int.ofNat a.amount | none => 0
  let escrowed : Int := match s.orders 0 with
    | some o => if o.state = .pending then Int.ofNat o.collateralDelta else 0
    | none => 0
  let posEq : Int := match s.positions 0 with
    | some p => Int.ofNat p.collateralAmount + Int.ofNat (p.sizeInTokens * extPrice) - Int.ofNat p.sizeInUsd
    | none => 0
  liquid + escrowed + posEq

def hasPendingOrder (_ : Pubkey) (s : PerpsState) : Prop :=
  ∃ o, s.orders 0 = some o ∧ o.owner = ATTACKER_PK ∧ o.state = .pending

def gmxAsyncMarket : AsyncMarket PerpsState GmxPerpAction Nat := {
  sys := { init := fun s => s = s0, step := stepGmxRaw }
  isPermissionless := isPermGmx
  isPending := hasPendingOrder
  mtmValue := fun _ extPrice s => attackerMtm extPrice s
}

private def aSubmit : GmxPerpAction :=
  .createOrder 0 0 ATTACKER_PK ATK_ATA ORD_ESCROW 1000 10000

private def aKeeperFill : GmxPerpAction :=
  .increasePosition 0 0 KEEPER_PK ⟨100, 100⟩ 5 5

private def aCancel : GmxPerpAction :=
  .closeOrder 0 ATTACKER_PK ATK_ATA COLL_MINT

private def isOk {α : Type} : RuntimeResult α → Bool
  | .ok _    => true
  | .error _ => false

private def mapOr {α β : Type} (r : RuntimeResult α) (f : α → β) (d : β) : β :=
  match r with | .ok x => f x | .error _ => d

/--
  **THEOREM 1 (GMX Solana Law IV Refutation — Dec 5–6, 2026 `$832k` Free Option)**:
  Over the verbatim `PerpsGlobal` transitions:
    - Entry at `p₀ = 100`: `mtm = 1000` (10x long market order submitted via `stepCreateOrder`).
    - Good move (`p_good = 105`): keeper executes at lagging oracle `100` (`fee = 10`) → `mtm = 1490` (`+490`).
    - Bad move (`p_bad = 95`): owner calls `stepCloseOrder` while `.pending` → `mtm = 1000` (`0` loss).
  Refutes `Solana.Ecosystem.FirstPrinciples.NoFreeOption`.
-/
theorem gmx_solana_refutes_law4_noFreeOption :
    ¬ NoFreeOption gmxAsyncMarket ATTACKER_PK := by
  have h1 : isOk (stepGmxRaw s0 aSubmit) = true := rfl
  have h2 : isOk (stepGmxRaw s0 aSubmit >>= fun sp => stepGmxRaw sp aKeeperFill) = true := rfl
  have h3 : isOk (stepGmxRaw s0 aSubmit >>= fun sp => stepGmxRaw sp aCancel) = true := rfl
  have hp : mapOr (stepGmxRaw s0 aSubmit) (fun s => s.orders 0) none =
      some ⟨ATTACKER_PK, 0, ORD_ESCROW, .pending, 1000, 10000, 0⟩ := rfl
  have hu : mapOr (stepGmxRaw s0 aSubmit >>= fun sp => stepGmxRaw sp aKeeperFill) (attackerMtm 105) 0 = 1490 := rfl
  have hc : mapOr (stepGmxRaw s0 aSubmit >>= fun sp => stepGmxRaw sp aCancel) (fun s => s.orders 0) none = none := rfl
  have hl : mapOr (stepGmxRaw s0 aSubmit >>= fun sp => stepGmxRaw sp aCancel) (attackerMtm 95) 0 = 1000 := rfl
  have h0 : attackerMtm 100 s0 = 1000 := rfl
  cases hSub : stepGmxRaw s0 aSubmit with
  | error _ => rw [hSub] at h1; cases h1
  | ok sPend =>
    cases hFill : stepGmxRaw sPend aKeeperFill with
    | error _ => simp [hSub, hFill, Bind.bind, Except.bind, isOk] at h2
    | ok sExec =>
      cases hCan : stepGmxRaw sPend aCancel with
      | error _ => simp [hSub, hCan, Bind.bind, Except.bind, isOk] at h3
      | ok sAbort =>
        simp [hSub, mapOr] at hp
        simp [hSub, hFill, Bind.bind, Except.bind, mapOr] at hu
        simp [hSub, hCan, Bind.bind, Except.bind, mapOr] at hc hl
        apply not_noFreeOption_of_witness
        exact {
          s₀ := s0, s_pend := sPend, s_exec := sExec, s_abort := sAbort
          p₀ := 100, p_good := 105, p_bad := 95
          hReach0 := Reachable.init rfl
          hSubmit := AsyncReachablePerm.step (a := aSubmit) AsyncReachablePerm.refl rfl hSub
          hPend := ⟨_, hp, rfl, rfl⟩
          hExec := ReachableFrom.step (a := aKeeperFill) ReachableFrom.refl hFill
          hUpside := by dsimp only [gmxAsyncMarket]; omega
          hAbort := AsyncReachablePerm.step (a := aCancel) AsyncReachablePerm.refl rfl hCan
          hCleared := by rintro ⟨o, hEq, _, _⟩; rw [hc] at hEq; cases hEq
          hNoLoss := by dsimp only [gmxAsyncMarket]; omega
        }

/-! ### Post-Incident Fix: Disabling Owner Cancel on `.pending` Market Orders Satisfies Law IV -/

/-- Patched `stepCloseOrder` reflecting GMX's fix: pending market orders are non-cancellable by owner. -/
def stepCloseOrderFixed (s : PerpsState) (ordIdx : Nat) (caller dstPk mintPk : Pubkey) :
    Except GmxError PerpsState :=
  match s.orders ordIdx with
  | none => .error .accountNotFound
  | some o =>
    if o.state = .pending then .error .invalidOrderState
    else stepCloseOrder s ordIdx caller dstPk mintPk

def stepGmxFixed (s : PerpsState) : GmxPerpAction → RuntimeResult PerpsState
  | .createOrder m o ow src esc c sz => toRuntime (stepCreateOrder s m o ow src esc c sz)
  | .increasePosition o p cal pr fp fr => toRuntime (stepIncreasePosition s o p cal pr fp fr)
  | .closeOrder o cal dst mt => toRuntime (stepCloseOrderFixed s o cal dst mt)

def gmxFixedAsyncMarket : AsyncMarket PerpsState GmxPerpAction Nat := {
  sys := { init := fun s => s = s0, step := stepGmxFixed }
  isPermissionless := isPermGmx
  isPending := hasPendingOrder
  mtmValue := fun _ extPrice s => attackerMtm extPrice s
}

private theorem toRuntime_eq_ok {α : Type} {x : Except GmxError α} {v : α}
    (h : toRuntime x = .ok v) : x = .ok v := by
  cases x with | error _ => cases h | ok y => cases h; rfl

/--
  **THEOREM 2 (GMX Fix Verified via Theorem IV.1 `noFreeOption_of_irrevocable`)**:
  Once owner cancellation on `.pending` market orders is disabled (`stepCloseOrderFixed`),
  Law IV (`NoFreeOption`) holds unconditionally across arbitrary price realizations.
-/
theorem gmx_solana_fixed_satisfies_law4_noFreeOption :
    NoFreeOption gmxFixedAsyncMarket ATTACKER_PK := by
  apply noFreeOption_of_irrevocable gmxFixedAsyncMarket (fun _ => True) ATTACKER_PK
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
  intro s a s' _ hPend hPerm hStep
  rcases hPend with ⟨o, ho, hOwn, hSt⟩
  cases a with
  | increasePosition _ _ _ _ _ _ => exact False.elim hPerm
  | createOrder mktIdx ordIdx ow src esc coll sz =>
      have hOk := toRuntime_eq_ok hStep
      unfold stepCreateOrder at hOk
      cases hm : s.markets mktIdx with | none => rw [hm] at hOk; cases hOk | some m =>
      rw [hm] at hOk; dsimp only at hOk
      obtain ⟨hOrdNone, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases hmint : s.tokens.mints m.collateralMint with | none => rw [hmint] at hOk; cases hOk | some mint =>
      rw [hmint] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases ht : transferChecked s.tokens .splToken src m.collateralMint esc ow true coll mint.decimals with
      | error _ => rw [ht] at hOk; cases hOk
      | ok out =>
          rw [ht] at hOk; dsimp only at hOk; cases hOk
          have hNe : ordIdx ≠ 0 := by
            intro hEq; subst hEq; simp [ho] at hOrdNone
          refine ⟨o, ?_, hOwn, hSt⟩
          simp [PerpsState.setOrder, Ne.symm hNe, ho]
  | closeOrder ordIdx cal dst mt =>
      have hOk := toRuntime_eq_ok hStep
      unfold stepCloseOrderFixed at hOk
      cases hOrd : s.orders ordIdx with | none => rw [hOrd] at hOk; cases hOk | some o2 =>
      rw [hOrd] at hOk; dsimp only at hOk
      obtain ⟨hNotPend, hOk⟩ := ite_err_eq_ok hOk
      have hNe : ordIdx ≠ 0 := by
        intro hEq; subst hEq; rw [ho] at hOrd; cases hOrd; exact hNotPend hSt
      unfold stepCloseOrder at hOk
      rw [hOrd] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases ha : s.tokens.accounts o2.escrow with | none => rw [ha] at hOk; cases hOk | some e =>
      cases hmi : s.tokens.mints mt with | none => rw [ha, hmi] at hOk; cases hOk | some mint =>
      rw [ha, hmi] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      cases ht : transferChecked s.tokens .splToken o2.escrow mt dst o2.escrow true e.amount mint.decimals with
      | error _ => rw [ht] at hOk; cases hOk
      | ok out =>
          rw [ht] at hOk; dsimp only at hOk; cases hOk
          refine ⟨o, ?_, hOwn, hSt⟩
          simp [Ne.symm hNe, ho]

end Solana.Protocols.GmxSolana.Law4
