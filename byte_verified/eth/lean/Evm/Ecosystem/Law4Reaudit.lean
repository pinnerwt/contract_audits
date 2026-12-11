/-
  Evm/Ecosystem/Law4Reaudit.lean — Formal Law IV (`NoFreeOption` / `EPO-9`) Re-Audit
  of Existing EVM Lean 4 Protocol Models:

  Refutes Law IV (`¬ NoFreeOption`) via concrete `FreeOptionWitness` directly over the
  RAW transition functions already modeled in:
    1. `Lagoon`   (`Evm/Protocols/Lagoon/Global.lean`)   — `requestRedeem` + 0-penalty `cancelRequestRedeem`
    2. `Mellow`   (`Evm/Protocols/Mellow/Global.lean`)   — `registerWithdrawal` + 0-penalty `cancelWithdrawal`
    3. `Benqi`    (`Evm/Protocols/Benqi/Global.lean`)    — `requestUnlock` + 0-penalty `cancelUnlock` during `redeemPeriod`
    4. `RibbonV2` (`Evm/Protocols/RibbonV2/Global.lean`) — `depositFor` + 0-penalty `withdrawInstantly` AFTER `commitAndClose`

  And proves Law IV (`NoFreeOption`) via Theorem IV.1 (`noFreeOption_of_irrevocable`) for:
    5. `Ethena`   (`Evm/Protocols/Ethena/Global.lean`)   — irrevocable `cooldownShares` (no cancel path)
-/

import Evm.Ecosystem.FirstPrinciples
import Evm.Protocols.Lagoon.Global
import Evm.Protocols.Mellow.Global
import Evm.Protocols.Benqi.Global
import Evm.Protocols.RibbonV2.Global
import Evm.Protocols.Ethena.Global

namespace Evm.Ecosystem.Law4Reaudit

open Evm.Vm Evm.Runtime Evm.Ecosystem.FirstPrinciples

def ATTACKER_ADDR : Address := 999
def stdAsset : Evm.Protocols.Erc20.TokenSpec := { tokenAddr := addr 0xA0B8, flags := {} }

/-- Helper for clean monadic trace checks without nested `match` ambiguity. -/
def isOk {α : Type} : RuntimeResult α → Bool
  | .ok _    => true
  | .error _ => false

def mapOr {α β : Type} (r : RuntimeResult α) (f : α → β) (d : β) : β :=
  match r with | .ok x => f x | .error _ => d

/-! ### 1. Lagoon (`Evm/Protocols/Lagoon/Global.lean`) — `¬ NoFreeOption` -/
namespace LagoonLaw4
open Evm.Protocols.Lagoon

abbrev LAction := Action2 UserAsyncAction CuratorOracleAction

def s0 : LagoonWorld := {
  totalAssets := 100, totalShares := 100,
  pendingDepositAssets := 0, pendingRedeemShares := 0,
  vaultHeldShares := 0, vaultLiquidAssets := 0, safeCustodyBal := 100,
  epochId := 2, lastSettledEpoch := 0, valuationOracle := none,
  settledAssetsSnap := 0, settledSharesSnap := 0,
  userShares := fun u => match u with | .attacker => 60 | .alice => 40 | _ => 0,
  userRedeemReq := fun _ => 0, userRedeemEpoch := fun _ => 0, userClaimableRedeem := fun _ => 0,
  asset := stdAsset
}

def stepL (s : LagoonWorld) : LAction → RuntimeResult LagoonWorld
  | .a u => stepUserAsync s u
  | .b c => stepCuratorOracle s c

def isPermL : LAction → Prop
  | .a (.requestRedeem .attacker _)    => True
  | .a (.cancelRequestRedeem .attacker) => True
  | .a (.claimRedeem .attacker)        => True
  | _                                  => False

def mtmL (extPrice100 : Nat) (s : LagoonWorld) : Int :=
  let sharesHeld := s.userShares .attacker + s.userRedeemReq .attacker
  let settledCash :=
    if s.userRedeemEpoch .attacker ≤ s.lastSettledEpoch && s.userClaimableRedeem .attacker > 0 then
      convertToAssets (s.userClaimableRedeem .attacker) s.settledAssetsSnap s.settledSharesSnap
    else 0
  Int.ofNat (sharesHeld * extPrice100 + settledCash * 100)

def lagoonMkt : AsyncMarket LagoonWorld LAction Nat := {
  sys := { init := fun s => s = s0, step := stepL }
  isPermissionless := isPermL
  isPending := fun _ s => s.userRedeemReq .attacker > 0
  mtmValue := fun _ p s => mtmL p s
}

private def aSub : LAction := .a (.requestRedeem .attacker 60)
private def aUpd : LAction := .b (.updateNewTotalAssets 120)
private def aSet : LAction := .b (.settleRedeem 120)
private def aCan : LAction := .a (.cancelRequestRedeem .attacker)

theorem lagoon_refutes_law4_noFreeOption : ¬ NoFreeOption lagoonMkt ATTACKER_ADDR := by
  have h1 : isOk (stepL s0 aSub) = true := rfl
  have h2 : isOk (stepL s0 aSub >>= fun sp => stepL sp aUpd) = true := rfl
  have h3 : isOk (stepL s0 aSub >>= fun sp => stepL sp aUpd >>= fun su => stepL su aSet) = true := rfl
  have h4 : isOk (stepL s0 aSub >>= fun sp => stepL sp aCan) = true := rfl
  have hp : mapOr (stepL s0 aSub) (fun s => s.userRedeemReq .attacker) 0 = 60 := rfl
  have hu : mapOr (stepL s0 aSub >>= fun sp => stepL sp aUpd >>= fun su => stepL su aSet) (mtmL 100) 0 = 7100 := rfl
  have hc : mapOr (stepL s0 aSub >>= fun sp => stepL sp aCan) (fun s => s.userRedeemReq .attacker) 1 = 0 := rfl
  have hl : mapOr (stepL s0 aSub >>= fun sp => stepL sp aCan) (mtmL 120) 0 = 7200 := rfl
  have h0 : mtmL 100 s0 = 6000 := rfl
  cases hSub : stepL s0 aSub with
  | error _ => rw [hSub] at h1; cases h1
  | ok sPend =>
    cases hUpd : stepL sPend aUpd with
    | error _ => simp [hSub, hUpd, Bind.bind, Except.bind, isOk] at h2
    | ok sUpd =>
      cases hSet : stepL sUpd aSet with
      | error _ => simp [hSub, hUpd, hSet, Bind.bind, Except.bind, isOk] at h3
      | ok sExec =>
        cases hCan : stepL sPend aCan with
        | error _ => simp [hSub, hCan, Bind.bind, Except.bind, isOk] at h4
        | ok sAbort =>
          simp [hSub, mapOr] at hp
          simp [hSub, hUpd, hSet, Bind.bind, Except.bind, mapOr] at hu
          simp [hSub, hCan, Bind.bind, Except.bind, mapOr] at hc hl
          apply not_noFreeOption_of_witness
          exact {
            s₀ := s0, s_pend := sPend, s_exec := sExec, s_abort := sAbort
            p₀ := 100, p_good := 100, p_bad := 120
            hReach0 := Reachable.init rfl
            hSubmit := AsyncReachablePerm.step (a := aSub) AsyncReachablePerm.refl trivial hSub
            hPend := by dsimp only [lagoonMkt]; omega
            hExec := ReachableFrom.step (a := aSet) (ReachableFrom.step (a := aUpd) ReachableFrom.refl hUpd) hSet
            hUpside := by dsimp only [lagoonMkt]; omega
            hAbort := AsyncReachablePerm.step (a := aCan) AsyncReachablePerm.refl trivial hCan
            hCleared := by dsimp only [lagoonMkt]; omega
            hNoLoss := by dsimp only [lagoonMkt]; omega
          }

end LagoonLaw4

/-! ### 2. Mellow (`Evm/Protocols/Mellow/Global.lean`) — `¬ NoFreeOption` -/
namespace MellowLaw4
open Evm.Protocols.Mellow

abbrev MAction := Action2 UserAction CuratorAction

def s0 : MellowWorld := {
  totalSupply := 100, underlyingBal := 100, delegatedOut := 0,
  pendingWithdrawShares := 0, feeD9 := 0,
  transfersLocked := false, depositLocked := false,
  userShares := fun u => match u with | .attacker => 60 | .bob => 40 | _ => 0,
  userPending := fun _ => 0,
  asset := stdAsset
}

def stepM (s : MellowWorld) : MAction → RuntimeResult MellowWorld
  | .a u => stepUser s u
  | .b c => stepCurator s c

def isPermM : MAction → Prop
  | .a (.registerWithdrawal .attacker _) => True
  | .a (.cancelWithdrawal .attacker)     => True
  | _                                    => False

def mtmM (extPrice100 : Nat) (s : MellowWorld) : Int :=
  let sharesHeld := s.userShares .attacker + s.userPending .attacker
  let cashOut := 100 - s.underlyingBal
  Int.ofNat (sharesHeld * extPrice100 + cashOut * 100)

def mellowMkt : AsyncMarket MellowWorld MAction Nat := {
  sys := { init := fun s => s = s0, step := stepM }
  isPermissionless := isPermM
  isPending := fun _ s => s.userPending .attacker > 0
  mtmValue := fun _ p s => mtmM p s
}

private def aSub : MAction := .a (.registerWithdrawal .attacker 60)
private def aExe : MAction := .b (.processWithdrawal .attacker 0)
private def aCan : MAction := .a (.cancelWithdrawal .attacker)

theorem mellow_refutes_law4_noFreeOption : ¬ NoFreeOption mellowMkt ATTACKER_ADDR := by
  have h1 : isOk (stepM s0 aSub) = true := rfl
  have h2 : isOk (stepM s0 aSub >>= fun sp => stepM sp aExe) = true := rfl
  have h3 : isOk (stepM s0 aSub >>= fun sp => stepM sp aCan) = true := rfl
  have hp : mapOr (stepM s0 aSub) (fun s => s.userPending .attacker) 0 = 60 := rfl
  have hu : mapOr (stepM s0 aSub >>= fun sp => stepM sp aExe) (mtmM 80) 0 = 6000 := rfl
  have hc : mapOr (stepM s0 aSub >>= fun sp => stepM sp aCan) (fun s => s.userPending .attacker) 1 = 0 := rfl
  have hl : mapOr (stepM s0 aSub >>= fun sp => stepM sp aCan) (mtmM 120) 0 = 7200 := rfl
  have h0 : mtmM 80 s0 = 4800 := rfl
  cases hSub : stepM s0 aSub with
  | error _ => rw [hSub] at h1; cases h1
  | ok sPend =>
    cases hExe : stepM sPend aExe with
    | error _ => simp [hSub, hExe, Bind.bind, Except.bind, isOk] at h2
    | ok sExec =>
      cases hCan : stepM sPend aCan with
      | error _ => simp [hSub, hCan, Bind.bind, Except.bind, isOk] at h3
      | ok sAbort =>
        simp [hSub, mapOr] at hp
        simp [hSub, hExe, Bind.bind, Except.bind, mapOr] at hu
        simp [hSub, hCan, Bind.bind, Except.bind, mapOr] at hc hl
        apply not_noFreeOption_of_witness
        exact {
          s₀ := s0, s_pend := sPend, s_exec := sExec, s_abort := sAbort
          p₀ := 80, p_good := 80, p_bad := 120
          hReach0 := Reachable.init rfl
          hSubmit := AsyncReachablePerm.step (a := aSub) AsyncReachablePerm.refl trivial hSub
          hPend := by dsimp only [mellowMkt]; omega
          hExec := ReachableFrom.step (a := aExe) ReachableFrom.refl hExe
          hUpside := by dsimp only [mellowMkt]; omega
          hAbort := AsyncReachablePerm.step (a := aCan) AsyncReachablePerm.refl trivial hCan
          hCleared := by dsimp only [mellowMkt]; omega
          hNoLoss := by dsimp only [mellowMkt]; omega
        }

end MellowLaw4

/-! ### 3. Benqi (`Evm/Protocols/Benqi/Global.lean`) — `¬ NoFreeOption` -/
namespace BenqiLaw4
open Evm.Protocols.Benqi

abbrev BAction := Action2 UserAction AdminAction

def s0 : BenqiWorld := {
  totalPooledAvax := 100, totalShares := 100,
  totalPooledAvaxCap := 10000, cooldownPeriod := 100, redeemPeriod := 50,
  lastExchangeRate := WAD, paused := false, mintingPaused := false,
  shares := fun u => match u with | .alice => 50 | .bob => 50 | _ => 0,
  sharesInCustody := fun _ => 0, pendingUnlock := fun _ => none
}

def stepB (s : BenqiWorld) : BAction → RuntimeResult BenqiWorld
  | .a u => stepUser s u
  | .b a => stepAdmin s a

def isPermB : BAction → Prop
  | .a (.requestUnlock .alice _ _) => True
  | .a (.cancelUnlock .alice _)    => True
  | .a (.redeem .alice _ _)        => True
  | _                              => False

def mtmB (extPrice100 : Nat) (s : BenqiWorld) : Int :=
  let sh := s.shares .alice + s.sharesInCustody .alice
  let avaxOut := 100 - s.totalPooledAvax
  Int.ofNat (sh * extPrice100 + avaxOut * 100)

def benqiMkt : AsyncMarket BenqiWorld BAction Nat := {
  sys := { init := fun s => s = s0, step := stepB }
  isPermissionless := isPermB
  isPending := fun _ s => (s.pendingUnlock .alice).isSome = true
  mtmValue := fun _ p s => mtmB p s
}

private def aSub : BAction := .a (.requestUnlock .alice 50 100)
private def aExe : BAction := .a (.redeem .alice WAD 220)
private def aCan : BAction := .a (.cancelUnlock .alice 220)

theorem benqi_refutes_law4_noFreeOption : ¬ NoFreeOption benqiMkt ATTACKER_ADDR := by
  have h1 : isOk (stepB s0 aSub) = true := rfl
  have h2 : isOk (stepB s0 aSub >>= fun sp => stepB sp aExe) = true := rfl
  have h3 : isOk (stepB s0 aSub >>= fun sp => stepB sp aCan) = true := rfl
  have hp : mapOr (stepB s0 aSub) (fun s => (s.pendingUnlock .alice).isSome) false = true := rfl
  have hu : mapOr (stepB s0 aSub >>= fun sp => stepB sp aExe) (mtmB 80) 0 = 5000 := rfl
  have hc : mapOr (stepB s0 aSub >>= fun sp => stepB sp aCan) (fun s => (s.pendingUnlock .alice).isSome) true = false := rfl
  have hl : mapOr (stepB s0 aSub >>= fun sp => stepB sp aCan) (mtmB 120) 0 = 6000 := rfl
  have h0 : mtmB 80 s0 = 4000 := rfl
  cases hSub : stepB s0 aSub with
  | error _ => rw [hSub] at h1; cases h1
  | ok sPend =>
    cases hExe : stepB sPend aExe with
    | error _ => simp [hSub, hExe, Bind.bind, Except.bind, isOk] at h2
    | ok sExec =>
      cases hCan : stepB sPend aCan with
      | error _ => simp [hSub, hCan, Bind.bind, Except.bind, isOk] at h3
      | ok sAbort =>
        simp [hSub, mapOr] at hp
        simp [hSub, hExe, Bind.bind, Except.bind, mapOr] at hu
        simp [hSub, hCan, Bind.bind, Except.bind, mapOr] at hc hl
        apply not_noFreeOption_of_witness
        exact {
          s₀ := s0, s_pend := sPend, s_exec := sExec, s_abort := sAbort
          p₀ := 80, p_good := 80, p_bad := 120
          hReach0 := Reachable.init rfl
          hSubmit := AsyncReachablePerm.step (a := aSub) AsyncReachablePerm.refl trivial hSub
          hPend := hp
          hExec := ReachableFrom.step (a := aExe) ReachableFrom.refl hExe
          hUpside := by dsimp only [benqiMkt]; omega
          hAbort := AsyncReachablePerm.step (a := aCan) AsyncReachablePerm.refl trivial hCan
          hCleared := by dsimp only [benqiMkt]; rw [hc]; decide
          hNoLoss := by dsimp only [benqiMkt]; omega
        }

end BenqiLaw4

/-! ### 4. RibbonV2 (`Evm/Protocols/RibbonV2/Global.lean`) — `¬ NoFreeOption` -/
namespace RibbonV2Law4
open Evm.Protocols.RibbonV2

abbrev RAction := Action2 UserAction KeeperAction

def s0 : RibbonV2World := {
  round := 1, idleBalance := 0, lockedAmount := 100,
  lastLockedAmount := 100, totalPending := 0,
  queuedWithdrawShares := 0, currentQueuedWithdrawShares := 0,
  lastQueuedWithdrawAmount := 0, totalSupply := 100,
  vaultHeldShares := 0,
  userShares := fun u => match u with | .alice => 100 | _ => 0,
  pendingRound := fun _ => 0, pendingAmount := fun _ => 0, unredeemedShares := fun _ => 0,
  withdrawRound := fun _ => 0, withdrawShares := fun _ => 0,
  roundPps := fun _ => SHARE_SCALE, nextOptionReady := false,
  cap := 1000, minimumSupply := 1,
  performanceFee := 0, managementFee := 0,
  asset := stdAsset
}

def stepR (s : RibbonV2World) : RAction → RuntimeResult RibbonV2World
  | .a u => stepUser s u
  | .b k => stepKeeper s k

def isPermR : RAction → Prop
  | .a (.depositFor .attacker _)       => True
  | .a (.withdrawInstantly .attacker _) => True
  | .a (.redeem .attacker _)           => True
  | _                                  => False

def mtmR (extPrice100 : Nat) (s : RibbonV2World) : Int :=
  if s.round == 1 then
    Int.ofNat (50 * 100)
  else
    let sh := s.userShares .attacker + owedShares s .attacker
    Int.ofNat (sh * extPrice100)

def ribbonMkt : AsyncMarket RibbonV2World RAction Nat := {
  sys := { init := fun s => s = s0, step := stepR }
  isPermissionless := isPermR
  isPending := fun _ s => pendingInRound s .attacker > 0
  mtmValue := fun _ p s => mtmR p s
}

private def aSub   : RAction := .a (.depositFor .attacker 50)
private def aClose : RAction := .b (.commitAndClose 100)
private def aLoss  : RAction := .b (.commitAndClose 60)
private def aRoll  : RAction := .b .rollToNextOption
private def aCan   : RAction := .a (.withdrawInstantly .attacker 50)

/-- Even AFTER `commitAndClose 60` lands on-chain and reveals an ITM loss,
    `s.round` remains `1`, so `withdrawInstantly` STILL refunds 100% with 0 penalty! -/
theorem ribbon_cancel_still_open_after_commitAndClose :
    mapOr (stepR s0 aSub >>= fun sp => stepR sp aLoss >>= fun sL => stepR sL aCan)
      (fun sAb => pendingInRound sAb .attacker == 0) false = true := by
  decide

theorem ribbonv2_refutes_law4_noFreeOption : ¬ NoFreeOption ribbonMkt ATTACKER_ADDR := by
  have h1 : isOk (stepR s0 aSub) = true := by decide
  have h2 : isOk (stepR s0 aSub >>= fun sp => stepR sp aClose) = true := by decide
  have h3 : isOk (stepR s0 aSub >>= fun sp => stepR sp aClose >>= fun sc => stepR sc aRoll) = true := by decide
  have h4 : isOk (stepR s0 aSub >>= fun sp => stepR sp aCan) = true := by decide
  have hp : mapOr (stepR s0 aSub) (fun s => pendingInRound s .attacker) 0 = 50 := by decide
  have hu : mapOr (stepR s0 aSub >>= fun sp => stepR sp aClose >>= fun sc => stepR sc aRoll) (mtmR 120) 0 = 6000 := by decide
  have hc : mapOr (stepR s0 aSub >>= fun sp => stepR sp aCan) (fun s => pendingInRound s .attacker) 1 = 0 := by decide
  have hl : mapOr (stepR s0 aSub >>= fun sp => stepR sp aCan) (mtmR 80) 0 = 5000 := by decide
  have h0 : mtmR 100 s0 = 5000 := rfl
  cases hSub : stepR s0 aSub with
  | error _ => rw [hSub] at h1; cases h1
  | ok sPend =>
    cases hCl : stepR sPend aClose with
    | error _ => simp [hSub, hCl, Bind.bind, Except.bind, isOk] at h2
    | ok sCl =>
      cases hRl : stepR sCl aRoll with
      | error _ => simp [hSub, hCl, hRl, Bind.bind, Except.bind, isOk] at h3
      | ok sExec =>
        cases hCan : stepR sPend aCan with
        | error _ => simp [hSub, hCan, Bind.bind, Except.bind, isOk] at h4
        | ok sAbort =>
          simp [hSub, mapOr] at hp
          simp [hSub, hCl, hRl, Bind.bind, Except.bind, mapOr] at hu
          simp [hSub, hCan, Bind.bind, Except.bind, mapOr] at hc hl
          apply not_noFreeOption_of_witness
          exact {
            s₀ := s0, s_pend := sPend, s_exec := sExec, s_abort := sAbort
            p₀ := 100, p_good := 120, p_bad := 80
            hReach0 := Reachable.init rfl
            hSubmit := AsyncReachablePerm.step (a := aSub) AsyncReachablePerm.refl trivial hSub
            hPend := by dsimp only [ribbonMkt]; omega
            hExec := ReachableFrom.step (a := aRoll) (ReachableFrom.step (a := aClose) ReachableFrom.refl hCl) hRl
            hUpside := by dsimp only [ribbonMkt]; omega
            hAbort := AsyncReachablePerm.step (a := aCan) AsyncReachablePerm.refl trivial hCan
            hCleared := by dsimp only [ribbonMkt]; omega
            hNoLoss := by dsimp only [ribbonMkt]; omega
          }

end RibbonV2Law4

/-! ### 5. Positive Contrast: Ethena (`Evm/Protocols/Ethena/Global.lean`) — `NoFreeOption` Proved via Theorem IV.1 -/
namespace EthenaLaw4
open Evm.Protocols.Ethena

abbrev EAction := Action2 UserAction AdminAction

def isPermDuringCooldown (attacker : Address) : EAction → Prop
  | .a (.deposit _ _ _)        => True
  | .a (.redeem _ _ _)         => True
  | .a (.cooldownShares _ _)   => True
  | .a (.unstake cal)          => cal = attacker
  | .a (.transfer _ _ _)       => True
  | .a (.advanceTime _)        => False
  | .b _                       => False

def stepE (s : EthenaWorld) : EAction → RuntimeResult EthenaWorld
  | .a u => stepUser s u
  | .b a => stepAdmin s a

def ethenaMkt (init : EthenaWorld → Prop) (attacker : Address)
    (mtm : Address → Nat → EthenaWorld → Int) : AsyncMarket EthenaWorld EAction Nat := {
  sys := { init := init, step := stepE }
  isPermissionless := isPermDuringCooldown attacker
  isPending := fun u s => s.cooldownDuration > 0 ∧ s.cooldownAmount u > 0 ∧ s.blockTimestamp < s.cooldownEnd u
  mtmValue := mtm
}

/-- **THEOREM 5 (Positive Law IV Proof)**: Ethena's `sUSDe` cooldown satisfies Law IV (`NoFreeOption`)
    during the cooldown window via `noFreeOption_of_irrevocable` (zero cancel path exists). -/
theorem ethena_satisfies_law4_noFreeOption (init : EthenaWorld → Prop) (attacker : Address)
    (mtm : Address → Nat → EthenaWorld → Int) :
    NoFreeOption (ethenaMkt init attacker mtm) attacker := by
  apply noFreeOption_of_irrevocable (ethenaMkt init attacker mtm) (fun _ => True) attacker
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
  intro s a s' _ hPend hPerm hStep
  rcases hPend with ⟨hDurPos, hAmtPos, hBeforeEnd⟩
  cases a with
  | b _ => exact False.elim hPerm
  | a ua =>
      cases ua with
      | advanceTime _ => exact False.elim hPerm
      | deposit caller receiver assets =>
          simp only [ethenaMkt, stepE, stepUser] at hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          cases hStep
          exact ⟨hDurPos, hAmtPos, hBeforeEnd⟩
      | redeem caller receiver shareAmt =>
          simp only [ethenaMkt, stepE, stepUser] at hStep
          have hNe : (s.cooldownDuration != 0) = true := by
            cases hcd : s.cooldownDuration with | zero => omega | succ _ => rfl
          simp [hNe] at hStep
      | cooldownShares caller shareAmt =>
          simp only [ethenaMkt, stepE, stepUser] at hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          cases hStep
          refine ⟨hDurPos, ?_, ?_⟩
          · dsimp only; by_cases hc : attacker = caller
            · subst hc; simp; omega
            · have hBeq : (attacker == caller) = false := beq_false_of_ne hc
              simp [hBeq]; exact hAmtPos
          · dsimp only; by_cases hc : attacker = caller
            · subst hc; simp [debitShares]; omega
            · have hBeq : (attacker == caller) = false := beq_false_of_ne hc
              simp [hBeq, debitShares]; exact hBeforeEnd
      | unstake caller =>
          simp only [ethenaMkt, stepE, stepUser] at hStep
          have hCal : caller = attacker := hPerm
          subst hCal
          have hLt : s.blockTimestamp < s.cooldownEnd caller ∧ ¬ s.cooldownDuration = 0 :=
            ⟨hBeforeEnd, by omega⟩
          simp [hLt] at hStep
      | transfer sender to amount =>
          simp only [ethenaMkt, stepE, stepUser] at hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          split at hStep
          · cases hStep; exact ⟨hDurPos, hAmtPos, hBeforeEnd⟩
          · cases hStep; exact ⟨hDurPos, hAmtPos, hBeforeEnd⟩

end EthenaLaw4

end Evm.Ecosystem.Law4Reaudit
