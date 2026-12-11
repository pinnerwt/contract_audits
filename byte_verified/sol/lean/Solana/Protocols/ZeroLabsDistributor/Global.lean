/-
  Solana/Protocols/ZeroLabsDistributor/Global.lean — First-Principles Formal Verification
  of 00labs Merkle Distributor (`DiS3nNjFVMieMgmiQFm6wgJL7nevk4NrhXKLbtEH1Z2R`, Huma / Fluid).
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.ZeroLabsDistributor
open Solana.Runtime Solana.Ecosystem.FirstPrinciples
def U64_MAX : Nat := 18_446_744_073_709_551_615
def SECONDS_PER_DAY : Nat := 86_400
def LEAF_PREFIX : UInt8 := 0
def NODE_PREFIX : UInt8 := 1
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {r : RuntimeResult α} {x : α} (h : (if c then .error e else r) = .ok x) : ¬c ∧ r = .ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
/-! ### 1. Exact Vesting, Bonus & Merkle Domain-Separation Math -/
def unlockedAmount (lockedAmount currTs startTs endTs : Nat) : Nat :=
  if currTs ≥ startTs then
    if currTs ≥ endTs then lockedAmount else ((currTs - startTs) * lockedAmount) / (endTs - startTs)
  else 0
def amountWithdrawable (lockedAmount lockedWithdrawn currTs startTs endTs : Nat) : RuntimeResult Nat :=
  let u := unlockedAmount lockedAmount currTs startTs endTs
  if u < lockedWithdrawn then .error (.ProgramError 6015) else .ok (u - lockedWithdrawn)
def maxBonusForClaimant (maxTotalClaim totalBonus unlockedAmt : Nat) : RuntimeResult Nat :=
  if maxTotalClaim < totalBonus then .error (.ProgramError 6015)
  else let denom := maxTotalClaim - totalBonus
       if denom == 0 then .error (.ProgramError 6015) else .ok ((unlockedAmt * totalBonus) / denom)
def bonusForClaimant (maxTotalClaim totalBonus vestDur actPoint currPoint unlockedAmt : Nat) : RuntimeResult Nat :=
  match maxBonusForClaimant maxTotalClaim totalBonus unlockedAmt with
  | .error e => .error e
  | .ok maxBonus =>
    if vestDur + actPoint > U64_MAX then .error (.ProgramError 6015)
    else if currPoint ≥ actPoint then
      if currPoint ≥ vestDur + actPoint then .ok maxBonus else .ok (((currPoint - actPoint) * maxBonus) / vestDur)
    else .ok 0
private theorem mul_div_le_of_le {a b c : Nat} (hc : c > 0) (hab : a ≤ c) : (a * b) / c ≤ b := by
  have h1 : a * b ≤ c * b := Nat.mul_le_mul_right b hab
  have h2 : a * b < c * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h3 := Nat.div_lt_of_lt_mul h2; omega
theorem unlockedAmount_le_locked (L t s e : Nat) : unlockedAmount L t s e ≤ L := by
  unfold unlockedAmount; split
  · split; · exact Nat.le_refl _
    · exact mul_div_le_of_le (by omega) (by omega)
  · exact Nat.zero_le _
theorem unlockedAmount_mono {L t₁ t₂ s e : Nat} (hse : s < e) (hle : t₁ ≤ t₂) :
    unlockedAmount L t₁ s e ≤ unlockedAmount L t₂ s e := by
  unfold unlockedAmount; split
  · split
    · simp [show t₂ ≥ s by omega, show t₂ ≥ e by omega]
    · simp only [show t₂ ≥ s by omega, ↓reduceIte]; split
      · exact mul_div_le_of_le (by omega) (by omega)
      · exact Nat.div_le_div_right (Nat.mul_le_mul_right L (by omega))
  · exact Nat.zero_le _
theorem unlockedAmount_at_end {L t s e : Nat} (hse : s ≤ e) (hte : t ≥ e) : unlockedAmount L t s e = L := by
  unfold unlockedAmount; simp [Nat.le_trans hse hte, hte]
theorem bonusForClaimant_le_max {M B D A C U mb b : Nat}
    (hMax : maxBonusForClaimant M B U = .ok mb) (hBon : bonusForClaimant M B D A C U = .ok b) : b ≤ mb := by
  unfold bonusForClaimant at hBon; rw [hMax] at hBon; dsimp only at hBon
  obtain ⟨_, hBon⟩ := ite_err_eq_ok hBon; split at hBon
  · split at hBon
    · injection hBon with hb; subst hb; exact Nat.le_refl _
    · injection hBon with hb; subst hb; exact mul_div_le_of_le (by omega) (by omega)
  · injection hBon with hb; subst hb; exact Nat.zero_le _
theorem maxBonus_le_totalBonus {M B U mb : Nat} (hU : U ≤ M - B)
    (hMax : maxBonusForClaimant M B U = .ok mb) : mb ≤ B := by
  unfold maxBonusForClaimant at hMax; obtain ⟨_, hMax⟩ := ite_err_eq_ok hMax
  obtain ⟨hne, hMax⟩ := ite_err_eq_ok hMax; injection hMax with hmb; subst hmb
  simp at hne; exact mul_div_le_of_le (by omega) hU
/-- Merkle second-preimage domain separation (`new_claim.rs:22,118` vs `verify/src/lib.rs:15,18`). -/
theorem merkle_domain_separation (leafHash nodeA nodeB : List UInt8) :
    (LEAF_PREFIX :: leafHash) ≠ (NODE_PREFIX :: (nodeA ++ nodeB)) := by
  intro h; have hHead := (List.cons.inj h).1; simp [LEAF_PREFIX, NODE_PREFIX] at hHead
/-! ### 2. Protocol State & 1:1 Verbatim Transition System -/
structure DistributorState where
  initialized          : Bool
  clawedBack           : Bool
  closable             : Bool
  claimExists          : Bool
  claimClosable        : Bool
  admin                : Pubkey
  operator             : Pubkey
  clawbackReceiver     : Pubkey
  tokenVault           : Pubkey
  claimAdmin           : Pubkey
  vaultBal             : Nat
  maxTotalClaim        : Nat
  totalBonus           : Nat
  bonusVestingDuration : Nat
  totalClaimedBonus    : Nat
  maxNumNodes          : Nat
  totalAmountClaimed   : Nat
  numNodesClaimed      : Nat
  startTs              : Nat
  endTs                : Nat
  clawbackStartTs      : Nat
  activationPoint      : Nat
  currTs               : Nat
  claimType            : Nat
  userAllocUnlocked    : Nat
  userAllocLocked      : Nat
  otherAllocTotal      : Nat
  claimUnlocked        : Nat
  claimBonus           : Nat
  claimLocked          : Nat
  claimLockedWithdrawn : Nat
  userBal              : Nat
  clawbackBal          : Nat
  otherBal             : Nat
  deriving DecidableEq, Repr
inductive DistributorAction where
  | newDistributor (admin op clawbackRcv vault : Pubkey)
      (totalClaim totalBonus vestDur maxNodes startTs endTs clawbackTs actPt claimType : Nat) (closable : Bool)
  | newClaim (opSigner : Option Pubkey) (toVaultSelf : Bool)
  | claimLocked (opSigner : Option Pubkey) (toVaultSelf : Bool)
  | clawback
  | setClawbackReceiver (signer newRcv : Pubkey)
  | setAdmin (signer newAdmin : Pubkey)
  | setOperator (signer newOp : Pubkey)
  | setActivationPoint (signer : Pubkey) (newActPt : Nat)
  | closeClaimStatus (signer : Pubkey)
  | closeDistributor (signer : Pubkey)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
def authorizeClaim (s : DistributorState) (opSigner : Option Pubkey) : RuntimeResult Unit :=
  if s.claimType != 0 && s.claimType != 1 then .error (.ProgramError 6024)
  else if s.claimType == 1 then
    match opSigner with
    | none => .error (.ProgramError 6023)
    | some op => if op != s.operator then .error (.ProgramError 6023) else .ok ()
  else .ok ()
/-- 1:1 verbatim transition function for all 10 instructions of `merkle-distributor`. -/
def stepDistributor (s : DistributorState) (act : DistributorAction) : RuntimeResult DistributorState :=
  match act with
  | .newDistributor admin op clawbackRcv vault totalClaim totalBonus vestDur maxNodes
      startTs endTs clawbackTs actPt claimType closable =>
    if s.initialized then .error (.ProgramError 2000) else if totalClaim + totalBonus > U64_MAX then .error (.ProgramError 6015)
    else if startTs ≥ endTs then .error (.ProgramError 6016) else if clawbackTs ≤ endTs then .error (.ProgramError 6007)
    else if startTs ≤ s.currTs then .error (.ProgramError 6017) else if clawbackTs < endTs + SECONDS_PER_DAY then .error (.ProgramError 6010)
    else if claimType > 3 then .error (.ProgramError 6022)
    else .ok { s with
      initialized := true, admin := admin, operator := op, clawbackReceiver := clawbackRcv, tokenVault := vault,
      maxTotalClaim := totalClaim + totalBonus, totalBonus := totalBonus, bonusVestingDuration := vestDur,
      totalClaimedBonus := 0, maxNumNodes := maxNodes, totalAmountClaimed := 0, numNodesClaimed := 0,
      startTs := startTs, endTs := endTs, clawbackStartTs := clawbackTs, activationPoint := actPt,
      claimType := claimType, clawedBack := false, closable := closable, claimExists := false }
  | .newClaim opSigner toVaultSelf => -- `new_claim.rs:83-188`
    if !s.initialized then .error (.ProgramError 3012) else if s.claimExists then .error (.ProgramError 2000)
    else if s.clawedBack then .error (.ProgramError 6014) else match authorizeClaim s opSigner with
    | .error e => .error e
    | .ok () =>
      if s.currTs < s.activationPoint then .error (.ProgramError 6019) else if s.numNodesClaimed + 1 > U64_MAX then .error (.ProgramError 6015)
      else if s.numNodesClaimed + 1 > s.maxNumNodes then .error (.ProgramError 6004)
      else match bonusForClaimant s.maxTotalClaim s.totalBonus s.bonusVestingDuration s.activationPoint s.currTs s.userAllocUnlocked with
      | .error e => .error e
      | .ok bonus =>
        let amt := s.userAllocUnlocked + bonus
        if amt > U64_MAX then .error (.ProgramError 6015) else if s.totalAmountClaimed + amt > U64_MAX then .error (.ProgramError 6015)
        else if s.totalClaimedBonus + bonus > U64_MAX then .error (.ProgramError 6015)
        else if s.totalAmountClaimed + amt > s.maxTotalClaim then .error (.ProgramError 6003) else if s.vaultBal < amt then .error (.ProgramError 1)
        else .ok { s with
          numNodesClaimed := s.numNodesClaimed + 1, totalAmountClaimed := s.totalAmountClaimed + amt,
          totalClaimedBonus := s.totalClaimedBonus + bonus, claimExists := true, claimAdmin := s.admin,
          claimClosable := s.closable, claimUnlocked := s.userAllocUnlocked, claimBonus := bonus,
          claimLocked := s.userAllocLocked, claimLockedWithdrawn := 0,
          vaultBal := if toVaultSelf then s.vaultBal else s.vaultBal - amt,
          userBal := if toVaultSelf then s.userBal else s.userBal + amt }
  | .claimLocked opSigner toVaultSelf => -- `claim_locked.rs:63-140`
    if !s.initialized then .error (.ProgramError 3012) else if !s.claimExists then .error (.ProgramError 3012)
    else if s.clawedBack then .error (.ProgramError 6014) else match authorizeClaim s opSigner with
    | .error e => .error e
    | .ok () =>
      if s.currTs < s.activationPoint then .error (.ProgramError 6019)
      else match amountWithdrawable s.claimLocked s.claimLockedWithdrawn s.currTs s.startTs s.endTs with
      | .error e => .error e
      | .ok amt =>
        if amt == 0 then .error (.ProgramError 6000) else if s.claimLockedWithdrawn + amt > U64_MAX then .error (.ProgramError 6015)
        else if s.claimLockedWithdrawn + amt > s.claimLocked then .error (.ProgramError 6003)
        else if s.totalAmountClaimed + amt > U64_MAX then .error (.ProgramError 6015)
        else if s.totalAmountClaimed + amt > s.maxTotalClaim then .error (.ProgramError 6003) else if s.vaultBal < amt then .error (.ProgramError 1)
        else .ok { s with
          claimLockedWithdrawn := s.claimLockedWithdrawn + amt, totalAmountClaimed := s.totalAmountClaimed + amt,
          vaultBal := if toVaultSelf then s.vaultBal else s.vaultBal - amt,
          userBal := if toVaultSelf then s.userBal else s.userBal + amt }
  | .clawback => -- `clawback.rs:42-76`
    if !s.initialized then .error (.ProgramError 3012) else if s.clawedBack then .error (.ProgramError 6009)
    else if s.currTs < s.clawbackStartTs then .error (.ProgramError 6008)
    else
      let selfTx := s.clawbackReceiver == s.tokenVault
      .ok { s with
        clawedBack := true, vaultBal := if selfTx then s.vaultBal else 0,
        clawbackBal := if selfTx then s.clawbackBal else s.clawbackBal + s.vaultBal }
  | .setClawbackReceiver signer newRcv =>
    if !s.initialized then .error (.ProgramError 3012) else if signer != s.admin then .error (.ProgramError 6005)
    else if newRcv == s.clawbackReceiver then .error (.ProgramError 6011) else .ok { s with clawbackReceiver := newRcv }
  | .setAdmin signer newAdmin => -- `set_admin.rs:24-36` (does NOT update `claimStatus.admin`!)
    if !s.initialized then .error (.ProgramError 3012) else if signer != s.admin then .error (.ProgramError 6005)
    else if newAdmin == s.admin then .error (.ProgramError 6012) else .ok { s with admin := newAdmin }
  | .setOperator signer newOp =>
    if !s.initialized then .error (.ProgramError 3012) else if signer != s.admin then .error (.ProgramError 6005)
    else if s.claimType != 1 && s.claimType != 3 then .error (.ProgramError 6024)
    else if newOp == s.operator then .error (.ProgramError 6025) else .ok { s with operator := newOp }
  | .setActivationPoint signer newActPt =>
    if !s.initialized then .error (.ProgramError 3012) else if signer != s.admin then .error (.ProgramError 6005)
    else .ok { s with activationPoint := newActPt }
  | .closeClaimStatus signer => -- `close_claim_status.rs:7-27` (stale `claimAdmin`, no counter reset!)
    if !s.claimExists then .error (.ProgramError 3012) else if signer != s.claimAdmin then .error (.ProgramError 6005)
    else if !s.claimClosable then .error (.ProgramError 6021) else .ok { s with claimExists := false }
  | .closeDistributor signer =>
    if !s.initialized then .error (.ProgramError 3012) else if signer != s.admin then .error (.ProgramError 6005)
    else if !s.closable then .error (.ProgramError 6020)
    else .ok { s with initialized := false, vaultBal := 0, clawbackBal := s.clawbackBal + s.vaultBal }
  | .advanceTime dt => .ok { s with currTs := s.currTs + dt }
/-! ### 3. Production Invariant & Universal First-Principles Laws -/
def userMaxBonus (s : DistributorState) : Nat :=
  if s.maxTotalClaim > s.totalBonus then (s.userAllocUnlocked * s.totalBonus) / (s.maxTotalClaim - s.totalBonus) else 0
def userRemainingEntitlement (s : DistributorState) : Nat :=
  if !s.initialized || s.clawedBack then 0
  else if !s.claimExists then s.userAllocUnlocked + userMaxBonus s + s.userAllocLocked
  else s.claimLocked - s.claimLockedWithdrawn
def ProdInv (s : DistributorState) : Prop :=
  s.initialized = true ∧ s.closable = false ∧ s.claimClosable = false ∧ s.claimType = 0 ∧
  s.startTs < s.endTs ∧ s.endTs + SECONDS_PER_DAY ≤ s.clawbackStartTs ∧
  s.maxTotalClaim > s.totalBonus ∧ s.maxTotalClaim ≤ U64_MAX ∧
  s.bonusVestingDuration + s.activationPoint ≤ U64_MAX ∧
  s.userAllocUnlocked + s.userAllocLocked ≤ s.maxTotalClaim - s.totalBonus ∧
  s.userAllocUnlocked + userMaxBonus s + s.userAllocLocked + s.otherAllocTotal ≤ s.maxTotalClaim ∧
  (s.claimExists = false →
    s.numNodesClaimed + 1 ≤ s.maxNumNodes ∧ s.maxNumNodes ≤ U64_MAX ∧
    s.totalAmountClaimed + s.userAllocUnlocked + userMaxBonus s + s.userAllocLocked ≤ s.maxTotalClaim ∧
    s.totalClaimedBonus + userMaxBonus s ≤ U64_MAX) ∧
  (s.claimExists = true →
    s.claimLocked = s.userAllocLocked ∧ s.claimLockedWithdrawn ≤ s.claimLocked ∧
    s.claimLockedWithdrawn ≤ unlockedAmount s.claimLocked s.currTs s.startTs s.endTs ∧
    s.totalAmountClaimed + (s.claimLocked - s.claimLockedWithdrawn) ≤ s.maxTotalClaim) ∧
  (s.clawedBack = false → s.vaultBal ≥ userRemainingEntitlement s + s.otherAllocTotal)
def isPermAction (a : DistributorAction) : Bool :=
  match a with | .newClaim none _ | .claimLocked none _ | .clawback | .advanceTime _ => true | _ => false
def userNetVal (s : DistributorState) : Nat := s.userBal + userRemainingEntitlement s
def maturedUserClaim (s : DistributorState) : Nat :=
  if !s.initialized || s.clawedBack || s.currTs < s.activationPoint then 0
  else if !s.claimExists then
    match bonusForClaimant s.maxTotalClaim s.totalBonus s.bonusVestingDuration
            s.activationPoint s.currTs s.userAllocUnlocked with
    | .ok b => s.userAllocUnlocked + b | .error _ => 0
  else unlockedAmount s.claimLocked s.currTs s.startTs s.endTs - s.claimLockedWithdrawn
def prodEco : DeFiEcosystem DistributorState DistributorAction := {
  sys := { init := fun s => ProdInv s ∧ s.claimExists = false ∧ s.clawedBack = false
           step := fun s a => if isPermAction a then stepDistributor s a else .error (.ProgramError 6005) }
  isPermissionless := fun a => isPermAction a = true
  netValue         := fun _ s => userNetVal s
  vaultBal         := fun s _ => s.vaultBal
  vaultLiabilities := fun s _ => if !s.initialized || s.clawedBack then 0 else userRemainingEntitlement s + s.otherAllocTotal
  maturedClaim     := fun _ _ s => maturedUserClaim s
  receivedValue    := fun _ s s' => s'.userBal - s.userBal }
private theorem maxBonus_eq_userMaxBonus {s : DistributorState} (hgt : s.maxTotalClaim > s.totalBonus) :
    maxBonusForClaimant s.maxTotalClaim s.totalBonus s.userAllocUnlocked = .ok (userMaxBonus s) := by
  unfold maxBonusForClaimant userMaxBonus
  simp [show ¬(s.maxTotalClaim < s.totalBonus) by omega, show (s.maxTotalClaim - s.totalBonus == 0) = false by simp; omega, hgt]
/-- Core inductive step: every permissionless action preserves `ProdInv` AND never increases `userNetVal`. -/
theorem stepProd_inv_and_noGain (s : DistributorState) (a : DistributorAction) (s' : DistributorState)
    (hInv : ProdInv s) (hOk : prodEco.sys.step s a = .ok s') : ProdInv s' ∧ userNetVal s' ≤ userNetVal s := by
  rcases hInv with ⟨hInit, hClos, hCClos, hCT, hSE, hCB, hMgtB, hMmax, hBdur, hUle, hAllLe, hNoEx, hEx, hSolv⟩
  dsimp only [prodEco] at hOk; split at hOk
  · rename_i hPerm; cases a with
    | newClaim op toSelf =>
      cases op with
      | some _ => cases hPerm
      | none =>
        unfold stepDistributor at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNotEx, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNotCB, hOk⟩ := ite_err_eq_ok hOk
        have hAuth : authorizeClaim s none = .ok () := by unfold authorizeClaim; rw [hCT]; rfl
        rw [hAuth] at hOk; dsimp only at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        cases hBon : bonusForClaimant s.maxTotalClaim s.totalBonus s.bonusVestingDuration s.activationPoint s.currTs s.userAllocUnlocked with
        | error e => rw [hBon] at hOk; cases hOk
        | ok bonus =>
          rw [hBon] at hOk; dsimp only at hOk
          obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
          obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hs'; subst hs'
          have hExF : s.claimExists = false := by revert hNotEx; cases s.claimExists <;> decide
          have hCBF : s.clawedBack = false := by revert hNotCB; cases s.clawedBack <;> decide
          have hBonLe : bonus ≤ userMaxBonus s := bonusForClaimant_le_max (maxBonus_eq_userMaxBonus hMgtB) hBon
          have ⟨_, _, hTotLe, _⟩ := hNoEx hExF; have hSolv0 := hSolv hCBF
          have hEnt0 : userRemainingEntitlement s = s.userAllocUnlocked + userMaxBonus s + s.userAllocLocked := by
            unfold userRemainingEntitlement; simp [hInit, hCBF, hExF]
          have hEnt1 : userRemainingEntitlement { s with
            numNodesClaimed := s.numNodesClaimed + 1, totalAmountClaimed := s.totalAmountClaimed + (s.userAllocUnlocked + bonus),
            totalClaimedBonus := s.totalClaimedBonus + bonus, claimExists := true, claimAdmin := s.admin,
            claimClosable := s.closable, claimUnlocked := s.userAllocUnlocked, claimBonus := bonus,
            claimLocked := s.userAllocLocked, claimLockedWithdrawn := 0,
            vaultBal := if toSelf then s.vaultBal else s.vaultBal - (s.userAllocUnlocked + bonus),
            userBal := if toSelf then s.userBal else s.userBal + (s.userAllocUnlocked + bonus) } = s.userAllocLocked := by
            unfold userRemainingEntitlement; simp [hInit, hCBF]
          constructor
          · refine ⟨hInit, hClos, hClos, hCT, hSE, hCB, hMgtB, hMmax, hBdur, hUle, hAllLe, ?_, ?_, ?_⟩
            · intro h; cases h
            · intro _; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega⟩
            · intro _; rw [hEnt1]; dsimp only; split <;> omega
          · unfold userNetVal; rw [hEnt0, hEnt1]; dsimp only; split <;> omega
    | claimLocked op toSelf =>
      cases op with
      | some _ => cases hPerm
      | none =>
        unfold stepDistributor at hOk
        obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hExT, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNotCB, hOk⟩ := ite_err_eq_ok hOk
        have hAuth : authorizeClaim s none = .ok () := by unfold authorizeClaim; rw [hCT]; rfl
        rw [hAuth] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
        cases hW : amountWithdrawable s.claimLocked s.claimLockedWithdrawn s.currTs s.startTs s.endTs with
        | error e => rw [hW] at hOk; cases hOk
        | ok amt =>
          rw [hW] at hOk; dsimp only at hOk
          obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
          obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
          injection hOk with hs'; subst hs'
          have hExEq : s.claimExists = true := by revert hExT; cases s.claimExists <;> decide
          have hCBF : s.clawedBack = false := by revert hNotCB; cases s.clawedBack <;> decide
          have ⟨hCL, hWLe, _, hTotLe⟩ := hEx hExEq
          unfold amountWithdrawable at hW; obtain ⟨_, hW⟩ := ite_err_eq_ok hW
          injection hW with hAmt; subst hAmt; have hSolv0 := hSolv hCBF
          have hEnt0 : userRemainingEntitlement s = s.claimLocked - s.claimLockedWithdrawn := by
            unfold userRemainingEntitlement; simp [hInit, hCBF, hExEq]
          have hEnt1 : userRemainingEntitlement { s with
            claimLockedWithdrawn := s.claimLockedWithdrawn + (unlockedAmount s.claimLocked s.currTs s.startTs s.endTs - s.claimLockedWithdrawn),
            totalAmountClaimed := s.totalAmountClaimed + (unlockedAmount s.claimLocked s.currTs s.startTs s.endTs - s.claimLockedWithdrawn),
            vaultBal := if toSelf then s.vaultBal else s.vaultBal - (unlockedAmount s.claimLocked s.currTs s.startTs s.endTs - s.claimLockedWithdrawn),
            userBal := if toSelf then s.userBal else s.userBal + (unlockedAmount s.claimLocked s.currTs s.startTs s.endTs - s.claimLockedWithdrawn) }
            = s.claimLocked - unlockedAmount s.claimLocked s.currTs s.startTs s.endTs := by
            unfold userRemainingEntitlement; simp [hInit, hCBF, hExEq]; omega
          have hULeL := unlockedAmount_le_locked s.claimLocked s.currTs s.startTs s.endTs
          constructor
          · refine ⟨hInit, hClos, hCClos, hCT, hSE, hCB, hMgtB, hMmax, hBdur, hUle, hAllLe, ?_, ?_, ?_⟩
            · intro h; dsimp only at h; rw [hExEq] at h; cases h
            · intro _; exact ⟨hCL, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
            · intro _; rw [hEnt1]; dsimp only; split <;> omega
          · unfold userNetVal; rw [hEnt0, hEnt1]; dsimp only; split <;> omega
    | clawback =>
      unfold stepDistributor at hOk
      obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
      injection hOk with hs'; subst hs'
      exact ⟨⟨hInit, hClos, hCClos, hCT, hSE, hCB, hMgtB, hMmax, hBdur, hUle, hAllLe, hNoEx, hEx, fun h => by cases h⟩,
        by unfold userNetVal userRemainingEntitlement; simp⟩
    | advanceTime dt =>
      unfold stepDistributor at hOk; injection hOk with hs'; subst hs'
      have hMono : ∀ h : s.claimExists = true, s.claimLockedWithdrawn ≤ unlockedAmount s.claimLocked (s.currTs + dt) s.startTs s.endTs :=
        fun h => Nat.le_trans (hEx h).2.2.1 (unlockedAmount_mono hSE (Nat.le_add_right s.currTs dt))
      exact ⟨⟨hInit, hClos, hCClos, hCT, hSE, hCB, hMgtB, hMmax, hBdur, hUle, hAllLe,
        hNoEx, fun h => ⟨(hEx h).1, (hEx h).2.1, hMono h, (hEx h).2.2.2⟩, hSolv⟩, Nat.le_refl _⟩
    | _ => cases hPerm
  · cases hOk
/-- **LAW I (`NoRiskFreeExtraction`) — PROVED**. -/
theorem law1_noRiskFreeExtraction (attacker : Pubkey) : NoRiskFreeExtraction prodEco attacker := by
  have hReach : ∀ s, Reachable prodEco.sys s → ProdInv s :=
    inductive_invariant prodEco.sys ProdInv (fun _ h => h.1) (fun s a s' hi hs => (stepProd_inv_and_noGain s a s' hi hs).1)
  exact noRiskFreeExtraction_of_step prodEco ProdInv attacker hReach
    (fun s a s' hi hs => (stepProd_inv_and_noGain s a s' hi hs).1) (fun s a s' hi _ hs => (stepProd_inv_and_noGain s a s' hi hs).2)
/-- **LAW II (`GlobalVaultSolvency`) — PROVED**. -/
theorem law2_globalVaultSolvency : GlobalVaultSolvency prodEco := by
  refine globalVaultSolvency_of_inv prodEco ProdInv (fun _ h => h.1) (fun s a s' hi hs => (stepProd_inv_and_noGain s a s' hi hs).1) ?_
  intro s _ hInv; dsimp only [prodEco]; cases hCB : s.clawedBack
  · simp [hInv.1]; exact hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 hCB
  · simp
/-- **LAW III (`VaultLiveness`) — PROVED** on active (`!clawedBack ∧ currTs ≥ activationPoint`) states. -/
theorem law3_vaultLiveness : VaultLiveness prodEco (fun s => s.clawedBack = false ∧ s.currTs ≥ s.activationPoint) := by
  refine vaultLiveness_of_inv prodEco ProdInv (fun s => s.clawedBack = false ∧ s.currTs ≥ s.activationPoint)
    (fun _ h => h.1) (fun s a s' hi hs => (stepProd_inv_and_noGain s a s' hi hs).1) ?_
  intro s _ _ hInv ⟨hCBF, hAct⟩ hPos
  rcases hInv with ⟨hInit, _, _, hCT, _, _, hMgtB, hMmax, hBdur, _, _, hNoEx, hEx, hSolv⟩
  have hSolv0 := hSolv hCBF; cases hExCase : s.claimExists
  · have ⟨hNodes, hMaxN, hTotLe, hBonU64⟩ := hNoEx hExCase; have hMaxOk := maxBonus_eq_userMaxBonus hMgtB
    have hBonOk : ∃ b, bonusForClaimant s.maxTotalClaim s.totalBonus s.bonusVestingDuration s.activationPoint s.currTs s.userAllocUnlocked = .ok b := by
      unfold bonusForClaimant; rw [hMaxOk]; dsimp only
      simp [show ¬(s.bonusVestingDuration + s.activationPoint > U64_MAX) by omega, hAct]; split <;> exact ⟨_, rfl⟩
    rcases hBonOk with ⟨bonus, hBon⟩
    have hBonLe : bonus ≤ userMaxBonus s := bonusForClaimant_le_max hMaxOk hBon
    have hEnt : userRemainingEntitlement s = s.userAllocUnlocked + userMaxBonus s + s.userAllocLocked := by
      unfold userRemainingEntitlement; simp [hInit, hCBF, hExCase]
    let amt := s.userAllocUnlocked + bonus
    let s' : DistributorState := { s with
      numNodesClaimed := s.numNodesClaimed + 1, totalAmountClaimed := s.totalAmountClaimed + amt,
      totalClaimedBonus := s.totalClaimedBonus + bonus, claimExists := true, claimAdmin := s.admin,
      claimClosable := s.closable, claimUnlocked := s.userAllocUnlocked, claimBonus := bonus,
      claimLocked := s.userAllocLocked, claimLockedWithdrawn := 0, vaultBal := s.vaultBal - amt, userBal := s.userBal + amt }
    refine ⟨.newClaim none false, s', rfl, ?_, ?_⟩
    · dsimp only [prodEco]; simp only [isPermAction, ↓reduceIte]
      unfold stepDistributor; have hAuth : authorizeClaim s none = .ok () := by unfold authorizeClaim; rw [hCT]; rfl
      simp only [hInit, hExCase, hCBF, hAuth, hBon, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      simp [show ¬(s.currTs < s.activationPoint) by omega, show ¬(s.numNodesClaimed + 1 > U64_MAX) by omega,
        show ¬(s.numNodesClaimed + 1 > s.maxNumNodes) by omega, show ¬(s.userAllocUnlocked + bonus > U64_MAX) by omega,
        show ¬(s.totalAmountClaimed + (s.userAllocUnlocked + bonus) > U64_MAX) by omega,
        show ¬(s.totalClaimedBonus + bonus > U64_MAX) by omega,
        show ¬(s.totalAmountClaimed + (s.userAllocUnlocked + bonus) > s.maxTotalClaim) by omega,
        show ¬(s.vaultBal < s.userAllocUnlocked + bonus) by omega, s', amt, hInit, hCBF]
    · dsimp only [prodEco, maturedUserClaim, s', amt]; simp [hInit, hCBF, hExCase, hBon, show ¬(s.currTs < s.activationPoint) by omega]
  · have ⟨_, hWLe, hWLeU, hTotLe⟩ := hEx hExCase; have hULeL := unlockedAmount_le_locked s.claimLocked s.currTs s.startTs s.endTs
    have hEnt : userRemainingEntitlement s = s.claimLocked - s.claimLockedWithdrawn := by
      unfold userRemainingEntitlement; simp [hInit, hCBF, hExCase]
    have hPosW : unlockedAmount s.claimLocked s.currTs s.startTs s.endTs - s.claimLockedWithdrawn > 0 := by
      dsimp only [prodEco, maturedUserClaim] at hPos
      simp [hInit, hCBF, hExCase, show ¬(s.currTs < s.activationPoint) by omega] at hPos; exact hPos
    let amt := unlockedAmount s.claimLocked s.currTs s.startTs s.endTs - s.claimLockedWithdrawn
    have hWOk : amountWithdrawable s.claimLocked s.claimLockedWithdrawn s.currTs s.startTs s.endTs = .ok amt := by
      unfold amountWithdrawable; simp [show ¬(unlockedAmount s.claimLocked s.currTs s.startTs s.endTs < s.claimLockedWithdrawn) by omega, amt]
    let s' : DistributorState := { s with
      claimLockedWithdrawn := s.claimLockedWithdrawn + amt, totalAmountClaimed := s.totalAmountClaimed + amt,
      vaultBal := s.vaultBal - amt, userBal := s.userBal + amt }
    refine ⟨.claimLocked none false, s', rfl, ?_, ?_⟩
    · dsimp only [prodEco]; simp only [isPermAction, ↓reduceIte]
      unfold stepDistributor; have hAuth : authorizeClaim s none = .ok () := by unfold authorizeClaim; rw [hCT]; rfl
      simp only [hInit, hExCase, hCBF, hAuth, hWOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp [show ¬(s.currTs < s.activationPoint) by omega, show (amt == 0) = false by simp; omega,
        show ¬(s.claimLockedWithdrawn + amt > U64_MAX) by omega, show ¬(s.claimLockedWithdrawn + amt > s.claimLocked) by omega,
        show ¬(s.totalAmountClaimed + amt > U64_MAX) by omega, show ¬(s.totalAmountClaimed + amt > s.maxTotalClaim) by omega,
        show ¬(s.vaultBal < amt) by omega, s', hInit, hCBF, hExCase]
    · dsimp only [prodEco, maturedUserClaim, s', amt]; simp [hInit, hCBF, hExCase, show ¬(s.currTs < s.activationPoint) by omega]
/-! ### 4. Concrete Vulnerability Counterexamples (Zero `sorry`, Exact Rust `file:line`) -/
def pkAdminOld : Pubkey := 1
def pkAdminNew : Pubkey := 2
def pkVault : Pubkey := 3
def pkRcv : Pubkey := 4
def closableState0 : DistributorState := {
  initialized := true, admin := pkAdminOld, operator := 0, clawbackReceiver := pkRcv, tokenVault := pkVault,
  vaultBal := 1000, maxTotalClaim := 1000, totalBonus := 0, bonusVestingDuration := 0, totalClaimedBonus := 0,
  maxNumNodes := 2, totalAmountClaimed := 0, numNodesClaimed := 0, startTs := 100, endTs := 200,
  clawbackStartTs := 90_000, activationPoint := 50, currTs := 60, claimType := 0, clawedBack := false, closable := true,
  userAllocUnlocked := 500, userAllocLocked := 0, otherAllocTotal := 500, claimExists := false, claimAdmin := 0,
  claimClosable := false, claimUnlocked := 0, claimBonus := 0, claimLocked := 0, claimLockedWithdrawn := 0,
  userBal := 0, clawbackBal := 0, otherBal := 0 }
theorem counterexample_stale_admin_reclaim_drain :
    ∃ s1 s2 s3 s4,
      stepDistributor closableState0 (.newClaim none false) = .ok s1 ∧
      stepDistributor s1 (.setAdmin pkAdminOld pkAdminNew) = .ok s2 ∧
      stepDistributor s2 (.closeClaimStatus pkAdminNew) = .error (.ProgramError 6005) ∧
      stepDistributor s2 (.closeClaimStatus pkAdminOld) = .ok s3 ∧
      stepDistributor s3 (.newClaim none false) = .ok s4 ∧
      s4.userBal = 1000 ∧ s4.vaultBal = 0 ∧ s4.vaultBal < s4.otherAllocTotal :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem counterexample_clawback_to_vault_permanent_freeze :
    let s0 : DistributorState := { closableState0 with closable := false, clawbackReceiver := pkVault, currTs := 90_000 }
    ∃ s1, stepDistributor s0 .clawback = .ok s1 ∧ s1.clawedBack = true ∧ s1.vaultBal = 1000 ∧
      stepDistributor s1 .clawback = .error (.ProgramError 6009) ∧
      stepDistributor s1 (.newClaim none false) = .error (.ProgramError 6014) := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
theorem counterexample_staking_claimType_deadlock :
    stepDistributor { closableState0 with claimType := 2 } (.newClaim none false) = .error (.ProgramError 6024) := rfl
end Solana.Protocols.ZeroLabsDistributor
