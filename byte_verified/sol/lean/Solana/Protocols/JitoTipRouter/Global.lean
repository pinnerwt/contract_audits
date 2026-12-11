/-
  Solana/Protocols/JitoTipRouter/Global.lean — First-Principles Formal Verification
  of Jito Tip Router NCN (`jito-tip-router-program` & `jito-tip-router-core`,
  `overflow-checks = true`, `solana-program = 4.0.0`).
  1:1 verbatim formalization of:
    1. Ballot consensus quorum math (`core/src/ballot_box.rs:517-555`) & uniqueness
    2. Base & NCN reward routing math with floor-rounding & DAO/operator remainder sweep
       (`core/src/base_reward_router.rs:210-434`, `core/src/ncn_reward_router.rs:246-438`)
    3. Permissionless distribution & `close_epoch_account` lifecycle
       (`program/src/route_*.rs`, `program/src/distribute_*.rs`, `program/src/close_epoch_account.rs`)
    4. Instantiation of `Solana.Ecosystem.FirstPrinciples` (Laws I, II, III)
    5. Concrete Lean 4 counterexamples (`core/src/epoch_state.rs:140-180`,
       `program/src/close_epoch_account.rs:89,106`, `program/src/distribute_*.rs:83,106,107`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.JitoTipRouter
open Solana.Runtime
open Solana.Ecosystem.FirstPrinciples
def MAX_FEE_BPS : Nat := 10_000
def MIN_EPOCHS_AFTER_CONSENSUS_BEFORE_CLOSE : Nat := 10
def MAX_EPOCHS_AFTER_CONSENSUS_BEFORE_CLOSE : Nat := 100
/-! ### 1. Ballot Consensus Quorum Math (`core/src/ballot_box.rs:517-555`) -/
def reachesQuorum (ballotWeight totalWeight : Nat) : Bool :=
  totalWeight > 0 && ballotWeight * 3 ≥ totalWeight * 2
/-- **Quorum Uniqueness Theorem**: Two disjoint ballots (`w1 + w2 ≤ total`) cannot both reach ≥ 2/3. -/
theorem quorum_unique {w1 w2 total : Nat} (hSum : w1 + w2 ≤ total)
    (h1 : reachesQuorum w1 total = true) (h2 : reachesQuorum w2 total = true) : False := by
  unfold reachesQuorum at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
/-! ### 2. Reward Split & Floor-Rounding Conservation (`base_reward_router.rs`, `ncn_reward_router.rs`) -/
def floorSplit (num den amount : Nat) : Nat :=
  if num == 0 || den == 0 || amount == 0 then 0 else (amount * num) / den

theorem floorSplit_le {num den amount : Nat} (hLe : num ≤ den) :
    floorSplit num den amount ≤ amount := by
  unfold floorSplit; split
  · exact Nat.zero_le _
  · next h =>
    have hDenPos : 0 < den := by simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h; omega
    exact (Nat.div_le_iff_le_mul_add_pred hDenPos).2 (by
      have hMul : amount * num ≤ amount * den := Nat.mul_le_mul_left amount hLe
      have hComm : amount * den = den * amount := Nat.mul_comm amount den; omega)

structure BaseSplit where
  daoReward : Nat
  ncnReward : Nat
  deriving DecidableEq, Repr

/-- Verbatim `BaseRewardRouter::route_reward_pool` (`base_reward_router.rs:230-266`). -/
def computeBaseSplit (daoBps ncnBps amount : Nat) : RuntimeResult BaseSplit :=
  let totalBps := daoBps + ncnBps
  if totalBps = 0 then .error (.ProgramError 8010)
  else if totalBps > MAX_FEE_BPS then .error (.ProgramError 8009)
  else
    let dao0 := floorSplit daoBps totalBps amount
    let ncn0 := floorSplit ncnBps totalBps amount
    if dao0 + ncn0 > amount then .error (.ProgramError 8001)
    else .ok ⟨dao0 + (amount - dao0 - ncn0), ncn0⟩

theorem computeBaseSplit_conserves {daoBps ncnBps amount : Nat} {sp : BaseSplit}
    (h : computeBaseSplit daoBps ncnBps amount = .ok sp) : sp.daoReward + sp.ncnReward = amount := by
  unfold computeBaseSplit at h; dsimp only at h
  repeat (split at h; · cases h)
  injection h with hsp; subst hsp; dsimp only; omega

structure NcnSplit where
  operatorReward : Nat
  vaultReward    : Nat
  deriving DecidableEq, Repr

/-- Verbatim `NcnRewardRouter::route_operator_rewards` + `route_reward_pool` (`ncn_reward_router.rs:266-363`). -/
def computeNcnSplit (opFeeBps vaultWeight opWeight amount : Nat) : RuntimeResult NcnSplit :=
  if opFeeBps > MAX_FEE_BPS then .error (.ProgramError 8009)
  else if vaultWeight > opWeight then .error (.ProgramError 8001)
  else
    let opFee := floorSplit opFeeBps MAX_FEE_BPS amount
    let remAfterOp := amount - opFee
    let vRew := floorSplit vaultWeight opWeight remAfterOp
    .ok ⟨opFee + (remAfterOp - vRew), vRew⟩

theorem computeNcnSplit_conserves {opFeeBps vaultWeight opWeight amount : Nat} {sp : NcnSplit}
    (h : computeNcnSplit opFeeBps vaultWeight opWeight amount = .ok sp) :
    sp.operatorReward + sp.vaultReward = amount := by
  unfold computeNcnSplit at h; dsimp only at h; repeat (split at h; · cases h)
  injection h with hsp; subst hsp; dsimp only
  have hOp : floorSplit opFeeBps MAX_FEE_BPS amount ≤ amount := floorSplit_le (by omega)
  have hV : floorSplit vaultWeight opWeight (amount - floorSplit opFeeBps MAX_FEE_BPS amount) ≤
      amount - floorSplit opFeeBps MAX_FEE_BPS amount := floorSplit_le (by omega)
  omega

/-! ### 3. Full Protocol State & Transition System -/
inductive AcctStatus where
  | dne | created | createdWithReceiver | closed
  deriving DecidableEq, Repr
structure TipRouterState where
  currentEpoch        : Nat
  consensusEpoch      : Option Nat
  epochsBeforeClose   : Nat
  epochStateStatus    : AcctStatus
  weightTableStatus   : AcctStatus
  epochSnapshotStatus : AcctStatus
  ballotBoxStatus     : AcctStatus
  baseRouterStatus    : AcctStatus
  isClosing           : Bool
  epochStateRent      : Nat
  daoFeeBps           : Nat
  ncnFeeBps           : Nat
  operatorFeeBps      : Nat
  vaultWeight         : Nat
  operatorWeight      : Nat
  baseReceiverBal     : Nat
  baseReceiverMinRent : Nat
  baseRewardPool      : Nat
  baseDaoOwed         : Nat
  baseNcnRouteOwed    : Nat
  baseStillRouting    : Bool
  ncnReceiverBal      : Nat
  ncnReceiverMinRent  : Nat
  ncnRewardPool       : Nat
  ncnOperatorOwed     : Nat
  ncnVaultOwed        : Nat
  ncnStillRouting     : Bool
  daoWalletBal        : Nat
  operatorAtaBal      : Nat
  vaultAtaBal         : Nat
  accountPayerBal     : Nat
  solReferralFeeBps   : Nat
  attackerBal         : Nat
  deriving DecidableEq, Repr

def areAllClosed (s : TipRouterState) : Bool :=
  s.weightTableStatus == .closed && s.epochSnapshotStatus == .closed &&
  s.ballotBoxStatus == .closed && s.baseRouterStatus == .closed
def canCloseEpochAccounts (s : TipRouterState) : Bool :=
  match s.consensusEpoch with | none => false | some ce => s.currentEpoch - ce ≥ s.epochsBeforeClose
inductive TipRouterAction where
  | advanceEpoch (delta : Nat) | reachConsensus (ballotWeight totalWeight : Nat)
  | initBaseRewardRouter | depositBaseRewards (amount : Nat) | routeBaseRewards
  | distributeBaseDao | distributeBaseToNcn | routeNcnRewards
  | distributeNcnOperator | distributeNcnVault
  | closeWeightTable | closeEpochSnapshot | closeBallotBox | closeBaseRewardRouter | closeEpochState
  deriving DecidableEq, Repr

def isPermissionlessAction : TipRouterAction → Prop
  | .depositBaseRewards _ => False
  | _                     => True

def stepTipRouter (s : TipRouterState) (a : TipRouterAction) : RuntimeResult TipRouterState :=
  match a with
  | .advanceEpoch delta => .ok { s with currentEpoch := s.currentEpoch + delta }
  | .reachConsensus bw tw =>
      if s.ballotBoxStatus != .created then .error (.ProgramError 8000)
      else if s.consensusEpoch.isSome then .error (.ProgramError 8020)
      else if !reachesQuorum bw tw then .error (.ProgramError 8021)
      else .ok { s with consensusEpoch := some s.currentEpoch }
  | .initBaseRewardRouter =>
      -- `initialize_base_reward_router.rs:27`: `EpochState::load_and_check_is_closing`
      if s.isClosing then .error (.ProgramError 8050)
      else if s.baseRouterStatus != .dne then .error (.ProgramError 8000)
      else if s.accountPayerBal < s.baseReceiverMinRent then .error (.ProgramError 8001)
      else .ok { s with baseRouterStatus := .createdWithReceiver,
                        accountPayerBal := s.accountPayerBal - s.baseReceiverMinRent,
                        baseReceiverBal := s.baseReceiverBal + s.baseReceiverMinRent }
  | .depositBaseRewards amount =>
      if s.baseRouterStatus != .createdWithReceiver then .error (.ProgramError 8000)
      else .ok { s with baseReceiverBal := s.baseReceiverBal + amount }
  | .routeBaseRewards =>
      -- `route_base_rewards.rs:52-72` & `base_reward_router.rs:210-266`
      if s.baseRouterStatus != .createdWithReceiver then .error (.ProgramError 8000)
      else if s.consensusEpoch.isNone then .error (.ProgramError 8021)
      else if s.baseStillRouting then .error (.ProgramError 8030)
      else
        let inTransit := s.baseRewardPool + s.baseDaoOwed + s.baseNcnRouteOwed
        if s.baseReceiverBal < inTransit + s.baseReceiverMinRent then .error (.ProgramError 8001)
        else match computeBaseSplit s.daoFeeBps s.ncnFeeBps
               (s.baseRewardPool + (s.baseReceiverBal - inTransit - s.baseReceiverMinRent)) with
          | .error e => .error e
          | .ok sp => .ok { s with baseRewardPool := 0,
                                   baseDaoOwed := s.baseDaoOwed + sp.daoReward,
                                   baseNcnRouteOwed := s.baseNcnRouteOwed + sp.ncnReward }
  | .distributeBaseDao =>
      -- `distribute_base_rewards.rs:62-110` (unvalidated `referrer_pool_tokens_account`)
      if s.baseRouterStatus != .createdWithReceiver then .error (.ProgramError 8000)
      else if s.baseStillRouting then .error (.ProgramError 8030)
      else if s.baseReceiverBal < s.baseDaoOwed + s.baseReceiverMinRent then .error (.ProgramError 8001)
      else
        let rew := s.baseDaoOwed; let refFee := floorSplit s.solReferralFeeBps MAX_FEE_BPS rew
        .ok { s with baseDaoOwed := 0, baseReceiverBal := s.baseReceiverBal - rew,
                     daoWalletBal := s.daoWalletBal + (rew - refFee), attackerBal := s.attackerBal + refFee }
  | .distributeBaseToNcn =>
      -- `distribute_base_ncn_reward_route.rs:67-95`
      if s.baseRouterStatus != .createdWithReceiver then .error (.ProgramError 8000)
      else if s.baseStillRouting then .error (.ProgramError 8030)
      else if s.baseReceiverBal < s.baseNcnRouteOwed + s.baseReceiverMinRent then .error (.ProgramError 8001)
      else
        let rew := s.baseNcnRouteOwed
        .ok { s with baseNcnRouteOwed := 0, baseReceiverBal := s.baseReceiverBal - rew,
                     ncnReceiverBal := s.ncnReceiverBal + rew }
  | .routeNcnRewards =>
      -- `route_ncn_rewards.rs:73-78` & `ncn_reward_router.rs:246-363`
      if s.ncnStillRouting then .error (.ProgramError 8030)
      else
        let inTransit := s.ncnRewardPool + s.ncnOperatorOwed + s.ncnVaultOwed
        if s.ncnReceiverBal < inTransit + s.ncnReceiverMinRent then .error (.ProgramError 8001)
        else match computeNcnSplit s.operatorFeeBps s.vaultWeight s.operatorWeight
               (s.ncnRewardPool + (s.ncnReceiverBal - inTransit - s.ncnReceiverMinRent)) with
          | .error e => .error e
          | .ok sp => .ok { s with ncnRewardPool := 0,
                                   ncnOperatorOwed := s.ncnOperatorOwed + sp.operatorReward,
                                   ncnVaultOwed := s.ncnVaultOwed + sp.vaultReward }
  | .distributeNcnOperator =>
      -- `distribute_ncn_operator_rewards.rs:79-133`
      if s.ncnStillRouting then .error (.ProgramError 8030)
      else if s.ncnReceiverBal < s.ncnOperatorOwed + s.ncnReceiverMinRent then .error (.ProgramError 8001)
      else
        let rew := s.ncnOperatorOwed; let refFee := floorSplit s.solReferralFeeBps MAX_FEE_BPS rew
        .ok { s with ncnOperatorOwed := 0, ncnReceiverBal := s.ncnReceiverBal - rew,
                     operatorAtaBal := s.operatorAtaBal + (rew - refFee), attackerBal := s.attackerBal + refFee }
  | .distributeNcnVault =>
      -- `distribute_ncn_vault_rewards.rs:79-135`
      if s.ncnStillRouting then .error (.ProgramError 8030)
      else if s.ncnReceiverBal < s.ncnVaultOwed + s.ncnReceiverMinRent then .error (.ProgramError 8001)
      else
        let rew := s.ncnVaultOwed; let refFee := floorSplit s.solReferralFeeBps MAX_FEE_BPS rew
        .ok { s with ncnVaultOwed := 0, ncnReceiverBal := s.ncnReceiverBal - rew,
                     vaultAtaBal := s.vaultAtaBal + (rew - refFee), attackerBal := s.attackerBal + refFee }
  | .closeWeightTable =>
      if !canCloseEpochAccounts s then .error (.ProgramError 8040)
      else if s.weightTableStatus != .created then .error (.ProgramError 8041)
      else .ok { s with isClosing := true, weightTableStatus := .closed }
  | .closeEpochSnapshot =>
      if !canCloseEpochAccounts s then .error (.ProgramError 8040)
      else if s.epochSnapshotStatus != .created then .error (.ProgramError 8041)
      else .ok { s with isClosing := true, epochSnapshotStatus := .closed }
  | .closeBallotBox =>
      if !canCloseEpochAccounts s then .error (.ProgramError 8040)
      else if s.ballotBoxStatus != .created then .error (.ProgramError 8041)
      else .ok { s with isClosing := true, ballotBoxStatus := .closed }
  | .closeBaseRewardRouter =>
      -- `close_epoch_account.rs:129-152` & `base_reward_router.rs:915-945`
      if !canCloseEpochAccounts s then .error (.ProgramError 8040)
      else if s.baseRouterStatus != .createdWithReceiver then .error (.ProgramError 8041)
      else if s.baseReceiverBal < s.baseReceiverMinRent then .error (.ProgramError 8001)
      else .ok { s with isClosing := true, baseRouterStatus := .closed,
                        baseReceiverBal := 0, baseRewardPool := 0, baseDaoOwed := 0, baseNcnRouteOwed := 0,
                        daoWalletBal := s.daoWalletBal + (s.baseReceiverBal - s.baseReceiverMinRent),
                        accountPayerBal := s.accountPayerBal + s.baseReceiverMinRent }
  | .closeEpochState =>
      -- `close_epoch_account.rs:105-108` & `epoch_state.rs:420`
      if !canCloseEpochAccounts s then .error (.ProgramError 8040)
      else if s.epochStateStatus != .created then .error (.ProgramError 8041)
      else if !areAllClosed s then .error (.ProgramError 8042)
      else .ok { s with isClosing := true, epochStateStatus := .closed,
                        accountPayerBal := s.accountPayerBal + s.epochStateRent, epochStateRent := 0 }

/-! ### 4. Inductive Invariant & Solvency Preservation -/

def TipRouterInv (s : TipRouterState) : Prop :=
  s.solReferralFeeBps = 0 ∧ s.daoFeeBps + s.ncnFeeBps ≤ MAX_FEE_BPS ∧
  s.operatorFeeBps ≤ MAX_FEE_BPS ∧ s.vaultWeight ≤ s.operatorWeight ∧
  (s.baseRouterStatus = .createdWithReceiver →
    s.baseReceiverBal ≥ s.baseReceiverMinRent + s.baseRewardPool + s.baseDaoOwed + s.baseNcnRouteOwed) ∧
  (s.baseRouterStatus ≠ .createdWithReceiver →
    s.baseRewardPool = 0 ∧ s.baseDaoOwed = 0 ∧ s.baseNcnRouteOwed = 0) ∧
  s.ncnReceiverBal ≥ s.ncnReceiverMinRent + s.ncnRewardPool + s.ncnOperatorOwed + s.ncnVaultOwed

theorem stepTipRouter_preserves_inv (s : TipRouterState) (a : TipRouterAction) (s' : TipRouterState)
    (hInv : TipRouterInv s) (hOk : stepTipRouter s a = .ok s') : TipRouterInv s' := by
  rcases hInv with ⟨hRef0, hFeeCap, hOpCap, hVW, hBaseSolv, hBaseClosed, hNcnSolv⟩
  cases a with
  | advanceEpoch _ =>
      unfold stepTipRouter at hOk; injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, hBaseSolv, hBaseClosed, hNcnSolv⟩
  | reachConsensus _ _ | closeWeightTable | closeEpochSnapshot | closeBallotBox | closeEpochState =>
      unfold stepTipRouter at hOk; dsimp only at hOk; repeat (split at hOk; · cases hOk)
      injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, hBaseSolv, hBaseClosed, hNcnSolv⟩
  | initBaseRewardRouter =>
      unfold stepTipRouter at hOk; dsimp only at hOk; repeat (split at hOk; · cases hOk)
      rename_i _ hDne _
      have hNe : s.baseRouterStatus ≠ .createdWithReceiver := by intro h; rw [h] at hDne; simp at hDne
      rcases hBaseClosed hNe with ⟨hP, hD, hN⟩; injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, (by intro _; dsimp; omega), (by intro h; exact absurd rfl h), hNcnSolv⟩
  | depositBaseRewards _ =>
      unfold stepTipRouter at hOk; dsimp only at hOk; split at hOk; · cases hOk
      injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, (by intro hCr; have := hBaseSolv hCr; dsimp; omega), hBaseClosed, hNcnSolv⟩
  | routeBaseRewards =>
      unfold stepTipRouter at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      rename_i hSt _ _ _ sp hSp; have hCons := computeBaseSplit_conserves hSp
      injection hOk with hs'; subst hs'
      refine ⟨hRef0, hFeeCap, hOpCap, hVW, (by intro _; dsimp; omega), ?_, hNcnSolv⟩
      intro hNe; exfalso; apply hNe; cases h : s.baseRouterStatus <;> simp_all
  | distributeBaseDao =>
      unfold stepTipRouter at hOk; dsimp only at hOk; repeat (split at hOk; · cases hOk)
      rename_i hSt _ _; have hCr : s.baseRouterStatus = .createdWithReceiver := by cases h : s.baseRouterStatus <;> simp_all
      have hBS := hBaseSolv hCr; injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, (by intro _; dsimp; omega), (by intro hNe; exact absurd hCr hNe), hNcnSolv⟩
  | distributeBaseToNcn =>
      unfold stepTipRouter at hOk; dsimp only at hOk; repeat (split at hOk; · cases hOk)
      rename_i hSt _ _; have hCr : s.baseRouterStatus = .createdWithReceiver := by cases h : s.baseRouterStatus <;> simp_all
      have hBS := hBaseSolv hCr; injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, (by intro _; dsimp; omega), (by intro hNe; exact absurd hCr hNe), (by dsimp; omega)⟩
  | routeNcnRewards =>
      unfold stepTipRouter at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      rename_i _ _ sp hSp; have hCons := computeNcnSplit_conserves hSp
      injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, hBaseSolv, hBaseClosed, (by dsimp; omega)⟩
  | distributeNcnOperator | distributeNcnVault =>
      unfold stepTipRouter at hOk; dsimp only at hOk; repeat (split at hOk; · cases hOk)
      injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, hBaseSolv, hBaseClosed, (by dsimp; omega)⟩
  | closeBaseRewardRouter =>
      unfold stepTipRouter at hOk; dsimp only at hOk; repeat (split at hOk; · cases hOk)
      injection hOk with hs'; subst hs'
      exact ⟨hRef0, hFeeCap, hOpCap, hVW, (by intro h; cases h), (by intro _; exact ⟨rfl, rfl, rfl⟩), hNcnSolv⟩

/-! ### 5. Instantiation of the 3 Universal First-Principles Laws -/

def tipRouterEco : DeFiEcosystem TipRouterState TipRouterAction := {
  sys              := { init := TipRouterInv, step := stepTipRouter }
  isPermissionless := isPermissionlessAction
  netValue         := fun _ s => s.attackerBal
  vaultBal         := fun s _ => s.baseReceiverBal + s.ncnReceiverBal
  vaultLiabilities := fun s _ =>
    (if s.baseRouterStatus = .createdWithReceiver then
       s.baseReceiverMinRent + s.baseRewardPool + s.baseDaoOwed + s.baseNcnRouteOwed
     else 0) +
    (s.ncnReceiverMinRent + s.ncnRewardPool + s.ncnOperatorOwed + s.ncnVaultOwed)
  maturedClaim     := fun _ _ s => s.ncnVaultOwed
  receivedValue    := fun _ s s' => s'.vaultAtaBal - s.vaultAtaBal
}

/-- **Law I (`NoRiskFreeExtraction`)**: Under `solReferralFeeBps = 0` (mainnet JitoSOL pool),
    no finite permissionless sequence increases `attackerBal`. -/
theorem jitoTipRouter_noRiskFreeExtraction (attacker : Pubkey) :
    NoRiskFreeExtraction tipRouterEco attacker := by
  apply noRiskFreeExtraction_of_step tipRouterEco TipRouterInv attacker
  · exact inductive_invariant tipRouterEco.sys TipRouterInv (fun _ h => h) stepTipRouter_preserves_inv
  · exact stepTipRouter_preserves_inv
  · intro s a s' hInv _ hOk
    have hF0 : ∀ x, floorSplit s.solReferralFeeBps MAX_FEE_BPS x = 0 := by intro x; simp [floorSplit, hInv.1]
    dsimp only [tipRouterEco] at hOk ⊢
    cases a <;> unfold stepTipRouter at hOk <;> dsimp only at hOk
    all_goals try (repeat (split at hOk; · cases hOk))
    all_goals try (
      split at hOk; · cases hOk; split at hOk; · cases hOk
      split at hOk; · cases hOk; split at hOk; · cases hOk; split at hOk; · cases hOk)
    all_goals try (split at hOk; · cases hOk; split at hOk; · cases hOk; split at hOk; · cases hOk)
    all_goals (injection hOk with hs'; subst hs'; dsimp; simp [hF0])

/-- **Law II (`GlobalVaultSolvency`)**: `BaseRewardReceiver` and `NcnRewardReceiver` cover all liabilities. -/
theorem jitoTipRouter_globalVaultSolvency : GlobalVaultSolvency tipRouterEco := by
  apply globalVaultSolvency_of_inv tipRouterEco TipRouterInv (fun _ h => h) stepTipRouter_preserves_inv
  intro s _ hInv; rcases hInv with ⟨_, _, _, _, hBaseSolv, _, hNcnSolv⟩
  dsimp [tipRouterEco]; split
  · rename_i hCr; have := hBaseSolv hCr; omega
  · omega

/-- **Law III (`VaultLiveness`)**: When `ncnStillRouting = false`, every vault with `ncnVaultOwed > 0`
    has a succeeding permissionless exit (`distributeNcnVault`) delivering full rewards. -/
def RoutersUnpaused (s : TipRouterState) : Prop := s.baseStillRouting = false ∧ s.ncnStillRouting = false

theorem jitoTipRouter_vaultLiveness : VaultLiveness tipRouterEco RoutersUnpaused := by
  apply vaultLiveness_of_inv tipRouterEco TipRouterInv RoutersUnpaused (fun _ h => h)
    stepTipRouter_preserves_inv
  intro s _ _ hInv hUnp _
  rcases hInv with ⟨hRef0, _, _, _, _, _, hNcnSolv⟩
  have hF0 : floorSplit s.solReferralFeeBps MAX_FEE_BPS s.ncnVaultOwed = 0 := by simp [floorSplit, hRef0]
  have hGe : ¬ (s.ncnReceiverBal < s.ncnVaultOwed + s.ncnReceiverMinRent) := by omega
  let s' : TipRouterState := { s with
    ncnVaultOwed := 0, ncnReceiverBal := s.ncnReceiverBal - s.ncnVaultOwed,
    vaultAtaBal := s.vaultAtaBal + s.ncnVaultOwed, attackerBal := s.attackerBal }
  refine ⟨.distributeNcnVault, s', trivial, ?_, ?_⟩
  · dsimp only [tipRouterEco, s']; unfold stepTipRouter; simp [hUnp.2, hGe, hF0]
  · dsimp only [tipRouterEco, s']; omega

/-! ### 6. Concrete Counterexample Theorems (Real Vulnerabilities) -/

/-- **Counterexample 1 (Permanent `EpochState` Rent Freeze — `core/src/epoch_state.rs:140-180`,
    `program/src/close_epoch_account.rs:89, 106`, `program/src/initialize_base_reward_router.rs:27`)**. -/
theorem epochState_permanent_rent_freeze_counterexample :
    ∃ s₀ s₁ : TipRouterState,
      s₀.epochStateRent = 380_000_000 ∧
      stepTipRouter s₀ .closeWeightTable = .ok s₁ ∧
      stepTipRouter s₁ .initBaseRewardRouter = .error (.ProgramError 8050) ∧
      stepTipRouter s₁ .closeEpochState = .error (.ProgramError 8042) ∧
      s₁.epochStateRent = 380_000_000 := by
  let s₀ : TipRouterState := {
    currentEpoch := 20, consensusEpoch := some 10, epochsBeforeClose := 10,
    epochStateStatus := .created, weightTableStatus := .created,
    epochSnapshotStatus := .closed, ballotBoxStatus := .closed,
    baseRouterStatus := .dne, isClosing := false, epochStateRent := 380_000_000,
    daoFeeBps := 270, ncnFeeBps := 30, operatorFeeBps := 500, vaultWeight := 100, operatorWeight := 100,
    baseReceiverBal := 0, baseReceiverMinRent := 890_880,
    baseRewardPool := 0, baseDaoOwed := 0, baseNcnRouteOwed := 0, baseStillRouting := false,
    ncnReceiverBal := 890_880, ncnReceiverMinRent := 890_880,
    ncnRewardPool := 0, ncnOperatorOwed := 0, ncnVaultOwed := 0, ncnStillRouting := false,
    daoWalletBal := 0, operatorAtaBal := 0, vaultAtaBal := 0, accountPayerBal := 1_000_000_000,
    solReferralFeeBps := 0, attackerBal := 0 }
  exact ⟨s₀, { s₀ with isClosing := true, weightTableStatus := .closed }, rfl, rfl, rfl, rfl, rfl⟩

/-- **Counterexample 2 (Unvalidated `referrer_pool_tokens_account` Fee Diversion —
    `distribute_base_rewards.rs:83`, `distribute_ncn_operator_rewards.rs:106`,
    `distribute_ncn_vault_rewards.rs:107`)**. -/
theorem referrer_fee_diversion_counterexample :
    ∃ s₀ s₁ : TipRouterState,
      s₀.attackerBal = 0 ∧
      isPermissionlessAction .distributeBaseDao ∧
      stepTipRouter s₀ .distributeBaseDao = .ok s₁ ∧
      s₁.attackerBal > s₀.attackerBal := by
  let s₀ : TipRouterState := {
    currentEpoch := 10, consensusEpoch := some 10, epochsBeforeClose := 10,
    epochStateStatus := .created, weightTableStatus := .created,
    epochSnapshotStatus := .created, ballotBoxStatus := .created,
    baseRouterStatus := .createdWithReceiver, isClosing := false, epochStateRent := 380,
    daoFeeBps := 270, ncnFeeBps := 30, operatorFeeBps := 500, vaultWeight := 100, operatorWeight := 100,
    baseReceiverBal := 11_000, baseReceiverMinRent := 1_000,
    baseRewardPool := 0, baseDaoOwed := 10_000, baseNcnRouteOwed := 0, baseStillRouting := false,
    ncnReceiverBal := 1_000, ncnReceiverMinRent := 1_000,
    ncnRewardPool := 0, ncnOperatorOwed := 0, ncnVaultOwed := 0, ncnStillRouting := false,
    daoWalletBal := 0, operatorAtaBal := 0, vaultAtaBal := 0, accountPayerBal := 10_000,
    solReferralFeeBps := 50, attackerBal := 0 }
  have hDiv : (10_000 * 50) / 10_000 = 50 := Nat.mul_div_cancel_left 50 (by omega)
  refine ⟨s₀, { s₀ with baseDaoOwed := 0, baseReceiverBal := 1_000,
                        daoWalletBal := 9_950, attackerBal := 50 },
          rfl, trivial, ?_, by dsimp only [s₀]; omega⟩
  unfold stepTipRouter floorSplit; dsimp only [s₀, MAX_FEE_BPS]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             show ¬ (11_000 < 10_000 + 1_000) by omega, hDiv]
  rfl

end Solana.Protocols.JitoTipRouter
