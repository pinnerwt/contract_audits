/-
  Evm/Protocols/MetaMorpho/Global.lean — Formal Model & Verification of MetaMorpho Vaults (v1.0)
  Verbatim Solidity 0.8.21 (`audits/evm-next20/metamorpho/src/v1.0/MetaMorpho.sol` & `ConstantsLib.sol`):
    `ConstantsLib.sol:10-19`, `MetaMorpho.sol:213-241, 273-289, 366-415, 470-475, 535-593, 652-696, 775-910`.
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.MetaMorpho
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def BPS_SCALE    : Nat := 10000
def MAX_FEE_BPS  : Nat := 5000     -- ConstantsLib.sol:19 (`MAX_FEE = 0.5e18` = 50%)
def MIN_TIMELOCK : Nat := 86400    -- ConstantsLib.sol:13 (`1 days`)
def MAX_TIMELOCK : Nat := 1209600  -- ConstantsLib.sol:10 (`2 weeks`)
@[inline] def mulDivDown (x y d : Nat) : Nat := (x * y) / d
@[inline] def mulDivUp   (x y d : Nat) : Nat := (x * y + (d - 1)) / d
@[inline] def toSharesDown (assets tS tA d : Nat) : Nat := mulDivDown assets (tS + d) (tA + 1) -- L658
@[inline] def toSharesUp   (assets tS tA d : Nat) : Nat := mulDivUp   assets (tS + d) (tA + 1) -- L658
@[inline] def toAssetsDown (shares tS tA d : Nat) : Nat := mulDivDown shares (tA + 1) (tS + d) -- L669
/-! ### 1. Finite-Support Multi-Account Share Ledger -/
def sumShares (accs : List Address) (sh : Address → Nat) : Nat := match accs with | [] => 0 | a :: r => sh a + sumShares r sh
def updAdd (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x + v else m x
def updSub (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then m x - v else m x
private theorem sumShares_congr (accs : List Address) (f g : Address → Nat) (h : ∀ x ∈ accs, f x = g x) :
    sumShares accs f = sumShares accs g := by
  induction accs with | nil => rfl | cons a r ih =>
    simp only [sumShares]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem mem_le_sumShares (accs : List Address) (sh : Address → Nat) (k : Address) (hm : k ∈ accs) :
    sh k ≤ sumShares accs sh := by
  induction accs with | nil => cases hm | cons a r ih =>
    simp only [sumShares]; cases hm with | head => omega | tail _ hr => have := ih hr; omega
private theorem updAdd_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updAdd m k v x = m x := by simp [updAdd, beq_false_of_ne h]
private theorem updSub_ne {m : Address → Nat} {k x : Address} {v : Nat} (h : x ≠ k) : updSub m k v x = m x := by simp [updSub, beq_false_of_ne h]
private theorem sumShares_updAdd_mem (accs : List Address) (sh : Address → Nat) (k : Address) (v : Nat)
    (hnd : accs.Nodup) (hm : k ∈ accs) : sumShares accs (updAdd sh k v) = sumShares accs sh + v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumShares]
    cases hm with
    | head => have hc := sumShares_congr r (updAdd sh k v) sh (fun x hx => updAdd_ne (fun he : x = k => hnot (he ▸ hx))); simp [updAdd, hc]; omega
    | tail _ hr => rw [updAdd_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
private theorem sumShares_updSub_mem (accs : List Address) (sh : Address → Nat) (k : Address) (v : Nat)
    (hnd : accs.Nodup) (hm : k ∈ accs) (hle : v ≤ sh k) : sumShares accs (updSub sh k v) = sumShares accs sh - v := by
  induction accs with | nil => cases hm | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndR⟩; simp only [sumShares]
    cases hm with
    | head => have hc := sumShares_congr r (updSub sh k v) sh (fun x hx => updSub_ne (fun he : x = k => hnot (he ▸ hx))); simp [updSub, hc]; omega
    | tail _ hr => have hsum := mem_le_sumShares r sh k hr; rw [updSub_ne (fun he : a = k => hnot (he ▸ hr)), ih hndR hr]; omega
/-! ### 2. Protocol State (`MetaMorphoWorld`) & Raw Subsystems (`stepVault` + `stepCurator`) -/
structure MetaMorphoWorld where
  totalShares       : Nat
  lastTotalAssets   : Nat
  marketSupply      : Nat            -- `totalAssets()` across `withdrawQueue` (`MetaMorpho.sol:589-593`)
  marketLiquidity   : Nat            -- Available Morpho Blue withdrawable liquidity (`MetaMorpho.sol:862-874`)
  supplyCap         : Nat            -- Active market supply cap (`MetaMorpho.sol:76, 765`)
  pendingCap        : Nat            -- Queued cap increase (`MetaMorpho.sol:85`)
  pendingCapValidAt : Nat            -- Timelock expiry (`0` if none, `MetaMorpho.sol:176-181`)
  feeBps            : Nat            -- Performance fee in bps (≤ `MAX_FEE_BPS = 5000`)
  timelock          : Nat            -- Governance delay in `[MIN_TIMELOCK, MAX_TIMELOCK]`
  feeRecipient      : Address        -- `MetaMorpho.sol:94`
  decimalsOffsetPow : Nat            -- `10 ** DECIMALS_OFFSET` (`MetaMorpho.sol:62, 128`, `≥ 1`)
  asset             : TokenSpec      -- Underlying ERC-20 (`MetaMorpho.sol:43`)
  shares            : Address → Nat  -- Multi-account vault share ledger
  trackedAccounts   : List Address   -- Finite support of `shares`
def creditUser (s : MetaMorphoWorld) (u : Address) (amt : Nat) : MetaMorphoWorld :=
  { s with totalShares := s.totalShares + amt, shares := updAdd s.shares u amt,
           trackedAccounts := if u ∈ s.trackedAccounts then s.trackedAccounts else u :: s.trackedAccounts }
def debitUser (s : MetaMorphoWorld) (u : Address) (amt : Nat) : MetaMorphoWorld :=
  { s with totalShares := s.totalShares - amt, shares := updSub s.shares u amt }
def accruedFeeShares (s : MetaMorphoWorld) : Nat := -- `_accruedFeeShares` (`MetaMorpho.sol:898-910`)
  let ti := s.marketSupply - s.lastTotalAssets
  if ti != 0 && s.feeBps != 0 then
    let fa := mulDivDown ti s.feeBps BPS_SCALE
    toSharesDown fa s.totalShares (s.marketSupply - fa) s.decimalsOffsetPow
  else 0
def applyAccrueFee (s : MetaMorphoWorld) : MetaMorphoWorld :=
  let fs := accruedFeeShares s; if fs == 0 then s else creditUser s s.feeRecipient fs
inductive VaultAction where
  | deposit (receiver : Address) (assets : Nat) | withdraw (owner : Address) (assets : Nat) | redeem (owner : Address) (sharesAmt : Nat)
inductive CuratorAction where
  | submitCap (newCap nowTs : Nat) | acceptCap (nowTs : Nat) | setFee (newFeeBps : Nat)
  | submitTimelock (newTimelock : Nat) | reallocate (withdrawn supplied : Nat)
  | morphoAccrueInterest (interest : Nat) | morphoBorrow (borrowed : Nat) | morphoBadDebt (loss : Nat)
/-- Subsystem A: ERC-4626 `deposit`, `withdraw`, `redeem` (`MetaMorpho.sol:535-586, 674-696, 775-828`). -/
def stepVault (s : MetaMorphoWorld) (act : VaultAction) : RuntimeResult MetaMorphoWorld := match act with
  | .deposit receiver assets =>
    let s1 := applyAccrueFee s; let del := deliveredAmount s1.asset assets
    let shOut := toSharesDown assets s1.totalShares s1.marketSupply s1.decimalsOffsetPow
    if s1.marketSupply + del > s1.supplyCap then .error (.Revert "AllCapsReached") -- L803
    else .ok { creditUser s1 receiver shOut with
      marketSupply := s1.marketSupply + del, marketLiquidity := s1.marketLiquidity + del, lastTotalAssets := s1.marketSupply + assets }
  | .withdraw owner assets =>
    let s1 := applyAccrueFee s; let shBurn := toSharesUp assets s1.totalShares s1.marketSupply s1.decimalsOffsetPow
    if assets > s1.marketLiquidity then .error (.Revert "NotEnoughLiquidity")      -- L827
    else if shBurn > s1.shares owner then .error .InsufficientBalance              -- L688
    else .ok { debitUser s1 owner shBurn with
      marketSupply := s1.marketSupply - assets, marketLiquidity := s1.marketLiquidity - assets, lastTotalAssets := s1.marketSupply - assets }
  | .redeem owner shAmt =>
    let s1 := applyAccrueFee s; let assets := toAssetsDown shAmt s1.totalShares s1.marketSupply s1.decimalsOffsetPow
    if assets > s1.marketLiquidity then .error (.Revert "NotEnoughLiquidity")      -- L827
    else if shAmt > s1.shares owner then .error .InsufficientBalance               -- L688
    else .ok { debitUser s1 owner shAmt with
      marketSupply := s1.marketSupply - assets, marketLiquidity := s1.marketLiquidity - assets, lastTotalAssets := s1.marketSupply - assets }
/-- Subsystem B: Curator/Allocator/Owner & Underlying Morpho Blue Market Events. -/
def stepCurator (s : MetaMorphoWorld) (act : CuratorAction) : RuntimeResult MetaMorphoWorld := match act with
  | .submitCap newCap nowTs => -- MetaMorpho.sol:273-289
    if newCap == s.supplyCap then .error (.Revert "AlreadySet")
    else if s.pendingCapValidAt != 0 then .error (.Revert "AlreadyPending")
    else if newCap < s.supplyCap then .ok { s with supplyCap := newCap }
    else .ok { s with pendingCap := newCap, pendingCapValidAt := nowTs + s.timelock }
  | .acceptCap nowTs => -- MetaMorpho.sol:470-475, afterTimelock:176-181
    if s.pendingCapValidAt == 0 then .error (.Revert "NoPendingValue")
    else if nowTs < s.pendingCapValidAt then .error (.Revert "TimelockNotElapsed")
    else .ok { s with supplyCap := s.pendingCap, pendingCap := 0, pendingCapValidAt := 0 }
  | .setFee newFeeBps => -- MetaMorpho.sol:229-241
    if newFeeBps > MAX_FEE_BPS then .error (.Revert "MaxFeeExceeded")
    else let s1 := applyAccrueFee s; .ok { s1 with lastTotalAssets := s1.marketSupply, feeBps := newFeeBps }
  | .submitTimelock newTl => -- MetaMorpho.sol:213-226, 720-723
    if newTl > MAX_TIMELOCK then .error (.Revert "AboveMaxTimelock")
    else if newTl < MIN_TIMELOCK then .error (.Revert "BelowMinTimelock")
    else if newTl > s.timelock then .ok { s with timelock := newTl } else .ok s
  | .reallocate withdrawn supplied => -- MetaMorpho.sol:366-415
    if withdrawn != supplied then .error (.Revert "InconsistentReallocation")
    else if withdrawn > s.marketLiquidity then .error (.Revert "NotEnoughLiquidity") else .ok s
  | .morphoAccrueInterest interest => .ok { s with marketSupply := s.marketSupply + interest }
  | .morphoBorrow borrowed =>
    if borrowed > s.marketLiquidity then .error (.Revert "INSUFFICIENT_LIQUIDITY")
    else .ok { s with marketLiquidity := s.marketLiquidity - borrowed }
  | .morphoBadDebt loss => -- Morpho.sol:392-403 bad-debt socialization
    if loss > s.marketSupply then .error (.Revert "LossExceedsSupply")
    else let ns := s.marketSupply - loss; .ok { s with marketSupply := ns, marketLiquidity := min s.marketLiquidity ns }
/-! ### 3. Share & Accounting Conservation Invariant & Wrapper-Free `compose2` Proof -/
def MetaMorphoInv (s : MetaMorphoWorld) : Prop :=
  isSafeErc20 s.asset ∧ s.feeBps ≤ MAX_FEE_BPS ∧ MIN_TIMELOCK ≤ s.timelock ∧ s.timelock ≤ MAX_TIMELOCK ∧
  s.marketLiquidity ≤ s.marketSupply ∧ s.decimalsOffsetPow ≥ 1 ∧ s.trackedAccounts.Nodup ∧
  (∀ u, u ∉ s.trackedAccounts → s.shares u = 0) ∧ s.totalShares = sumShares s.trackedAccounts s.shares
def initMetaMorpho (s : MetaMorphoWorld) : Prop :=
  isSafeErc20 s.asset ∧ s.feeBps ≤ MAX_FEE_BPS ∧ MIN_TIMELOCK ≤ s.timelock ∧ s.timelock ≤ MAX_TIMELOCK ∧
  s.decimalsOffsetPow ≥ 1 ∧ s.totalShares = 0 ∧ s.lastTotalAssets = 0 ∧
  s.marketSupply = 0 ∧ s.marketLiquidity = 0 ∧ s.trackedAccounts = [] ∧ (∀ u, s.shares u = 0)
def metamorphoSystem : EvmSystem MetaMorphoWorld (Action2 VaultAction CuratorAction) :=
  compose2 initMetaMorpho stepVault stepCurator
private theorem creditUser_preserves (s : MetaMorphoWorld) (u : Address) (amt : Nat) (h : MetaMorphoInv s) :
    MetaMorphoInv (creditUser s u amt) := by
  rcases h with ⟨hA, hF, hT1, hT2, hL, hO, hNd, hSup, hSum⟩; refine ⟨hA, hF, hT1, hT2, hL, hO, ?_, ?_, ?_⟩
  · dsimp only [creditUser]; split; exact hNd; exact List.nodup_cons.mpr ⟨‹_›, hNd⟩
  · intro x hx; dsimp only [creditUser] at hx ⊢; split at hx
    · rw [updAdd_ne (fun he : x = u => hx (he ▸ ‹u ∈ s.trackedAccounts›))]; exact hSup x hx
    · rw [updAdd_ne (fun he : x = u => hx (he ▸ List.Mem.head _))]; exact hSup x (fun hm => hx (List.Mem.tail _ hm))
  · dsimp only [creditUser]; split
    · rw [sumShares_updAdd_mem _ _ _ _ hNd ‹_›, hSum]
    · have hc := sumShares_congr s.trackedAccounts (updAdd s.shares u amt) s.shares (fun x hx => updAdd_ne (fun he : x = u => ‹u ∉ s.trackedAccounts› (he ▸ hx)))
      simp [sumShares, updAdd, hSup u ‹_›, hc, hSum]; omega
private theorem debitUser_preserves (s : MetaMorphoWorld) (u : Address) (amt : Nat) (h : MetaMorphoInv s) (hle : amt ≤ s.shares u) :
    MetaMorphoInv (debitUser s u amt) := by
  rcases h with ⟨hA, hF, hT1, hT2, hL, hO, hNd, hSup, hSum⟩
  refine ⟨hA, hF, hT1, hT2, hL, hO, hNd, fun x hx => by dsimp [debitUser, updSub]; split <;> simp [hSup x hx], ?_⟩
  dsimp only [debitUser]; by_cases hm : u ∈ s.trackedAccounts
  · rw [sumShares_updSub_mem _ _ _ _ hNd hm hle, hSum]
  · have ha0 : amt = 0 := by have := hSup u hm; omega
    subst ha0; have heq : updSub s.shares u 0 = s.shares := by funext x; simp [updSub]
    rw [heq, hSum]; omega
private theorem applyAccrueFee_preserves (s : MetaMorphoWorld) (h : MetaMorphoInv s) : MetaMorphoInv (applyAccrueFee s) := by
  unfold applyAccrueFee; dsimp only; split; exact h; exact creditUser_preserves s s.feeRecipient _ h
theorem stepVault_preserves (s : MetaMorphoWorld) (a : VaultAction) (s' : MetaMorphoWorld)
    (hInv : MetaMorphoInv s) (hStep : stepVault s a = .ok s') : MetaMorphoInv s' := by
  have h1 := applyAccrueFee_preserves s hInv
  cases a with
  | deposit receiver _ =>
    simp only [stepVault] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    rcases creditUser_preserves _ receiver _ h1 with ⟨hA, hF, hT1, hT2, hL, hO, hNd, hSup, hSum⟩
    exact ⟨hA, hF, hT1, hT2, by dsimp only [creditUser] at hL ⊢; omega, hO, hNd, hSup, hSum⟩
  | withdraw owner assets =>
    simp only [stepVault] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    rcases debitUser_preserves (applyAccrueFee s) owner
        (toSharesUp assets (applyAccrueFee s).totalShares (applyAccrueFee s).marketSupply (applyAccrueFee s).decimalsOffsetPow)
        h1 (by omega) with ⟨hA, hF, hT1, hT2, hL, hO, hNd, hSup, hSum⟩
    exact ⟨hA, hF, hT1, hT2, by dsimp only [debitUser] at hL ⊢; omega, hO, hNd, hSup, hSum⟩
  | redeem owner shAmt =>
    simp only [stepVault] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    rcases debitUser_preserves (applyAccrueFee s) owner shAmt h1 (by omega) with ⟨hA, hF, hT1, hT2, hL, hO, hNd, hSup, hSum⟩
    exact ⟨hA, hF, hT1, hT2, by dsimp only [debitUser] at hL ⊢; omega, hO, hNd, hSup, hSum⟩
theorem stepCurator_preserves (s : MetaMorphoWorld) (a : CuratorAction) (s' : MetaMorphoWorld)
    (hInv : MetaMorphoInv s) (hStep : stepCurator s a = .ok s') : MetaMorphoInv s' := by
  rcases hInv with ⟨hA, hF, hT1, hT2, hL, hO, hNd, hSup, hSum⟩
  have hFull : MetaMorphoInv s := ⟨hA, hF, hT1, hT2, hL, hO, hNd, hSup, hSum⟩
  cases a with
  | submitCap _ _ => simp only [stepCurator] at hStep; repeat (split at hStep; · contradiction)
                     split at hStep <;> (injection hStep with hEq; subst hEq; exact hFull)
  | acceptCap _ | reallocate _ _ => simp only [stepCurator] at hStep; repeat (split at hStep; · contradiction)
                                    injection hStep with hEq; subst hEq; exact hFull
  | setFee _ => simp only [stepCurator] at hStep; split at hStep; · contradiction
                injection hStep with hEq; subst hEq
                rcases applyAccrueFee_preserves s hFull with ⟨hA', _, hT1', hT2', hL', hO', hNd', hSup', hSum'⟩
                exact ⟨hA', by dsimp only; omega, hT1', hT2', hL', hO', hNd', hSup', hSum'⟩
  | submitTimelock _ => simp only [stepCurator] at hStep; repeat (split at hStep; · contradiction)
                        split at hStep
                        · injection hStep with hEq; subst hEq; exact ⟨hA, hF, by dsimp only; omega, by dsimp only; omega, hL, hO, hNd, hSup, hSum⟩
                        · injection hStep with hEq; subst hEq; exact hFull
  | morphoAccrueInterest _ => simp only [stepCurator] at hStep; injection hStep with hEq; subst hEq; exact ⟨hA, hF, hT1, hT2, by dsimp only; omega, hO, hNd, hSup, hSum⟩
  | morphoBorrow _ =>
    simp only [stepCurator] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hA, hF, hT1, hT2, by dsimp only; omega, hO, hNd, hSup, hSum⟩
  | morphoBadDebt _ =>
    simp only [stepCurator] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hA, hF, hT1, hT2, Nat.min_le_right _ _, hO, hNd, hSup, hSum⟩
/-- **Theorem (MetaMorpho Share & Accounting Conservation — Wrapper-Free `compose2`)**. -/
theorem metamorpho_solvency_inductive : ∀ s, Reachable metamorphoSystem s → MetaMorphoInv s :=
  compose2_inductive_invariant initMetaMorpho MetaMorphoInv stepVault stepCurator
    (fun s ⟨hA, hF, hT1, hT2, hO, hTS, _, hMS, hML, hTr, hSh⟩ =>
      ⟨hA, hF, hT1, hT2, by omega, hO, hTr ▸ List.nodup_nil, fun u _ => hSh u, by rw [hTr, hTS]; rfl⟩)
    stepVault_preserves stepCurator_preserves
/-- **Corollary (Per-User Solvency Bound)**: Every user's ERC-4626 claim is bounded by `marketSupply`. -/
theorem metamorpho_user_claim_le_supply (s : MetaMorphoWorld) (u : Address) (hInv : MetaMorphoInv s) :
    toAssetsDown (s.shares u) s.totalShares s.marketSupply s.decimalsOffsetPow ≤ s.marketSupply := by
  rcases hInv with ⟨_, _, _, _, _, hO, _, hSup, hSum⟩
  have hle : s.shares u ≤ s.totalShares := by
    rw [hSum]; by_cases hm : u ∈ s.trackedAccounts
    · exact mem_le_sumShares _ _ u hm
    · rw [hSup u hm]; exact Nat.zero_le _
  unfold toAssetsDown mulDivDown
  have hlt := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (show s.shares u < s.totalShares + s.decimalsOffsetPow by omega) (show s.marketSupply + 1 > 0 by omega))
  omega
/-! ### 4. Machine-Checked Real Seams / Counterexample Theorems -/
private def baseInitWorld : MetaMorphoWorld :=
  { totalShares := 0, lastTotalAssets := 0, marketSupply := 0, marketLiquidity := 0, supplyCap := 10000,
    pendingCap := 0, pendingCapValidAt := 0, feeBps := 0, timelock := MIN_TIMELOCK, feeRecipient := addr 99,
    decimalsOffsetPow := 1, asset := specWeth, shares := fun _ => 0, trackedAccounts := [] }
private theorem baseInit_valid : initMetaMorpho baseInitWorld :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
/-- **Counterexample Seam 1 (Underlying Morpho 100% Utilization — Law III Liveness Freeze)**. -/
theorem counterexample_metamorpho_utilization_liveness_freeze :
    ∃ s alice, Reachable metamorphoSystem s ∧ s.shares alice > 0 ∧ s.marketSupply = 1000 ∧ s.marketLiquidity = 0 ∧
      stepVault s (.redeem alice (s.shares alice)) = .error (.Revert "NotEnoughLiquidity") := by
  let alice := addr 1
  let s1 := { creditUser baseInitWorld alice 1000 with marketSupply := 1000, marketLiquidity := 1000, lastTotalAssets := 1000 }
  let s2 := { s1 with marketLiquidity := 0 }
  have hS1 : metamorphoSystem.step baseInitWorld (.a (.deposit alice 1000)) = .ok s1 := by
    simp [metamorphoSystem, compose2, stepVault, applyAccrueFee, accruedFeeShares, toSharesDown, mulDivDown, deliveredAmount, specWeth, baseInitWorld, s1]
  have hS2 : metamorphoSystem.step s1 (.b (.morphoBorrow 1000)) = .ok s2 := by simp [metamorphoSystem, compose2, stepCurator, s1, s2]
  refine ⟨s2, alice, .step (.step (.init baseInit_valid) hS1) hS2, ?_, rfl, rfl, ?_⟩
  · simp [s2, s1, creditUser, updAdd, baseInitWorld]
  · simp [stepVault, applyAccrueFee, accruedFeeShares, toAssetsDown, mulDivDown, s2, s1, creditUser, updAdd, baseInitWorld]
/-- **Counterexample Seam 2 (Underlying Morpho Bad-Debt Inheritance)**: `marketSupply` drops 1000 → 680. -/
theorem counterexample_metamorpho_bad_debt_inheritance :
    ∃ s1 s2 s3 alice, Reachable metamorphoSystem s1 ∧
      stepCurator s1 (.morphoBadDebt 320) = .ok s2 ∧
      stepVault s2 (.redeem alice (s2.shares alice)) = .ok s3 ∧
      toAssetsDown (s2.shares alice) s2.totalShares s2.marketSupply s2.decimalsOffsetPow = 680 ∧
      toAssetsDown (s1.shares alice) s1.totalShares s1.marketSupply s1.decimalsOffsetPow = 1000 := by
  let alice := addr 1
  let s1 := { creditUser baseInitWorld alice 1000 with marketSupply := 1000, marketLiquidity := 1000, lastTotalAssets := 1000 }
  let s2 := { s1 with marketSupply := 680, marketLiquidity := 680 }
  let s3 := { debitUser s2 alice 1000 with marketSupply := 0, marketLiquidity := 0, lastTotalAssets := 0 }
  have hS1 : metamorphoSystem.step baseInitWorld (.a (.deposit alice 1000)) = .ok s1 := by
    simp [metamorphoSystem, compose2, stepVault, applyAccrueFee, accruedFeeShares, toSharesDown, mulDivDown, deliveredAmount, specWeth, baseInitWorld, s1]
  have hBD : stepCurator s1 (.morphoBadDebt 320) = .ok s2 := by simp [stepCurator, s1, s2]
  have hRed : stepVault s2 (.redeem alice (s2.shares alice)) = .ok s3 := by
    have hSh : s2.shares alice = 1000 := by simp [s2, s1, creditUser, updAdd, baseInitWorld]
    rw [hSh]; simp [stepVault, applyAccrueFee, accruedFeeShares, toAssetsDown, mulDivDown, s2, s1, s3, creditUser, debitUser, updAdd, baseInitWorld]
  refine ⟨s1, s2, s3, alice, .step (.init baseInit_valid) hS1, hBD, hRed, ?_, ?_⟩
  · simp [toAssetsDown, mulDivDown, s2, s1, creditUser, updAdd, baseInitWorld]
  · simp [toAssetsDown, mulDivDown, s1, creditUser, updAdd, baseInitWorld]
end Evm.Protocols.MetaMorpho
