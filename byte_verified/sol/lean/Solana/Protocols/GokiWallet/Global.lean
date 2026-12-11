/-
  Solana/Protocols/GokiWallet/Global.lean — Formal Security Verification of Goki Smart Wallet
  Program ID: `GokivDYuQXPZCWRkwMhdH2h91KpDQXBEmpgBgs55bnpH`
  Workspace `Cargo.toml`: `overflow-checks` omitted in `[profile.release]` (mitigated by `checked_*`).
  First-Principles Verification (`Solana.Ecosystem.FirstPrinciples`):
    1. CEI / Reentrancy Counterexample (`lib.rs:479-488`, `validators.rs:41`) → violates Law I.
    2. Duplicate-Owner / Threshold Lockout Counterexample (`lib.rs:60-85,99-106,120-126`, `state.rs:51-53`) → violates Law III.
    3. Soundness Proofs (`owner_set_seqno`, timelock, PDA isolation) + all 3 Laws on CEI+Dedup patched model.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.GokiWallet
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
open Solana.Ecosystem.FirstPrinciples

/-! ### 1. Constants & Core State (`lib.rs:39-48`, `state.rs:11-200`) -/
def SECONDS_PER_DAY      : Int := 86400
def MAX_DELAY_SECONDS    : Int := 365 * SECONDS_PER_DAY
def DEFAULT_GRACE_PERIOD : Int := 14 * SECONDS_PER_DAY
def NO_ETA               : Int := -1
def MAX_CPI_DEPTH        : Nat := 4

inductive GokiPdaDomain where
  | smartWallet (base : Pubkey) | derived (wallet : Pubkey) (index : Nat)
  | ownerInvoker (wallet : Pubkey) (index : Nat) | transaction (wallet : Pubkey) (index : Nat)
  | subaccountInfo (subaccount : Pubkey)
  deriving DecidableEq, Repr
structure SmartWallet where
  base : Pubkey
  bump : Nat
  threshold : Nat
  minimumDelay : Int
  gracePeriod : Int
  ownerSetSeqno : Nat
  numTransactions : Nat
  owners : List Pubkey
  deriving DecidableEq, Repr, Inhabited
def SmartWallet.ownerIndexOpt (w : SmartWallet) (key : Pubkey) : Option Nat :=
  w.owners.findIdx? (· == key)
structure Transaction where
  smartWallet : Pubkey
  index : Nat
  proposer : Pubkey
  signers : List Bool
  ownerSetSeqno : Nat
  eta : Int
  executor : Pubkey
  executedAt : Int
  outflow : Nat
  deriving DecidableEq, Repr, Inhabited
def Transaction.numSigners (tx : Transaction) : Nat := (tx.signers.filter id).length

inductive GokiError where
  | invalidOwner | invalidETA | delayTooHigh | notEnoughSigners | transactionIsStale
  | transactionNotReady | alreadyExecuted | invalidThreshold | ownerSetChanged
  | subaccountOwnerMismatch | walletMismatch | maxOwnersExceeded | notSmartWalletSigner
  deriving DecidableEq, Repr
abbrev GokiResult (α : Type) := Except GokiError α

/-! ### 2. Verbatim Instruction Translations (`lib.rs`, `validators.rs`, `approve.rs`, `unapprove.rs`) -/

/-- `lib.rs:60-94` — `create_smart_wallet` (verbatim: NO `threshold` bound, NO dedup!). -/
def createSmartWallet (base : Pubkey) (bump maxOwners : Nat)
    (owners : List Pubkey) (threshold : Nat) (minimumDelay : Int) : GokiResult SmartWallet :=
  if minimumDelay < 0 then .error .invalidETA
  else if minimumDelay ≥ MAX_DELAY_SECONDS then .error .delayTooHigh
  else if maxOwners < owners.length then .error .maxOwnersExceeded
  else .ok ⟨base, bump, threshold, minimumDelay, DEFAULT_GRACE_PERIOD, 0, 0, owners⟩
/-- `lib.rs:99-114`, `validators.rs:11-19` — `set_owners` (requires `smart_wallet.is_signer`). -/
def setOwners (w : SmartWallet) (walletIsSigner : Bool) (newOwners : List Pubkey) :
    GokiResult SmartWallet :=
  if !walletIsSigner then .error .notSmartWalletSigner
  else
    let newThreshold := if newOwners.length < w.threshold then newOwners.length else w.threshold
    .ok { w with owners := newOwners, threshold := newThreshold, ownerSetSeqno := w.ownerSetSeqno + 1 }
/-- `lib.rs:120-134`, `validators.rs:11-19` — `change_threshold`. -/
def changeThreshold (w : SmartWallet) (walletIsSigner : Bool) (newThreshold : Nat) :
    GokiResult SmartWallet :=
  if !walletIsSigner then .error .notSmartWalletSigner
  else if newThreshold > w.owners.length then .error .invalidThreshold
  else .ok { w with threshold := newThreshold }
/-- `lib.rs:148-206` — `create_transaction_with_timelock`. -/
def createTransactionWithTimelock (w : SmartWallet) (walletPk proposer : Pubkey)
    (currentTs eta : Int) (outflow : Nat) : GokiResult (SmartWallet × Transaction) :=
  match w.ownerIndexOpt proposer with
  | none => .error .invalidOwner
  | some idx =>
    if w.minimumDelay != 0 && eta < currentTs + w.minimumDelay then .error .invalidETA
    else if eta != NO_ETA && eta < 0 then .error .invalidETA
    else if eta != NO_ETA && eta - currentTs < 0 then .error .invalidETA
    else if eta != NO_ETA && eta - currentTs > MAX_DELAY_SECONDS then .error .delayTooHigh
    else
      let signers := (List.replicate w.owners.length false).set idx true
      let tx : Transaction := ⟨walletPk, w.numTransactions, proposer, signers, w.ownerSetSeqno, eta, 0, -1, outflow⟩
      .ok ({ w with numTransactions := w.numTransactions + 1 }, tx)
/-- `instructions/approve.rs:6-40` & `unapprove.rs:6-20` — `approve` / `unapprove`. -/
def setApproval (w : SmartWallet) (walletPk owner : Pubkey) (tx : Transaction) (val : Bool) :
    GokiResult Transaction :=
  if walletPk != tx.smartWallet then .error .walletMismatch
  else if w.ownerSetSeqno != tx.ownerSetSeqno then .error .ownerSetChanged
  else if tx.executedAt != -1 then .error .alreadyExecuted
  else match w.ownerIndexOpt owner with
  | none => .error .invalidOwner
  | some idx => .ok { tx with signers := tx.signers.set idx val }
/-- `validators.rs:28-69` — `ExecuteTransaction::validate`. -/
def validateExecute (w : SmartWallet) (walletPk owner : Pubkey) (tx : Transaction)
    (currentTs : Int) : GokiResult Unit :=
  if walletPk != tx.smartWallet then .error .walletMismatch
  else if w.ownerSetSeqno != tx.ownerSetSeqno then .error .ownerSetChanged
  else if tx.executedAt != -1 then .error .alreadyExecuted
  else if currentTs < tx.eta then .error .transactionNotReady
  else if tx.eta != NO_ETA && currentTs > tx.eta + w.gracePeriod then .error .transactionIsStale
  else if tx.numSigners < w.threshold then .error .notEnoughSigners
  else match w.ownerIndexOpt owner with
  | none => .error .invalidOwner
  | some _ => .ok ()
/-- `lib.rs:258-327`, `validators.rs:72-77` — `owner_invoke_instruction` signer domain. -/
def ownerInvokeDomain (w : SmartWallet) (walletPk owner : Pubkey) (index : Nat) :
    GokiResult GokiPdaDomain :=
  match w.ownerIndexOpt owner with
  | none => .error .invalidOwner
  | some _ => .ok (.ownerInvoker walletPk index)
/-! ### 3. Core Soundness Theorems (`owner_set_seqno`, Timelock, PDA Domain Isolation) -/

/-- **Theorem 1 (`lib.rs:106`, `validators.rs:35-38`, `approve.rs:30-33`)**:
    `set_owners` increments `owner_set_seqno`, invalidating all prior transactions. -/
theorem owner_set_seqno_blocks_stale_tx
    {w w' : SmartWallet} {walletPk owner : Pubkey} {tx : Transaction}
    {newOwners : List Pubkey} {val : Bool}
    (hSeq : tx.ownerSetSeqno = w.ownerSetSeqno) (hSet : setOwners w true newOwners = .ok w') :
    setApproval w' walletPk owner tx val = .error .ownerSetChanged ∨ walletPk ≠ tx.smartWallet := by
  unfold setOwners at hSet
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hSet; subst hSet
  by_cases hPk : walletPk = tx.smartWallet
  · left; unfold setApproval
    have hNe : (w.ownerSetSeqno + 1 != tx.ownerSetSeqno) = true := by rw [hSeq]; simp
    simp [hPk, hNe]
  · exact Or.inr hPk
/-- **Theorem 2 (`lib.rs:159-170`, `validators.rs:48-55`)**:
    When `minimum_delay > 0` and `createTs ≥ 0`, `eta ≥ createTs + minimum_delay`, `eta ≠ NO_ETA`,
    and `validateExecute` enforces `eta ≤ execTs ≤ eta + grace_period`. -/
theorem timelock_eta_and_grace_period_sound
    {w w' : SmartWallet} {walletPk proposer executor : Pubkey}
    {createTs eta execTs : Int} {outflow : Nat} {tx : Transaction}
    (hDelayPos : w.minimumDelay > 0) (hCreatePos : createTs ≥ 0)
    (hCreate : createTransactionWithTimelock w walletPk proposer createTs eta outflow = .ok (w', tx))
    (hExec : validateExecute w walletPk executor tx execTs = .ok ()) :
    createTs + w.minimumDelay ≤ tx.eta ∧ tx.eta ≤ execTs ∧ execTs ≤ tx.eta + w.gracePeriod := by
  unfold createTransactionWithTimelock at hCreate
  cases hIdx : w.ownerIndexOpt proposer with
  | none => simp [hIdx] at hCreate
  | some idx =>
    simp only [hIdx] at hCreate
    repeat (split at hCreate; · cases hCreate)
    rename_i h1 _ _ _
    simp only [Except.ok.injEq, Prod.mk.injEq] at hCreate; obtain ⟨_, rfl⟩ := hCreate
    have hDelayNe : (w.minimumDelay != 0) = true := by simp only [bne_iff_ne, ne_eq]; omega
    have hEtaMin : createTs + w.minimumDelay ≤ eta := by
      simp only [hDelayNe, Bool.true_and, decide_eq_true_eq] at h1; omega
    have hEtaNeNo : (eta != NO_ETA) = true := by simp only [bne_iff_ne, ne_eq, NO_ETA]; omega
    unfold validateExecute at hExec
    split at hExec; · cases hExec
    split at hExec; · cases hExec
    split at hExec; · cases hExec
    split at hExec; · cases hExec
    split at hExec; · cases hExec
    rename_i _ _ _ hNotReady hStale; dsimp only at hNotReady hStale
    have hGe : eta ≤ execTs := by omega
    have hLe : execTs ≤ eta + w.gracePeriod := by
      simp only [hEtaNeNo, Bool.true_and, decide_eq_true_eq] at hStale; omega
    exact ⟨hEtaMin, hGe, hLe⟩
/-- **Theorem 3 (`lib.rs:225, 244, 267`, `validators.rs:13-16`)**:
    `owner_invoke_instruction` (1-of-N) ONLY signs as `.ownerInvoker`, NEVER as `.smartWallet`
    or `.derived`, preserving `Auth` isolation for `set_owners` and `change_threshold`. -/
theorem pda_domain_isolation
    {w : SmartWallet} {walletPk owner base : Pubkey} {index : Nat} {d : GokiPdaDomain}
    (hOk : ownerInvokeDomain w walletPk owner index = .ok d) :
    d ≠ .smartWallet base ∧ ∀ wk i, d ≠ .derived wk i := by
  unfold ownerInvokeDomain at hOk
  cases hIdx : w.ownerIndexOpt owner with
  | none => simp [hIdx] at hOk
  | some _ =>
    simp only [hIdx, Except.ok.injEq] at hOk; subst hOk
    exact ⟨fun h => GokiPdaDomain.noConfusion h, fun _ _ h => GokiPdaDomain.noConfusion h⟩
/-! ### 4. Raw Goki Ecosystem (Intra-Step CPI Frame Splitting) & First-Principles Counterexamples -/
structure GokiEcoState where
  walletPk        : Pubkey
  vaultPk         : Pubkey
  wallet          : SmartWallet
  tx              : Transaction
  vaultBal        : Nat
  attackerBal     : Nat
  approvedOutflow : Nat
  cpiDepth        : Nat
  now             : Int
  deriving DecidableEq, Repr, Inhabited
inductive GokiAction where
  | approve (owner : Pubkey) | unapprove (owner : Pubkey)
  | enterExecute (owner : Pubkey)   -- `lib.rs:480-482`: CPI runs BEFORE `executed_at` is set!
  | resumeExecute (owner : Pubkey)  -- `lib.rs:485-487`: `executed_at` set AFTER CPI returns!
  deriving DecidableEq, Repr
/-- **RAW `do_execute_transaction` (`lib.rs:479-488`)** — faithful CEI-violating step! -/
def gokiRawStep (s : GokiEcoState) (a : GokiAction) : RuntimeResult GokiEcoState :=
  match a with
  | .approve owner =>
    match setApproval s.wallet s.walletPk owner s.tx true with
    | .error _ => .error (.ProgramError 1) | .ok tx' => .ok { s with tx := tx' }
  | .unapprove owner =>
    match setApproval s.wallet s.walletPk owner s.tx false with
    | .error _ => .error (.ProgramError 1) | .ok tx' => .ok { s with tx := tx' }
  | .enterExecute owner =>
    if s.cpiDepth ≥ MAX_CPI_DEPTH then .error .CpiDepthExceeded
    else match validateExecute s.wallet s.walletPk owner s.tx s.now with
    | .error _ => .error (.ProgramError 2)
    | .ok () =>
      if s.vaultBal < s.tx.outflow then .error (.InsufficientLamports s.vaultBal s.tx.outflow)
      else .ok { s with vaultBal := s.vaultBal - s.tx.outflow,
                        attackerBal := s.attackerBal + s.tx.outflow, cpiDepth := s.cpiDepth + 1 }
  | .resumeExecute owner =>
    if s.cpiDepth = 0 then .error (.ProgramError 3)
    else .ok { s with tx := { s.tx with executor := owner, executedAt := s.now }, cpiDepth := s.cpiDepth - 1 }
def gokiRawInit (s : GokiEcoState) : Prop :=
  s.cpiDepth = 0 ∧ s.attackerBal = 0 ∧ s.tx.executedAt = -1 ∧ s.tx.smartWallet = s.walletPk ∧
  s.tx.ownerSetSeqno = s.wallet.ownerSetSeqno ∧ s.tx.outflow = s.approvedOutflow ∧ s.vaultBal ≥ s.tx.outflow
/-- Raw Goki `DeFiEcosystem` instantiation (zero artificial wrappers!). -/
def gokiRawEco : DeFiEcosystem GokiEcoState GokiAction where
  sys := { init := gokiRawInit, step := gokiRawStep }
  isPermissionless := fun _ => True
  netValue := fun _ s => s.attackerBal - s.approvedOutflow
  vaultBal := fun s _ => s.vaultBal
  vaultLiabilities := fun s _ => if s.tx.executedAt == -1 then s.tx.outflow else 0
  maturedClaim := fun _ _ s => if s.tx.executedAt == -1 then s.tx.outflow else 0
  receivedValue := fun _ s s' => s'.attackerBal - s.attackerBal
/-- **COUNTEREXAMPLE 1 (HIGH — `lib.rs:479-488`, `validators.rs:41`)**:
    `do_execute_transaction` runs `invoke_signed` BEFORE marking `tx.executed_at`, so a single
    approved 100-token `Transaction` can be reentrantly replayed to drain 200 tokens (up to
    `MAX_CPI_DEPTH = 4`x), violating **Law I (`NoRiskFreeExtraction`)**! -/
theorem cei_reentrancy_violates_noRiskFreeExtraction (attacker : Pubkey) :
    ¬ NoRiskFreeExtraction gokiRawEco attacker := by
  intro hLaw
  let w : SmartWallet := ⟨100, 255, 1, 0, DEFAULT_GRACE_PERIOD, 0, 1, [1]⟩
  let tx : Transaction := ⟨10, 0, 1, [true], 0, NO_ETA, 0, -1, 100⟩
  let s0 : GokiEcoState := ⟨10, 20, w, tx, 500, 0, 100, 0, 1000⟩
  let s1 : GokiEcoState := { s0 with vaultBal := 400, attackerBal := 100, cpiDepth := 1 }
  let s2 : GokiEcoState := { s0 with vaultBal := 300, attackerBal := 200, cpiDepth := 2 }
  have hReach0 : Reachable gokiRawEco.sys s0 := Reachable.init ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
  have hStep1 : gokiRawEco.sys.step s0 (.enterExecute 1) = .ok s1 := by
    simp [gokiRawEco, gokiRawStep, validateExecute, SmartWallet.ownerIndexOpt,
          Transaction.numSigners, MAX_CPI_DEPTH, NO_ETA, s0, s1, w, tx]
  have hStep2 : gokiRawEco.sys.step s1 (.enterExecute 1) = .ok s2 := by
    simp [gokiRawEco, gokiRawStep, validateExecute, SmartWallet.ownerIndexOpt,
          Transaction.numSigners, MAX_CPI_DEPTH, NO_ETA, s0, s1, s2, w, tx]
  have hPerm : ReachablePermissionless gokiRawEco s0 s2 :=
    ReachablePermissionless.step
      (ReachablePermissionless.step ReachablePermissionless.refl trivial hStep1) trivial hStep2
  have hBound := hLaw s0 s2 hReach0 hPerm
  simp [gokiRawEco, s0, s2] at hBound
/-- Helper: `ownerIndexOpt` on `[A, A, B]` NEVER returns index `1` (`state.rs:51-53`). -/
theorem duplicate_owner_index_unreachable (a b : Pubkey) (hNe : a ≠ b) (k : Pubkey) :
    SmartWallet.ownerIndexOpt ⟨0, 0, 3, 0, DEFAULT_GRACE_PERIOD, 0, 0, [a, a, b]⟩ k ≠ some 1 := by
  unfold SmartWallet.ownerIndexOpt
  by_cases hka : k = a
  · subst hka; simp [List.findIdx?_cons]
  · by_cases hkb : k = b
    · subst hkb; simp [List.findIdx?_cons, hNe]
    · have ha : (a == k) = false := by simp [Ne.symm hka]
      have hb : (b == k) = false := by simp [Ne.symm hkb]
      simp [List.findIdx?_cons, ha, hb]
/-- **COUNTEREXAMPLE 2 (MEDIUM — `lib.rs:60-85, 99-106, 120-126`, `state.rs:51-53`)**:
    `create_smart_wallet` accepts duplicate owners `[1, 1, 2]` with `threshold = 3`.
    Because `owner_index_opt` returns index `0` for `1`, `signers[1]` stays `false` forever
    (`numSigners ≤ 2 < 3 = threshold`), permanently freezing funds and violating
    **Law III (`VaultLiveness`)**! -/
theorem duplicate_owners_violates_vaultLiveness :
    ¬ VaultLiveness gokiRawEco (fun _ => True) := by
  intro hLive
  let w : SmartWallet := ⟨100, 255, 3, 0, DEFAULT_GRACE_PERIOD, 0, 1, [1, 1, 2]⟩
  let tx : Transaction := ⟨10, 0, 1, [true, false, true], 0, NO_ETA, 0, -1, 100⟩
  let s0 : GokiEcoState := ⟨10, 20, w, tx, 500, 0, 100, 0, 1000⟩
  have hReach0 : Reachable gokiRawEco.sys s0 := Reachable.init ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
  have hClaimPos : gokiRawEco.maturedClaim 1 20 s0 > 0 := by simp [gokiRawEco, s0, tx]
  obtain ⟨act, s', _, hStep, hRec⟩ := hLive s0 1 20 hReach0 trivial hClaimPos
  cases act with
  | approve o | unapprove o =>
    simp only [gokiRawEco, gokiRawStep] at hStep
    cases hApp : setApproval w 10 o tx _ with
    | error _ => rw [hApp] at hStep; cases hStep
    | ok tx' => rw [hApp] at hStep; injection hStep with hEq; subst hEq; simp [gokiRawEco, s0, tx] at hRec
  | enterExecute o =>
    have hVal : validateExecute w 10 o tx 1000 = .error .notEnoughSigners := by
      simp [validateExecute, Transaction.numSigners, w, tx, NO_ETA]
    simp [gokiRawEco, gokiRawStep, MAX_CPI_DEPTH, s0, hVal] at hStep
  | resumeExecute _ => simp [gokiRawEco, gokiRawStep, s0] at hStep
/-! ### 5. Patched CEI + Dedup Ecosystem: All 3 Universal First-Principles Laws Proved -/

/-- Patched `do_execute_transaction`: persists `tx.executedAt := now` BEFORE CPI! -/
def gokiFixedStep (s : GokiEcoState) (a : GokiAction) : RuntimeResult GokiEcoState :=
  match a with
  | .approve owner =>
    match setApproval s.wallet s.walletPk owner s.tx true with
    | .error _ => .error (.ProgramError 1) | .ok tx' => .ok { s with tx := tx' }
  | .unapprove owner =>
    match setApproval s.wallet s.walletPk owner s.tx false with
    | .error _ => .error (.ProgramError 1) | .ok tx' => .ok { s with tx := tx' }
  | .enterExecute owner =>
    if s.cpiDepth ≥ MAX_CPI_DEPTH then .error .CpiDepthExceeded
    else match validateExecute s.wallet s.walletPk owner s.tx s.now with
    | .error _ => .error (.ProgramError 2)
    | .ok () =>
      if s.vaultBal < s.tx.outflow then .error (.InsufficientLamports s.vaultBal s.tx.outflow)
      else .ok { s with tx := { s.tx with executor := owner, executedAt := s.now },
                        vaultBal := s.vaultBal - s.tx.outflow,
                        attackerBal := s.attackerBal + s.tx.outflow, cpiDepth := s.cpiDepth + 1 }
  | .resumeExecute _ =>
    if s.cpiDepth = 0 then .error (.ProgramError 3) else .ok { s with cpiDepth := s.cpiDepth - 1 }
structure GokiFixedInv (s : GokiEcoState) : Prop where
  nowNonNeg     : s.now ≥ 0
  walletMatch   : s.tx.smartWallet = s.walletPk
  seqMatch      : s.tx.ownerSetSeqno = s.wallet.ownerSetSeqno
  outflowEq     : s.tx.outflow = s.approvedOutflow
  ownersNodup   : s.wallet.owners.Nodup
  thresholdPos  : s.wallet.threshold > 0
  thresholdLe   : s.wallet.threshold ≤ s.wallet.owners.length
  executedBound :
    (s.tx.executedAt = -1 ∧ s.attackerBal = 0 ∧ s.vaultBal ≥ s.tx.outflow) ∨
    (s.tx.executedAt ≠ -1 ∧ s.attackerBal ≤ s.approvedOutflow)
def gokiFixedEco : DeFiEcosystem GokiEcoState GokiAction where
  sys := { init := fun s => GokiFixedInv s ∧ s.cpiDepth = 0 ∧ s.tx.executedAt = -1 ∧ s.attackerBal = 0,
           step := gokiFixedStep }
  isPermissionless := fun _ => True
  netValue := fun _ s => s.attackerBal - s.approvedOutflow
  vaultBal := fun s _ => s.vaultBal
  vaultLiabilities := fun s _ => if s.tx.executedAt == -1 then s.tx.outflow else 0
  maturedClaim := fun _ _ s => if s.tx.executedAt == -1 then s.tx.outflow else 0
  receivedValue := fun _ s s' => s'.attackerBal - s.attackerBal
theorem gokiFixedStep_preserves_inv (s : GokiEcoState) (a : GokiAction) (s' : GokiEcoState)
    (hInv : GokiFixedInv s) (hStep : gokiFixedStep s a = .ok s') : GokiFixedInv s' := by
  cases a with
  | approve o | unapprove o =>
    simp only [gokiFixedStep] at hStep
    cases hApp : setApproval s.wallet s.walletPk o s.tx _ with
    | error _ => rw [hApp] at hStep; cases hStep
    | ok tx' =>
      rw [hApp] at hStep; injection hStep with hEq; subst hEq; unfold setApproval at hApp
      split at hApp; · cases hApp
      split at hApp; · cases hApp
      split at hApp; · cases hApp
      cases hIdx : s.wallet.ownerIndexOpt o with
      | none => simp [hIdx] at hApp
      | some _ => simp only [hIdx, Except.ok.injEq] at hApp; subst hApp; exact { hInv with }
  | enterExecute o =>
    simp only [gokiFixedStep] at hStep; split at hStep; · cases hStep
    cases hVal : validateExecute s.wallet s.walletPk o s.tx s.now with
    | error _ => rw [hVal] at hStep; cases hStep
    | ok _ =>
      rw [hVal] at hStep; dsimp only at hStep; split at hStep; · cases hStep
      injection hStep with hEq; subst hEq
      have hExNeg : s.tx.executedAt = -1 := by
        unfold validateExecute at hVal
        split at hVal; · cases hVal
        split at hVal; · cases hVal
        split at hVal; · cases hVal
        rename_i _ _ hEx; simpa using hEx
      have hBal0 : s.attackerBal = 0 := by
        rcases hInv.executedBound with ⟨_, h0, _⟩ | ⟨hNe, _⟩
        · exact h0
        · exact absurd hExNeg hNe
      refine { hInv with executedBound := Or.inr ⟨by dsimp only; have := hInv.nowNonNeg; omega,
                                                  by dsimp only; rw [hBal0, hInv.outflowEq]; omega⟩ }
  | resumeExecute _ =>
    simp only [gokiFixedStep] at hStep; split at hStep; · cases hStep
    injection hStep with hEq; subst hEq; exact { hInv with }
/-- **Law I (`NoRiskFreeExtraction`) on CEI-Patched Goki Wallet**. -/
theorem goki_fixed_noRiskFreeExtraction (attacker : Pubkey) :
    NoRiskFreeExtraction gokiFixedEco attacker := by
  have hReachInv : ∀ s, Reachable gokiFixedEco.sys s → GokiFixedInv s :=
    inductive_invariant gokiFixedEco.sys GokiFixedInv (fun _ h => h.1) gokiFixedStep_preserves_inv
  apply noRiskFreeExtraction_of_step gokiFixedEco GokiFixedInv attacker hReachInv gokiFixedStep_preserves_inv
  intro s a s' hInv _ hStep
  have hInv' := gokiFixedStep_preserves_inv s a s' hInv hStep
  have hZero : s'.attackerBal - s'.approvedOutflow = 0 := by
    rcases hInv'.executedBound with ⟨_, h0, _⟩ | ⟨_, hLe⟩ <;> omega
  simp [gokiFixedEco, hZero]
/-- **Law II (`GlobalVaultSolvency`) on CEI-Patched Goki Wallet**. -/
theorem goki_fixed_globalVaultSolvency : GlobalVaultSolvency gokiFixedEco := by
  apply globalVaultSolvency_of_inv gokiFixedEco GokiFixedInv (fun _ h => h.1) gokiFixedStep_preserves_inv
  intro s _ hInv; simp only [gokiFixedEco]
  rcases hInv.executedBound with ⟨hEx, _, hBal⟩ | ⟨hNe, _⟩
  · simp [hEx]; exact hBal
  · have hF : (s.tx.executedAt == -1) = false := by simp [hNe]
    simp [hF]
/-- **Law III (`VaultLiveness`) on CEI-Patched + Deduplicated Goki Wallet**. -/
theorem goki_fixed_vaultLiveness :
    VaultLiveness gokiFixedEco (fun s =>
      s.cpiDepth < MAX_CPI_DEPTH ∧ s.tx.numSigners ≥ s.wallet.threshold ∧
      s.now ≥ s.tx.eta ∧ (s.tx.eta = NO_ETA ∨ s.now ≤ s.tx.eta + s.wallet.gracePeriod)) := by
  apply vaultLiveness_of_inv gokiFixedEco GokiFixedInv _ (fun _ h => h.1) gokiFixedStep_preserves_inv
  intro s u v hInv ⟨hDepth, hSigs, hReady, hGrace⟩ hClaim
  have hEx : s.tx.executedAt = -1 := by
    simp only [gokiFixedEco] at hClaim; split at hClaim
    · rename_i hEq; simpa using hEq
    · omega
  have hBal : s.vaultBal ≥ s.tx.outflow := by
    rcases hInv.executedBound with ⟨_, _, hb⟩ | ⟨hNe, _⟩
    · exact hb
    · exact absurd hEx hNe
  have hNonEmpty : s.wallet.owners ≠ [] := by
    intro hNil; have := hInv.thresholdPos; have := hInv.thresholdLe
    rw [hNil] at this; simp at this; omega
  obtain ⟨owner0, rest, hCons⟩ := List.exists_cons_of_ne_nil hNonEmpty
  have hIdx : s.wallet.ownerIndexOpt owner0 = some 0 := by
    simp [SmartWallet.ownerIndexOpt, hCons, List.findIdx?_cons]
  have hVal : validateExecute s.wallet s.walletPk owner0 s.tx s.now = .ok () := by
    unfold validateExecute
    have h1 : (s.walletPk != s.tx.smartWallet) = false := by simp [hInv.walletMatch]
    have h2 : (s.wallet.ownerSetSeqno != s.tx.ownerSetSeqno) = false := by simp [hInv.seqMatch]
    have h3 : (s.tx.executedAt != -1) = false := by simp [hEx]
    have h4 : ¬ (s.now < s.tx.eta) := by omega
    have h5 : (s.tx.eta != NO_ETA && decide (s.now > s.tx.eta + s.wallet.gracePeriod)) = false := by
      rcases hGrace with hNo | hLe
      · simp [hNo]
      · have : ¬ (s.now > s.tx.eta + s.wallet.gracePeriod) := by omega
        simp [this]
    have h6 : ¬ (s.tx.numSigners < s.wallet.threshold) := by omega
    simp [h1, h2, h3, h4, h5, h6, hIdx]
  refine ⟨.enterExecute owner0,
    { s with tx := { s.tx with executor := owner0, executedAt := s.now },
             vaultBal := s.vaultBal - s.tx.outflow,
             attackerBal := s.attackerBal + s.tx.outflow, cpiDepth := s.cpiDepth + 1 },
    trivial, ?_, ?_⟩
  · unfold gokiFixedEco gokiFixedStep
    have hNotMax : ¬ (s.cpiDepth ≥ MAX_CPI_DEPTH) := by omega
    have hNotInsuff : ¬ (s.vaultBal < s.tx.outflow) := by omega
    simp [hNotMax, hVal, hNotInsuff]
  · simp [gokiFixedEco, hEx]
end Solana.Protocols.GokiWallet
